import Canon.Lemmas.Montesinos.Polygon.Convex

/-!
# Rigidity of polygon groups

Two plane mirror systems that are carried into one another by an isomorphism of their Coxeter
groups, reflections to reflections, have one chamber up to a single element of the group; so the
isomorphism is a conjugation composed with a bijection of the labels that keeps the Coxeter
matrix.  For cycles this bijection is a dihedral symmetry.

## Main results

* `PolygonPlane.exists_conj`
* `PolygonPlane.exists_dihedral`
* `PolygonPlane.exists_dihedral_of_angles_eq_one`
-/

noncomputable section

open MirrorChamber Real

namespace PolygonPlane

variable {B B' : Type*} {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
variable {m : B → Fin 3 → ℝ} {n : B' → Fin 3 → ℝ}

/-- Two different normals of a mirror system have non-positive product. -/
theorem pairing_nonpos (hm : IsMirrorSystem form M m) {i j : B} (hij : i ≠ j) :
    form (m i) (m j) ≤ 0 ∧ (M i j ≠ 0 → -1 < form (m i) (m j)) := by
  by_cases h0 : M i j = 0
  · exact ⟨by linarith [hm.infinite i j h0], fun h => absurd h0 h⟩
  · rw [hm.finite i j h0]
    have h2 : (2 : ℝ) ≤ M i j := by
      have := M.off_diagonal i j hij
      exact_mod_cast (by omega : 2 ≤ M i j)
    have hle : π / M i j ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos h2
    have h0' : 0 < π / (M i j : ℝ) := div_pos pi_pos (by linarith)
    refine ⟨by linarith [cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hle],
      fun _ => ?_⟩
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) h0'
    rw [cos_zero] at this
    linarith

/-- Every mirror of a chamber holds a point of a side. -/
theorem exists_mem_wall (hm : IsMirrorSystem form M m) {x : Fin 3 → ℝ}
    (hx : x ∈ chamber form m) (i : B) :
    ∃ y, form (m i) y = 0 ∧ ∀ j, j ≠ i → 0 < form (m j) y := by
  refine ⟨x - form (m i) x • m i, by simp [hm.unit], fun j hj => ?_⟩
  rw [map_sub, map_smul, smul_eq_mul]
  nlinarith [hx i, hx j, (pairing_nonpos hm hj).1]

/-- Systems with equal products have equal matrices. -/
theorem matrix_eq (hm : IsMirrorSystem form M m) (hn : IsMirrorSystem form M' n) (σ : B ≃ B')
    (h : ∀ i j, form (n (σ i)) (n (σ j)) = form (m i) (m j)) (i j : B) :
    M' (σ i) (σ j) = M i j := by
  by_cases hij : i = j
  · subst hij; rw [M'.diagonal, M.diagonal]
  have hσ : σ i ≠ σ j := σ.injective.ne hij
  by_cases h0 : M i j = 0
  · rw [h0]
    by_contra h0'
    have := (pairing_nonpos hn hσ).2 h0'
    rw [h] at this
    linarith [hm.infinite i j h0]
  have h0' : M' (σ i) (σ j) ≠ 0 := fun h0' => by
    have := hn.infinite _ _ h0'
    rw [h] at this
    linarith [(pairing_nonpos hm hij).2 h0]
  have e := h i j
  rw [hn.finite _ _ h0', hm.finite i j h0, neg_inj] at e
  have hmem : ∀ a : ℕ, a ≠ 0 → π / a ∈ Set.Icc (0 : ℝ) π := fun a ha =>
    ⟨by positivity, div_le_self pi_pos.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha)⟩
  have e' := injOn_cos (hmem _ h0') (hmem _ h0) e
  rw [div_eq_div_iff (by exact_mod_cast h0') (by exact_mod_cast h0)] at e'
  have e'' := mul_left_cancel₀ pi_pos.ne' e'
  exact_mod_cast e''.symm

/-- **Conjugacy of chambers.**  An isomorphism that carries one mirror system to another, and
reflections to reflections, is a conjugation after a bijection of the labels. -/
theorem exists_conj [Finite B] [Finite B'] (hm : IsMirrorSystem form M m)
    (hn : IsMirrorSystem form M' n) (hxm : ∃ x, x ∈ chamber form m ∧ x ∈ future)
    (hxn : ∃ x, x ∈ chamber form n ∧ x ∈ future) (φ : M.Group ≃* M'.Group)
    (hrep : ∀ i, hn.rep (φ (M.simple i)) = reflect form (m i))
    (hrefl : ∀ i, ∃ g b, φ (M.simple i) = g * M'.simple b * g⁻¹)
    (hrefl' : ∀ b, ∃ a i, φ.symm (M'.simple b) = a * M.simple i * a⁻¹) :
    ∃ (w : M'.Group) (σ : B ≃ B'), (∀ i, hn.rep w (m i) = n (σ i)) ∧
      (∀ i, φ (M.simple i) = w⁻¹ * M'.simple (σ i) * w) ∧
      ∀ i j, M' (σ i) (σ j) = M i j := by
  obtain ⟨x, hxc, hxf⟩ := hxm
  obtain ⟨q, hqc, hqf⟩ := hxn
  have hcomp : ∀ g : M.Group, hm.rep g = hn.rep (φ g) := by
    intro g
    induction g using M.toCoxeterSystem.simple_induction_left with
    | one => simp
    | mul_simple_left g i ih =>
      rw [M.toCoxeterSystem_simple, map_mul, map_mul, map_mul, ih, hm.rep_simple, hrep]
  obtain ⟨w, hw⟩ := exists_pairing_nonneg hn hqc hqf hxf
  -- the moved chamber meets no mirror
  have hne : ∀ y ∈ chamber form m, ∀ b, form (n b) (hn.rep w y) ≠ 0 := by
    intro y hy b
    obtain ⟨a, i, hai⟩ := hrefl' b
    set c := φ.symm w⁻¹ * a with hc
    have hmove : hn.rep (w⁻¹ * M'.simple b * w⁻¹⁻¹) = reflect form (hm.rep c (m i)) := by
      rw [← rep_conj_simple hm, hcomp]
      congr 1
      apply φ.symm.injective
      simp only [MulEquiv.symm_apply_apply, map_mul, map_inv, hai, hc]
      group
    rw [rep_conj_simple hn] at hmove
    rw [hn.pairing_rep_left]
    have hu : form (hn.rep w⁻¹ (n b)) (hn.rep w⁻¹ (n b)) = 1 := by rw [hn.pairing_rep, hn.unit]
    have hv : form (hm.rep c (m i)) (hm.rep c (m i)) = 1 := by rw [hm.pairing_rep, hm.unit]
    have hside : form (hm.rep c (m i)) y ≠ 0 := by
      rw [form_comm, hm.pairing_rep_left, form_comm]
      exact hm.pairing_ne_zero hy _ _
    rcases eq_or_eq_neg_of_reflect_eq hu hv hmove with e | e <;>
      simp [e, hside]
  have hpos : ∀ b, 0 < form (n b) (hn.rep w x) := fun b =>
    (hw b).lt_of_ne (hne x hxc b).symm
  have hfwd : ∀ y ∈ chamber form m, ∀ b, 0 < form (n b) (hn.rep w y) := by
    intro y hy b
    by_contra hle
    set f := form (n b) (hn.rep w y) with hf
    set e := form (n b) (hn.rep w x) with he
    have hf0 : f < 0 := lt_of_le_of_ne (not_lt.1 hle) (hne y hy b)
    refine hne (e • y + (-f) • x) (fun i => ?_) b ?_
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_pos (hpos b) (hy i), mul_pos (neg_pos.2 hf0) (hxc i)]
    · simp only [map_add, map_smul, smul_eq_mul, ← hf, ← he]
      ring
  have hback : ∀ y ∈ chamber form n, ∀ i, 0 < form (m i) (hn.rep w⁻¹ y) := by
    intro y hy i
    obtain ⟨g, b, hgb⟩ := hrefl i
    have h := hrep i
    rw [hgb, rep_conj_simple] at h
    have hu : form (hn.rep g (n b)) (hn.rep g (n b)) = 1 := by rw [hn.pairing_rep, hn.unit]
    have hnz : ∀ z ∈ chamber form n, form (m i) (hn.rep w⁻¹ z) ≠ 0 := by
      intro z hz
      have h' : form (hn.rep g (n b)) (hn.rep w⁻¹ z) ≠ 0 := by
        rw [form_comm, hn.pairing_rep_left, form_comm, ← Module.End.mul_apply, ← map_mul]
        exact hn.pairing_ne_zero hz _ _
      rcases eq_or_eq_neg_of_reflect_eq hu (hm.unit i) h with e | e
      · rwa [← e]
      · rw [show m i = -hn.rep g (n b) by rw [e, neg_neg], map_neg, LinearMap.neg_apply,
          neg_ne_zero]
        exact h'
    have hz : hn.rep w x ∈ chamber form n := hpos
    have hpx : 0 < form (m i) (hn.rep w⁻¹ (hn.rep w x)) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      exact hxc i
    by_contra hle
    set f := form (m i) (hn.rep w⁻¹ y) with hf
    set e := form (m i) (hn.rep w⁻¹ (hn.rep w x)) with he
    have hf0 : f < 0 := lt_of_le_of_ne (not_lt.1 hle) (hnz y hy)
    refine hnz (e • y + (-f) • hn.rep w x) (fun c => ?_) ?_
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_pos hpx (hy c), mul_pos (neg_pos.2 hf0) (hz c)]
    · simp only [map_add, map_smul, smul_eq_mul, ← hf, ← he]
      ring
  -- walls go to walls
  have hwall : ∀ i, ∃ b, hn.rep w (m i) = n b := by
    intro i
    obtain ⟨y, hy0, hyp⟩ := exists_mem_wall hm hxc i
    have hray : ∀ t : ℝ, 0 < t → y + t • x ∈ chamber form m := fun t ht j => by
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; nlinarith [hxc j]
      · nlinarith [hxc j, hyp j hj]
    have hge : ∀ b, 0 ≤ form (n b) (hn.rep w y) := by
      intro b
      by_contra hlt
      set a := form (n b) (hn.rep w y) with ha
      have he := hpos b
      have := hfwd _ (hray (-a / form (n b) (hn.rep w x) / 2)
        (by have := not_le.1 hlt; exact div_pos (div_pos (by linarith) he) two_pos)) b
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, ← ha, div_div, div_mul_eq_mul_div,
        mul_comm (form (n b) (hn.rep w x)) 2, mul_div_mul_right _ _ he.ne'] at this
      linarith [not_le.1 hlt]
    obtain ⟨b, hb⟩ : ∃ b, form (n b) (hn.rep w y) = 0 := by
      by_contra hnone
      push Not at hnone
      have hmem : hn.rep w y ∈ chamber form n := fun b => (hge b).lt_of_ne (hnone b).symm
      have := hback _ hmem i
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        hy0] at this
      exact lt_irrefl 0 this
    refine ⟨b, ?_⟩
    set u := hn.rep w⁻¹ (n b) with hu
    have hub : ∀ z, form (n b) (hn.rep w z) = form u z := fun z => hn.pairing_rep_left w _ z
    -- on the positive side of `m i` the form of `u` is positive
    have himp : ∀ z, 0 < form (m i) z → 0 < form u z := by
      intro z hz
      cases nonempty_fintype B
      classical
      set ε := 1 / (1 + ∑ j, |form (m j) z| / (if j = i then 1 else form (m j) y)) with hε
      have hterm : ∀ j, 0 ≤ |form (m j) z| / (if j = i then 1 else form (m j) y) := fun j => by
        refine div_nonneg (abs_nonneg _) ?_
        split_ifs with hj
        exacts [zero_le_one, (hyp j hj).le]
      have hε0 : 0 < ε := by
        rw [hε]
        exact one_div_pos.2
          (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j])
      have hchamber : y + ε • z ∈ chamber form m := fun j => by
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hj : j = i
        · subst hj; rw [hy0, zero_add]; exact mul_pos hε0 hz
        · have hle := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)
          rw [if_neg hj, div_le_iff₀ (hyp j hj)] at hle
          have hmul := mul_le_mul_of_nonneg_left hle hε0.le
          have hS : ε * (1 + ∑ k, |form (m k) z| / (if k = i then 1 else form (m k) y)) = 1 := by
            rw [hε]
            exact one_div_mul_cancel (by
              linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm k])
          nlinarith [neg_abs_le (form (m j) z), hyp j hj, mul_pos hε0 (hyp j hj)]
      have := hfwd _ hchamber b
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, hb, zero_add, hub] at this
      exact pos_of_mul_pos_right this hε0.le
    have hker : ∀ z, form (m i) z = 0 → form u z = 0 := by
      intro z hz
      have key : ∀ z', form (m i) z' = 0 → 0 ≤ form u z' := by
        intro z' hz'
        by_contra hlt
        have hux := himp x (hxc i)
        have := himp (z' + (-form u z' / form u x) • x) (by
          rw [map_add, map_smul, hz', zero_add, smul_eq_mul]
          exact mul_pos (div_pos (by linarith [not_le.1 hlt]) hux) (hxc i))
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hux.ne'] at this
        linarith
      have h1 := key z hz
      have h2 := key (-z) (by rw [map_neg, hz, neg_zero])
      rw [map_neg] at h2
      linarith
    have hlam : ∀ z, form u z = form u x / form (m i) x * form (m i) z := by
      intro z
      have := hker (z - (form (m i) z / form (m i) x) • x) (by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hxc i).ne', sub_self])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
      rw [this]; ring
    set lam := form u x / form (m i) x
    have hum : u = lam • m i := by
      funext k
      have e := hlam (Pi.single k 1)
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> simpa [form_apply] using e
    have hlam1 : lam = 1 := by
      have h1 : form u u = 1 := by rw [hu, hn.pairing_rep, hn.unit]
      rw [hum] at h1
      simp [hm.unit] at h1
      rcases mul_self_eq_one_iff.1 h1 with h | h
      · exact h
      · have hl : 0 < lam := div_pos (himp x (hxc i)) (hxc i)
        linarith
    rw [hlam1, one_smul] at hum
    rw [← hum, hu, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  choose σ hσ using hwall
  have hinj : Function.Injective σ := fun i j e => by
    by_contra hij
    have h1 := hn.pairing_rep w (m i) (m j)
    rw [hσ, hσ, e, hn.unit] at h1
    linarith [(pairing_nonpos hm hij).1]
  have hsurj : Function.Surjective σ := fun b => by
    by_contra hnone
    push Not at hnone
    obtain ⟨y, hy0, hyp⟩ := exists_mem_wall hn hqc b
    have hmem : hn.rep w⁻¹ y ∈ chamber form m := fun i => by
      rw [hn.pairing_rep_left, inv_inv, hσ]
      exact hyp _ (hnone i)
    have := hfwd _ hmem b
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      hy0] at this
    exact lt_irrefl 0 this
  refine ⟨w, Equiv.ofBijective σ ⟨hinj, hsurj⟩, hσ, fun i => ?_,
    matrix_eq hm hn _ fun i j => ?_⟩
  · refine hn.rep_injective ⟨q, hqc⟩ ?_
    have e := rep_conj_simple hn w⁻¹ (σ i)
    rw [inv_inv] at e
    show hn.rep (φ (M.simple i)) = hn.rep (w⁻¹ * M'.simple (σ i) * w)
    rw [e, hrep, ← hσ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  · show form (n (σ i)) (n (σ j)) = _
    rw [← hσ, ← hσ, hn.pairing_rep]

/-- A bijection of cycles that keeps the Coxeter matrix is a dihedral symmetry. -/
theorem exists_dihedral {r r' : ℕ} [NeZero r] [NeZero r'] (hr : 3 ≤ r) (hr' : 3 ≤ r')
    {α : ZMod r → ℕ} {α' : ZMod r' → ℕ} (hα : ∀ i, 2 ≤ α i) (hα' : ∀ i, 2 ≤ α' i)
    (σ : ZMod r ≃ ZMod r')
    (h : ∀ i j, cycleCoxeter hr' α' hα' (σ i) (σ j) = cycleCoxeter hr α hα i j) :
    r = r' ∧ ∃ a : ZMod r', (∀ j : ℕ, σ j = a + j ∧ α' (a + j) = α j) ∨
      ∀ j : ℕ, σ j = a - j ∧ α' (a - j - 1) = α j := by
  have : Fact (1 < r) := ⟨by omega⟩
  have hcard : r = r' := by
    have e := Fintype.card_congr σ
    rwa [ZMod.card, ZMod.card] at e
  refine ⟨hcard, ?_⟩
  have hne : ∀ i : ZMod r, σ (i + 1) ≠ σ i := fun i e => add_one_ne_self i (σ.injective e)
  have hstep : ∀ i : ZMod r, (σ (i + 1) = σ i + 1 ∧ α' (σ i) = α i) ∨
      (σ (i + 1) = σ i - 1 ∧ α' (σ i - 1) = α i) := by
    intro i
    have e := h i (i + 1)
    rw [cycleCoxeter_apply hr, if_neg (add_one_ne_self i), if_pos rfl, cycleCoxeter_apply,
      if_neg (hne i)] at e
    split_ifs at e with h1 h2
    · exact Or.inl ⟨h1, e⟩
    · exact Or.inr ⟨eq_sub_of_add_eq h2.symm, by rw [h2, add_sub_cancel_right]; exact e⟩
    · have := hα i; omega
  have hsame : ∀ i : ZMod r, (σ (i + 1) = σ i + 1 → σ (i + 1 + 1) = σ (i + 1) + 1) ∧
      (σ (i + 1) = σ i - 1 → σ (i + 1 + 1) = σ (i + 1) - 1) := by
    intro i
    have hne2 : σ (i + 1 + 1) ≠ σ i := fun e => add_two_ne_self hr i (σ.injective e)
    constructor <;> intro hi <;> rcases hstep (i + 1) with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hs
    · exact absurd (by rw [hs, hi, add_sub_cancel_right]) hne2
    · exact absurd (by rw [hs, hi, sub_add_cancel]) hne2
    · exact hs
  have hsplit : σ (0 + 1) = σ 0 + 1 ∨ σ (0 + 1) = σ 0 - 1 := (hstep 0).imp And.left And.left
  have h20 : (1 : ZMod r') + 1 ≠ 0 := fun e => add_two_ne_self hr' 0 (by simpa using e)
  rcases hsplit with h0 | h0
  · have hall : ∀ j : ℕ, σ (j : ZMod r) = σ 0 + j ∧ σ ((j : ZMod r) + 1) = σ (j : ZMod r) + 1 := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        push_cast
        exact ⟨by rw [ih.2, ih.1, add_assoc], (hsame _).1 ih.2⟩
    refine ⟨σ 0, Or.inl fun j => ?_⟩
    rcases hstep (j : ZMod r) with ⟨-, he⟩ | ⟨hs, -⟩
    · exact ⟨(hall j).1, by rwa [← (hall j).1]⟩
    · exact absurd (by linear_combination hs - (hall j).2) h20
  · have hall : ∀ j : ℕ, σ (j : ZMod r) = σ 0 - j ∧ σ ((j : ZMod r) + 1) = σ (j : ZMod r) - 1 := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        push_cast
        exact ⟨by rw [ih.2, ih.1, sub_sub], (hsame _).2 ih.2⟩
    refine ⟨σ 0, Or.inr fun j => ⟨(hall j).1, ?_⟩⟩
    rcases hstep (j : ZMod r) with ⟨hs, -⟩ | ⟨-, he⟩
    · exact absurd (by linear_combination (hall j).2 - hs) h20
    · rwa [(hall j).1] at he

/-- **Rigidity of polygon groups.**  If all angles of the polygon cut out by the images of the
sides are `π / α i`, the isomorphism is a conjugation after a dihedral symmetry of the labels. -/
theorem exists_dihedral_of_angles_eq_one {r r' : ℕ} [NeZero r] [NeZero r'] (hr : 3 ≤ r)
    (hr' : 3 ≤ r') {α : ZMod r → ℕ} {α' : ZMod r' → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hα' : ∀ i, 2 ≤ α' i) {n : ZMod r' → Fin 3 → ℝ}
    (hn : IsMirrorSystem form (cycleCoxeter hr' α' hα') n)
    (hxn : ∃ x, x ∈ chamber form n ∧ x ∈ future)
    (φ : (cycleCoxeter hr α hα).Group ≃* (cycleCoxeter hr' α' hα').Group)
    {m v : ZMod r → Fin 3 → ℝ} {k : ZMod r → ℕ} (hpoly : IsConvexPolygon α m v k)
    (hk : ∀ i, k i = 1)
    (hrep : ∀ i, hn.rep (φ ((cycleCoxeter hr α hα).simple i)) = reflect form (m i))
    (hrefl : ∀ i, ∃ g b, φ ((cycleCoxeter hr α hα).simple i) =
      g * (cycleCoxeter hr' α' hα').simple b * g⁻¹)
    (hrefl' : ∀ b, ∃ a i, φ.symm ((cycleCoxeter hr' α' hα').simple b) =
      a * (cycleCoxeter hr α hα).simple i * a⁻¹) :
    ∃ (w : (cycleCoxeter hr' α' hα').Group) (σ : ZMod r ≃ ZMod r'),
      (∀ i, hn.rep w (m i) = n (σ i)) ∧
      (∀ i, φ ((cycleCoxeter hr α hα).simple i) =
        w⁻¹ * (cycleCoxeter hr' α' hα').simple (σ i) * w) ∧
      r = r' ∧ ∃ a : ZMod r', (∀ j : ℕ, σ j = a + j ∧ α' (a + j) = α j) ∨
        ∀ j : ℕ, σ j = a - j ∧ α' (a - j - 1) = α j := by
  obtain ⟨w, σ, h1, h2, h3⟩ := exists_conj (hpoly.isMirrorSystem hr hα hk) hn
    (hpoly.exists_mem_chamber hr) hxn φ hrep hrefl hrefl'
  exact ⟨w, σ, h1, h2, exists_dihedral hr hr' hα hα' σ h3⟩

end PolygonPlane

end
