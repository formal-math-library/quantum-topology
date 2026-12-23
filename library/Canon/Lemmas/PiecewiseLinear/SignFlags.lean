import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Derived complexes of cells cut out by affine functionals

Finitely many affine functionals cut a vector space into cells, on each of which every functional
has one sign.  Choose a point in each cell of a bounded closed union of cells.  The simplices with
vertices at the points of a chain of cells, each a face of the next, form a simplicial complex with
this union as its polyhedron.

## Main results

* `PiecewiseLinear.exists_complex_of_signLE`: the complex.
-/

open Geometry Finset

namespace PiecewiseLinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The cell of `x` is a face of the cell of `y`: a functional that is positive or negative at `x`
has the same sign at `y`. -/
def SignLE (Λ : Finset (V →ᵃ[ℝ] ℝ)) (x y : V) : Prop :=
  ∀ ℓ ∈ Λ, (0 < ℓ x → 0 < ℓ y) ∧ (ℓ x < 0 → ℓ y < 0)

variable {Λ : Finset (V →ᵃ[ℝ] ℝ)} {x y z : V} {X Z : Set V} {C C' : Finset V}

/-- A cell is a face of itself. -/
theorem SignLE.refl (x : V) : SignLE Λ x x := fun _ _ => ⟨id, id⟩

/-- A face of a face is a face. -/
theorem SignLE.trans (h : SignLE Λ x y) (h' : SignLE Λ y z) : SignLE Λ x z := fun ℓ hℓ =>
  ⟨fun hx => (h' ℓ hℓ).1 ((h ℓ hℓ).1 hx), fun hx => (h' ℓ hℓ).2 ((h ℓ hℓ).2 hx)⟩

/-- Points at which the functionals have the same signs lie in the same cell. -/
theorem SignLE.of_sign_eq (h : ∀ ℓ ∈ Λ, SignType.sign (ℓ x) = SignType.sign (ℓ y)) :
    SignLE Λ x y := fun ℓ hℓ => by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h ℓ hℓ]
  exact ⟨id, id⟩

/-- Cells that are faces of each other are equal. -/
theorem SignLE.sign_eq (h : SignLE Λ x y) (h' : SignLE Λ y x) {ℓ : V →ᵃ[ℝ] ℝ} (hℓ : ℓ ∈ Λ) :
    SignType.sign (ℓ x) = SignType.sign (ℓ y) := by
  rcases lt_trichotomy (ℓ x) 0 with hx | hx | hx
  · rw [sign_neg hx, sign_neg ((h ℓ hℓ).2 hx)]
  · rw [hx, eq_comm, sign_zero, sign_eq_zero_iff]
    exact le_antisymm (not_lt.1 fun hy => hx.not_gt ((h' ℓ hℓ).1 hy))
      (not_lt.1 fun hy => hx.not_lt ((h' ℓ hℓ).2 hy))
  · rw [sign_pos hx, sign_pos ((h ℓ hℓ).1 hx)]

/-- **Representatives.**  If every cell of `X` has a point in `A`, then finitely many points of `A`
are one in each cell of `X`. -/
theorem exists_representatives {A : Set V}
    (hA : ∀ x ∈ X, ∃ z ∈ A, ∀ ℓ ∈ Λ, SignType.sign (ℓ z) = SignType.sign (ℓ x)) :
    ∃ Z ⊆ A, Z.Finite ∧ (∀ x ∈ X, ∃ z ∈ Z, SignLE Λ z x ∧ SignLE Λ x z) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, SignLE Λ a b → SignLE Λ b a → a = b := by
  let σ : V → Λ → SignType := fun x ℓ => SignType.sign (ℓ.1 x)
  have hσ {x : V} (hx : x ∈ X) : ∃ z ∈ A, σ z = σ x := by
    obtain ⟨z, hz, h⟩ := hA x hx
    exact ⟨z, hz, funext fun ℓ => h ℓ ℓ.2⟩
  choose! c hcA hc using fun v (hv : v ∈ σ '' X) => show ∃ z ∈ A, σ z = v by
    obtain ⟨x, hx, rfl⟩ := hv
    exact hσ hx
  refine ⟨c '' (σ '' X), Set.image_subset_iff.2 hcA, (Set.toFinite _).image c, fun x hx => ?_, ?_⟩
  · have h := congrFun (hc _ (Set.mem_image_of_mem σ hx))
    exact ⟨_, Set.mem_image_of_mem c (Set.mem_image_of_mem σ hx),
      .of_sign_eq fun ℓ hℓ => h ⟨ℓ, hℓ⟩, .of_sign_eq fun ℓ hℓ => (h ⟨ℓ, hℓ⟩).symm⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h h'
    rw [← hc v hv, ← hc v' hv', show σ (c v) = σ (c v') from funext fun ℓ => h.sign_eq h' ℓ.2]

/-- **Existence.**  Every point of a bounded closed union of cells lies in the simplex at a chain of
chosen points. -/
theorem exists_chain (hX : ∀ y ∈ X, ∀ x, SignLE Λ x y → x ∈ X)
    (hray : ∀ x ∈ X, ∀ u : V, u ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∉ X)
    (hZ : ∀ x ∈ X, ∃ z ∈ Z, SignLE Λ z x ∧ SignLE Λ x z) (hx : x ∈ X) :
    ∃ C : Finset V, (C : Set V) ⊆ Z ∧ (∀ a ∈ C, ∀ b ∈ C, SignLE Λ a b ∨ SignLE Λ b a) ∧
      (∀ a ∈ C, SignLE Λ a x) ∧ x ∈ convexHull ℝ (C : Set V) := by
  classical
  induction hn : (Λ.filter fun ℓ => ℓ x ≠ 0).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  obtain ⟨z, hz, hzx, hxz⟩ := hZ x hx
  by_cases hne : x = z
  · exact ⟨{z}, by simpa, by simpa using SignLE.refl z, by simpa, by simp [hne]⟩
  have hline (t : ℝ) (ℓ : V →ᵃ[ℝ] ℝ) : ℓ (x + t • (x - z)) = ℓ x - t * (ℓ z - ℓ x) := by
    have h1 := congrFun ℓ.decomp x
    have h2 := congrFun ℓ.decomp z
    have h3 := congrFun ℓ.decomp (x + t • (x - z))
    simp only [Pi.add_apply, map_add, map_smul, map_sub, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3]
    ring
  have h0 {ℓ : V →ᵃ[ℝ] ℝ} (hℓ : ℓ ∈ Λ) (h : ℓ x = 0) : ℓ z = 0 := by
    rw [← sign_eq_zero_iff, hzx.sign_eq hxz hℓ, h, sign_zero]
  -- the functionals that grow towards the chosen point
  let S := Λ.filter fun ℓ => 0 < ℓ x * (ℓ z - ℓ x)
  have hS : S.Nonempty := by
    by_contra hS
    obtain ⟨t, ht, hout⟩ := hray x hx (x - z) (sub_ne_zero.2 hne)
    refine hout (hX x hx _ fun ℓ hℓ => ?_)
    have h : ℓ x * (ℓ z - ℓ x) ≤ 0 := not_lt.1 fun h => hS ⟨ℓ, mem_filter.2 ⟨hℓ, h⟩⟩
    rw [hline]
    rcases lt_trichotomy (ℓ x) 0 with h' | h' | h'
    · have : 0 ≤ ℓ z - ℓ x := by nlinarith
      exact ⟨fun h => absurd h (by nlinarith), fun _ => h'⟩
    · simp [h', h0 hℓ h']
    · have : ℓ z - ℓ x ≤ 0 := by nlinarith
      exact ⟨fun _ => h', fun h => absurd h (by nlinarith)⟩
  obtain ⟨ℓ₀, hℓ₀, hmin⟩ := S.exists_min_image (fun ℓ => ℓ x / (ℓ z - ℓ x)) hS
  obtain ⟨hΛ₀, hpos₀⟩ := mem_filter.1 hℓ₀
  have hd : ℓ₀ z - ℓ₀ x ≠ 0 := right_ne_zero_of_mul hpos₀.ne'
  set t := ℓ₀ x / (ℓ₀ z - ℓ₀ x) with ht
  have ht0 : 0 < t := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos₀ with h | h
    exacts [div_pos h.1 h.2, div_pos_of_neg_of_neg h.1 h.2]
  set y := x + t • (x - z) with hy
  have hyx : SignLE Λ y x := fun ℓ hℓ => by
    rw [hline]
    rcases lt_trichotomy (ℓ x) 0 with h' | h' | h'
    · refine ⟨fun h => absurd h (not_lt.2 ?_), fun _ => h'⟩
      by_cases hS' : 0 < ℓ x * (ℓ z - ℓ x)
      · have hneg : ℓ z - ℓ x < 0 := by nlinarith
        have := (le_div_iff_of_neg hneg).1 (hmin ℓ (mem_filter.2 ⟨hℓ, hS'⟩))
        linarith
      · have : 0 ≤ ℓ z - ℓ x := by nlinarith
        nlinarith
    · simp [h', h0 hℓ h']
    · refine ⟨fun _ => h', fun h => absurd h (not_lt.2 ?_)⟩
      by_cases hS' : 0 < ℓ x * (ℓ z - ℓ x)
      · have hpos : 0 < ℓ z - ℓ x := by nlinarith
        have := (le_div_iff₀ hpos).1 (hmin ℓ (mem_filter.2 ⟨hℓ, hS'⟩))
        linarith
      · have : ℓ z - ℓ x ≤ 0 := by nlinarith
        nlinarith
  have hy₀ : ℓ₀ y = 0 := by rw [hline, ht, div_mul_cancel₀ _ hd, sub_self]
  have hlt : (Λ.filter fun ℓ => ℓ y ≠ 0).card < n := by
    rw [← hn]
    refine card_lt_card ((ssubset_iff_of_subset fun ℓ hℓ => ?_).2
      ⟨ℓ₀, mem_filter.2 ⟨hΛ₀, left_ne_zero_of_mul hpos₀.ne'⟩, fun h => (mem_filter.1 h).2 hy₀⟩)
    obtain ⟨hℓ, h⟩ := mem_filter.1 hℓ
    refine mem_filter.2 ⟨hℓ, ?_⟩
    rcases lt_or_gt_of_ne h with h | h
    exacts [((hyx ℓ hℓ).2 h).ne, ((hyx ℓ hℓ).1 h).ne']
  obtain ⟨C, hCZ, hC, hCy, hyC⟩ := ih _ hlt (hX x hx y hyx) rfl
  have hCz : ∀ a ∈ C, SignLE Λ a z := fun a ha => ((hCy a ha).trans hyx).trans hxz
  refine ⟨insert z C, ?_, ?_, ?_, ?_⟩
  · rw [coe_insert]
    exact Set.insert_subset hz hCZ
  · refine (forall_mem_insert _ _ _).2 ⟨(forall_mem_insert _ _ _).2 ⟨Or.inl (.refl z), fun b hb =>
      Or.inr (hCz b hb)⟩, fun a ha => (forall_mem_insert _ _ _).2 ⟨Or.inl (hCz a ha), hC a ha⟩⟩
  · exact (forall_mem_insert _ _ _).2 ⟨hzx, fun a ha => (hCy a ha).trans hyx⟩
  · have h1 : y ∈ convexHull ℝ ((insert z C : Finset V) : Set V) :=
      convexHull_mono (coe_subset.2 (subset_insert z C)) hyC
    have h2 : z ∈ convexHull ℝ ((insert z C : Finset V) : Set V) :=
      subset_convexHull ℝ _ (mem_insert_self z C)
    have h3 : x = (1 + t)⁻¹ • y + ((1 + t)⁻¹ * t) • z := by
      rw [hy]
      match_scalars <;> field_simp
      ring
    rw [h3]
    exact convex_convexHull ℝ _ h1 h2 (by positivity) (by positivity) (by field_simp)

/-- A chain has a greatest member. -/
theorem exists_greatest (hne : C.Nonempty)
    (hC : ∀ a ∈ C, ∀ b ∈ C, SignLE Λ a b ∨ SignLE Λ b a) : ∃ a ∈ C, ∀ b ∈ C, SignLE Λ b a := by
  induction hne using Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simpa using SignLE.refl a⟩
  | cons a C ha hne ih =>
    obtain ⟨m, hm, hmax⟩ := ih fun b hb c hc => hC b (mem_cons_of_mem hb) c (mem_cons_of_mem hc)
    rcases hC a (mem_cons_self a C) m (mem_cons_of_mem hm) with h | h
    · exact ⟨m, mem_cons_of_mem hm, (forall_mem_cons _ _).2 ⟨h, hmax⟩⟩
    · exact ⟨a, mem_cons_self a C,
        (forall_mem_cons _ _).2 ⟨.refl a, fun b hb => (hmax b hb).trans h⟩⟩

/-- An affine functional at a weighted sum. -/
theorem sum_mul_affine (ℓ : V →ᵃ[ℝ] ℝ) (C : Finset V) (w : V → ℝ) :
    ∑ a ∈ C, w a * ℓ a = ℓ.linear (∑ a ∈ C, w a • a) + (∑ a ∈ C, w a) * ℓ 0 := by
  have h (a : V) : ℓ a = ℓ.linear a + ℓ 0 := congrFun ℓ.decomp a
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [h a, map_smul, smul_eq_mul, mul_add]

omit [AddCommGroup V] [Module ℝ V] in
/-- A positive weighted sum has a positive member. -/
theorem exists_pos_of_sum_pos {w f : V → ℝ} (hw : ∀ b ∈ C, 0 ≤ w b)
    (h : 0 < ∑ b ∈ C, w b * f b) : ∃ b ∈ C, 0 < f b := by
  by_contra! h'
  exact h.not_ge (sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (hw b hb) (h' b hb))

/-- The greatest member of a chain is determined by a weighted sum over it; one half of this. -/
theorem greatest_le {a a' : V} {w w' : V → ℝ} (ha : a ∈ C) (htop : ∀ b ∈ C, SignLE Λ b a)
    (htop' : ∀ b ∈ C', SignLE Λ b a') (hw : ∀ b ∈ C, 0 < w b) (hw' : ∀ b ∈ C', 0 < w' b)
    (hsum : ∑ b ∈ C, w b = ∑ b ∈ C', w' b) (hpoint : ∑ b ∈ C, w b • b = ∑ b ∈ C', w' b • b) :
    SignLE Λ a a' := by
  have key (ℓ : V →ᵃ[ℝ] ℝ) (h : ∀ b ∈ C, ℓ b < 0 → ℓ a < 0) (h' : ∀ b ∈ C', 0 < ℓ b → 0 < ℓ a')
      (hpos : 0 < ℓ a) : 0 < ℓ a' := by
    have h1 : 0 < ∑ b ∈ C', w' b * ℓ b := by
      rw [sum_mul_affine, ← hsum, ← hpoint, ← sum_mul_affine]
      exact sum_pos' (fun b hb => mul_nonneg (hw b hb).le
        (not_lt.1 fun hb' => hpos.not_gt (h b hb hb'))) ⟨a, ha, mul_pos (hw a ha) hpos⟩
    obtain ⟨b, hb, hb'⟩ := exists_pos_of_sum_pos (fun b hb => (hw' b hb).le) h1
    exact h' b hb hb'
  refine fun ℓ hℓ => ⟨key ℓ (fun b hb => (htop b hb ℓ hℓ).2) fun b hb => (htop' b hb ℓ hℓ).1, ?_⟩
  simpa using key (-ℓ) (by simpa using fun b hb => (htop b hb ℓ hℓ).1)
    (by simpa using fun b hb => (htop' b hb ℓ hℓ).2)

/-- **Uniqueness.**  Chains of chosen points with equal positive weighted sums and equal total
weights are equal, and so are the weights. -/
theorem weights_unique (hZ : ∀ a ∈ Z, ∀ b ∈ Z, SignLE Λ a b → SignLE Λ b a → a = b)
    (hCZ : (C : Set V) ⊆ Z) (hCZ' : (C' : Set V) ⊆ Z)
    (hC : ∀ a ∈ C, ∀ b ∈ C, SignLE Λ a b ∨ SignLE Λ b a)
    (hC' : ∀ a ∈ C', ∀ b ∈ C', SignLE Λ a b ∨ SignLE Λ b a) {w w' : V → ℝ}
    (hw : ∀ b ∈ C, 0 < w b) (hw' : ∀ b ∈ C', 0 < w' b) (hsum : ∑ b ∈ C, w b = ∑ b ∈ C', w' b)
    (hpoint : ∑ b ∈ C, w b • b = ∑ b ∈ C', w' b • b) : C = C' ∧ ∀ a ∈ C, w a = w' a := by
  classical
  induction hn : C.card + C'.card using Nat.strong_induction_on generalizing C C' w w' with
  | _ n ih =>
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rcases C'.eq_empty_or_nonempty with rfl | hne'
    · simp
    · exact absurd hsum (by simpa using (sum_pos hw' hne').ne)
  have hne' : C'.Nonempty := nonempty_iff_ne_empty.2 fun h => by
    subst h
    exact absurd hsum (by simpa using (sum_pos hw hne).ne')
  obtain ⟨a, ha, htop⟩ := exists_greatest hne hC
  obtain ⟨a', ha', htop'⟩ := exists_greatest hne' hC'
  obtain rfl : a = a' := hZ a (hCZ ha) a' (hCZ' ha') (greatest_le ha htop htop' hw hw' hsum hpoint)
    (greatest_le ha' htop' htop hw' hw hsum.symm hpoint.symm)
  wlog hle : w a ≤ w' a generalizing C C' w w'
  · obtain ⟨h1, h2⟩ := this hCZ' hCZ hC' hC hw' hw hsum.symm hpoint.symm (by rwa [add_comm]) hne'
      hne ha' htop' ha htop (le_of_not_ge hle)
    exact ⟨h1.symm, fun b hb => (h2 b (h1 ▸ hb)).symm⟩
  have hE : ((C.erase a : Finset V) : Set V) ⊆ Z := (coe_subset.2 (erase_subset a C)).trans hCZ
  have hE' : ∀ b ∈ C.erase a, ∀ c ∈ C.erase a, SignLE Λ b c ∨ SignLE Λ c b := fun b hb c hc =>
    hC b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hEw : ∀ b ∈ C.erase a, 0 < w b := fun b hb => hw b (mem_of_mem_erase hb)
  rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ ha'] at hsum hpoint
  have hcard : (C.erase a).card < C.card := card_erase_lt_of_mem ha
  rcases hle.lt_or_eq with hlt | heq
  · -- a smaller weight would leave a chain without `a`
    set u := Function.update w' a (w' a - w a) with hu
    have hua : u a = w' a - w a := Function.update_self ..
    have hub : ∀ b ∈ C'.erase a, u b = w' b := fun b hb =>
      Function.update_of_ne (ne_of_mem_erase hb) ..
    have h := ih _ (by omega) hE hCZ' hE' hC' (w := w) (w' := u) hEw (fun b hb => ?_) ?_ ?_ rfl
    · exact absurd (h.1 ▸ ha') (notMem_erase a C)
    · rcases eq_or_ne b a with rfl | hba
      · rwa [hua, sub_pos]
      · exact hub b (mem_erase.2 ⟨hba, hb⟩) ▸ hw' b hb
    · rw [← add_sum_erase _ _ ha', hua, sum_congr rfl hub]
      linarith
    · have hs : ∑ b ∈ C'.erase a, u b • b = ∑ b ∈ C'.erase a, w' b • b :=
        sum_congr rfl fun b hb => by rw [hub b hb]
      rw [← add_sum_erase _ _ ha', hua, hs, sub_smul, sub_add_eq_add_sub, ← hpoint,
        add_sub_cancel_left]
  · rw [heq] at hsum hpoint
    have h := ih _ (by
        have := card_erase_lt_of_mem ha'
        omega) hE ((coe_subset.2 (erase_subset a C')).trans hCZ') hE'
      (fun b hb c hc => hC' b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)) hEw
      (fun b hb => hw' b (mem_of_mem_erase hb)) (add_left_cancel hsum) (add_left_cancel hpoint) rfl
    refine ⟨by rw [← insert_erase ha, h.1, insert_erase ha'], fun b hb => ?_⟩
    rcases eq_or_ne b a with rfl | hba
    exacts [heq, h.2 b (mem_erase.2 ⟨hba, hb⟩)]

/-- **The derived complex.**  Choose one point in each cell of a bounded closed union `X` of cells.
The chains of chosen points are the simplices of a complex with polyhedron `X`. -/
theorem exists_complex_of_signLE (hX : ∀ y ∈ X, ∀ x, SignLE Λ x y → x ∈ X)
    (hray : ∀ x ∈ X, ∀ u : V, u ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∉ X) (hZX : Z ⊆ X)
    (hZ : ∀ x ∈ X, ∃ z ∈ Z, SignLE Λ z x ∧ SignLE Λ x z)
    (hinj : ∀ a ∈ Z, ∀ b ∈ Z, SignLE Λ a b → SignLE Λ b a → a = b) :
    ∃ K : SimplicialComplex ℝ V, K.space = X ∧ ∀ C, C ∈ K.faces ↔ C.Nonempty ∧ (C : Set V) ⊆ Z ∧
      ∀ a ∈ C, ∀ b ∈ C, SignLE Λ a b ∨ SignLE Λ b a := by
  classical
  refine ⟨{
    faces := {C | C.Nonempty ∧ (C : Set V) ⊆ Z ∧ ∀ a ∈ C, ∀ b ∈ C, SignLE Λ a b ∨ SignLE Λ b a}
    isRelLowerSet_faces := fun C hC => ⟨hC.1, fun D hD hne => ⟨hne,
      (coe_subset.2 hD).trans hC.2.1, fun a ha b hb => hC.2.2 a (hD ha) b (hD hb)⟩⟩
    indep := ?_
    inter_subset_convexHull := ?_ }, ?_, fun C => Iff.rfl⟩
  · rintro C ⟨-, hCZ, hC⟩
    refine affineIndependent_iff.2 fun s w h0 h1 a ha => ?_
    let D : Finset V := s.map (Function.Embedding.subtype _)
    have hD : D ⊆ C := fun v hv => by
      obtain ⟨b, -, rfl⟩ := mem_map.1 hv
      exact b.2
    let u : V → ℝ := fun v => if h : v ∈ C then w ⟨v, h⟩ else 0
    have hu (b : C) : u b = w b := dif_pos b.2
    let m : ℝ := 1 + ∑ b ∈ s, |w b|
    have hm : 0 < m := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
    have hch : ∀ b ∈ D, ∀ c ∈ D, SignLE Λ b c ∨ SignLE Λ c b := fun b hb c hc =>
      hC b (hD hb) c (hD hc)
    have h := (weights_unique hinj ((coe_subset.2 hD).trans hCZ) ((coe_subset.2 hD).trans hCZ) hch
      hch (w := fun v => u v + m) (w' := fun _ => m) (fun b hb => ?_) (fun _ _ => hm) ?_ ?_).2 a
      (mem_map_of_mem _ ha)
    · simpa [hu] using h
    · obtain ⟨b, hbs, rfl⟩ := mem_map.1 hb
      have := single_le_sum (fun i _ => abs_nonneg (w i)) hbs
      have := neg_abs_le (w b)
      simp only [Function.Embedding.subtype_apply, hu, m]
      linarith
    · simp [D, sum_add_distrib, hu, h0]
    · simp [D, sum_add_distrib, add_smul, hu, h1]
  · rintro C C' ⟨-, hCZ, hC⟩ ⟨-, hCZ', hC'⟩ x ⟨hx, hx'⟩
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨w', hw', hw1', hww⟩ := Finset.mem_convexHull'.1 hx'
    have hf {D : Finset V} {w : V → ℝ} : ∑ b ∈ D.filter (w · ≠ 0), w b • b = ∑ b ∈ D, w b • b :=
      sum_filter_of_ne fun b _ h h0 => h (by rw [h0, zero_smul])
    obtain ⟨h, -⟩ := weights_unique hinj ((coe_subset.2 (filter_subset (w · ≠ 0) C)).trans hCZ)
      ((coe_subset.2 (filter_subset (w' · ≠ 0) C')).trans hCZ')
      (fun b hb c hc => hC b (mem_of_mem_filter b hb) c (mem_of_mem_filter c hc))
      (fun b hb c hc => hC' b (mem_of_mem_filter b hb) c (mem_of_mem_filter c hc))
      (fun b hb => (hw b (mem_of_mem_filter b hb)).lt_of_ne' (mem_filter.1 hb).2)
      (fun b hb => (hw' b (mem_of_mem_filter b hb)).lt_of_ne' (mem_filter.1 hb).2)
      (by rw [sum_filter_ne_zero, sum_filter_ne_zero, hw1, hw1']) (by rw [hf, hf, hww])
    rw [← coe_inter]
    refine convexHull_mono (coe_subset.2 (subset_inter (filter_subset (w · ≠ 0) C)
      (h ▸ filter_subset (w' · ≠ 0) C'))) (Finset.mem_convexHull'.2 ⟨w, fun b hb =>
        hw b (mem_of_mem_filter b hb), by rw [sum_filter_ne_zero, hw1], hf⟩)
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨C, ⟨hne, hCZ, hC⟩, hxC⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxC
      obtain ⟨a, ha, htop⟩ := exists_greatest hne hC
      have hℓ (ℓ : V →ᵃ[ℝ] ℝ) : ℓ (∑ b ∈ C, w b • b) = ∑ b ∈ C, w b * ℓ b := by
        rw [sum_mul_affine, hw1, one_mul]
        exact congrFun ℓ.decomp _
      refine hX a (hZX (hCZ ha)) _ fun ℓ hΛ => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨b, hb, hb'⟩ := exists_pos_of_sum_pos hw (hℓ ℓ ▸ h)
        exact (htop b hb ℓ hΛ).1 hb'
      · obtain ⟨b, hb, hb'⟩ := exists_pos_of_sum_pos hw (f := fun b => -ℓ b)
          (by simpa [hℓ] using h)
        exact (htop b hb ℓ hΛ).2 (neg_pos.1 hb')
    · obtain ⟨C, hCZ, hC, -, hxC⟩ := exists_chain hX hray hZ hx
      exact SimplicialComplex.mem_space_iff.2 ⟨C,
        ⟨coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxC⟩), hCZ, hC⟩, hxC⟩

end PiecewiseLinear
