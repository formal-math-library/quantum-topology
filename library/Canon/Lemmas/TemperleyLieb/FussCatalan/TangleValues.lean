/-
Values of small tangles under doubling.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleOperations

/-!
# Values of small tangles under doubling

In the colour `i` the generator with `r` nested arcs at the boundary of two blocks is the tangle
`E` when the arcs reach the colour `i` there and the identity otherwise. So the tangle `E j` has
the generator with all `k` arcs as value, the closures of the generators at an edge are
multiples of the unit, and for two colours every generator with one arc is the value of a tangle
on one box labelled by the first of them.

* `TemperleyLiebB.FussCatalan.tangleMap_jonesE`;
* `TemperleyLiebB.FussCatalan.tangleMap_closeRight_blockGen`, `tangleMap_capLeft_blockGen`;
* `TemperleyLiebB.FussCatalan.tangleMap_box_blockGen_of_odd`,
  `tangleMap_rotated_blockGen_of_even`.
-/

namespace PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The identity applied to a block of letters is the identity. -/
theorem locAt_id_apply (p m : ℕ) {n : ℕ} (h : p + m ≤ n) {x : W K I} (hx : x ∈ Deg K I n) :
    locAt p m LinearMap.id x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split p m w (by omega)
    rw [wd_append, wd_append, locAt_wd_mul p m _ u v t hu hv, LinearMap.id_apply]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, hy]

/-- A cup above a cap at the same place acts on two letters. -/
theorem wordOp_cup_cap_apply {L : ℕ → Type u}
    (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) (p : ℕ) {n : ℕ} (h : p + 2 ≤ n)
    {x : W K I} (hx : x ∈ Deg K I n) :
    wordOp τ [(p, Sum.inl false), (p, Sum.inl true)] x =
      locAt p 2 (cupOp ∘ₗ capOp) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split p 2 w (by omega)
    rw [wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply,
      sliceOp_cap, sliceOp_cup, wd_append, wd_append, locAt_wd_mul p 2 capOp u v t hu hv,
      locAt_mul p 0 cupOp (wd_mem_Deg' hu) (mapsDeg_capOp v hv),
      locAt_wd_mul p 2 _ u v t hu hv, LinearMap.comp_apply]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

end PlanarAlgebraB.WordCalc

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

universe u

variable {k : ℕ} [NeZero k]

/-- The diagram of the generator with `r` nested arcs at the boundary of two blocks. -/
def blockDiagram (n j r : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) : AdmissibleDiagram k n :=
  have hle : j * k + k ≤ n * k := Nat.succ_mul j k ▸ Nat.mul_le_mul_right k hjn
  have hjk : r ≤ j * k := hr.trans (Nat.le_mul_of_pos_left k hj)
  have he : j * k - r + (r + r) + (n * k - (j * k + r)) = n * k := by omega
  ColouredDiagram.cast he he ⟨_, isColoured_blockDiagram hj hr _⟩

/-- The generator is the basis vector of its diagram. -/
theorem blockGen_eq_basis {K : Type u} [CommRing K] (a : Fin k → K) (n j r : ℕ) (hj : 1 ≤ j)
    (hjn : j < n) (hr : r ≤ k) :
    blockGen a n j r hj hjn hr = basis K a n (blockDiagram n j r hj hjn hr) :=
  rfl

namespace ColourModel

/-- The colour `i` is among the first `r` places of the block `j`. -/
def Inside (i : Fin k) (j r : ℕ) : Prop :=
  ∃ s < r, colour k (j * k + s) = i

variable (i : Fin k)

/-- The colour is inside when the arcs fill the block. -/
theorem inside_self (j : ℕ) : Inside i j k := by
  obtain ⟨r, hr, h⟩ := exists_colour_eq i j
  exact ⟨r, hr, h⟩

/-- Two letters: a cup above a cap. -/
theorem toMat_cupOp_comp_capOp (γ δ : Fin 2 → Bool) :
    toMat 2 2 ((cupOp ∘ₗ capOp : W ℤ Bool →ₗ[ℤ] W ℤ Bool)) γ δ =
      if δ 0 = δ 1 ∧ γ 0 = γ 1 then 1 else 0 := by
  rw [toMat_apply, LinearMap.comp_apply]
  simp only [List.ofFn_succ, List.ofFn_zero]
  rw [capOp_wd_pair]
  cases h0 : δ 0 <;> cases h1 : δ 1 <;> cases h2 : γ 0 <;> cases h3 : γ 1 <;>
    simp_all [cupOp_one, pairElt, cf_add, cf_wd, cf_zero]

/-- The relation of a generator diagram, in terms of places. -/
theorem rel_blockDiagram {n j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) (X Y : ℕ → Bool) :
    Rel (blockDiagram n j r hj hjn hr).1 X Y ↔
      (∀ t < n * k, t < j * k - r ∨ j * k + r ≤ t → X t = Y t) ∧
        ∀ s < r, X (j * k - 1 - s) = X (j * k + s) ∧ Y (j * k - 1 - s) = Y (j * k + s) := by
  have hle : j * k + k ≤ n * k := Nat.succ_mul j k ▸ Nat.mul_le_mul_right k hjn
  have hjk : r ≤ j * k := hr.trans (Nat.le_mul_of_pos_left k hj)
  unfold blockDiagram
  rw [rel_cast, rel_tensor, rel_tensor, rel_id, rel_id]
  have hn : ∀ X Y : ℕ → Bool, Rel (Diagram.nestedArcs r) X Y ↔
      ∀ s < r, X (r - 1 - s) = X (r + s) ∧ Y (r - 1 - s) = Y (r + s) := by
    intro X Y
    constructor
    · intro h s hs
      have h1 := h (Sum.inl ⟨r + s, by omega⟩)
      have h2 := h (Sum.inr ⟨r + s, by omega⟩)
      simp only [Diagram.nestedArcs, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        colRestr, Fin.val_rev] at h1 h2
      rw [show r + r - (r + s + 1) = r - 1 - s by omega] at h1 h2
      exact ⟨h1, h2⟩
    · intro h w
      rcases w with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
        simp only [Diagram.nestedArcs, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
          colRestr, Fin.val_rev] <;>
        rcases Nat.lt_or_ge t r with htr | htr
      · have := (h (r - 1 - t) (by omega)).1
        rw [show r - 1 - (r - 1 - t) = t by omega] at this
        rw [show r + r - (t + 1) = r + (r - 1 - t) by omega, this]
      · have := (h (t - r) (by omega)).1
        rw [show r + (t - r) = t by omega] at this
        rw [show r + r - (t + 1) = r - 1 - (t - r) by omega, this]
      · have := (h (r - 1 - t) (by omega)).2
        rw [show r - 1 - (r - 1 - t) = t by omega] at this
        rw [show r + r - (t + 1) = r + (r - 1 - t) by omega, this]
      · have := (h (t - r) (by omega)).2
        rw [show r + (t - r) = t by omega] at this
        rw [show r + r - (t + 1) = r - 1 - (t - r) by omega, this]
  rw [hn]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun t ht hto => ?_, fun s hs => ?_⟩
    · rcases hto with hto | hto
      · exact h1 t hto
      · have := h3 (t - (j * k + r)) (by omega)
        rwa [show j * k - r + (r + r) + (t - (j * k + r)) = t by omega] at this
    · have := h2 s hs
      rwa [show j * k - r + (r - 1 - s) = j * k - 1 - s by omega,
        show j * k - r + (r + s) = j * k + s by omega] at this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun t ht => h1 t (by omega) (Or.inl ht), fun s hs => ?_⟩, fun t ht => ?_⟩
    · rw [show j * k - r + (r - 1 - s) = j * k - 1 - s by omega,
        show j * k - r + (r + s) = j * k + s by omega]
      exact h2 s hs
    · exact h1 _ (by omega) (Or.inr (by omega))

/-- In a colour that the arcs do not reach a generator is the identity. -/
theorem mat_blockDiagram_of_not_inside {n j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k)
    (h : ¬ Inside i j r) : mat i n n (blockDiagram n j r hj hjn hr).1 = 1 := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [← mat_id i n]
  ext α β
  refine if_congr ?_ rfl rfl
  rw [rel_blockDiagram, rel_id]
  have houter : ∀ s < r, ∀ Z : ℕ → Bool,
      ext i Z (j * k - 1 - s) = false ∧ ext i Z (j * k + s) = false := by
    intro s hs Z
    have h1 : colour k (j * k + s) ≠ i := fun hc => h ⟨s, hs, hc⟩
    have h2 : colour k (j * k - 1 - s) ≠ i := by rwa [colour_mirror hj (by omega : s < k)]
    exact ⟨if_neg h2, if_neg h1⟩
  constructor
  · rintro ⟨h1, -⟩ t ht
    by_cases hto : t < j * k - r ∨ j * k + r ≤ t
    · exact h1 t ht hto
    · rcases Nat.lt_or_ge t (j * k) with htj | htj
      · obtain ⟨h3, -⟩ := houter (j * k - 1 - t) (by omega) (colExt β)
        obtain ⟨h4, -⟩ := houter (j * k - 1 - t) (by omega) (colExt α)
        rw [show j * k - 1 - (j * k - 1 - t) = t by omega] at h3 h4
        rw [h3, h4]
      · obtain ⟨-, h3⟩ := houter (t - j * k) (by omega) (colExt β)
        obtain ⟨-, h4⟩ := houter (t - j * k) (by omega) (colExt α)
        rw [show j * k + (t - j * k) = t by omega] at h3 h4
        rw [h3, h4]
  · intro h1
    refine ⟨fun t ht _ => h1 t ht, fun s hs => ?_⟩
    simp only [(houter s hs _).1, (houter s hs _).2, and_self]

/-- In a colour that the arcs reach a generator is a cup above a cap on two blocks. -/
theorem mat_blockDiagram_of_inside {n j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k)
    (h : Inside i j r) : mat i n n (blockDiagram n j r hj hjn hr).1 =
      toMat n n (locAt (j - 1) 2 (cupOp ∘ₗ capOp : W ℤ Bool →ₗ[ℤ] W ℤ Bool)) := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = p + 2 + q := ⟨n - (p + 2), by omega⟩
  obtain ⟨s₀, hs₀, hc₀⟩ := h
  have hc₁ : colour k ((p + 1) * k - 1 - s₀) = i := by
    rwa [colour_mirror hj (by omega : s₀ < k)]
  have hpk : (p + 1) * k = p * k + k := Nat.succ_mul p k
  ext α β
  have hcomp : MapsDeg (cupOp ∘ₗ capOp : W ℤ Bool →ₗ[ℤ] W ℤ Bool) 2 2 :=
    mapsDeg_cupOp.comp mapsDeg_capOp
  rw [Nat.add_sub_cancel, toMat_locAt hcomp, toMat_cupOp_comp_capOp, ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [rel_blockDiagram]
  have hdiv : ∀ u s, s < k → (u * k + s) / k = u := fun u s hs => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
  -- the place of colour `i` of each of the two middle blocks
  have heR : ∀ Z : ℕ → Bool, ext i Z ((p + 1) * k + s₀) = Z (p + 1) := fun Z => by
    rw [ext_block i Z (p + 1) (by omega), if_pos hc₀]
  have heL : ∀ Z : ℕ → Bool, ext i Z ((p + 1) * k - 1 - s₀) = Z p := fun Z => by
    have e : (p + 1) * k - 1 - s₀ = p * k + (k - 1 - s₀) := by omega
    rw [e, ext_block i Z p (by omega), if_pos (e ▸ hc₁)]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := h2 s₀ hs₀
    rw [heL, heR] at h3 h4
    have hout : ∀ u, u < p + 2 + q → u < p ∨ p + 2 ≤ u → colExt β u = colExt α u := by
      intro u hu hu'
      obtain ⟨s, hs, hc⟩ := exists_colour_eq i u
      have h5 : u * k + s < (p + 2 + q) * k := by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hu)
        rw [Nat.succ_mul] at this
        omega
      have := h1 (u * k + s) h5 (by
        rcases hu' with hu' | hu'
        · left
          have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hu')
          rw [Nat.succ_mul] at this
          omega
        · right
          have := Nat.mul_le_mul_right k hu'
          rw [Nat.succ_mul, hpk] at this
          omega)
      rwa [ext_block i _ u hs, ext_block i _ u hs, if_pos hc, if_pos hc] at this
    exact ⟨⟨fun t ht => hout t (by omega) (Or.inl ht),
      fun t ht => hout _ (by omega) (Or.inr (by omega))⟩, h3, h4⟩
  · rintro ⟨⟨hl, hr'⟩, hb, ha⟩
    refine ⟨fun t ht hto => ?_, fun s hs => ?_⟩
    · unfold ext
      by_cases hc : colour k t = i
      · rw [if_pos hc, if_pos hc]
        have hdm := Nat.div_add_mod t k
        have hm := Nat.mod_lt t hk
        rw [Nat.mul_comm] at hdm
        have htq : t / k < p + 2 + q :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (Nat.mul_comm _ k))
        rcases lt_trichotomy (t / k) p with hu | hu | hu
        · exact hl _ hu
        · have he := colour_injOn_block k (t := t) (t' := (p + 1) * k - 1 - s₀) (by
            rw [hu, show (p + 1) * k - 1 - s₀ = p * k + (k - 1 - s₀) by omega,
              hdiv p _ (by omega)]) (hc.trans hc₁.symm)
          rcases hto with hto | hto <;> omega
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hu) with hu | hu
          · have he := colour_injOn_block k (t := t) (t' := (p + 1) * k + s₀) (by
              rw [← hu, hdiv (p + 1) _ (by omega)]) (hc.trans hc₀.symm)
            rcases hto with hto | hto <;> omega
          · have := hr' (t / k - (p + 2)) (by omega)
            rwa [show p + 2 + (t / k - (p + 2)) = t / k by omega] at this
      · rw [if_neg hc, if_neg hc]
    · have hmir := colour_mirror hj (by omega : s < k)
      by_cases hc : colour k ((p + 1) * k + s) = i
      · obtain rfl : s = s₀ := by
          have he := colour_injOn_block k (t := (p + 1) * k + s) (t' := (p + 1) * k + s₀)
            (by rw [hdiv _ _ (by omega), hdiv _ _ (by omega)]) (hc.trans hc₀.symm)
          omega
        rw [heL, heR, heL, heR]
        exact ⟨hb, ha⟩
      · simp only [ext, hmir, if_neg hc, and_self]

/-- A box labelled by a generator of two blocks, in a colour that its arcs do not reach. -/
theorem sliceOp_blockDiagram_of_not_inside {r : ℕ} (hr : r ≤ k) (h : ¬ Inside i 1 r)
    {p n : ℕ} (hp : p + 2 ≤ n) {x : W ℤ Bool} (hx : x ∈ Deg ℤ Bool n) :
    sliceOp (boxMat i) (p, Sum.inr ⟨2, blockDiagram 2 1 r le_rfl one_lt_two hr⟩) x = x := by
  rw [sliceOp_box]
  have e : locAt p 2 (matOp (boxMat i 2 (blockDiagram 2 1 r le_rfl one_lt_two hr))) =
      locAt p 2 (LinearMap.id : W ℤ Bool →ₗ[ℤ] W ℤ Bool) := by
    refine locAt_congr p 2 fun v hv => ?_
    unfold boxMat
    rw [mat_blockDiagram_of_not_inside i le_rfl one_lt_two hr h, ← toMat_id (K := ℤ) (I := Bool),
      matOp_toMat (MapsDeg.id 2) (wd_mem_Deg' hv)]
  rw [e]
  exact locAt_id_apply p 2 hp hx

/-- A box labelled by a generator of two blocks, in a colour that its arcs reach. -/
theorem sliceOp_blockDiagram_of_inside {r : ℕ} (hr : r ≤ k) (h : Inside i 1 r)
    {p n : ℕ} (hp : p + 2 ≤ n) {x : W ℤ Bool} (hx : x ∈ Deg ℤ Bool n) :
    sliceOp (boxMat i) (p, Sum.inr ⟨2, blockDiagram 2 1 r le_rfl one_lt_two hr⟩) x =
      wordOp (boxMat (k := k) i) [(p, Sum.inl false), (p, Sum.inl true)] x := by
  rw [sliceOp_box, wordOp_cup_cap_apply _ p hp hx]
  have hF : MapsDeg (cupOp ∘ₗ capOp : W ℤ Bool →ₗ[ℤ] W ℤ Bool) 2 2 :=
    mapsDeg_cupOp.comp mapsDeg_capOp
  refine LinearMap.congr_fun (locAt_congr p 2 fun v hv => ?_) x
  have hL : MapsDeg (locAt 0 2 (cupOp ∘ₗ capOp : W ℤ Bool →ₗ[ℤ] W ℤ Bool)) 2 2 := hF.locAt 0 0
  unfold boxMat
  rw [mat_blockDiagram_of_inside i le_rfl one_lt_two hr h, Nat.sub_self,
    matOp_toMat hL (wd_mem_Deg' hv)]
  have e : (wd v : W ℤ Bool) = 1 * wd v * 1 := by rw [one_mul, mul_one]
  conv_lhs => rw [e, locAt_mul 0 2 _ one_mem_Deg (wd_mem_Deg' hv), one_mul, mul_one]

end ColourModel

variable {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- The tangle `E j` has the generator with all arcs as value. -/
theorem tangleMap_jonesE {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    tangleMap a (TangleB.jonesE n j) = blockGen a n j k hj hjn le_rfl := by
  unfold TangleB.jonesE
  rw [dif_pos ⟨hj, Nat.succ_le_of_lt hjn⟩, blockGen_eq_basis]
  have hv : Valid (L := fun j => FussCatalan K a j) false n
      (([Slice.cup (j - 1), Slice.cap (j - 1)] :
        List (Slice fun j => AdmissibleDiagram k j)).map (basisSlice a)) n :=
    valid_cup_cap false (by omega)
  refine (tangleMap_eq_smul_basis a hv (blockDiagram n j k hj hjn le_rfl) (fun _ => 0)
    fun i => ?_).trans (by simp)
  rw [pow_zero, one_smul, mat_blockDiagram_of_inside i hj hjn le_rfl (inside_self i j)]
  exact toMat_congr fun x hx => wordOp_cup_cap_apply _ (j - 1) (by omega) hx

open Classical in
/-- Closing the last string of the generator at the last boundary. -/
theorem tangleMap_closeRight_blockGen {r : ℕ} (hn : 1 ≤ n) (hr : r ≤ k) :
    tangleMap a (TangleB.box (L := fun j => FussCatalan K a j)
        (blockGen a (n + 1) n r hn n.lt_succ_self hr)).closeRight =
      (∏ i, if Inside i n r then 1 else a i) • 1 := by
  rw [blockGen_eq_basis, one_eq_basis_id]
  have hv₀ : Valid false n [Slice.cap n,
      Slice.box 0 (L := fun j => AdmissibleDiagram k j)
        (blockDiagram (n + 1) n r hn n.lt_succ_self hr), Slice.cup n] n := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade,
      and_true]
    omega
  have hv := (valid_basisSlice a).2 hv₀
  refine Eq.trans (congrArg (tangleMap a) (TangleB.ofWord_congr rfl _ hv)) ?_
  refine (tangleMap_eq_smul_basis a hv (ColouredDiagram.id (colour k) _)
    (fun i => if Inside i n r then 0 else 1) fun i => ?_).trans ?_
  swap
  · congr 1
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  simp only [Slice.cap, Slice.cup, Slice.box]
  rw [show ∀ g h : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j), [g, h] = [g] ++ [h] from
    fun _ _ => rfl]
  rw [toMat_closeRight _ (show Wf (n + 1)
      [(0, Sum.inr ⟨n + 1, blockDiagram (n + 1) n r hn n.lt_succ_self hr⟩)] (n + 1) from
    ⟨(Nat.zero_add _).le, by show n + 1 - (n + 1) + (n + 1) = n + 1; omega⟩), toMat_box]
  unfold boxMat
  rw [show (ColouredDiagram.id (colour k) (n * k)).1 = Diagram.id (n * k) from rfl, mat_id]
  by_cases hin : Inside i n r
  · rw [if_pos hin, pow_zero, one_smul, mat_blockDiagram_of_inside i hn n.lt_succ_self hr hin]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 := congrArg (Tensor.eval (boxMat (k := k) i))
      (TangleB.closeRight_jonesE (L := fun j => AdmissibleDiagram k j) (s := false) (j := j))
    rw [Tensor.eval_closeRight, Tensor.eval_one] at h1
    refine Eq.trans (congrArg partialTrace ?_) h1
    unfold TangleB.jonesE
    rw [dif_pos ⟨hn, le_rfl⟩, Tensor.eval_ofWord]
    exact (toMat_congr fun x hx => wordOp_cup_cap_apply _ j (by omega) hx).symm
  · rw [if_neg hin, pow_one, mat_blockDiagram_of_not_inside i hn n.lt_succ_self hr hin]
    ext α β
    rw [partialTrace_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.one_apply]
    by_cases hab : α = β
    · subst hab
      simp
    · rw [if_neg hab, mul_zero]
      refine Finset.sum_eq_zero fun c _ => if_neg fun h => hab ?_
      simpa using congrArg Fin.init h

open Classical in
/-- Closing the first string of the generator at the first boundary behind a new string. -/
theorem tangleMap_capLeft_blockGen {r : ℕ} (hn : 1 ≤ n) (hr : r ≤ k) :
    tangleMap a (TangleB.box (L := fun j => FussCatalan K a j)
        (blockGen a (n + 1) 1 r le_rfl (Nat.lt_succ_of_le hn) hr)).capLeft =
      (∏ i, if Inside i 1 r then 1 else a i) • 1 := by
  rw [blockGen_eq_basis, one_eq_basis_id]
  have hv₀ : Valid false (n + 1) [Slice.cap 1,
      Slice.box 2 (L := fun j => AdmissibleDiagram k j)
        (blockDiagram (n + 1) 1 r le_rfl (Nat.lt_succ_of_le hn) hr), Slice.cup 1] (n + 1) := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade,
      Bool.not_not, and_true]
    omega
  have hv := (valid_basisSlice a).2 hv₀
  refine Eq.trans (congrArg (tangleMap a) (TangleB.ofWord_congr rfl _ hv)) ?_
  refine (tangleMap_eq_smul_basis a hv (ColouredDiagram.id (colour k) _)
    (fun i => if Inside i 1 r then 0 else 1) fun i => ?_).trans ?_
  swap
  · congr 1
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  simp only [Slice.cap, Slice.cup, Slice.box]
  rw [show ∀ (x : Bool ⊕ Sigma fun j => AdmissibleDiagram k j) h,
    [((2, x) : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j)), h] =
      ([(0, x)] : List (ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j))).map
        (fun g => (2 + g.1, g.2)) ++ [h] from fun _ _ => rfl]
  rw [toMat_capLeft _ (show Wf (n + 1)
      [(0, Sum.inr ⟨n + 1, blockDiagram (n + 1) 1 r le_rfl (Nat.lt_succ_of_le hn) hr⟩)] (n + 1)
      from ⟨(Nat.zero_add _).le, by show n + 1 - (n + 1) + (n + 1) = n + 1; omega⟩), toMat_box]
  unfold boxMat
  rw [show (ColouredDiagram.id (colour k) ((n + 1) * k)).1 = Diagram.id ((n + 1) * k) from rfl,
    mat_id]
  by_cases hin : Inside i 1 r
  · rw [if_pos hin, pow_zero, one_smul,
      mat_blockDiagram_of_inside i le_rfl (Nat.lt_succ_of_le hn) hr hin]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 := congrArg (Tensor.eval (boxMat (k := k) i))
      (TangleB.capLeft_jonesE (L := fun j => AdmissibleDiagram k j) (s := false) (k := j))
    rw [Tensor.eval_capLeft, Tensor.eval_one] at h1
    refine Eq.trans (congrArg (fun M => addStrandLeftMat (partialTraceLeft M)) ?_) h1
    unfold TangleB.jonesE
    rw [dif_pos ⟨le_rfl, Nat.le_add_left _ _⟩, Tensor.eval_ofWord]
    exact (toMat_congr fun x hx => wordOp_cup_cap_apply _ 0 (by omega) hx).symm
  · rw [if_neg hin, pow_one,
      mat_blockDiagram_of_not_inside i le_rfl (Nat.lt_succ_of_le hn) hr hin]
    ext α β
    rw [addStrandLeftMat_apply, partialTraceLeft_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp only [Matrix.one_apply]
    by_cases hab : α = β
    · subst hab
      simp
    · rw [if_neg hab, mul_zero]
      split_ifs with h0
      · refine Finset.sum_eq_zero fun c _ => if_neg fun h => hab ?_
        have ht : Fin.tail α = Fin.tail β := by simpa using congrArg Fin.tail h
        rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β, h0, ht]
      · rfl

/-! ### Two colours -/

section TwoColours

variable {K : Type u} [CommRing K] (a : Fin 2 → K) {n : ℕ}

/-- With two colours the colour reached by one arc at a boundary. -/
theorem inside_one_iff (i : Fin 2) (j : ℕ) : Inside i j 1 ↔ colour 2 (j * 2) = i :=
  ⟨fun ⟨s, hs, h⟩ => by obtain rfl : s = 0 := (by omega); exact h, fun h => ⟨0, one_pos, h⟩⟩

/-- With two colours the boundaries alternate between the colours. -/
theorem colour_two_mul (j : ℕ) : colour 2 (j * 2) = if Even j then 0 else 1 := by
  split_ifs with h
  · exact Fin.ext (colour_mul_of_even 2 h)
  · exact Fin.ext (colour_mul_of_odd 2 (Nat.not_even_iff_odd.1 h))

open Classical in
/-- The loop value left by closing one arc at a boundary: that of the other colour. -/
theorem prod_inside_one (j : ℕ) :
    (∏ i, if Inside i j 1 then (1 : K) else a i) = if Even j then a 1 else a 0 := by
  simp only [Fin.prod_univ_two, inside_one_iff, colour_two_mul]
  by_cases h : Even j <;> simp [h]

/-- At an odd boundary the generator with one arc is a box labelled by the first one. -/
theorem tangleMap_box_blockGen_of_odd {j : ℕ} (hj : Odd j) (hjn : j < n)
    (h : Valid (L := fun j => FussCatalan K a j) false n
      [Slice.box (j - 1) (blockGen a 2 1 1 le_rfl one_lt_two one_le_two)] n) :
    tangleMap a (TangleB.ofWord _ h) = blockGen a n j 1 hj.pos hjn one_le_two := by
  have hin : ∀ i : Fin 2, Inside i j 1 ↔ Inside i 1 1 := fun i => by
    rw [inside_one_iff, inside_one_iff, colour_two_mul, colour_two_mul,
      if_neg (Nat.not_even_iff_odd.2 hj), if_neg Nat.not_even_one]
  refine (tangleMap_eq_smul_basis a (v := [Slice.box (j - 1)
    (L := fun j => AdmissibleDiagram 2 j) (blockDiagram 2 1 1 le_rfl one_lt_two one_le_two)]) h
    (blockDiagram n j 1 hj.pos hjn one_le_two) (fun _ => 0) fun i => ?_).trans (by
      rw [blockGen_eq_basis]; simp)
  rw [pow_zero, one_smul]
  have hj₁ := hj.pos
  by_cases hi : Inside i j 1
  · rw [mat_blockDiagram_of_inside i hj.pos hjn one_le_two hi]
    refine toMat_congr fun x hx => ?_
    rw [wordOp_cons, wordOp_nil, LinearMap.comp_id]
    exact (sliceOp_blockDiagram_of_inside i one_le_two ((hin i).1 hi) (by omega) hx).trans
      (wordOp_cup_cap_apply _ (j - 1) (by omega) hx)
  · rw [mat_blockDiagram_of_not_inside i hj.pos hjn one_le_two hi, ← toMat_id (K := ℤ) (I := Bool)]
    refine toMat_congr fun x hx => ?_
    rw [wordOp_cons, wordOp_nil, LinearMap.comp_id]
    exact sliceOp_blockDiagram_of_not_inside i one_le_two (fun h' => hi ((hin i).2 h'))
      (by omega) hx

/-- At an even boundary the generator with one arc is the first one turned by one string. -/
theorem tangleMap_rotated_blockGen_of_even {j : ℕ} (hj : Even j) (hj₁ : 1 ≤ j) (hjn : j < n)
    (h : Valid (L := fun j => FussCatalan K a j) false n
      [Slice.cap (j + 1), Slice.box j (blockGen a 2 1 1 le_rfl one_lt_two one_le_two),
        Slice.cup (j - 1)] n) :
    tangleMap a (TangleB.ofWord _ h) = blockGen a n j 1 hj₁ hjn one_le_two := by
  have hin : ∀ i : Fin 2, Inside i j 1 ↔ ¬ Inside i 1 1 := fun i => by
    rw [inside_one_iff, inside_one_iff, colour_two_mul, colour_two_mul, if_pos hj,
      if_neg Nat.not_even_one]
    fin_cases i <;> simp
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  refine (tangleMap_eq_smul_basis a (v := [Slice.cap (p + 1 + 1), Slice.box (p + 1)
    (L := fun j => AdmissibleDiagram 2 j) (blockDiagram 2 1 1 le_rfl one_lt_two one_le_two),
      Slice.cup p]) h
    (blockDiagram n (p + 1) 1 hj₁ hjn one_le_two) (fun _ => 0) fun i => ?_).trans (by
      rw [blockGen_eq_basis]; simp)
  rw [pow_zero, one_smul]
  have hmem : ∀ {x : W ℤ Bool}, x ∈ Deg ℤ Bool n →
      sliceOp (boxMat (k := 2) i) (p, Sum.inl false) x ∈ Deg ℤ Bool (n + 2) := fun hx => by
    have := mapsDeg_sliceOp (boxMat (k := 2) i) (a := n + 2)
      ((p, Sum.inl false) : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram 2 j))
      (show p + 2 ≤ n + 2 by omega)
    exact this.map_mem hx
  by_cases hi : Inside i (p + 1) 1
  · rw [mat_blockDiagram_of_inside i hj₁ hjn one_le_two hi, Nat.add_sub_cancel]
    refine toMat_congr fun x hx => ?_
    rw [← wordOp_cup_cap_apply (boxMat (k := 2) i) p (by omega) hx]
    simp only [Slice.cap, Slice.cup, Slice.box]
    rw [wordOp_cons, wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id,
      LinearMap.comp_apply, LinearMap.comp_apply,
      sliceOp_blockDiagram_of_not_inside i one_le_two ((hin i).1 hi) (n := n + 2) (by omega)
        (hmem hx)]
    have h1 := LinearMap.congr_fun (wordOp_exchange (boxMat (k := 2) i)
      ((p, Sum.inl false) : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram 2 j))
      (Sum.inl true) 0) x
    simp only [wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply, kindTop,
      kindBot, Nat.add_zero] at h1
    exact h1.symm
  · rw [mat_blockDiagram_of_not_inside i hj₁ hjn one_le_two hi, ← toMat_id (K := ℤ) (I := Bool)]
    refine toMat_congr fun x hx => ?_
    simp only [Slice.cap, Slice.cup, Slice.box]
    rw [wordOp_cons, wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id,
      LinearMap.comp_apply, LinearMap.comp_apply,
      sliceOp_blockDiagram_of_inside i one_le_two (not_not.1 fun h' => hi ((hin i).2 h'))
        (n := n + 2) (by omega) (hmem hx)]
    have h1 := wordOp_snake_right (boxMat (k := 2) i) p (by omega : p + 1 ≤ n) hx
    have h2 := wordOp_snake_right (boxMat (k := 2) i) (p + 1) (by omega : p + 1 + 1 ≤ n) hx
    simp only [wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply] at h1 h2 ⊢
    rw [h1]
    exact h2

end TwoColours

end TemperleyLiebB.FussCatalan
