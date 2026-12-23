import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommutingTriple
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp

/-!
# Cusps seen through a lifted homeomorphism

A cusp cover of a group is a choice of disjoint horoballs, invariant under lattices of
translations, which together with a compact set meet every orbit. An equivariant homeomorphism of
hyperbolic space onto the cover of a group of finite covolume carries it to one: the image of a
horoball holds a half-space above a horosphere, as it cannot hold the infinite volume below one.

## Main results

* `Canon.CuspCover.exists_transfer`
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped MatrixGroups Pointwise

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

namespace UpperHalfSpace3

/-- The translation by `w` in the frame `g`. -/
def frameTranslation (g : SL(2, ℂ)) (w : ℂ) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (g * translationMatrix w * g⁻¹)

/-- In its frame the translation is a translation. -/
theorem inv_smul_frameTranslation (g : SL(2, ℂ)) (w : ℂ) (p : UpperHalfSpace3) :
    g⁻¹ • frameTranslation g w p = translationMatrix w • g⁻¹ • p := by
  rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]

/-- Translations in a frame compose by adding the vectors. -/
theorem frameTranslation_mul (g : SL(2, ℂ)) (v w : ℂ) :
    frameTranslation g v * frameTranslation g w = frameTranslation g (v + w) := by
  rw [frameTranslation, frameTranslation, frameTranslation, ← map_mul, translationMatrix_add]
  congr 1
  group

/-- Translations in a frame by integer combinations are products of powers. -/
theorem frameTranslation_add (g : SL(2, ℂ)) (v w : ℂ) (m n : ℤ) :
    frameTranslation g (m * v + n * w) = frameTranslation g v ^ m * frameTranslation g w ^ n := by
  have h : ∀ u, frameTranslation g u =
      MulAut.conj (toIsometryEquiv g) (toIsometryEquiv (translationMatrix u)) := fun u => by
    simp [frameTranslation, map_mul, map_inv]
  rw [h, h, h, toIsometryEquiv_translationMatrix_add, map_mul, map_zpow, map_zpow]

/-- Two independent commuting elements of a group acting freely and properly discontinuously are
translations in one frame, by independent vectors. -/
theorem exists_frameTranslation {X : Type*} [TopologicalSpace X] (h : IsUniformizingGroup Γ' X)
    (hlift : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (a b : Γ') (hab : Commute a b)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (g : SL(2, ℂ)) (v w : ℂ), LinearIndependent ℝ ![v, w] ∧
      a.1 = frameTranslation g v ∧ b.1 = frameTranslation g w := by
  obtain ⟨A, hA⟩ := hlift a
  obtain ⟨B, hB⟩ := hlift b
  have hAB : Commute (toIsometryEquiv A) (toIsometryEquiv B) := by
    rw [hA, hB]; exact hab.map Γ'.subtype
  have hind' : ∀ m n : ℤ, a.1 ^ m * b.1 ^ n = 1 → m = 0 ∧ n = 0 := fun m n he =>
    hind m n (Subtype.ext (by simpa using he))
  have htr := h.trace_sq_eq_four_of_commute (hA ▸ a.2) (hB ▸ b.2) hAB fun m n he => by
    obtain ⟨h1, h2⟩ := hind' m (-n) (by rw [zpow_neg, ← hA, ← hB, he, mul_inv_cancel])
    exact ⟨h1, neg_eq_zero.1 h2⟩
  have hA1 : toIsometryEquiv A ≠ 1 := fun h1 =>
    one_ne_zero (hind' 1 0 (by simp [← hA, h1])).1
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℂ),
      toIsometryEquiv (c * A * c⁻¹) = toIsometryEquiv (translationMatrix 1) := by
    rcases mul_self_eq_mul_self_iff.1 (show (A 0 0 + A 1 1) * (A 0 0 + A 1 1) = 2 * 2 by
      linear_combination htr) with h2 | h2
    · obtain ⟨c, hc⟩ := exists_conj_eq_translationMatrix h2 fun h1 => hA1 (by rw [h1, map_one])
      exact ⟨c, by rw [hc]⟩
    · obtain ⟨c, hc⟩ := exists_conj_eq_translationMatrix (A := -A) (by
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; linear_combination -h2)
        fun h1 => hA1 (by rw [← toIsometryEquiv_neg, h1, map_one])
      exact ⟨c, by rw [← hc, map_mul, map_mul, map_mul, map_mul, toIsometryEquiv_neg]⟩
  have hconj : ∀ D : SL(2, ℂ), toIsometryEquiv (c * D * c⁻¹) =
      MulAut.conj (toIsometryEquiv c) (toIsometryEquiv D) := fun D => by simp [map_mul, map_inv]
  obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute (B := c * B * c⁻¹) <| by
    rw [← hc, hconj, hconj]
    exact hAB.symm.map (MulAut.conj (toIsometryEquiv c)).toMonoidHom
  have key : ∀ (D : SL(2, ℂ)) (u : ℂ),
      toIsometryEquiv (c * D * c⁻¹) = toIsometryEquiv (translationMatrix u) →
      toIsometryEquiv D = frameTranslation c⁻¹ u := fun D u hu => by
    have h1 : toIsometryEquiv D = toIsometryEquiv (c⁻¹ * (c * D * c⁻¹) * c) := by
      congr 1; group
    rw [h1, map_mul, map_mul, hu, frameTranslation, map_mul, map_mul, inv_inv]
  have ha := hA ▸ key A 1 hc
  have hb := hB ▸ key B w hw
  refine ⟨c⁻¹, 1, w, ?_, ha, hb⟩
  -- otherwise infinitely many translations move a point boundedly
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro t ht
  have := h.properlyDiscontinuous
  have hfin := finite_disjoint_inter_image (Γ := Γ') (K := {c⁻¹ • (default : UpperHalfSpace3)})
    (L := (fun p => c⁻¹ • p) '' ((fun u : ℂ => translationMatrix u • (default : UpperHalfSpace3)) ''
      Metric.closedBall 0 1)) isCompact_singleton (by
        refine ((isCompact_closedBall _ _).image ?_).image (continuous_const_smul _)
        have : (fun u : ℂ => translationMatrix u • (default : UpperHalfSpace3)) =
            fun u => ⟨u, 1, one_pos⟩ := funext fun u => by ext1 <;> simp [default]
        rw [this]
        exact continuous_mk continuous_id continuous_const _)
  refine hfin.not_infinite (Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ => a ^ (-⌊(n : ℝ) * t⌋) * b ^ n) (fun m n hmn => ?_) fun n => ?_)
  · have h1 : a ^ (-⌊(m : ℝ) * t⌋ - -⌊(n : ℝ) * t⌋) * b ^ (m - n) = 1 := by
      have hc' := (hab.zpow_zpow (-⌊(n : ℝ) * t⌋) (m - n))
      have e : a ^ (-⌊(n : ℝ) * t⌋) * (a ^ (-⌊(m : ℝ) * t⌋ - -⌊(n : ℝ) * t⌋) * b ^ (m - n)) *
          b ^ n = a ^ (-⌊(m : ℝ) * t⌋) * b ^ m := by
        rw [← mul_assoc, ← zpow_add, mul_assoc, ← zpow_add, add_sub_cancel, sub_add_cancel]
      rw [show a ^ (-⌊(m : ℝ) * t⌋) * b ^ m = a ^ (-⌊(n : ℝ) * t⌋) * 1 * b ^ n by
        rw [mul_one]; exact hmn] at e
      exact mul_left_cancel (mul_right_cancel e)
    exact sub_eq_zero.1 (hind _ _ h1).2
  · set k : ℤ := -⌊(n : ℝ) * t⌋ with hk
    refine ⟨_, ⟨_, rfl, rfl⟩, _, ⟨((k : ℂ) * 1 + n * w), ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← ht,
        show ((k : ℂ) * 1 + n * t • (1 : ℂ)) = ((k + n * t : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      rw [hk]
      push_cast
      constructor <;> nlinarith [Int.floor_le ((n : ℝ) * t), Int.lt_floor_add_one ((n : ℝ) * t)]
    · change c⁻¹ • translationMatrix _ • default =
        ((a ^ k * b ^ n : Γ') : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (c⁻¹ • default)
      rw [Subgroup.coe_mul, SubgroupClass.coe_zpow, SubgroupClass.coe_zpow, ha, hb,
        ← frameTranslation_add, frameTranslation, toIsometryEquiv_apply, inv_inv, mul_smul,
        mul_smul, smul_inv_smul]

end UpperHalfSpace3

/-- Horoballs, each invariant under a lattice of translations and meeting only its translates by
the lattice, which together with a compact set meet every orbit. -/
structure CuspCover (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (ι : Type*) where
  /-- The frames of the horoballs. -/
  frame : ι → SL(2, ℂ)
  /-- The heights of the horoballs. -/
  height : ι → ℝ
  /-- The first translations. -/
  first : ι → ℂ
  /-- The second translations. -/
  second : ι → ℂ
  /-- The compact set. -/
  core : Set UpperHalfSpace3
  height_pos : ∀ i, 0 < height i
  linearIndependent : ∀ i, LinearIndependent ℝ ![first i, second i]
  translation_mem : ∀ i (m n : ℤ),
    frameTranslation (frame i) (m * first i + n * second i) ∈ Γ
  eq_of_mem : ∀ i k (γ : Γ) (p : UpperHalfSpace3), height i < ((frame i)⁻¹ • p).height →
    height k < ((frame k)⁻¹ • γ • p).height →
    i = k ∧ ∃ m n : ℤ, γ.1 = frameTranslation (frame i) (m * first i + n * second i)
  isCompact_core : IsCompact core
  exists_smul_mem : ∀ p : UpperHalfSpace3, ∃ γ : Γ, γ • p ∈ core ∨
    ∃ i, height i < ((frame i)⁻¹ • γ • p).height

namespace CuspCover

/-- The translation of a cusp by a lattice vector, in the group. -/
def translation (C : CuspCover Γ ι) (i : ι) (m n : ℤ) : Γ :=
  ⟨_, C.translation_mem i m n⟩

/-- The translations compose. -/
theorem translation_eq (C : CuspCover Γ ι) (i : ι) (m n : ℤ) :
    C.translation i m n = C.translation i 1 0 ^ m * C.translation i 0 1 ^ n :=
  Subtype.ext (by simpa [translation] using frameTranslation_add _ _ _ m n)

/-- The translations of a cusp commute. -/
theorem commute_translation (C : CuspCover Γ ι) (i : ι) :
    Commute (C.translation i 1 0) (C.translation i 0 1) := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  simp only [translation]
  rw [frameTranslation_mul, frameTranslation_mul, add_comm]

/-- Only the zero combination translates trivially. -/
theorem eq_zero_of_translation_eq_one (C : CuspCover Γ ι) {i : ι} {m n : ℤ}
    (h : C.translation i m n = 1) : m = 0 ∧ n = 0 := by
  have h1 := congrArg (fun γ : Γ => (C.frame i)⁻¹ • γ.1 (C.frame i • (default : UpperHalfSpace3))) h
  simp only [translation, inv_smul_frameTranslation, OneMemClass.coe_one, IsometryEquiv.coe_one,
      id_eq,
    inv_smul_smul] at h1
  have h2 := congrArg UpperHalfSpace3.base h1
  simp [default] at h2
  have h3 := (LinearIndependent.pair_iff.1 (C.linearIndependent i)) (m : ℝ) (n : ℝ)
    (by rw [Complex.real_smul, Complex.real_smul]; exact_mod_cast h2)
  exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

/-- The translations add. -/
theorem translation_mul (C : CuspCover Γ ι) (i : ι) (m n m' n' : ℤ) :
    C.translation i m n * C.translation i m' n' = C.translation i (m + m') (n + n') := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul]
  simp only [translation, frameTranslation_mul]
  push_cast
  congr 1
  ring

/-- A translation of a cusp in its frame. -/
theorem inv_smul_translation_smul (C : CuspCover Γ ι) (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    (C.frame i)⁻¹ • C.translation i m n • p =
      translationMatrix (m * C.first i + n * C.second i) • (C.frame i)⁻¹ • p :=
  inv_smul_frameTranslation _ _ _

/-- A translation of a cusp keeps the height in that cusp. -/
theorem height_translation_smul (C : CuspCover Γ ι) (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    ((C.frame i)⁻¹ • C.translation i m n • p).height = ((C.frame i)⁻¹ • p).height := by
  rw [C.inv_smul_translation_smul, translationMatrix_smul_height]

/-- Elements that take a point into high parts of cusps take it into one cusp and differ by a
translation of it. -/
theorem eq_translation_mul_of_mem (C : CuspCover Γ ι) {i k : ι} {γ δ : Γ} {p : UpperHalfSpace3}
    (hi : C.height i < ((C.frame i)⁻¹ • γ • p).height)
    (hk : C.height k < ((C.frame k)⁻¹ • δ • p).height) :
    i = k ∧ ∃ m n : ℤ, δ = C.translation i m n * γ := by
  obtain ⟨rfl, m, n, h⟩ := C.eq_of_mem i k (δ * γ⁻¹) (γ • p) hi
    (by rwa [mul_smul, inv_smul_smul])
  exact ⟨rfl, m, n, mul_inv_eq_iff_eq_mul.1 (Subtype.ext h)⟩

/-- The lattice of a cusp spans the plane. -/
theorem exists_coordinates (C : CuspCover Γ ι) (i : ι) (z : ℂ) :
    ∃ x : ℝ × ℝ, z = x.1 * C.first i + x.2 * C.second i := by
  let B := basisOfLinearIndependentOfCardEqFinrank (C.linearIndependent i)
    (by simp [Complex.finrank_real_complex])
  refine ⟨(B.repr z 0, B.repr z 1), ?_⟩
  conv_lhs => rw [← B.sum_repr z]
  simp [Fin.sum_univ_two, B, Complex.real_smul]

/-- Points whose horizontal coordinates are close differ by no translation of a lattice. -/
theorem exists_pos_le_norm {v w : ℂ} (h : LinearIndependent ℝ ![v, w]) :
    ∃ δ > (0 : ℝ), ∀ m n : ℤ, ‖(m : ℂ) * v + n * w‖ < δ → m = 0 ∧ n = 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight v +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight w).toContinuousLinearMap
  obtain ⟨c, hc, hL⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun x hx =>
      by
    have := LinearIndependent.pair_iff.1 h (x 0) (x 1) (by simpa [L] using hx)
    ext k; fin_cases k <;> simp [this])
  refine ⟨(c : ℝ)⁻¹, inv_pos.2 (by exact_mod_cast hc), fun m n hmn => ?_⟩
  have h1 := hL.le_mul_dist ![(m : ℝ), n] 0
  simp only [dist_eq_norm, sub_zero, map_zero] at h1
  have h2 : ‖![(m : ℝ), (n : ℝ)]‖ < 1 := by
    refine h1.trans_lt ?_
    calc _ < (c : ℝ) * (c : ℝ)⁻¹ := by
          refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast hc)
          simpa [L] using hmn
      _ = 1 := mul_inv_cancel₀ (by exact_mod_cast hc.ne')
  have h3 : ∀ k : ℤ, |(k : ℝ)| < 1 → k = 0 := fun k hk =>
    Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
  exact ⟨h3 m ((norm_le_pi_norm _ 0).trans_lt h2), h3 n ((norm_le_pi_norm _ 1).trans_lt h2)⟩

/-- The measure of a set that meets its translates by a group only trivially is at most that of a
fundamental domain. -/
theorem measure_le_of_disjoint [Countable Γ] {D A : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain Γ D hyperbolicMeasure) (hA : MeasurableSet A)
    (h : ∀ γ : Γ, ∀ p ∈ A, γ • p ∈ A → γ = 1) :
    hyperbolicMeasure A ≤ hyperbolicMeasure D := by
  have hm : ∀ γ : Γ, MeasurableSet (γ • A) := fun γ => by
    rw [← Set.preimage_smul_inv]
    exact hA.preimage (continuous_const_smul γ⁻¹).measurable
  rw [hD.measure_eq_tsum A, ← measure_iUnion₀]
  · exact measure_mono (iUnion_subset fun γ => inter_subset_right)
  · intro γ δ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun p hγ hδ => hne ?_)
    obtain ⟨x, hx, hxp⟩ := hγ.1
    obtain ⟨y, hy, hyp⟩ := hδ.1
    have h1 := h (δ⁻¹ * γ) x hx
      (by rw [mul_smul, show γ • x = p from hxp, ← show δ • y = p from hyp, inv_smul_smul]
          exact hy)
    exact (inv_mul_eq_one.1 h1).symm
  · exact fun γ => (hm γ).nullMeasurableSet.inter hD.nullMeasurableSet

/-- A homeomorphism of hyperbolic space that turns one group onto another of finite covolume
carries cusp covers along. -/
theorem exists_transfer {X : Type*} [TopologicalSpace X] (C : CuspCover Γ ι) [Finite ι]
    (hΓ' : IsUniformizingGroup Γ' X)
    (hlift : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {D : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain Γ' D hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤)
    (θ : Γ ≃* Γ') (F : UpperHalfSpace3 ≃ₜ UpperHalfSpace3)
    (hF : ∀ (γ : Γ) p, F (γ • p) = θ γ • F p) :
    ∃ C' : CuspCover Γ' ι, ∀ i m n, θ (C.translation i m n) = C'.translation i m n := by
  have := hΓ'.countable
  have hframe : ∀ i, ∃ (g : SL(2, ℂ)) (v w : ℂ), LinearIndependent ℝ ![v, w] ∧
      (θ (C.translation i 1 0)).1 = frameTranslation g v ∧
        (θ (C.translation i 0 1)).1 = frameTranslation g w := fun i =>
    exists_frameTranslation hΓ' hlift _ _ ((C.commute_translation i).map θ.toMonoidHom)
      fun m n he => C.eq_zero_of_translation_eq_one (θ.injective (a₁ := C.translation i m n) (by
        rw [C.translation_eq, map_mul, map_zpow, map_zpow, he, map_one]))
  choose g' v w hli hv hw using hframe
  have hθ : ∀ i (m n : ℤ),
      (θ (C.translation i m n)).1 = frameTranslation (g' i) (m * v i + n * w i) := fun i m n => by
    rw [C.translation_eq, map_mul, map_zpow, map_zpow, Subgroup.coe_mul, SubgroupClass.coe_zpow,
      SubgroupClass.coe_zpow, hv, hw, frameTranslation_add]
  -- the homeomorphism read in the two frames
  let f : ι → UpperHalfSpace3 ≃ₜ UpperHalfSpace3 := fun i =>
    ((Homeomorph.smul (C.frame i)).trans F).trans (Homeomorph.smul (g' i)⁻¹)
  have hfapp : ∀ i p, f i p = (g' i)⁻¹ • F (C.frame i • p) := fun i p => rfl
  have hfT : ∀ i (m n : ℤ) p,
      f i (translationMatrix (m * C.first i + n * C.second i) • p) =
        translationMatrix (m * v i + n * w i) • f i p := fun i m n p => by
    rw [hfapp, hfapp, show C.frame i • translationMatrix (m * C.first i + n * C.second i) • p =
      C.translation i m n • (C.frame i • p) from ?_, hF, ← inv_smul_frameTranslation, ← hθ]
    · rfl
    · change _ = frameTranslation (C.frame i) _ (C.frame i • p)
      rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]
  have hred : ∀ i (z : ℂ), ∃ m n : ℤ, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      z = (m * C.first i + n * C.second i) + (s * C.first i + t * C.second i) := fun i z => by
    let B := basisOfLinearIndependentOfCardEqFinrank (C.linearIndependent i)
      (by simp [Complex.finrank_real_complex])
    refine ⟨⌊B.repr z 0⌋, ⌊B.repr z 1⌋, Int.fract (B.repr z 0),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract (B.repr z 1),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_two, B, Complex.real_smul, ← Int.self_sub_floor]
    ring
  have hred' : ∀ i (z : ℂ), ∃ m n : ℤ, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      z = (m * v i + n * w i) + (s * v i + t * w i) := fun i z => by
    let B := basisOfLinearIndependentOfCardEqFinrank (hli i)
      (by simp [Complex.finrank_real_complex])
    refine ⟨⌊B.repr z 0⌋, ⌊B.repr z 1⌋, Int.fract (B.repr z 0),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract (B.repr z 1),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_two, B, Complex.real_smul, ← Int.self_sub_floor]
    ring
  -- the image of a horoball holds a half-space above a horosphere
  have hslab : ∀ i, ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ 0 < t₁ ∧
      (∀ q : UpperHalfSpace3, t₁ < q.height → C.height i < ((f i).symm q).height) ∧
      ∀ p : UpperHalfSpace3, C.height i ≤ p.height → t₀ ≤ (f i p).height := by
    intro i
    set h := C.height i
    have hh := C.height_pos i
    set P : Set UpperHalfSpace3 := (fun x : ℝ × ℝ =>
      (⟨x.1 * C.first i + x.2 * C.second i, h, hh⟩ : UpperHalfSpace3)) '' (Icc 0 1 ×ˢ Icc 0 1)
    have hPc : IsCompact P :=
      (isCompact_Icc.prod isCompact_Icc).image (continuous_mk (by fun_prop) continuous_const _)
    have hcont : Continuous fun p => (f i p).height := continuous_height.comp (f i).continuous
    have hPne : P.Nonempty :=
      ⟨_, (0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩, rfl⟩
    obtain ⟨p₀, -, hmin⟩ := hPc.exists_isMinOn hPne hcont.continuousOn
    obtain ⟨p₁, -, hmax⟩ := hPc.exists_isMaxOn hPne hcont.continuousOn
    set t₀ := (f i p₀).height
    set t₁ := (f i p₁).height
    have hplane : ∀ p : UpperHalfSpace3, p.height = h →
        t₀ ≤ (f i p).height ∧ (f i p).height ≤ t₁ := by
      intro p hp
      obtain ⟨m, n, s, hs, t, ht, hz⟩ := hred i p.base
      have hp' : p = translationMatrix (m * C.first i + n * C.second i) •
          (⟨s * C.first i + t * C.second i, h, hh⟩ : UpperHalfSpace3) := by
        ext1
        · rw [translationMatrix_smul_base, hz]; ring
        · rw [translationMatrix_smul_height, hp]
      rw [hp', hfT, translationMatrix_smul_height]
      exact ⟨hmin ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hmax ⟨(s, t), ⟨hs, ht⟩, rfl⟩⟩
    have hsconn : ∀ (R : Set ℝ), IsPreconnected R → R ⊆ Ioi 0 →
        IsPreconnected {q : UpperHalfSpace3 | q.height ∈ R} := by
      intro R hR hR0
      have hc : Continuous fun x : ℂ × R =>
          (⟨x.1, x.2, hR0 x.2.2⟩ : UpperHalfSpace3) :=
        continuous_mk continuous_fst (continuous_subtype_val.comp continuous_snd) _
      have : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.1 hR
      convert isPreconnected_range hc
      ext q
      exact ⟨fun hq => ⟨(q.base, ⟨q.height, hq⟩), rfl⟩, by rintro ⟨x, rfl⟩; exact x.2.2⟩
    have hside : ∀ R : Set ℝ, IsPreconnected R → R ⊆ Ioi 0 → (∀ t ∈ R, t < t₀ ∨ t₁ < t) →
        (∀ q : UpperHalfSpace3, q.height ∈ R → h < ((f i).symm q).height) ∨
        ∀ q : UpperHalfSpace3, q.height ∈ R → ((f i).symm q).height < h := by
      intro R hR hR0 hRt
      have hgc : ContinuousOn (fun q => ((f i).symm q).height) {q | q.height ∈ R} :=
        (continuous_height.comp (f i).symm.continuous).continuousOn
      have hne : ∀ q : UpperHalfSpace3, q.height ∈ R → ((f i).symm q).height ≠ h := fun q hq he =>
          by
        obtain ⟨h0, h1⟩ := hplane _ he
        rw [Homeomorph.apply_symm_apply] at h0 h1
        rcases hRt _ hq with h2 | h2 <;> linarith
      by_contra hcon
      simp only [not_or, not_forall, not_lt] at hcon
      obtain ⟨⟨q, hq, hq'⟩, q', hq₁, hq₁'⟩ := hcon
      obtain ⟨x, hx, hxh⟩ := (hsconn R hR hR0).intermediate_value hq hq₁ hgc ⟨hq', hq₁'⟩
      exact hne x hx hxh
    refine ⟨t₀, t₁, (f i p₀).height_pos, (f i p₁).height_pos, ?_⟩
    -- below a horosphere a fundamental domain would have infinite measure
    have hlow : ∀ q : UpperHalfSpace3, q.height ∈ Ioo 0 t₀ → ((f i).symm q).height < h := by
      refine (hside (Ioo 0 t₀) isPreconnected_Ioo (fun _ ht => ht.1)
        (fun t ht => Or.inl ht.2)).resolve_left fun hall => ?_
      obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm (hli i)
      set η := δ / 4
      have hη : 0 < η := by positivity
      have ht0 : 0 < t₀ := (f i p₀).height_pos
      have hinj : ∀ ε : ℝ, 0 < ε → hyperbolicMeasure ((fun p => (g' i)⁻¹ • p) ⁻¹'
          (cuspBox 0 η 0 η ε \ cuspBox 0 η 0 η (t₀ / 2))) ≤ hyperbolicMeasure D := by
        intro ε hε
        refine measure_le_of_disjoint hD
          (((isClosed_cuspBox _ _ _ _ _).measurableSet.diff
            (isClosed_cuspBox _ _ _ _ _).measurableSet).preimage
              (continuous_const_smul _).measurable) fun γ p hp hγp => ?_
        have hlt : ∀ x ∈ cuspBox 0 η 0 η ε \ cuspBox 0 η 0 η (t₀ / 2), x.height ∈ Ioo 0 t₀ :=
          fun x hx => ⟨x.height_pos, by
            by_contra hcon
            exact hx.2 ⟨hx.1.1, hx.1.2.1, by linarith [not_lt.1 hcon]⟩⟩
        have h1 := hall _ (hlt _ hp)
        have h2 := hall _ (hlt _ hγp)
        set x := (f i).symm ((g' i)⁻¹ • p) with hxdef
        set y := (f i).symm ((g' i)⁻¹ • γ • p) with hydef
        have hFx : F (C.frame i • x) = p := by
          rw [← smul_inv_smul (g' i) (F _), ← hfapp, hxdef, Homeomorph.apply_symm_apply,
            smul_inv_smul]
        have hFy : F (C.frame i • y) = γ • p := by
          rw [← smul_inv_smul (g' i) (F _), ← hfapp, hydef, Homeomorph.apply_symm_apply,
            smul_inv_smul]
        obtain ⟨-, m, n, hmn⟩ := C.eq_of_mem i i (θ.symm γ) (C.frame i • x)
          (by rw [inv_smul_smul]; exact h1) (by
            rw [show θ.symm γ • C.frame i • x = C.frame i • y from F.injective (by
              rw [hF, MulEquiv.apply_symm_apply, hFx, hFy]), inv_smul_smul]
            exact h2)
        have hγ : γ.1 = frameTranslation (g' i) (m * v i + n * w i) := by
          rw [← hθ, show C.translation i m n = θ.symm γ from Subtype.ext hmn.symm,
            MulEquiv.apply_symm_apply]
        obtain ⟨⟨hx0, hx1, -⟩, -⟩ := hp
        obtain ⟨⟨hy0, hy1, -⟩, -⟩ := hγp
        have hb : ((g' i)⁻¹ • γ • p).base = ((g' i)⁻¹ • p).base + (m * v i + n * w i) := by
          change ((g' i)⁻¹ • γ.1 p).base = _
          rw [hγ, inv_smul_frameTranslation, translationMatrix_smul_base]
        rw [hb] at hy0 hy1
        obtain ⟨rfl, rfl⟩ := hsep m n (by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
          simp only [Complex.add_re, Complex.add_im, mem_Icc] at hx0 hx1 hy0 hy1
          have e1 : |(↑m * v i + ↑n * w i).re| ≤ η := abs_le.2 ⟨by
            rw [Complex.add_re]; linarith, by rw [Complex.add_re]; linarith⟩
          have e2 : |(↑m * v i + ↑n * w i).im| ≤ η := abs_le.2 ⟨by
            rw [Complex.add_im]; linarith, by rw [Complex.add_im]; linarith⟩
          linarith [show η + η < δ by simp [η]; linarith])
        refine hΓ'.eq_one_of_smul_eq γ p ?_
        change γ.1 p = p
        rw [hγ, frameTranslation]
        simp [show translationMatrix 0 = 1 by
          ext a b; fin_cases a <;> fin_cases b <;> simp [translationMatrix_coe]]
      obtain ⟨r, hr⟩ : ∃ r : ℝ, hyperbolicMeasure D ≤ ENNReal.ofReal r :=
        ⟨_, (ENNReal.ofReal_toReal hDf).ge⟩
      have hbox : Tendsto (fun ε : ℝ => (2 * ε ^ 2)⁻¹ * (η * η)) (𝓝[>] 0) atTop := by
        refine Tendsto.atTop_mul_const (mul_pos hη hη) (tendsto_inv_nhdsGT_zero.comp ?_)
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x (hx : 0 < x) =>
          show (0 : ℝ) < 2 * x ^ 2 by positivity⟩
        have : Continuous fun ε : ℝ => 2 * ε ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε'⟩ := ((hbox.eventually_gt_atTop
        (max r 0 + (2 * (t₀ / 2) ^ 2)⁻¹ * (η * η))).and self_mem_nhdsWithin).exists
      have h3 := hinj ε hε'
      have hm : MeasurePreserving (fun p : UpperHalfSpace3 =>
          (g' i)⁻¹ • p) hyperbolicMeasure hyperbolicMeasure := measurePreserving_smul _
      rw [hm.measure_preimage ((isClosed_cuspBox _ _ _ _ _).measurableSet.diff
        (isClosed_cuspBox _ _ _ _ _).measurableSet).nullMeasurableSet] at h3
      have h4 := (le_measure_sdiff (μ := hyperbolicMeasure)).trans (h3.trans hr)
      rw [hyperbolicMeasure_cuspBox hε', hyperbolicMeasure_cuspBox (half_pos ht0),
        sub_zero, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_le_ofReal_iff'] at h4
      rcases h4 with h4 | h4 <;> linarith [le_max_left r 0, le_max_right r 0]
    have hhigh : ∀ q : UpperHalfSpace3, t₁ < q.height → h < ((f i).symm q).height := by
      refine (hside (Ioi t₁) isPreconnected_Ioi (fun _ ht => (f i p₁).height_pos.trans ht)
        (fun t ht => Or.inr ht)).resolve_right fun hall => ?_
      -- otherwise the horoball would be compact up to translations
      set S : Set UpperHalfSpace3 := (fun x : (ℝ × ℝ) × Icc t₀ (max t₀ t₁) =>
        (⟨x.1.1 * v i + x.1.2 * w i, x.2, (f i p₀).height_pos.trans_le x.2.2.1⟩ :
          UpperHalfSpace3)) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ)
      have hSc : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image
        (continuous_mk (by fun_prop) (by fun_prop) _)
      obtain ⟨T, hT⟩ := (hSc.image (continuous_height.comp (f i).symm.continuous)).bddAbove
      set p : UpperHalfSpace3 :=
        ⟨0, max (T + 1) (h + 1), (by linarith : (0 : ℝ) < h + 1).trans_le (le_max_right _ _)⟩
      set q := f i p
      have hph : h < p.height := lt_of_lt_of_le (lt_add_one h) (le_max_right _ _)
      have hq0 : t₀ ≤ q.height := not_lt.1 fun hlt => by
        have := hlow q ⟨q.height_pos, hlt⟩
        rw [Homeomorph.symm_apply_apply] at this
        linarith
      have hq1 : q.height ≤ t₁ := not_lt.1 fun hlt => by
        have := hall q hlt
        rw [Homeomorph.symm_apply_apply] at this
        linarith
      obtain ⟨m, n, s, hs, t, ht, hz⟩ := hred' i q.base
      set q' : UpperHalfSpace3 := translationMatrix ((-m : ℤ) * v i + (-n : ℤ) * w i) • q
      have hq' : q' ∈ S := ⟨((s, t), ⟨q.height, hq0, le_max_of_le_right hq1⟩),
        ⟨⟨hs, ht⟩, trivial⟩, by
          ext1
          · simp only [q', translationMatrix_smul_base, hz]; push_cast; ring
          · simp [q']⟩
      have h5 := hT ⟨q', hq', rfl⟩
      simp only [Function.comp_apply, q', q, ← hfT, Homeomorph.symm_apply_apply,
        translationMatrix_smul_height] at h5
      linarith [le_max_left (T + 1) (h + 1)]
    refine ⟨hhigh, fun p hp => not_lt.1 fun hlt => ?_⟩
    have := hlow _ ⟨(f i p).height_pos, hlt⟩
    rw [Homeomorph.symm_apply_apply] at this
    linarith
  choose t₀ t₁ ht₀ ht₁ hhigh hge using hslab
  set K : ι → Set UpperHalfSpace3 := fun i => (fun p => g' i • p) ''
    ((fun x : (ℝ × ℝ) × Icc (t₀ i) (max (t₀ i) (t₁ i)) =>
      (⟨x.1.1 * v i + x.1.2 * w i, x.2, (ht₀ i).trans_le x.2.2.1⟩ : UpperHalfSpace3)) ''
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ))
  refine ⟨{ frame := g', height := t₁, first := v, second := w
            core := F '' C.core ∪ ⋃ i, K i
            height_pos := ht₁, linearIndependent := hli
            translation_mem := fun i m n => (hθ i m n) ▸ (θ (C.translation i m n)).2
            eq_of_mem := fun i k γ p hi hk => ?_
            isCompact_core := (C.isCompact_core.image F.continuous).union
              (isCompact_iUnion fun i => ((((isCompact_Icc.prod isCompact_Icc).prod
                isCompact_univ).image (continuous_mk (by fun_prop) (by fun_prop) _)).image
                  (continuous_const_smul _)))
            exists_smul_mem := fun p => ?_ }, fun i m n => Subtype.ext (hθ i m n)⟩
  · set x := (f i).symm ((g' i)⁻¹ • p) with hxdef
    set y := (f k).symm ((g' k)⁻¹ • γ • p) with hydef
    have hFx : F (C.frame i • x) = p := by
      rw [← smul_inv_smul (g' i) (F _), ← hfapp, hxdef, Homeomorph.apply_symm_apply, smul_inv_smul]
    have hFy : F (C.frame k • y) = γ • p := by
      rw [← smul_inv_smul (g' k) (F _), ← hfapp, hydef, Homeomorph.apply_symm_apply, smul_inv_smul]
    obtain ⟨rfl, m, n, hmn⟩ := C.eq_of_mem i k (θ.symm γ) (C.frame i • x)
      (by rw [inv_smul_smul]; exact hhigh i _ hi) (by
        rw [show θ.symm γ • C.frame i • x = C.frame k • y from F.injective (by
          rw [hF, MulEquiv.apply_symm_apply, hFx, hFy]), inv_smul_smul]
        exact hhigh k _ hk)
    refine ⟨rfl, m, n, ?_⟩
    rw [← hθ, show C.translation i m n = θ.symm γ from Subtype.ext hmn.symm,
      MulEquiv.apply_symm_apply]
  · obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem (F.symm p)
    · refine ⟨θ γ, Or.inl (Or.inl ⟨γ • F.symm p, hγ, ?_⟩)⟩
      rw [hF, Homeomorph.apply_symm_apply]
    set q := f i ((C.frame i)⁻¹ • γ • F.symm p) with hq
    have hqp : q = (g' i)⁻¹ • θ γ • p := by
      rw [hq, hfapp, smul_inv_smul, hF, Homeomorph.apply_symm_apply]
    rcases lt_or_ge (t₁ i) q.height with h6 | h6
    · exact ⟨θ γ, Or.inr ⟨i, hqp ▸ h6⟩⟩
    obtain ⟨m, n, s, hs, t, ht, hz⟩ := hred' i q.base
    refine ⟨θ (C.translation i (-m) (-n)) * θ γ, Or.inl (Or.inr (mem_iUnion.2 ⟨i,
      translationMatrix ((-m : ℤ) * v i + (-n : ℤ) * w i) • q,
      ⟨((s, t), ⟨q.height, hge i _ hi.le, le_max_of_le_right h6⟩), ⟨⟨hs, ht⟩, trivial⟩, ?_⟩, ?_⟩))⟩
    · ext1
      · simp only [translationMatrix_smul_base, hz]; push_cast; ring
      · simp
    · rw [mul_smul]
      change _ = (θ (C.translation i (-m) (-n))).1 (θ γ • p)
      rw [hθ, hqp, ← inv_smul_frameTranslation]
      exact smul_inv_smul (g' i) _

end CuspCover

end Canon

end
