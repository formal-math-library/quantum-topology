/-
The change of coordinates of the resolution, and the plane twisted by it: the total space of
`O(-2)` over the Riemann sphere.
-/
import Canon.Lemmas.Manifold3.EightResolution.Plane
import Canon.Lemmas.Manifold.OpenGluing
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The change of coordinates of the resolution

The resolution is glued from planes along the map `(a, b) ↦ (b a², 1 / a)`, defined where
`a ≠ 0`, whose inverse is `(A, B) ↦ (1 / B, A B²)`, defined where `B ≠ 0`.  Its complex Jacobian
determinant is `1`.

Two planes glued along this map form `Manifold3.EightResolution.Ruled`, the total space of the
line bundle of degree `-2` on the Riemann sphere.  The second plane carries the coordinates
(fibre, base) and the first the coordinates (base, fibre) at infinity.

## Main definitions and results

* `Manifold3.EightResolution.blowup`, `blowdown`: the map and its inverse.
* `Manifold3.EightResolution.blowupDiffeomorph`: the two maps as a partial diffeomorphism of
  `Manifold3.EightResolution.Plane`.
* `Manifold3.EightResolution.preservesAt_blowup`: it preserves the complex orientation.
* `Manifold3.EightResolution.Ruled`, with `Ruled.inl`, `Ruled.inr`, `Ruled.orientation` and
  `Ruled.zeroSection`.
-/

open Set Topology Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The map `(a, b) ↦ (b a², 1 / a)`. -/
def blowup (p : ℂ × ℂ) : ℂ × ℂ := (p.2 * p.1 ^ 2, p.1⁻¹)

/-- The inverse map `(A, B) ↦ (1 / B, A B²)`. -/
def blowdown (p : ℂ × ℂ) : ℂ × ℂ := (p.2⁻¹, p.1 * p.2 ^ 2)

/-- On `a ≠ 0` the inverse map undoes the map. -/
theorem blowdown_blowup {p : ℂ × ℂ} (h : p.1 ≠ 0) : blowdown (blowup p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [ne_eq] at h
  simp only [blowdown, blowup, inv_inv, Prod.mk.injEq, true_and]
  field_simp

/-- On `B ≠ 0` the map undoes its inverse. -/
theorem blowup_blowdown {p : ℂ × ℂ} (h : p.2 ≠ 0) : blowup (blowdown p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [ne_eq] at h
  simp only [blowdown, blowup, inv_inv, Prod.mk.injEq, and_true]
  field_simp

/-- The image of a point with `a ≠ 0` has `B ≠ 0`. -/
theorem blowup_snd_ne_zero {p : ℂ × ℂ} (h : p.1 ≠ 0) : (blowup p).2 ≠ 0 := inv_ne_zero h

/-- The preimage of a point with `B ≠ 0` has `a ≠ 0`. -/
theorem blowdown_fst_ne_zero {p : ℂ × ℂ} (h : p.2 ≠ 0) : (blowdown p).1 ≠ 0 := inv_ne_zero h

/-- The map is smooth where `a ≠ 0`. -/
theorem contDiffAt_blowup {p : ℂ × ℂ} (h : p.1 ≠ 0) : ContDiffAt ℝ ∞ blowup p :=
  (contDiffAt_snd.mul (contDiffAt_fst.pow 2)).prodMk (contDiffAt_fst.inv h)

/-- The inverse map is smooth where `B ≠ 0`. -/
theorem contDiffAt_blowdown {p : ℂ × ℂ} (h : p.2 ≠ 0) : ContDiffAt ℝ ∞ blowdown p :=
  (contDiffAt_snd.inv h).prodMk (contDiffAt_fst.mul (contDiffAt_snd.pow 2))

/-- A complex linear automorphism of `ℂ²` has positive real determinant. -/
theorem det_restrictScalars_pos (f : ℂ × ℂ →L[ℂ] ℂ × ℂ) (hf : f.det ≠ 0) :
    0 < (f.restrictScalars ℝ).det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hf

/-- The complex derivative of the map. -/
def blowupDeriv (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((2 * p.1 * p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      p.1 ^ 2 • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-(p.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- The map has the stated derivative. -/
theorem hasFDerivAt_blowup {p : ℂ × ℂ} (h : p.1 ≠ 0) :
    HasFDerivAt blowup (blowupDeriv p) p := by
  refine HasFDerivAt.prodMk ?_ ?_
  · have h1 := (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)).mul
      ((hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)).pow 2)
    refine h1.congr_fderiv ?_
    ext <;> simp [mul_comm, mul_left_comm]
  · have h1 := (hasDerivAt_inv h).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p))
    exact h1

/-- The complex Jacobian determinant of the map is `1`. -/
theorem det_blowupDeriv {p : ℂ × ℂ} (h : p.1 ≠ 0) : (blowupDeriv p).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, blowupDeriv]
  field_simp

/-- The map as a partial diffeomorphism of the plane. -/
def blowupDiffeomorph : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) Plane Plane ∞ where
  toFun x := Plane.mk (blowup (Plane.coe x))
  invFun x := Plane.mk (blowdown (Plane.coe x))
  source := {x | (Plane.coe x).1 ≠ 0}
  target := {x | (Plane.coe x).2 ≠ 0}
  map_source' _ h := by
    simp only [mem_ofPred_eq, Plane.coe_mk] at h ⊢
    exact blowup_snd_ne_zero h
  map_target' _ h := by
    simp only [mem_ofPred_eq, Plane.coe_mk] at h ⊢
    exact blowdown_fst_ne_zero h
  left_inv' _ h := by simp [blowdown_blowup h]
  right_inv' _ h := by simp [blowup_blowdown h]
  open_source := isOpen_ne.preimage (continuous_fst.comp Plane.continuous_coe)
  open_target := isOpen_ne.preimage (continuous_snd.comp Plane.continuous_coe)
  contMDiffOn_toFun _ h :=
    (Plane.contMDiffAt_of_contDiffAt (contDiffAt_blowup h)).contMDiffWithinAt
  contMDiffOn_invFun _ h :=
    (Plane.contMDiffAt_of_contDiffAt (contDiffAt_blowdown h)).contMDiffWithinAt

/-- The map is a local diffeomorphism where `a ≠ 0`. -/
theorem isLocalDiffeomorphAt_blowup {x : Plane} (h : (Plane.coe x).1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y => Plane.mk (blowup (Plane.coe y))) x :=
  ⟨blowupDiffeomorph, h, fun _ _ => rfl⟩

/-- The map preserves the complex orientation where `a ≠ 0`. -/
theorem preservesAt_blowup {x : Plane} (h : (Plane.coe x).1 ≠ 0) :
    Plane.orientation.PreservesAt Plane.orientation
      (fun y => Plane.mk (blowup (Plane.coe y))) x := by
  refine Plane.preservesAt_of_det_pos (contDiffAt_blowup h) ?_
  rw [((hasFDerivAt_blowup h).restrictScalars ℝ).fderiv]
  exact det_restrictScalars_pos _ (by rw [det_blowupDeriv h]; exact one_ne_zero)

/-- The data gluing two planes along the map. -/
def ruledGluing : Manifold.OpenGluing Plane Plane where
  U := ⟨blowupDiffeomorph.source, blowupDiffeomorph.open_source⟩
  V := ⟨blowupDiffeomorph.target, blowupDiffeomorph.open_target⟩
  σ x := Plane.mk (blowup (Plane.coe x))
  τ x := Plane.mk (blowdown (Plane.coe x))
  σ_mem _ h := blowupDiffeomorph.map_source h
  τ_mem _ h := blowupDiffeomorph.map_target h
  τ_σ _ h := blowupDiffeomorph.left_inv h
  σ_τ _ h := blowupDiffeomorph.right_inv h
  continuousOn_σ := blowupDiffeomorph.contMDiffOn_toFun.continuousOn
  continuousOn_τ := blowupDiffeomorph.contMDiffOn_invFun.continuousOn

/-- The open subset of the first plane. -/
theorem mem_ruledGluing_U {x : Plane} : x ∈ ruledGluing.U ↔ (Plane.coe x).1 ≠ 0 := Iff.rfl

/-- The open subset of the second plane. -/
theorem mem_ruledGluing_V {x : Plane} : x ∈ ruledGluing.V ↔ (Plane.coe x).2 ≠ 0 := Iff.rfl

/-- The gluing map of the two planes is smooth with smooth inverse. -/
theorem isSmooth_ruledGluing : ruledGluing.IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun _ h => (isLocalDiffeomorphAt_blowup h).contMDiffAt,
    fun _ h => Plane.contMDiffAt_of_contDiffAt (contDiffAt_blowdown h)⟩

/-- The gluing map of the two planes is `C¹` with `C¹` inverse. -/
theorem isSmooth_ruledGluing_one : ruledGluing.IsSmooth (𝓡∂ 4) 1 :=
  ⟨fun x h => (isSmooth_ruledGluing.1 x h).of_le (by simp),
    fun y h => (isSmooth_ruledGluing.2 y h).of_le (by simp)⟩

/-- The total space of the line bundle of degree `-2` on the Riemann sphere. -/
abbrev Ruled : Type := ruledGluing.Space

namespace Ruled

/-- The plane of the point at infinity of the base, with coordinates (base, fibre). -/
def inl (p : ℂ × ℂ) : Ruled := ruledGluing.inl (Plane.mk p)

/-- The plane of the point `0` of the base, with coordinates (fibre, base). -/
def inr (p : ℂ × ℂ) : Ruled := ruledGluing.inr (Plane.mk p)

/-- The plane at infinity is an open subset. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding inl :=
  ruledGluing.isOpenEmbedding_inl.comp (Homeomorph.mk Plane.coe.symm Plane.continuous_mk
    Plane.continuous_coe).isOpenEmbedding

/-- The plane at zero is an open subset. -/
theorem isOpenEmbedding_inr : IsOpenEmbedding inr :=
  ruledGluing.isOpenEmbedding_inr.comp (Homeomorph.mk Plane.coe.symm Plane.continuous_mk
    Plane.continuous_coe).isOpenEmbedding

/-- When points of the two planes agree. -/
theorem inl_eq_inr_iff {p q : ℂ × ℂ} : inl p = inr q ↔ p.1 ≠ 0 ∧ blowup p = q := by
  rw [inl, inr, Manifold.OpenGluing.inl_eq_inr_iff, mem_ruledGluing_U, Plane.coe_mk]
  rfl

/-- Every point lies in one of the two planes. -/
theorem exists_eq_inl_or_inr (x : Ruled) : ∃ p, x = inl p ∨ x = inr p := by
  obtain ⟨a | b, rfl⟩ := ruledGluing.surjective_proj x
  · exact ⟨Plane.coe a, Or.inl rfl⟩
  · exact ⟨Plane.coe b, Or.inr rfl⟩

/-- The total space is Hausdorff. -/
instance : T2Space Ruled := by
  refine ruledGluing.t2Space fun x y hx hy => ?_
  rw [mem_ruledGluing_U, not_not] at hx
  rw [mem_ruledGluing_V, not_not] at hy
  refine ⟨{x | ‖(Plane.coe x).1‖ < 1}, {y | ‖(Plane.coe y).2‖ < 1},
    isOpen_lt (continuous_fst.comp Plane.continuous_coe).norm continuous_const,
    isOpen_lt (continuous_snd.comp Plane.continuous_coe).norm continuous_const,
    by simp [hx], by simp [hy], fun z (hz : ‖(Plane.coe z).1‖ < 1) hzU hz' => ?_⟩
  change ‖((Plane.coe z).1)⁻¹‖ < 1 at hz'
  rw [mem_ruledGluing_U] at hzU
  rw [norm_inv] at hz'
  exact absurd hz' (not_lt.2 ((one_le_inv₀ (norm_pos_iff.2 hzU)).2 hz.le))

/-- The total space is a smooth manifold. -/
instance : IsManifold (𝓡∂ 4) ∞ Ruled := Manifold.OpenGluing.isManifold isSmooth_ruledGluing

/-- The complex orientation of the total space. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Ruled :=
  Classical.choose (Manifold.OpenGluing.exists_orientation isSmooth_ruledGluing_one
    Plane.orientation Plane.orientation fun _ h => preservesAt_blowup h)

/-- The plane at infinity carries the orientation. -/
theorem preserves_inl : Plane.orientation.Preserves orientation ruledGluing.inl :=
  (Classical.choose_spec (Manifold.OpenGluing.exists_orientation isSmooth_ruledGluing_one
    Plane.orientation Plane.orientation fun _ h => preservesAt_blowup h)).1

/-- The plane at zero carries the orientation. -/
theorem preserves_inr : Plane.orientation.Preserves orientation ruledGluing.inr :=
  (Classical.choose_spec (Manifold.OpenGluing.exists_orientation isSmooth_ruledGluing_one
    Plane.orientation Plane.orientation fun _ h => preservesAt_blowup h)).2

/-- The zero section: fibre coordinate `0`. -/
def zeroSection : Set Ruled := range (fun a => inl (a, 0)) ∪ range (fun b => inr (0, b))

/-- A point of the plane at infinity is on the zero section when its fibre coordinate is `0`. -/
theorem inl_mem_zeroSection {p : ℂ × ℂ} : inl p ∈ zeroSection ↔ p.2 = 0 := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · rw [← isOpenEmbedding_inl.injective ha]
    · obtain ⟨h, hp⟩ := inl_eq_inr_iff.1 hb.symm
      have h' := congrArg Prod.fst hp
      simpa [blowup, h] using h'
  · intro h
    exact Or.inl ⟨p.1, by rw [← h]⟩

/-- A point of the plane at zero is on the zero section when its fibre coordinate is `0`. -/
theorem inr_mem_zeroSection {p : ℂ × ℂ} : inr p ∈ zeroSection ↔ p.1 = 0 := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · obtain ⟨h, hp⟩ := inl_eq_inr_iff.1 ha
      have h' := congrArg Prod.fst hp
      simpa [blowup] using h'.symm
    · rw [← isOpenEmbedding_inr.injective hb]
  · intro h
    exact Or.inr ⟨p.2, by rw [← h]⟩

/-- The zero section is compact. -/
theorem isCompact_zeroSection : IsCompact zeroSection := by
  have h1 : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hl : Continuous fun a : ℂ => inl (a, 0) :=
    isOpenEmbedding_inl.continuous.comp (by fun_prop)
  have hr : Continuous fun b : ℂ => inr (0, b) :=
    isOpenEmbedding_inr.continuous.comp (by fun_prop)
  convert (h1.image hl).union (h1.image hr) using 1
  refine Subset.antisymm ?_ (union_subset_union (image_subset_range _ _) (image_subset_range _ _))
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · rcases le_total ‖a‖ 1 with ha | ha
    · exact Or.inl ⟨a, by simpa using ha, rfl⟩
    · have h0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ha)
      refine Or.inr ⟨a⁻¹, by simpa using inv_le_one_of_one_le₀ ha, ?_⟩
      exact (inl_eq_inr_iff.2 ⟨h0, by simp [blowup]⟩).symm
  · rcases le_total ‖b‖ 1 with hb | hb
    · exact Or.inr ⟨b, by simpa using hb, rfl⟩
    · have h0 : b ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hb)
      refine Or.inl ⟨b⁻¹, by simpa using inv_le_one_of_one_le₀ hb, ?_⟩
      exact inl_eq_inr_iff.2 ⟨inv_ne_zero h0, by simp [blowup]⟩

/-- The total space has a countable basis. -/
instance : SecondCountableTopology Ruled := by
  let U : Bool → Set Ruled := fun i => bif i then range ruledGluing.inl else range ruledGluing.inr
  have hU : ∀ i, SecondCountableTopology (U i) := by
    rintro (_ | _)
    · exact ruledGluing.isOpenEmbedding_inr.toIsEmbedding.toHomeomorph.symm.secondCountableTopology
    · exact ruledGluing.isOpenEmbedding_inl.toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun i => ?_) ?_
  · cases i
    · exact ruledGluing.isOpenEmbedding_inr.isOpen_range
    · exact ruledGluing.isOpenEmbedding_inl.isOpen_range
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨a | b, rfl⟩ := ruledGluing.surjective_proj x
    · exact ⟨true, mem_range_self a⟩
    · exact ⟨false, mem_range_self b⟩

end Ruled

end EightResolution

end Manifold3
