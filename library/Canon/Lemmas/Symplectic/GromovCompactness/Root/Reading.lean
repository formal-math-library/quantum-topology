/-
Sequences of discs read on the half plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleNode
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Conformal
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Frames

/-!
# Readings on the half plane

A disc is a map of the Riemann sphere that matters on the right half plane with `∞`, and it is
studied through its readings `z ↦ f (A z)` for the transformations `A` that preserve that half
sphere.  The root of a limit is a limit of one such sequence of readings, at infinity as well,
with all of the energy accounted for.

## Main definitions

* `Symplectic.GromovCompactness.invGL`: the inversion as an element of `GL₂(ℂ)`.
* `Symplectic.GromovCompactness.halfReading f A`: the reading.
* `Symplectic.GromovCompactness.IsDiscSequence`: the abstract sequence of discs.
* `Symplectic.GromovCompactness.IsRootLimit`: the limit at the root.
* `Symplectic.GromovCompactness.nodeWeight`: boundary points count once, interior ones twice.
-/

open Set Filter Metric Matrix
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The inversion `z ↦ 1 / z` as an element of `GL₂(ℂ)`. -/
def invGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by norm_num [det_fin_two])

/-- The inversion is its own inverse. -/
theorem invGL_mul_invGL : invGL * invGL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invGL, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- Off `0` the inversion is the inversion of the plane. -/
theorem invGL_smul_planePoint {x : ℝ × ℝ} (hx : x ≠ 0) :
    invGL • planePoint x = planePoint (planeInv x) := by
  have hx' : Complex.equivRealProdCLM.symm x ≠ 0 := by simpa using hx
  rw [planePoint, planePoint, planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply]
  simp [invGL, OnePoint.smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, hx']

/-- The inversion takes `0` to `∞`. -/
theorem invGL_smul_planePoint_zero : invGL • planePoint 0 = OnePoint.infty := by
  simp [invGL, planePoint, OnePoint.smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero]

/-- The inversion takes `∞` to `0`. -/
theorem invGL_smul_infty : invGL • (OnePoint.infty : OnePoint ℂ) = planePoint 0 := by
  rw [← invGL_smul_planePoint_zero, ← mul_smul, invGL_mul_invGL, one_smul]

/-- The transformation preserves the half plane with `∞`. -/
def PreservesHalfSphere (A : GL (Fin 2) ℂ) : Prop :=
  ∀ x : OnePoint ℂ, A • x ∈ halfSphere ↔ x ∈ halfSphere

/-- The identity does. -/
theorem preservesHalfSphere_one : PreservesHalfSphere 1 := fun x => by rw [one_smul]

/-- So does a product. -/
theorem PreservesHalfSphere.mul {A B : GL (Fin 2) ℂ} (hA : PreservesHalfSphere A)
    (hB : PreservesHalfSphere B) : PreservesHalfSphere (A * B) := fun x => by
  rw [mul_smul, hA, hB]

/-- So does an affine map with centre on the edge and positive scale. -/
theorem preservesHalfSphere_planeFrame {c : ℝ × ℝ} {r : ℝ} (hc : c.1 = 0) (hr : 0 < r) :
    PreservesHalfSphere (planeFrame c r) := fun x => by
  rw [planeFrame_eq hr.ne', affineGL_smul_mem_halfSphere
    (by simp [Complex.equivRealProdCLM_symm_apply, hc]) hr]

/-- So does the inversion. -/
theorem preservesHalfSphere_invGL : PreservesHalfSphere invGL := fun x => by
  induction x using OnePoint.rec with
  | infty => simp [invGL_smul_infty, planePoint, halfSphere]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 := invGL_smul_planePoint_zero
      rw [planePoint, map_zero] at h0
      rw [h0]
      simp [halfSphere]
    · have : invGL • (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
        simp [invGL, OnePoint.smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, hz]
      rw [this, coe_mem_halfSphere, coe_mem_halfSphere, Complex.inv_re]
      have hpos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
      exact ⟨fun h => by simpa [hpos.ne'] using mul_nonneg h hpos.le,
        fun h => div_nonneg h hpos.le⟩

/-- Read on the disc it is an automorphism of the disc. -/
theorem PreservesHalfSphere.isDiscAutomorphism {A : GL (Fin 2) ℂ} (hA : PreservesHalfSphere A) :
    JHolomorphic.IsDiscAutomorphism (cayleyGL * A * cayleyGL) :=
  isDiscAutomorphism_iff.2 fun x => by
    rw [mul_smul, mul_smul, cayleyGL_smul_mem_closedDisc, hA, ← cayleyGL_smul_mem_closedDisc,
      cayleyGL_smul_smul]

/-- The reading on the plane of a map of the sphere after a transformation. -/
def halfReading {X : Type*} (f : OnePoint ℂ → X) (A : GL (Fin 2) ℂ) (z : ℝ × ℝ) : X :=
  f (A • planePoint z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- A reading of a reparametrised map is a reading. -/
theorem halfReading_comp (f : OnePoint ℂ → X) (A B : GL (Fin 2) ℂ) :
    halfReading (fun x => f (A • x)) B = halfReading f (A * B) := by
  funext z
  simp [halfReading, mul_smul]

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- A reading after an affine map is a reading. -/
theorem halfReading_mul_planeFrame (f : OnePoint ℂ → X) (A : GL (Fin 2) ℂ) {c : ℝ × ℝ} {r : ℝ}
    (hr : r ≠ 0) : halfReading f (A * planeFrame c r) = halfReading f A ∘ affineMap c r := by
  funext z
  simp only [halfReading, Function.comp_apply, mul_smul, planeFrame_smul_planePoint hr]

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- A reading after the inversion is the reading at the inverse point. -/
theorem halfReading_mul_invGL_apply (f : OnePoint ℂ → X) (A : GL (Fin 2) ℂ) {x : ℝ × ℝ}
    (hx : x ≠ 0) : halfReading f (A * invGL) x = halfReading f A (planeInv x) := by
  simp only [halfReading, mul_smul, invGL_smul_planePoint hx]

/-- A sequence of discs, given as maps of the sphere: every reading of the `n`-th on the half
plane is a curve for `J (some (κ n))` of energy `E₀ n`, and these energies are bounded by `C`. -/
structure IsDiscSequence (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ) : Prop where
  /-- The structures run towards the limit. -/
  index : Tendsto κ atTop atTop
  /-- The readings are curves. -/
  holomorphic : ∀ n A, PreservesHalfSphere A →
    IsHolomorphicOn L (J (some (κ n))) halfPlane univ (halfReading (F n) A)
  /-- All readings have one energy. -/
  energy_eq : ∀ n A, PreservesHalfSphere A →
    energyOn Ω e halfPlane (halfReading (F n) A) univ = ENNReal.ofReal (E₀ n)
  /-- It is not negative. -/
  nonneg : ∀ n, 0 ≤ E₀ n
  /-- It is bounded. -/
  le : ∀ n, E₀ n ≤ C

/-- The limit `w` at the root of the discs `F n`, with `w'` about infinity and the points `B` of
concentration of the amounts `mass`: nothing is lost. -/
structure IsRootLimit (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ħ : ℝ)
    (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
    (mass : ℝ × ℝ → ℝ) : Prop where
  /-- The limit is holomorphic on the half plane. -/
  holomorphic : IsHolomorphicOn L J₀ halfPlane univ w
  /-- So it is about infinity. -/
  holomorphic_inv : IsHolomorphicOn L J₀ halfPlane univ w'
  /-- The two agree. -/
  inv_eq : ∀ x, x ≠ 0 → w' x = w (planeInv x)
  /-- The energy is finite. -/
  energy_ne_top : energyOn Ω e halfPlane w univ ≠ ⊤
  /-- The points lie on the half plane. -/
  subset : (B : Set (ℝ × ℝ)) ⊆ halfPlane
  /-- The convergence. -/
  tendsto : TendstoSmoothlyOn e halfPlane (B : Set (ℝ × ℝ))ᶜ (fun n => halfReading (F n) 1) w
  /-- The convergence about infinity. -/
  tendsto_inv : TendstoSmoothlyOn e halfPlane (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ
    (fun n => halfReading (F n) invGL) w'
  /-- The amounts concentrate at the points. -/
  hasMassAt : ∀ z ∈ B, HasMassAt Ω e halfPlane (fun n => halfReading (F n) 1) z (mass z)
  /-- Each amount is at least the quantum. -/
  le_mass : ∀ z ∈ B, ħ ≤ mass z
  /-- Nothing is lost. -/
  tendsto_energy : Tendsto E₀ atTop
    (𝓝 ((energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z))

/-- The weight of a set of points of the half plane: one for a point of the edge, two for a point
inside. -/
def nodeWeight (B : Finset (ℝ × ℝ)) : ℕ := ∑ z ∈ B, if z.1 = 0 then 1 else 2

/-- More points weigh more. -/
theorem nodeWeight_mono {B B' : Finset (ℝ × ℝ)} (h : B ⊆ B') : nodeWeight B ≤ nodeWeight B' :=
  Finset.sum_le_sum_of_subset h

/-- A set weighs at least the number of its points. -/
theorem card_le_nodeWeight (B : Finset (ℝ × ℝ)) : B.card ≤ nodeWeight B := by
  rw [Finset.card_eq_sum_ones, nodeWeight]
  exact Finset.sum_le_sum fun z _ => by split_ifs <;> norm_num

variable {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {C : ℝ}

/-- A sequence of discs after preserving transformations is one. -/
theorem IsDiscSequence.comp_smul (h : IsDiscSequence L e Ω J κ F E₀ C) {A : ℕ → GL (Fin 2) ℂ}
    (hA : ∀ n, PreservesHalfSphere (A n)) :
    IsDiscSequence L e Ω J κ (fun n x => F n (A n • x)) E₀ C where
  index := h.index
  holomorphic n B hB := by
    rw [halfReading_comp]
    exact h.holomorphic n _ ((hA n).mul hB)
  energy_eq n B hB := by
    rw [halfReading_comp]
    exact h.energy_eq n _ ((hA n).mul hB)
  nonneg := h.nonneg
  le := h.le

/-- A subsequence of a sequence of discs is one. -/
theorem IsDiscSequence.comp (h : IsDiscSequence L e Ω J κ F E₀ C) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    IsDiscSequence L e Ω J (κ ∘ φ) (F ∘ φ) (E₀ ∘ φ) C where
  index := h.index.comp hφ
  holomorphic n := h.holomorphic (φ n)
  energy_eq n := h.energy_eq (φ n)
  nonneg n := h.nonneg (φ n)
  le n := h.le (φ n)

/-- The energy of every reading is finite. -/
theorem IsDiscSequence.energy_ne_top (h : IsDiscSequence L e Ω J κ F E₀ C) (n : ℕ)
    {A : GL (Fin 2) ℂ} (hA : PreservesHalfSphere A) :
    energyOn Ω e halfPlane (halfReading (F n) A) univ ≠ ⊤ := by
  rw [h.energy_eq n A hA]
  exact ENNReal.ofReal_ne_top

variable {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}
  {w w' : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- A subsequence has the same root limit. -/
theorem IsRootLimit.comp (h : IsRootLimit L e Ω J₀ ħ F E₀ w w' B mass) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    IsRootLimit L e Ω J₀ ħ (F ∘ φ) (E₀ ∘ φ) w w' B mass where
  holomorphic := h.holomorphic
  holomorphic_inv := h.holomorphic_inv
  inv_eq := h.inv_eq
  energy_ne_top := h.energy_ne_top
  subset := h.subset
  tendsto := h.tendsto.comp_subseq hφ
  tendsto_inv := h.tendsto_inv.comp_subseq hφ
  hasMassAt z hz := (h.hasMassAt z hz).comp_subseq hφ
  le_mass := h.le_mass
  tendsto_energy := h.tendsto_energy.comp hφ

/-- Translations along the edge keep the half plane. -/
theorem affineMap_mem_halfPlane_iff {c : ℝ × ℝ} (hc : c.1 = 0) {r : ℝ} (hr : 0 < r) (ζ : ℝ × ℝ) :
    affineMap c r ζ ∈ halfPlane ↔ ζ ∈ halfPlane :=
  (show c ∈ scalingCentres halfPlane by rw [scalingCentres_halfPlane]; exact hc) r hr ζ

end Symplectic.GromovCompactness
