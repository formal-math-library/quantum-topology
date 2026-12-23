/-
Automorphisms of the closed disc from the half plane, and the balls about nodes.
-/
import Canon.Geometry.Manifold.Symplectic.StableDisc
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Collapse

/-!
# Reparametrisations of disc components

A disc bubble is found on the right half plane, at centres on the edge and at small scales.  The
Cayley map exchanges the closed disc and the closed half plane with `∞`, so the changes of
parameters are automorphisms of the disc, and they collapse the disc less the node towards the
parent to the node on the parent.

## Main definitions

* `Symplectic.GromovCompactness.halfSphere`: the closed right half plane with `∞`.
* `Symplectic.GromovCompactness.cayleyGL`: the Cayley map `z ↦ (1 - z) / (1 + z)`.

## Main results

* `isDiscAutomorphism_mul`, `isDiscAutomorphism_inv`: the automorphisms form a group.
* `cayleyGL_smul_mem_closedDisc`, `affineGL_smul_mem_halfSphere`: the disc and the half plane.
* `collapsesTo_sphereChild`: centres tending to a point, scales to zero.
* `isOpen_nodeBall`, `nodeBall_mem_nhds`, `exists_nodeBall_subset`: the balls about nodes.
-/

open Filter Topology Set Metric OnePoint Matrix JHolomorphic

noncomputable section

namespace Symplectic.GromovCompactness

/-- A point of the plane is in the closed disc of the sphere when its norm is at most one. -/
theorem coe_mem_closedDisc {z : ℂ} : (z : OnePoint ℂ) ∈ closedDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedDisc]

/-- The point at infinity is outside the disc. -/
theorem infty_notMem_closedDisc : (∞ : OnePoint ℂ) ∉ closedDisc := by
  simp [closedDisc]

/-- An automorphism of the disc is a transformation that keeps membership in the disc. -/
theorem isDiscAutomorphism_iff {g : GL (Fin 2) ℂ} :
    IsDiscAutomorphism g ↔ ∀ x : OnePoint ℂ, g • x ∈ closedDisc ↔ x ∈ closedDisc := by
  refine ⟨fun hg x => ?_, fun hg => ?_⟩
  · conv_lhs => rw [← hg]
    exact (MulAction.injective g).mem_set_image
  · ext x
    refine ⟨fun ⟨y, hy, he⟩ => he ▸ (hg y).2 hy, fun hx => ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩⟩
    exact (hg _).1 (by rwa [smul_inv_smul])

/-- Products of automorphisms of the disc are automorphisms. -/
theorem isDiscAutomorphism_mul {g h : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g)
    (hh : IsDiscAutomorphism h) : IsDiscAutomorphism (g * h) :=
  isDiscAutomorphism_iff.2 fun x => by
    rw [mul_smul, isDiscAutomorphism_iff.1 hg, isDiscAutomorphism_iff.1 hh]

/-- Inverses of automorphisms of the disc are automorphisms. -/
theorem isDiscAutomorphism_inv {g : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g) :
    IsDiscAutomorphism g⁻¹ :=
  isDiscAutomorphism_iff.2 fun x => by
    rw [← isDiscAutomorphism_iff.1 hg (g⁻¹ • x), smul_inv_smul]

/-- The closed right half plane with the point at infinity. -/
def halfSphere : Set (OnePoint ℂ) := insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z | 0 ≤ z.re})

/-- A point of the plane is in the half sphere when its real part is not negative. -/
theorem coe_mem_halfSphere {z : ℂ} : (z : OnePoint ℂ) ∈ halfSphere ↔ 0 ≤ z.re := by
  simp [halfSphere]

/-- The Cayley map `z ↦ (1 - z) / (1 + z)`. -/
def cayleyGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 1, 1] (by norm_num [det_fin_two])

/-- The value of the Cayley map at a point of the plane. -/
theorem cayleyGL_smul_coe (z : ℂ) : cayleyGL • (z : OnePoint ℂ) =
    if z + 1 = 0 then ∞ else (((1 - z) / (z + 1) : ℂ) : OnePoint ℂ) := by
  simp [cayleyGL, smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, sub_eq_add_neg, add_comm]

/-- The Cayley map takes `∞` to `-1`. -/
@[simp] theorem cayleyGL_smul_infty : cayleyGL • ∞ = ((-1 : ℂ) : OnePoint ℂ) := by
  simp [cayleyGL, smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]

/-- The Cayley map takes `0` to `1`. -/
@[simp] theorem cayleyGL_smul_zero : cayleyGL • ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  simp [cayleyGL_smul_coe]

/-- The Cayley map is an involution of the sphere. -/
theorem cayleyGL_smul_smul (x : OnePoint ℂ) : cayleyGL • cayleyGL • x = x := by
  induction x using OnePoint.rec with
  | infty => simp [cayleyGL_smul_coe]
  | coe z =>
    rw [cayleyGL_smul_coe]
    split_ifs with hz
    · simp [eq_neg_of_add_eq_zero_left hz]
    · rw [cayleyGL_smul_coe, if_neg]
      · congr 1
        field_simp
        ring
      · field_simp
        ring_nf
        norm_num

/-- The inverse of the Cayley map acts as the map itself. -/
theorem cayleyGL_inv_smul (x : OnePoint ℂ) : cayleyGL⁻¹ • x = cayleyGL • x := by
  rw [inv_smul_eq_iff, cayleyGL_smul_smul]

/-- The Cayley map carries the half sphere onto the disc. -/
theorem cayleyGL_smul_mem_closedDisc {x : OnePoint ℂ} :
    cayleyGL • x ∈ closedDisc ↔ x ∈ halfSphere := by
  induction x using OnePoint.rec with
  | infty => simp [coe_mem_closedDisc, halfSphere]
  | coe z =>
    rw [cayleyGL_smul_coe, coe_mem_halfSphere]
    split_ifs with hz
    · simp [infty_notMem_closedDisc, eq_neg_of_add_eq_zero_left hz]
    · rw [coe_mem_closedDisc, norm_div, div_le_one (norm_pos_iff.2 hz),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
        Complex.add_im]
      constructor <;> intro h <;> nlinarith

/-- An affine map with imaginary centre and positive scale keeps the half sphere. -/
theorem affineGL_smul_mem_halfSphere {c : ℂ} {r : ℝ} (hc : c.re = 0) (hr : 0 < r)
    {x : OnePoint ℂ} :
    affineGL c r (Complex.ofReal_ne_zero.2 hr.ne') • x ∈ halfSphere ↔ x ∈ halfSphere := by
  induction x using OnePoint.rec with
  | infty => rw [affineGL_smul_infty]
  | coe z =>
    rw [affineGL_smul_coe, coe_mem_halfSphere, coe_mem_halfSphere]
    simp [hc, mul_nonneg_iff_of_pos_left hr]

variable {ι : Type*} {l : Filter ι}

/-- **A sphere child.**  Centres tending to `c₀` and scales tending to zero collapse the plane to
`c₀`. -/
theorem collapsesTo_sphereChild {c : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, (r i : ℂ) ≠ 0) {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (hr0 : Tendsto r l (𝓝 0)) :
    CollapsesTo (fun i => affineGL (c i) (r i) (hr i)) l ∞ (c₀ : OnePoint ℂ) :=
  collapsesTo_affine hr hc ((Complex.continuous_ofReal.tendsto' _ _ Complex.ofReal_zero).comp hr0)

/-- The ball about a node is open. -/
theorem isOpen_nodeBall (x : OnePoint ℂ) (ε : ℝ) : IsOpen (nodeBall x ε) := by
  induction x using OnePoint.rec with
  | infty =>
    have : nodeBall (∞ : OnePoint ℂ) ε = (OnePoint.some '' closedBall (0 : ℂ) ε⁻¹)ᶜ := by
      ext y
      induction y using OnePoint.rec with
      | infty => simp [nodeBall]
      | coe z => simp [nodeBall]
    rw [this]
    exact ((isCompact_closedBall _ _).image continuous_coe).isClosed.isOpen_compl
  | coe z => exact isOpenMap_coe _ isOpen_ball

/-- The balls about a node are neighbourhoods of it. -/
theorem nodeBall_mem_nhds (x : OnePoint ℂ) {ε : ℝ} (hε : 0 < ε) : nodeBall x ε ∈ 𝓝 x := by
  induction x using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty (X := ℂ)).mem_iff.2
      ⟨closedBall 0 ε⁻¹, ⟨isClosed_closedBall, isCompact_closedBall 0 ε⁻¹⟩, ?_⟩
    rintro y (⟨z, hz, rfl⟩ | rfl)
    · exact Or.inr ⟨z, by simpa [mem_closedBall_zero_iff] using hz, rfl⟩
    · exact Or.inl rfl
  | coe z =>
    change ((↑) : ℂ → OnePoint ℂ) '' ball z ε ∈ 𝓝 (z : OnePoint ℂ)
    rw [nhds_coe_eq]
    exact image_mem_map (ball_mem_nhds z hε)

/-- Every neighbourhood of a node contains a ball about it. -/
theorem exists_nodeBall_subset (x : OnePoint ℂ) {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 x) :
    ∃ ε > (0 : ℝ), ∀ ε' ∈ Ioc 0 ε, nodeBall x ε' ⊆ U := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨s, hs, hsU⟩ := (hasBasis_nhds_infty (X := ℂ)).mem_iff.1 hU
    obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
    refine ⟨(max R 1)⁻¹, inv_pos.2 (lt_max_of_lt_right one_pos), fun ε' hε' y hy => hsU ?_⟩
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · exact Or.inr rfl
    · refine Or.inl ⟨z, fun hzs => ?_, rfl⟩
      have h1 := (le_inv_comm₀ hε'.1 (lt_max_of_lt_right one_pos)).1 hε'.2
      exact (((hR z hzs).trans (le_max_left R 1)).trans h1).not_gt hz
  | coe z =>
    rw [nhds_coe_eq, mem_map] at hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ε, hε, fun ε' hε' => image_subset_iff.2 ((ball_subset_ball hε'.2).trans hsub)⟩

end Symplectic.GromovCompactness
