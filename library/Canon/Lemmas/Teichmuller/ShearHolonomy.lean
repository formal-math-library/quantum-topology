/-
The holonomy of a hyperbolic structure with shear parameters, read on the universal covering
space of the surface.
-/
import Canon.Lemmas.Teichmuller.ShearExistence
import Canon.Lemmas.Teichmuller.ShearRigidity
import Canon.Lemmas.Teichmuller.UniversalCover
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Shear
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The holonomy of a development with shear parameters

Let `π : X → S` be the universal covering of a surface, and let `dev : X → ℍ` have shear
parameters along an ideal triangulation of `S` (`Teichmuller.IsShearCoordinates`).

A covering transformation permutes the lifted faces, and one Möbius transformation carries the
triangle developed from every lifted face to the triangle developed from its image; when the
covering is the quotient covering of the action of a group `G`, these transformations form the
only homomorphism `G → PSL(2, ℝ)` that carries the developed triangles as the group carries the
lifted faces.  When `dev` is moreover a developing map (`Teichmuller.IsDevelopment`), every
element `γ` of `G` changes it by a Möbius transformation, whose matrix is unique up to sign, and
the classes of these matrices form a homomorphism.  Two maps with the same shear parameters
give conjugate homomorphisms, because the families of their developed triangles differ by one
Möbius transformation.  Finally, positive numbers on the edges, equal to `1` on the boundary
edges, are the shear parameters of a developing map on any universal covering space that is
locally path-connected: the structure constructed in `Teichmuller.exists_developedFaces` on
some covering space is pulled back along the lift of the projection.

## Main statements

* `Teichmuller.sl2_mk_eq_mk_iff`: two matrices of `SL(2, ℝ)` have the same class in
  `PSL(2, ℝ)` exactly when they are equal up to sign.
* `Teichmuller.IsDevelopment.exists_smul_eq`: the matrix of a covering transformation.
* `Teichmuller.IsShearCoordinates.mk_eq_mk_of_smul_eq`: it is unique up to sign.
* `Teichmuller.IsShearCoordinates.exists_monoidHom`: the holonomy is a homomorphism.
* `Teichmuller.IsShearCoordinates.exists_conj_eq`: two maps with the same shear parameters have
  conjugate holonomies.
* `Teichmuller.IsShearCoordinates.exists_smul_smul_eq_comp`: a covering transformation moves
  the developed triangles by an isometry.
* `Teichmuller.IsShearCoordinates.existsUnique_monoidHom_faces`: the homomorphism of the
  covering transformations, read on the developed triangles.
* `Teichmuller.IsDevelopment.comp_continuousMap`,
  `Teichmuller.isShearCoordinates_comp_of_developedFaces`,
  `Teichmuller.IsShearCoordinates.comp_continuousMap`: a developing map, and shear parameters,
  read on another covering space.
* `Teichmuller.IsDevelopment.smul`, `Teichmuller.IsShearCoordinates.smul`: a developing map,
  and a map with shear parameters, followed by a Möbius transformation.
* `Teichmuller.exists_isShearCoordinates_of_isCoveringMap`,
  `Teichmuller.exists_isShearCoordinates_of_simplyConnected`: existence on a universal
  covering space.
* `Teichmuller.IsShearCoordinates.exists_isDevelopment_faces`: a developing map with the same
  developed triangles.
* `Teichmuller.IsTangentLift.eq_or_eq_neg_of_smul_eq`: the matrix obtained along a curve that
  a Möbius transformation shifts by one period.
-/

open UpperHalfPlane Topology Surface
open scoped MatrixGroups

namespace Teichmuller

/-! ### Matrices up to sign -/

/-- The matrix `-1` is central in `SL(2, ℝ)`. -/
theorem neg_one_mem_center : (-1 : SL(2, ℝ)) ∈ Subgroup.center SL(2, ℝ) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Two matrices of `SL(2, ℝ)` have the same class in `PSL(2, ℝ)` exactly when they are equal
up to sign. -/
theorem sl2_mk_eq_mk_iff {A B : SL(2, ℝ)} :
    (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)) ↔ A = B ∨ A = -B := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    have hr2 : r = 1 ∨ r = -1 := by
      have h2 : r ^ 2 = 1 := by simpa using hr
      have h0 : (r - 1) * (r + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hr2 with rfl | rfl
    · left
      have e : A⁻¹ * B = 1 := by
        apply Subtype.ext
        rw [← hA]
        simp
      exact (inv_mul_eq_one.1 e)
    · right
      have e : A⁻¹ * B = -1 := by
        apply Subtype.ext
        rw [← hA]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have e' : B = A * -1 := by rw [← e, mul_inv_cancel_left]
      rw [e']
      simp
  · rintro (rfl | rfl)
    · simp
    · have e : (-B)⁻¹ * B = -1 := by
        rw [inv_mul_eq_iff_eq_mul]
        simp
      rw [e]
      exact neg_one_mem_center

/-- Two matrices of `SL(2, ℝ)` that act in the same way on the upper half-plane have the same
class in `PSL(2, ℝ)`. -/
theorem sl2_mk_eq_mk_of_forall_smul_eq {A B : SL(2, ℝ)} (h : ∀ z : ℍ, A • z = B • z) :
    (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)) := by
  have hfix : ∀ z : ℍ, (B⁻¹ * A) • z = z := fun z => by rw [mul_smul, h z, inv_smul_smul]
  rw [sl2_mk_eq_mk_iff]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (B⁻¹ * A) UpperHalfPlane.I
    (Filter.Eventually.of_forall hfix) with e | e
  · left
    rw [← mul_one B, ← e, mul_inv_cancel_left]
  · right
    rw [← mul_neg_one B, ← e, mul_inv_cancel_left]

/-- Two matrices of `SL(2, ℝ)` with the same class in `PSL(2, ℝ)` act in the same way on the
upper half-plane. -/
theorem sl2_smul_eq_of_mk_eq_mk {A B : SL(2, ℝ)} (h : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)))
    (z : ℍ) : A • z = B • z := by
  rcases sl2_mk_eq_mk_iff.1 h with rfl | rfl
  · rfl
  · exact neg_smul_eq B z

/-- Conjugate matrices have the same trace. -/
theorem sl2_trace_conj (B A : SL(2, ℝ)) :
    Matrix.trace ((B * A * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- The square of the trace of a matrix of `SL(2, ℝ)` depends only on its class in
`PSL(2, ℝ)`. -/
theorem sl2_trace_sq_eq_of_mk_eq_mk {A B : SL(2, ℝ)} (h : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ))) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  rcases sl2_mk_eq_mk_iff.1 h with rfl | rfl
  · rfl
  · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_sq]

/-! ### The lift of the holonomy along a curve -/

/-- Let a Möbius transformation `A` shift a curve `c` of the upper half-plane by one period,
`A • c t = c (t + 1)`, the curve being differentiable with non-zero velocity at time `0`.  Then
the matrix obtained by following the direction of the curve from time `0` to time `1`
(`Teichmuller.IsTangentLift`) is `A` or `-A`: both transformations carry the point `c 0` and
the direction of the curve there to the point `c 1` and the direction of the curve there. -/
theorem IsTangentLift.eq_or_eq_neg_of_smul_eq {c : ℝ → ℍ} {A M : SL(2, ℝ)}
    (hM : IsTangentLift c M) (hA : ∀ t, A • c t = c (t + 1))
    (hd0 : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0)
    (hreg : deriv (fun s => (c s : ℂ)) 0 ≠ 0) : A = M ∨ A = -M := by
  have hA0 : A • c 0 = c 1 := by simpa using hA 0
  have e1 := deriv_sl2_smul A c 0 hd0
  have e2 : deriv (fun s => ((A • c s : ℍ) : ℂ)) 0 = deriv (fun s => (c s : ℂ)) 1 := by
    have e3 : (fun s => ((A • c s : ℍ) : ℂ)) = fun s => ((c (s + 1) : ℍ) : ℂ) := by
      funext s
      rw [hA s]
    rw [e3]
    have e4 := deriv_comp_add_const (fun s => (c s : ℂ)) 1 0
    simpa using e4
  obtain ⟨g, -, -, h1, H⟩ := hM
  obtain ⟨hz, μ, hμ, hv⟩ := H 1 (by simp)
  rw [h1] at hz hv
  rw [deriv_sl2_smul_eq_iff M c hd0] at hv
  have hfix : (M⁻¹ * A) • c 0 = c 0 := by
    rw [mul_smul, hA0, ← hz, inv_smul_smul]
  have hpm : M⁻¹ * A = 1 ∨ M⁻¹ * A = -1 := by
    refine sl2_eq_one_or_neg_one_of_fix _ (c 0) hfix μ hμ ?_
    have hden := sl2_denom_mul M⁻¹ A (c 0)
    have hinv := sl2_denom_inv M (c 0)
    rw [hA0, ← hz] at hden
    have hMne := sl2_denom_ne_zero M (c 0)
    have hAne := sl2_denom_ne_zero A (c 0)
    have e5 : ((M⁻¹ 1 0 : ℝ) : ℂ) * ((M • c 0 : ℍ) : ℂ) + ((M⁻¹ 1 1 : ℝ) : ℂ) =
        (((M 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((M 1 1 : ℝ) : ℂ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hinv
    rw [hden, e5]
    rw [← e2, e1] at hv
    generalize ((M 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((M 1 1 : ℝ) : ℂ) = DM at hMne hv ⊢
    generalize ((A 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((A 1 1 : ℝ) : ℂ) = DA at hAne hv ⊢
    generalize deriv (fun s => (c s : ℂ)) 0 = v at hreg hv
    have key : (μ : ℂ) * DM ^ 2 = DA ^ 2 := by
      have h3 : DA ^ 2 * v = (μ * DM ^ 2) * v := by
        calc DA ^ 2 * v = DA ^ 2 * (μ * DM ^ 2 * (v / DA ^ 2)) := by rw [← hv]
          _ = (μ * DM ^ 2) * v := by field_simp
      exact (mul_right_cancel₀ hreg h3).symm
    field_simp
    linear_combination -key
  rcases hpm with h | h
  · left
    have := congrArg (fun x => M * x) h
    simpa using this
  · right
    have := congrArg (fun x => M * x) h
    simpa using this

variable {S X F E G : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [MulAction G X]

/-! ### The matrices of the covering transformations -/

/-- A surface with shear parameters has a face: its universal covering space is not empty. -/
theorem IsShearCoordinates.nonempty_faces {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) : Nonempty F := by
  have := h.1.1
  obtain ⟨a⟩ : Nonempty X := inferInstance
  obtain ⟨f, -, -⟩ := IdealRealization.exists_rep (T.toHomeomorph.symm (π a))
  exact ⟨f⟩

/-- The universal covering space of a surface with shear parameters is connected. -/
theorem IsShearCoordinates.preconnectedSpace {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) : PreconnectedSpace X :=
  have := h.1.1
  inferInstance

/-- A translate of a lifted face by an element of the group is a lifted face. -/
theorem IsFaceLift.smul {T : IdealTriangulation S F E} {π : X → S}
    (hπ : IsQuotientCoveringMap π G) {f : F} {J : idealTriangle → X} (hJ : IsFaceLift T π f J)
    (γ : G) : IsFaceLift T π f fun y => γ • J y :=
  have := hπ.toContinuousConstSMul
  ⟨(continuous_const_smul γ).comp hJ.1, fun y => (hπ.map_smul γ).trans (hJ.2 y)⟩

/-- On a connected covering space that is the quotient covering of a group action, every
element of the group changes a developing map by a Möbius transformation. -/
theorem IsDevelopment.exists_smul_eq [PreconnectedSpace X] {π : X → S} {dev : X → ℍ}
    (h : IsDevelopment π dev) (hπ : IsQuotientCoveringMap π G) (γ : G) :
    ∃ A : SL(2, ℝ), ∀ c, dev (γ • c) = A • dev c := by
  have := hπ.toContinuousConstSMul
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · exact ⟨1, fun c => (hX.false c).elim⟩
  obtain ⟨φ, A, hφa, hφπ, hφdev⟩ := h.2.2.2 a (γ • a) (hπ.map_smul γ).symm
  have e : (φ : X → X) = fun c => γ • c :=
    h.1.eq_of_comp_eq φ.continuous (continuous_const_smul γ)
      (funext fun c => by simp [hφπ, hπ.map_smul]) a hφa
  exact ⟨A, fun c => by rw [← hφdev c, e]⟩

/-- A surface with shear parameters has a lifted face. -/
theorem IsShearCoordinates.exists_isFaceLift {T : IdealTriangulation S F E}
    {π : X → S} {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) :
    ∃ (f : F) (J : idealTriangle → X), IsFaceLift T π f J := by
  obtain ⟨f⟩ := h.nonempty_faces
  obtain ⟨y₀, hy₀⟩ := isConnected_idealTriangle.nonempty
  obtain ⟨a, ha⟩ := h.1.2.2 (T.faceMap f ⟨y₀, hy₀⟩)
  obtain ⟨J, hJ, -⟩ := Teichmuller.exists_isFaceLift T h.1.2.1 f ⟨y₀, hy₀⟩ ha
  exact ⟨f, J, hJ⟩

/-- The matrix by which a transformation of the universal covering space changes a map with
shear parameters is unique up to sign: two such matrices agree on a developed face, which is an
ideal triangle. -/
theorem IsShearCoordinates.mk_eq_mk_of_smul_eq {T : IdealTriangulation S F E}
    {π : X → S} {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {φ : X → X}
    {A B : SL(2, ℝ)} (hA : ∀ c, dev (φ c) = A • dev c) (hB : ∀ c, dev (φ c) = B • dev c) :
    (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)) := by
  obtain ⟨f, J, hJ⟩ := h.exists_isFaceLift
  obtain ⟨A₀, hA₀⟩ := h.2.2.2.2.1 f J hJ
  have h₁ : IsStandardFace (fun y => (A₀ * A⁻¹) • dev (φ (J y))) 0 := by
    simpa only [hA, mul_smul, inv_smul_smul] using hA₀
  have h₂ : IsStandardFace (fun y => (A₀ * B⁻¹) • dev (φ (J y))) 0 := by
    simpa only [hB, mul_smul, inv_smul_smul] using hA₀
  have key : ∀ z : ℍ, A⁻¹ • z = B⁻¹ • z := fun z => by
    have := IsStandardFace.smul_eq_smul h₁ h₂ z
    rwa [mul_smul, mul_smul, smul_left_cancel_iff] at this
  have := sl2_mk_eq_mk_of_forall_smul_eq key
  rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv] at this
  exact inv_injective this

/-- The holonomy of a developing map with shear parameters is a homomorphism: on the universal
covering space, the quotient covering of the action of a group `G`, the classes in `PSL(2, ℝ)`
of the matrices by which the elements of `G` change the developing map form a homomorphism of
groups. -/
theorem IsShearCoordinates.exists_monoidHom {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) (hd : IsDevelopment π dev)
    (hπ : IsQuotientCoveringMap π G) :
    ∃ r : G →* PSL(2, ℝ), ∀ γ : G, ∃ A : SL(2, ℝ),
      (A : PSL(2, ℝ)) = r γ ∧ ∀ c, dev (γ • c) = A • dev c := by
  have := h.preconnectedSpace
  choose A hA using fun γ : G => hd.exists_smul_eq hπ γ
  refine ⟨MonoidHom.mk' (fun γ => (A γ : PSL(2, ℝ))) fun γ γ' => ?_, fun γ => ⟨A γ, rfl, hA γ⟩⟩
  rw [← QuotientGroup.mk_mul]
  refine h.mk_eq_mk_of_smul_eq (φ := fun c => (γ * γ') • c) (hA (γ * γ')) fun c => ?_
  rw [mul_smul, hA γ, hA γ', mul_smul]

/-- Two maps with the same shear parameters on the universal covering space, the quotient
covering of the action of a group, have conjugate holonomies: one Möbius transformation `g`
carries the family of the triangles developed by the first map to the family developed by the
second, so the matrices `A` and `A'` by which an element of the group changes the two maps
satisfy `A' = ± g A g⁻¹`. -/
theorem IsShearCoordinates.exists_conj_eq {T : IdealTriangulation S F E} {π : X → S}
    {dev dev' : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x)
    (h' : IsShearCoordinates T π dev' x) (hπ : IsQuotientCoveringMap π G) :
    ∃ g : SL(2, ℝ), ∀ (γ : G) (A A' : SL(2, ℝ)), (∀ c, dev (γ • c) = A • dev c) →
      (∀ c, dev' (γ • c) = A' • dev' c) → (A' : PSL(2, ℝ)) = (g * A * g⁻¹ : SL(2, ℝ)) := by
  have := h.preconnectedSpace
  obtain ⟨g, hg⟩ := exists_smul_smul_eq_of_developedFaces h.1.2.1 h.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2 h'.2.2.2.2.1 h'.2.2.2.2.2
  refine ⟨g, fun γ A A' hA hA' => ?_⟩
  obtain ⟨f, J, hJ⟩ := h.exists_isFaceLift
  obtain ⟨m, hm⟩ := h.2.2.2.2.1 f J hJ
  obtain ⟨m', hm'⟩ := h'.2.2.2.2.1 f J hJ
  have e₁ : ∀ z : ℍ, m' • g • z = m • z := hg f J hJ 0 m m' hm hm'
  have hm₁ : IsStandardFace (fun y => (m * A⁻¹) • dev (γ • J y)) 0 := by
    simpa only [hA, mul_smul, inv_smul_smul] using hm
  have hm₁' : IsStandardFace (fun y => (m' * A'⁻¹) • dev' (γ • J y)) 0 := by
    simpa only [hA', mul_smul, inv_smul_smul] using hm'
  have e₂ : ∀ z : ℍ, (m' * A'⁻¹) • g • z = (m * A⁻¹) • z :=
    hg f (fun y => γ • J y) (hJ.smul hπ γ) 0 (m * A⁻¹) (m' * A'⁻¹) hm₁ hm₁'
  have key : ∀ z : ℍ, A' • z = (g * A * g⁻¹) • z := fun z => by
    have h2 := e₂ (A • g⁻¹ • z)
    have h1 := e₁ (g⁻¹ • z)
    rw [mul_smul, mul_smul, inv_smul_smul, ← h1, smul_left_cancel_iff] at h2
    rw [mul_smul, mul_smul]
    have h3 := congrArg (fun w => A' • w) h2
    simp only [smul_inv_smul] at h3
    exact h3.symm
  exact sl2_mk_eq_mk_of_forall_smul_eq key

/-! ### The covering transformations and the developed triangles -/

/-- **A covering transformation moves the developed triangles by an isometry.**  Let `dev` have
shear parameters on the universal covering space, and let `φ` be a continuous map of the
covering space to itself that commutes with the projection, such as a covering transformation.
Then one Möbius transformation `g` carries the triangle developed from every lifted face `J` to
the triangle developed from the lifted face `φ ∘ J`, corner to corner: `g` followed by a
transformation that puts the second triangle in normal form is the transformation that puts the
first triangle in the same normal form.  The reason is that `dev ∘ φ` has the same shear
parameters as `dev`. -/
theorem IsShearCoordinates.exists_smul_smul_eq_comp {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {φ : X → X}
    (hφ : Continuous φ) (hφπ : ∀ c, π (φ c) = π c) :
    ∃ g : SL(2, ℝ), ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∀ (k : Fin 3) (a a' : SL(2, ℝ)), IsStandardFace (fun y => a • dev (J y)) k →
        IsStandardFace (fun y => a' • dev (φ (J y))) k → ∀ z : ℍ, a' • g • z = a • z := by
  have := h.preconnectedSpace
  have hlift : ∀ {f : F} {J : idealTriangle → X}, IsFaceLift T π f J →
      IsFaceLift T π f fun y => φ (J y) := fun hJ =>
    ⟨hφ.comp hJ.1, fun y => (hφπ _).trans (hJ.2 y)⟩
  exact exists_smul_smul_eq_of_developedFaces (dev' := fun c => dev (φ c)) h.1.2.1 h.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2 (fun f J hJ => h.2.2.2.2.1 f _ (hlift hJ))
    fun f f' k k' hne hs J J' hJ hJ' hag => h.2.2.2.2.2 f f' k k' hne hs _ _ (hlift hJ)
      (hlift hJ') fun y y' hy hy' hyy => congrArg φ (hag y y' hy hy' hyy)

/-- **The homomorphism of the covering transformations.**  Let `dev` have shear parameters on
the universal covering space, the quotient covering of the action of a group `G`.  There is
exactly one homomorphism `r : G → PSL(2, ℝ)` such that `r γ` carries the triangle developed from
every lifted face `J` to the triangle developed from the lifted face `γ • J`, corner to corner:
whenever `a` puts the first triangle in normal form, `a` after the inverse of `r γ` puts the
second one in normal form. -/
theorem IsShearCoordinates.existsUnique_monoidHom_faces {T : IdealTriangulation S F E}
    {π : X → S} {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x)
    (hπ : IsQuotientCoveringMap π G) :
    ∃! r : G →* PSL(2, ℝ), ∀ (γ : G) (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∀ a : SL(2, ℝ), IsStandardFace (fun y => a • dev (J y)) 0 →
        ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r γ ∧
          IsStandardFace (fun y => (a * A⁻¹) • dev (γ • J y)) 0 := by
  have := hπ.toContinuousConstSMul
  obtain ⟨f₀, J₀, hJ₀⟩ := h.exists_isFaceLift
  obtain ⟨a₀, ha₀⟩ := h.2.2.2.2.1 f₀ J₀ hJ₀
  choose g hg using fun γ : G => h.exists_smul_smul_eq_comp (φ := fun c => γ • c)
    (continuous_const_smul γ) fun c => hπ.map_smul γ
  -- the matrix `g γ` carries the triangles as `γ` does
  have hcarry : ∀ (γ : G) (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∀ a : SL(2, ℝ), IsStandardFace (fun y => a • dev (J y)) 0 →
        IsStandardFace (fun y => (a * (g γ)⁻¹) • dev (γ • J y)) 0 := by
    intro γ f J hJ a ha
    obtain ⟨a', ha'⟩ := h.2.2.2.2.1 f _ (hJ.smul hπ γ)
    have e : (fun y => (a * (g γ)⁻¹) • dev (γ • J y)) = fun y => a' • dev (γ • J y) :=
      funext fun y => by
        rw [mul_smul, ← hg γ f J hJ 0 a a' ha ha', smul_inv_smul]
    rw [e]
    exact ha'
  -- a matrix that carries one triangle as `γ` does is `g γ` up to sign
  have huniq : ∀ (γ : G) (B : SL(2, ℝ)),
      IsStandardFace (fun y => (a₀ * B⁻¹) • dev (γ • J₀ y)) 0 →
      (B : PSL(2, ℝ)) = (g γ : PSL(2, ℝ)) := by
    intro γ B hB
    have key : ∀ z : ℍ, B⁻¹ • z = (g γ)⁻¹ • z := fun z => by
      have := IsStandardFace.smul_eq_smul hB (hcarry γ f₀ J₀ hJ₀ a₀ ha₀) z
      rwa [mul_smul, mul_smul, smul_left_cancel_iff] at this
    have := sl2_mk_eq_mk_of_forall_smul_eq key
    rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv] at this
    exact inv_injective this
  have hmul : ∀ γ γ' : G, ((g (γ * γ') : SL(2, ℝ)) : PSL(2, ℝ)) = (g γ : PSL(2, ℝ)) * g γ' := by
    intro γ γ'
    rw [← QuotientGroup.mk_mul]
    refine (huniq (γ * γ') (g γ * g γ') ?_).symm
    have h₂ := hcarry γ f₀ _ (hJ₀.smul hπ γ') _ (hcarry γ' f₀ J₀ hJ₀ a₀ ha₀)
    simpa only [mul_inv_rev, mul_assoc, mul_smul] using h₂
  refine ⟨MonoidHom.mk' (fun γ => (g γ : PSL(2, ℝ))) hmul,
    fun γ f J hJ a ha => ⟨g γ, rfl, hcarry γ f J hJ a ha⟩, fun r' hr' => ?_⟩
  ext γ
  obtain ⟨A, hA, hst⟩ := hr' γ f₀ J₀ hJ₀ a₀ ha₀
  rw [← hA]
  exact huniq γ A hst

/-! ### Change of the covering space -/

/-- A developing map can be read on another covering space.  Let `dev₀` be a developing map on
a covering space `X₀` of the surface, let the projection of the connected space `X` be the
quotient covering of a group action, and let `q : X → X₀` be a continuous map that commutes with
the projections.  Then `dev₀ ∘ q` is a developing map on `X`: the covering transformations of
`X` are carried by `q` to covering transformations of `X₀`. -/
theorem IsDevelopment.comp_continuousMap [PreconnectedSpace X] {X₀ : Type*} [TopologicalSpace X₀]
    {π : X → S} {π₀ : X₀ → S} {dev₀ : X₀ → ℍ} (hdev₀ : IsDevelopment π₀ dev₀)
    (hπ : IsQuotientCoveringMap π G) (q : C(X, X₀)) (hq : ∀ c, π₀ (q c) = π c) :
    IsDevelopment π fun c => dev₀ (q c) := by
  have := hπ.toContinuousConstSMul
  have hcov : IsCoveringMap π := hπ.isCoveringMap
  refine ⟨hcov, hdev₀.2.1.comp q.continuous, fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨U₀, hU₀, hinj₀⟩ := hdev₀.2.2.1 (q a)
    obtain ⟨V, hV, hinjV⟩ : ∃ V ∈ 𝓝 a, Set.InjOn π V := by
      obtain ⟨e, hae, he⟩ := hcov.isLocalHomeomorph a
      exact ⟨e.source, e.open_source.mem_nhds hae, he ▸ e.injOn⟩
    refine ⟨V ∩ q ⁻¹' U₀, Filter.inter_mem hV (q.continuous.continuousAt hU₀), ?_⟩
    intro b hb c hc hbc
    exact hinjV hb.1 hc.1 (by rw [← hq, ← hq, hinj₀ hb.2 hc.2 hbc])
  · obtain ⟨γ, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1 hab
    obtain ⟨ψ, g, hψ, hψπ, hψdev⟩ := hdev₀.2.2.2 (q (γ • b)) (q b)
      (by rw [hq, hq, hπ.map_smul])
    have e : (fun c => ψ (q c)) = fun c => q (γ⁻¹ • c) :=
      hdev₀.1.eq_of_comp_eq (ψ.continuous.comp q.continuous)
        (q.continuous.comp (continuous_const_smul γ⁻¹))
        (funext fun c => by simp [hψπ, hq, hπ.map_smul]) (γ • b) (by simp [hψ])
    refine ⟨Homeomorph.smul γ⁻¹, g, by simp, fun c => hπ.map_smul _, fun c => ?_⟩
    have := congrFun e c
    change dev₀ (q (γ⁻¹ • c)) = g • dev₀ (q c)
    rw [← this, hψdev]

/-- Shear parameters can be read on the universal covering space.  Let `dev₀` be a continuous
map, injective near every point, on a covering space `X₀` of the surface, which satisfies the
two conditions on the lifted faces that define the shear parameters `x`, and let `q : X → X₀`
be a continuous map from a universal covering space `X` of the surface that commutes with the
projections.  Then `dev₀ ∘ q` has the shear parameters `x`: the lifted faces of `X` are carried
by `q` to lifted faces of `X₀`. -/
theorem isShearCoordinates_comp_of_developedFaces [SimplyConnectedSpace X] {X₀ : Type*}
    [TopologicalSpace X₀] {T : IdealTriangulation S F E} {π : X → S} {π₀ : X₀ → S}
    {dev₀ : X₀ → ℍ} {x : E → ℝ} (hcov : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hc₀ : Continuous dev₀) (hinj₀ : ∀ a : X₀, ∃ U ∈ 𝓝 a, Set.InjOn dev₀ U)
    (hx : ∀ e, 0 < x e) (hb : ∀ e, T.IsBoundaryEdge e → x e = 1)
    (h1 : ∀ (f : F) (J : idealTriangle → X₀), IsFaceLift T π₀ f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev₀ (J y)) 0)
    (h2 : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : idealTriangle → X₀, IsFaceLift T π₀ f J → IsFaceLift T π₀ f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev₀ (J y)) k ∧
          Set.range (fun y => g • dev₀ (J' y)) = shearedTriangle (x (T.side f k)))
    (q : C(X, X₀)) (hq : ∀ c, π₀ (q c) = π c) :
    IsShearCoordinates T π (fun c => dev₀ (q c)) x := by
  have hlift : ∀ {f : F} {J : idealTriangle → X}, IsFaceLift T π f J →
      IsFaceLift T π₀ f fun y => q (J y) := fun hJ =>
    ⟨q.continuous.comp hJ.1, fun y => (hq _).trans (hJ.2 y)⟩
  refine ⟨⟨inferInstance, hcov, hsurj⟩, ⟨hc₀.comp q.continuous, fun a => ?_⟩, hx, hb,
    fun f J hJ => h1 f _ (hlift hJ), fun f f' k k' hne hs J J' hJ hJ' hag => ?_⟩
  · obtain ⟨U₀, hU₀, hU₀inj⟩ := hinj₀ (q a)
    obtain ⟨V, hV, hinjV⟩ : ∃ V ∈ 𝓝 a, Set.InjOn π V := by
      obtain ⟨e, hae, he⟩ := hcov.isLocalHomeomorph a
      exact ⟨e.source, e.open_source.mem_nhds hae, he ▸ e.injOn⟩
    refine ⟨V ∩ q ⁻¹' U₀, Filter.inter_mem hV (q.continuous.continuousAt hU₀), ?_⟩
    intro b hb c hc hbc
    exact hinjV hb.1 hc.1 (by rw [← hq, ← hq, hU₀inj hb.2 hc.2 hbc])
  · exact h2 f f' k k' hne hs _ _ (hlift hJ) (hlift hJ')
      fun y y' hy hy' hyy => by rw [hag y y' hy hy' hyy]

/-- Shear parameters read on one universal covering space can be read on another: a continuous
map `q` between the two covering spaces that commutes with the projections carries a map with
the shear parameters `x` on the second to a map with the shear parameters `x` on the first. -/
theorem IsShearCoordinates.comp_continuousMap [SimplyConnectedSpace X] {X₀ : Type*}
    [TopologicalSpace X₀] {T : IdealTriangulation S F E} {π : X → S} {π₀ : X₀ → S}
    {dev₀ : X₀ → ℍ} {x : E → ℝ} (h₀ : IsShearCoordinates T π₀ dev₀ x) (hcov : IsCoveringMap π)
    (hsurj : Function.Surjective π) (q : C(X, X₀)) (hq : ∀ c, π₀ (q c) = π c) :
    IsShearCoordinates T π (fun c => dev₀ (q c)) x :=
  isShearCoordinates_comp_of_developedFaces hcov hsurj h₀.2.1.1 h₀.2.1.2 h₀.2.2.1 h₀.2.2.2.1
    h₀.2.2.2.2.1 h₀.2.2.2.2.2 q hq

/-! ### Möbius transformations -/

/-- A developing map followed by a Möbius transformation is a developing map: the holonomy is
conjugated. -/
theorem IsDevelopment.smul {π : X → S} {dev : X → ℍ} (h : IsDevelopment π dev) (B : SL(2, ℝ)) :
    IsDevelopment π fun a => B • dev a := by
  refine ⟨h.1, (continuous_const_smul B).comp h.2.1, fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨U, hU, hinj⟩ := h.2.2.1 a
    exact ⟨U, hU, fun u hu v hv huv => hinj hu hv (smul_left_cancel B huv)⟩
  · obtain ⟨φ, g, hφa, hφπ, hφdev⟩ := h.2.2.2 a b hab
    exact ⟨φ, B * g * B⁻¹, hφa, hφπ, fun c => by
      change B • dev (φ c) = (B * g * B⁻¹) • B • dev c
      rw [hφdev, mul_smul, mul_smul, inv_smul_smul]⟩

/-- The shear parameters do not change when the map is followed by a Möbius transformation. -/
theorem IsShearCoordinates.smul {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ}
    {x : E → ℝ} (h : IsShearCoordinates T π dev x) (B : SL(2, ℝ)) :
    IsShearCoordinates T π (fun a => B • dev a) x := by
  refine ⟨h.1, ⟨(continuous_const_smul B).comp h.2.1.1, fun a => ?_⟩, h.2.2.1, h.2.2.2.1,
    fun f J hJ => ?_, fun f f' k k' hne hs J J' hJ hJ' hag => ?_⟩
  · obtain ⟨U, hU, hUinj⟩ := h.2.1.2 a
    exact ⟨U, hU, fun b hb c hc hbc => hUinj hb hc (MulAction.injective B hbc)⟩
  · obtain ⟨g, hg⟩ := h.2.2.2.2.1 f J hJ
    exact ⟨g * B⁻¹, by simpa only [mul_smul, inv_smul_smul] using hg⟩
  · obtain ⟨g, hg, hr⟩ := h.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hag
    exact ⟨g * B⁻¹, by simpa only [mul_smul, inv_smul_smul] using hg,
      by simpa only [mul_smul, inv_smul_smul] using hr⟩

/-- A face that can be put in normal form at the corner `0` can be put in normal form at every
corner. -/
theorem exists_isStandardFace_of_zero {d : idealTriangle → ℍ}
    (h : ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) 0) (k : Fin 3) :
    ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) k := by
  obtain ⟨g, hg⟩ := h
  refine ⟨standardRotation ^ (k : ℕ) * g, ?_⟩
  have := hg.rotate_pow k
  rw [zero_add] at this
  simpa only [mul_smul] using this

/-! ### Existence on the universal covering space -/

universe u

/-- Positive numbers on the edges of an ideal triangulation, equal to `1` on the boundary edges,
are the shear parameters of a map on any given universal covering space of the surface that is
locally path-connected.  The structure developed on the covering space of
`Teichmuller.exists_developedFaces` is pulled back along the lift of the projection. -/
theorem exists_isShearCoordinates_of_isCoveringMap {S : Type*} [TopologicalSpace S]
    {F : Type u} {E : Type*} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (T : IdealTriangulation S F E) {π : X → S} (hcov : IsCoveringMap π)
    (hsurj : Function.Surjective π) {x : E → ℝ} (hx : ∀ e, 0 < x e)
    (hb : ∀ e, T.IsBoundaryEdge e → x e = 1) : ∃ dev : X → ℍ, IsShearCoordinates T π dev x := by
  obtain ⟨X₀, _, π₀, dev₀, hdev₀, hsurj₀, h1, h2⟩ := exists_developedFaces T hx
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ := hsurj₀ (π a₀)
  obtain ⟨q, ⟨-, hq⟩, -⟩ := hdev₀.1.existsUnique_continuousMap_lifts
    ⟨π, hcov.continuous⟩ a₀ e₀ he₀
  exact ⟨_, isShearCoordinates_comp_of_developedFaces hcov hsurj hdev₀.2.1 hdev₀.2.2.1 hx hb
    h1 h2 q fun c => congrFun hq c⟩

/-- Positive numbers on the edges of an ideal triangulation, equal to `1` on the boundary edges,
are the shear parameters of a developing map on any given universal covering space that is
locally path-connected and is the quotient covering of a group action, such as the group of the
covering transformations: the map changes by a Möbius transformation under every element of the
group. -/
theorem exists_isShearCoordinates_of_simplyConnected {S : Type*} [TopologicalSpace S]
    {F : Type u} {E : Type*} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (T : IdealTriangulation S F E) {π : X → S} (hπ : IsQuotientCoveringMap π G) {x : E → ℝ}
    (hx : ∀ e, 0 < x e) (hb : ∀ e, T.IsBoundaryEdge e → x e = 1) :
    ∃ dev : X → ℍ, IsDevelopment π dev ∧ IsShearCoordinates T π dev x := by
  obtain ⟨X₀, _, π₀, dev₀, hdev₀, hsurj₀, h1, h2⟩ := exists_developedFaces T hx
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ := hsurj₀ (π a₀)
  obtain ⟨q, ⟨-, hq⟩, -⟩ := hdev₀.1.existsUnique_continuousMap_lifts
    ⟨π, hπ.toIsQuotientMap.continuous⟩ a₀ e₀ he₀
  exact ⟨_, hdev₀.comp_continuousMap hπ q fun c => congrFun hq c,
    isShearCoordinates_comp_of_developedFaces hπ.isCoveringMap hπ.toIsQuotientMap.surjective
      hdev₀.2.1 hdev₀.2.2.1 hx hb h1 h2 q fun c => congrFun hq c⟩

/-- **A developing map with the same developed triangles.**  Let `dev` have shear parameters on
the universal covering space, the quotient covering of the action of a group.  Then some
developing map `dev'` on the same space, which changes by a Möbius transformation under every
element of the group, has the same shear parameters and develops every lifted face onto the
same ideal triangle as `dev`, corner to corner: a Möbius transformation puts the one in normal
form exactly when it puts the other in the same normal form. -/
theorem IsShearCoordinates.exists_isDevelopment_faces {S : Type*} [TopologicalSpace S]
    {F : Type u} {E : Type*} {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ}
    {x : E → ℝ} (h : IsShearCoordinates T π dev x) (hπ : IsQuotientCoveringMap π G) :
    ∃ dev' : X → ℍ, IsDevelopment π dev' ∧ IsShearCoordinates T π dev' x ∧
      ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J → ∀ (k : Fin 3) (a : SL(2, ℝ)),
        IsStandardFace (fun y => a • dev (J y)) k ↔ IsStandardFace (fun y => a • dev' (J y)) k := by
  have := h.1.1
  have := h.preconnectedSpace
  have := T.locallyPathConnectedSpace_of_isCoveringMap h.1.2.1
  obtain ⟨dev₀, hd₀, hdev₀⟩ :=
    exists_isShearCoordinates_of_simplyConnected T hπ h.2.2.1 h.2.2.2.1
  obtain ⟨g, hg⟩ := exists_smul_smul_eq_of_developedFaces h.1.2.1 h.2.2.1 hdev₀.2.2.2.2.1
    hdev₀.2.2.2.2.2 h.2.2.2.2.1 h.2.2.2.2.2
  refine ⟨fun c => g • dev₀ c, hd₀.smul g, hdev₀.smul g, fun f J hJ k a => ⟨fun ha => ?_,
    fun ha => ?_⟩⟩
  · obtain ⟨a₀, ha₀⟩ := exists_isStandardFace_of_zero (hdev₀.2.2.2.2.1 f J hJ) k
    have e : (fun y => a • g • dev₀ (J y)) = fun y => a₀ • dev₀ (J y) :=
      funext fun y => hg f J hJ k a₀ a ha₀ ha _
    rw [e]
    exact ha₀
  · obtain ⟨a', ha'⟩ := exists_isStandardFace_of_zero (h.2.2.2.2.1 f J hJ) k
    have ha₀ : IsStandardFace (fun y => (a * g) • dev₀ (J y)) k := by
      simpa only [mul_smul] using ha
    have e : (fun y => a • dev (J y)) = fun y => a' • dev (J y) := funext fun y => by
      have := hg f J hJ k (a * g) a' ha₀ ha' (g⁻¹ • dev (J y))
      rw [smul_inv_smul, mul_smul, smul_inv_smul] at this
      exact this.symm
    rw [e]
    exact ha'

end Teichmuller
