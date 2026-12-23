import Canon.Manifold.OrientationTwistedDeRham
import Canon.Lemmas.Manifold.OrientationTwistedDeRham.Cohomology
import Canon.Lemmas.LinearAlgebra.PiSubsingletonFactors
import Canon.Manifold.DeRham.Sanity
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for `Manifold.orientationTwistedCohomology`

On a manifold of one piece, every class of degree `q` is the class of a smooth form of degree
`r + q` with values in the orientation lines that is closed in every linear chart; two closed
forms have the same class exactly when they differ by the twisted exterior derivative of a
smooth form, which may be computed in any linear chart; the twisted exterior derivative of a
smooth form is smooth and closed, and its class is zero.  The cohomology of a family of pieces
is the product of the cohomologies of the pieces.  It vanishes where `r + q` is negative or
exceeds the dimension.  When the bundle has a global frame on each piece, the cohomology in
degree `q` is the product of the de Rham cohomologies of the pieces in degree `r + q`; this
gives the values for the tangent bundles of the Euclidean spaces of dimension zero and one
taken together, a manifold with components of different dimensions, and for trivial bundles
over the real line and over the flat tori.
-/

namespace Manifold.orientationTwistedCohomology

set_option maxSynthPendingDepth 3

open Module Bundle Set
open scoped Manifold ContDiff

noncomputable section

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- The twist by `o(V)`: the real forms that a form with values in the orientation lines gives
in two linear charts of the bundle differ, at each point of the overlap, by the sign of the
determinant of the change of frame.  In particular the real form changes sign under a change
of chart that reverses the orientation of the fibre. -/
theorem sign_smul_orientationFormInChart {k n n' : ℕ}
    {e : Trivialization (Fin n → ℝ) (π F V)} {e' : Trivialization (Fin n' → ℝ) (π F V)}
    (he : IsLinearChart F V e) (he' : IsLinearChart F V e') {x : M} (hx : x ∈ e.baseSet)
    (hx' : x ∈ e'.baseSet)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    orientationFormInChart I he' σ x =
      Real.sign ((he.frameAt hx).det (he'.frameAt hx')) • orientationFormInChart I he σ x :=
  orientationFormInChart_eq_sign_smul I he he' hx hx' σ

end Twist

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- The class, in the cohomology of form degree `m`, of a smooth closed form of degree `k = m`
with values in the orientation lines. -/
def formClass {m : ℤ} {k : ℕ} (hk : m = k)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x))
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0) :
    orientationFormCohomology I F V m :=
  hk ▸ (Submodule.Quotient.mk ⟨σ, (mem_closedOrientationForms_iff I F V
    (Int.natCast_nonneg k)).2 ⟨hσ, hd⟩⟩ : orientationFormCohomology I F V (k : ℤ))

/-- The class in `H_dR^{o(V)+q}(M)`, for a manifold `M` of one piece and a bundle `V` of rank
`r`, of a smooth closed form of degree `k = r + q` with values in the orientation lines. -/
def classOf {q : ℤ} {k : ℕ} (hk : (finrank ℝ F : ℤ) + q = k)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x))
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0) :
    orientationTwistedCohomology (fun _ : Unit => I) (fun _ => F) (fun _ => V) q :=
  fun _ => formClass I F V hk σ hσ hd

theorem formClass_surjective {m : ℤ} {k : ℕ} (hk : m = k)
    (c : orientationFormCohomology I F V m) :
    ∃ σ hσ hd, formClass I F V hk σ hσ hd = c := by
  subst hk
  obtain ⟨σ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have h := (mem_closedOrientationForms_iff I F V (Int.natCast_nonneg k)).1 σ.2
  exact ⟨σ.1, h.1, h.2, rfl⟩

theorem formClass_eq_formClass_iff {m : ℤ} {k : ℕ} (hk : m = k)
    {σ τ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0)
    (hτ : IsSmoothOrientationForm I F τ) (hd' : orientationExtDeriv I F V τ = 0) :
    formClass I F V hk σ hσ hd = formClass I F V hk τ hτ hd' ↔
      σ - τ ∈ exactOrientationForms I F V k := by
  subst hk
  exact Submodule.Quotient.eq _

theorem formClass_eq_zero_iff {m : ℤ} {k : ℕ} (hk : m = k)
    {σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0) :
    formClass I F V hk σ hσ hd = 0 ↔ σ ∈ exactOrientationForms I F V k := by
  subst hk
  exact Submodule.Quotient.mk_eq_zero _

/-- Every class of degree `q` is the class of a smooth form of degree `r + q` with values in
the orientation lines, and the real form of such a form in every linear chart of the bundle is
closed. -/
theorem exists_classOf_eq {q : ℤ} {k : ℕ} (hk : (finrank ℝ F : ℤ) + q = k)
    (c : orientationTwistedCohomology (fun _ : Unit => I) (fun _ => F) (fun _ => V) q) :
    ∃ σ hσ hd, classOf I F V hk σ hσ hd = c ∧
      ∀ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
        ∀ x ∈ e.baseSet, extDeriv I (orientationFormInChart I he σ) x = 0 := by
  obtain ⟨σ, hσ, hd, h⟩ := formClass_surjective I F V hk (c ())
  refine ⟨σ, hσ, hd, funext fun _ => h, fun n e he x hx => ?_⟩
  rw [← orientationFormInChart_orientationExtDeriv I F V he σ hx, hd,
    orientationFormInChart_zero]
  rfl

/-- The classes are classes of forms twisted by `o(V)`, not of real forms: every class of
degree `q` is the class of a closed form with values in the orientation lines, and the real
forms of that form in two linear charts of the bundle differ, at each point of the overlap, by
the sign of the determinant of the change of frame. -/
theorem exists_mk_eq_and_sign_smul (q : ℤ)
    (c : orientationTwistedCohomology (fun _ : Unit => I) (fun _ => F) (fun _ => V) q) :
    ∃ σ : closedOrientationForms I F V (finrank ℝ F + q), Submodule.Quotient.mk σ = c () ∧
      ∀ (n n' : ℕ) (e : Trivialization (Fin n → ℝ) (π F V))
        (e' : Trivialization (Fin n' → ℝ) (π F V)) (he : IsLinearChart F V e)
        (he' : IsLinearChart F V e') (x : M) (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet),
        orientationFormInChart I he' σ.1 x =
          Real.sign ((he.frameAt hx).det (he'.frameAt hx')) •
            orientationFormInChart I he σ.1 x := by
  obtain ⟨σ, hσ⟩ := Submodule.Quotient.mk_surjective _ (c ())
  exact ⟨σ, hσ, fun n n' e e' he he' x hx hx' =>
    orientationFormInChart_eq_sign_smul I he he' hx hx' σ.1⟩

/-- Two closed forms of positive degree have the same class exactly when they differ by the
twisted exterior derivative of a smooth form. -/
theorem classOf_eq_classOf_iff {q : ℤ} {k : ℕ} (hk : (finrank ℝ F : ℤ) + q = (k + 1 : ℕ))
    {σ τ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0)
    (hτ : IsSmoothOrientationForm I F τ) (hd' : orientationExtDeriv I F V τ = 0) :
    classOf I F V hk σ hσ hd = classOf I F V hk τ hτ hd' ↔
      ∃ ζ, IsSmoothOrientationForm I F ζ ∧ orientationExtDeriv I F V ζ = σ - τ := by
  rw [← mem_exactOrientationForms_succ_iff, ← formClass_eq_formClass_iff I F V hk hσ hd hτ hd']
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

/-- In form degree zero nothing is divided out: two closed forms of degree zero have the same
class only when they are equal. -/
theorem classOf_eq_classOf_iff_of_degree_zero {q : ℤ} (hk : (finrank ℝ F : ℤ) + q = (0 : ℕ))
    {σ τ : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0)
    (hτ : IsSmoothOrientationForm I F τ) (hd' : orientationExtDeriv I F V τ = 0) :
    classOf I F V hk σ hσ hd = classOf I F V hk τ hτ hd' ↔ σ = τ := by
  have h : formClass I F V hk σ hσ hd = formClass I F V hk τ hτ hd' ↔ σ = τ := by
    rw [formClass_eq_formClass_iff I F V hk hσ hd hτ hd']
    show σ - τ ∈ (⊥ : Submodule ℝ _) ↔ σ = τ
    rw [Submodule.mem_bot, sub_eq_zero]
  rw [← h]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

/-- The twisted exterior derivative of a smooth form is a smooth closed form, and its class is
zero: the smooth forms with values in the orientation lines make a complex, and the cohomology
is the quotient of the closed forms by the image of the differential. -/
theorem classOf_orientationExtDeriv {q : ℤ} {k : ℕ} (hk : (finrank ℝ F : ℤ) + q = (k + 1 : ℕ))
    {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (hζ : IsSmoothOrientationForm I F ζ) :
    classOf I F V hk (orientationExtDeriv I F V ζ) hζ.orientationExtDeriv
      (orientationExtDeriv_orientationExtDeriv I hζ) = 0 :=
  funext fun _ => (formClass_eq_zero_iff I F V hk _ _).2
    ((mem_exactOrientationForms_succ_iff I F V).2 ⟨ζ, hζ, rfl⟩)

/-- The class of a closed form of positive degree is zero exactly when, for one smooth form
`ζ`, the real form of the closed form in every linear chart of the bundle is the exterior
derivative of the real form of `ζ` in that chart: the twisted differential does not depend on
the chart used to compute it. -/
theorem classOf_eq_zero_iff {q : ℤ} {k : ℕ} (hk : (finrank ℝ F : ℤ) + q = (k + 1 : ℕ))
    {σ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) (hd : orientationExtDeriv I F V σ = 0) :
    classOf I F V hk σ hσ hd = 0 ↔ ∃ ζ, IsSmoothOrientationForm I F ζ ∧
      ∀ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
        ∀ x ∈ e.baseSet,
          orientationFormInChart I he σ x = extDeriv I (orientationFormInChart I he ζ) x := by
  have h : classOf I F V hk σ hσ hd = 0 ↔ σ ∈ exactOrientationForms I F V (k + 1) := by
    rw [← formClass_eq_zero_iff I F V hk hσ hd]
    exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  rw [h, mem_exactOrientationForms_succ_iff]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨ζ, hζ, fun n e he x hx => orientationFormInChart_orientationExtDeriv I F V he ζ hx⟩
  · rintro ⟨ζ, hζ, h⟩
    refine ⟨ζ, hζ, funext fun x => ?_⟩
    have hx := mem_baseSet_trivializationAt F V x
    have he := isLinearChart_transFiberHomeomorph (trivializationAt F V x)
    refine eq_of_orientationFormInChart_eq I he hx ?_
    rw [orientationFormInChart_orientationExtDeriv I F V he ζ hx]
    exact (h _ _ he x hx).symm

/-- For a bundle with a linear chart whose base set is the whole manifold (a global frame),
the cohomology of degree `q` is the de Rham cohomology of the manifold in degree `r + q`: the
class of a closed form with values in the orientation lines corresponds to the de Rham class of
its real form in the chart. -/
theorem exists_linearEquiv_deRham_classOf {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) (hbase : e.baseSet = univ) {q : ℤ} {k : ℕ}
    (hk : (finrank ℝ F : ℤ) + q = k) :
    ∃ φ : orientationTwistedCohomology (fun _ : Unit => I) (fun _ => F) (fun _ => V) q ≃ₗ[ℝ]
        deRhamCohomology I M k,
      ∀ σ hσ hd, ∃ η : LinearMap.ker (extDerivLinear I M k),
        η.1.1 = orientationFormInChart I he σ ∧
          φ (classOf I F V hk σ hσ hd) = Submodule.Quotient.mk η := by
  have key : ∀ {m : ℤ} (hm : m = k), ∃ φ : orientationFormCohomology I F V m ≃ₗ[ℝ]
      deRhamCohomology I M k, ∀ σ hσ hd, ∃ η : LinearMap.ker (extDerivLinear I M k),
        η.1.1 = orientationFormInChart I he σ ∧
          φ (formClass I F V hm σ hσ hd) = Submodule.Quotient.mk η := by
    intro m hm
    subst hm
    obtain ⟨φ, hφ⟩ := exists_orientationFormCohomology_equiv_deRham I F V he hbase
      (Int.natCast_nonneg k)
    exact ⟨φ, fun σ hσ hd => hφ ⟨σ, (mem_closedOrientationForms_iff I F V
      (Int.natCast_nonneg k)).2 ⟨hσ, hd⟩⟩⟩
  obtain ⟨φ, hφ⟩ := key hk
  exact ⟨(LinearEquiv.funUnique Unit ℝ
    (orientationFormCohomology I F V ((finrank ℝ F : ℤ) + q))).trans φ, hφ⟩

end Piece

section Family

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  (F : ι → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]
  (V : ∀ i, M i → Type*) [∀ i x, AddCommGroup (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i, TopologicalSpace (TotalSpace (F i) (V i))] [∀ i x, TopologicalSpace (V i x)]
  [∀ i, FiberBundle (F i) (V i)] [∀ i, VectorBundle ℝ (F i) (V i)]

/-- The cohomology of a manifold given by a family of pieces is the product of the cohomologies
of the pieces: a class is a family of classes, one on each piece. -/
theorem bijective_pieces (q : ℤ) :
    Function.Bijective fun (c : orientationTwistedCohomology I F V q) (i : ι) =>
      ((fun _ => c i) :
        orientationTwistedCohomology (fun _ : Unit => I i) (fun _ => F i) (fun _ => V i) q) :=
  ⟨fun _ _ h => funext fun i => congrFun (congrFun h i) (), fun d => ⟨fun i => d i (), rfl⟩⟩

/-- The cohomology vanishes in the degrees `q` with `r + q < 0` on every piece, the degrees
below `-r` that the source leaves out. -/
theorem subsingleton_of_neg (q : ℤ) (h : ∀ i, (finrank ℝ (F i) : ℤ) + q < 0) :
    Subsingleton (orientationTwistedCohomology I F V q) :=
  ⟨fun _ _ => funext fun i =>
    (subsingleton_orientationFormCohomology_of_neg (I i) (F i) (V i) (h i)).elim _ _⟩

/-- The cohomology vanishes in the degrees `q` for which `r + q` exceeds the dimension of
every piece. -/
theorem subsingleton_of_finrank_lt [∀ i, FiniteDimensional ℝ (E i)] (q : ℤ)
    (h : ∀ i, (finrank ℝ (E i) : ℤ) < finrank ℝ (F i) + q) :
    Subsingleton (orientationTwistedCohomology I F V q) :=
  ⟨fun _ _ => funext fun i =>
    (subsingleton_orientationFormCohomology_of_finrank_lt (I i) (F i) (V i) (h i)).elim _ _⟩

/-- When the bundle has a global frame on each piece, the cohomology of degree `q` is the
product, over the pieces on which `r + q ≥ 0`, of the de Rham cohomology of the piece in degree
`r + q`, for `r` the rank of the bundle on that piece. -/
theorem nonempty_linearEquiv_deRham
    (hglob : ∀ i, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π (F i) (V i))),
      IsLinearChart (F i) (V i) e ∧ e.baseSet = univ) (q : ℤ) :
    Nonempty (orientationTwistedCohomology I F V q ≃ₗ[ℝ]
      ∀ i : {i // 0 ≤ (finrank ℝ (F i) : ℤ) + q},
        deRhamCohomology (I i.1) (M i.1) ((finrank ℝ (F i.1) : ℤ) + q).toNat) :=
  LinearEquiv.nonempty_pi_subtype_of_subsingleton _
    (fun i => by
      obtain ⟨n, e, he, hbase⟩ := hglob i.1
      exact nonempty_orientationFormCohomology_equiv_deRham (I i.1) (F i.1) (V i.1) he hbase i.2)
    (fun i hi => subsingleton_orientationFormCohomology_of_neg (I i) (F i) (V i) (not_le.1 hi))

/-- For trivial bundles the cohomology of degree `q` is the product of the de Rham cohomologies
of the pieces in degree `r + q`. -/
theorem nonempty_linearEquiv_deRham_trivial (q : ℤ) :
    Nonempty (orientationTwistedCohomology I F (fun i => Bundle.Trivial (M i) (F i)) q ≃ₗ[ℝ]
      ∀ i : {i // 0 ≤ (finrank ℝ (F i) : ℤ) + q},
        deRhamCohomology (I i.1) (M i.1) ((finrank ℝ (F i.1) : ℤ) + q).toNat) :=
  nonempty_linearEquiv_deRham I M F _ (fun i => by
    have : MemTrivializationAtlas (Bundle.Trivial.trivialization (M i) (F i)) :=
      ⟨Set.mem_singleton _⟩
    exact ⟨_, _, isLinearChart_transFiberHomeomorph
      (Bundle.Trivial.trivialization (M i) (F i)), rfl⟩) q

end Family

section Tangent

variable {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- The twisted de Rham cohomology `H_dR^{o(M)+q}(M)` with `o(M) = o(TM)`, for `M` the disjoint
union of real vector spaces `E i`, whose dimensions may differ: it is the product of the de
Rham cohomologies of the `E i` in degree `dim (E i) + q`, over the `i` with
`dim (E i) + q ≥ 0`. -/
theorem nonempty_linearEquiv_deRham_tangent (q : ℤ) :
    Nonempty (orientationTwistedCohomology (M := E) (fun i => 𝓘(ℝ, E i)) E
        (fun i => TangentSpace 𝓘(ℝ, E i)) q ≃ₗ[ℝ]
      ∀ i : {i // 0 ≤ (finrank ℝ (E i) : ℤ) + q},
        deRhamCohomology 𝓘(ℝ, E i.1) (E i.1) ((finrank ℝ (E i.1) : ℤ) + q).toNat) :=
  nonempty_linearEquiv_deRham _ E E _ (fun i =>
    ⟨_, _, isLinearChart_transFiberHomeomorph
      (trivializationAt (E i) (TangentSpace 𝓘(ℝ, E i) (M := E i)) (0 : E i)), by
        show (trivializationAt (E i) (TangentSpace 𝓘(ℝ, E i) (M := E i)) (0 : E i)).baseSet = univ
        rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
        rfl⟩) q

/-- With `o(M) = o(TM)` the cohomology vanishes in every positive degree: the forms would have
degree above the dimension on every component. -/
theorem subsingleton_tangent_of_pos (q : ℤ) (hq : 0 < q) :
    Subsingleton (orientationTwistedCohomology (M := E) (fun i => 𝓘(ℝ, E i)) E
      (fun i => TangentSpace 𝓘(ℝ, E i)) q) :=
  subsingleton_of_finrank_lt _ E E _ q fun i => by omega

end Tangent

/-- For the tangent bundle of a real vector space, the cohomology of form degree zero is the
real line. -/
theorem nonempty_formCohomology_tangent_equiv_real (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℤ} (hm : m = 0) :
    Nonempty (orientationFormCohomology (M := E) 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)) m ≃ₗ[ℝ] ℝ) := by
  subst hm
  have hbase : ((trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := E)) (0 : E)).transFiberHomeomorph
      (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph).baseSet = univ := by
    show (trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := E)) (0 : E)).baseSet = univ
    rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
    rfl
  obtain ⟨φ⟩ := nonempty_orientationFormCohomology_equiv_deRham 𝓘(ℝ, E) E
    (TangentSpace 𝓘(ℝ, E) (M := E))
    (isLinearChart_transFiberHomeomorph
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := E)) (0 : E))) hbase le_rfl
  obtain ⟨ψ⟩ := deRhamCohomology.nonempty_zero_equiv_real 𝓘(ℝ, E) E
  exact ⟨φ.trans ψ⟩

/-- A manifold with components of different dimensions: the disjoint union `M` of a point and a
line, given as the Euclidean spaces of dimension `0` and `1`, with `o(M) = o(TM)`, of degree
`0` on the point and `1` on the line.  In degree `-1` the cohomology is the real line: the
point contributes nothing, its forms having degree `-1`, and the line contributes its closed
functions with values in the orientation lines. -/
theorem nonempty_linearEquiv_real_point_line_neg_one :
    Nonempty (orientationTwistedCohomology
      (M := fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => 𝓡 n)
      (fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => TangentSpace (𝓡 n)) (-1)
        ≃ₗ[ℝ] ℝ) := by
  refine LinearEquiv.nonempty_pi_of_subsingleton_of_ne (1 : Fin 2)
    (nonempty_formCohomology_tangent_equiv_real (EuclideanSpace ℝ (Fin (1 : Fin 2))) (by simp))
    fun i hi => ?_
  fin_cases i
  · exact subsingleton_orientationFormCohomology_of_neg _ _ _ (by simp)
  · exact absurd rfl hi

/-- On the disjoint union of a point and a line, with `o(M) = o(TM)`, the cohomology of degree
`0` is not zero: the point contributes the real line. -/
theorem not_subsingleton_point_line_zero :
    ¬ Subsingleton (orientationTwistedCohomology
      (M := fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => 𝓡 n)
      (fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => TangentSpace (𝓡 n)) 0) := by
  intro h
  obtain ⟨φ⟩ := nonempty_formCohomology_tangent_equiv_real (EuclideanSpace ℝ (Fin (0 : Fin 2)))
    (m := (finrank ℝ (EuclideanSpace ℝ (Fin (0 : Fin 2))) : ℤ) + 0) (by simp)
  have h0 := congrFun (h.elim (fun n => if hn : n = 0 then hn ▸ φ.symm 1 else 0) 0) 0
  have h1 : φ.symm 1 = 0 := h0
  have h2 := congrArg φ h1
  rw [LinearEquiv.apply_symm_apply, map_zero] at h2
  exact one_ne_zero h2

/-- On the disjoint union of a point and a line, with `o(M) = o(TM)`, the cohomology vanishes
in the degrees `q ≤ -2`, where the forms would have negative degree on both components. -/
theorem subsingleton_point_line_of_le (q : ℤ) (hq : q ≤ -2) :
    Subsingleton (orientationTwistedCohomology
      (M := fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => 𝓡 n)
      (fun n : Fin 2 => EuclideanSpace ℝ (Fin n)) (fun n : Fin 2 => TangentSpace (𝓡 n)) q) :=
  subsingleton_of_neg _ _ _ _ q fun i => by
    have := i.2
    rw [finrank_euclideanSpace_fin]
    omega

/-- The rank of the bundle, not the dimension of the manifold, shifts the degree: for the
trivial bundle of rank `2` over the real line the cohomology of degree `-2` is the de Rham
cohomology of the line in degree `0`, the real line. -/
theorem nonempty_linearEquiv_real_trivial_line :
    Nonempty (orientationTwistedCohomology (fun _ : Unit => 𝓘(ℝ, ℝ))
      (fun _ => EuclideanSpace ℝ (Fin 2))
      (fun _ => Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2))) (-2) ≃ₗ[ℝ] ℝ) := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨Set.mem_singleton _⟩
  obtain ⟨φ, -⟩ := exists_linearEquiv_deRham_classOf 𝓘(ℝ, ℝ) (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2)))
    (isLinearChart_transFiberHomeomorph
      (Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin 2)))) rfl
    (q := -2) (k := 0) (by simp)
  obtain ⟨ψ⟩ := deRhamCohomology.nonempty_zero_equiv_real 𝓘(ℝ, ℝ) ℝ
  exact ⟨φ.trans ψ⟩

/-- For the trivial bundle of rank `2` over the real line the cohomology of degree `-1`
vanishes, as the de Rham cohomology of the line in degree `1` does. -/
theorem subsingleton_trivial_line_neg_one :
    Subsingleton (orientationTwistedCohomology (fun _ : Unit => 𝓘(ℝ, ℝ))
      (fun _ => EuclideanSpace ℝ (Fin 2))
      (fun _ => Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2))) (-1)) := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨Set.mem_singleton _⟩
  obtain ⟨φ, -⟩ := exists_linearEquiv_deRham_classOf 𝓘(ℝ, ℝ) (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2)))
    (isLinearChart_transFiberHomeomorph
      (Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin 2)))) rfl
    (q := -1) (k := 1) (by simp)
  have := deRhamCohomology.subsingleton_one_real_line
  exact φ.injective.subsingleton

/-- The complex runs through the form degrees up to the dimension of the manifold, not only up
to the rank `r`: for the trivial bundle of rank `r` over the flat torus of dimension `d`, the
cohomology of degree `1 - r`, made of forms of degree `1`, has dimension `d`, the first Betti
number of the torus.  For `r = 0` and `d = 1` this is a non-zero cohomology of degree `1` on
the circle. -/
theorem finrank_trivial_flatTorus (d r : ℕ) :
    finrank ℝ (orientationTwistedCohomology (fun _ : Unit => 𝓡 d)
      (fun _ => EuclideanSpace ℝ (Fin r))
      (fun _ => Bundle.Trivial (FlatTorus d) (EuclideanSpace ℝ (Fin r))) (1 - r)) = d := by
  have : MemTrivializationAtlas
      (Bundle.Trivial.trivialization (FlatTorus d) (EuclideanSpace ℝ (Fin r))) :=
    ⟨Set.mem_singleton _⟩
  obtain ⟨φ, -⟩ := exists_linearEquiv_deRham_classOf (𝓡 d) (EuclideanSpace ℝ (Fin r))
    (Bundle.Trivial (FlatTorus d) (EuclideanSpace ℝ (Fin r)))
    (isLinearChart_transFiberHomeomorph
      (Bundle.Trivial.trivialization (FlatTorus d) (EuclideanSpace ℝ (Fin r)))) rfl
    (q := 1 - r) (k := 1) (by simp)
  rw [φ.finrank_eq, deRhamCohomology.finrank_one_flatTorus]

end

end Manifold.orientationTwistedCohomology
