/-
First properties of the skein module of a ribbon category.
-/
import Canon.Skein.Module.RibbonCoefficients
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# First properties of the skein module of a ribbon category

Isotopy of ribbon graphs in a manifold is an equivalence relation containing the ambient
isotopies and the deformations inside drawings; the classes of the graphs span the skein module, isotopic graphs have the same class,
every instance of the skein relation holds in it, and a function on graphs which is invariant
under isotopy and satisfies the skein relations extends to a linear map on the skein module.

## Main results

* `RibbonSkein.EmbeddedRibbonGraph.Isotopic.refl`, `.symm`, `.trans`.
* `RibbonSkein.skeinModule.mk_eq_of_isotopic`, `RibbonSkein.skeinModule.sum_smul_mk_eq_zero`.
* `RibbonSkein.skeinModule.span_range_mk`, `RibbonSkein.skeinModule.induction_on`.
* `RibbonSkein.skeinModule.lift`, `RibbonSkein.skeinModule.lift_mk`,
  `RibbonSkein.skeinModule.hom_ext`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A map whose image of a ribbon graph is a second ribbon graph carries the first onto the
second. -/
theorem IsImage.carries {φ : M → M'} {T : InManifold C o} {T' : InManifold C o'}
    (h : IsImage φ T T') : T.Carries φ T' :=
  carries_iff.2 h

/-- The image of a ribbon graph under a map that carries it onto a second ribbon graph is the
second graph. -/
theorem Carries.isImage {φ : M → M'} {T : InManifold C o} {T' : InManifold C o'}
    (h : T.Carries φ T') : IsImage φ T T' :=
  carries_iff.1 h

/-- A map whose image of a ribbon graph is a second ribbon graph maps the points of the first
onto the points of the second. -/
theorem IsImage.image_support {φ : M → M'} {T : InManifold C o} {T' : InManifold C o'}
    (h : IsImage φ T T') : φ '' T.support = T'.support :=
  h.carries.image_support

end RibbonGraphB.InManifold

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace EmbeddedRibbonGraph

/-- An ambient isotopy carries the first ribbon graph onto the second one at time `1`. -/
theorem IsAmbientIsotopy.carries {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : IsAmbientIsotopy Φ T T') : InManifold.Carries (Φ 1) T T' :=
  h.2.2.2.carries

/-- A smooth family of diffeomorphisms of `M` which starts at the identity and which, at time
`1`, carries a ribbon graph onto another one is an ambient isotopy between them. -/
theorem isAmbientIsotopy_of_carries {Φ : ℝ → M → M} {T T' : InManifold V o}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hdiff : ∀ t, ∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ t) (hC : InManifold.Carries (Φ 1) T T') :
    IsAmbientIsotopy Φ T T' :=
  ⟨hΦ, h0, hdiff, hC.isImage⟩

/-- Ribbon graphs related by an ambient isotopy are isotopic. -/
theorem IsAmbientIsotopy.isotopic {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : IsAmbientIsotopy Φ T T') : Isotopic T T' :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨Φ, h⟩)

/-- A deformation inside a drawing is given by a smooth family of diagrams of the cube, inside
the open set of the drawing, whose ends are the diagrams of the two drawings. -/
theorem isDrawnIsotopy_iff {T T' : InManifold V o} :
    IsDrawnIsotopy T T' ↔ ∃ (P P' : InManifold.Drawing V o)
      (F : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1)),
      P'.nhd = P.nhd ∧ P'.chart = P.chart ∧
        F.diagram 0 (left_mem_Icc.2 zero_le_one) = P.diagram ∧
        F.diagram 1 (right_mem_Icc.2 zero_le_one) = P'.diagram ∧
        (∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ P.nhd) ∧
        P.graph = T ∧ P'.graph = T' := by
  simp only [IsDrawnIsotopy, Diagram.isDeformationWithin_iff_exists_family]
  constructor
  · rintro ⟨P, P', hn, hc, ⟨F, hs, h0, h1⟩, hT, hT'⟩
    exact ⟨P, P', F, hn, hc, h0, h1, hs, hT, hT'⟩
  · rintro ⟨P, P', F, hn, hc, h0, h1, hs, hT, hT'⟩
    exact ⟨P, P', hn, hc, ⟨F, hs, h0, h1⟩, hT, hT'⟩

/-- Ribbon graphs related by a deformation through ribbon graphs inside one drawing are
isotopic. -/
theorem IsDrawnIsotopy.isotopic {T T' : InManifold V o} (h : IsDrawnIsotopy T T') :
    Isotopic T T' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Every ribbon graph is isotopic to itself. -/
theorem Isotopic.refl (T : InManifold V o) : Isotopic T T :=
  Relation.EqvGen.refl T

/-- Isotopy of ribbon graphs is symmetric. -/
theorem Isotopic.symm {T T' : InManifold V o} (h : Isotopic T T') : Isotopic T' T :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy of ribbon graphs is transitive. -/
theorem Isotopic.trans {T T' T'' : InManifold V o} (h : Isotopic T T')
    (h' : Isotopic T' T'') : Isotopic T T'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Two ribbon graphs have the same isotopy class exactly when they are isotopic. -/
theorem Class.mk_eq_mk_iff {T T' : InManifold V o} :
    Class.mk T = Class.mk T' ↔ Isotopic T T' :=
  Quotient.eq (r := isotopySetoid V o)

/-- Every isotopy class is the class of a ribbon graph. -/
theorem Class.mk_surjective :
    Function.Surjective (Class.mk : InManifold V o → Class V o) :=
  Quotient.mk_surjective

end EmbeddedRibbonGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

namespace skeinModule

open EmbeddedRibbonGraph

/-- Isotopic ribbon graphs have the same class in the skein module. -/
theorem mk_eq_of_isotopic {T T' : InManifold V o} (h : Isotopic T T') :
    mk k θ T = mk k θ T' := by
  unfold mk
  rw [Class.mk_eq_mk_iff.2 h]

/-- The quotient map from the free module on the isotopy classes of ribbon graphs onto the skein
module. -/
def toSkein (k : Type*) [CommRing k] [Linear k V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (o : Manifold.Orientation I M) :
    (Class V o →₀ k) →ₗ[k] skeinModule k θ o :=
  (Submodule.span k (relations (k := k) θ o)).mkQ

/-- The quotient map sends the basis vector of the class of a graph to the class of the graph in
the skein module. -/
theorem toSkein_single (T : InManifold V o) :
    toSkein k θ o (Finsupp.single (Class.mk T) 1) = mk k θ T :=
  rfl

/-- The quotient map onto the skein module is surjective. -/
theorem toSkein_surjective : Function.Surjective (toSkein k θ o) :=
  (Submodule.span k (relations (k := k) θ o)).mkQ_surjective

/-- The quotient map kills exactly the submodule generated by the skein relations. -/
theorem toSkein_eq_zero_iff {x : Class V o →₀ k} :
    toSkein k θ o x = 0 ↔ x ∈ Submodule.span k (relations (k := k) θ o) :=
  Submodule.Quotient.mk_eq_zero _

/-- An instance of the skein relation holds in the skein module: the combination of the classes
of its graphs with its coefficients is zero. -/
theorem sum_smul_mk_eq_zero {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold V o}
    {β : ℝ × ℝ × ℝ → M} {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) : ∑ i, c i • mk k θ (T i) = 0 := by
  have h1 : (∑ i, Finsupp.single (Class.mk (T i)) (c i) : Class V o →₀ k) ∈
      Submodule.span k (relations (k := k) θ o) :=
    Submodule.subset_span ⟨n, c, T, β, X, Y, D, h, rfl⟩
  rw [← toSkein_eq_zero_iff.2 h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← toSkein_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The classes of the ribbon graphs span the skein module. -/
theorem span_range_mk :
    Submodule.span k (range (mk k θ : InManifold V o → skeinModule k θ o)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := toSkein_surjective x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | single a b =>
    obtain ⟨T, rfl⟩ := Class.mk_surjective a
    have h : (Finsupp.single (Class.mk T) b : Class V o →₀ k) =
        b • Finsupp.single (Class.mk T) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, toSkein_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

variable {N : Type*} [AddCommGroup N] [Module k N]

variable (k θ) in
/-- The linear map on the skein module defined by a function on ribbon graphs which takes the
same value on isotopic graphs and satisfies the skein relations. -/
def lift (f : InManifold V o → N) (hiso : ∀ T T', Isotopic T T' → f T = f T')
    (hrel : ∀ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
      IsRelationInstance θ o c T β D → ∑ i, c i • f (T i) = 0) : skeinModule k θ o →ₗ[k] N :=
  (Submodule.span k (relations (k := k) θ o)).liftQ
    (Finsupp.lsum ℕ fun a : Class V o =>
      (LinearMap.id : k →ₗ[k] k).smulRight (Quotient.lift f (fun T T' h => hiso T T' h) a))
    (Submodule.span_le.2 (by
      rintro x ⟨n, c, T, β, X, Y, D, h, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum, ← hrel n c T β X Y D h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.lsum_single]
      rfl))

/-- The linear map defined by a function on ribbon graphs sends the class of a graph to the
value of the function. -/
theorem lift_mk (f : InManifold V o → N) (hiso : ∀ T T', Isotopic T T' → f T = f T')
    (hrel : ∀ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
      IsRelationInstance θ o c T β D → ∑ i, c i • f (T i) = 0) (T : InManifold V o) :
    lift k θ f hiso hrel (mk k θ T) = f T := by
  have key : (Finsupp.lsum ℕ fun a : Class V o =>
      (LinearMap.id : k →ₗ[k] k).smulRight (Quotient.lift f (fun T T' h => hiso T T' h) a))
        (Finsupp.single (Class.mk T) (1 : k)) = f T := by
    rw [Finsupp.lsum_single]
    show (1 : k) • f T = f T
    rw [one_smul]
  exact key

/-- Two linear maps on the skein module which agree on the classes of the ribbon graphs are
equal. -/
theorem hom_ext {φ ψ : skeinModule k θ o →ₗ[k] N}
    (h : ∀ T : InManifold V o, φ (mk k θ T) = ψ (mk k θ T)) : φ = ψ :=
  LinearMap.ext_on_range (v := fun T : InManifold V o => mk k θ T) span_range_mk h

end skeinModule

end RibbonSkein
