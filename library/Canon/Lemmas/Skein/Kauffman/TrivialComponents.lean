/-
The Kauffman skein module with the relations that remove a trivial component.
-/
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations

/-!
# The relations that remove a trivial component

The Kauffman skein module modulo the relations `L ⊔ T₁ = ((a + a⁻¹) / x - 1) L` is the module of all
isotopy classes of framed links with the three relations `L₊ + L₋ = x (L₀ + L∞)`, `L⁽¹⁾ = a L` and
`L ⊔ T₁ = ((a + a⁻¹) / x - 1) L`.

## Main result

* `Skein.KauffmanSkeinModule.exists_quotient_trivialComponentRelations_equiv`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.KauffmanSkeinModule

open kauffmanSkeinModule (toReduced)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- **The Kauffman skein module modulo the relations that remove a trivial component** is the module
of all isotopy classes of framed links with the skein relation `L₊ + L₋ = x (L₀ + L∞)`, the framing
relation `L⁽¹⁾ = a L` and the relation `L ⊔ T₁ = ((a + a⁻¹) / x - 1) L`. -/
theorem exists_quotient_trivialComponentRelations_equiv :
    ∃ e : (KauffmanSkeinModule o R a x ⧸ trivialComponentRelations o R a x) ≃ₗ[R]
        (LinkClass I M →₀ R) ⧸ Submodule.span R (kauffmanRelators o R a x ∪
          {r | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
            r = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 -
              (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
                Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1}),
      ∀ L : FramedLink I M, e (Submodule.Quotient.mk (toReduced o R a x L)) =
        Submodule.Quotient.mk
          (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1) := by
  set S : Set (LinkClass I M →₀ R) := {r | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
    r = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1}
  have h1 : KauffmanLinkModule.trivialComponentRelations o R a x =
      (Submodule.span R (kauffmanRelators o R a x ∪ S)).map
        (Submodule.span R (kauffmanRelators o R a x)).mkQ := by
    have h2 : (Submodule.span R (kauffmanRelators o R a x)).map
        (Submodule.span R (kauffmanRelators o R a x)).mkQ = ⊥ := by
      rw [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]
    rw [Submodule.span_union, Submodule.map_sup, h2, bot_sup_eq, Submodule.map_span]
    unfold KauffmanLinkModule.trivialComponentRelations
    congr 1
    ext r
    constructor
    · rintro ⟨L, L', h, rfl⟩
      exact ⟨_, ⟨L, L', h, rfl⟩, (map_sub _ _ _).trans (congrArg _ (map_smul _ _ _))⟩
    · rintro ⟨_, ⟨L, L', h, rfl⟩, rfl⟩
      exact ⟨L, L', h, (map_sub _ _ _).trans (congrArg _ (map_smul _ _ _))⟩
  let e₁ : KauffmanLinkModule o R a x ≃ₗ[R]
      (LinkClass I M →₀ R) ⧸ Submodule.span R (kauffmanRelators o R a x) := LinearEquiv.refl R _
  let e₂ : KauffmanSkeinModule o R a x ≃ₗ[R]
      KauffmanLinkModule o R a x ⧸ KauffmanLinkModule.emptyLinkRelations o R a x :=
    LinearEquiv.refl R _
  exact ⟨(Submodule.Quotient.equiv _ _ e₂ (by
    rw [trivialComponentRelations_eq_map]
    exact Submodule.map_id _)).trans ((Submodule.quotientQuotientEquivQuotient _ _
      (KauffmanLinkModule.emptyLinkRelations_le_trivialComponentRelations o R a x)).trans
        ((Submodule.Quotient.equiv _ _ e₁ ((Submodule.map_id _).trans h1)).trans
          (Submodule.quotientQuotientEquivQuotient _ _ (Submodule.span_mono subset_union_left)))),
    fun L => rfl⟩

end Skein.KauffmanSkeinModule
