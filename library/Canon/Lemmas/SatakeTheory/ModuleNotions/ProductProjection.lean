import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Subobject
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.ProjectionChart
import Canon.Lemmas.LanglandsSatake.Kunneth.ProductChart

/-!
# Submodules of inverse images along the projection of a product

Let `G` be an integral smooth affine scheme with a rational point, such as a connected linear
algebraic group. A submodule of an inverse image along the projection from `G × X` to `X` is
generated, near each point of `X`, by the sections it contains from `X`.

## Main results

* `SatakeTheory.generatesSubmodulesFromBase_of_isPullback`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {G X Z : Over (Spec (CommRingCat.of k))}
  [Smooth G.hom] [Smooth X.hom] [Smooth Z.hom] [IsAffine G.left] [IsIntegral G.left]

/-- Submodules of inverse images along the projection from a product with an integral smooth
affine scheme with a rational point come from the base. -/
theorem generatesSubmodulesFromBase_of_isPullback {q : Z ⟶ G} {p : Z ⟶ X}
    (H : IsPullback q.left p.left G.hom X.hom) (e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G) :
    GeneratesSubmodulesFromBase p := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.left.Opens) from trivial)
  have hG : IsAffineOpen (⊤ : G.left.Opens) := isAffineOpen_top _
  have hA : LanglandsSatake.prodOpen q p ⊤ U = p.left ⁻¹ᵁ U := top_inf_eq _
  refine ⟨U, hxU, hU, hA ▸ LanglandsSatake.isAffineOpen_prodOpen H hG hU, ?_⟩
  intro M N L ψ hM hψ g hg z hz
  suffices key : ∀ A : Z.left.Opens, A = LanglandsSatake.prodOpen q p ⊤ U →
      ∀ (hA : A ≤ p.left ⁻¹ᵁ U) (z : Γ((forgetAction Z).obj N, A)),
      z ∈ Set.range (g.val.app (op A)) →
        z ∈ Submodule.span Γ(Z.left, A) {y : Γ((forgetAction Z).obj N, A) |
          y ∈ Set.range (g.val.app (op A)) ∧ ∃ m, restrictDSection N hA (ψ.app U m) = y} by
    refine Submodule.span_mono ?_ (key _ hA.symm le_rfl z hz)
    rintro _ ⟨hy, m, rfl⟩
    exact ⟨hy, m, (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) _).symm⟩
  rintro A rfl hA z hz
  let := pullAlgebra q (inf_le_left : LanglandsSatake.prodOpen q p ⊤ U ≤ _)
  let := pullAlgebra p (inf_le_right : LanglandsSatake.prodOpen q p ⊤ U ≤ _)
  have := pullAlgebra_isScalarTower q
    (inf_le_left : LanglandsSatake.prodOpen q p ⊤ U ≤ _)
  have := pullAlgebra_isScalarTower p
    (inf_le_right : LanglandsSatake.prodOpen q p ⊤ U ≤ _)
  have := LanglandsSatake.isPushout_prod_sections H hG hU
  have : Algebra.Smooth k Γ(G.left, ⊤) := smooth_sections (k := k) hG
  let S := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let ε : Γ(S.left, ⊤) →ₐ[k] k :=
    { (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom with
      commutes' := fun c => (congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom
        (ConcreteCategory.congr_hom (S.left.presheaf.map_id _) _)).trans
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id_apply c) }
  exact mem_span_of_mem_range_app hM hψ g hU (LanglandsSatake.isAffineOpen_prodOpen H hG hU)
    hA (K := Γ(G.left, ⊤)) (ε.comp (pullbackSections e le_top)) rfl hz

end SatakeTheory

end
