import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.SplitEmbedding
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.FaithfulSections
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedExterior

/-!
# Invariants split off on products with a classifying stack

Let `Z` be the classifying stack of a reductive group.  Pullback of sheaves along the projection
`Z × D ⟶ D` is fully faithful and has a right adjoint, the invariants, which are a direct summand:
pullback along the trivial bundle has a right adjoint with split units.  The same holds for the
finite powers of `Z`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SplitsInvariants B`: invariants split off on products with `B`.
* `SatakeTheory.CoarseFunctor.SplitsInvariants.isClosedUnderFiniteProducts`: finite products.
* `SatakeTheory.CoarseFunctor.splitsInvariants_classifyingStack`: classifying stacks.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.Tori
open Limits (BinaryFan)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {B B' D Y Z : Prestack k}

/-- Pullback along the projections from products with `B` is a split embedding. -/
def SplitsInvariants : ObjectProperty (Prestack k) := fun B =>
  ∀ ⦃Y D : Prestack k⦄ (q : Y ⟶ B) (p : Y ⟶ D), IsPointwiseEquivalence (prod.lift q p) →
    IsSplitEmbedding (colourPullback p)

omit [CharZero k] in
/-- The projections of a product form an equivalence with the product. -/
theorem isPointwiseEquivalence_lift_fst_snd (B D : Prestack k) :
    IsPointwiseEquivalence (prod.lift (prod.fst B D) (prod.snd B D)) := by
  rw [show prod.lift (prod.fst B D) (prod.snd B D) = 𝟙 _ from
    prod.hom_ext (by rw [prod.lift_fst, Category.id_comp])
      (by rw [prod.lift_snd, Category.id_comp])]
  exact isPointwiseEquivalence_id _

/-- Composites of maps along which pullback is a split embedding. -/
theorem isSplitEmbedding_colourPullback_comp {f : Y ⟶ Z} {p : Z ⟶ D}
    (hf : IsSplitEmbedding (colourPullback f)) (hp : IsSplitEmbedding (colourPullback p)) :
    IsSplitEmbedding (colourPullback (f ≫ p)) :=
  have := quasicategory_dgAlgebra k
  (hp.comp hf).of_iso (RankOne.pullbackColourMapComp (isCoCartesianFamily_moduleFamilyProj k) f p)

/-- Pullback along an equivalence is a split embedding. -/
theorem isSplitEmbedding_colourPullback {f : Y ⟶ Z} (hf : IsPointwiseEquivalence f) :
    IsSplitEmbedding (colourPullback f) :=
  have := isEquivalence_colourPullback hf
  isSplitEmbedding_of_isEquivalence _

namespace SplitsInvariants

/-- It is enough to know the products themselves. -/
theorem of_prod (h : ∀ D, IsSplitEmbedding (colourPullback (prod.snd B D))) : SplitsInvariants B :=
  fun Y D q p hqp => by
    have := isSplitEmbedding_colourPullback_comp (isSplitEmbedding_colourPullback hqp) (h D)
    rwa [prod.lift_snd] at this

/-- **Products** of stacks on which invariants split off. -/
theorem prod (hB : SplitsInvariants B) (hB' : SplitsInvariants B') :
    SplitsInvariants (Prestack.prod B B') := fun Y D q p h => by
  let f : Y ⟶ Prestack.prod B' D := prod.lift (q ≫ prod.snd B B') p
  have h₁ := isSplitEmbedding_colourPullback_comp (hB _ f h.lift_assoc)
    (hB' _ _ (isPointwiseEquivalence_lift_fst_snd B' D))
  rwa [prod.lift_snd] at h₁

/-- **Equivalent stacks.** -/
theorem of_isPointwiseEquivalence (hB : SplitsInvariants B) {e : B' ⟶ B}
    (he : IsPointwiseEquivalence e) : SplitsInvariants B' := fun Y D q p h => by
  have h' : prod.lift (q ≫ e) p = prod.lift q p ≫ prod.map e (𝟙 D) := prod.hom_ext
    (by rw [Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc, prod.lift_fst])
    (by rw [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, prod.lift_snd])
  exact hB (q ≫ e) p (h' ▸ h.comp (he.prodMap D))

/-- **Finite products** of stacks on which invariants split off. -/
theorem isClosedUnderFiniteProducts :
    ObjectProperty.IsClosedUnderFiniteProducts (SplitsInvariants (k := k)) := by
  have := hasFiniteProducts_prestack k
  have : ObjectProperty.IsClosedUnderLimitsOfShape (SplitsInvariants (k := k))
      (Discrete.{0} PEmpty) := ⟨by
    rintro P ⟨h⟩ Y D q r hr
    have : IsIso (prod.snd P D) := ⟨prod.lift (h.isLimit.lift ⟨D, { app := fun j => j.as.elim }⟩)
      (𝟙 D), prod.hom_ext (h.isLimit.hom_ext fun j => j.as.elim)
        (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
      prod.lift_snd _ _⟩
    refine isSplitEmbedding_colourPullback ?_
    rw [← prod.lift_snd q r]
    exact hr.comp (isPointwiseEquivalence_of_isIso _)⟩
  have : ObjectProperty.IsClosedUnderBinaryProducts (SplitsInvariants (k := k)) := ⟨by
    rintro P ⟨h⟩
    exact ((h.prop_diag_obj ⟨.left⟩).prod (h.prop_diag_obj ⟨.right⟩)).of_isPointwiseEquivalence
      (isPointwiseEquivalence_of_isIso (h.isLimit.conePointsIsoOfNatIso
        (BinaryFan.isLimitMk (fun s => prod.lift s.fst s.snd) (fun _ => prod.lift_fst _ _)
          (fun _ => prod.lift_snd _ _) fun s m h₁ h₂ => prod.hom_ext
            (h₁.trans (prod.lift_fst _ _).symm) (h₂.trans (prod.lift_snd _ _).symm))
        (Limits.diagramIsoPair _)).hom)⟩
  exact .mk'

end SplitsInvariants

/-- **Invariants split off on products with the classifying stack** of a reductive group. -/
theorem splitsInvariants_classifyingStack [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) : SplitsInvariants Z := .of_prod fun D => by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k H := hH.1
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  let s : D ⟶ Prestack.prod Z D := prod.lift (toPoint D ≫ π) (𝟙 D)
  have hs : s ≫ prod.snd Z D = 𝟙 D := prod.lift_snd _ _
  have hs' : IsPointwiseEquivalence (s ≫ prod.snd Z D) := hs ▸ isPointwiseEquivalence_id _
  have hq : s ≫ prod.fst Z D = toPoint D ≫ π := prod.lift_fst _ _
  have h := isPointwiseEquivalence_lift_fst_snd Z D
  obtain ⟨G, adj, -⟩ := exists_colourPullback_adjunction (prod.snd Z D)
    (hasPerfectFibres_prodSnd (isPerfectArtinStack_of_isClassifyingStack hη) D)
  have := adj.isLeftAdjoint
  obtain ⟨i, -⟩ := exists_colourPullback_id hs
  obtain ⟨Q, f, l, Γ, adjΓ, hl, ⟨e⟩, -⟩ := exists_pushforward_section hH hη hπ hs' hq
  have := isEquivalence_colourPullback hl
  have := isEquivalence_colourPullback h
  have := adjΓ.isLeftAdjoint
  let F := colourPullback (prod.lift (prod.fst Z D) (prod.snd Z D))
  have : (colourPullback s).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerLeft F.inv e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  exact isSplitEmbedding_of_retraction i (.ofIsLeftAdjoint _)
    (isSplitMono_unit_section hH hη hπ h hs' hq (.ofIsLeftAdjoint _))

end SatakeTheory.CoarseFunctor

end
