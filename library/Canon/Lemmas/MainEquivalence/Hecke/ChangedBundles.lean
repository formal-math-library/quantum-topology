import Canon.MainEquivalence.ChangedBundle

/-!
# Bundles changed by a loop, and modifications

A modification of a bundle at some points that all agree, whose class is that of a loop, changes
every isomorphic bundle by this loop.

## Main results

* `SatakeTheory.MainEquivalence.isChangedBy_of_modification`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k} {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  (θ : MapOver (𝟙 _) T T') {x : testScheme R ⟶ X} {A : CommAlgCat.{u} k}

/-- Restrictions of a torsor with equal points. -/
theorem _root_.AlgebraicGeometry.TrivialisedTorsor.ofPart_congr {B : Scheme.{u}} {G : Over B}
    [GrpObj G] {Y D U : Over B} {S : SchemeTorsor G Y} {i : D ⟶ Y} {j : U ⟶ D} {t t' : U ⟶ S.tot}
    (e : t = t') (ht : t ≫ S.proj = j ≫ i) (ht' : t' ≫ S.proj = j ≫ i) :
    TrivialisedTorsor.ofPart S i j t ht = TrivialisedTorsor.ofPart S i j t' ht' := by
  subst e
  rfl

section Off

variable (x) {I J : Type u} [Fintype I] [Fintype J] (f : I → J) (φ : R →ₐ[k] A)

/-- The restrictions of isomorphic bundles off a moving point, with other labels. -/
def relabelOff : MapOver
    (graphsComplementRelabel f (paramTuple (fun _ : J => x) φ))
    (T.pullback (offToBase (fun _ : J => x) φ)) (T'.pullback (offToBase (fun _ : I => x) φ)) :=
  θ.restrict _ (by
    rw [Category.comp_id, offToBase, offToBase, ← Category.assoc]
    exact congrArg (· ≫ _) (graphsComplementRelabel_ι f _))

variable [Nonempty I] [Nonempty J] {x} {σ : PointSection ⟨R, T⟩ x} {σ' : PointSection ⟨R, T'⟩ x}
  (h : σ.hom ≫ θ.hom = σ'.hom)

include h in
/-- The sections of isomorphic bundles off the point. -/
theorem bandSection_relabelOff :
    σ.bandSection (fun _ : J => rfl) φ ≫ (relabelOff θ x f φ).hom =
      σ'.bandSection (fun _ : I => rfl) φ := by
  refine (T'.isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, relabelOff, MapOver.restrict_hom_fst, PointSection.bandSection_fst,
      ← Category.assoc, PointSection.bandSection_fst, Category.assoc, Category.assoc, h]
  · rw [Category.assoc, relabelOff, MapOver.restrict_hom_proj, PointSection.bandSection_proj,
      ← Category.assoc, PointSection.bandSection_proj]
    refine graphsComplement.hom_ext ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (graphsComplementRelabel_ι f _)).trans ?_))
    exact (isPullback_pointBand _).w.trans (isPullback_pointBand _).w.symm

end Off

variable [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {σ : PointSection ⟨R, T⟩ x} {σ' : PointSection ⟨R, T'⟩ x} (h : σ.hom ≫ θ.hom = σ'.hom)
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme R ⟶ X)} (hy : ∀ i, y i = x)

include h in
/-- **A modification whose class is that of a loop** changes isomorphic bundles by the loop. -/
theorem isChangedBy_of_modification {Q : BunPoint X (hopfGroup k H)} (φ : R ⟶ Q.algebra)
    {g : LoopGroup k H Q.algebra} (M : Modification Q.algebra y T') (hφ : M.map = φ.hom)
    (hM : M.source = Q.torsor)
    (hg : PointSection.modificationClass (P := ⟨R, T'⟩) hy σ' hV hs hx M =
      loopTorsorClass k H _ g) :
    IsChangedBy (P := ⟨R, T⟩) hV hs hx σ φ g := by
  obtain rfl : y = fun _ => x := funext hy
  obtain ⟨ψ, S, a⟩ := M
  refine ⟨⟨ψ, S, (relabelOff θ x (fun _ : I => PUnit.unit) ψ).compOver a
    (graphsComplementRelabel_ι _ _)⟩, hφ, hM, Eq.trans ?_ hg⟩
  have e := congrArg (· ≫ a.hom) (bandSection_relabelOff θ (fun _ : I => PUnit.unit) ψ h)
  refine congrArg (fun q => seriesClass hV hs _ (TrivialisedTorsor.toClass q))
    (TrivialisedTorsor.ofPart_congr ((Category.assoc _ _ _).symm.trans e) _ _)

end SatakeTheory.MainEquivalence

end
