import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Open and closed points

Over a field an étale algebra that is a quotient of the field on `π₀` is the field or zero.  So let
a point of a prestack over the field be affine, étale and a closed immersion on `π₀`.  The fibre
product with another point is empty or a point, and then the two points are equivalent.

## Main definitions

* `DerivedGeometry.clopenMaps`: the maps of algebras with this property.

## Main results

* `DerivedGeometry.isStronglyInitial_of_isEtale`: étale quotients of a field.
* `DerivedGeometry.exists_isStronglyInitial_of_clopen`: fibre products.
* `DerivedGeometry.nonempty_edge_of_clopen`: points above an open and closed point.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry.Prestack

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The components of an initial animated algebra over a field are the field. -/
theorem isField_piZeroObj {A : (animatedAlgebras k) _⦋0⦌} (hA : IsStronglyInitial A) :
    IsField (piZeroObj A) := by
  let o := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (algebraNerveVertex (.of k k))
  have ho : IsStronglyInitial o := isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨e⟩ := hA.nonempty_edge o
  have := (isInvertibleEdge_iff_isIso_homEquiv _).1
    ((hA.isInvertibleEdge ho e).map (animatedAlgebras.piZero k))
  let i : piZeroObj A ≅ piZeroObj o := @asIso _ _ _ _ _ this
  exact (CommAlgCat.algEquivOfIso (i ≪≫ piZeroOfAlgebraIso (.of k k))).toMulEquiv.isField
    (Field.toIsField k)

/-- **Étale quotients of a field** are the field or zero. -/
theorem isStronglyInitial_of_isEtale [CharZero k] {A B : (animatedAlgebras k) _⦋0⦌}
    (hA : IsStronglyInitial A) (e : SSet.Edge A B)
    (hs : Function.Surjective (animatedAlgebras.piZeroMap e.edge))
    (he : IsNoetherianRing ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2)) →
      animatedAlgebras.IsEtale e.edge) (hB : Nontrivial (piZeroObj B)) : IsStronglyInitial B := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨a, b, -⟩ := animatedAlgebras.exists_iso_homEquiv_map_piZero e
  have h₀ : IsField ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2)) :=
    (CommAlgCat.algEquivOfIso a).symm.toMulEquiv.isField (isField_piZeroObj hA)
  have h₁ : Nontrivial ((animatedAlgebras.piZeroChain e.edge).obj (1 : Fin 2)) :=
    (CommAlgCat.algEquivOfIso b.symm : piZeroObj B ≃ₐ[k] _).injective.nontrivial
  let _ := h₀.toField
  obtain ⟨I⟩ := (animatedAlgebras.isInvertibleEdge_of_isEtale
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) e (he inferInstance)
      ⟨RingHom.injective _, hs⟩).nonempty_invStruct
  exact hA.of_invStruct I

variable (k) in
/-- The maps of animated algebras whose target is initial if the source is initial and the target
is not zero. -/
def clopenMaps : Set ((animatedAlgebras k) _⦋1⦌) :=
  {e | IsStronglyInitial ((animatedAlgebras k).δ 1 e) →
    Nontrivial (piZeroObj ((animatedAlgebras k).δ 0 e)) →
      IsStronglyInitial ((animatedAlgebras k).δ 0 e)}

/-- These maps compose. -/
theorem δ_one_mem_clopenMaps (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : (animatedAlgebras k).δ 2 t ∈ clopenMaps k)
    (h₀ : (animatedAlgebras k).δ 0 t ∈ clopenMaps k) :
    (animatedAlgebras k).δ 1 t ∈ clopenMaps k := fun hi hn => by
  have e₀ : (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 1 t) =
      (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t) :=
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
  have e₁ : (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t) =
      (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 0 t) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t
  have e₂ : (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 1 t) =
      (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm
  rw [e₂] at hn ⊢
  refine h₀ (e₁ ▸ h₂ (e₀ ▸ hi) ?_) hn
  obtain ⟨f⟩ := nonempty_hom_piZero (SSet.Edge.mk ((animatedAlgebras k).δ 0 t) e₁.symm rfl)
  exact f.hom.toRingHom.domain_nontrivial

/-- Invertible maps are among them. -/
theorem mem_clopenMaps {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (he : InfinityCat.IsInvertibleEdge e) : e.edge ∈ clopenMaps k := fun hi _ => by
  have := animatedAlgebras.quasicategory k
  rw [e.src_eq] at hi
  rw [e.tgt_eq]
  exact hi.of_invStruct he.nonempty_invStruct.some

variable {F : Prestack k} {t : point k ⟶ F}
  (ht : IsAffineMorphismWith F.proj (clopenMaps k) (Hom.points t))

include ht

/-- **The fibre product of an open and closed point with an affine point** over the field is empty
or a point. -/
theorem exists_isStronglyInitial_of_clopen {Q W : SSet.{u + 1}} {π : W ⟶ F.points} {a : Q ⟶ W}
    {b : Q ⟶ animatedAlgebras k} (sq : IsPullback a b π (Hom.points t)) (hπ : leftFibrations π)
    {s : W _⦋0⦌} (hs : IsStronglyInitial s) (h₀ : IsStronglyInitial (F.proj.app _ (π.app _ s))) :
    ∃ v : Q _⦋0⦌, IsStronglyInitial v ∧
      (Nontrivial (piZeroObj (b.app _ v)) → IsStronglyInitial (b.app _ v)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (point k)
  obtain ⟨v, e, hv, he⟩ :=
    ht.exists_edge_pullback δ_one_mem_clopenMaps mem_clopenMaps F.property hπ hs
  have h : (animatedAlgebras k).δ 0 (F.proj.app _ (π.app _ e.edge)) =
      b.app _ (sq.isoPullback.inv.app _ v) := by
    refine ((e.map π).map F.proj).tgt_eq.trans ?_
    refine (congrArg (F.proj.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := π) (g := Hom.points t)) _) v)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj t) _)
      ((pullback.snd π (Hom.points t)).app _ v)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_inv_snd _) v).symm
  refine ⟨_, (isStronglyInitial_app_iff_of_isIso sq.isoPullback.inv v).2 hv, fun hn => ?_⟩
  rw [← h] at hn ⊢
  exact he (((e.map π).map F.proj).src_eq ▸ h₀) hn

/-- **A point over the field with a map to an open and closed point** is equivalent to it. -/
theorem nonempty_edge_of_clopen {y : F.points _⦋0⦌} (hy : IsStronglyInitial (F.proj.app _ y))
    {c : (animatedAlgebras k) _⦋0⦌} (hc : Nontrivial (piZeroObj c))
    (ε : SSet.Edge y ((Hom.points t).app _ c)) (o : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (SSet.Edge y ((Hom.points t).app _ o)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base F
  have hπ := pointSlice.leftFibrations_points F y
  let π := Hom.points (pointSlice.toBase F y)
  have hs := HomInitial.isStronglyInitial_identity y
  have hi := pointSlice.toBase_identityPoint F y
  obtain ⟨v, hv, h⟩ := exists_isStronglyInitial_of_clopen ht
    (IsPullback.of_hasPullback π (Hom.points t)) hπ hs
    ((congrArg (fun z => IsStronglyInitial (F.proj.app _ z)) hi).mpr hy)
  obtain ⟨d, hd₁, hd⟩ := hπ.exists_lift_edge (pointSlice.identityPoint F y) ε.edge
    (ε.src_eq.trans hi.symm)
  obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback π (Hom.points t))
    ((pointSlice F y).points.δ 0 d) c
    ((δ_naturality_apply π 0 d).trans ((congrArg _ hd).trans ε.tgt_eq))
  obtain ⟨β⟩ := hv.nonempty_edge w
  let a : (animatedAlgebras k) _⦋0⦌ := (pullback.snd π (Hom.points t)).app _ v
  have ha : IsStronglyInitial a := h (by
    obtain ⟨f⟩ := nonempty_hom_piZero (B := c)
      ((β.map (pullback.snd π (Hom.points t))).ofEq rfl hw₂)
    exact f.hom.toRingHom.domain_nontrivial)
  obtain ⟨γ⟩ := ha.nonempty_edge o
  obtain ⟨α⟩ := hs.nonempty_edge ((pullback.fst π (Hom.points t)).app _ v)
  exact nonempty_edge_trans ((α.map π).ofEq hi (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := π) (g := Hom.points t)) _) v))
    (SSet.Edge.map (X := (point k).points) γ (Hom.points t))

end DerivedGeometry

end
