import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscreteFibreProduct

/-!
# Pairs of arrows above pairs of arrows with known loops

Let `φ : E ⟶ S` and `ρ : S ⟶ animatedAlgebras` be left fibrations, `s` a point of `S` and `W` the
points of `E` with an arrow from `s` to their image, corepresented over the algebra `B`.  Let `w`
be a point of `W` over the ground ring and `r` a point of `E`.  If the pairs of an arrow out of
`s` and an arrow out of the image of `r` with the same end are corepresented over `C`, by a flat
map `B ⟶ C`, then the pairs of an arrow out of the point of `w` and an arrow out of `r` with the
same end are corepresented over `k ⊗_B C`: this is the base change of the first pairs along the
point `B ⟶ k`.

## Main results

* `DerivedGeometry.rlp_trivialisedPairsMap`: pairs in `E` with a trivialisation are pairs in `S`.
* `DerivedGeometry.isStronglyInitial_forgetTrivialisation`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

variable {E S : SSet.{u}} (φ : E ⟶ S) (s : S _⦋0⦌) (r : E _⦋0⦌)

/-- The points of `E` with arrows to them from `r`, and to their images from `s`. -/
abbrev trivialisedPairs : SSet.{u} :=
  pullback (pullback.fst φ (sliceEnd s)) (sliceEnd r)

/-- The two arrows in `S`. -/
def trivialisedPairsMap : trivialisedPairs φ s r ⟶ pullback (sliceEnd s) (sliceEnd (φ.app _ r)) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd φ (sliceEnd s)) (pullback.snd _ _ ≫ sliceMap φ r)
    (by rw [Category.assoc, Category.assoc, sliceMap_sliceEnd, ← pullback.condition,
      pullback.condition_assoc])

/-- The first of the two arrows. -/
theorem trivialisedPairsMap_fst :
    trivialisedPairsMap φ s r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd φ (sliceEnd s) :=
  pullback.lift_fst _ _ _

/-- The second of the two arrows. -/
theorem trivialisedPairsMap_snd :
    trivialisedPairsMap φ s r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ sliceMap φ r :=
  pullback.lift_snd _ _ _

/-- Pairs in `E` with a trivialisation are pairs in `S`, up to a trivial fibration. -/
theorem rlp_trivialisedPairsMap (hφ : SSet.leftFibrations φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (trivialisedPairsMap φ s r) := by
  have outer : IsPullback (pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r) ≫
      pullback.snd φ (sliceEnd s)) (pullback.snd _ _) (sliceEnd s) (sliceEnd r ≫ φ) :=
    (IsPullback.of_hasPullback (pullback.fst φ (sliceEnd s)) (sliceEnd r)).paste_horiz
      (IsPullback.of_hasPullback φ (sliceEnd s)).flip
  rw [← sliceMap_sliceEnd, ← trivialisedPairsMap_fst] at outer
  have sq : IsPullback (trivialisedPairsMap φ s r) (pullback.snd _ _) (pullback.snd _ _)
    (sliceMap φ r) :=
    IsPullback.of_right outer (trivialisedPairsMap_snd φ s r)
      (IsPullback.of_hasPullback (sliceEnd s) (sliceEnd (φ.app _ r)))
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    sq.flip (rlp_sliceMap hφ r)

variable (w : (pullback φ (sliceEnd s)) _⦋0⦌)

/-- Lifted pairs with an arrow from `w` to their trivialised points, as pairs of arrows out of
the point of `w` and out of `r`. -/
def forgetTrivialisation : pullback (pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r))
      (sliceEnd w) ⟶ pullback (sliceEnd ((pullback.fst φ (sliceEnd s)).app _ w)) (sliceEnd r) :=
  pullback.lift (pullback.snd _ _ ≫ sliceMap (pullback.fst φ (sliceEnd s)) w)
    (pullback.fst _ _ ≫ pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
      (sliceMap_sliceEnd (pullback.fst φ (sliceEnd s)) w)).trans
      ((pullback.condition_assoc _).symm.trans ((congrArg (pullback.fst _ _ ≫ ·)
        pullback.condition).trans (Category.assoc _ _ _).symm))))

/-- Forgetting the trivialisation of the common end is a trivial fibration. -/
theorem rlp_forgetTrivialisation [Quasicategory S] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forgetTrivialisation φ s r w) := by
  have hfst : SSet.leftFibrations (pullback.fst φ (sliceEnd s)) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd s)
  have outer : IsPullback (pullback.fst (pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r))
      (sliceEnd w) ≫ pullback.snd _ _) (pullback.snd _ _) (sliceEnd r)
      (sliceEnd w ≫ pullback.fst φ (sliceEnd s)) :=
    (IsPullback.of_hasPullback (pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r))
      (sliceEnd w)).paste_horiz
      (IsPullback.of_hasPullback (pullback.fst φ (sliceEnd s)) (sliceEnd r)).flip
  have e₁ : forgetTrivialisation φ s r w ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ sliceMap (pullback.fst φ (sliceEnd s)) w := pullback.lift_fst _ _ _
  have e₂ : forgetTrivialisation φ s r w ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  rw [← sliceMap_sliceEnd, ← e₂] at outer
  have sq := IsPullback.of_right outer e₁
    (IsPullback.of_hasPullback (sliceEnd _) (sliceEnd r)).flip
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    sq.flip (rlp_sliceMap hfst w)

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Edges from the ground ring to a discrete algebra are equal on `π₀`. -/
theorem piZero_edge_eq_of_ground {D : CommAlgCat.{u} k} (e f : SSet.Edge
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k k)))
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D))) :
    (animatedAlgebras.piZero k).app _ e.edge = (animatedAlgebras.piZero k).app _ f.edge := by
  obtain ⟨c, -⟩ := exists_piZero_ofAlgebraFunctor_iso k
  have h : edgeZeroHom e = edgeZeroHom f := by
    rw [← cancel_epi (c (CommAlgCat.of k k)).inv, ← cancel_mono (c D).hom]
    exact CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)
  exact congrArg SSet.Edge.edge (nerve.homEquiv.injective h)

/-- The fibre product along a point over the ground ring, flat on the other side: one edge is
enough to test a vertex. -/
theorem isStronglyInitial_pullback_of_ground (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X Y P : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p)
    {g : Y ⟶ X} {h : P ⟶ X} (hg : SSet.leftFibrations g) (hh : SSet.leftFibrations h)
    {x w : X _⦋0⦌} (hx : IsStronglyInitial x) {y : Y _⦋0⦌} (hy : IsStronglyInitial y)
    {q : P _⦋0⦌} (hq : IsStronglyInitial q) (hqw : h.app _ q = w) {B C D : CommAlgCat.{u} k}
    {ψ : B ⟶ C} {e : B ⟶ CommAlgCat.of k k} {i : C ⟶ D} {j : CommAlgCat.of k k ⟶ D}
    (hD : IsPushout ψ e i j) (hψ : ψ.hom.toRingHom.Flat)
    (α : SSet.Edge x (g.app _ y)) (hα : p.app _ α.edge = (ofAlgebraEdge k ψ).edge)
    (β : SSet.Edge x w) (hβ : p.app _ β.edge = (ofAlgebraEdge k e).edge) (u : (pullback g h) _⦋0⦌)
    (hu : (pullback.fst g h ≫ g ≫ p).app _ u =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D))
    (a : SSet.Edge y ((pullback.fst g h).app _ u))
    (ha : (g ≫ p ≫ animatedAlgebras.piZero k).app _ a.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge) :
    IsStronglyInitial u := by
  obtain ⟨b⟩ := hq.nonempty_edge ((pullback.snd g h).app _ u)
  have h₀ : (h ≫ p).app _ q = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k)) := by
    change p.app _ (h.app _ q) = _
    rw [hqw, ← β.tgt_eq, δ_naturality_apply, hβ]
    exact (ofAlgebraEdge k e).tgt_eq
  refine (exists_isStronglyInitial_pullback_ofAlgebra hT hp hg hh hx hy hq hD hψ α hα
    (β.ofEq rfl hqw.symm) hβ).2 u hu a b ha ?_
  exact piZero_edge_eq_of_ground ((b.map (h ≫ p)).ofEq h₀ ((congrArg
    (fun f : pullback g h ⟶ animatedAlgebras k => f.app _ u)
    (pullback.condition_assoc p)).symm.trans hu)) (ofAlgebraEdge k j)

/-- **Pairs of arrows above pairs with known loops.**  With `W` corepresented over `B` and the
pairs in `S` over `C`, flat over `B`, a lifted pair over `D = k ⊗_B C` with a trivialisation
from `w`, whose image receives the map `C ⟶ D` from the initial pair, gives an initial pair in
`E`. -/
theorem isStronglyInitial_forgetTrivialisation (hT : InfinityCat.IsEquivalence (toAnimated k))
    {E S : SSet.{u + 1}} {φ : E ⟶ S} (hφ : SSet.leftFibrations φ) {ρ : S ⟶ animatedAlgebras k}
    (hρ : SSet.leftFibrations ρ) {s : S _⦋0⦌} {r : E _⦋0⦌}
    {x w : (pullback φ (sliceEnd s)) _⦋0⦌} (hx : IsStronglyInitial x)
    {q : (trivialisedPairs φ s r) _⦋0⦌} (hq : IsStronglyInitial
      ((trivialisedPairsMap φ s r).app _ q))
    {B C D : CommAlgCat.{u} k} {ψ : B ⟶ C} {e : B ⟶ CommAlgCat.of k k} {i : C ⟶ D}
    {j : CommAlgCat.of k k ⟶ D} (hD : IsPushout ψ e i j) (hψ : ψ.hom.toRingHom.Flat)
    (α : SSet.Edge x ((pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r)).app _ q))
    (hα : (pullback.fst φ (sliceEnd s) ≫ φ ≫ ρ).app _ α.edge = (ofAlgebraEdge k ψ).edge)
    (β : SSet.Edge x w)
    (hβ : (pullback.fst φ (sliceEnd s) ≫ φ ≫ ρ).app _ β.edge = (ofAlgebraEdge k e).edge)
    (u : (pullback (pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r)) (sliceEnd w)) _⦋0⦌)
    (hu : (pullback.fst _ _ ≫ pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r) ≫
        pullback.fst φ (sliceEnd s) ≫ φ ≫ ρ).app _ u =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D))
    (a : SSet.Edge ((trivialisedPairsMap φ s r).app _ q)
      ((trivialisedPairsMap φ s r).app _ ((pullback.fst _ (sliceEnd w)).app _ u)))
    (ha : (pullback.fst (sliceEnd s) (sliceEnd (φ.app _ r)) ≫ sliceEnd s ≫ ρ ≫
        animatedAlgebras.piZero k).app _ a.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge) :
    IsStronglyInitial ((forgetTrivialisation φ s r w).app _ u) := by
  have := animatedAlgebras.quasicategory k
  have := hρ.innerFibration
  have : Quasicategory S := quasicategory_of_innerFibration ρ
  have := hφ.innerFibration
  have : Quasicategory E := quasicategory_of_innerFibration φ
  let g := pullback.fst (pullback.fst φ (sliceEnd s)) (sliceEnd r)
  let p := pullback.fst φ (sliceEnd s) ≫ φ ≫ ρ
  let τ := pullback.fst (sliceEnd s) (sliceEnd (φ.app _ r)) ≫ sliceEnd s ≫ ρ
  have hfst : SSet.leftFibrations (pullback.fst φ (sliceEnd s)) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd s)
  have := hfst.innerFibration
  have : Quasicategory (pullback φ (sliceEnd s)) :=
    quasicategory_of_innerFibration (pullback.fst φ (sliceEnd s))
  have hp : SSet.leftFibrations p := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hfst
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hφ hρ)
  have hg : SSet.leftFibrations g :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd r)
  have hq' : IsStronglyInitial q :=
    IsStronglyInitial.of_trivialFibrations (rlp_trivialisedPairsMap φ s r hφ) hq
  let z := (pullback.fst g (sliceEnd w)).app _ u
  have hgτ : trivialisedPairsMap φ s r ≫ τ = g ≫ p := by
    rw [← Category.assoc, trivialisedPairsMap_fst, Category.assoc, ← pullback.condition_assoc]
  obtain ⟨a'⟩ := hq'.nonempty_edge z
  have ha' : (g ≫ p ≫ animatedAlgebras.piZero k).app _ a'.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge := by
    refine ((congrArg (fun f : trivialisedPairs φ s r ⟶ animatedAlgebras k =>
      (animatedAlgebras.piZero k).app _ (f.app _ a'.edge)) hgτ).symm).trans (Eq.trans ?_ ha)
    have hc : ∀ {A B C D : SSet.{u + 1}} (f : A ⟶ B) (t : B ⟶ C) (p : C ⟶ D) (e : A _⦋1⦌),
        p.app _ ((f ≫ t).app _ e) = (t ≫ p).app _ (f.app _ e) := fun _ _ _ _ => rfl
    refine (hc (trivialisedPairsMap φ s r) τ _ a'.edge).trans
      ((SSet.map_edge_eq_of_isStronglyInitial (τ ≫ animatedAlgebras.piZero k) hq
        (a'.map (trivialisedPairsMap φ s r)) a).trans (congrArg
          (fun f : pullback (sliceEnd s) (sliceEnd (φ.app _ r)) ⟶ nerve (CommAlgCat.{u} k) =>
            f.app _ a.edge) ?_))
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  have hu' := isStronglyInitial_pullback_of_ground hT hp hg (leftFibrations_sliceEnd w) hx hq'
    (isStronglyInitial_identityArrow w) (sliceEnd_identityArrow w) hD hψ α hα β hβ u hu a' ha'
  exact (isStronglyInitial_app_iff_of_trivialFibration (rlp_forgetTrivialisation φ s r w) u).2 hu'

end SatakeTheory.RankOne.DerivedGeometry
