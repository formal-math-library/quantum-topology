/-
Framed manifolds over the link among smooth manifolds with a framing and a map to the link.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.BaseChange
import Canon.Lemmas.Supplements.OverLink.TangentLift.Smooth
import Canon.Lemmas.FurtherNotions.OverLink.NerveEquivalence

/-!
# Framings as structure

A framed manifold over the link is a smooth manifold with a framing and a map to the link.  The
infinity-categories of the two are equivalent, since every framing of a manifold belongs to a framed
manifold.

## Main results

* `Supplements.TangentLift.isEquivalence_toLift`
-/

open CategoryTheory Topology Simplicial SimplicialCategory MonoidalCategory
open CartesianMonoidalCategory InfinityCat InfinityCat.OperadicNerve CoherentNerve
open FactorizationHomology FurtherTheory FurtherTheory.OverLink
open scoped unitInterval

noncomputable section

namespace Supplements.TangentLift

variable {d n : ℕ}

namespace Lift

variable {L : Type} [TopologicalSpace L] {M N : Lift n L}

/-- A diffeomorphism that commutes with the maps to `L` and preserves the framings is a morphism. -/
theorem isTangentMap_strict (e : M.piece.pts ≃ₜ N.piece.pts) (h : ∀ p, N.toBase (e p) = M.toBase p)
    (h' : HasDerivative M.piece N.piece e fun p => (N.framing (e p))⁻¹ * M.framing p) :
    IsTangentMap M.piece N.piece
      (bundleMap (Fr.strict (M := M.fr) (N := N.fr) ⟨e, e.continuous⟩ h)) :=
  ⟨e.isOpenEmbedding, (funext (Fr.matrix_strict (M := M.fr) (N := N.fr) ⟨e, e.continuous⟩
    h)).symm.subst (motive := HasDerivative M.piece N.piece e) h'⟩

/-- A diffeomorphism that commutes with the maps to `L` and preserves the framings is an
isomorphism. -/
def isoOfHomeomorph (e : M.piece.pts ≃ₜ N.piece.pts) (h : ∀ p, N.toBase (e p) = M.toBase p)
    (h₁ : HasDerivative M.piece N.piece e fun p => (N.framing (e p))⁻¹ * M.framing p)
    (h₂ : HasDerivative N.piece M.piece e.symm fun q => (M.framing (e.symm q))⁻¹ * N.framing q) :
    M ≅ N where
  hom := ⟨_, isTangentMap_strict e h h₁⟩
  inv := ⟨_, isTangentMap_strict e.symm (fun q => (h (e.symm q)).symm.trans
    (congrArg N.toBase (e.apply_symm_apply q))) h₂⟩
  hom_inv_id := Subtype.ext ((Fr.strict_comp_strict _ _ _ _).trans
    (Fr.strict_eq_id (ContinuousMap.ext e.symm_apply_apply)))
  inv_hom_id := Subtype.ext ((Fr.strict_comp_strict _ _ _ _).trans
    (Fr.strict_eq_id (ContinuousMap.ext e.apply_symm_apply)))

/-- Every smooth manifold with a framing and a map to `L` is isomorphic to a framed manifold with
its own framing. -/
theorem exists_iso (Y : Lift n L) : ∃ (M : FramedManifold n) (g : C(M.support, L)),
    Nonempty ((⟨Sum.inr M, g, 1⟩ : Lift n L) ≅ Y) := by
  obtain ⟨M, e, h₁, h₂⟩ := exists_reframe Y.piece Y.framing
  refine ⟨M, Y.toBase.comp ⟨e.symm, e.symm.continuous⟩,
    ⟨isoOfHomeomorph e.symm (fun _ => rfl) ?_ ?_⟩⟩
  · exact (funext fun _ => (mul_one _).symm).subst (motive := HasDerivative _ _ _) h₂
  · refine (funext fun p => ?_).subst (motive := HasDerivative _ _ _) h₁
    exact (one_mul (Y.framing p)).symm.trans (congrArg (· * Y.framing p) inv_one.symm)

end Lift

/-- A framed manifold over the link as a smooth manifold with a framing and a map to the link. -/
def liftOf (M : LinkManifold d n) : Lift n (Link d n) := ⟨M.piece, M.toLink, 1⟩

/-- In the coordinates of the framings the matrices of a morphism are the ends of the paths. -/
theorem matrix_liftOf {M N : LinkManifold d n} (f : (liftOf M).fr ⟶ (liftOf N).fr)
    (p : M.piece.pts) : Fr.Hom.matrix f p = Fr.Hom.twist f (p, 1) := by
  change (1 : GLn n)⁻¹ * _ * (1 : GLn n) = _
  rw [inv_one, one_mul, mul_one]
  rfl

/-- A morphism is an embedding of smooth manifolds if its paths of matrices make it a framed
embedding. -/
theorem isTangentMap_iff {M N : LinkManifold d n} (f : (liftOf M).fr ⟶ (liftOf N).fr) :
    IsTangentMap M.piece N.piece (Lift.bundleMap (M := liftOf M) (N := liftOf N) f) ↔
      IsEmb1 M.piece N.piece (Fr.Hom.map f) (Fr.Hom.twist f) := by
  have h : (Fr.Hom.matrix f : M.piece.pts → GLn n) = fun p => Fr.Hom.twist f (p, 1) :=
    funext fun p => matrix_liftOf f p
  change IsOpenEmbedding _ ∧ HasDerivative M.piece N.piece (Fr.Hom.map f) (Fr.Hom.matrix f) ↔ _
  rw [h]
  exact ⟨fun h => ⟨h.1, Fr.Hom.twist_zero f, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A morphism over the link, as a map of spaces with a homotopy and paths of matrices. -/
def homOf {M N : LinkManifold d n} (f : M ⟶ N) : (liftOf M).fr ⟶ (liftOf N).fr :=
  (⟨((LinkManifold.Hom.emb f).map, LinkManifold.Hom.length f, LinkManifold.Hom.path f), f.2⟩,
    ⟨(LinkManifold.Hom.emb f).path, (LinkManifold.Hom.emb f).2.2.1⟩)

variable (d n) in
/-- The functor from framed manifolds over the link to smooth manifolds with a framing and a map to
the link. -/
def toLift : LinkObj d n ⥤ Lift.Obj n (Link d n) where
  obj M := liftOf M.over
  map {M N} f := ⟨homOf (M := M.over) (N := N.over) f,
    (isTangentMap_iff (homOf (M := M.over) (N := N.over) f)).2 f.1.1.2⟩

/-- The morphism over the link of an embedding with a homotopy and paths of matrices. -/
def ofLift {M N : LinkManifold d n} (f : liftOf M ⟶ liftOf N) : M ⟶ N :=
  ⟨(⟨(Fr.Hom.map f.1, Fr.Hom.twist f.1), (isTangentMap_iff f.1).1 f.2⟩, f.1.1.1.2), f.1.1.2⟩

/-- The functor is continuous on the spaces of morphisms. -/
theorem continuous_toLift (M N : LinkObj d n) : Continuous fun f : M ⟶ N => (toLift d n).map f := by
  have hf : Continuous fun f : M ⟶ N => f.1 := continuous_subtype_val
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
    (Continuous.subtype_mk ?_ _)) _
  · exact ((Emb1.continuous_map _ _).comp hf.fst).prodMk hf.snd
  · exact (Emb1.continuous_path _ _).comp hf.fst

/-- The morphism over the link depends continuously on the embedding with its homotopies. -/
theorem continuous_ofLift (M N : LinkManifold d n) :
    Continuous fun f : liftOf M ⟶ liftOf N => ofLift f := by
  have hf : Continuous fun f : liftOf M ⟶ liftOf N => f.1 := continuous_subtype_val
  have h₁ : Continuous fun f : liftOf M ⟶ liftOf N => f.1.1.1 := continuous_subtype_val.comp hf.fst
  exact Continuous.subtype_mk (((h₁.fst.prodMk
    (continuous_subtype_val.comp hf.snd)).subtype_mk _).prodMk h₁.snd) _

variable (d n) in
/-- The simplicial functor from framed manifolds over the link. -/
abbrev toLiftFunctor : EnrichedFunctor SSet.{0} (LinkObj d n) (Lift.Obj n (Link d n)) :=
  Objects.functor (toLift d n) continuous_toLift

/-- Every smooth manifold with a framing and a map to the link is isomorphic to a framed manifold
over the link. -/
theorem exists_iso_liftOf (Y : Lift n (Link d n)) :
    ∃ M : LinkManifold d n, Nonempty (liftOf M ≅ Y) :=
  let ⟨M, g, h⟩ := Y.exists_iso
  ⟨.of (Sum.inr M) g, h⟩

variable (d n) in
/-- **Framed manifolds over the link are the smooth manifolds with a framing and a map to the
link.** -/
theorem isEquivalence_toLift : IsEquivalence (mapOfEnriched (toLiftFunctor d n)) := by
  refine FurtherNotions.isEquivalence_mapOfEnriched _ (fun X Y => ?_) exists_iso_liftOf
  let a : TopCat.of (X.over ⟶ Y.over) ⟶ TopCat.of (liftOf X.over ⟶ liftOf Y.over) :=
    TopCat.ofHom ⟨fun f => (toLift d n).map f, continuous_toLift X Y⟩
  let b : TopCat.of (liftOf X.over ⟶ liftOf Y.over) ⟶ TopCat.of (X.over ⟶ Y.over) :=
    TopCat.ofHom ⟨fun f => ofLift f, continuous_ofLift X.over Y.over⟩
  have hab : TopCat.toSSet.map a ≫ TopCat.toSSet.map b = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact TopCat.toSSet.map_id _
  have hba : TopCat.toSSet.map b ≫ TopCat.toSSet.map a = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact TopCat.toSSet.map_id _
  exact ⟨TopCat.toSSet.map b, fst _ _, hab, rfl, hba.symm⟩

end Supplements.TangentLift

end
