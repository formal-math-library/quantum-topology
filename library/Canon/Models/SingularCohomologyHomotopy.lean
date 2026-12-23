import Canon.Models.SingularCohomologySequence
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Singular cohomology of pairs is homotopy invariant

A homotopy between maps of pairs is a map out of a cylinder, so it is enough to compare the two
ends of the cylinder. Both are sections of the projection, and the projection induces an
isomorphism in cohomology. For a single space the projection is a homotopy equivalence on chains;
the case of a pair is deduced from this with the five lemma.

## Main result

* `SingularCohomology.homotopy`: two homotopic maps of pairs agree in cohomology.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open Simplicial Opposite TopPair
open SingularExcision MonoidalCategory SemiCartesianMonoidalCategory

namespace SingularCohomology

section Space

variable (T : TopCat.{u})

/-- The homotopy contracting a cylinder onto its starting face, by scaling the interval
coordinate linearly. -/
def cylinderHomotopy :
    TopCat.Homotopy (fst T TopCat.I ≫ TopCat.ι₀) (𝟙 (T ⊗ TopCat.I)) where
  toFun p := ((p.2.1, TopCat.I.homeomorph.symm (p.1 * TopCat.I.homeomorph p.2.2)) : T × TopCat.I)
  continuous_toFun :=
    (continuous_fst.comp continuous_snd).prodMk
      (TopCat.I.homeomorph.symm.continuous.comp
        (continuous_fst.mul
          (TopCat.I.homeomorph.continuous.comp continuous_snd.snd)))
  map_zero_left p := by
    refine Prod.ext rfl ?_
    have hz := TopCat.I.homeomorph_zero.{u}
    have hm := (zero_mul (TopCat.I.homeomorph p.2)).trans hz.symm
    have hs := (congrArg (fun t ↦ TopCat.I.homeomorph.symm t) hm).trans
      (TopCat.I.homeomorph.symm_apply_apply _)
    exact hs
  map_one_left p := by
    refine Prod.ext rfl ?_
    have hm := one_mul (TopCat.I.homeomorph p.2)
    have hs := (congrArg (fun t ↦ TopCat.I.homeomorph.symm t) hm).trans
      (TopCat.I.homeomorph.symm_apply_apply _)
    exact hs

variable (A : Type u) [CommRing A]

/-- On singular chains, projecting the cylinder to its base space is a homotopy equivalence, with
the starting face as inverse. -/
def cylinderHomotopyEquiv :
    HomotopyEquiv
      ((TopCat.singularChainComplex A).obj (T ⊗ TopCat.I))
      ((TopCat.singularChainComplex A).obj T) where
  hom :=
    (TopCat.singularChainComplex A).map (fst T TopCat.I)
  inv :=
    (TopCat.singularChainComplex A).map TopCat.ι₀
  homotopyHomInvId :=
    (Homotopy.ofEq
      (Functor.map_comp _ _ _).symm).trans
        (((cylinderHomotopy T).singularChainComplexFunctorObjMap
          (ModuleCat.of A A)).trans
            (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
  homotopyInvHomId :=
    Homotopy.ofEq (by rw [← Functor.map_comp, TopCat.ι₀_fst, CategoryTheory.Functor.map_id])

end Space

section Pair

/-- The product of a pair of spaces with the interval. -/
def cyl (W : TopPair.{u}) :
    TopPair.{u} :=
  TopPair.of
    (W.map ▷ TopCat.I)
    (W.isEmbedding_map.prodMap Topology.IsEmbedding.id)

variable (W : TopPair.{u})

/-- The inclusion of a pair as the starting face of its cylinder. -/
def cylι₀ : W ⟶ cyl W :=
  TopPair.ofHom TopCat.ι₀ TopCat.ι₀ (TopCat.ι₀_comp W.map)

/-- The inclusion of a pair as the final face of its cylinder. -/
def cylι₁ : W ⟶ cyl W :=
  TopPair.ofHom TopCat.ι₁ TopCat.ι₁ (TopCat.ι₁_comp W.map)

/-- The map from the cylinder on a pair back to the pair, forgetting the interval. -/
def cylPr : cyl W ⟶ W :=
  TopPair.ofHom (fst _ _) (fst _ _)
    (CartesianMonoidalCategory.whiskerRight_fst W.map _).symm

/-- Including a pair as either face of its cylinder and then projecting is the identity. -/
theorem cyl_sections : cylι₀ W ≫ cylPr W = 𝟙 W ∧ cylι₁ W ≫ cylPr W = 𝟙 W :=
  ⟨MorphismProperty.Arrow.Hom.ext (TopCat.ι₀_fst _) (TopCat.ι₀_fst _),
    MorphismProperty.Arrow.Hom.ext (TopCat.ι₁_fst _) (TopCat.ι₁_fst _)⟩

variable {W}
variable {Z : TopPair.{u}} {a b : W ⟶ Z} (G : TopPair.Homotopy a b)

/-- The map from the cylinder that a homotopy of maps of pairs amounts to. -/
def cylDesc : cyl W ⟶ Z :=
  TopPair.ofHom G.fst.h G.snd.h G.w.symm

/-- On the two faces of the cylinder, the map given by a homotopy is the first and the second of
the homotopic maps. -/
theorem cylDesc_ends :
    cylι₀ W ≫ cylDesc G = a ∧ cylι₁ W ≫ cylDesc G = b :=
  ⟨MorphismProperty.Arrow.Hom.ext G.snd.ι₀_h G.fst.ι₀_h,
    MorphismProperty.Arrow.Hom.ext G.snd.ι₁_h G.fst.ι₁_h⟩

variable (A : Type u) [CommRing A]
variable {D : Type*} [Category D] [Abelian D] (L : ModuleCat.{u} A ⥤ D) [L.Additive]

/-- For one space, the chain map of the cylinder projection is a quasi-isomorphism, and it
remains one when an additive functor is applied. -/
theorem quasiIso_map_chainFunctor_incl_fst
    (T : TopCat.{u}) :
    QuasiIso
      ((L.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((chainFunctor A).map (incl.map (fst T TopCat.I)))) := by
  have hq : QuasiIso ((L.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((TopCat.singularChainComplex A).map (fst T TopCat.I))) :=
    inferInstanceAs
      (QuasiIso (L.mapHomotopyEquiv (cylinderHomotopyEquiv T A)).hom)
  -- Without a subspace, relative chains are just the absolute ones.
  have hconj : (chainFunctor A).map (incl.map (fst T TopCat.I)) =
      (absIso A _).inv ≫
        (TopCat.singularChainComplex A).map (fst T TopCat.I) ≫ (absIso A _).hom := by
    refine (Iso.eq_inv_comp _).mpr ?_
    rw [absIso_hom_naturality]
  rw [hconj]
  simp only [Functor.map_comp]
  infer_instance

/-- Additive functors keep the chain sequence of a pair short exact: it splits in each degree,
because relative chains are projective. -/
theorem pairSeq_map_shortExact
    (W : TopPair.{u}) :
    ((pairSeq A W).map
      (L.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have hp : Projective ((pairSeq A W).map
      (HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.down ℕ) i)).X₃ :=
    projective_chainFunctor_obj_X A W i
  have hi := (pairSeq_shortExact A W).map_of_exact
    (HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.down ℕ) i)
  exact (hi.splittingOfProjective.map L).shortExact

/-- For a pair, the cylinder projection gives a quasi-isomorphism of relative chains, also after
an additive functor is applied. -/
theorem quasiIso_map_chainFunctor_cylPr
    (W : TopPair.{u}) :
    QuasiIso
      ((L.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((chainFunctor A).map (cylPr W))) := by
  have h₂ := quasiIso_map_chainFunctor_incl_fst A L W.fst
  have h₁ := quasiIso_map_chainFunctor_incl_fst A L W.snd
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((L.mapHomologicalComplex (ComplexShape.down ℕ)).mapShortComplex.map
      (pairSeqMap A (cylPr W)))
    (pairSeq_map_shortExact A L (cyl W))
    (pairSeq_map_shortExact A L W) h₁ h₂

variable (N : ModuleCat.{u} A)

/-- In cohomology, the cylinder projection of a pair becomes invertible. -/
theorem isIso_cohomology_map_cylPr
    (n : ℤ) (W : TopPair.{u}) :
    IsIso
      ((cohomology A N n).map (cylPr W).op) := by
  rcases n with i | i
  · have hc := quasiIso_map_chainFunctor_cylPr A
      ((linearYoneda A (ModuleCat.{u} A)).obj N).rightOp W
    have hd : QuasiIso ((cochainFunctor A N).map (cylPr W).op) :=
      quasiIso_map_op ((linearYoneda A (ModuleCat.{u} A)).obj N) _ hc
    exact inferInstanceAs (IsIso
      ((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        (HomologicalComplex.homologyMap
          ((cochainFunctor A N).map (cylPr W).op) i)))
  · -- Below degree zero there is only the trivial group.
    exact inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))

/-- Singular cohomology does not distinguish homotopic maps of pairs. -/
theorem homotopy
    (n : ℤ) {W Z : TopPair.{u}} {f g : W ⟶ Z}
    (hfg : TopPair.Homotopic f g) :
    (cohomology A N n).map f.op =
      (cohomology A N n).map g.op := by
  obtain ⟨K⟩ := hfg
  have hpr := isIso_cohomology_map_cylPr A N n W
  -- Both faces are sections of an isomorphism, so they induce the same map.
  have hends : (cohomology A N n).map (cylι₀ W).op =
      (cohomology A N n).map (cylι₁ W).op := by
    refine (cancel_epi ((cohomology A N n).map (cylPr W).op)).mp ?_
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      (cyl_sections W).1, (cyl_sections W).2]
  calc
    (cohomology A N n).map f.op
      = (cohomology A N n).map (cylDesc K).op ≫ (cohomology A N n).map (cylι₀ W).op := by
        rw [← Functor.map_comp, ← op_comp, (cylDesc_ends K).1]
    _ = (cohomology A N n).map (cylDesc K).op ≫ (cohomology A N n).map (cylι₁ W).op := by
        rw [hends]
    _ = (cohomology A N n).map g.op := by
        rw [← Functor.map_comp, ← op_comp, (cylDesc_ends K).2]

end Pair

end SingularCohomology
