/-
Two forms of the Γ-space of the infinite loop space of a Madsen–Tillmann spectrum.
-/
import Canon.AlgebraicTopology.Bordism.GMTW.Extended
import Canon.Lemmas.Checks.CobordismProgram.StageColimit

/-!
# The infinite loop space of a Madsen–Tillmann spectrum as a Γ-space

The Γ-space of the infinite loop space of a Madsen–Tillmann spectrum is given by spaces, with the
new loop coordinate last, and that of any spectrum by simplicial sets, with the new coordinate
first.  Reversing the coordinates of the cubes carries the second to the first.

* `SharedLemmasB.thomSpectrum`: the Thom spaces as a sequential spectrum.
* `SharedLemmasB.exists_infiniteLoopGamma_hom`: the comparison of the two Γ-spaces.
-/

open CategoryTheory Limits HigherCat GMTW Topology
open CobordismProgram (smashFiniteSet loopStage loopStageSucc loopSystem)
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace SharedLemmasB

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The Thom spaces from the dimension `d` on, as a sequential spectrum. -/
def thomSpectrum : SequentialSpectrum.{0} where
  space q := thomLevel θ (d + q)
  base q := infinity θ (d + q)
  structMap q := ⟨fun p => structureMap θ (d + q) (p.2, p.1),
    (continuous_structureMap θ (d + q)).comp continuous_swap⟩
  structMap_zero _ t := structureMap_end θ _ t (.inl rfl)
  structMap_one _ t := structureMap_end θ _ t (.inr rfl)
  structMap_base _ s := structureMap_infinity θ _ s

/-- The wedges of copies of the two forms are the same spaces. -/
def copiesHomeo (k q : ℕ) :
    ((smashFiniteSet (thomSpectrum θ)).obj k).space q ≃ₜ Copies θ k (d + q) where
  toFun := Quot.map Prod.swap fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  invFun := Quot.map Prod.swap fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)

/-- The homeomorphism of the wedges is that of the structure maps. -/
theorem copiesHomeo_structMap (k q : ℕ) (s : I)
    (t : ((smashFiniteSet (thomSpectrum θ)).obj k).space q) :
    copiesHomeo θ k (q + 1) (((smashFiniteSet (thomSpectrum θ)).obj k).structMap q (s, t)) =
      copiesStructureMap θ k (d + q) (copiesHomeo θ k q t, s) := by
  induction t using Quot.ind with
  | mk p => rfl

/-- The cube with its coordinates in the reversed order. -/
def revCube (q : ℕ) : C(Fin q → I, Fin q → I) :=
  ⟨fun p => p ∘ Fin.rev, by fun_prop⟩

/-- The homeomorphism of the loop spaces that reverses the coordinates of the cube. -/
def loopsHomeo (k q : ℕ) :
    loopStage ((smashFiniteSet (thomSpectrum θ)).obj k) q ≃ₜ copiesLoops θ k q where
  toFun f := ⟨(⟨copiesHomeo θ k q, (copiesHomeo θ k q).continuous⟩ : C(_, _)).comp
      (f.1.comp (revCube q)), by
    rintro p ⟨i, hi⟩
    exact congrArg (copiesHomeo θ k q) (f.2 (p ∘ Fin.rev) ⟨i.rev, by simpa using hi⟩)⟩
  invFun f := ⟨(⟨(copiesHomeo θ k q).symm, (copiesHomeo θ k q).symm.continuous⟩ : C(_, _)).comp
      (f.1.comp (revCube q)), by
    rintro p ⟨i, hi⟩
    exact congrArg (copiesHomeo θ k q).symm (f.2 (p ∘ Fin.rev) ⟨i.rev, by simpa using hi⟩)⟩
  left_inv f := GenLoop.ext _ _ fun p => by
    refine ((copiesHomeo θ k q).symm_apply_apply _).trans (congrArg f.1 (funext fun i => ?_))
    exact congrArg p (Fin.rev_rev i)
  right_inv f := GenLoop.ext _ _ fun p => by
    refine ((copiesHomeo θ k q).apply_symm_apply _).trans (congrArg f.1 (funext fun i => ?_))
    exact congrArg p (Fin.rev_rev i)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_postcomp
      (⟨copiesHomeo θ k q, (copiesHomeo θ k q).continuous⟩ : C(_, _))).comp
        ((ContinuousMap.continuous_precomp (revCube q)).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_postcomp
      (⟨(copiesHomeo θ k q).symm, (copiesHomeo θ k q).symm.continuous⟩ : C(_, _))).comp
        ((ContinuousMap.continuous_precomp (revCube q)).comp continuous_subtype_val)

/-- The reversal carries the suspension of loops to the one with the new coordinate last. -/
theorem loopsHomeo_succ (k q : ℕ) (f : loopStage ((smashFiniteSet (thomSpectrum θ)).obj k) q) :
    loopsHomeo θ k (q + 1) (loopStageSucc _ q f) = copiesLoopsSucc θ k q (loopsHomeo θ k q f) := by
  refine GenLoop.ext _ _ fun p => ?_
  change copiesHomeo θ k (q + 1) (((smashFiniteSet (thomSpectrum θ)).obj k).structMap q
    (p (Fin.rev 0), f.1 fun i => p (Fin.rev i.succ))) = _
  rw [copiesHomeo_structMap]
  have h1 : p (Fin.rev 0) = p (Fin.last q) := congrArg p (Fin.rev_zero q)
  have h2 : (fun i : Fin q => p (Fin.rev i.succ)) = Fin.init p ∘ Fin.rev :=
    funext fun i => congrArg p (Fin.rev_succ i)
  rw [h1, h2]
  rfl

/-- The homeomorphisms commute with the action of the maps of finite pointed sets. -/
theorem loopsHomeo_map {k l : SegalGamma} (α : k ⟶ l) (q : ℕ)
    (f : loopStage ((smashFiniteSet (thomSpectrum θ)).obj k) q) :
    loopsHomeo θ l q (CobordismProgram.loopStageMap ((smashFiniteSet (thomSpectrum θ)).map α) q f) =
      copiesLoopsMap θ α.hom.toFun α.hom.map_point q (loopsHomeo θ k q f) := by
  refine GenLoop.ext _ _ fun p => ?_
  change copiesHomeo θ l q (SequentialSpectrum.Hom.app ((smashFiniteSet (thomSpectrum θ)).map α) q
    (f.1 (p ∘ Fin.rev))) = copiesMap θ α.hom.toFun α.hom.map_point (d + q)
      (copiesHomeo θ k q (f.1 (p ∘ Fin.rev)))
  generalize f.1 (p ∘ Fin.rev) = t
  induction t using Quot.ind with
  | mk q => rfl

/-- The reversal of the coordinates as a map of spaces. -/
def loopsMap (k : SegalGamma) (q : ℕ) :
    loopStage ((smashFiniteSet (thomSpectrum θ)).obj k) q ⟶ TopCat.of (copiesLoops θ k q) :=
  TopCat.ofHom ⟨loopsHomeo θ k q, (loopsHomeo θ k q).continuous⟩

/-- The reversal of the coordinates is an isomorphism. -/
theorem isIso_loopsMap (k : SegalGamma) (q : ℕ) : IsIso (loopsMap θ k q) :=
  (TopCat.isoOfHomeo (X := loopStage ((smashFiniteSet (thomSpectrum θ)).obj k) q)
    (Y := TopCat.of (copiesLoops θ k q)) (loopsHomeo θ k q)).isIso_hom

/-- The comparison of the two sequences of loop spaces. -/
def stageTrans (k : SegalGamma) : loopSystem ((smashFiniteSet (thomSpectrum θ)).obj k) ⟶
    copiesStages θ k ⋙ TopCat.toSSet :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (loopsMap θ k q)) fun q => by
    have h1 : (loopSystem ((smashFiniteSet (thomSpectrum θ)).obj k)).map (homOfLE q.le_succ) =
        TopCat.toSSet.map (loopStageSucc _ q) := Functor.ofSequence_map_homOfLE_succ _ _
    have h2 : (copiesStages θ k).map (homOfLE q.le_succ) =
        TopCat.ofHom (copiesLoopsSucc θ k q) := Functor.ofSequence_map_homOfLE_succ _ _
    rw [Functor.comp_map, h1, h2]
    refine (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_comp _ _))
    exact ConcreteCategory.hom_ext _ _ fun f => loopsHomeo_succ θ k q f

/-- The comparison of the two sequences of loop spaces is an isomorphism. -/
theorem isIso_stageTrans (k : SegalGamma) : IsIso (stageTrans θ k) := by
  have : ∀ q, IsIso ((stageTrans θ k).app q) := fun q =>
    have := isIso_loopsMap θ k q
    (inferInstance : IsIso (TopCat.toSSet.map (loopsMap θ k q)))
  exact NatIso.isIso_of_isIso_app _

/-- **The two Γ-spaces of the infinite loop space of a Madsen–Tillmann spectrum agree.**  The
reversal of the coordinates gives a map of Γ-spaces, from the one made of simplicial sets to the
singular sets of the one made of spaces, and it is an isomorphism when the suspensions of loops are
closed embeddings of T1 spaces. -/
theorem exists_infiniteLoopGamma_hom :
    ∃ φ : CobordismProgram.infiniteLoopGamma (thomSpectrum θ) ⟶
        GMTW.infiniteLoopGamma θ ⋙ TopCat.toSSet,
      (∀ (k : SegalGamma) (q : ℕ),
        colimit.ι (loopSystem ((smashFiniteSet (thomSpectrum θ)).obj k)) q ≫ φ.app k =
          TopCat.toSSet.map (loopsMap θ k q ≫ colimit.ι (copiesStages θ k) q)) ∧
      ((∀ k q : ℕ, T1Space (copiesLoops θ k q) ∧ IsClosedEmbedding (copiesLoopsSucc θ k q)) →
        IsIso φ) := by
  let φ : ∀ k : SegalGamma, (CobordismProgram.infiniteLoopGamma (thomSpectrum θ)).obj k ⟶
      (GMTW.infiniteLoopGamma θ ⋙ TopCat.toSSet).obj k := fun k =>
    colimMap (stageTrans θ k) ≫ colimit.post (copiesStages θ k) TopCat.toSSet
  have hφ : ∀ (k : SegalGamma) (q : ℕ),
      colimit.ι (loopSystem ((smashFiniteSet (thomSpectrum θ)).obj k)) q ≫ φ k =
        TopCat.toSSet.map (loopsMap θ k q ≫ colimit.ι (copiesStages θ k) q) := fun k q =>
    (ι_colimMap_assoc (stageTrans θ k) q _).trans ((congrArg ((stageTrans θ k).app q ≫ ·)
      (colimit.ι_post (copiesStages θ k) TopCat.toSSet q)).trans (TopCat.toSSet.map_comp _ _).symm)
  refine ⟨⟨φ, fun k l α => colimit.hom_ext fun q => ?_⟩, hφ, fun h => ?_⟩
  · have h1 : colimit.ι (loopSystem ((smashFiniteSet (thomSpectrum θ)).obj k)) q ≫
        (CobordismProgram.infiniteLoopGamma (thomSpectrum θ)).map α =
          TopCat.toSSet.map (CobordismProgram.loopStageMap ((smashFiniteSet (thomSpectrum θ)).map α)
            q) ≫ colimit.ι (loopSystem ((smashFiniteSet (thomSpectrum θ)).obj l)) q :=
      ι_colimMap _ _
    have h2 : colimit.ι (copiesStages θ k) q ≫ (GMTW.infiniteLoopGamma θ).map α =
        TopCat.ofHom (copiesLoopsMap θ α.hom.toFun α.hom.map_point q) ≫
          colimit.ι (copiesStages θ l) q :=
      ι_colimMap _ _
    have h3 : CobordismProgram.loopStageMap ((smashFiniteSet (thomSpectrum θ)).map α) q ≫
        loopsMap θ l q = loopsMap θ k q ≫
          TopCat.ofHom (copiesLoopsMap θ α.hom.toFun α.hom.map_point q) :=
      ConcreteCategory.hom_ext _ _ fun f => loopsHomeo_map θ α q f
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ l) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (TopCat.toSSet.map _ ≫ ·) (hφ l q)).trans ?_)))
    refine Eq.trans ?_ ((congrArg (· ≫ TopCat.toSSet.map ((GMTW.infiniteLoopGamma θ).map α))
      (hφ k q)).symm.trans (Category.assoc _ _ _))
    refine (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimit.ι (copiesStages θ l) q)
      h3).trans ((Category.assoc _ _ _).trans ((congrArg (loopsMap θ k q ≫ ·)
        h2.symm).trans (Category.assoc _ _ _).symm)))
  · have : ∀ k : SegalGamma, IsIso (φ k) := fun k => by
      have : ∀ q, T1Space ((copiesStages θ k).obj q) := fun q => (h k q).1
      have hp := Checks.InfiniteLoopSpace.preservesColimit_toSSet (copiesStages θ k) fun q => by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (h k q).2
      have := isIso_stageTrans θ k
      have h1 : IsIso (colim.map (stageTrans θ k)) := inferInstance
      have h2 : IsIso (colimit.post (copiesStages θ k) TopCat.toSSet) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
    exact NatIso.isIso_of_isIso_app _

end SharedLemmasB
