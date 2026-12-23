import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SystemActions

/-!
# The action of a colour supported at a point on sheaves on local systems

Let `x` be a tuple of points of a curve, and let `C` be the colour of the sheaf that comes from the
structure sheaf of the point `x`.  The action of `C` on sheaves on local systems, with further
points or not, is left adjoint to restriction to `x` and fully faithful.  So an arrow that restricts
to an isomorphism at `x` is couniversal for the action, also after further labels are added.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_adjunction_colourAction`: the action is fully faithful.
* `SatakeTheory.CoarseFunctor.exists_isCouniversalAction_spectralFamily`: couniversal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Q : NewLabels.{u + 1} 0} {x : point k ⟶ tuplesDeRham X (Labels.{u} Q.card)}
  (hx : IsUniversallyLeftAdjointable x) (hx' : leftFibrations x.hom.left)
  {N : (QCoh (tuplesDeRham X (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌}
  {v : 𝟙_ (ColoursQCoh hm (point k)) ⟶
    (pullbackColourMap hm x).obj ((hoToColours hm _).obj (hoObj N))}
  (hv : (pullbackColourMap hm x).IsUniversalArrowTo v)
  {O : (QCoh (spreadPrestack X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = pullbackClass (spreadProj X W _) (sheafClass N))

include hx hx' hv hO

/-- **A colour supported at a point acts by a fully faithful functor**, left adjoint to restriction
to this point. -/
theorem exists_adjunction_colourAction {s t : ℕ}
    {f : (⟨colour.obj Q, s⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject t}
    {e : Fin (Q.card + 1) → Fin t} (he : HeckeActionOperad.Hom.act f (0 : Fin 1) = some e)
    (hfe : Function.Bijective (Sum.elim (moduleLabelMap (PlainOperator.toHecke.map f))
      fun i : Labels.{u} Q.card => (ULift.up (e i.down) : ULift.{u} (Fin t))))
    {a : modulesOver (plainProj (spectralFamily.proj X W)) s ⟶ modulesOver _ t}
    (ha : IsColourAction (plainProj (spectralFamily.proj X W))
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W) ((fromSpreadSheaves X W Q.card).app _ O)
        f a) :
    ∃ (i : localSystemsWithTuples X W (ULift.{u} (Fin s)) ⟶
        localSystemsWithTuples X W (ULift.{u} (Fin t))) (L : _ ⥤ _)
      (adj : L ⊣ pullbackColourMap hm i), IsIso adj.unit ∧
      i ≫ tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f)) = 𝟙 _ ∧
      i ≫ tupleChange X W (fun i : Labels.{u} Q.card => (ULift.up (e i.down) :
        ULift.{u} (Fin t))) ≫ Prestack.prod.snd (localSystems X W) (tuplesDeRham X _) =
          toPoint _ ≫ x ∧
      Nonempty (mapHo a ⋙ moduleColours X W hm t ≅ moduleColours X W hm s ⋙ L) := by
  let w := tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f))
  let r := tupleChange X W (fun i : Labels.{u} Q.card => (ULift.up (e i.down) :
    ULift.{u} (Fin t))) ≫ Prestack.prod.snd (localSystems X W) (tuplesDeRham X _)
  have hZ : IsIso (prod.lift w r) := isIso_lift_tupleChange X W hfe
  obtain ⟨i, adj, hadj, hi, hi'⟩ := exists_adjunction_point hZ hx hx' hv
  obtain ⟨j⟩ := nonempty_colourAction_iso (hm := hm) he ha
  have hr : restrictToPoints X W e ≫ spreadProj X W _ = r :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Tori.restrictToTuple_comp_spreadProj X W _))
  obtain ⟨l⟩ := sheafClass_eq_iff.1 (show sheafClass ((underlyingPullback
      (restrictToPoints X W e)).app _ O) = sheafClass ((underlyingPullback r).app _ N) by
    rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hO, ← hr]
    exact pullbackClass_pullbackClass _ _ _)
  exact ⟨_, _, adj, hadj, hi, hi', ⟨j ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
    ((tensoringRight _).mapIso ((hoToColours hm _).mapIso l ≪≫
      (Tori.hoToColoursSquare hm r).app (hoObj N))))⟩⟩

/-- **The action of a colour supported at a point** on modules without labels has couniversal arrows
to the pullbacks of these modules, also after further labels are added. -/
theorem exists_isCouniversalAction_spectralFamily
    {b u' : modulesOver (plainProj (spectralFamily.proj X W)) 0 ⟶ modulesOver _ (Q.card + 1)}
    (hb : IsColourAction (plainProj (spectralFamily.proj X W))
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W) ((fromSpreadSheaves X W Q.card).app _ O)
        (HeckeActionOperad.heckeMap Q.card) b)
    (hu' : Carries (plainProj (spectralFamily.proj X W))
      (LabelledOperator.toRelabel.app (alone.obj Q)) (𝟙 _) u')
    (F : Truncated.HomotopyCategory ((truncation 2).obj
      (modulesOver (plainProj (spectralFamily.proj X W)) 0)))
    [InnerFibration (plainProj (spectralFamily.proj X W))] :
    ∃ ε : (mapHo b).obj F ⟶ (mapHo u').obj F, IsCouniversalAction
      (plainProj (spectralFamily.proj X W)) (pullback.fst _ _ ≫ spectralFamily.keepColours X W)
        ((fromSpreadSheaves X W Q.card).app _ O) ε := by
  have hb' : Function.Bijective (Sum.elim (moduleLabelMap (PlainOperator.toHecke.map
      (show (⟨colour.obj Q, 0⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject (Q.card + 1)
        from HeckeActionOperad.heckeMap Q.card))) fun i : Labels.{u} Q.card =>
          (ULift.up (id i.down) : ULift.{u} (Fin (Q.card + 1)))) := by
    refine ⟨?_, fun i => ⟨.inr ⟨i.down⟩, rfl⟩⟩
    rintro (i | i) (j | j) h
    · exact i.down.elim0
    · exact i.down.elim0
    · exact j.down.elim0
    · exact congrArg Sum.inr (ULift.ext _ _ (congrArg ULift.down h))
  have hJ (J : NewLabels.{u + 1} 0) : Function.Bijective (Sum.elim (moduleLabelMap
      (PlainOperator.toHecke.map (actBeside.app (J, Q)))) fun i : Labels.{u} Q.card =>
        (ULift.up (HeckeActionOperad.rightLabel J.card Q.card i.down) :
          ULift.{u} (Fin (J.card + Q.card + 1 + 1)))) := by
    have h := Equiv.ulift.{u}.symm.bijective.comp ((unionLabels J.card Q.card).bijective.comp
      (Equiv.sumCongr Equiv.ulift.{u} Equiv.ulift.{u}).bijective)
    refine (congrArg Function.Bijective (funext fun i => ?_)).mp h
    rcases i with i | i <;> rfl
  obtain ⟨i₀, L₀, adj₀, h₀, hi₀, hi₀', ⟨t₀⟩⟩ := exists_adjunction_colourAction (hm := hm) hx hx' hv
    hO (f := HeckeActionOperad.heckeMap Q.card) (e := id) rfl hb' hb
  obtain ⟨s₀⟩ := nonempty_labels_iso (hm := hm) hu'
  obtain ⟨d, -⟩ := exists_colourPullback_id ((congrArg (i₀ ≫ tupleChange X W ·)
    (funext fun i : ULift.{u} (Fin 0) => i.down.elim0)).trans hi₀)
  obtain ⟨ε, hε⟩ := exists_isIso_map adj₀ t₀ s₀ d F
  refine ⟨ε, fun J p a ψ hp hψ ha α V => ?_⟩
  obtain ⟨i, L, adj, h, hi, hi', ⟨t⟩⟩ := exists_adjunction_colourAction (hm := hm) hx hx' hv hO
    (s := J.card + 1) (t := J.card + Q.card + 1 + 1) (f := actBeside.app (J, Q))
      (e := HeckeActionOperad.rightLabel J.card Q.card) rfl (hJ J) ha
  obtain ⟨z⟩ := nonempty_labels_iso (hm := hm) hψ
  let p₀ := tupleChange X W fun i : ULift.{u} (Fin 0) =>
    (i.down.elim0 : ULift.{u} (Fin (J.card + 1)))
  have w : i ≫ tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map
      ((addInFront Q).app J))) = p₀ ≫ i₀ := by
    have h₀' : p₀ ≫ toPoint _ = toPoint _ :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w p₀.hom))
    have hf {κ μ : Type u} {φ : κ → μ} {j : localSystemsWithTuples X W κ ⟶ _}
        (h : j ≫ tupleChange X W φ = 𝟙 _) : j ≫ forgetTuple X W μ = forgetTuple X W κ := by
      rw [← tupleChange_forgetTuple X W φ, ← Category.assoc, h, Category.id_comp]
    refine Prestack.prod.hom_ext (W := localSystems X W) (D := tuplesDeRham X _) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (tupleChange_forgetTuple X W _)).trans
        ((hf hi).trans ((Category.assoc _ _ _).trans ((congrArg (p₀ ≫ ·) (hf hi₀)).trans
          (tupleChange_forgetTuple X W _))).symm))
    · have e := (congrArg (fun φ => i₀ ≫ φ ≫ Prestack.prod.snd (localSystems X W)
        (tuplesDeRham X _)) (tupleChange_id X W (ι := Labels.{u} Q.card))).symm.trans hi₀'
      exact (Category.assoc _ _ _).trans (hi'.trans ((Category.assoc _ _ _).trans
        ((congrArg (p₀ ≫ ·) ((congrArg (i₀ ≫ ·) (Category.id_comp _)).symm.trans e)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) h₀')))).symm)
  obtain ⟨c, -⟩ := exists_colourPullback_square w
  have h' : IsIso ((pullbackColourMap hm p₀).map ((pullbackColourMap hm i₀).map
    ((moduleColours X W hm (Q.card + 1)).map ε))) := inferInstance
  exact bijective_map_comp_of_isIso adj α t ((NatIso.isIso_map_iff (Functor.isoWhiskerRight z
    (pullbackColourMap hm i) ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c) ε).2 h') V

end SatakeTheory.CoarseFunctor
