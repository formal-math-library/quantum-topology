import Canon.DerivedGeometry.PrestackProductDefs
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.OneLabel.PointValue

/-!
# The spaces of representations over one label are tuples with a value

Over an operation whose output is one label of Hecke kind the spaces on which representations
live are the products of the tuples, the points of the de Rham stack of the curve, with `W`: the
map taking a point to its tuple and its value at the point of the tuple is a weak equivalence on
fibres, so quasi-coherent sheaves on the two agree.

## Main results

* `SatakeTheory.OneLabel.isWeakEquivalence_fibre_pointValue`: the fibres over maps to the tuples.
* `SatakeTheory.OneLabel.exists_isEquivalence_pointValue`: the equivalence of quasi-coherent
  sheaves on prestacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace SatakeTheory.OneLabel

/-- A weak equivalence on the fibres of left fibrations over `T` is one on those of their
composites with a map out of `T`. -/
theorem isWeakEquivalence_fibre_comp {P Q T B : SSet.{u}} {p : P ⟶ T} {q : Q ⟶ T} {r : T ⟶ B}
    (hp : SSet.leftFibrations p) (hq : SSet.leftFibrations q) {f : P ⟶ Q} (hf : f ≫ q = p)
    (hfib : ∀ m : T _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) m) q (SSet.const m) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    {p' : P ⟶ B} {q' : Q ⟶ B} (hp' : p' = p ≫ r) (hq' : q' = q ≫ r) (hf' : f ≫ q' = p')
    (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map p' (SSet.const (X := Δ[0]) s) q' (SSet.const s) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf'.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  subst hp' hq'
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hp hq f hf hfib
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const s
  let H : pullback (p ≫ r) c ⊗ Δ[1] ⟶ pullback (p ≫ r) c :=
    pullback.lift ((pullback.fst _ c ▷ Δ[1]) ≫ Φ) (fst _ _ ≫ pullback.snd _ c)
      (by simp only [Category.assoc, reassoc_of% hΦ, whiskerRight_fst_assoc, pullback.condition])
  let H' : pullback (q ≫ r) c ⊗ Δ[1] ⟶ pullback (q ≫ r) c :=
    pullback.lift ((pullback.fst _ c ▷ Δ[1]) ≫ Ψ) (fst _ _ ≫ pullback.snd _ c)
      (by simp only [Category.assoc, reassoc_of% hΨ, whiskerRight_fst_assoc, pullback.condition])
  let b : pullback (q ≫ r) c ⟶ pullback (p ≫ r) c :=
    pullback.map _ _ _ _ g (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, reassoc_of% hg]) (by simp)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ b
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk H ?_ ?_))
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk H' ?_ ?_)).symm
  all_goals refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  all_goals simp only [H, H', b, c, pullback.map, Category.assoc, Category.id_comp]
  · rw [pullback.lift_fst, SSet.ι₀_comp_assoc, hΦ₀, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc]
  · rw [pullback.lift_fst, SSet.ι₁_comp_assoc, hΦ₁, Category.comp_id]
  · rw [pullback.lift_fst, SSet.ι₀_comp_assoc, hΨ₀, Category.comp_id]
  · rw [pullback.lift_fst, SSet.ι₁_comp_assoc, hΨ₁, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **Values at the one point are weak equivalences on fibres** over any map to the tuples all
whose vertices have one point. -/
theorem isWeakEquivalence_fibre_pointValue [IsSeparated X.hom]
    {W : Over (operationTuples X).left} (hW : SSet.leftFibrations W.hom)
    {T P Q : SSet.{u + 1}} {t : T ⟶ (operationTuples X).left}
    (ht : ∀ m, HasOnePoint X (tupleAt X (t.app _ m))) {ν : T ⟶ (operationIncidence X).left}
    (hν : ν ≫ (operationIncidence X).hom = t) {p : P ⟶ T}
    {x : P ⟶ (mappingFibration (operationIncidence X) W).left}
    (hP : IsPullback x p (mappingFibration (operationIncidence X) W).hom t) {q : Q ⟶ T}
    {y : Q ⟶ W.left} (hQ : IsPullback y q W.hom t) {f : P ⟶ Q} (hf : f ≫ q = p)
    (hfy : f ≫ y = pullback.lift x (p ≫ ν) (by rw [Category.assoc, hν, hP.w]) ≫
      (mappingFibration.eval (operationIncidence X) W).left) (m : T _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) m) q (SSet.const m) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have hz : (operationIncidence X).hom.app _ (ν.app _ m) = t.app _ m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hν _) m
  have h := (IsPullback.of_hasPullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) m)).paste_horiz hP
  have h' := (IsPullback.of_hasPullback q (SSet.const (X := (Δ[0] : SSet.{u + 1})) m)).paste_horiz hQ
  rw [SSet.const_comp] at h h'
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso h'.isoPullback.hom) ?_
  have e : pullback.map p (SSet.const (X := Δ[0]) m) q (SSet.const m) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ h'.isoPullback.hom =
      h.isoPullback.hom ≫ evalFibre (W := W) hz := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [evalFibre, Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst,
      pullback.map, pullback.lift_fst_assoc]
    refine (congrArg (_ ≫ ·) hfy).trans ((Category.assoc _ _ _).symm.trans (Eq.trans
      (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)))
    · simp only [fibrePair, Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · simp only [fibrePair, Category.assoc, pullback.lift_snd]
      rw [pullback.condition_assoc, SSet.comp_const, SSet.const_comp, SSet.comp_const]
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_evalFibre_incidence hW (ht m) hz)

variable (X) in
/-- The tuples are a left fibration over operations and algebras. -/
theorem leftFibrations_lift_tuples : SSet.leftFibrations
    (lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)) := by
  rw [show lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X) =
    (operationTuples X).hom from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  exact (LanglandsSpectral.isDiscreteLeftFibration_operationTuples X).leftFibrations

variable (X) in
/-- A tuple over an operation whose output is one label of Hecke kind has one point. -/
theorem hasOnePoint_operationPoints {ρ : FactorisationOperation.{u + 1}}
    [Subsingleton (FactorisationOperation.colour ρ).Label]
    (hH : (FactorisationOperation.colour ρ).isHecke = true)
    (v : (LanglandsSpectral.operationPoints ((operationTuples X).hom ≫ fst _ _) ρ) _⦋0⦌) :
    HasOnePoint X (tupleAt X ((pullback.snd _ _ :
      LanglandsSpectral.operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶ _).app _ v)) := by
  let w := (pullback.snd _ _ :
    LanglandsSpectral.operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶ _).app _ v
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := (SSet.const (nerveEquiv.symm ρ) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve FactorisationOperation.{u + 1}))
      (g := (operationTuples X).hom ≫ fst _ _)) (op ⦋0⦌)) v)
  have h' := congrArg (fun c => (nerveEquiv c).1) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (LanglandsSpectral.tupleChains_π X) (op ⦋0⦌)) w)
  have e : (tupleAt X w).1.1 = ρ := h'.trans (h.symm.trans (Equiv.apply_symm_apply _ _))
  have hH' := (congrArg (fun r => (FactorisationOperation.colour r).isHecke) e).trans hH
  have : Subsingleton (FactorisationOperation.colour (tupleAt X w).1.1).Label := by
    rw [e]; infer_instance
  exact ⟨hH', fun i j => congrArg _ (Subsingleton.elim i j)⟩

variable (X) in
/-- **Over an operation whose output is one label of Hecke kind** the prestack of representations
maps to the product of the tuples with `W`, a point to its tuple and its value at the point of
the tuple, and pullback along this map is an equivalence of quasi-coherent sheaves. -/
theorem exists_isEquivalence_pointValue [CharZero k] [IsSeparated X.hom] (W : Prestack k)
    (ρ : FactorisationOperation.{u + 1}) [Subsingleton (FactorisationOperation.colour ρ).Label]
    (hH : (FactorisationOperation.colour ρ).isHecke = true) :
    ∃ φ : LanglandsSpectral.operationPrestack (representationPoints.toOperation X W)
          (representationPoints.toAlgebras X W)
          (LanglandsSpectral.leftFibrations_representationPoints X W) ρ ⟶
        Prestack.prod (LanglandsSpectral.operationPrestack ((operationTuples X).hom ≫ fst _ _)
          (operationTuples.toAlgebras X) (leftFibrations_lift_tuples X) ρ) W,
      Prestack.Hom.points φ ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ (representationPoints X W).hom ∧
      (∀ (z : _ ⟶ (operationIncidence X).left)
          (hz : z ≫ (operationIncidence X).hom = pullback.snd _ _ ≫ (representationPoints X W).hom),
        Prestack.Hom.points φ ≫ pullback.snd _ _ =
          pullback.lift (pullback.snd _ _) z hz.symm ≫
            (mappingFibration.eval (operationIncidence X)
              ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫
            pullback.fst _ _) ∧
        InfinityCat.IsEquivalence (InfinityCat.underlyingMap (Prestack.pullback φ)
          (Prestack.pullback_proj φ) : (Prestack.QCoh _ : SSet.{u + 1}) ⟶ Prestack.QCoh _) := by
  let ω : (operationTuples X).left ⟶ nerve FactorisationOperation.{u + 1} :=
    (operationTuples X).hom ≫ fst _ _
  let T := LanglandsSpectral.operationPoints ω ρ
  let t : T ⟶ (operationTuples X).left := pullback.snd _ _
  have ht := hasOnePoint_operationPoints X (ρ := ρ) hH
  obtain ⟨ν, hν⟩ := exists_incidence (X := X) t ht
  let W' := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj
  let Mf := mappingFibration (operationIncidence X) W'
  let P := LanglandsSpectral.operationPoints (representationPoints.toOperation X W) ρ
  let x : P ⟶ Mf.left := pullback.snd _ _
  let tup : P ⟶ T := pullback.lift (pullback.fst _ _) (x ≫ Mf.hom)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hPt : x ≫ Mf.hom = tup ≫ t := (pullback.lift_snd _ _ _).symm
  have hP : IsPullback x tup Mf.hom t := by
    refine IsPullback.of_bot ?_ hPt (IsPullback.of_hasPullback _ ω).flip
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback _ (representationPoints.toOperation X W)).flip
  let a : T ⟶ animatedAlgebras k :=
    LanglandsSpectral.operationPoints.base ω (operationTuples.toAlgebras X) ρ
  let y : pullback a W.proj ⟶ W'.left :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ t)
      (pullback.condition.symm.trans (Category.assoc _ _ _).symm)
  have hQ : IsPullback y (pullback.fst a W.proj) W'.hom t := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback W.proj _)
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback a W.proj).flip
  let v : P ⟶ W'.left :=
    pullback.lift x (tup ≫ ν) (by rw [Category.assoc, hν, ← hPt]) ≫
      (mappingFibration.eval (operationIncidence X) W').left
  have hv : v ≫ W'.hom = tup ≫ t := by
    rw [Category.assoc]
    erw [Over.w (mappingFibration.eval (operationIncidence X) W'), pullback.lift_snd_assoc,
      Category.assoc, hν]
  have hφ : tup ≫ a = (v ≫ pullback.fst _ _) ≫ W.proj := by
    rw [Category.assoc, pullback.condition]
    exact ((Category.assoc tup t (operationTuples.toAlgebras X)).symm.trans
      (congrArg (· ≫ operationTuples.toAlgebras X) hv.symm)).trans (Category.assoc _ _ _)
  let f : P ⟶ pullback a W.proj := pullback.lift tup (v ≫ pullback.fst _ _) hφ
  have hfa : f ≫ pullback.snd a W.proj ≫ W.proj =
      LanglandsSpectral.operationPoints.base (representationPoints.toOperation X W)
        (representationPoints.toAlgebras X W) ρ := by
    rw [pullback.lift_snd_assoc, ← hφ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hPt.symm).trans
      (Category.assoc _ _ _))
  have hfy : f ≫ y = v := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
      exact hv.symm
  let φ : LanglandsSpectral.operationPrestack _ _
        (LanglandsSpectral.leftFibrations_representationPoints X W) ρ ⟶
      Prestack.prod (LanglandsSpectral.operationPrestack _ _ (leftFibrations_lift_tuples X) ρ) W :=
    ObjectProperty.homMk (Over.homMk f hfa)
  have hA : SSet.Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hT := (LanglandsSpectral.isDiscreteLeftFibration_operationTuples X).leftFibrations
  have := SSet.leftFibrations.innerFibration hT
  have : SSet.Quasicategory (operationTuples X).left :=
    SSet.quasicategory_of_innerFibration (operationTuples X).hom
  have hW' : SSet.leftFibrations W'.hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) W.obj.hom
      (operationTuples.toAlgebras X) W.property
  refine ⟨φ, (pullback.lift_fst_assoc _ _ _ _).trans hPt.symm, fun z hz => ?_,
    Prestack.isEquivalence_underlying_pullback_of_fibrewise φ fun A => ?_⟩
  · obtain rfl : z = tup ≫ ν := incidence_ext (by rw [Category.assoc, hν, hz]; exact hPt)
      fun m => by rw [hz.trans hPt]; exact ht _
    exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _)
  have hp : SSet.leftFibrations tup :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hP
      (mappingFibration.leftFibrations_hom hW')
  have hq : SSet.leftFibrations (pullback.fst a W.proj) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hQ hW'
  exact isWeakEquivalence_fibre_comp hp hq (r := a) (pullback.lift_fst _ _ _)
    (isWeakEquivalence_fibre_pointValue hW' ht hν hP hQ (pullback.lift_fst _ _ _) hfy)
    (hfa.symm.trans ((congrArg (f ≫ ·) pullback.condition.symm).trans
      (pullback.lift_fst_assoc _ _ _ _))) pullback.condition.symm hfa A

end SatakeTheory.OneLabel

end
