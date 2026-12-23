import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctSpread

/-!
# The spread prestack over families of distinct points

Over a family of tuples of distinct points `W_{X^ι}` is the product of the power of `W` with the
base of the family.  So for one label it is the product of `W` with `X_dR`, and its fibre over
distinct rational points is the power of `W`.

## Main definitions and results

* `SatakeTheory.Tori.isPointwiseEquivalence_distinctFamily`: families of distinct points.
* `SatakeTheory.Tori.isPointwiseEquivalence_oneLabelSpread`: one label.
* `SatakeTheory.Tori.rationalTuple x`: the point of `(X^ι)_dR` given by rational points `x` of `X`.
* `SatakeTheory.Tori.isPointwiseEquivalence_rationalFibre`: the fibre over distinct rational points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {ι : Type u} {W B F T : Prestack k} (hW : IsDerivedStack W.obj)
  {t : T ⟶ tuplesDeRham X ι} {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ T}
  (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
    (Prestack.Hom.points (spreadProj X W ι)) (Prestack.Hom.points t))

include hW sq

/-- **Over a family of tuples of distinct points** `W_{X^ι}` is the product of the power of the
derived stack `W` with the base of the family. -/
theorem isPointwiseEquivalence_distinctFamily [Finite ι] {p : ι → (B ⟶ W)}
    (hB : IsLimit (Fan.mk B p))
    (ht : ∀ z, (Prestack.Hom.points t).app (op ⦋0⦌) z ∈ distinctPoints X ι) :
    Prestack.IsPointwiseEquivalence
      (Prestack.prod.lift (hB.lift (Fan.mk F fun i => a ≫ entryValue X W i)) c) := by
  let D := fullSubcomplex (tuplesDeRham X ι).points (distinctPoints X ι)
  let s : T ⟶ distinctTuples X ι := ObjectProperty.homMk (Over.homMk
    (SSet.Subcomplex.lift (B := D) (Prestack.Hom.points t) (range_le_fullSubcomplex _ ht))
      (Prestack.Hom.points_proj t))
  have hs : SSet.leftFibrations (Prestack.Hom.points s) :=
    LanglandsSpectral.LineBundleMaps.leftFibrations_of_comp_mono (Y := D.toSSet) _ D.ι
      ((isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp
        (Prestack.Hom.points_proj t) T.property)
  have hP := (Prestack.subprestack.isPullback_map distinctPoints_closed (spreadProj X W ι)).flip
  let a' : F ⟶ distinctSpread X W ι := ObjectProperty.homMk (Over.homMk
    (hP.lift (Prestack.Hom.points a) (Prestack.Hom.points (c ≫ s)) sq.w)
    ((hP.lift_fst_assoc _ _ _ _).trans (Prestack.Hom.points_proj a)))
  have ha : a' ≫ distinctSpreadInclusion X W ι = a :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hP.lift_fst _ _ _))
  have hc : a' ≫ distinctSpreadProj X W ι = c ≫ s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hP.lift_snd _ _ _))
  have sq' : IsPullback (Prestack.Hom.points a') (Prestack.Hom.points c)
      (Prestack.Hom.points (distinctSpreadProj X W ι)) (Prestack.Hom.points s) :=
    IsPullback.of_right (h₁₂ := Prestack.Hom.points (distinctSpreadInclusion X W ι))
      (h₂₂ := Prestack.Hom.points (distinctInclusion X ι))
      ((congrArg (IsPullback · _ _ _) (congrArg Prestack.Hom.points ha)).mpr sq)
      (congrArg Prestack.Hom.points hc) hP
  have hb : IsPullback (Prestack.Hom.points (Prestack.prod.map (𝟙 B) s))
      (pullback.snd B.proj T.proj) (pullback.snd B.proj (distinctTuples X ι).proj)
        (Prestack.Hom.points s) :=
    IsPullback.of_right (h₁₂ := pullback.fst B.proj (distinctTuples X ι).proj)
      (h₂₂ := (distinctTuples X ι).proj)
      ((congrArg₂ (IsPullback · _ _ ·) ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
        (Prestack.Hom.points_proj s)).mpr (IsPullback.of_hasPullback B.proj T.proj))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback B.proj (distinctTuples X ι).proj)
  refine isPointwiseEquivalence_baseChange (isPointwiseEquivalence_distinctSpread hW hB)
    (b := Prestack.prod.map (𝟙 B) s) (a := a')
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hb.flip hs)
    (IsPullback.of_bot (v₂₁ := pullback.snd B.proj T.proj)
      (v₂₂ := pullback.snd B.proj (distinctTuples X ι).proj)
      (h₃₁ := Prestack.Hom.points s) ?_ ?_ hb)
  · exact (congrArg₂ (IsPullback _ · · _) (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)).mpr
      sq'
  · refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_fst
        _ _ _).trans (Category.comp_id _))).trans (pullback.lift_fst _ _ _))).symm
      refine congrArg Prestack.Hom.points (show a' ≫ hB.lift (Fan.mk _ _) =
        hB.lift (Fan.mk F _) from hB.hom_ext fun i => ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) (hB.fac _ i)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans
        (hB.fac (Fan.mk F fun i => a ≫ entryValue X W i) i).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (congrArg Prestack.Hom.points hc).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
      exact (pullback.lift_snd_assoc _ _ _ _).symm

end

/-- **For one label** `W_X` is the product of the derived stack `W` with `X_dR`. -/
theorem isPointwiseEquivalence_oneLabelSpread {k : Type u} [CommRing k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] {W : Prestack k}
    (hW : IsDerivedStack W.obj) (ι : Type u) [Unique ι] :
    Prestack.IsPointwiseEquivalence
      (Prestack.prod.lift (entryValue X W (default : ι)) (spreadProj X W ι)) := by
  have hB : IsLimit (Fan.mk W fun _ : ι => 𝟙 W) := Fan.IsLimit.mk _ (fun s => s.proj default)
    (fun s i => by rw [Unique.eq_default i]; exact Category.comp_id _)
    fun s m hm => (Category.comp_id m).symm.trans (hm default)
  have h := isPointwiseEquivalence_distinctFamily hW (t := 𝟙 (tuplesDeRham X ι))
    (a := 𝟙 (spreadPrestack X W ι)) (c := spreadProj X W ι) (IsPullback.id_horiz _) hB
    fun z K φ hK => Function.injective_of_subsingleton _
  refine (congrArg (fun m => Prestack.IsPointwiseEquivalence (Prestack.prod.lift m _)) ?_).mp h
  exact (Category.comp_id _).symm.trans ((hB.fac _ ⟨default⟩).trans (Category.id_comp _))

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

/-- The tuple of the given rational points, over every commutative algebra. -/
def rationalElements : CommAlgCat.{u} k ⥤ (tupleFunctor X ι).Elements where
  obj R := ⟨R, ULift.up fun i => Over.mkIdTerminal.from _ ≫ x i⟩
  map f := ⟨f, ULift.ext _ _ (funext fun i => (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x i) (Over.mkIdTerminal.hom_ext _ _)))⟩

/-- The point of `(X^ι)_dR` given by rational points of `X`. -/
def rationalTuple : Prestack.point k ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift (𝟙 _) (animatedAlgebras.reducedPiZero k ≫ nerveMap (rationalElements x))
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    (pullback.lift_fst _ _ _))

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}

/-- Distinct rational points give tuples of distinct points. -/
theorem isDistinctTuple_rationalElements (hx : Function.Injective x) (R : CommAlgCat.{u} k) :
    IsDistinctTuple ((rationalElements x).obj R).2 := fun K φ hK i j hij => by
  have := hK.nontrivial
  let f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    (Over.mkIdTerminal.from (unop (specOver.obj K))).left
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from (unop (specOver.obj K))))
  have hflat : Flat f := hf ▸
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have hsurj : Surjective f := ⟨fun z => ⟨Classical.arbitrary (PrimeSpectrum K),
    Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have : Epi f := Flat.epi_of_flat_of_surjective f
  have e := ((rationalElements x).map φ).2
  rw [show (tupleFunctor X ι).map φ ((rationalElements x).obj R).2 = _ from e] at hij
  exact hx (Over.OverMorphism.ext ((cancel_epi f).1 (congrArg CommaMorphism.left hij)))

/-- The point of distinct rational points lies in the tuples of distinct points. -/
theorem rationalTuple_mem (hx : Function.Injective x) (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Hom.points (rationalTuple x)).app _ A ∈ distinctPoints X ι := by
  refine (congrArg (fun e : (tupleFunctor X ι).Elements => IsDistinctTuple e.2) ?_).mpr
    (isDistinctTuple_rationalElements hx (nerveEquiv ((animatedAlgebras.reducedPiZero k).app _ A)))
  exact congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_snd (f := animatedAlgebras.reducedPiZero k)
      (g := nerveMap (CategoryOfElements.π (tupleFunctor X ι))) (𝟙 _) _ _) _) A)

/-- **The fibre over distinct rational points** of `W_{X^ι}` is the power of the derived stack `W`,
by the values at the points. -/
theorem isPointwiseEquivalence_rationalFibre [CharZero k] [Finite ι] [IsSeparated X.hom]
    {W B F : Prestack k} (hW : IsDerivedStack W.obj) {p : ι → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    (hx : Function.Injective x) {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ Prestack.point k}
    (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
      (Prestack.Hom.points (spreadProj X W ι)) (Prestack.Hom.points (rationalTuple x))) :
    Prestack.IsPointwiseEquivalence (hB.lift (Fan.mk F fun i => a ≫ entryValue X W i)) := by
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
  have : IsIso (Prestack.Hom.points (Prestack.prod.fst B (Prestack.point k))) :=
    inferInstanceAs (IsIso (pullback.fst B.proj (Prestack.point k).proj))
  refine (congrArg Prestack.IsPointwiseEquivalence ?_).mp
    ((isPointwiseEquivalence_distinctFamily hW sq hB (rationalTuple_mem hx)).comp
      (b := Prestack.prod.fst B (Prestack.point k))
      (Prestack.isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _)))
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

end SatakeTheory.Tori

end
