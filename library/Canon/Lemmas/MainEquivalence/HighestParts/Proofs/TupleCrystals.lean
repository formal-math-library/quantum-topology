import Canon.Lemmas.SatakeTheory.Unique.KeptValues
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurveClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CurveAction

/-!
# The action of crystals on tuples over several labels

A crystal on the curve, pulled back to the tuples of points along a label, acts on representations
and on half-twisted sheaves over one colour by tensor products.  So a map that preserves values and
is the identity on tuples is linear over these crystals.

## Main definitions

* `MainEquivalence.valueClass hL hS N`: the class of the value on a sheaf at the labels.

## Main results

* `MainEquivalence.valueClass_prod`: the class of the value on a tensor product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  LanglandsTheory LanglandsSpectral SatakeTheory SSet
open LanglandsTheory.Hecke (IsBijectivePart isBijectivePart_of_inputs)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (labelMap Label)
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

section Action

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **Crystals on tuples act** on representations at their labels by tensor products. -/
theorem exists_baseTensor {M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {V N : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass N =
      pullbackClass (spreadProj X W (Labels.{u} n)) (sheafClass M) * sheafClass V) :
    ∃ (x : ((truncation 2).obj (representationFamily X W)).HomotopyCategory)
      (φ₀ : x ⟶ representationObject ((crystalColour X W n).app _ M))
      (φ₁ : x ⟶ representationObject ((fromSpreadSheaves X W n).app _ V))
      (φ₂ : x ⟶ representationObject ((fromSpreadSheaves X W n).app _ N)),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
          (SatakeTheory.positionMap (baseBesideHecke n) (0 : Fin 2)) φ₀ ∧
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
          (SatakeTheory.positionMap (baseBesideHecke n) (1 : Fin 2)) φ₁ ∧
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian (tensorBase n) φ₂ := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  let A : Fin 2 → ((Δ[0] : SSet.{u + 1}) ⟶
      (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) :=
    ![SSet.const M ≫ underlyingPullback (spreadProj X W (Labels.{u} n)), SSet.const V]
  rw [pullbackClass_sheafClass] at h
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_const (K := Δ[0]) (b := SSet.const N) (a := A)
    ((Operators.isTensorOf_pair_iff (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2
      (sheafClass_eq_mul_iff.1 h))
    (Fin.forall_fin_two.2 ⟨by simp [A, SSet.const_comp], SSet.const_comp _ _⟩) (SSet.const_comp _ _)
  let Y := baseBesideHecke.{u + 1} n
  have hs : ∀ i : Fin 2, (Y.colour i).size + 1 = n + 1 := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  obtain ⟨w, hw, hw'⟩ := exists_colours (X := X) (W := W) (n := n) (Y := Y)
    (Fin.forall_fin_two.2 ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (fun i => (finCongr (hs i)).trans Equiv.ulift.symm) (V := A) (M := fun _ _ => SSet.const M)
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => nomatch h⟩)
  let z : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : ∀ {b} {D : SSet.{u + 1}} (F : D ⟶ (fibre (representationFamily.proj X W)
      (nerveEquiv.symm (oneColour.{u} n b)) : SSet.{u + 1})) (v : D _⦋0⦌),
      representationObject ((SSet.const (X := Δ[0]) v ≫ F).app _ z) =
        representationObject (F.app _ v) := fun F v =>
    congrArg (fun t => representationObject (F.app (op ⦋0⦌) t)) (InfinityCat.const_app_vertex v z)
  have hi : ∀ a i : Fin 2, (SatakeTheory.positionMap Y a).index i =
      some (0 : Fin 1) ↔ i ∈ Set.range fun _ : Fin 1 => a := fun a i =>
    index_positionMap.trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  have cast {R S : FactorisationOperad.{u + 1}} {f : R ⟶ S}
      {x s t : ((truncation 2).obj (representationFamily X W)).HomotopyCategory} (h : s = t)
      (hs : ∃ φ : x ⟶ s, (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f φ) :
      ∃ φ : x ⟶ t, (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f φ :=
    h ▸ hs
  refine ⟨HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W)) (w.app _ z).1,
    ?_⟩
  have h₀ := (hw' (f := SatakeTheory.positionMap Y (0 : Fin 2)) (fun (i : Fin 2) h _ => by
      obtain rfl := eq_of_positionIndex h
      rfl) (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2)) (hi 0) (fun _ => rfl)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _))).exists_isStronglyCocartesian z
  have h₁ := (hw (f := SatakeTheory.positionMap Y (1 : Fin 2)) (fun (i : Fin 2) h _ => by
      obtain rfl := eq_of_positionIndex h
      rfl) (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (hi 1)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _))).exists_isStronglyCocartesian z
  have h₂ := (hw (f := tensorBase n) (fun (i : Fin 2) h _ => by
      match i with
      | 0 => rfl
      | 1 => rfl) (i₀ := id) strictMono_id (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩)
    hN.isTensorOfSheaves).exists_isStronglyCocartesian z
  obtain ⟨φ₀, h₀⟩ := cast (key (crystalColour X W n) M) h₀
  obtain ⟨φ₁, h₁⟩ := cast (key (fromSpreadSheaves X W n) V) h₁
  obtain ⟨φ₂, h₂⟩ := cast (key (fromSpreadSheaves X W n) N) h₂
  exact ⟨φ₀, φ₁, φ₂, h₀, h₁, h₂⟩

end Action

section Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {n : ℕ}

/-- The point of the curve at a label of a Hecke colour. -/
@[reducible] def heckeCurve (i : Fin (n + 1)) : positionPrestack (leftFibrations_localPoints hL)
    (ComposableArrows.mk₀ (oneColour.{u} n true)) (alone _) ⟶ schemeDeRham X :=
  toCurve hL i

variable (n) in
/-- The points over the tensor product with a base colour are those at the Hecke colour. -/
theorem isBijectivePart_tensorBase : IsBijectivePart (toOutputPosition (tensorBase.{u + 1} n)
    (alone (FactorisationColour.whole n true))) := by
  have h : ∀ a : Fin 2, ((baseBesideHecke.{u + 1} n).colour a).isHecke = true → a = 1 :=
    Fin.forall_fin_two.2 ⟨fun h => (nomatch h), fun _ => rfl⟩
  exact isBijectivePart_of_inputs (fun ha hb _ _ => (h _ ha.1).trans (h _ hb.1).symm)
    (fun _ _ h => h) ⟨fun _ _ h => h, fun i => ⟨i, rfl⟩⟩ id (Set.Subset.antisymm
      FactorisationOperation.inputsBelow_subset fun _ ha => ⟨ha.1, (0 : Fin 1), trivial, rfl, rfl⟩)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The class of the image of a crystal on tuples** under a map that is the identity on tuples. -/
theorem crystalClass_crystalColour_entry {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsIdentityOnTuples S) {M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {i : Fin (n + 1)} {l : SheafClasses (schemeDeRham X)}
    (hM : sheafClass M = pullbackClass (Tori.entryPoint X ⟨i⟩) l)
    (hy : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1}))
        (S.app _ ((crystalColour X BG n).app _ M).1)) = oneColour n false) :
    crystalClass hL hy (alone _) = pullbackClass (baseCurve hL i) l := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _
    (leftFibrations_dgLift (leftFibrations_localPoints hL)) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hP : IsClosedUnderEquivalences (halfTwistedObjects k H X) :=
    isClosedUnderEquivalences_isHalfTwisted
  have : Quasicategory (sectionsInto (halfTwistedObjects k H X) (baseTuple n) : SSet.{u + 1}) :=
    (isEquivalence_toFullFibre hP _ hp).1
  have : Quasicategory (sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀
    (FactorisationOperad.single (FactorisationColour.whole n false))) : SSet.{u + 1}) := this
  obtain ⟨R, hR, hR'⟩ := exists_baseColourSections (k := k) (H := H) X n
  let w : (sectionsInto (halfTwistedObjects k H X) (baseTuple n) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨R.app _ M, (vertex_mem_fullSubcomplex_iff _).2 (isHalfTwisted_of_forall_base _ fun _ => rfl)⟩
  let t := (toFullFibre (halfTwistedObjects k H X) (baseTuple n)).app _ w
  have ht : t.1 = S.app _ ((crystalColour X BG n).app _ M).1 := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) M
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋0⦌))
      ((crystalTuples X n).app _ M)
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalColour_ι X BG n) (op ⦋0⦌)) M
    exact Subtype.ext (h₁.trans (h₂.symm.trans (congrArg (fun z => (S.app _ z).1) h₃.symm)))
  have key : ∀ z, t.1 = z → ∀ hz : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) z) = oneColour n false,
      crystalClass hL hz (alone _) = pullbackClass (baseCurve hL i) l := by
    rintro _ rfl hz
    refine (objectClass_mk (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
      hP (v := t) hz (alone _)).trans ?_
    exact (sheafClass_app_eq (isPositionSheaf_fibreSheaf (leftFibrations_localPoints hL) hP
      (alone _)) w).trans (sheafClass_baseSections hL hR' hM)
  exact key _ ht hy

variable (n)

/-- The classes of crystals at a Hecke colour with `n + 1` labels. -/
@[reducible] def HeckeClasses : Type _ :=
  SheafClasses (positionPrestack (leftFibrations_localPoints hL)
    (ComposableArrows.mk₀ (oneColour.{u} n true)) (alone _))

include hH hA

/-- The class of a tensor product with a crystal on tuples. -/
theorem exists_heckeFactor : ∃ T : HeckeClasses hL n → HeckeClasses hL n,
    ∀ {x y₀ y₁ y₂ : TwistedHo k H X} {φ₀ : x ⟶ y₀} {φ₁ : x ⟶ y₁} {φ₂ : x ⟶ y₂},
      (twistedIndex k H X).IsStronglyCocartesian
        (SatakeTheory.positionMap (baseBesideHecke n) (0 : Fin 2)) φ₀ →
      (twistedIndex k H X).IsStronglyCocartesian
        (SatakeTheory.positionMap (baseBesideHecke n) (1 : Fin 2)) φ₁ →
      (twistedIndex k H X).IsStronglyCocartesian (tensorBase n) φ₂ →
      ∀ (h₀ : (twistedIndex k H X).obj y₀ = oneColour n false)
        (h₁ : (twistedIndex k H X).obj y₁ = oneColour n true)
        (h₂ : (twistedIndex k H X).obj y₂ = oneColour n true) (i : Fin (n + 1))
        (l : SheafClasses (schemeDeRham X)),
        crystalClass hL h₀ (alone _) = pullbackClass (baseCurve hL i) l →
          crystalClass hL h₂ (alone _) =
            pullbackClass (heckeCurve hL i) l * T (crystalClass hL h₁ (alone _)) := by
  obtain ⟨T₀, hT₀, hT₀'⟩ := exists_memberClass hL hH hA (baseBesideHecke n) (0 : Fin 2)
  obtain ⟨T₁, hT₁, -⟩ := exists_memberClass hL hH hA (baseBesideHecke n) (1 : Fin 2)
  have ho := isBijectivePart_tensorBase.{u} n
  let e := Equiv.ofBijective _ (bijective_pullbackClass
    (isPointwiseEquivalence_pointTransport hL hH ho))
  have hall : ∀ a : Fin 2, InfinityCat.positionMap FactorisationOperad.toFinPtd
      (tensorBase.{u + 1} n) a = some (alone (FactorisationColour.whole n true)) := fun _ => rfl
  refine ⟨fun s => e.symm (pullbackClass (pointTransport hL (toInputPosition (hall 1))) (T₁ s)),
    fun {x y₀ y₁ y₂ φ₀ φ₁ φ₂} hφ₀ hφ₁ hφ₂ h₀ h₁ h₂ i l hl => e.injective ?_⟩
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (tensorBase n) φ₂
  have key := pullbackClass_crystalClass hL hH hA (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (n := 2) (input := id) strictMono_id (fun a : Fin 2 => iff_of_true (hall a) ⟨a, rfl⟩) ho hφ₂
    hx h₂
  rw [Fin.prod_univ_two] at key
  have h₃ : crystalClass hL hx (0 : Fin 2) = pullbackClass (toCurve hL (σ :=
      Sections.positionOperation (ComposableArrows.mk₀ (baseBesideHecke n)) (0 : Fin 2)) i) l :=
    (hT₀ hφ₀ hx h₀).trans ((congrArg T₀ hl).trans (hT₀' i i l rfl))
  have hc : pullbackClass (pointTransport hL (toInputPosition (hall 0)))
      (crystalClass hL hx (0 : Fin 2)) = e (pullbackClass (heckeCurve hL i) l) := by
    have h : pointTransport hL (toInputPosition (hall 0)) ≫ toCurve hL i = pointTransport hL
        (toOutputPosition (tensorBase n) (alone (FactorisationColour.whole n true))) ≫
          heckeCurve hL i :=
      (pointTransport_toCurve hL (toInputPosition (hall 0)) i).trans
        (pointTransport_toCurve hL (toOutputPosition (tensorBase n) (alone _)) i).symm
    rw [h₃]
    exact (pullbackClass_pullbackClass _ _ l).trans ((DFunLike.congr_fun (congrArg pullbackClass h)
      l).trans (pullbackClass_pullbackClass _ _ l).symm)
  refine key.trans ?_
  exact (congrArg₂ (· * ·) hc (congrArg _ (hT₁ hφ₁ hx h₁))).trans
    ((congrArg (_ * ·) (e.apply_symm_apply _).symm).trans (map_mul (pullbackClass _) _ _).symm)

variable {n} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hS' : IsIdentityOnTuples S)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [InnerFibration (automorphicFamily.proj k H X)] hH hA in
include hS in
/-- A value lies over the colour of the object. -/
theorem twistedIndex_value {b : Bool} (x : (fibre (representationFamily.proj X BG)
    (nerveEquiv.symm (oneColour.{u} n b)) : SSet.{u + 1}) _⦋0⦌) :
    (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) (S.app _ x.1)) =
        oneColour n b := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hS.choose (op ⦋0⦌)) x.1
  exact (congrArg nerveEquiv (h.trans ((vertex_mem_fibre_iff _ _ _).1 x.2))).trans
    (Equiv.apply_symm_apply _ _)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] hH hA in
/-- The class of the value on the object of a sheaf at the labels. -/
@[reducible] def valueClass (N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) :
    HeckeClasses hL n :=
  crystalClass hL (twistedIndex_value hS ((fromSpreadSheaves X BG n).app _ N)) (alone _)

include hS'

/-- **The value on a tensor product with a crystal on the curve** at a label. -/
theorem valueClass_mul {N N' : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {i : Fin (n + 1)} {l : SheafClasses (schemeDeRham X)}
    (h : sheafClass N' = pullbackClass (spreadProj X BG (Labels.{u} n))
      (pullbackClass (Tori.entryPoint X ⟨i⟩) l) * sheafClass N) :
    valueClass hL hS N' = pullbackClass (heckeCurve hL i) l * valueClass hL hS N := by
  have hq := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := quasicategory_moduleBase k
  have := hq.1
  have : Quasicategory (representationFamily X BG) :=
    quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : Quasicategory (automorphicFamily k H X : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨T, hT⟩ := exists_heckeFactor hL hH hA n
  have hk := keepsAt_of_preservesValuesAndColimits hq hA hS
  have key {M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
      {N' : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
      {l : SheafClasses (schemeDeRham X)}
      (hM : sheafClass M = pullbackClass (Tori.entryPoint X ⟨i⟩) l)
      (h : sheafClass N' =
        pullbackClass (spreadProj X BG (Labels.{u} n)) (sheafClass M) * sheafClass N) :
      valueClass hL hS N' = pullbackClass (heckeCurve hL i) l * T (valueClass hL hS N) := by
    obtain ⟨x, φ₀, φ₁, φ₂, h₀, h₁, h₂⟩ := exists_baseTensor h
    exact hT (hk _ _ _ h₀) (hk _ _ _ h₁) (hk _ _ _ h₂) (twistedIndex_value hS _) _ _ i l
      (crystalClass_crystalColour_entry hL hS' hM _)
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryPoint X (⟨i⟩ : Labels.{u} n)) l)
  obtain ⟨M₁, hM₁⟩ := exists_sheafClass_eq (1 : SheafClasses (tuplesDeRham X (Labels.{u} n)))
  have h₁ := key (l := 1) (hM₁.trans (map_one _).symm) (N' := N) (by rw [hM₁, map_one, one_mul])
  rw [map_one, one_mul] at h₁
  rw [key hM (h.trans (by rw [hM])), ← h₁]

/-- **The value on a tensor product with crystals on the curve** at the labels. -/
theorem valueClass_prod {N N' : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {l : Fin (n + 1) → SheafClasses (schemeDeRham X)}
    (h : sheafClass N' = (∏ i, pullbackClass (spreadProj X BG (Labels.{u} n))
      (pullbackClass (Tori.entryPoint X ⟨i⟩) (l i))) * sheafClass N) :
    valueClass hL hS N' = (∏ i, pullbackClass (heckeCurve hL i) (l i)) * valueClass hL hS N := by
  suffices key : ∀ (s : Finset (Fin (n + 1)))
      (N' : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass N' = (∏ i ∈ s, pullbackClass (spreadProj X BG (Labels.{u} n))
        (pullbackClass (Tori.entryPoint X ⟨i⟩) (l i))) * sheafClass N →
      valueClass hL hS N' = (∏ i ∈ s, pullbackClass (heckeCurve hL i) (l i)) * valueClass hL hS N
    from key Finset.univ N' h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N' h
    have := valueClass_mul hL hH hA hS hS' (i := 0) (l := 1) (N := N) (N' := N') (by simpa using h)
    simpa using this
  | insert a s ha ih =>
    intro N' h
    obtain ⟨N₁, hN₁⟩ := exists_sheafClass_eq ((∏ i ∈ s, pullbackClass
      (spreadProj X BG (Labels.{u} n)) (pullbackClass (Tori.entryPoint X ⟨i⟩) (l i))) *
        sheafClass N)
    rw [Finset.prod_insert ha, mul_assoc, ← ih N₁ hN₁]
    exact valueClass_mul hL hH hA hS hS' (by rw [h, Finset.prod_insert ha, mul_assoc, hN₁])

end Classes

end MainEquivalence

end
