import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.EtaleCoordinate
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.EtaleCoordinate
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ConstantFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts

/-!
# An affine integral curve with an étale coordinate has a chart along which constants are detected

Let `R` be a domain of finite type over an algebraically closed field of characteristic zero,
formally étale over the polynomials in a coordinate `t`.  Then `t` is a coordinate on `Spec R` with
a chart sheet, and a function with equal images along the two maps to its first order thickening
has derivative zero along `∂/∂t`, so is a constant.

## Main definitions

* `LanglandsStatement.HasConstantsChart`

## Main results

* `LanglandsStatement.hasConstantsChart_of_formallyEtale`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial
open scoped TensorProduct
open DerivedGeometry DerivedGeometry.DeRhamLine SatakeTheory.RankOne.DerivedGeometry.DeRhamLine
  DerivedGeometry.DeRhamLine.LinePoint SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl thickPoint toThickPoint IsChartSheet)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k]

/-- An open with a coordinate that has a chart sheet along which only the constants have
derivative zero. -/
def HasConstantsChart (U : Over (Spec (CommRingCat.of k))) : Prop :=
  ∃ (c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R)
    (hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : (pointsFunctorOf k U).obj A),
      c B ((pointsFunctorOf k U).map f q) = f.hom (c A q))
    (t : SheetsOf (coordinateSheets hmap)), IsChartSheet t finitePoints_thickening_mem ∧
      ∀ q : t ⟶ thickPoint finitePoints_thickening_mem t 2,
        ((sheetsIncl _).map q).toAlgHom (coord k ((sheetsIncl _).obj t).alg) =
            coord k (((sheetsIncl _).obj t).thickening 2).alg →
          ∀ a, ((sheetsIncl _).map q).toAlgHom a =
              (((sheetsIncl _).obj t).toThickening 2).toAlgHom a →
            a ∈ Set.range (algebraMap k ((sheetsIncl _).obj t).alg)

/-- The differentials of polynomials, extended to a ring, are the multiples of `dX`. -/
theorem exists_eq_tmul_D_X {R : Type*} [CommRing R] [Algebra k[X] R]
    (z : R ⊗[k[X]] Ω[k[X]⁄k]) : ∃ b : R, z = b ⊗ₜ KaehlerDifferential.D k k[X] X := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul b w =>
    obtain ⟨p, rfl⟩ := (KaehlerDifferential.polynomialEquiv k).symm.surjective w
    refine ⟨p • b, ?_⟩
    rw [KaehlerDifferential.polynomialEquiv_symm, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨b', rfl⟩ := hy
    exact ⟨b + b', (TensorProduct.add_tmul _ _ _).symm⟩

variable [IsAlgClosed k] [CharZero k]

/-- **Along the universal point of an étale coordinate on a domain only the constants have equal
images in the first order thickening.** -/
theorem mem_range_of_thickening_eq_of_formallyEtale {F : CommAlgCat.{u} k ⥤ Type u}
    {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : F.obj A),
      c B (F.map f q) = f.hom (c A q))
    {R : CommAlgCat.{u} k} [IsDomain R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    [Algebra.FormallyEtale k[X] R] [Algebra.FiniteType k R] (u₀ : F.obj R)
    (hu : ∀ S : CommAlgCat.{u} k, Function.Bijective fun f : R ⟶ S => F.map f u₀)
    (hc : c R u₀ = algebraMap k[X] R X) :
    let t : SheetsOf (coordinateSheets hmap) :=
      AsSmall.up.obj ⟨⟨⟨R, algebraMap k[X] R X⟩, inferInstanceAs (Algebra.FiniteType k R)⟩,
        ⟨F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R))) u₀,
          (hmap _ _).trans (congrArg (CommAlgCat.ofHom
            (Ideal.Quotient.mkₐ k (nilradical R))).hom hc)⟩⟩
    ∀ q : t ⟶ thickPoint finitePoints_thickening_mem t 2,
      ((sheetsIncl _).map q).toAlgHom (coord k ((sheetsIncl _).obj t).alg) =
          coord k (((sheetsIncl _).obj t).thickening 2).alg →
        ∀ a, ((sheetsIncl _).map q).toAlgHom a =
            (((sheetsIncl _).obj t).toThickening 2).toAlgHom a →
          a ∈ Set.range (algebraMap k ((sheetsIncl _).obj t).alg) := by
  intro t
  let y := algebraMap k[X] R X
  intro q hq a ha
  let τ : LinePoint k := ⟨R, algebraMap k[X] R X⟩
  let T := Thickening k R 2
  let f : R →ₐ[k] T := ((sheetsIncl _).map q).toAlgHom
  let i : R →ₐ[k] T := (τ.toThickening 2).toAlgHom
  let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ k)
  have hclose : ∀ b, IsNilpotent (f b - i b) := by
    intro b
    let mk := Ideal.Quotient.mkₐ k (nilradical T)
    have hred : mk.comp f = mk.comp i := by
      refine congrArg CommAlgCat.Hom.hom ((hu _).1
        (a₁ := CommAlgCat.ofHom (mk.comp f)) (a₂ := CommAlgCat.ofHom (mk.comp i)) ?_)
      have h : ∀ φ : R →ₐ[k] T,
          F.map (CommAlgCat.ofHom (mk.comp φ)) u₀ =
            F.map
              ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom φ))
              (F.map
                (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R))) u₀) := fun φ => by
        exact (congrArg (fun g => F.map g u₀) (rfl :
          CommAlgCat.ofHom (mk.comp φ) =
            CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R)) ≫
              (CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom φ))).trans
          (Functor.map_comp_apply F (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R)))
            ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom φ)) u₀)
      refine (h f).trans (Eq.trans ?_ (h i).symm)
      exact (congrArg Subtype.val (AsSmall.down.map q).2).trans
        (congrArg Subtype.val
          (AsSmall.down.map (toThickPoint finitePoints_thickening_mem t 2)).2).symm
    exact mem_nilradical.1 ((Ideal.Quotient.eq).1 (DFunLike.congr_fun hred b))
  obtain ⟨D, hD, -⟩ := existsUnique_derivation_coordinate (k := k) (B := R)
  have he : f y - i y = Thickening.eps k R 2 := by
    have h₁ : f y = (τ.thickening 2).pt := by
      refine (congrArg f (coord_alg τ).symm).trans (hq.trans (coord_alg _))
    rw [h₁, LinePoint.pt_thickening]
    exact add_sub_cancel_left _ _
  have hT : f a = i a + Thickening.eps k R 2 * i (D a) := by
    have hz : (Thickening.eps k R 2 : T) ^ 2 = 0 := Thickening.eps_pow
    refine (eq_taylor_of_isNilpotent_sub hD (f := i) (g := f)
      (fun b => neg_sub (f b) (i b) ▸ (hclose b).neg) a).trans ?_
    rw [he]
    refine (DeRhamLine.taylor_apply _ hz _ _).trans ?_
    simp [Finset.sum_range_succ, dividedPow]
    rfl
  have hDa : D a = 0 := by
    have h0 : Thickening.eps k R 2 * i (D a) = 0 := left_eq_add.1 (ha.symm.trans hT)
    have h1 := congrArg (Thickening.coeff k R 2 1) h0
    change Thickening.coeff k R 2 1 (Thickening.eps k R 2 * algebraMap R T (D a)) = _ at h1
    rwa [mul_comm, ← Algebra.smul_def, map_smul, ← pow_one (Thickening.eps k R 2),
      Thickening.coeff_eps_pow one_lt_two, if_pos rfl, smul_eq_mul, mul_one, map_zero] at h1
  -- the differential of the function vanishes
  have hda : KaehlerDifferential.D k R a = 0 := by
    obtain ⟨z, hz⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] R).surjective
      (KaehlerDifferential.D k R a)
    obtain ⟨b, rfl⟩ := exists_eq_tmul_D_X (k := k) z
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D] at hz
    have hb : b = D a := by
      refine Eq.trans ?_ ((congrArg D.liftKaehlerDifferential hz).trans
        (D.liftKaehlerDifferential_comp_D a))
      refine ((map_smul D.liftKaehlerDifferential b _).trans ?_).symm
      rw [smul_eq_mul]
      exact (congrArg (b * ·) ((D.liftKaehlerDifferential_comp_D _).trans hD)).trans (mul_one b)
    rw [← hz, hb, hDa, zero_smul]
  let L := FractionRing R
  obtain ⟨x, hx⟩ := KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero
    (k := k) (L := L) (x := algebraMap R L a)
    ((KaehlerDifferential.map_D k k R L a).symm.trans
      ((congrArg (KaehlerDifferential.map k k R L) hda).trans (map_zero _)))
  refine ⟨x, IsFractionRing.injective R L ?_⟩
  exact (IsScalarTower.algebraMap_apply k R L x).symm.trans hx

/-- **An affine integral curve with an étale coordinate has a constants chart.** -/
theorem hasConstantsChart_of_formallyEtale (R : CommAlgCat.{u} k) [IsDomain R] [Algebra k[X] R]
    [IsScalarTower k k[X] R] [Algebra.FormallyEtale k[X] R] [Algebra.FiniteType k R]
    {V : Over (Spec (CommRingCat.of k))}
    (e : V ≅ (algSpec (CommRingCat.of k)).obj (op R)) : HasConstantsChart V := by
  let α : ∀ S : CommAlgCat.{u} k, (pointsFunctorOf k V).obj S → (R ⟶ S) := fun S p =>
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage ((p : _ ⟶ V) ≫ e.hom)).unop
  let u₀ : (pointsFunctorOf k V).obj R := e.inv
  have hα : ∀ {S : CommAlgCat.{u} k} (p : (pointsFunctorOf k V).obj S),
      (algSpec (CommRingCat.of k)).map (α S p).op = (p : _ ⟶ V) ≫ e.hom := fun {S} p =>
    (congrArg (algSpec (CommRingCat.of k)).map (show (α S p).op = _ from
      Quiver.Hom.op_unop (X := op S) (Y := op R) _)).trans
        ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage (X := op S) (Y := op R) _)
  have hu : ∀ S : CommAlgCat.{u} k,
      Function.Bijective fun f : R ⟶ S => (pointsFunctorOf k V).map f u₀ := fun S => by
    refine ⟨fun f g h => ?_, fun p => ⟨α S p, ?_⟩⟩
    · apply Quiver.Hom.op_inj
      apply (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      exact (cancel_mono e.inv).1 h
    · change (algSpec (CommRingCat.of k)).map (α S p).op ≫ e.inv = p
      rw [hα]
      exact (Category.assoc _ _ _).trans
        ((congrArg ((p : _ ⟶ V) ≫ ·) e.hom_inv_id).trans (Category.comp_id _))
  let y := algebraMap k[X] R X
  let c : ∀ S : CommAlgCat.{u} k, (pointsFunctorOf k V).obj S → S := fun S p => (α S p).hom y
  have hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : (pointsFunctorOf k V).obj A),
      c B ((pointsFunctorOf k V).map f q) = f.hom (c A q) := fun {A B} f q => by
    have h : α B ((pointsFunctorOf k V).map f q) = α A q ≫ f := by
      apply Quiver.Hom.op_inj
      apply (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      rw [hα, op_comp, Functor.map_comp, hα]
      exact Category.assoc _ _ _
    change (α B _).hom y = _
    rw [h]
    rfl
  have hc : c R u₀ = algebraMap k[X] R X := by
    have h : α R u₀ = 𝟙 R := by
      apply Quiver.Hom.op_inj
      apply (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      rw [hα, op_id, CategoryTheory.Functor.map_id]
      exact e.inv_hom_id
    change (α R u₀).hom y = _
    rw [h]
    rfl
  exact ⟨c, hmap, _, isChartSheet_of_formallyEtale hmap u₀ hu hc,
    mem_range_of_thickening_eq_of_formallyEtale hmap u₀ hu hc⟩

end SatakeTheory.RankOne.LanglandsStatement

end
