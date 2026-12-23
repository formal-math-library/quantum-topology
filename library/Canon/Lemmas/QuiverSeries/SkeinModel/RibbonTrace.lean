/-
The trace of a braid in a ribbon category with a Hecke relation is the framed HOMFLY value.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.BraidRep.CablePlace
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator

/-!
# Traces of braids on a Hecke object

Let `X` be an object of a linear ribbon category with `c - c⁻¹ = q - q⁻¹` for the braiding of two
copies, twist `a` and circle `(a - a⁻¹) / (q - q⁻¹)`.  The skein algebra of braids acts on the
tensor powers of `X`, and every linear form on the endomorphisms of the unit with the value `1` at
the identity takes on the trace the framed HOMFLY value at `x = 1`, `v = a⁻¹`, `s = q`, by the
uniqueness of the Ocneanu trace.

## Main definitions and results

* `QuiverSeries.SkeinModel.repEnd`, `QuiverSeries.SkeinModel.repSkein`: the actions.
* `QuiverSeries.SkeinModel.ribbonTrace_repSkein`: the trace is `Homfly.skeinTrace`.
-/

open CategoryTheory MonoidalCategory
open FrobeniusSchur (tensorPowShift)

noncomputable section

namespace QuiverSeries.SkeinModel

universe w v u

open BraidRep Braid

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) (f : X ⊗ X ⟶ X ⊗ X)

/-- One more strand on the right is one more strand of the tensor power. -/
abbrev strandShift (n : ℕ) : tensorPow X n ⊗ X ≅ tensorPow X (n + 1) := tensorPowShift X n

/-- A morphism on the first two factors passes a rebracketing of the others. -/
theorem onFirstTwo_whiskerRight {P Q : C} (s : P ⊗ X ⟶ Q) :
    onFirstTwo X P f ▷ X ≫ (α_ X (X ⊗ P) X).hom ≫ X ◁ ((α_ X P X).hom ≫ X ◁ s) =
      ((α_ X (X ⊗ P) X).hom ≫ X ◁ ((α_ X P X).hom ≫ X ◁ s)) ≫ onFirstTwo X Q f := by
  have h := onFirstTwo_naturality X f s
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, ← h]
  simp only [onFirstTwo]
  monoidal

/-- A morphism placed on the first strands is not moved by one more strand on the right. -/
theorem whiskerRight_placeNat_shift : ∀ (m i : ℕ), i + 1 < m →
    placeNat X f m i ▷ X ≫ (strandShift X m).hom =
      (strandShift X m).hom ≫ placeNat X f (m + 1) i
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | m + 2, 0, _ => onFirstTwo_whiskerRight X f (strandShift X m).hom
  | m + 2, i + 1, h => by
    show (X ◁ placeNat X f (m + 1) i) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (strandShift X (m + 1)).hom =
      ((α_ _ _ _).hom ≫ X ◁ (strandShift X (m + 1)).hom) ≫ X ◁ placeNat X f (m + 2) i
    rw [associator_naturality_middle_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      whiskerRight_placeNat_shift (m + 1) i (by omega)]
    exact congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The last two strands. -/
def lastTwo (m : ℕ) : tensorPow X (m + 1) ⊗ X ⟶ tensorPow X (m + 1) ⊗ X :=
  (strandShift X m).inv ▷ X ≫
    ((α_ (tensorPow X m) X X).hom ≫ tensorPow X m ◁ f ≫ (α_ (tensorPow X m) X X).inv) ≫
      (strandShift X m).hom ▷ X

/-- One strand more on the left of the last two strands. -/
theorem lastTwo_succ_aux {P Q : C} (s' : X ⊗ P ⟶ P ⊗ X) (s : P ⊗ X ⟶ X ⊗ P)
    (t : (X ⊗ P) ⊗ X ⟶ Q) :
    ((X ◁ s' ≫ (α_ X P X).inv) ▷ X ≫
        ((α_ (X ⊗ P) X X).hom ≫ (X ⊗ P) ◁ f ≫ (α_ (X ⊗ P) X X).inv) ≫
          ((α_ X P X).hom ≫ X ◁ s) ▷ X) ≫ (α_ X (X ⊗ P) X).hom ≫ X ◁ t =
      (α_ X (X ⊗ P) X).hom ≫
        X ◁ ((s' ▷ X ≫ ((α_ P X X).hom ≫ P ◁ f ≫ (α_ P X X).inv) ≫ s ▷ X) ≫ t) := by
  monoidal

/-- A morphism placed on the last two strands. -/
theorem lastTwo_comp_shift : ∀ m : ℕ, lastTwo X f m ≫ (strandShift X (m + 1)).hom =
    (strandShift X (m + 1)).hom ≫ placeNat X f (m + 2) m
  | 0 => by
    show (((ρ_ X).hom ≫ (λ_ X).inv) ▷ X ≫
        ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) X X).inv) ≫
          ((λ_ X).hom ≫ (ρ_ X).inv) ▷ X) ≫
        (α_ X (𝟙_ C) X).hom ≫ X ◁ ((λ_ X).hom ≫ (ρ_ X).inv) =
      ((α_ X (𝟙_ C) X).hom ≫ X ◁ ((λ_ X).hom ≫ (ρ_ X).inv)) ≫
        (α_ X X (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom
    monoidal
  | m + 1 => by
    refine (lastTwo_succ_aux X f (strandShift X m).inv (strandShift X m).hom
      (strandShift X (m + 1)).hom).trans ?_
    refine (congrArg (fun g => (α_ X (tensorPow X (m + 1)) X).hom ≫ X ◁ g)
      (lastTwo_comp_shift m)).trans ?_
    exact (congrArg ((α_ X (tensorPow X (m + 1)) X).hom ≫ ·)
      (MonoidalCategory.whiskerLeft_comp X _ _)).trans (Category.assoc _ _ _).symm

end Shift

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The action of braids on a tensor power, in the endomorphisms. -/
def repEnd (X : C) (n : ℕ) : BraidGroup n →* End (tensorPow X n) where
  toFun β := (rep X n β).hom
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

omit [MonoidalPreadditive C] in
/-- A generator acts by the braiding of the strands. -/
theorem repEnd_σ (X : C) : ∀ {n : ℕ} (i : Fin (n - 1)),
    repEnd X n (BraidGroup.σ i) = genNat X n i
  | 0, i => i.elim0
  | n + 1, i => by
    show (rep X (n + 1) (BraidGroup.σ i)).hom = _
    rw [rep_σ X n i]
    exact (genNat_eq_gen X n i).symm

variable {q : Kˣ} {X : C}
  (hskein : (β_ X X).hom - (β_ X X).inv = ((q : K) - (q : K)⁻¹) • 𝟙 (X ⊗ X))

include hskein in
/-- The skein relation of a generator of the tensor powers. -/
theorem gen_hom_sub_inv : ∀ (n : ℕ) (i : Fin n),
    (gen X n i).hom - (gen X n i).inv = ((q : K) - (q : K)⁻¹) • 𝟙 (tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      show (α_ X X (tensorPow X n)).inv ≫ (β_ X X).hom ▷ tensorPow X n ≫
            (α_ X X (tensorPow X n)).hom -
          (braidFirst X (tensorPow X n)).inv = _ • 𝟙 (X ⊗ X ⊗ tensorPow X n)
      rw [show (braidFirst X (tensorPow X n)).inv = (α_ X X (tensorPow X n)).inv ≫
          (β_ X X).inv ▷ tensorPow X n ≫ (α_ X X (tensorPow X n)).hom by simp [braidFirst],
        ← Preadditive.comp_sub, ← Preadditive.sub_comp]
      refine (congrArg (fun g => (α_ X X (tensorPow X n)).inv ≫ g ≫ (α_ X X (tensorPow X n)).hom)
        (((tensorRight (tensorPow X n)).map_sub (f := (β_ X X).hom) (g := (β_ X X).inv)).symm.trans
          (congrArg (fun g => g ▷ tensorPow X n) hskein))).trans ?_
      simp [MonoidalLinear.smul_whiskerRight]
      rfl
    | succ j =>
      refine ((tensorLeft X).map_sub (f := (gen X n j).hom) (g := (gen X n j).inv)).symm.trans ?_
      refine (congrArg (fun g => X ◁ g) (gen_hom_sub_inv n j)).trans ?_
      rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
      rfl

include hskein in
/-- The skein relation in the endomorphisms. -/
theorem repEnd_skein : ∀ {n : ℕ} (i : Fin (n - 1)),
    ((1 : Kˣ) : K)⁻¹ • repEnd X n (BraidGroup.σ i) -
        ((1 : Kˣ) : K)⁻¹⁻¹ • repEnd X n (BraidGroup.σ i)⁻¹ =
      ((q : K) - (q : K)⁻¹) • (1 : End (tensorPow X n))
  | 0, i => i.elim0
  | n + 1, i => by
    rw [Units.val_one, inv_one, inv_one, one_smul, one_smul]
    show (rep X (n + 1) (BraidGroup.σ i)).hom - (rep X (n + 1) (BraidGroup.σ i)⁻¹).hom = _
    rw [map_inv, rep_σ X n i]
    exact gen_hom_sub_inv hskein n i

/-- The action of the skein algebra on a tensor power. -/
def repSkein (n : ℕ) :
    Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) n →ₐ[K] End (tensorPow X n) :=
  Homfly.SkeinAlgebra.lift _ _ (repEnd X n) (repEnd_skein hskein)

/-- The action on the class of a braid. -/
theorem repSkein_ofBraid {n : ℕ} (β : BraidGroup n) :
    repSkein hskein n (Homfly.SkeinAlgebra.ofBraid _ _ β) = repEnd X n β :=
  Homfly.SkeinAlgebra.lift_ofBraid _ _ _ _ β

/-- The action of the Hecke algebra on a tensor power. -/
def repHecke (n : ℕ) :
    HeckeAlgebraB K ((q : K) - (q : K)⁻¹) 1 n →ₐ[K] End (tensorPow X n) :=
  HeckeAlgebraB.lift _ _ (fun i => repEnd X n (BraidGroup.σ i))
    (fun i => by
      have h := repEnd_skein hskein i
      rw [Units.val_one, inv_one, inv_one, one_smul, one_smul, sub_eq_iff_eq_add] at h
      nth_rewrite 2 [h]
      rw [mul_add, mul_smul_comm, mul_one, ← map_mul, mul_inv_cancel, map_one, map_one])
    (fun i j h => by simp only [← map_mul, BraidGroup.σ_braid h.symm])
    (fun i j h => by simp only [← map_mul, BraidGroup.σ_comm h])

/-- One more strand. -/
theorem repHecke_incl (n : ℕ) (u : HeckeAlgebraB K ((q : K) - (q : K)⁻¹) 1 n) :
    (repHecke hskein n u : tensorPow X n ⟶ tensorPow X n) ▷ X ≫ (strandShift X n).hom =
      (strandShift X n).hom ≫
        repHecke hskein (n + 1) (HeckeAlgebraB.incl _ _ (Nat.le_succ n) u) := by
  induction u using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    show (r • 𝟙 (tensorPow X n)) ▷ X ≫ _ = _ ≫ (r • 𝟙 (tensorPow X (n + 1)))
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp]
    exact congrArg (r • ·) (Category.comp_id _).symm
  | gen i =>
    rw [HeckeAlgebraB.incl_T, repHecke, repHecke, HeckeAlgebraB.lift_T, HeckeAlgebraB.lift_T,
      repEnd_σ, repEnd_σ, genNat_eq_placeNat, genNat_eq_placeNat]
    exact whiskerRight_placeNat_shift X _ n i (by have := i.isLt; omega)
  | add a b ha hb =>
    simp only [map_add]
    refine (congrArg (· ≫ _) (MonoidalPreadditive.add_whiskerRight _ _)).trans ?_
    rw [Preadditive.add_comp, ha, hb]
    exact (Preadditive.comp_add _ _ _ _ _ _).symm
  | mul a b ha hb =>
    simp only [map_mul, End.mul_def]
    rw [comp_whiskerRight, Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {c : K}
  (hdim : TensorCat.ribbonDim θ X = c • 𝟙 (𝟙_ C))
include hθ

include hdim in
omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- One more strand multiplies the trace by the circle. -/
theorem ribbonTrace_whiskerRight {Z : C} (g : Z ⟶ Z) :
    TensorCat.ribbonTrace θ (g ▷ X) = c • TensorCat.ribbonTrace θ g := by
  rw [← tensorHom_id, TensorCat.ribbonTrace_tensorHom hθ]
  show TensorCat.ribbonTrace θ g ≫ TensorCat.ribbonDim θ X = _
  rw [hdim, Linear.comp_smul]
  exact congrArg (c • ·) (Category.comp_id _)

/-- A crossing with one more strand multiplies the trace by the twist. -/
theorem ribbonTrace_whiskerRight_comp_lastTwo {a : K} (htw : θ.hom.app X = a • 𝟙 X) (m : ℕ)
    (g : tensorPow X (m + 1) ⟶ tensorPow X (m + 1)) :
    TensorCat.ribbonTrace θ (g ▷ X ≫ lastTwo X (β_ X X).hom m) =
      a • TensorCat.ribbonTrace θ g := by
  rw [TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  show TensorCat.ribbonTrace θ (ModifiedTrace.rightPartialTrace θ X _) = _
  rw [ModifiedTrace.rightPartialTrace_whiskerRight_comp, lastTwo,
    ModifiedTrace.rightPartialTrace_whiskerRight_comp,
    ModifiedTrace.rightPartialTrace_comp_whiskerRight,
    ModifiedTrace.rightPartialTrace_associator_conj, ModifiedTrace.rightPartialTrace_braiding,
    htw, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Iso.inv_hom_id, Linear.comp_smul,
    TensorCat.ribbonTrace_smul]
  exact congrArg (fun z => a • TensorCat.ribbonTrace θ z) (Category.comp_id g)

variable {a : Kˣ} (htw : θ.hom.app X = (a : K) • 𝟙 X)
  (hcirc : TensorCat.ribbonDim θ X = Homfly.circleValue a⁻¹ q • 𝟙 (𝟙_ C))
  (hc0 : Homfly.circleValue a⁻¹ q ≠ 0) (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K)
  (hε : ε (𝟙 (𝟙_ C)) = 1)
include hskein htw hcirc hc0 hε

/-- **The trace of the action is the framed HOMFLY value.** -/
theorem ribbonTrace_repSkein (n : ℕ)
    (u : Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) n) :
    ε (TensorCat.ribbonTrace θ (repSkein hskein n u : tensorPow X n ⟶ tensorPow X n)) =
      Homfly.skeinTrace 1 a⁻¹ q n u := by
  let : Invertible (1 : K) := invertibleOne
  set δ := Homfly.circleValue a⁻¹ q with hδ
  let T : ∀ m, HeckeAlgebraB K ((q : K) - (q : K)⁻¹) 1 m →ₗ[K] K := fun m =>
    { toFun := fun w => ε (TensorCat.ribbonTrace θ
        (repHecke hskein m w : tensorPow X m ⟶ tensorPow X m))
      map_add' := fun u w => by
        rw [map_add]
        exact (congrArg ε (TensorCat.ribbonTrace_add θ _ _)).trans (map_add ε _ _)
      map_smul' := fun r w => by
        rw [map_smul]
        exact (congrArg ε (TensorCat.ribbonTrace_smul θ r _)).trans (map_smul ε r _) }
  have hsplit : ∀ m w (h : tensorPow X m ⊗ X ⟶ tensorPow X m ⊗ X),
      h ≫ (strandShift X m).hom =
        (strandShift X m).hom ≫ repHecke hskein (m + 1) w →
      T (m + 1) w = ε (TensorCat.ribbonTrace θ h) := fun m w h e => by
    show ε (TensorCat.ribbonTrace θ (repHecke hskein (m + 1) w)) = _
    rw [← TensorCat.ribbonTrace_conj θ (strandShift X m) h, e, Iso.inv_hom_id_assoc]
  have hincl : ∀ m w, T (m + 1) (HeckeAlgebraB.incl _ _ (Nat.le_succ m) w) = δ * T m w :=
    fun m w => by
      rw [hsplit m _ _ (repHecke_incl hskein m w)]
      exact (congrArg ε (ribbonTrace_whiskerRight hθ hcirc _)).trans (map_smul ε δ _)
  have hone : ∀ m, T m 1 = δ ^ m := by
    intro m
    induction m with
    | zero =>
      show ε (TensorCat.ribbonTrace θ (repHecke hskein 0 1)) = _
      rw [map_one, pow_zero]
      exact (congrArg ε (TensorCat.ribbonDim_unit θ hθ.app_unit)).trans hε
    | succ m ih =>
      rw [← map_one (HeckeAlgebraB.incl ((q : K) - (q : K)⁻¹) 1 (Nat.le_succ m)), hincl, ih,
        pow_succ']
  have hmark : ∀ m (w : HeckeAlgebraB K ((q : K) - (q : K)⁻¹) 1 (m + 1)),
      T (m + 2) (HeckeAlgebraB.incl _ _ (Nat.le_succ (m + 1)) w *
        HeckeAlgebraB.T _ _ (n := m + 2) (Fin.last m)) = (a : K) * T (m + 1) w := by
    intro m w
    have e : lastTwo X (β_ X X).hom m ≫ (repHecke hskein (m + 1) w : _ ⟶ _) ▷ X ≫
          (strandShift X (m + 1)).hom =
        (strandShift X (m + 1)).hom ≫ repHecke hskein (m + 2)
          (HeckeAlgebraB.incl _ _ (Nat.le_succ (m + 1)) w *
            HeckeAlgebraB.T _ _ (n := m + 2) (Fin.last m)) := by
      rw [repHecke_incl, ← Category.assoc, lastTwo_comp_shift, map_mul, End.mul_def,
        Category.assoc, repHecke, HeckeAlgebraB.lift_T, repEnd_σ, genNat_eq_placeNat]
      rfl
    rw [← Category.assoc] at e
    rw [hsplit (m + 1) _ _ e, TensorCat.ribbonTrace_comm,
      ribbonTrace_whiskerRight_comp_lastTwo hθ htw, map_smul]
    rfl
  let tr : ∀ m, HeckeAlgebraB K ((q : K) - (q : K)⁻¹) 1 m →ₗ[K] K := fun m => (δ ^ m)⁻¹ • T m
  have tr_apply : ∀ m w, tr m w = (δ ^ m)⁻¹ * T m w := fun m w => rfl
  have htr : HeckeAlgebraB.IsOcneanuTrace ((q : K) - (q : K)⁻¹) 1
      (((q : K) - (q : K)⁻¹) / (1 - ((a⁻¹ : Kˣ) : K) ^ 2)) tr := by
    refine HeckeAlgebraB.IsOcneanuTrace.of_markov_right ?_ ?_ ?_ ?_
    · intro m
      rw [tr_apply, hone, inv_mul_cancel₀ (pow_ne_zero m hc0)]
    · intro m w
      rw [tr_apply, tr_apply, hincl, pow_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ hc0]
    · intro m u w
      rw [tr_apply, tr_apply]
      refine congrArg (fun z => (δ ^ m)⁻¹ * ε z) ?_
      rw [map_mul, map_mul]
      exact TensorCat.ribbonTrace_comm θ _ _
    · intro m w
      have hδ' : δ = (((a⁻¹ : Kˣ) : K)⁻¹ - ((a⁻¹ : Kˣ) : K)) / ((q : K) - (q : K)⁻¹) := rfl
      have ha : (a : K) ≠ 0 := a.ne_zero
      have key : (a : K) * δ⁻¹ = ((q : K) - (q : K)⁻¹) / (1 - ((a⁻¹ : Kˣ) : K) ^ 2) := by
        rw [hδ', Units.val_inv_eq_inv_val, inv_inv, inv_div, mul_div_assoc',
          ← mul_div_mul_left ((q : K) - (q : K)⁻¹) _ ha]
        congr 1
        field_simp
      rw [tr_apply, tr_apply, hmark, pow_succ δ (m + 1), mul_inv, ← key]
      ring
  have hrep : ((repHecke hskein n).toMonoidHom.comp
      (HeckeAlgebraB.braidHom ((q : K) - (q : K)⁻¹) 1 n)) = repEnd X n :=
    BraidGroup.monoidHom_ext fun i => by
      have hb : HeckeAlgebraB.braidHom ((q : K) - (q : K)⁻¹) 1 n (BraidGroup.σ i) =
          HeckeAlgebraB.T _ _ i := by
        simp [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, HeckeAlgebraB.unitT]
      show repHecke hskein n _ = _
      rw [hb, repHecke, HeckeAlgebraB.lift_T]
  let L : Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) n →ₗ[K] K :=
    { toFun := fun w => ε (TensorCat.ribbonTrace θ
        (repSkein hskein n w : tensorPow X n ⟶ tensorPow X n))
      map_add' := fun u w => by
        rw [map_add]
        exact (congrArg ε (TensorCat.ribbonTrace_add θ _ _)).trans (map_add ε _ _)
      map_smul' := fun r w => by
        rw [map_smul]
        exact (congrArg ε (TensorCat.ribbonTrace_smul θ r _)).trans (map_smul ε r _) }
  have h : L = Homfly.skeinTrace 1 a⁻¹ q n := QuantumInvariant.skein_linearMap_ext fun β => by
    show ε (TensorCat.ribbonTrace θ (repSkein hskein n _)) = _
    rw [repSkein_ofBraid, ← hrep, Homfly.skeinTrace_ofBraid 1 a⁻¹ q htr n β, Units.val_one,
      one_zpow, mul_one, tr_apply, ← mul_assoc, ← hδ, mul_inv_cancel₀ (pow_ne_zero n hc0), one_mul]
    rfl
  exact LinearMap.congr_fun h u

end QuiverSeries.SkeinModel
