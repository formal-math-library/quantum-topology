/-
The relations of the framed HOMFLY-PT skein in the Verlinde category of `SL_n`.
-/
import Canon.Lemmas.VerlindeSL.RibbonTrace
import Canon.Lemmas.VerlindeSL.RibbonVer
import Canon.Lemmas.VerlindeSL.UnitRetract

/-!
# The skein relations in the Verlinde category of `SL_n`

Let `x ^ n * q = 1`. Take the Verlinde category `Ver q n` with the braiding and the twist of the
scalar `x`, let `X` be its vector object and `b` the braiding of `X` with itself. In the
normalisation `s = q`, `v = q ^ (-n)`:

* `VerlindeSL.Ver.crossing_vectorObj`: `x⁻¹ b - x b⁻¹ = (q - q⁻¹) 𝟙`;
* `VerlindeSL.Ver.kink_vectorObj`: the twist of `X` is `x v⁻¹ = x q ^ n`;
* `VerlindeSL.Ver.ribbonTrace_twist`: the trace of the twist is the quantum trace;
* `VerlindeSL.Ver.ribbonDim_vectorObj`: the dimension of `X` is
  `(q ^ n - q ^ (-n)) / (q - q⁻¹)`;
* `VerlindeSL.Ver.exists_det_morphisms`: the determinant vector and functional, whose composite
  `X^n ⟶ 𝟙 ⟶ X^n` is the antisymmetrizer: idempotent, with every `x⁻¹ b` multiplying it by `-q⁻¹`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace CategoryTheory.TensorIdeal

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (I : TensorIdeal k C)
  [BraidedCategory C] [RightRigidCategory C]

/-- The trace of the induced automorphism on the quotient is the class of the trace, for every
choice of duals of the quotient. -/
theorem ribbonTrace_natIsoId (θ : 𝟭 C ≅ 𝟭 C) (hR : RightRigidCategory I.Quotient) {X : C}
    (f : X ⟶ X) :
    @TensorCat.ribbonTrace I.Quotient _ _ _ hR (Quotient.natIsoId I θ) _
        (I.quotientFunctor.map f) =
      I.quotientFunctor.map (TensorCat.ribbonTrace θ f) := by
  let p : ExactPairing (I.quotientFunctor.obj X) (I.quotientFunctor.obj (Xᘁ : C)) :=
    (I.quotientRightRigid.rightDual (I.quotientFunctor.obj X)).exact
  have h1 := @TensorCat.ribbonTrace_eq_rightTrace_of_exactPairing I.Quotient _ _ _ hR
    (Quotient.natIsoId I θ) _ _ p (I.quotientFunctor.map f)
  have h2 := @TensorCat.ribbonTrace_eq_rightTrace_of_exactPairing I.Quotient _ _ _
    I.quotientRightRigid (Quotient.natIsoId I θ) _ _ p (I.quotientFunctor.map f)
  refine h1.trans (h2.symm.trans ?_)
  rw [@TensorCat.ribbonTrace_eq_braiding_comp_evaluation I.Quotient _ _ _ I.quotientRightRigid,
    TensorCat.ribbonTrace_eq_braiding_comp_evaluation, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  rfl

omit [RightRigidCategory C] in
/-- A crossing relation passes to the quotient. -/
theorem crossing_quotient (a b z : k) {V : C}
    (h : a • (β_ V V).hom - b • (β_ V V).inv - z • 𝟙 (V ⊗ V) = 0) :
    a • (β_ (I.quotientFunctor.obj V) (I.quotientFunctor.obj V)).hom -
        b • (β_ (I.quotientFunctor.obj V) (I.quotientFunctor.obj V)).inv -
        z • 𝟙 (I.quotientFunctor.obj V ⊗ I.quotientFunctor.obj V) = 0 := by
  have h1 := congrArg I.quotientFunctor.map h
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
    Functor.map_zero, Functor.map_id] at h1
  exact h1

end CategoryTheory.TensorIdeal

namespace QuantumGroup.OqSL

variable {k : Type*} [Field k] (q : kˣ) (n : ℕ)

/-- The quadratic relation of the exchange operator. -/
theorem vectorExchange_comp_self :
    vectorExchange q n * vectorExchange q n = ((q : k) ^ 2 - 1) • vectorExchange q n +
      (q : k) ^ 2 • (1 : End (vectorComodule q n ⊗ vectorComodule q n)) := by
  have h : vectorExchange q n = ((KazhdanWenzl.endConjAlgEquiv k (wordTwoIso q n)).toAlgHom.comp
      (heckeEnd q n 2)) (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 2)
        ⟨0, Nat.one_pos⟩) := by
    rw [AlgHom.comp_apply]
    exact (KazhdanWenzl.endConjAlgEquiv_apply k _ _).symm
  rw [h, ← map_mul, HeckeAlgebraB.T_mul_self, map_add, map_smul, AlgHom.commutes]
  rfl

open QuantumGroup.FRT in
/-- Every generator of the Hecke algebra multiplies the sign element by `-1` from the left. -/
theorem T_mul_signElt (j : Fin (n - 1)) :
    HeckeAlgebraB.T _ _ j * signElt q n = -signElt q n := by
  refine FRT.wordRep_injective q n (LinearMap.ext fun v => ?_)
  rw [map_mul, map_neg, Module.End.mul_apply, LinearMap.neg_apply, wordRep_signElt, map_smul,
    ← smul_neg]
  refine congrArg (_ • ·) ?_
  refine (congrArg (fun φ => φ (signVec q n))
    (HeckeAlgebraB.TensorRep.rep_T _ _ _ _ _ j)).trans ?_
  exact op_signVec q rfl

open QuantumGroup.FRT in
/-- Every generator of the Hecke algebra multiplies the sign element by `-1` from the right. -/
theorem signElt_mul_T (j : Fin (n - 1)) :
    signElt q n * HeckeAlgebraB.T _ _ j = -signElt q n := by
  refine FRT.wordRep_injective q n (LinearMap.ext fun v => ?_)
  rw [map_mul, map_neg, Module.End.mul_apply, LinearMap.neg_apply, wordRep_signElt,
    wordRep_signElt, ← neg_smul, ← neg_div]
  exact congrArg (fun a => (a / _) • _) (signFn_rep_T q j v)

end QuantumGroup.OqSL

namespace KazhdanWenzl

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- A combination of the identity and an endomorphism of `X ⊗ X` is placed as the same
combination. -/
theorem ePlace_combination (a b c : k) (e : X ⊗ X ⟶ X ⊗ X) {m i : ℕ} (h : i + 2 ≤ m) :
    ePlace (c • (a • 𝟙 (X ⊗ X) - b • e)) m i = c • (a • 𝟙 (lpow X m) - b • ePlace e m i) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [ePlace_last, ePlace_last]
    exact lastTwo_combination a b c e (lpow X i)
  | succ m hm ih =>
    rw [ePlace_succ _ hm, ePlace_succ _ hm, ih]
    have h : ∀ f, f ▷ X = whiskerRightAlgHom k (lpow X m) X f := fun _ => rfl
    rw [h, h]
    exact (map_smul (whiskerRightAlgHom k (lpow X m) X) c _).trans (congrArg (c • ·)
      ((map_sub (whiskerRightAlgHom k (lpow X m) X) _ _).trans (congrArg₂ (· - ·)
        ((map_smul (whiskerRightAlgHom k (lpow X m) X) a _).trans (congrArg (a • ·)
          (id_whiskerRight _ _)))
        (map_smul (whiskerRightAlgHom k (lpow X m) X) b _))))

end KazhdanWenzl

namespace VerlindeSL

variable {q x : ℂˣ} {n : ℕ} (hc : (x : ℂ) ^ n * (q : ℂ) = 1)

/-- The quantum integer `[n]` as a quotient. -/
theorem sum_pivotWeight_eq {q : ℂˣ} {n : ℕ} (hq : (q : ℂ) ^ 2 ≠ 1) :
    ∑ i, pivotWeight q n i =
      ((q : ℂ) ^ n - ((q : ℂ) ^ n)⁻¹) / ((q : ℂ) - (↑q⁻¹ : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hd : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h
    refine hq ?_
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rewrite 1 [h]
    exact inv_mul_cancel₀ hq0
  rw [Units.val_inv_eq_inv_val, eq_div_iff hd, Finset.sum_mul]
  have e : ∀ i : Fin n, pivotWeight q n i * ((q : ℂ) - (q : ℂ)⁻¹) =
      (fun j : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * j) - (q : ℂ) ^ ((n : ℤ) - 2 * (j + 1 : ℕ))) i := by
    intro i
    rw [pivotWeight_eq_zpow, mul_sub, ← zpow_add_one₀ hq0, ← zpow_sub_one₀ hq0]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * j) - (q : ℂ) ^ ((n : ℤ) - 2 * (j + 1 : ℕ))) n,
    Finset.sum_range_sub' (fun j : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * j)), ← zpow_natCast,
    ← zpow_neg]
  congr 2
  ring

/-- The crossing relation of the tilting comodules: `x⁻¹ β - x β⁻¹ = (q - q⁻¹) 𝟙` on `V ⊗ V`. -/
theorem crossing_vectorComodule :
    let V : (tilting q n).FullSubcategory :=
      ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩
    (↑x⁻¹ : ℂ) • ((tiltingBraided hc).braiding V V).hom -
        (x : ℂ) • ((tiltingBraided hc).braiding V V).inv -
        ((q : ℂ) - (↑q⁻¹ : ℂ)) • 𝟙 (V ⊗ V) = 0 := by
  intro V
  let b := (tiltingBraided hc).braiding V V
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hx : (x : ℂ) ≠ 0 := x.ne_zero
  let g : V ⊗ V ⟶ V ⊗ V := ObjectProperty.homMk (OqSL.vectorExchange q n)
  have hb : b.hom = ((x : ℂ) * (↑q⁻¹ : ℂ)) • g :=
    ObjectProperty.hom_ext _ (FDComod.hom_ext (braidMap_vectorComodule_self hc))
  have hg : g ≫ g = ((q : ℂ) ^ 2 - 1) • g + (q : ℂ) ^ 2 • 𝟙 (V ⊗ V) :=
    ObjectProperty.hom_ext _ (OqSL.vectorExchange_comp_self q n)
  have hinv : b.inv = ((↑x⁻¹ : ℂ) * (↑q⁻¹ : ℂ)) • (g - ((q : ℂ) ^ 2 - 1) • 𝟙 (V ⊗ V)) := by
    refine Iso.inv_ext ?_
    rw [hb, Linear.smul_comp, Linear.comp_smul, Preadditive.comp_sub, Linear.comp_smul,
      Category.comp_id, hg, add_sub_cancel_left, smul_smul, smul_smul,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    convert one_smul ℂ (𝟙 (V ⊗ V)) using 2
    field_simp
  change (↑x⁻¹ : ℂ) • b.hom - (x : ℂ) • b.inv - _ = 0
  rw [hb, hinv, smul_smul, smul_smul, smul_sub, smul_smul, ← sub_add, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val]
  have e1 : (x : ℂ)⁻¹ * ((x : ℂ) * (q : ℂ)⁻¹) = (x : ℂ) * ((x : ℂ)⁻¹ * (q : ℂ)⁻¹) := by ring
  have e2 : (x : ℂ) * ((x : ℂ)⁻¹ * (q : ℂ)⁻¹) * ((q : ℂ) ^ 2 - 1) = (q : ℂ) - (q : ℂ)⁻¹ := by
    field_simp
  rw [e1, e2, sub_self, zero_add, sub_self]

/-- The crossing relation of the Verlinde category: `x⁻¹ b - x b⁻¹ - (q - q⁻¹) 𝟙 = 0`. -/
theorem Ver.crossing_vectorObj :
    (↑x⁻¹ : ℂ) • ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom -
        (x : ℂ) • ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).inv -
        ((q : ℂ) - (↑q⁻¹ : ℂ)) • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) = 0 := by
  let _ := tiltingBraided hc
  exact TensorIdeal.crossing_quotient (negligibleIdeal q n) _ _ _ (crossing_vectorComodule hc)

/-- The kink of the vector object is `x v⁻¹` for `v = q ^ (-n)`. -/
theorem Ver.kink_vectorObj :
    (Ver.twist hc).hom.app (Ver.vectorObj q n) =
      ((x : ℂ) * (↑((q ^ n)⁻¹)⁻¹ : ℂ)) • 𝟙 (Ver.vectorObj q n) := by
  rw [inv_inv, Units.val_pow_eq_pow_val]
  exact Ver.twist_app_vectorObj hc

/-- The trace of the twist of the Verlinde category is the quantum trace, for every choice of
duals. -/
theorem Ver.ribbonTrace_twist (hT : RightRigidCategory (tilting q n).FullSubcategory)
    (hR : RightRigidCategory (Ver q n).1) {X : (tilting q n).FullSubcategory} (f : X ⟶ X) :
    @TensorCat.ribbonTrace _ _ _ (Ver.braided hc) hR (Ver.twist hc)
        ((negligibleIdeal q n).quotientFunctor.obj X)
        ((negligibleIdeal q n).quotientFunctor.map f) =
      tiltingTrace X f • 𝟙 (𝟙_ (Ver q n).1) := by
  let _ := tiltingBraided hc
  refine (TensorIdeal.ribbonTrace_natIsoId (negligibleIdeal q n) (tiltingTwist hc) hR f).trans ?_
  rw [ribbonTrace_tiltingTwist hc hT, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id]
  rfl

/-- The dimension of the vector object is `(q ^ n - q ^ (-n)) / (q - q⁻¹)`. -/
theorem Ver.ribbonDim_vectorObj (hT : RightRigidCategory (tilting q n).FullSubcategory)
    (hR : RightRigidCategory (Ver q n).1) (hq : (q : ℂ) ^ 2 ≠ 1) :
    @TensorCat.ribbonDim _ _ _ (Ver.braided hc) hR (Ver.twist hc) (Ver.vectorObj q n) =
      (((q : ℂ) ^ n - ((q : ℂ) ^ n)⁻¹) / ((q : ℂ) - (↑q⁻¹ : ℂ))) • 𝟙 (𝟙_ (Ver q n).1) := by
  let _ := Ver.braided hc
  have h := Ver.ribbonTrace_twist hc hT hR
    (𝟙 (⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ : (tilting q n).FullSubcategory))
  rw [CategoryTheory.Functor.map_id, tiltingTrace_id_vector] at h
  refine h.trans (congrArg (· • 𝟙 (𝟙_ (Ver q n).1)) ?_)
  exact sum_pivotWeight_eq hq

open KazhdanWenzl in
/-- The crossing of two neighbouring strands of a tensor power of the vector object is `x q⁻¹`
times the image of the generator of the Hecke algebra. -/
theorem Ver.ePlace_braiding (h1 : 1 + (q : ℂ) ^ 2 ≠ 0) {m i : ℕ} (hi : i + 2 ≤ m) :
    ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom m i =
      ((x : ℂ) * (↑q⁻¹ : ℂ)) • Ver.wordEnd q n m (OqSL.heckeEnd q n m
        (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ⟨i, by omega⟩)) := by
  rw [Ver.braiding_vectorObj hc h1, ePlace_combination _ _ _ _ hi]
  exact congrArg _ (Ver.wordEnd_heckeEnd_T q n h1 m ⟨i, by omega⟩).symm

open KazhdanWenzl in
/-- **The determinant morphisms**: if `q ^ 2` has order above `n` there are `ν : 𝟙 ⟶ X^n` and
`ν' : X^n ⟶ 𝟙` with `ν ≫ ν' = 𝟙` such that `ν' ≫ ν`, the antisymmetrizer, absorbs every crossing
with the factor `-x q⁻¹`. -/
theorem Ver.exists_det_morphisms (hnl : n < orderOf (q ^ 2)) (h1 : 1 + (q : ℂ) ^ 2 ≠ 0) :
    ∃ (ν : 𝟙_ (Ver q n).1 ⟶ lpow (Ver.vectorObj q n) n)
      (ν' : lpow (Ver.vectorObj q n) n ⟶ 𝟙_ (Ver q n).1),
      ν ≫ ν' = 𝟙 _ ∧ ν' ≫ ν = Ver.wordEnd q n n (OqSL.heckeEnd q n n (FRT.signElt q n)) ∧
        ∀ i, i + 2 ≤ n →
          ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom n i ≫
              ν' ≫ ν = (-((x : ℂ) * (↑q⁻¹ : ℂ))) • (ν' ≫ ν) ∧
            (ν' ≫ ν) ≫
              ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom n i =
              (-((x : ℂ) * (↑q⁻¹ : ℂ))) • (ν' ≫ ν) := by
  obtain ⟨ν, ν', h, h'⟩ := Ver.exists_unit_retract q n hnl
  refine ⟨ν, ν', h, h', fun i hi => ?_⟩
  let W := (Ver.wordEnd q n n).comp (OqSL.heckeEnd q n n)
  let T := HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := n) ⟨i, by omega⟩
  have h' : ν' ≫ ν = W (FRT.signElt q n) := h'
  have hb : ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom n i =
      ((x : ℂ) * (↑q⁻¹ : ℂ)) • W T := Ver.ePlace_braiding hc h1 hi
  have e1 : ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom n i ≫
      ν' ≫ ν = (((x : ℂ) * (↑q⁻¹ : ℂ)) • W T : End _) ≫ W (FRT.signElt q n) :=
    congrArg₂ (· ≫ ·) hb h'
  have e2 : (ν' ≫ ν) ≫
      ePlace ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom n i =
      W (FRT.signElt q n) ≫ (((x : ℂ) * (↑q⁻¹ : ℂ)) • W T : End _) :=
    congrArg₂ (· ≫ ·) h' hb
  have e3 : (-((x : ℂ) * (↑q⁻¹ : ℂ))) • (ν' ≫ ν) =
      ((x : ℂ) * (↑q⁻¹ : ℂ)) • (W (-FRT.signElt q n)) :=
    (neg_smul _ _).trans ((smul_neg _ _).symm.trans (congrArg (_ • ·)
      ((congrArg Neg.neg h').trans (map_neg W _).symm)))
  refine ⟨(e1.trans ((Linear.smul_comp _ _ _ _ _ _).trans ?_)).trans e3.symm,
    (e2.trans ((Linear.comp_smul _ _ _ _ _ _).trans ?_)).trans e3.symm⟩
  · exact congrArg (_ • ·) ((map_mul W (FRT.signElt q n) T).symm.trans
      (congrArg W (OqSL.signElt_mul_T q n _)))
  · exact congrArg (_ • ·) ((map_mul W T (FRT.signElt q n)).symm.trans
      (congrArg W (OqSL.T_mul_signElt q n _)))

end VerlindeSL
