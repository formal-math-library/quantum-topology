/-
The resolution of the identity of a tensor product of modules of quantum `sl₂` by trivalent
vertices.
-/
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.SixJ.Proofs.NetworkValue

/-!
# The resolution of the identity by trivalent vertices

The identity of `V_a ⊗ V_b` is the sum over the colours `m` of the composites of the two trivalent
vertices of the colours `a`, `b` and `m`, each divided by its trihedral coefficient and multiplied
by the quantum dimension of `V_m`.  This holds for the modules themselves when `a` and `b` are
small, and in the Verlinde category for all colours of the level.

* `Published3.QuantumSl2.resolves_id`
* `Published3.QuantumSl2.resolves_functor`
-/

noncomputable section

universe u

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory
open _root_.QuantumSl2 (TiltingCat LusztigModule WeightModuleB VerlindeCat)
open TuraevViro (Admissible theta)

variable {k : Type u} [Field k]

section General

variable {q : kˣ}

/-- The matrix of a morphism of tilting modules. -/
def matrixOf (X Y : TiltingCat q) : (X ⟶ Y) →+ Matrix Y.obj.obj.ι X.obj.obj.ι k where
  toFun f := f.hom.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A module is the direct sum of orthogonal summands whose dimensions add up to its own. -/
theorem sum_comp_eq_id {ι : Type*} [Fintype ι] {X : TiltingCat q} {Y : ι → TiltingCat q}
    {i : ∀ s, Y s ⟶ X} {p : ∀ s, X ⟶ Y s} (h : ∀ s, i s ≫ p s = 𝟙 (Y s))
    (h0 : ∀ s t, s ≠ t → i s ≫ p t = 0)
    (hcard : ∑ s, Fintype.card (Y s).obj.obj.ι = Fintype.card X.obj.obj.ι) :
    ∑ s, p s ≫ i s = 𝟙 X := by
  classical
  let P : Matrix (Σ s, (Y s).obj.obj.ι) X.obj.obj.ι k := fun x y => matrixOf _ _ (p x.1) x.2 y
  let I : Matrix X.obj.obj.ι (Σ s, (Y s).obj.obj.ι) k := fun y x => matrixOf _ _ (i x.1) y x.2
  have hPI : P * I = 1 := by
    ext ⟨s, x⟩ ⟨t, y⟩
    have h1 : (P * I) ⟨s, x⟩ ⟨t, y⟩ = matrixOf _ _ (i t ≫ p s) x y := rfl
    rw [h1]
    by_cases hst : t = s
    · subst hst
      rw [h]
      change (1 : Matrix _ _ k) x y = _
      simp [Matrix.one_apply]
    · rw [h0 t s hst, map_zero, Matrix.one_apply_ne fun e => hst (congrArg Sigma.fst e).symm]
      rfl
  have hIP : I * P = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by
    rw [Fintype.card_sigma, hcard])).1 hPI
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  change matrixOf _ _ (∑ s, p s ≫ i s) = 1
  rw [map_sum, ← hIP]
  ext x y
  rw [Matrix.sum_apply]
  exact (Fintype.sum_sigma fun z : Σ s, (Y s).obj.obj.ι => I x z * P z y).symm

/-- The dimensions of the summands of `V_a ⊗ V_b` add up. -/
theorem sum_dim (a b : ℕ) :
    ∑ p : Fin (min a b + 1), (a + b - 2 * p + 1) = (a + 1) * (b + 1) := by
  have h (t : ℕ) (ht : t ≤ min a b + 1) :
      ∑ p ∈ Finset.range t, (a + b - 2 * p + 1) = t * (a + b + 2 - t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 2 * t ≤ a + b by omega)
      rw [hc, show 2 * t + c - 2 * t + 1 = c + 1 by omega,
        show 2 * t + c + 2 - t = t + c + 2 by omega,
        show 2 * t + c + 2 - (t + 1) = t + c + 1 by omega]
      ring
  rw [Fin.sum_univ_eq_sum_range fun p => a + b - 2 * p + 1, h _ le_rfl]
  rcases le_total a b with h1 | h1
  · rw [min_eq_left h1, show a + b + 2 - (a + 1) = b + 1 by omega]
  · rw [min_eq_right h1, show a + b + 2 - (b + 1) = a + 1 by omega, mul_comm]

/-- There are no nonzero morphisms between modules of different highest weights. -/
theorem hom_tiltingWeyl_eq_zero {m n : ℕ} (h : m ≠ n)
    {hm : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    (f : tiltingWeyl q m hm ⟶ tiltingWeyl q n hn) : f = 0 :=
  ObjectProperty.hom_ext _
    (LusztigModule.hom_ext (_root_.QuantumSl2.hom_weylModule_eq_zero h hm hn f.hom.1))

/-- The modules `V_n` are not zero. -/
theorem id_tiltingWeyl_ne_zero {n : ℕ}
    {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0} :
    𝟙 (tiltingWeyl q n hn) ≠ 0 := fun h =>
  one_ne_zero (congrFun (congrFun (congrArg (matrixOf _ _) h) (0 : Fin (n + 1))) (0 : Fin (n + 1)))

end General

variable {A : kˣ} {a b c r : ℕ}

section Coefficients

variable (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
include hq

/-- The quantum factorials below the level do not vanish. -/
theorem qFactorial_ne_zero_of_lt {n : ℕ} (hn : n < r) : QuantumGroup.qFactorial (A ^ 2) n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj => by
    have := hq (j + 1) j.succ_pos (by have := Finset.mem_range.1 hj; omega)
    exact_mod_cast this

/-- The trihedral coefficients of the admissible triples do not vanish. -/
theorem theta_ne_zero (h : Admissible r a b c) : theta A a b c ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7⟩ := h
  have hf := fun {n : ℕ} (hn : n < r) => qFactorial_ne_zero_of_lt hq hn
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hf (by omega))) (hf (by omega))) (hf (by omega)))
      (hf (by omega))) (mul_ne_zero (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega)))

/-- The quantum dimensions of the colours of the level do not vanish. -/
theorem dim_ne_zero {n : ℕ} (hn : n + 2 ≤ r) :
    (-1 : k) ^ n * QuantumGroup.qInt (A ^ 2) (n + 1 : ℕ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hq _ n.succ_pos hn)

end Coefficients

variable (ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
  (hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
  (hm : ∀ m : Fin r, ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)

/-- The functor `F` resolves the identity of `V_a ⊗ V_b` into trivalent vertices. -/
def Resolves {D : Type*} [Category* D] [Preadditive D] [Linear k D] (F : TiltingCat (A ^ 2) ⥤ D) :
    Prop :=
  ∑ m ∈ {m : Fin r | Admissible r a b m},
    ((-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) / theta A a b m) •
      F.map (weylCovertex (A ^ 2) ha hb (hm m) ≫ weylVertex (A ^ 2) ha hb (hm m)) = 𝟙 _

variable {ha hb hm}

/-- **The resolution of the identity** of `V_a ⊗ V_b` by trivalent vertices, for two small
colours. -/
theorem resolves_id (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
    (hab : a + b + 1 < r) : Resolves ha hb hm (𝟭 (TiltingCat (A ^ 2))) := by
  let e : Fin (min a b + 1) → Fin r := fun p => ⟨a + b - 2 * p, by omega⟩
  have he : Function.Injective e := fun p p' h => Fin.ext (by
    have h1 := congrArg Fin.val h
    simp only [e] at h1
    omega)
  have had : ∀ p, Admissible r a b (e p) := fun p => by
    simp only [Admissible, Nat.even_iff, e]
    omega
  have h1 := sum_comp_eq_id (q := A ^ 2) (ι := Fin (min a b + 1))
    (X := tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb)
    (Y := fun p => tiltingWeyl (A ^ 2) (e p) (hm (e p)))
    (i := fun p => weylVertex (A ^ 2) ha hb (hm (e p)))
    (p := fun p => ((-1) ^ (e p : ℕ) * QuantumGroup.qInt (A ^ 2) (e p + 1 : ℕ) /
      theta A a b (e p)) • weylCovertex (A ^ 2) ha hb (hm (e p)))
    (fun p => ?_) (fun p p' h => ?_) ?_
  · refine Eq.trans ?_ h1
    have hS : (Finset.univ.filter fun m : Fin r => Admissible r a b m) =
        Finset.univ.image e := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h => ?_, fun ⟨p, hp⟩ => hp ▸ had p⟩
      simp only [Admissible, Nat.even_iff] at h
      exact ⟨⟨(a + b - m) / 2, by omega⟩, Fin.ext (by simp only [e]; omega)⟩
    rw [hS, Finset.sum_image he.injOn]
    exact Finset.sum_congr rfl fun p _ => (Linear.smul_comp _ _ _ _ _ _).symm
  · rw [Linear.comp_smul, weylVertex_comp_weylCovertex_eq hq (had p), smul_smul,
      div_mul_div_cancel₀ (theta_ne_zero hq (had p)), div_self (dim_ne_zero hq (had p).2.2.1),
      one_smul]
  · exact hom_tiltingWeyl_eq_zero (fun h' => h (he (Fin.ext h'))) _
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => Fintype.card_fin _) ((sum_dim a b).trans ?_)
    exact ((Fintype.card_prod (Fin (a + 1)) (Fin (b + 1))).trans
      (congrArg₂ _ (Fintype.card_fin _) (Fintype.card_fin _))).symm

section Level

variable (hr : 2 ≤ r) (hA : IsPrimitiveRoot ((A : k) ^ 4) r)
include hr hA

/-- The quantum integers below the level do not vanish. -/
theorem qInt_ne_zero_of_isPrimitiveRoot (j : ℕ) (h0 : 0 < j) (hj : j < r) :
    QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0 :=
  _root_.QuantumSl2.qInt_sq_ne_zero_of_lt hr hA hj j h0 le_rfl

/-- The simple objects of the Verlinde category are not zero. -/
theorem id_functor_obj_ne_zero (h : a + 2 ≤ r) :
    𝟙 ((VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha)) ≠ 0 := by
  have h1 := VerlindeCat.id_weylSeq_ne_zero hr hA (r - 2) (by omega) ⟨a, by omega⟩
  rwa [VerlindeCat.weylSeq_eq hr hA (show a < r by omega)
    (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero ha)] at h1

/-- The fusion rules of the Verlinde category. -/
theorem finrank_functor {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
    (ha' : a + 2 ≤ r) (hb' : b + 2 ≤ r) (hc' : c + 2 ≤ r) :
    Module.finrank k ((VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) c hc) ⟶
      (VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb)) =
      if Admissible r a b c then 1 else 0 := by
  have h1 := VerlindeCat.finrank_hom_weylSeq_tensor hr hA (r - 2) (by omega) a b c (by omega)
    (by omega) (by omega)
  rw [VerlindeCat.weylSeq_eq hr hA (n := a) (by omega)
    (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero ha),
    VerlindeCat.weylSeq_eq hr hA (n := b) (by omega)
    (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero hb),
    VerlindeCat.weylSeq_eq hr hA (n := c) (by omega)
    (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero hc)] at h1
  refine Eq.trans h1 (if_congr ?_ rfl rfl)
  simp only [Admissible, Nat.even_iff]
  omega

/-- **The resolution of the identity** of `V_a ⊗ V_b` by trivalent vertices in the Verlinde
category, for all colours of the level. -/
theorem resolves_functor (ha' : a + 2 ≤ r) (hb' : b + 2 ≤ r) :
    Resolves ha hb hm (VerlindeCat.functor A) := by
  have hq := qInt_ne_zero_of_isPrimitiveRoot hr hA
  let P : (VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb) ⟶
      (VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb) :=
    ∑ m ∈ {m : Fin r | Admissible r a b m},
      ((-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) / theta A a b m) •
        (VerlindeCat.functor A).map
          (weylCovertex (A ^ 2) ha hb (hm m) ≫ weylVertex (A ^ 2) ha hb (hm m))
  change P = 𝟙 _
  have : (VerlindeCat.functor A).Additive :=
    inferInstanceAs ((_root_.QuantumSl2.tiltingNegligibleIdeal A).quotientFunctor.Additive)
  have : (VerlindeCat.functor A).Linear k :=
    inferInstanceAs ((_root_.QuantumSl2.tiltingNegligibleIdeal A).quotientFunctor.Linear k)
  have key : ∀ (n : Fin r), (n : ℕ) + 2 ≤ r →
      ∀ g : (VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) n (hm n)) ⟶
        (VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb),
        g ≫ P = g := by
    intro n hn g
    have hf := finrank_functor (ha := ha) (hb := hb) (hc := hm n) hr hA ha' hb' hn
    split_ifs at hf with had
    · have hv : (VerlindeCat.functor A).map (weylVertex (A ^ 2) ha hb (hm n)) ≫
          (VerlindeCat.functor A).map (weylCovertex (A ^ 2) ha hb (hm n)) =
            (theta A a b n / ((-1) ^ (n : ℕ) * QuantumGroup.qInt (A ^ 2) (n + 1 : ℕ))) • 𝟙 _ := by
        rw [← Functor.map_comp, weylVertex_comp_weylCovertex_eq hq had, Functor.map_smul,
          CategoryTheory.Functor.map_id]
      have hv0 : (VerlindeCat.functor A).map (weylVertex (A ^ 2) ha hb (hm n)) ≠ 0 := fun h0 => by
        rw [h0, Limits.zero_comp] at hv
        exact smul_ne_zero (div_ne_zero (theta_ne_zero hq had) (dim_ne_zero hq hn))
          (id_functor_obj_ne_zero hr hA hn) hv.symm
      obtain ⟨x, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hv0).1 hf g
      rw [Linear.smul_comp, Preadditive.comp_sum, Finset.sum_eq_single n (fun m _ hne => ?_)
        fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ n, had⟩)).elim, Linear.comp_smul,
        Functor.map_comp, ← Category.assoc, hv, Linear.smul_comp, Category.id_comp, smul_smul,
        smul_smul, mul_assoc, div_mul_div_cancel₀ (theta_ne_zero hq had),
        div_self (dim_ne_zero hq hn), mul_one]
      rw [Linear.comp_smul, ← Functor.map_comp, ← Category.assoc,
        hom_tiltingWeyl_eq_zero (fun e => hne (Fin.ext e).symm) (_ ≫ _), Limits.zero_comp,
        Functor.map_zero, smul_zero]
    · have hfin := VerlindeCat.finite_hom_weylSeq hr hA (r - 2) (by omega) n (by omega)
        ((VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb))
      rw [VerlindeCat.weylSeq_eq hr hA n.2
        (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero (hm n))] at hfin
      have := (Module.finrank_zero_iff (R := k)).1 hf
      exact Subsingleton.elim _ _
  obtain ⟨J, _, n, u, v, hn, huv⟩ := VerlindeCat.exists_sum_comp_eq_id hr hA
    ((VerlindeCat.functor A).obj (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb))
  have h1 : ∀ j, v j ≫ P = v j := fun j => by
    have h2 := VerlindeCat.weylSeq_eq hr hA (n := n j) (by have := hn j; omega)
      (_root_.QuantumSl2.isTilting_weyl_of_qInt_ne_zero (hm ⟨n j, by have := hn j; omega⟩))
    have h3 : ∀ {X Y : VerlindeCat A} (e : X = Y) (w : X ⟶ _), (∀ g : Y ⟶ _, g ≫ P = g) →
        w ≫ P = w := by
      rintro X _ rfl w h
      exact h w
    exact h3 h2 (v j) (key ⟨n j, by have := hn j; omega⟩ (hn j))
  calc P = 𝟙 _ ≫ P := (Category.id_comp P).symm
    _ = ∑ j, u j ≫ v j := by
      rw [← huv, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, h1]
    _ = 𝟙 _ := huv

end Level

end Published3.QuantumSl2
