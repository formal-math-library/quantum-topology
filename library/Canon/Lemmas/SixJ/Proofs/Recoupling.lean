/-
Recoupling of three modules of quantum `sl₂`.
-/
import Canon.Lemmas.SixJ.Proofs.Resolution

/-!
# Recoupling

The module `V_d` is mapped to `V_a ⊗ V_b ⊗ V_c` by two trivalent vertices, through `V_a ⊗ V_n` or
through `V_m ⊗ V_c`.  Each morphism of the first kind is a combination of those of the second kind,
in one way only, and the coefficients are the tetrahedral ones divided by two trihedral ones and
multiplied by the quantum dimension of `V_m`.

* `Published3.QuantumSl2.rightTree_eq_sum_iff`: for the modules, when the colours are small.
* `Published3.QuantumSl2.functor_map_rightTree_eq_sum_iff`: in the Verlinde category, for all
  colours of the level.
-/

noncomputable section

universe u

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory
open _root_.QuantumSl2 (TiltingCat VerlindeCat)
open TuraevViro (Admissible theta tet)

variable {k : Type u} [Field k]

section Trees

variable (q : kˣ) {a b c d m n : ℕ}
  (ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt q (j : ℤ) ≠ 0)
  (hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt q (j : ℤ) ≠ 0)
  (hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt q (j : ℤ) ≠ 0)
  (hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt q (j : ℤ) ≠ 0)

/-- The morphism from `V_d` to `V_a ⊗ V_b ⊗ V_c` by two trivalent vertices through `V_a ⊗ V_n`. -/
def rightTree (hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    tiltingWeyl q d hd ⟶ tiltingWeyl q a ha ⊗ tiltingWeyl q b hb ⊗ tiltingWeyl q c hc :=
  weylVertex q ha hn hd ≫ tiltingWeyl q a ha ◁ weylVertex q hb hc hn

/-- The morphism from `V_d` to `V_a ⊗ V_b ⊗ V_c` by two trivalent vertices through `V_m ⊗ V_c`. -/
def leftTree (hm : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    tiltingWeyl q d hd ⟶ tiltingWeyl q a ha ⊗ tiltingWeyl q b hb ⊗ tiltingWeyl q c hc :=
  weylVertex q hm hc hd ≫ weylVertex q ha hb hm ▷ tiltingWeyl q c hc ≫ (α_ _ _ _).hom

end Trees

theorem eq_div_of_mul_div {x y u v C t : k} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : t / y = C * (u / x * (v / y))) : C = x * t / (u * v) := by
  field_simp at h ⊢
  exact h.symm

variable {A : kˣ} {a b c d n r : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hm : ∀ m : Fin r, ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] {F : TiltingCat (A ^ 2) ⥤ D}
  [F.Additive]

/-- A morphism from `V_d` to `V_b ⊗ V_c` is a multiple of the trivalent vertex. -/
theorem Resolves.map_eq (h : Resolves hb hc hm F) (hdr : d < r)
    (f : tiltingWeyl (A ^ 2) d hd ⟶ tiltingWeyl (A ^ 2) b hb ⊗ tiltingWeyl (A ^ 2) c hc) :
    F.map f = if Admissible r b c d then
      ((-1) ^ d * QuantumGroup.qInt (A ^ 2) (d + 1 : ℕ) / theta A b c d) •
        F.map ((f ≫ weylCovertex (A ^ 2) hb hc hd) ≫ weylVertex (A ^ 2) hb hc hd) else 0 := by
  have h1 := congrArg (F.map f ≫ ·) h
  simp only [Category.comp_id, Preadditive.comp_sum, Linear.comp_smul] at h1
  have h2 : ∀ m : Fin r, (m : ℕ) ≠ d → F.map f ≫
      F.map (weylCovertex (A ^ 2) hb hc (hm m) ≫ weylVertex (A ^ 2) hb hc (hm m)) = 0 :=
    fun m h => by
      rw [← F.map_comp, ← Category.assoc, hom_tiltingWeyl_eq_zero h.symm (f ≫ _),
        Limits.zero_comp, F.map_zero]
  rw [Finset.sum_filter, Fintype.sum_eq_single ⟨d, hdr⟩ fun m h => ?_] at h1
  · rw [← h1]
    refine if_congr Iff.rfl ?_ rfl
    rw [← F.map_comp, Category.assoc]
  · rw [h2 m fun h' => h (Fin.ext h'), smul_zero, ite_self]

/-- **Recoupling** in the image of a linear functor that resolves the identities into trivalent
vertices. -/
theorem map_rightTree_eq_sum_iff [F.Linear k]
    (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
    (hw : ∀ {X Y : TiltingCat (A ^ 2)} {f g : X ⟶ Y} (Z : TiltingCat (A ^ 2)),
      F.map f = F.map g → F.map (f ▷ Z) = F.map (g ▷ Z))
    (hab : Resolves ha hb hm F)
    (hmc : ∀ m : Fin r, Admissible r a b m → Resolves (hm m) hc hm F)
    (hd0 : 𝟙 (F.obj (tiltingWeyl (A ^ 2) d hd)) ≠ 0)
    (h₁ : Admissible r b c n) (h₂ : Admissible r a n d) (C : Fin r → k) :
    F.map (rightTree (A ^ 2) ha hb hc hd hn) =
      ∑ m ∈ {m : Fin r | Admissible r a b m ∧ Admissible r m c d},
        C m • F.map (leftTree (A ^ 2) ha hb hc hd (hm m)) ↔
    ∀ m : Fin r, Admissible r a b m → Admissible r m c d →
      C m = (-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * tet A m c d n a b /
        (theta A a b m * theta A m c d) := by
  have hnet : ∀ m : Fin r, Admissible r a b m → Admissible r m c d →
      rightTree (A ^ 2) ha hb hc hd hn ≫ (α_ _ _ _).inv ≫
        weylCovertex (A ^ 2) ha hb (hm m) ▷ tiltingWeyl (A ^ 2) c hc ≫
          weylCovertex (A ^ 2) (hm m) hc hd = (tet A m c d n a b /
            ((-1) ^ d * QuantumGroup.qInt (A ^ 2) (d + 1 : ℕ))) • 𝟙 _ := fun m h3 h4 =>
    (Category.assoc _ _ _).trans (weylNetwork_eq_tet hq h3 h4 h₁ h₂)
  constructor
  · intro h m h3 h4
    have h5 := congrArg (· ≫ F.map ((α_ _ _ _).inv ≫
      weylCovertex (A ^ 2) ha hb (hm m) ▷ tiltingWeyl (A ^ 2) c hc ≫
        weylCovertex (A ^ 2) (hm m) hc hd)) h
    have h6 : ∀ m' : Fin r, leftTree (A ^ 2) ha hb hc hd (hm m') ≫
        (α_ _ _ _).inv ≫ weylCovertex (A ^ 2) ha hb (hm m) ▷ tiltingWeyl (A ^ 2) c hc ≫
          weylCovertex (A ^ 2) (hm m) hc hd = weylVertex (A ^ 2) (hm m') hc hd ≫
        (weylVertex (A ^ 2) ha hb (hm m') ≫ weylCovertex (A ^ 2) ha hb (hm m)) ▷
          tiltingWeyl (A ^ 2) c hc ≫ weylCovertex (A ^ 2) (hm m) hc hd := fun m' => by
      simp only [leftTree, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
    simp only [Preadditive.sum_comp, Linear.smul_comp, ← F.map_comp, hnet m h3 h4, h6] at h5
    rw [Finset.sum_eq_single m (fun m' _ hne => ?_) fun h' =>
      (h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩)).elim] at h5
    · rw [weylVertex_comp_weylCovertex_eq hq h3, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul,
        weylVertex_comp_weylCovertex_eq hq h4] at h5
      simp only [F.map_smul, F.map_id, smul_smul] at h5
      exact eq_div_of_mul_div (dim_ne_zero hq h3.2.2.1) (dim_ne_zero hq h₂.2.2.1)
        (theta_ne_zero hq h3) (theta_ne_zero hq h4) (smul_left_injective k hd0 h5)
    · rw [hom_tiltingWeyl_eq_zero (fun e => hne (Fin.ext e)) (_ ≫ _),
        MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, F.map_zero,
        smul_zero]
  · intro h
    have h0 : F.map (𝟙 (tiltingWeyl (A ^ 2) a ha ⊗ tiltingWeyl (A ^ 2) b hb) ▷
        tiltingWeyl (A ^ 2) c hc) = ∑ m ∈ {m : Fin r | Admissible r a b m},
          ((-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) / theta A a b m) •
            F.map ((weylCovertex (A ^ 2) ha hb (hm m) ≫ weylVertex (A ^ 2) ha hb (hm m)) ▷
              tiltingWeyl (A ^ 2) c hc) := by
      refine (hw (g := ∑ m ∈ {m : Fin r | Admissible r a b m},
        ((-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) / theta A a b m) •
          weylCovertex (A ^ 2) ha hb (hm m) ≫ weylVertex (A ^ 2) ha hb (hm m)) _ ?_).trans ?_
      · rw [F.map_id, F.map_sum, ← hab]
        exact Finset.sum_congr rfl fun m _ => (F.map_smul _ _).symm
      · rw [sum_whiskerRight, F.map_sum]
        exact Finset.sum_congr rfl fun m _ => by
          rw [MonoidalLinear.smul_whiskerRight, F.map_smul]
    have h1 := congrArg (fun z => F.map (rightTree (A ^ 2) ha hb hc hd hn ≫ (α_ _ _ _).inv) ≫ z ≫
        F.map (α_ _ _ _).hom) h0
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      ← F.map_comp, id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at h1
    rw [h1, ← Finset.filter_filter]
    refine (Finset.sum_congr rfl fun m h3 => ?_).trans (Finset.sum_filter _ _).symm
    replace h3 := (Finset.mem_filter.1 h3).2
    have h4 : F.map (rightTree (A ^ 2) ha hb hc hd hn ≫ (α_ _ _ _).inv ≫
          weylCovertex (A ^ 2) ha hb (hm m) ▷ tiltingWeyl (A ^ 2) c hc) =
        if Admissible r m c d then (tet A m c d n a b / theta A m c d) •
          F.map (weylVertex (A ^ 2) (hm m) hc hd) else 0 := by
      rw [(hmc m h3).map_eq (hd := hd) (by have := h₂.2.2.1; omega)]
      refine ite_congr rfl (fun h4 => ?_) fun _ => rfl
      have h6 := congrArg (· ≫ weylVertex (A ^ 2) (hm m) hc hd) (hnet m h3 h4)
      simp only [Category.assoc, Linear.smul_comp, Category.id_comp] at h6 ⊢
      rw [h6, F.map_smul, smul_smul, div_mul_div_comm, mul_comm (theta A m c d),
        mul_div_mul_left _ _ (dim_ne_zero hq h₂.2.2.1)]
    have h5 := congrArg (· ≫ F.map (weylVertex (A ^ 2) ha hb (hm m) ▷ tiltingWeyl (A ^ 2) c hc ≫
      (α_ _ _ _).hom)) h4
    simp only [← F.map_comp, Category.assoc] at h5
    simp only [comp_whiskerRight, Category.assoc]
    rw [h5]
    split_ifs with h6
    · rw [h m h3 h6, Linear.smul_comp, smul_smul, div_mul_div_comm, ← F.map_comp, leftTree]
    · rw [Limits.zero_comp, smul_zero]

end

/-- **Recoupling** of three modules of small colours: the coefficients are the tetrahedral ones and
no others. -/
theorem rightTree_eq_sum_iff
    (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
    (habc : a + b + c + 1 < r) (h₁ : Admissible r b c n) (h₂ : Admissible r a n d)
    (C : Fin r → k) :
    rightTree (A ^ 2) ha hb hc hd hn =
      ∑ m ∈ {m : Fin r | Admissible r a b m ∧ Admissible r m c d},
        C m • leftTree (A ^ 2) ha hb hc hd (hm m) ↔
    ∀ m : Fin r, Admissible r a b m → Admissible r m c d →
      C m = (-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * tet A m c d n a b /
        (theta A a b m * theta A m c d) :=
  map_rightTree_eq_sum_iff (F := 𝟭 (TiltingCat (A ^ 2))) hq (fun Z h => congrArg (· ▷ Z) h)
    (resolves_id hq (by omega)) (fun m h => resolves_id hq (by have := h.2.2.2.1; omega))
    (id_tiltingWeyl_ne_zero (hn := hd)) h₁ h₂ C

/-- **Recoupling** in the Verlinde category, for all colours of the level: the coefficients are the
tetrahedral ones and no others. -/
theorem functor_map_rightTree_eq_sum_iff (hr : 2 ≤ r) (hA : IsPrimitiveRoot ((A : k) ^ 4) r)
    (h₁ : Admissible r b c n) (h₂ : Admissible r a n d) (C : Fin r → k) :
    (VerlindeCat.functor A).map (rightTree (A ^ 2) ha hb hc hd hn) =
      ∑ m ∈ {m : Fin r | Admissible r a b m ∧ Admissible r m c d},
        C m • (VerlindeCat.functor A).map (leftTree (A ^ 2) ha hb hc hd (hm m)) ↔
    ∀ m : Fin r, Admissible r a b m → Admissible r m c d →
      C m = (-1) ^ (m : ℕ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * tet A m c d n a b /
        (theta A a b m * theta A m c d) := by
  have : (VerlindeCat.functor A).Additive :=
    inferInstanceAs ((_root_.QuantumSl2.tiltingNegligibleIdeal A).quotientFunctor.Additive)
  have : (VerlindeCat.functor A).Linear k :=
    inferInstanceAs ((_root_.QuantumSl2.tiltingNegligibleIdeal A).quotientFunctor.Linear k)
  exact map_rightTree_eq_sum_iff (qInt_ne_zero_of_isPrimitiveRoot hr hA)
    (fun Z h => congrArg (· ▷ (VerlindeCat.functor A).obj Z) h)
    (resolves_functor hr hA h₂.1 h₁.1) (fun m h => resolves_functor hr hA h.2.2.1 h₁.2.1)
    (id_functor_obj_ne_zero hr hA h₂.2.2.1) h₁ h₂ C

end Published3.QuantumSl2
