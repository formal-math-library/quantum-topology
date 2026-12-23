/-
The braiding of a Weyl module with itself on each of its channels.
-/
import Canon.Lemmas.QuantumSl2.BraidingWeyl
import Canon.Lemmas.QuantumSl2.TiltingFunctor
import Canon.QuantumSl2.WeylObject

/-!
# The braiding of `V_a` with itself on the channel `V_(2 a - 2 j)`

A morphism `V_(2 a - 2 j) ⟶ V_a ⊗ V_a` of weight modules is given by the image of the highest
weight vector, a combination `∑ xᵢ vᵢ ⊗ v_(j-i)` killed by `E`. The equation `E x = 0` fixes
the ratio `x_j / x₀ = (-1) ^ j q ^ -(j (a - j + 1))`, and the R-matrix sends the term `v_j ⊗ v₀`
alone to `v₀ ⊗ v_j`. So the braiding is `(-1) ^ j s ^ (a ^ 2 - 4 a j + 2 j ^ 2 - 2 j)` there.

* `QuantumSl2.WeightModuleB.hom_ext_of_weyl`: a morphism out of a Weyl module into a product of
  two Weyl modules is fixed by one coefficient.
* `QuantumSl2.WeightModuleB.comp_eq_channelScalar_smul`: the scalar of the braiding on a channel.
* `QuantumSl2.VerlindeCat.comp_braiding_weyl_self`: the same in the Verlinde category.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace WeightModuleB

/-- Morphisms out of the Weyl module `V_c` agree if they agree on its highest weight vector, when
`[1], …, [c]` do not vanish. -/
theorem hom_ext_of_weyl {c : ℕ} (hc : ∀ i : ℕ, 1 ≤ i → i ≤ c → qInt q (i : ℤ) ≠ 0)
    {T : WeightModuleB q} {f g : weylModule q c ⟶ T}
    (h : ∀ p, f.1 p (0 : Fin (c + 1)) = g.1 p (0 : Fin (c + 1))) : f = g := by
  apply hom_ext
  ext p i
  obtain ⟨i, hi⟩ := i
  induction i generalizing p with
  | zero => exact h p
  | succ i ih =>
    have key : ∀ u : weylModule q c ⟶ T,
        u.1 p ⟨i + 1, hi⟩ * qInt q ((i : ℤ) + 1) = ∑ r, T.F p r * u.1 r ⟨i, by omega⟩ := fun u => by
      let i₀ : (weylModule q c).ι := (⟨i, by omega⟩ : Fin (c + 1))
      have hF := congrFun (congrFun (hom_mul_F u) p) i₀
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (show (weylModule q c).ι from (⟨i + 1, hi⟩ : Fin (c + 1)))
          (fun r _ hr => by
          have hz : (weylModule q c).F r i₀ = 0 :=
            if_neg fun e => hr (Fin.ext e)
          rw [hz, mul_zero]) (fun e => absurd (Finset.mem_univ _) e)] at hF
      have h1 : (weylModule q c).F (show (weylModule q c).ι from (⟨i + 1, hi⟩ : Fin (c + 1)))
          i₀ = qInt q ((i : ℤ) + 1) := if_pos rfl
      rw [h1] at hF
      exact hF
    have h0 := hc (i + 1) (by omega) (by omega)
    rw [Nat.cast_succ] at h0
    refine mul_right_cancel₀ h0 ((key f).trans (Eq.trans ?_ (key g).symm))
    exact Finset.sum_congr rfl fun r _ => by rw [ih r]

/-- The coefficient of `v_i ⊗ v_(j-i)` in a highest weight vector times that of `E`: the relation
between two neighbouring coefficients. -/
theorem channel_step {a c j : ℕ} (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j)
    (f : weylModule q c ⟶ tensorObj (weylModule q a) (weylModule q a)) {i : ℕ} (hi : i < j)
    (_ : j ≤ a) :
    f.1 ((⟨i + 1, by omega⟩ : Fin (a + 1)), (⟨j - (i + 1), by omega⟩ : Fin (a + 1)))
        (0 : Fin (c + 1)) *
      (qInt q ((a : ℤ) - i) * ((q ^ ((a : ℤ) - 2 * j + 2 * i + 2) : kˣ) : k)) +
      f.1 ((⟨i, by omega⟩ : Fin (a + 1)), (⟨j - i, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) *
        qInt q ((a : ℤ) - j + i + 1) = 0 := by
  let V := weylModule q a
  let x₀ : V.ι := (⟨i, by omega⟩ : Fin (a + 1))
  let x₁ : V.ι := (⟨i + 1, by omega⟩ : Fin (a + 1))
  let y₀ : V.ι := (⟨j - i, by omega⟩ : Fin (a + 1))
  let y₁ : V.ι := (⟨j - (i + 1), by omega⟩ : Fin (a + 1))
  let o : (weylModule q c).ι := (0 : Fin (c + 1))
  have hE := congrFun (congrFun (hom_mul_E f) ((x₀, y₁) : (tensorObj V V).ι)) o
  rw [Matrix.mul_apply, Matrix.mul_apply] at hE
  have hE0 : ∀ r, f.1 ((x₀, y₁) : (tensorObj V V).ι) r * (weylModule q c).E r o = 0 := fun r =>
    mul_eq_zero_of_right _ (weylModule_E_apply_zero q c r)
  replace hE := (Finset.sum_eq_zero fun r _ => hE0 r).symm.trans hE
  change 0 = ∑ p : V.ι × V.ι, (tensorObj V V).E (x₀, y₁) p * f.1 p o at hE
  rw [Fintype.sum_prod_type] at hE
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply] at hE
  have e1 : ∀ r : V.ι, V.E x₀ r = if r = x₁ then qInt q ((a : ℤ) - i) else 0 := fun r =>
    if_congr ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩ rfl rfl
  have e2 : ∀ r : V.ι, V.E y₁ r =
      if r = y₀ then qInt q ((a : ℤ) - j + i + 1) else 0 := fun r => by
    refine if_congr ⟨fun e => Fin.ext ?_, fun e => ?_⟩ ?_ rfl
    · change Fin.val r = j - (i + 1) + 1 at e
      show Fin.val r = j - i
      omega
    · have : Fin.val r = j - i := congrArg Fin.val e
      show Fin.val r = j - (i + 1) + 1
      omega
    show qInt q ((a : ℤ) - ((j - (i + 1) : ℕ) : ℤ)) = _
    congr 1
    push_cast [Nat.cast_sub (by omega : i + 1 ≤ j)]
    ring
  have e3 : ∀ r : V.ι, V.K y₁ r =
      if r = y₁ then ((q ^ ((a : ℤ) - 2 * j + 2 * i + 2) : kˣ) : k) else 0 := fun r => by
    rw [K_apply]
    refine if_congr eq_comm ?_ rfl
    congr 2
    show (a : ℤ) - 2 * ((j - (i + 1) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub (by omega : i + 1 ≤ j)]
    ring
  simp only [e1, e2, e3, Matrix.one_apply, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
    mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hE
  linear_combination -hE

/-- In a highest weight vector of `V_a ⊗ V_a` the last coefficient is the first one times
`(-1) ^ j q ^ -(j (a - j + 1))`. -/
theorem channel_last {a c j : ℕ} (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (hja : j ≤ a)
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt q (i : ℤ) ≠ 0)
    (f : weylModule q c ⟶ tensorObj (weylModule q a) (weylModule q a)) :
    f.1 ((⟨j, by omega⟩ : Fin (a + 1)), (0 : Fin (a + 1))) (0 : Fin (c + 1)) =
      (-1) ^ j * ((q ^ (-((j : ℤ) * ((a : ℤ) - j + 1))) : kˣ) : k) *
        f.1 ((0 : Fin (a + 1)), (⟨j, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) := by
  let x : ℕ → k := fun i => if h : i ≤ j then
    f.1 ((⟨i, by omega⟩ : Fin (a + 1)), (⟨j - i, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) else 0
  let A : ℕ → k := fun t => qInt q ((a : ℤ) - t)
  let B : ℕ → k := fun t => qInt q ((a : ℤ) - j + t + 1)
  let e : ℕ → ℤ := fun i => (i : ℤ) * ((a : ℤ) - 2 * j) + i * (i + 1)
  have main : ∀ i ≤ j, x i * (∏ t ∈ Finset.range i, A t) * ((q ^ e i : kˣ) : k) =
      (-1) ^ i * (∏ t ∈ Finset.range i, B t) * x 0 := by
    intro i
    induction i with
    | zero => intro _; simp [e]
    | succ i ih =>
      intro hi
      have hs := channel_step hc f (show i < j by omega) hja
      have he : ((q ^ e (i + 1) : kˣ) : k) =
          ((q ^ e i : kˣ) : k) * ((q ^ ((a : ℤ) - 2 * j + 2 * i + 2) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [e]
        push_cast
        ring
      have ih' := ih (by omega)
      simp only [x, dif_pos hi, dif_pos (show i ≤ j by omega), dif_pos (Nat.zero_le j)] at ih' ⊢
      rw [Finset.prod_range_succ, Finset.prod_range_succ, he, pow_succ]
      simp only [A, B] at ih' ⊢
      linear_combination (∏ t ∈ Finset.range i, qInt q ((a : ℤ) - t)) * ((q ^ e i : kˣ) : k) * hs -
        qInt q ((a : ℤ) - j + i + 1) * ih'
  have hAB : ∏ t ∈ Finset.range j, B t = ∏ t ∈ Finset.range j, A t := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    simp only [A, B]
    congr 1
    push_cast [Nat.cast_sub (by omega : t + 1 ≤ j), Nat.sub_sub,
      Nat.cast_sub (by omega : 1 + t ≤ j)]
    ring
  have hA : ∏ t ∈ Finset.range j, A t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => by
    have ht' := Finset.mem_range.mp ht
    simp only [A]
    rw [← Nat.cast_sub (by omega : t ≤ a)]
    exact hne _ (by omega) (by omega)
  have hm := main j le_rfl
  rw [hAB] at hm
  have he : e j = (j : ℤ) * ((a : ℤ) - j + 1) := by simp only [e]; ring
  have hx : x j * ((q ^ e j : kˣ) : k) = (-1) ^ j * x 0 :=
    mul_right_cancel₀ hA (by linear_combination hm)
  have hxj : x j = f.1 ((⟨j, by omega⟩ : Fin (a + 1)), (0 : Fin (a + 1))) (0 : Fin (c + 1)) := by
    simp [x]
  have hx0 : x 0 = f.1 ((0 : Fin (a + 1)), (⟨j, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) := by
    simp [x]
  rw [← hxj, ← hx0, zpow_neg, Units.val_inv_eq_inv_val, ← he]
  field_simp
  linear_combination hx

/-- Morphisms `V_(2 a - 2 j) ⟶ V_a ⊗ V_a` agree if their coefficients at `v₀ ⊗ v_j` do. -/
theorem channel_ext {a c j : ℕ} (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (hja : j ≤ a)
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt q (i : ℤ) ≠ 0)
    (hne' : ∀ i : ℕ, 1 ≤ i → i ≤ c → qInt q (i : ℤ) ≠ 0)
    {f g : weylModule q c ⟶ tensorObj (weylModule q a) (weylModule q a)}
    (h : f.1 ((0 : Fin (a + 1)), (⟨j, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) =
      g.1 ((0 : Fin (a + 1)), (⟨j, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1))) : f = g := by
  refine hom_ext_of_weyl hne' fun p => ?_
  obtain ⟨x, y⟩ := p
  have hsum : ∀ u : weylModule q c ⟶ tensorObj (weylModule q a) (weylModule q a),
      u.1 (x, y) (0 : Fin (c + 1)) ≠ 0 → x.val + y.val = j := fun u hu => by
    have hw : ((a : ℤ) - 2 * (x.val : ℤ)) + ((a : ℤ) - 2 * (y.val : ℤ)) =
        (c : ℤ) - 2 * ((0 : ℕ) : ℤ) := hom_wt u hu
    omega
  by_cases hxy : x.val + y.val = j
  · have key : ∀ i (hi : i ≤ j),
        f.1 ((⟨i, by omega⟩ : Fin (a + 1)), (⟨j - i, by omega⟩ : Fin (a + 1)))
          (0 : Fin (c + 1)) =
        g.1 ((⟨i, by omega⟩ : Fin (a + 1)), (⟨j - i, by omega⟩ : Fin (a + 1)))
          (0 : Fin (c + 1)) := by
      intro i
      induction i with
      | zero => intro _; exact h
      | succ i ih =>
        intro hi
        have hf := channel_step hc f (show i < j by omega) hja
        have hg := channel_step hc g (show i < j by omega) hja
        rw [ih (by omega)] at hf
        have hz : qInt q ((a : ℤ) - i) * ((q ^ ((a : ℤ) - 2 * j + 2 * i + 2) : kˣ) : k) ≠ 0 := by
          refine mul_ne_zero ?_ (Units.ne_zero _)
          rw [← Nat.cast_sub (by omega : i ≤ a)]
          exact hne _ (by omega) (by omega)
        exact mul_right_cancel₀ hz (by linear_combination hf - hg)
    have hy : y = (⟨j - x.val, by omega⟩ : Fin (a + 1)) := Fin.ext (by simp only; omega)
    rw [hy]
    exact key x.val (by omega)
  · rw [not_not.mp fun e => hxy (hsum f e), not_not.mp fun e => hxy (hsum g e)]

/-- The scalar of the braiding of `V_a` with itself on the channel `V_(2 a - 2 j)`. -/
def channelScalar (s : kˣ) (a j : ℕ) : k :=
  (-1) ^ j * ((s ^ ((a : ℤ) * a - 4 * a * j + 2 * j * j - 2 * j) : kˣ) : k)

/-- At a parameter with `s ^ (2 ℓ) = -1` the scalar of a channel is `1` when its exponent is `2 ℓ n`
with `j + n` even. -/
theorem channelScalar_eq_one {s : kˣ} {a j : ℕ} {ℓ n : ℤ} (hs : ((s ^ (2 * ℓ) : kˣ) : k) = -1)
    (he : (a : ℤ) * a - 4 * a * j + 2 * j * j - 2 * j = 2 * ℓ * n) (hn : Even ((j : ℤ) + n)) :
    channelScalar s a j = 1 := by
  rw [channelScalar, he, zpow_mul, Units.val_zpow_eq_zpow_val, hs, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (-1 : k) ≠ 0), hn.neg_one_zpow]

/-- The braiding of `V_a` with itself reads off `v₀ ⊗ v_j` from `v_j ⊗ v₀` alone. -/
theorem braidingMatrix_mul_apply_zero {s : kˣ} {a c j : ℕ}
    (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (_ : j ≤ a)
    (f : weylModule (s ^ 2) c ⟶ tensorObj (weylModule (s ^ 2) a) (weylModule (s ^ 2) a)) :
    (braidingMatrix (weylModule (s ^ 2) a) (weylModule (s ^ 2) a) * f.1)
        ((0 : Fin (a + 1)), (⟨j, by omega⟩ : Fin (a + 1))) (0 : Fin (c + 1)) =
      ((s ^ (((a : ℤ) - 2 * j) * a) : kˣ) : k) *
        f.1 ((⟨j, by omega⟩ : Fin (a + 1)), (0 : Fin (a + 1))) (0 : Fin (c + 1)) := by
  let X := weylModule (s ^ 2) a
  let y : X.ι := (0 : Fin (a + 1))
  let x : X.ι := (⟨j, by omega⟩ : Fin (a + 1))
  let o : (weylModule (s ^ 2) c).ι := (0 : Fin (c + 1))
  refine Eq.trans (b := (braidingMatrix X X * f.1) (y, x) o) rfl ?_
  show _ = ((s ^ (((a : ℤ) - 2 * j) * a) : kˣ) : k) * f.1 (x, y) o
  refine (Matrix.mul_apply (i := (y, x)) (k := o)).trans ?_
  refine (Finset.sum_eq_single (x, y) ?_ (fun e => absurd (Finset.mem_univ _) e)).trans ?_
  swap
  · have hθ : theta X X (x, y) (x, y) = 1 := by
      rw [theta_def, qExp_smul_kronecker, Matrix.sum_apply,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨x⟩))]
      · simp
      · intro r _ hr
        have hF : (X.F ^ r) y y = 0 :=
          (weylModule_F_pow_apply (s ^ 2) a r (0 : Fin (a + 1)) 0).trans
            (if_neg (by simp only [Fin.val_zero]; omega))
        rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, hF, mul_zero, smul_zero]
    rw [braidingMatrix_apply, rMatrix_apply, hθ, mul_one]
    congr 1
  · intro p _ hp
    obtain ⟨x', y'⟩ := p
    by_cases hu : f.1 (x', y') (0 : Fin (c + 1)) = 0
    · rw [hu, mul_zero]
    have hw : ((a : ℤ) - 2 * (x'.val : ℤ)) + ((a : ℤ) - 2 * (y'.val : ℤ)) =
        (c : ℤ) - 2 * ((0 : ℕ) : ℤ) := hom_wt f hu
    have hy' : y'.val ≠ 0 := fun e => hp (Prod.ext (Fin.ext (show x'.val = j by omega)) (Fin.ext e))
    have hθ : theta X X (x, y) (x', y') = 0 := by
      rw [theta_def, qExp_smul_kronecker, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hF : (X.F ^ r) y y' = 0 :=
        (weylModule_F_pow_apply (s ^ 2) a r (0 : Fin (a + 1)) y').trans
          (if_neg (by simp only [Fin.val_zero]; omega))
      rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, hF, mul_zero, smul_zero]
    rw [braidingMatrix_apply, rMatrix_apply, hθ, mul_zero, zero_mul]

/-- **The braiding on a channel.** For a morphism `f : V_(2 a - 2 j) ⟶ V_a ⊗ V_a` and a morphism
`g` of the same type whose matrix is that of `f` followed by the braiding, `g` is the scalar
`channelScalar s a j` times `f`. -/
theorem comp_eq_channelScalar_smul {s : kˣ} {a c j : ℕ}
    (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (hja : j ≤ a)
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (hne' : ∀ i : ℕ, 1 ≤ i → i ≤ c → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (f g : weylModule (s ^ 2) c ⟶ tensorObj (weylModule (s ^ 2) a) (weylModule (s ^ 2) a))
    (hg : g.1 = braidingMatrix (weylModule (s ^ 2) a) (weylModule (s ^ 2) a) * f.1) :
    g = channelScalar s a j • f := by
  refine channel_ext hc hja hne hne' ?_
  show g.1 _ _ = (channelScalar s a j • f.1) _ _
  refine Eq.trans ?_ (Matrix.smul_apply _ _ _ _).symm
  rw [hg]
  refine (braidingMatrix_mul_apply_zero hc hja f).trans ?_
  rw [channel_last hc hja hne f, smul_eq_mul, channelScalar]
  rw [← mul_assoc, ← mul_assoc, mul_comm _ ((-1 : k) ^ j), mul_assoc ((-1 : k) ^ j),
    ← Units.val_mul]
  congr 4
  rw [← zpow_natCast s 2, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

end WeightModuleB

/-- **The braiding of `V_a` with itself on its channels in the Verlinde category.** A morphism
`V_(2 a - 2 j) ⟶ V_a ⊗ V_a` followed by the braiding is `channelScalar s a j` times itself. -/
theorem VerlindeCat.comp_braiding_weyl_self {s : kˣ} {a c j : ℕ}
    (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (hja : j ≤ a)
    (ha : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (hc' : ∀ i : ℕ, 1 ≤ i → i ≤ c → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (f : weyl s c hc' ⟶ weyl s a ha ⊗ weyl s a ha) :
    f ≫ (β_ (weyl s a ha) (weyl s a ha)).hom = channelScalar s a j • f := by
  let A : TiltingCat (s ^ 2) := ⟨LusztigModule.weyl (s ^ 2) a, isTilting_weyl_of_qInt_ne_zero ha⟩
  let Z : TiltingCat (s ^ 2) := ⟨LusztigModule.weyl (s ^ 2) c, isTilting_weyl_of_qInt_ne_zero hc'⟩
  obtain ⟨g, rfl⟩ := functor_map_surjective Z (A ⊗ A) f
  have hg : g ≫ (β_ A A).hom = channelScalar s a j • g := by
    apply (TiltingCat.toFundamental (s ^ 2)).map_injective
    apply ObjectProperty.hom_ext
    exact comp_eq_channelScalar_smul hc hja ha hc' g.hom.1 (g ≫ (β_ A A).hom).hom.1 rfl
  have := congrArg (VerlindeCat.functor s).map hg
  rw [Functor.map_comp, Functor.map_smul] at this
  exact this

end QuantumSl2
