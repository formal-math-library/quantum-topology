import Canon.Other.Proofs.Lemmas.Knot.Tangle.MeridianLabelling

/-!
# Labellings of rational tangles by meridians

A half twist acts on the meridians at two neighbouring ends by an automorphism of the free group
of rank two. The meridians at the ends of a rational tangle are two free elements pushed through
the half twists of its continued fraction, and they determine all the others.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.hasEndValues_rationalTangleAux`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {G : Type*} [Group G]

/-- A half twist of two strands on their meridians. -/
def halfTwist : Equiv.Perm (G × G) where
  toFun x := (x.2, x.2 * x.1 * x.2⁻¹)
  invFun x := (x.1⁻¹ * x.2 * x.1, x.1)
  left_inv x := Prod.ext (by simp [mul_assoc]) rfl
  right_inv x := Prod.ext rfl (by simp [mul_assoc])

theorem halfTwist_zpow_mul (k : ℤ) (x : G × G) :
    ((halfTwist ^ k) x).2 * ((halfTwist ^ k) x).1 = x.2 * x.1 := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp [halfTwist, mul_assoc]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def]
    simp [halfTwist, mul_assoc]

/-- The end values of a horizontal band of `a` crossings. -/
def bandValues (a : ℤ) : Set (Fin 4 → G) :=
  {e | (e 1, e 2) = (halfTwist ^ (-a)) ((e 0)⁻¹, (e 3)⁻¹)}

theorem bandValues_unique {a : ℤ} (s : Fin 4 → G) (hs : s ∈ bandValues a) (s' : Fin 4 → G)
    (hs' : s' ∈ bandValues a) (h₁ : s 1 = s' 1) (h₂ : s 2 = s' 2) : s 0 = s' 0 ∧ s 3 = s' 3 := by
  have h : (((s 0)⁻¹, (s 3)⁻¹) : G × G) = ((s' 0)⁻¹, (s' 3)⁻¹) :=
    (halfTwist ^ (-a)).injective (hs.symm.trans ((Prod.ext h₁ h₂).trans hs'))
  exact ⟨inv_injective (congrArg Prod.fst h), inv_injective (congrArg Prod.snd h)⟩

/-- The end values after a band of `a` crossings is put on the right. -/
def addBand (a : ℤ) (e : Fin 4 → G) : Fin 4 → G :=
  ![e 0, ((halfTwist ^ (-a)) (e 1, e 2)).1, ((halfTwist ^ (-a)) (e 1, e 2)).2, e 3]

theorem addBand_addBand (a a' : ℤ) (e : Fin 4 → G) :
    addBand a (addBand a' e) = addBand (a + a') e := by
  have h : (halfTwist ^ (-a)) ((halfTwist ^ (-a')) (e 1, e 2)) =
      (halfTwist ^ (-(a + a'))) (e 1, e 2) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add]
  funext i
  fin_cases i <;> first | rfl | exact congrArg Prod.fst h | exact congrArg Prod.snd h

theorem addBand_zero (e : Fin 4 → G) : addBand 0 e = e := by
  funext i
  fin_cases i <;> simp [addBand]

theorem addBand_injective (a : ℤ) : Injective (addBand a (G := G)) :=
  Function.LeftInverse.injective (g := addBand (-a)) fun e => by
    rw [addBand_addBand, neg_add_cancel, addBand_zero]

/-- A tangle with a band on its right. -/
theorem HasEndValues.sum_band {T S : UnorientedVirtualTangleDiagram 4} {E : Set (Fin 4 → G)}
    {a : ℤ} (hT : T.HasEndValues E) (hS : S.HasEndValues (bandValues (G := G) a)) :
    (T.sum S).HasEndValues (addBand a '' E) := by
  refine (hT.sum hS bandValues_unique).congr fun e => ⟨?_, ?_⟩
  · rintro ⟨p, q, hE, hF⟩
    refine ⟨_, hE, ?_⟩
    have h : (e 1, e 2) = (halfTwist ^ (-a)) (p, q) := hF.trans (by simp)
    funext i
    fin_cases i <;> first | rfl | exact (congrArg Prod.fst h).symm | exact (congrArg Prod.snd h).symm
  · rintro ⟨e, hE, rfl⟩
    refine ⟨e 1, e 2, ?_, show _ = _ by simp [addBand]⟩
    rwa [show ![addBand a e 0, e 1, e 2, addBand a e 3] = e from by
      funext i; fin_cases i <;> rfl]

theorem hasEndValues_zeroTangle :
    zeroTangle.HasEndValues {e : Fin 4 → G | e 1 = (e 0)⁻¹ ∧ e 2 = (e 3)⁻¹} := by
  refine ⟨fun e => ⟨fun he => ?_, ?_⟩, fun {f f'} hf hf' h => funext ?_⟩
  · refine ⟨Sum.elim (fun x => x.1.elim0) e, ⟨?_, fun c => c.elim0⟩, rfl⟩
    rintro (⟨c, -⟩ | i)
    · exact c.elim0
    · fin_cases i
      · exact he.1
      · show e 0 = (e 1)⁻¹
        rw [he.1, inv_inv]
      · show e 3 = (e 2)⁻¹
        rw [he.2, inv_inv]
      · exact he.2
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf.edge (inr 0), hf.edge (inr 3)⟩
  · rintro (⟨c, -⟩ | i)
    · exact c.elim0
    · exact congrFun h i

theorem hasEndValues_singleCrossing (p : Bool) :
    (singleCrossing p).HasEndValues (bandValues (G := G) (if p then 1 else -1)) := by
  set k : Fin 4 := if p then 1 else 0 with hk
  have hslot : ∀ {f : (singleCrossing p).Place → G}, (singleCrossing p).IsMeridianLabelling f →
      ∀ s : Fin 4, f (inl ((0 : Fin 1), s)) = (f (inr (s + k)))⁻¹ := fun {f} hf s => by
    have h := hf.edge (inl ((0 : Fin 1), s))
    change f (inr (s + k)) = _ at h
    rw [h, inv_inv]
  have hiff : ∀ e : Fin 4 → G, e ∈ bandValues (G := G) (if p then 1 else -1) ↔
      MeridianRule fun s => (e (s + k))⁻¹ := fun e => by
    cases p
    · simp only [hk, bandValues, MeridianRule, Bool.false_eq_true, if_false, Set.mem_ofPred_eq,
        neg_neg, zpow_one, halfTwist, Equiv.coe_fn_mk, Prod.mk.injEq, add_zero, inv_inv]
      constructor
      · rintro ⟨h₁, h₂⟩
        simp [h₁, h₂, mul_assoc]
      · rintro ⟨h₁, h₂⟩
        rw [inv_eq_iff_eq_inv] at h₁ h₂
        simp [h₁, h₂, mul_assoc]
    · simp only [hk, bandValues, MeridianRule, if_true, Set.mem_ofPred_eq, zpow_neg, zpow_one,
        Equiv.Perm.inv_def, halfTwist, Equiv.coe_fn_symm_mk, Prod.mk.injEq, inv_inv]
      show _ ↔ (e 0)⁻¹ = e 2 ∧ (e 3)⁻¹ = e 2 * e 1 * (e 2)⁻¹
      constructor
      · rintro ⟨h₁, h₂⟩
        simp [h₁, h₂, mul_assoc]
      · rintro ⟨h₁, h₂⟩
        simp [← h₁] at h₂ ⊢
        simp [h₂, mul_assoc]
  refine ⟨fun e => ⟨fun he => ?_, ?_⟩, fun {f f'} hf hf' h => funext ?_⟩
  · refine ⟨Sum.elim (fun x => (e (x.2 + k))⁻¹) e, ⟨?_, fun c => ?_⟩, rfl⟩
    · rintro (⟨c, s⟩ | i)
      · show e (s + k) = ((e (s + k))⁻¹)⁻¹
        rw [inv_inv]
      · show (e (i - k + k))⁻¹ = (e i)⁻¹
        rw [sub_add_cancel]
    · exact (hiff e).1 he
  · rintro ⟨f, hf, rfl⟩
    refine (hiff _).2 ((congrArg MeridianRule (funext fun s => hslot hf s)).mp ?_)
    exact hf.rule (0 : Fin 1)
  · rintro (⟨c, s⟩ | i)
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [hslot hf, hslot hf']
      exact congrArg (·⁻¹) (congrFun h (s + k))
    · exact congrFun h i

theorem hasEndValues_integerTangle (a : ℤ) :
    (integerTangle a).HasEndValues (bandValues (G := G) a) := by
  set ε : ℤ := if decide (0 < a) then 1 else -1
  have h : ∀ n : ℕ, ((fun T => T.sum (singleCrossing (decide (0 < a))))^[n] zeroTangle).HasEndValues
      (bandValues (G := G) (n * ε)) := by
    intro n
    induction n with
    | zero =>
      refine hasEndValues_zeroTangle.congr fun e => ?_
      simp [bandValues, Prod.ext_iff]
    | succ n ih =>
      rw [iterate_succ_apply']
      refine (ih.sum_band (hasEndValues_singleCrossing _)).congr fun e => ⟨?_, fun he => ?_⟩
      · rintro ⟨f, hf, rfl⟩
        simp only [bandValues, Set.mem_ofPred_eq] at hf ⊢
        simp only [addBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hf, show -(((n + 1 : ℕ) : ℤ) * ε) = -ε + -((n : ℤ) * ε) by push_cast; ring, zpow_add,
          Equiv.Perm.mul_apply]
      · refine ⟨addBand (-ε) e, ?_, ?_⟩
        · simp only [bandValues, Set.mem_ofPred_eq] at he ⊢
          simp only [addBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [he, show -(((n + 1 : ℕ) : ℤ) * ε) = -ε + -((n : ℤ) * ε) by push_cast; ring, neg_neg,
            zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        · rw [addBand_addBand, show ε + -ε = (0 : ℤ) from add_neg_cancel ε, addBand_zero]
  show ((fun T => T.sum (singleCrossing (decide (0 < a))))^[a.natAbs] zeroTangle).HasEndValues _
  refine (h a.natAbs).congr fun e => ?_
  rw [show (a.natAbs : ℤ) * ε = a by simp only [ε, decide_eq_true_eq]; split_ifs <;> omega]

/-- The meridians at the ends of a rational tangle, from the two at the ends of the crossingless
tangle it starts from. -/
def pairEnds : Bool → List ℤ → G × G → Fin 4 → G
  | true, [], x => ![x.1, x.2, x.2⁻¹, x.1⁻¹]
  | false, [], x => ![x.1, x.1⁻¹, x.2, x.2⁻¹]
  | true, a :: l, x => addBand a (pairEnds false l x)
  | false, a :: l, x => addBand (-a) (pairEnds true l x ∘ (· + 1)) ∘ (· - 1)

theorem pairEnds_injective : ∀ (h : Bool) (l : List ℤ), Injective (pairEnds (G := G) h l)
  | true, [] => fun x y e => Prod.ext (congrFun e 0) (congrFun e 1)
  | false, [] => fun x y e => Prod.ext (congrFun e 0) (congrFun e 2)
  | true, a :: l => fun x y e => pairEnds_injective false l (addBand_injective a e)
  | false, a :: l => fun x y e => by
    have hs : Surjective fun i : Fin 4 => i - 1 := (Equiv.subRight 1).surjective
    have hs' : Surjective fun i : Fin 4 => i + 1 := (Equiv.addRight 1).surjective
    exact pairEnds_injective true l
      (hs'.injective_comp_right (addBand_injective (-a) (hs.injective_comp_right e)))

/-- Read against the numbering, the meridians at the ends of a rational tangle multiply to one. -/
theorem pairEnds_prod : ∀ (h : Bool) (l : List ℤ) (x : G × G),
    pairEnds h l x 3 * pairEnds h l x 2 * pairEnds h l x 1 * pairEnds h l x 0 = 1
  | true, [], x => by simp [pairEnds]
  | false, [], x => by simp [pairEnds]
  | true, a :: l, x => by
    have ih := pairEnds_prod false l x
    simp only [pairEnds, addBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_assoc (pairEnds false l x 3), halfTwist_zpow_mul, ← mul_assoc]
    exact ih
  | false, a :: l, x => by
    have ih := pairEnds_prod true l x
    set e := pairEnds true l x with he
    simp only [pairEnds, addBand, comp_apply, ← he, show (3 : Fin 4) - 1 = 2 from rfl,
      show (2 : Fin 4) - 1 = 1 from rfl, show (1 : Fin 4) - 1 = 0 from rfl,
      show (0 : Fin 4) - 1 = 3 from rfl, show (0 : Fin 4) + 1 = 1 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (3 : Fin 4) + 1 = 0 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [halfTwist_zpow_mul]
    calc e 3 * e 2 * e 1 * e 0 = (e 0)⁻¹ * (e 0 * (e 3 * e 2 * e 1)) * e 0 := by group
      _ = 1 := by rw [show e 0 * (e 3 * e 2 * e 1) = 1 from mul_eq_one_comm.1 ih]; group

/-- The ends of labellings of a rational tangle are the images of pairs of elements, and each
determines its labelling. -/
theorem hasEndValues_rationalTangleAux : ∀ (h : Bool) (l : List ℤ),
    (rationalTangleAux h l).HasEndValues (Set.range (pairEnds (G := G) h l))
  | true, [] => by
    refine (hasEndValues_zeroTangle.renumberEnds (Equiv.addRight (1 : Fin 4))).congr fun e => ?_
    simp only [Set.mem_ofPred_eq, comp_apply, Equiv.coe_addRight]
    show e 2 = (e 1)⁻¹ ∧ e 3 = (e 0)⁻¹ ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(e 0, e 1), funext fun i => by fin_cases i <;> simp [pairEnds, h₁, h₂]⟩
    · rintro ⟨x, rfl⟩
      simp [pairEnds]
  | false, [] => by
    refine hasEndValues_zeroTangle.congr fun e => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(e 0, e 2), funext fun i => by fin_cases i <;> simp [pairEnds, h₁, h₂]⟩
    · rintro ⟨x, rfl⟩
      simp [pairEnds]
  | true, a :: l => by
    refine ((hasEndValues_rationalTangleAux false l).sum_band (hasEndValues_integerTangle a)).congr
      fun e => ?_
    rw [← Set.range_comp]
    rfl
  | false, a :: l => by
    refine ((((hasEndValues_rationalTangleAux true l).renumberEnds (Equiv.addRight (-1))).sum_band
      (hasEndValues_integerTangle (-a))).renumberEnds (Equiv.addRight 1)).congr fun e => ?_
    constructor
    · rintro ⟨e₁, ⟨x, hx⟩, he⟩
      refine ⟨x, funext fun i => ?_⟩
      have h₁ : e₁ = pairEnds true l x ∘ (· + 1) := funext fun i => by
        rw [comp_apply, hx]
        exact congrArg e₁ (by simp)
      show addBand (-a) (pairEnds true l x ∘ (· + 1)) (i - 1) = e i
      rw [← h₁, he]
      exact congrArg e (by simp)
    · rintro ⟨x, rfl⟩
      exact ⟨pairEnds true l x ∘ (· + 1), ⟨x, funext fun i => by simp⟩, funext fun i => by
        simp [pairEnds]⟩

end Canon.UnorientedVirtualTangleDiagram

end
