/-
The evaluation functors of the skein categories in the Verlinde category of `SL_n`.
-/
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.KazhdanWenzl.PowerRight
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.VerlindeSL.SignEltSum

/-!
# The evaluation of the skein categories in the Verlinde category

Let `x ^ n * q = 1` and let `q ^ 2` have order above `n ≥ 2`.  At `s = q`, `v = q ^ (-n)` the
vector object of `Ver q n`, with the braiding and the twist of `x`, satisfies the relations of
the framed HOMFLY-PT skein, and the quantum antisymmetriser of its `n`-th power factors through
the unit object.  So there are braided linear functors preserving the twists of the skein
category and of the skein category with coupons to `Ver q n` that send the upward point to the
vector object.

* `VerlindeSL.Ver.antisymmetriser_eq`: the antisymmetriser is the class of the sign element.
* `VerlindeSL.Ver.exists_skeinFunctor`, `VerlindeSL.Ver.exists_couponSkeinFunctor`: the functors.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl Garside.Perm

namespace VerlindeSL

variable {q x : ℂˣ} {n : ℕ} (hc : (x : ℂ) ^ n * (q : ℂ) = 1)

/-- Below `n ≥ 2`, the square of `q` is not `-1`. -/
theorem one_add_sq_ne_zero (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) : 1 + (q : ℂ) ^ 2 ≠ 0 := by
  intro h0
  have h4 : (q ^ 2) ^ 2 = 1 := Units.ext (by
    push_cast
    rw [show (q : ℂ) ^ 2 = -1 by linear_combination h0]
    norm_num)
  have := orderOf_le_of_pow_eq_one (show 0 < 2 by norm_num) h4
  omega

open scoped Classical in
/-- **The quantum antisymmetriser of the powers of the vector object is the class of the sign
element**, bracketed to the right. -/
theorem Ver.antisymmetriser_eq {m : ℕ} (h1 : 1 + (q : ℂ) ^ 2 ≠ 0)
    (hm : m + 1 < orderOf (q ^ 2)) :
    let _ := Ver.braided hc
    Homfly.antisymmetriser x q (Ver.vectorObj q n) (m + 1) =
      (rightPowIso (Ver.vectorObj q n) (m + 1)).inv ≫
        Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1) (FRT.signElt q (m + 1))) ≫
          (rightPowIso (Ver.vectorObj q n) (m + 1)).hom := by
  intro _
  let X := Ver.vectorObj q n
  let a : ℂ := (x : ℂ) * (↑q⁻¹ : ℂ)
  let Φ := (endConjAlgEquiv ℂ (rightPowIso X (m + 1))).toAlgHom.comp
    ((Ver.wordEnd q n (m + 1)).comp (OqSL.heckeEnd q n (m + 1)))
  have hΦ : ∀ h, Φ h = (rightPowIso X (m + 1)).inv ≫
      Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1) h) ≫ (rightPowIso X (m + 1)).hom :=
    fun h => endConjAlgEquiv_apply ℂ _ _
  have hσ : ∀ i : Fin m, Homfly.braidEnd X (m + 1) (Braid.BraidGroup.σ (n := m + 1) i) =
      a • Φ (FRT.genSq q i) := by
    intro i
    change (BraidRep.rep X (m + 1) (Braid.BraidGroup.σ (n := m + 1) i)).hom = _
    have h : a • Φ (FRT.genSq q i) = (rightPowIso X (m + 1)).inv ≫
        (ePlace (β_ X X).hom (m + 1) i ≫ (rightPowIso X (m + 1)).hom) := by
      rw [hΦ, Ver.ePlace_braiding hc h1 (show (i : ℕ) + 2 ≤ m + 1 by omega)]
      erw [Linear.smul_comp, Linear.comp_smul]
      rfl
    rw [BraidRep.rep_σ, h, ePlace_braiding_comp_rightPowIso, Iso.inv_hom_id_assoc]
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)),
      Homfly.braidEnd X (m + 1) (Hecke.positivePermBraid π) =
        a ^ invCount π • Φ (permBraid (FRT.genSq q) π) := by
    intro π
    obtain ⟨w, rfl, hw⟩ := exists_isReduced π
    have h : Hecke.positivePermBraid (wordPerm w) =
        (w.map fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i).prod :=
      permBraid_wordPerm (Braid.braidRel_σ m) hw
    rw [h, permBraid_wordPerm (FRT.braidRel_genSq q) hw,
      show invCount (wordPerm w) = w.length from hw, map_list_prod, map_list_prod, List.map_map,
      List.map_map, ← List.prod_map_smul_const]
    exact congrArg List.prod (List.map_congr_left fun i _ => hσ i)
  have hsum : Homfly.braidSumEnd ℂ X (m + 1) (∑ π : Equiv.Perm (Fin (m + 1)),
      MonoidAlgebra.single (Hecke.positivePermBraid π) ((-(↑(x * q)⁻¹ : ℂ)) ^ invCount π)) =
      Φ (∑ π : Equiv.Perm (Fin (m + 1)),
        (-(↑(q ^ 2)⁻¹ : ℂ)) ^ invCount π • permBraid (FRT.genSq q) π) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hb : Homfly.braidSumEnd ℂ X (m + 1) (MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * q)⁻¹ : ℂ)) ^ invCount π)) = (-(↑(x * q)⁻¹ : ℂ)) ^ invCount π •
          Homfly.braidEnd X (m + 1) (Hecke.positivePermBraid π) :=
      MonoidAlgebra.lift_single _ _ _
    rw [hb, hπ, smul_smul, map_smul, ← mul_pow]
    congr 2
    simp only [a, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
    have := x.ne_zero
    have := q.ne_zero
    field_simp
  rw [← hΦ, FRT.signElt_eq_smul_permSum q hm h1, map_smul, Homfly.antisymmetriser]
  exact congrArg (_ • ·) hsum

/-- The quantum integer `[n]` at `q` is `(q ^ n - q ^ (-n)) / (q - q⁻¹)`. -/
theorem qInt_eq_div (hq : (q : ℂ) ^ 2 ≠ 1) :
    qInt q (n : ℤ) = ((q : ℂ) ^ n - ((q : ℂ) ^ n)⁻¹) / ((q : ℂ) - (↑q⁻¹ : ℂ)) := by
  have hd : (q : ℂ) - (↑q⁻¹ : ℂ) ≠ 0 := fun h => hq (by
    have := Units.mul_inv q
    rw [← sub_eq_zero.1 h] at this
    rw [sq, this])
  rw [eq_div_iff hd, mul_comm, sub_inv_mul_qInt]
  simp

/-- The data of the evaluation: a ribbon structure and the value of the dimension. -/
theorem Ver.skein_data (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2))
    (hR : RightRigidCategory (Ver q n).1) :
    let _ := Ver.braided hc
    TensorCat.IsRibbon (Ver.twist hc) ∧
      (↑x⁻¹ : ℂ) • (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom -
          (x : ℂ) • (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).inv =
        ((q : ℂ) - (↑q⁻¹ : ℂ)) • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) ∧
      TensorCat.ribbonDim (Ver.twist hc) (Ver.vectorObj q n) =
        qInt q (n : ℤ) • 𝟙 (𝟙_ (Ver q n).1) := by
  intro _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpow : ∀ j, 0 < j → j < m + 1 → (q ^ 2) ^ j ≠ 1 := fun j hj hjn h => by
    have := orderOf_le_of_pow_eq_one hj h
    omega
  have hq : (q : ℂ) ^ 2 ≠ 1 := fun h => hpow 1 one_pos (by omega)
    (Units.ext (by push_cast; simpa using h))
  obtain ⟨hT⟩ := nonempty_rigidCategory_tilting (q := q) (m := m) (by omega)
    fun j hj hjm => hpow j hj (Nat.lt_succ_of_le hjm)
  refine ⟨Ver.isRibbon_twist hc hn hpow hR, sub_eq_zero.1 (Ver.crossing_vectorObj hc), ?_⟩
  rw [qInt_eq_div hq]
  exact Ver.ribbonDim_vectorObj hc hT.toRightRigidCategory hR hq

/-- **The evaluation functor of the skein category.** -/
theorem Ver.exists_skeinFunctor (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2))
    (hR : RightRigidCategory (Ver q n).1) :
    let _ := Ver.braided hc
    ∃ (G : Homfly.SkeinCategory ℂ x (q ^ n)⁻¹ ((q : ℂ) - (↑q⁻¹ : ℂ)) (qInt q (n : ℤ)) ⥤
        (Ver q n).1) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear ℂ),
      TensorCat.PreservesTwist G (Homfly.SkeinCategory.twist x (q ^ n)⁻¹ _ _) (Ver.twist hc) ∧
        Nonempty (G.obj (Homfly.SkeinCategory.obj x (q ^ n)⁻¹ _ _ [false]) ≅
          Ver.vectorObj q n) := by
  intro _
  obtain ⟨hθ, hX, hd⟩ := Ver.skein_data hc hn hnl hR
  exact Homfly.SkeinCategory.exists_evaluationFunctor hθ hX (Ver.kink_vectorObj hc) hd

/-- **The evaluation functor of the skein category with coupons.** -/
theorem Ver.exists_couponSkeinFunctor (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2))
    (hR : RightRigidCategory (Ver q n).1) :
    let _ := Ver.braided hc
    ∃ (G : Homfly.CouponSkeinCategory ℂ n x q ⥤ (Ver q n).1) (_ : G.Braided) (_ : G.Additive)
        (_ : G.Linear ℂ),
      TensorCat.PreservesTwist G (Homfly.CouponSkeinCategory.twist x q) (Ver.twist hc) ∧
        Nonempty (G.obj (Homfly.CouponSkeinCategory.obj x q [false]) ≅ Ver.vectorObj q n) := by
  intro _
  obtain ⟨hθ, hX, hd⟩ := Ver.skein_data hc hn hnl hR
  have h1 := one_add_sq_ne_zero hn hnl
  obtain ⟨ν, ν', -, hν, -⟩ := Ver.exists_det_morphisms hc hnl h1
  refine Homfly.CouponSkeinCategory.exists_evaluationFunctor hθ hX (Ver.kink_vectorObj hc) hd
    (ν ≫ (rightPowIso (Ver.vectorObj q n) n).hom)
    ((rightPowIso (Ver.vectorObj q n) n).inv ≫ ν') ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Ver.antisymmetriser_eq hc h1 hnl, Category.assoc]
  refine congrArg ((rightPowIso (Ver.vectorObj q (m + 1)) (m + 1)).inv ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (rightPowIso (Ver.vectorObj q (m + 1)) (m + 1)).hom) hν)

end VerlindeSL
