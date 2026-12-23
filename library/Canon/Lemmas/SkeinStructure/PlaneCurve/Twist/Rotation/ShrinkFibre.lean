/-
The substitution on the type of one operator, as a sum over invariant subspaces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.JordanBasis
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.PairSeries
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus

/-!
# The substitution on the type of an operator

The scalings of the Jordan strings, one weight for each, commute with the operator, and the
invariant subspaces they fix are spanned by the tails of the strings.  So the invariant subspaces
of given dimension and types have the Euler characteristic of the number of choices of tails, and
the substitution `X ↦ (1 - Q) X` of the type is the sum over the invariant subspaces, by the
dimension of the quotient, of `e` of the type above times `h` of the type below.

## Main definitions

* `SkeinStructure.PlaneCurve.stringsMap`: the model operator of Jordan strings.
* `SkeinStructure.PlaneCurve.tailSubspace`: the subspace of the tails of the strings.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_typeCutSet_stringsMap`
* `SkeinStructure.PlaneCurve.coeff_shrink_blockProd`
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {m : ℕ} (L : Fin m → ℕ) (c : Fin m → ℂ)

/-- The operator that is an eigenvalue plus the shift along each string. -/
def stringsMap : End ℂ ((Σ i, Fin (L i)) → ℂ) :=
  (LinearMap.pi fun q => c q.1 • LinearMap.proj q) + stringOp L

/-- The coordinates of the image under the model operator. -/
theorem stringsMap_apply (v : (Σ i, Fin (L i)) → ℂ) (q : Σ i, Fin (L i)) :
    stringsMap L c v q = c q.1 * v q +
      if 0 < (q.2 : ℕ) then v ⟨q.1, ⟨q.2 - 1, by omega⟩⟩ else 0 := by
  rw [stringsMap, LinearMap.add_apply, Pi.add_apply, LinearMap.pi_apply, stringOp,
    LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  congr 1
  split_ifs <;> first | omega | rfl

/-- The operator moves the coordinate vectors along the strings. -/
theorem stringsMap_single (q : Σ i, Fin (L i)) :
    stringsMap L c (Pi.single q 1) = c q.1 • Pi.single q 1 +
      if h : (q.2 : ℕ) + 1 < L q.1 then Pi.single ⟨q.1, ⟨q.2 + 1, h⟩⟩ 1 else 0 := by
  have h : stringOp L (Pi.single q 1) =
      if h : (q.2 : ℕ) + 1 < L q.1 then Pi.single ⟨q.1, ⟨q.2 + 1, h⟩⟩ 1 else 0 := by
    simpa using stringOp_basisFun L q
  rw [stringsMap, LinearMap.add_apply, h]
  congr 1
  funext r
  by_cases hr : r = q <;> simp [hr]

/-- The product over the blocks of the model, strings of length zero allowed. -/
theorem blockProd_stringsMap {A : Type*} [CommMonoid A] (g : ℕ → A) (hg : g 0 = 1) :
    blockProd g (stringsMap L c) = ∏ i, g (L i) := by
  classical
  let e := (Fintype.equivFin {i // 0 < L i}).symm
  let ρ : (Σ j, Fin (L (e j))) ≃ Σ i, Fin (L i) :=
    (Equiv.sigmaCongrLeft (β := fun s : {i // 0 < L i} => Fin (L s)) e).trans
      (Equiv.sigmaSubtypeEquivOfSubset (fun i => Fin (L i)) _ fun _ t => t.pos)
  rw [blockProd_jordanBasis g (L := fun j => L (e j)) (c := fun j => c (e j))
    (fun j => (e j).2) ((Pi.basisFun ℂ _).reindex ρ.symm) fun q => ?_]
  · rw [Equiv.prod_comp e fun s : {i // 0 < L i} => g (L s),
      ← Finset.prod_subtype (Finset.univ.filter fun i => 0 < L i) (by simp) fun i => g (L i)]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finset.mem_filter, not_and] at hi
    rw [Nat.eq_zero_of_not_pos (hi (Finset.mem_univ i)), hg]
  · simp only [Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply, stringsMap_single]
    rfl

/-- The coordinate vectors behind given places of the strings. -/
def tailSubspace (τ : Fin m → ℕ) : Submodule ℂ ((Σ i, Fin (L i)) → ℂ) :=
  Submodule.pi {q | (q.2 : ℕ) < τ q.1} fun _ => ⊥

/-- The vectors of the tails vanish at the places in front of them. -/
theorem mem_tailSubspace {τ : Fin m → ℕ} {v : (Σ i, Fin (L i)) → ℂ} :
    v ∈ tailSubspace L τ ↔ ∀ q : Σ i, Fin (L i), (q.2 : ℕ) < τ q.1 → v q = 0 := by
  simp [tailSubspace, Submodule.mem_pi]

variable {τ : Fin m → ℕ}

/-- The tails form an invariant subspace. -/
theorem tailSubspace_le_comap : tailSubspace L τ ≤ (tailSubspace L τ).comap (stringsMap L c) := by
  intro v hv
  rw [Submodule.mem_comap, mem_tailSubspace]
  intro q hq
  rw [stringsMap_apply, (mem_tailSubspace L).1 hv q hq, mul_zero, zero_add]
  split_ifs with h
  · exact (mem_tailSubspace L).1 hv _ (show (q.2 : ℕ) - 1 < τ q.1 by omega)
  · rfl

/-- The dimension and the types of the subspace of tails. -/
theorem tailSubspace_mem_typeCutSet (hτ : ∀ i, τ i ≤ L i) :
    tailSubspace L τ ∈ typeCutSet (stringsMap L c) 0
        (∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ)) (∏ i, complete ℤ (τ i : ℤ)) ∧
      finrank ℂ (tailSubspace L τ) + ∑ i, τ i = ∑ i, L i := by
  have h0 : (fun k : ℕ => complete ℤ (k : ℤ)) 0 = 1 := by simp [complete]
  let π : ((Σ i, Fin (L i)) → ℂ) →ₗ[ℂ] (Σ i, Fin (τ i)) → ℂ :=
    LinearMap.funLeft ℂ ℂ fun q => ⟨q.1, Fin.castLE (hτ q.1) q.2⟩
  let j : (Σ i, Fin (L i - τ i)) → Σ i, Fin (L i) :=
    fun q => ⟨q.1, ⟨q.2 + τ q.1, by omega⟩⟩
  let E : tailSubspace L τ ≃ₗ[ℂ] (Σ i, Fin (L i - τ i)) → ℂ :=
    { toFun := fun v => v.1 ∘ j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun q => if h : τ q.1 ≤ (q.2 : ℕ) then
          w ⟨q.1, ⟨q.2 - τ q.1, by omega⟩⟩ else 0,
        (mem_tailSubspace L).2 fun q hq => dif_neg hq.not_ge⟩
      left_inv := fun v => Subtype.ext (funext fun ⟨i, t⟩ => by
        by_cases h : τ i ≤ (t : ℕ)
        · simp [h, j]
        · simp [h, (mem_tailSubspace L).1 v.2 ⟨i, t⟩ (by simpa using h)])
      right_inv := fun w => funext fun ⟨i, t⟩ => by simp [j] }
  have hker : LinearMap.ker π = tailSubspace L τ := by
    ext v
    rw [LinearMap.mem_ker, mem_tailSubspace]
    exact ⟨fun h q hq => congrFun h ⟨q.1, ⟨q.2, hq⟩⟩, fun h => funext fun q => h _ q.2.2⟩
  let Q : (((Σ i, Fin (L i)) → ℂ) ⧸ tailSubspace L τ) ≃ₗ[ℂ] (Σ i, Fin (τ i)) → ℂ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans <| π.quotKerEquivOfSurjective <|
      LinearMap.funLeft_surjective_of_injective ℂ ℂ _ fun ⟨i, s⟩ ⟨i', s'⟩ h => by
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
        exact congrArg (Sigma.mk i) (Fin.castLE_injective _ (eq_of_heq h2))
  refine ⟨⟨by simp, tailSubspace_le_comap L c, ?_, ?_⟩, ?_⟩
  · refine (blockProd_of_linearEquiv _ E fun v => funext fun ⟨i, t⟩ => ?_).symm.trans
      (blockProd_stringsMap _ c _ h0)
    show stringsMap L c v.1 (j ⟨i, t⟩) = stringsMap (fun i => L i - τ i) c (v.1 ∘ j) ⟨i, t⟩
    rw [stringsMap_apply, stringsMap_apply]
    congr 1
    by_cases ht : 0 < (t : ℕ)
    · rw [if_pos ht, if_pos (show 0 < (t : ℕ) + τ i by omega)]
      exact congrArg v.1 (congrArg (Sigma.mk i) (Fin.ext (by
        show (t : ℕ) + τ i - 1 = (t : ℕ) - 1 + τ i; omega)))
    · rw [if_neg ht]
      split_ifs with h
      · exact (mem_tailSubspace L).1 v.2 _ (by
          change 0 < (t : ℕ) + τ i at h
          show (t : ℕ) + τ i - 1 < τ i; omega)
      · rfl
  · refine (blockProd_of_linearEquiv _ Q fun v => ?_).symm.trans (blockProd_stringsMap _ c _ h0)
    induction v using Submodule.Quotient.induction_on with | _ v
    funext ⟨i, s⟩
    show stringsMap L c v ⟨i, Fin.castLE (hτ i) s⟩ = stringsMap τ c (π v) ⟨i, s⟩
    rw [stringsMap_apply, stringsMap_apply]
    rfl
  · rw [E.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_sigma,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.card_fin]; have := hτ i; omega

/-- An invariant subspace that holds its parts in the single strings is one of tails. -/
theorem exists_eq_tailSubspace {U : Submodule ℂ ((Σ i, Fin (L i)) → ℂ)}
    (hU : U ≤ U.comap (stringsMap L c))
    (hfix : ∀ v ∈ U, ∀ i, (fun q : Σ i, Fin (L i) => if q.1 = i then v q else 0) ∈ U) :
    ∃ τ : Fin m → ℕ, (∀ i, τ i ≤ L i) ∧ U = tailSubspace L τ := by
  classical
  have hex : ∀ i, ∃ s, s = L i ∨ ∃ h : s < L i, ∃ v ∈ U, v ⟨i, ⟨s, h⟩⟩ ≠ 0 :=
    fun i => ⟨L i, Or.inl rfl⟩
  let τ := fun i => Nat.find (hex i)
  have hτ : ∀ i, τ i ≤ L i := fun i => Nat.find_le (Or.inl rfl)
  have hlow : U ≤ tailSubspace L τ := fun v hv => (mem_tailSubspace L).2 fun ⟨i, s⟩ hs => by
    by_contra h
    exact Nat.find_min (hex i) hs (Or.inr ⟨s.2, v, hv, h⟩)
  have hsingle : ∀ k i (s : Fin (L i)), L i = s + k + 1 → τ i ≤ (s : ℕ) →
      Pi.single (M := fun _ => ℂ) ⟨i, s⟩ 1 ∈ U := by
    intro k i
    induction k using Nat.strong_induction_on with | _ k ih
    intro s hk hs
    obtain h | ⟨hlt, v, hv, hne⟩ := Nat.find_spec (hex i)
    · exact absurd h (show τ i ≠ L i by omega)
    -- shift a leading vector to the place `s`
    have hshift : ∀ d, τ i + d < L i → ∃ u ∈ U, (∀ q : Σ i, Fin (L i), q.1 ≠ i → u q = 0) ∧
        (∀ t : Fin (L i), (t : ℕ) < τ i + d → u ⟨i, t⟩ = 0) ∧
        ∀ t : Fin (L i), (t : ℕ) = τ i + d → u ⟨i, t⟩ = v ⟨i, ⟨τ i, hlt⟩⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨_, hfix v hv i, fun q hq => if_neg hq, fun t ht => ?_, fun t ht => ?_⟩
        · rw [if_pos rfl]
          exact (mem_tailSubspace L).1 (hlow hv) ⟨i, t⟩ (by simpa using ht)
        · rw [if_pos rfl]
          exact congrArg v (congrArg (Sigma.mk i) (Fin.ext (by simpa using ht)))
      | succ d ihd =>
        intro hd
        obtain ⟨u, hu, ho, hb, hl⟩ := ihd (by omega)
        refine ⟨stringsMap L c u - c i • u, U.sub_mem (hU hu) (U.smul_mem _ hu), fun q hq => ?_,
          fun t ht => ?_, fun t ht => ?_⟩
        · simp [stringsMap_apply, ho q hq]
          exact fun _ => ho _ hq
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stringsMap_apply,
            add_sub_cancel_left]
          split_ifs with h0
          · exact hb _ (show (t : ℕ) - 1 < _ by omega)
          · rfl
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stringsMap_apply,
            add_sub_cancel_left]
          rw [if_pos (by omega)]
          exact hl _ (show (t : ℕ) - 1 = _ by omega)
    obtain ⟨u, hu, ho, hb, hl⟩ := hshift (s - τ i) (by omega)
    have hus : u ⟨i, s⟩ ≠ 0 := by
      rw [hl s (by omega)]
      exact hne
    have hrest : ∀ q ∈ Finset.univ.erase (⟨i, s⟩ : Σ i, Fin (L i)),
        u q • Pi.single (M := fun _ => ℂ) q 1 ∈ U := by
      rintro ⟨j, t⟩ hq
      by_cases hj : j = i
      · subst hj
        rcases lt_trichotomy (t : ℕ) (s : ℕ) with ht | ht | ht
        · simp [hb t (by omega)]
        · exact absurd (congrArg (Sigma.mk j) (Fin.ext ht)) (Finset.ne_of_mem_erase hq)
        · exact U.smul_mem _ (ih (L j - 1 - t) (by omega) t (by omega) (by omega))
      · simp [ho ⟨j, t⟩ hj]
    have hdec := pi_eq_sum_univ' (R := ℂ) u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, s⟩ : Σ i, Fin (L i)))] at hdec
    have := U.smul_mem (u ⟨i, s⟩)⁻¹ (U.sub_mem hu (U.sum_mem hrest))
    rwa [eq_sub_of_add_eq hdec.symm |>.symm, smul_smul, inv_mul_cancel₀ hus, one_smul] at this
  refine ⟨τ, hτ, le_antisymm hlow fun v hv => ?_⟩
  rw [pi_eq_sum_univ' (R := ℂ) v]
  refine U.sum_mem fun ⟨i, s⟩ _ => ?_
  by_cases hs : τ i ≤ (s : ℕ)
  · exact U.smul_mem _ (hsingle _ i s (show L i = s + (L i - 1 - s) + 1 by omega) hs)
  · simp [(mem_tailSubspace L).1 hv ⟨i, s⟩ (by simpa using hs)]

/-- The tails determine their places. -/
theorem tailSubspace_injective {τ' : Fin m → ℕ} (hτ : ∀ i, τ i ≤ L i) (hτ' : ∀ i, τ' i ≤ L i)
    (h : tailSubspace L τ = tailSubspace L τ') : τ = τ' := by
  classical
  refine funext fun i => ?_
  by_contra hne
  wlog hlt : τ i < τ' i generalizing τ τ'
  · exact this hτ' hτ h.symm (Ne.symm hne) (by omega)
  have hs : τ i < L i := hlt.trans_le (hτ' i)
  have hmem : Pi.single (M := fun _ => ℂ) (⟨i, ⟨τ i, hs⟩⟩ : Σ i, Fin (L i)) 1 ∈
      tailSubspace L τ := (mem_tailSubspace L).2 fun ⟨j, t⟩ ht => Pi.single_eq_of_ne (by
    rintro ⟨⟩
    exact lt_irrefl _ ht) _
  rw [h, mem_tailSubspace] at hmem
  simpa using hmem ⟨i, ⟨τ i, hs⟩⟩ hlt

/-- **The cuts of the model by the tails.** -/
theorem subspaceChi_typeCutSet_stringsMap (x y : MvPolynomial ℕ ℤ) (k : ℕ) :
    subspaceChi (typeCutSet (stringsMap L c) 0 x y ∩ {U | finrank ℂ U + k = ∑ i, L i}) =
      (((Fintype.piFinset fun i => Finset.range (L i + 1)).filter fun τ =>
        ∑ i, τ i = k ∧ ∏ i, complete ℤ (τ i : ℤ) = y ∧
          ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) = x).card : ℤ) := by
  classical
  set F := (Fintype.piFinset fun i => Finset.range (L i + 1)).filter fun τ =>
    ∑ i, τ i = k ∧ ∏ i, complete ℤ (τ i : ℤ) = y ∧
      ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) = x with hF
  let w : (Σ i, Fin (L i)) → ℤ := fun q => (q.1 : ℕ)
  set S := typeCutSet (stringsMap L c) 0 x y ∩ {U | finrank ℂ U + k = ∑ i, L i}
  have hmemF : ∀ {τ}, τ ∈ F ↔ (∀ i, τ i ≤ L i) ∧ ∑ i, τ i = k ∧
      ∏ i, complete ℤ (τ i : ℤ) = y ∧ ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) = x := fun {τ} => by
    simp [hF]
  have hinv : ∀ t : ℂ, t ≠ 0 → ∀ W ∈ S, W.map (coordScale w t) ∈ S := by
    rintro t ht W ⟨hW, hd⟩
    let e : ((Σ i, Fin (L i)) → ℂ) ≃ₗ[ℂ] (Σ i, Fin (L i)) → ℂ :=
      LinearEquiv.piCongrRight fun q => LinearEquiv.smulOfUnit (Units.mk0 t ht ^ w q)
    have he : e.toLinearMap = coordScale w t := LinearMap.ext fun v => funext fun q => by
      simp [e, coordScale_apply, LinearEquiv.smulOfUnit, Units.smul_def]
    have hc : e.toLinearMap ∘ₗ stringsMap L c ∘ₗ e.symm.toLinearMap = stringsMap L c := by
      refine LinearMap.ext fun u => ?_
      obtain ⟨v, rfl⟩ := e.surjective u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
      funext q
      rw [show (e v) = coordScale w t v from LinearMap.congr_fun he v,
        show e (stringsMap L c v) = coordScale w t (stringsMap L c v) from
          LinearMap.congr_fun he _, coordScale_apply, stringsMap_apply, stringsMap_apply,
        coordScale_apply]
      split_ifs
      · rw [coordScale_apply]
        ring
      · ring
    have himg := image_typeCutSet_conj e (stringsMap L c) 0 x y
    rw [hc, LinearMap.zero_comp, he] at himg
    refine ⟨himg ▸ mem_image_of_mem _ hW, ?_⟩
    rw [← he, mem_ofPred_eq, e.finrank_map_eq]
    exact hd
  have hfixed : {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W} =
      ⋃ τ ∈ F, {tailSubspace L τ} := by
    ext W
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨-, hW, hx, hy⟩, hd⟩, hfix⟩
      have hP := (map_coordScale_eq_self_iff w W).1 hfix
      obtain ⟨τ, hτ, rfl⟩ := exists_eq_tailSubspace L c hW fun v hv i =>
        (toMatrix_subspaceCoord_mulVec_eq_self_iff W _).1 <| funext fun q => by
          have hv' := congrFun ((toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv) q
          simp only [Matrix.mulVec, dotProduct] at hv' ⊢
          by_cases hq : q.1 = i
          · rw [if_pos hq]
            conv_rhs => rw [← hv']
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r.1 = i
            · rw [if_pos hr]
            · rw [hP q r (by
                simp only [w, ne_eq, Nat.cast_inj, Fin.val_inj, hq]; exact Ne.symm hr)]
              ring
          · rw [if_neg hq]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : r.1 = i
            · rw [hP q r (by simp only [w, ne_eq, Nat.cast_inj, Fin.val_inj, hr]; exact hq)]
              ring
            · rw [if_neg hr, mul_zero]
      obtain ⟨⟨-, _, hx', hy'⟩, hd'⟩ := tailSubspace_mem_typeCutSet L c hτ
      have hd : finrank ℂ (tailSubspace L τ) + k = ∑ i, L i := hd
      exact ⟨τ, hmemF.2 ⟨hτ, by omega, hy'.symm.trans hy, hx'.symm.trans hx⟩, rfl⟩
    · rintro ⟨τ, hτF, rfl⟩
      obtain ⟨hτ, hk, hy, hx⟩ := hmemF.1 hτF
      obtain ⟨hcut, hd⟩ := tailSubspace_mem_typeCutSet L c hτ
      rw [hy, hx] at hcut
      refine ⟨⟨hcut, show _ + k = _ by omega⟩, fun t ht => ?_⟩
      refine le_antisymm ?_ fun v hv => ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact (mem_tailSubspace L).2 fun q hq => by
          rw [coordScale_apply, (mem_tailSubspace L).1 hv q hq, mul_zero]
      · refine ⟨fun q => (t ^ w q)⁻¹ * v q, (mem_tailSubspace L).2 fun q hq => by
          rw [(mem_tailSubspace L).1 hv q hq, mul_zero], funext fun q => ?_⟩
        rw [coordScale_apply, mul_inv_cancel_left₀ (zpow_ne_zero _ ht)]
  rw [subspaceChi_eq_fixed (S := S) w
    (isConstructible_typeCutSet_inter _ _ _ _ (fun d => d + k = ∑ i, L i)) hinv]
  show subspaceChi {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W} = _
  rw [hfixed, subspaceChi]
  simp only [image_iUnion₂, image_singleton]
  rw [chi_iUnion_finset F (fun τ _ => (isAlgebraic_singleton _).isConstructible)
    fun τ hτ τ' hτ' hne => disjoint_singleton.2 fun h => hne
      (tailSubspace_injective L (hmemF.1 hτ).1 (hmemF.1 hτ').1 (subspaceCoord_injective h))]
  simp [chi_singleton]

/-- The substitution on one complete function. -/
theorem shrink_complete (l : ℕ) :
    shrink (complete ℤ (l : ℤ)) = ∑ j ∈ Finset.range (l + 1),
      PowerSeries.C (complete ℤ ((l - j : ℕ) : ℤ) * elementary j) * (-PowerSeries.X) ^ j := by
  rcases l with _ | l
  · simp [complete]
  · rw [show complete ℤ ((l + 1 : ℕ) : ℤ) = MvPolynomial.X l by simp [complete]; rfl, shrink,
      MvPolynomial.eval₂Hom_X']
    exact Finset.sum_congr rfl fun j hj => by
      rw [Nat.cast_sub (by simpa using hj)]
      push_cast
      rfl

/-- The substitution of elementary functions takes a complete function to an elementary one. -/
theorem elementaryHom_complete (l : ℕ) : elementaryHom (complete ℤ (l : ℤ)) = elementary l := by
  rcases l with _ | l
  · simp [complete]
  · rw [show complete ℤ ((l + 1 : ℕ) : ℤ) = MvPolynomial.X l by simp [complete]; rfl,
      elementaryHom, MvPolynomial.eval₂Hom_X']

/-- **The substitution on a type is a sum over the invariant subspaces.** -/
theorem coeff_shrink_blockProd {ι : Type} [Fintype ι] [DecidableEq ι] (a : End ℂ (ι → ℂ))
    (k : ℕ) :
    PowerSeries.coeff k (shrink (blockProd (fun j => complete ℤ j) a)) =
      ∑ q ∈ typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι),
        subspaceChi (typeCutSet a 0 q.2 q.1 ∩ {U | finrank ℂ U + k = Fintype.card ι}) •
          ((-1) ^ k * elementaryHom q.1 * q.2) := by
  classical
  obtain ⟨m, L, c, b, hL, -, hb⟩ := exists_jordanBasis a
  set e := b.equivFun
  have hconj : e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap = stringsMap L c := by
    refine (Pi.basisFun ℂ _).ext fun q => ?_
    rw [Pi.basisFun_apply, stringsMap_single]
    have h1 : ∀ q, e (b q) = Pi.single q 1 := fun q => by
      funext r
      simp [e, Pi.single_apply, eq_comm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h1 q, e.symm_apply_apply, hb, map_add, map_smul, h1]
    split_ifs with h
    · rw [h1]
    · rw [map_zero]
  have hcard : Fintype.card ι = ∑ i, L i := by
    rw [← finrank_fintype_fun_eq_card ℂ, finrank_eq_card_basis b, Fintype.card_sigma]
    simp
  have hchi : ∀ x y, subspaceChi (typeCutSet a 0 x y ∩ {U | finrank ℂ U + k = Fintype.card ι}) =
      subspaceChi (typeCutSet (stringsMap L c) 0 x y ∩ {U | finrank ℂ U + k = ∑ i, L i}) :=
    fun x y => by
      rw [← hconj, hcard, ← subspaceChi_typeCutSet_inter_conj e a 0 x y (fun d => d + k = ∑ i, L i),
        LinearMap.zero_comp]
  set F := (Fintype.piFinset fun i => Finset.range (L i + 1)).filter fun τ => ∑ i, τ i = k
  have hmem : ∀ τ ∈ F, (∏ i, complete ℤ (τ i : ℤ), ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ)) ∈
      typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι) := fun τ hτ => by
    obtain ⟨⟨-, hs, hx, hy⟩, -⟩ := tailSubspace_mem_typeCutSet L c (τ := τ) fun i => by
      have := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hτ).1 i
      simpa [Nat.lt_succ_iff] using this
    have h := types_mem_typeSet hs
    rw [hx, hy, Fintype.card_sigma] at h
    simp only [Fintype.card_fin] at h
    rw [Finset.mem_product, hcard]
    exact ⟨h.2, h.1⟩
  have hterm : ∀ τ : Fin m → ℕ,
      (-1 : MvPolynomial ℕ ℤ) ^ k * elementaryHom (∏ i, complete ℤ (τ i : ℤ)) *
        ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) =
      (-1) ^ k * ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) * elementary (τ i) := fun τ => by
    simp only [map_prod, elementaryHom_complete, Finset.prod_mul_distrib]
    ring
  rw [blockProd_jordanBasis _ hL b hb, map_prod]
  simp only [shrink_complete]
  rw [Finset.prod_univ_sum, map_sum]
  have hexp : ∀ τ : Fin m → ℕ, PowerSeries.coeff k (∏ i, PowerSeries.C
      (complete ℤ ((L i - τ i : ℕ) : ℤ) * elementary (τ i)) * (-PowerSeries.X) ^ τ i) =
      if ∑ i, τ i = k then
        (-1) ^ k * ∏ i, complete ℤ ((L i - τ i : ℕ) : ℤ) * elementary (τ i) else 0 := fun τ => by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, neg_pow,
      show (-1 : PowerSeries (MvPolynomial ℕ ℤ)) = PowerSeries.C (-1) by simp, ← map_pow,
      ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : ∑ i, τ i = k
    · rw [if_pos h, if_pos h.symm, h, mul_one, mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  simp only [hexp]
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hchi, subspaceChi_typeCutSet_stringsMap, zsmul_eq_mul, Int.cast_natCast,
    Finset.sum_congr rfl fun τ hτ => ?_, Finset.sum_const, nsmul_eq_mul]
  · congr 2
    rw [Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun τ _ => by simp [Prod.ext_iff])
  · rw [← (Finset.mem_filter.1 hτ).2]
    exact (hterm τ).symm

end SkeinStructure.PlaneCurve

end
