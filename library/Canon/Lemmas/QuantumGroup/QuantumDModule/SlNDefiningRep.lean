/-
The defining representation of `U_t(sl_N)` by its highest weight.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNHecke
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNLOperators
import Canon.Lemmas.QuantumGroup.TypeOneSimple

/-!
# The defining representation by its highest weight

The defining representation of `U_t(sl_N)` is irreducible, and for a generic parameter it is up to
isomorphism the only irreducible representation with a highest weight vector of weight
`(1, 0, …, 0)`.

## Main results

* `QuantumGroup.SlN.isIrreducibleRep_definingRep`: irreducibility, at every parameter.
* `QuantumGroup.SlN.exists_equiv_definingRep_iff`: the characterisation.
-/

universe u

noncomputable section

namespace QuantumGroup.SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

open CartanDatum.simplyConnectedQuantumGroup

/-- `E_i` carries a column to the multiple of `e_i` by its next entry. -/
theorem definingRep_E_apply (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (i : Fin m) (x : Fin (m + 1) → k) :
    (definingRep m q hq).ρ (E (CartanDatum.typeA m) k (q ^ (m + 1)) i) x =
      x i.succ • (Pi.single i.castSucc 1 : Fin (m + 1) → k) := by
  let f : (Fin (m + 1) → k) →ₗ[k] Fin (m + 1) → k :=
    (definingRep m q hq).ρ (E (CartanDatum.typeA m) k (q ^ (m + 1)) i)
  have hf : f = (LinearMap.toSpanSingleton k _ (Pi.single i.castSucc 1)).comp
      (LinearMap.proj i.succ) := LinearMap.pi_ext' fun a => LinearMap.ext_ring <| by
    refine ((definingRep_ρ_apply m q hq a).1 i).trans ?_
    by_cases h : a = i.succ
    · simp [h]; rfl
    · simp [h, Ne.symm h]; rfl
  exact LinearMap.congr_fun hf x

/-- **The defining representation is irreducible.** -/
theorem isIrreducibleRep_definingRep (hq : (q ^ (m + 1)) ^ 2 ≠ 1) :
    Hopf.IsIrreducibleRep (definingRep m q hq).ρ := by
  refine ⟨inferInstanceAs (Nontrivial (Fin (m + 1) → k)), fun N hN => or_iff_not_imp_left.2
    fun h0 => ?_⟩
  change Submodule k (Fin (m + 1) → k) at N
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 h0
  -- the first basis vector is in the submodule
  have h1 : ∀ j : Fin (m + 1), ∀ x ∈ N, x j ≠ 0 → (∀ a, j < a → x a = 0) →
      (Pi.single 0 1 : Fin (m + 1) → k) ∈ N := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro x hx hxj hxa
      have e : (Pi.single 0 1 : Fin (m + 1) → k) = (x 0)⁻¹ • x := by
        funext a
        by_cases ha : a = 0
        · simp [ha, inv_mul_cancel₀ hxj]
        · simp [ha, hxa a (Fin.pos_of_ne_zero ha)]
      exact e ▸ N.smul_mem _ hx
    | succ i ih =>
      intro x hx hxj hxa
      refine ih (x i.succ • Pi.single i.castSucc 1) ?_ (by simpa using hxj) fun a ha => ?_
      · exact definingRep_E_apply hq i x ▸ hN _ x hx
      · simp [ha.ne']
  -- so are the others
  have h2 : ∀ j : Fin (m + 1), (Pi.single j 1 : Fin (m + 1) → k) ∈ N := by
    intro j
    induction j using Fin.induction with
    | zero =>
      obtain ⟨j, hj, hj'⟩ := (Set.toFinite {a | x a ≠ 0}).exists_maximal (Function.ne_iff.1 hx0)
      exact h1 j x hx hj fun b hb => by_contra fun hb0 => (hj' hb0 hb.le).not_gt hb
    | succ i ih =>
      have := hN (F (CartanDatum.typeA m) k (q ^ (m + 1)) i) _ ih
      exact ((definingRep_ρ_apply m q hq i.castSucc).2.1 i).trans (if_pos rfl) ▸ this
  refine eq_top_iff.2 ((Pi.basisFun k (Fin (m + 1))).span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact h2 a

/-- The highest weight of the defining representation. -/
theorem isHighestVector_definingRep (hq : (q ^ (m + 1)) ^ 2 ≠ 1) :
    IsHighestVector m q (definingRep m q hq) (fun i => if (i : ℕ) = 0 then 1 else 0)
      (Pi.single 0 1 : Fin (m + 1) → k) := by
  refine ⟨?_, fun i => ((definingRep_ρ_apply m q hq 0).1 i).trans
    (if_neg (Fin.succ_ne_zero i).symm)⟩
  have e : (fun i : Fin m => if (i : ℕ) = 0 then (1 : ℤ) else 0) = fun i : Fin m =>
      (if (0 : Fin (m + 1)) = i.castSucc then 1 else 0) -
        if (0 : Fin (m + 1)) = i.succ then 1 else 0 := by
    funext i
    simp [Fin.ext_iff, eq_comm]
  exact e ▸ isWeightVector_single m q hq 0

/-- **The defining representation by its highest weight**: for `q` no root of unity it is, up to
isomorphism, the irreducible representation with a highest weight vector of weight
`(1, 0, …, 0)`. -/
theorem exists_equiv_definingRep_iff (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))) :
    (∃ e : (definingRep m q hq).V ≃ₗ[k] W.V,
        Hopf.IsRepHom (definingRep m q hq).ρ W.ρ e.toLinearMap) ↔
      Hopf.IsIrreducibleRep W.ρ ∧
        ∃ v : W.V, v ≠ 0 ∧ IsHighestVector m q W (fun i => if (i : ℕ) = 0 then 1 else 0) v := by
  have hV := isIrreducibleRep_definingRep (k := k) hq
  obtain ⟨v, hv0, hv⟩ : ∃ v : (definingRep m q hq).V, v ≠ 0 ∧
      IsHighestVector m q (definingRep m q hq) (fun i => if (i : ℕ) = 0 then 1 else 0) v :=
    ⟨_, Pi.single_ne_zero_iff.2 one_ne_zero, isHighestVector_definingRep hq⟩
  constructor
  · rintro ⟨e, he⟩
    have he' : ∀ u x, e ((definingRep m q hq).ρ u x) = W.ρ u (e x) := fun u x =>
      LinearMap.congr_fun (he u) x
    have := hV.1
    refine ⟨⟨e.symm.toEquiv.nontrivial, fun N hN => ?_⟩, e v,
      fun h => hv0 (e.map_eq_zero_iff.1 h), fun x => ?_, fun i => ?_⟩
    · rw [← Submodule.map_comap_eq_of_surjective e.surjective N]
      refine (hV.2 (N.comap e.toLinearMap) fun u x hx => ?_).imp (fun h => ?_) fun h => ?_
      · exact Submodule.mem_comap.2 ((he' u x).symm ▸ hN u _ hx : e _ ∈ N)
      · rw [h, Submodule.map_bot]
      · rw [h, Submodule.map_top, LinearEquiv.range]
    · rw [← he', hv.1 x, map_smul]
    · rw [← he', hv.2 i, map_zero]
  · rintro ⟨hW, w, hw0, hw⟩
    obtain ⟨e, he, -⟩ := Uq.exists_equiv_of_highest (isTorusForm_torusForm hgen) (pow_ne_one hgen)
      (μ := fun _ => 1) (fun i => by
        simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, (CartanDatum.typeA m).d_pos i])
      hV hW
      ((isWeightVector_iff _ _ _).1 hv.1) hv0 hv.2 ((isWeightVector_iff _ _ _).1 hw.1) hw0 hw.2
    exact ⟨e, he⟩

end QuantumGroup.SlN
