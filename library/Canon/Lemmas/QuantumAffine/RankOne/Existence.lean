import Canon.Lemmas.QuantumAffine.RankOne.Character

/-!
# Simple rank-one modules

Every monomial with nonnegative exponents is the highest monomial of a finite-dimensional simple
type-one module over the relations of the quantum loop algebra of `sl₂`.

## Main statements

* `QuantumAffine.RankOne.SlTwoModule.exists_isSimple_highest`.
-/

open Module

namespace QuantumAffine.RankOne

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- A monomial with nonnegative exponents is a subset monomial with empty subset. -/
theorem exists_subsetExponent_empty_eq {m : Unit × kˣ →₀ ℤ} (hm : ∀ a, 0 ≤ m ((), a)) :
    ∃ (n : ℕ) (a : Fin n → kˣ), subsetExponent q a ∅ = m := by
  classical
  induction m using Finsupp.induction with
  | zero => exact ⟨0, fun r => r.elim0, by simp [subsetExponent]⟩
  | single_add x b r hxr hb ih =>
    obtain ⟨⟨⟩, c⟩ := x
    have hr0 : r ((), c) = 0 := Finsupp.notMem_support_iff.1 hxr
    obtain ⟨n, a, hr⟩ := ih fun a => by
      rcases eq_or_ne a c with rfl | hne
      · exact hr0.ge
      · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne
          (show ((), a) ≠ ((), c) from fun h => hne (congrArg Prod.snd h))] using hm a
    have hb0 : 0 ≤ b := by simpa [hr0] using hm c
    refine ⟨n + b.toNat, Fin.append a fun _ => c, ?_⟩
    rw [← hr, add_comm (Finsupp.single _ b)]
    simp [subsetExponent, Fin.sum_univ_add, Int.toNat_of_nonneg hb0]

namespace SlTwoModule

variable [CharZero k] [IsAlgClosed k] {hq : (q : k) - (q : k)⁻¹ ≠ 0}

/-- **Simple modules with given highest monomial exist.** -/
theorem exists_isSimple_highest (hqo : ¬ IsOfFinOrder q) {n : ℕ} (a : Fin n → kˣ) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (S : SlTwoModule q hq W) (w : W), S.action.IsSimple ∧ w ≠ 0 ∧ (∀ m, S.raise m w = 0) ∧
      ∀ x, S.action.cartan x w =
        monomialEigen slTwoSymmetriser q (subsetExponent q a ∅) x • w := by
  classical
  obtain ⟨M, v, hmult, hv0, hvr, hvp⟩ := exists_subsetMult hq a
  set p := monomialEigen slTwoSymmetriser q (subsetExponent q a ∅) with hp
  have hinj : ∀ {a b : ℤ}, (q : k) ^ a = (q : k) ^ b → a = b := fun {a b} h =>
    injective_zpow_iff_not_isOfFinOrder.2 hqo (Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]; exact h))
  have hone : M.mult p = 1 := by
    rw [hmult, subsetMult, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun s t => Subtype.ext ?_⟩, ⟨⟨∅, rfl⟩⟩⟩
    suffices h : ∀ S, monomialEigen slTwoSymmetriser q (subsetExponent q a S) = p → S = ∅ from
      (h s s.2).trans (h t t.2).symm
    intro S hS
    have := congrFun hS (.inl ((), 0))
    rw [monomialEigen_subsetExponent_zero, hp, monomialEigen_subsetExponent_zero] at this
    have := hinj this
    rw [Finset.card_empty] at this
    exact Finset.card_eq_zero.1 (by omega)
  have hd : ∀ i, (q : k) ^ slTwoSymmetriser i - ((q : k) ^ slTwoSymmetriser i)⁻¹ ≠ 0 := fun _ => by
    simpa [slTwoSymmetriser] using hq
  set Z : Submodule k (Finset (Fin n) → k) := ⨆ l, M.action.layer v l with hZ
  have hst := fun (i : Unit) (m : ℤ) x u hu =>
    M.action.iSup_layer_stable hd hvp (fun _ m => hvr m) i m x u hu
  have hZs : M.action.IsStable Z :=
    ⟨fun i m u hu => (hst i m (.inl (i, 0)) u hu).1,
      fun i m u hu => (hst i m (.inl (i, 0)) u hu).2.1,
      fun x u hu => (hst () 0 x u hu).2.2⟩
  let t : Z := ⟨v, le_iSup (M.action.layer v) 0 (Submodule.mem_span_singleton_self v)⟩
  have ht0 : t ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  obtain ⟨htp, htr⟩ := M.restrict_highest hZs (t := t) hvp hvr
  have hTp : finrank k ((M.restrict hZs).action.lSpace p) = 1 := by
    have h1 : 1 ≤ (M.restrict hZs).mult p := (M.restrict hZs).one_le_mult ht0 htp
    have h2 : (M.restrict hZs).mult p + (M.quotient hZs).mult p = 1 :=
      (congrFun (M.mult_eq_add hZs) p).symm.trans hone
    have h3 : 0 ≤ (M.quotient hZs).mult p := Nat.cast_nonneg _
    have h4 : (M.restrict hZs).mult p = 1 := by omega
    exact Int.ofNat_inj.1 h4
  have hgen := M.iSup_layer_restrict hZs hZ t rfl
  generalize M.restrict hZs = T at htp htr hgen hTp
  obtain ⟨U, hU, htU, hQ⟩ := T.exists_isSimple_quotient ((Submodule.mem_iInf _).2 fun x =>
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (htp x))) ht0 hTp hgen
  refine ⟨Z ⧸ U, inferInstance, inferInstance, inferInstance, T.quotient hU, U.mkQ t, hQ,
    fun h => htU ((Submodule.Quotient.mk_eq_zero U).1 h),
    fun m => (congrArg U.mkQ (htr m)).trans (map_zero _), fun x => ?_⟩
  rw [← map_smul, ← htp x]
  rcases x with x | x <;> rfl

end SlTwoModule

end QuantumAffine.RankOne
