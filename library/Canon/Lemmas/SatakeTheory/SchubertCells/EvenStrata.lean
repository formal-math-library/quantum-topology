import Canon.Lemmas.SatakeTheory.PinningPart2.ParityStrata

/-!
# Strata with classes in even degrees only

Let an object be stratified with extensions by zero in short exact sequences and suppose that the
extensions of each stratum into a fixed object live in one degree, twice some number, as those of
the cells of a paved variety do. Then the long exact sequences split: the extensions of a closed
union live in even degrees, every class of a maximal stratum extends, and the dimensions add up.

## Main results

* `LanglandsStatement.ExtStratification.surjective_extPrecomp_incl`: classes of open strata extend.
* `LanglandsStatement.ExtStratification.finrank_ext_eq_sum`: the dimensions add up.
-/

noncomputable section

open CategoryTheory Abelian Limits

universe s w v u t

namespace LanglandsStatement.ExtStratification

variable {Λ : Type s} [PartialOrder Λ] [Finite Λ] {k : Type t} [Field k] {𝒞 : Type u}
  [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] (S : ExtStratification Λ 𝒞) (Y : 𝒞) {c : Λ → ℕ}
  (hconc : ∀ a q, q ≠ 2 * c a → Subsingleton (Ext (S.stratumObj a) Y q))

omit [HasExt.{w} 𝒞] in
/-- A maximal member of a non-empty lower set. -/
theorem exists_maximal_of_ne_bot {C : LowerSet Λ} (h : C ≠ ⊥) : ∃ a, Maximal (· ∈ C) a :=
  (Set.toFinite (C : Set Λ)).exists_maximal <| Set.nonempty_iff_ne_empty.2 fun he =>
    h (SetLike.coe_injective (by simpa using he))

omit [Finite Λ] in
include hconc in
/-- The strata live in even degrees. -/
theorem subsingleton_stratum_of_odd (a : Λ) (q : ℕ) (hq : Odd (q + 0)) :
    Subsingleton (Ext (S.stratumObj a) Y q) :=
  hconc a q (by rintro rfl; exact Nat.not_odd_iff_even.2 (even_two_mul _) hq)

variable [Linear k 𝒞]

include hconc in
/-- Every class of a maximal stratum extends to the closed union. -/
theorem surjective_extPrecomp_incl {C : LowerSet Λ} {a : Λ} (ha : Maximal (· ∈ C) a) (q : ℕ) :
    Function.Surjective (extPrecomp (k := k) (S.incl ha) Y q) := fun β => by
  by_cases hq : q = 2 * c a
  · subst hq
    have := S.subsingleton_closedObj_of_parity Y 0 (C.erase a)
      (fun b _ => S.subsingleton_stratum_of_odd Y hconc b) (1 + 2 * c a) ⟨c a, by ring⟩
    exact Ext.contravariant_sequence_exact₁ (S.shortExact ha) Y β rfl (Subsingleton.elim _ _)
  · have := hconc a q hq
    exact ⟨0, Subsingleton.elim _ _⟩

include hconc in
/-- The dimensions of the extensions of a closed union are the sums of those of its strata. -/
theorem finrank_ext_eq_sum
    [∀ a q, FiniteDimensional k (Ext (S.stratumObj a) Y q)] (C : LowerSet Λ)
    (q : ℕ) :
    FiniteDimensional k (Ext (S.closedObj C) Y q) ∧
      Module.finrank k (Ext (S.closedObj C) Y q) =
        ∑ a ∈ (Set.toFinite (C : Set Λ)).toFinset, Module.finrank k (Ext (S.stratumObj a) Y q) := by
  classical
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    by_cases h : C = ⊥
    · have : Subsingleton (Ext (S.closedObj C) Y q) := subsingleton_of_forall_eq 0 fun β => by
        rw [← Ext.mk₀_id_comp β, (show IsZero (S.closedObj C) from h.symm ▸ S.isZero_bot).eq_of_src (𝟙 (S.closedObj C)) 0,
          Ext.mk₀_zero, Ext.zero_comp]
      refine ⟨inferInstance, Module.finrank_zero_of_subsingleton.trans
        (Finset.sum_eq_zero fun a ha => ?_).symm⟩
      rw [Set.Finite.mem_toFinset, h] at ha
      exact absurd ha (by simp)
    obtain ⟨a, ha⟩ := exists_maximal_of_ne_bot h
    obtain ⟨hfin, hdim⟩ := ih _ (LowerSet.erase_lt.2 ha.1)
    have hinj : Function.Injective
        (extPrecomp (k := k) (S.restr (LowerSet.erase_le (s := C) (a := a))) Y q) :=
      S.injective_restr_of_parity Y 0 C (fun b _ => S.subsingleton_stratum_of_odd Y hconc b)
        (LowerSet.erase_lt.2 ha.1) q
    have hsurj := S.surjective_extPrecomp_incl (k := k) Y hconc ha q
    have hex : Function.Exact
        (extPrecomp (k := k) (S.restr (LowerSet.erase_le (s := C) (a := a))) Y q)
        (extPrecomp (k := k) (S.incl ha) Y q) := fun β => by
      refine ⟨fun hβ => Ext.contravariant_sequence_exact₂ (S.shortExact ha) Y β hβ, ?_⟩
      rintro ⟨γ, rfl⟩
      change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp γ (zero_add q)) (zero_add q) = 0
      rw [Ext.mk₀_comp_mk₀_assoc, S.incl_restr_zero, Ext.mk₀_zero, Ext.zero_comp]
    have hfinC : FiniteDimensional k (Ext (S.closedObj C) Y q) :=
      Module.Finite.of_exact hex hsurj
    refine ⟨hfinC, ?_⟩
    have hsplit := LinearMap.finrank_range_add_finrank_ker (extPrecomp (k := k) (S.incl ha) Y q)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, LinearMap.exact_iff.1 hex,
      LinearMap.finrank_range_of_inj hinj, hdim] at hsplit
    rw [← hsplit, ← Finset.sum_insert (s := (Set.toFinite (C.erase a : Set Λ)).toFinset)
      (f := fun b => Module.finrank k (Ext (S.stratumObj b) Y q)) (by simp)]
    refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
    simp only [Finset.mem_insert, Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨fun hb => hb.elim (fun e => e ▸ ha.1) fun hb => LowerSet.erase_le hb,
      fun hb => (eq_or_ne b a).imp id (StratifiedCohomology.mem_erase_of_ne ha hb)⟩

end LanglandsStatement.ExtStratification

end
