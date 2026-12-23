import Canon.Lemmas.LanglandsStatement.ExtDegeneration
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A count that makes restriction to a closed union injective

Let an object be stratified, `D ≤ C` closed unions and `Y` an object. The extensions of `C` by `Y`
modulo those coming from `D` have dimension at most the sum of those of the strata in `C` outside
`D`; if there is equality in every degree, restriction from `C` to `D` is injective on extensions.
A lower bound comes from classes out of `A` that pair to zero with everything coming from `D` and
are detected by the composition pairing followed by a functional.

For the quasi-minuscule Schubert variety this gives parity at the apex from the Betti numbers of
the open orbit.

## Main results

* `LanglandsStatement.ExtStratification.finrank_quotient_range_restr_le`
* `LanglandsStatement.ExtStratification.injective_restr_of_finrank_le`
* `LanglandsStatement.ExtStratification.injective_restr_of_pairing`
-/

noncomputable section

universe s w v u t

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Module

namespace LanglandsStatement.ExtStratification

variable {k : Type t} [Field k] {Λ : Type s} [PartialOrder Λ] {𝒞 : Type u} [Category.{v} 𝒞]
  [Abelian 𝒞] [Linear k 𝒞] [HasExt.{w} 𝒞] (T : ExtStratification Λ 𝒞) (Y : 𝒞)

/-- Restricting twice is restricting once. -/
theorem extPrecomp_restr_restr {C D E : LowerSet Λ} (h : D ≤ C) (h' : E ≤ D) (q : ℕ) :
    (extPrecomp (k := k) (T.restr h) Y q).comp (extPrecomp (T.restr h') Y q) =
      extPrecomp (T.restr (h'.trans h)) Y q :=
  LinearMap.ext fun β => by
    simp [extPrecomp, ← T.restr_restr h h', ← Ext.mk₀_comp_mk₀_assoc]

/-- Classes that vanish on an open stratum come from the rest. -/
theorem ker_incl_eq_range_restr {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) (q : ℕ) :
    LinearMap.ker (extPrecomp (k := k) (T.incl h) Y q) =
      LinearMap.range (extPrecomp (T.restr (LowerSet.erase_le (s := C) (a := a))) Y q) := by
  refine le_antisymm (fun β hβ => Ext.contravariant_sequence_exact₂ (T.shortExact h) Y β hβ) ?_
  rintro _ ⟨γ, rfl⟩
  simp [extPrecomp, Ext.mk₀_comp_mk₀_assoc, T.incl_restr_zero]

/-- Restriction is injective on extensions once every class on the open stratum extends. -/
theorem injective_restr_erase {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a)
    (hsurj : ∀ q, Function.Surjective (extPrecomp (k := k) (T.incl h) Y q)) (q : ℕ) :
    Function.Injective (extPrecomp (k := k)
      (T.restr (LowerSet.erase_le (s := C) (a := a))) Y q) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  cases q with
  | zero =>
    have := (T.shortExact h).epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y _
      (hz.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
  | succ q =>
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₃ (T.shortExact h) Y z hz (add_comm 1 q)
    obtain ⟨b, rfl⟩ := hsurj q w
    exact (T.shortExact h).extClass_comp_assoc b

variable [Finite Λ]

/-- A stratum of `C` outside `D` whose removal leaves a closed union containing `D`. -/
theorem exists_maximal_not_mem {C D : LowerSet Λ} (hlt : D < C) :
    ∃ a, Maximal (· ∈ C) a ∧ a ∉ D ∧ D ≤ C.erase a := by
  obtain ⟨x, hxC, hxD⟩ := Set.exists_of_ssubset (s := (D : Set Λ)) (t := C)
    (Set.ssubset_iff_subset_ne.2 ⟨hlt.le, fun h => hlt.ne (SetLike.coe_injective h)⟩)
  obtain ⟨a, ha⟩ := ((Set.toFinite (C : Set Λ)).subset Set.sdiff_subset).exists_maximal
    (⟨x, hxC, hxD⟩ : ((C : Set Λ) \ D).Nonempty)
  exact ⟨a, ⟨ha.1.1, fun b hb hab => ha.2 ⟨hb, fun hbD => ha.1.2 (D.lower hab hbD)⟩ hab⟩, ha.1.2,
    fun b hb => ⟨hlt.le hb, fun hab => ha.1.2 (D.lower hab hb)⟩⟩

omit [Finite Λ] in
/-- The strata of `C` outside `D` are a maximal one and those of the rest. -/
theorem sdiff_eq_insert_erase {C D : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) (ha : a ∉ D) :
    (C : Set Λ) \ D = insert a ((C.erase a : Set Λ) \ D) := by
  ext b
  by_cases hb : b = a
  · subst hb
    simpa using ⟨h.1, ha⟩
  · constructor
    · exact fun hbC => .inr ⟨StratifiedCohomology.mem_erase_of_ne h hbC.1 hb, hbC.2⟩
    · rintro (rfl | hbE)
      · exact absurd rfl hb
      · exact ⟨hbE.1.1, hbE.2⟩

/-- The dimensions of extensions of a closed union modulo those of a smaller one are bounded by
those of the strata outside, with the equality case one stratum at a time. -/
theorem quotient_range_restr_bound {C D : LowerSet Λ} (hlt : D < C) (q : ℕ)
    (hfin : ∀ a ∈ C, a ∉ D → Module.Finite k (Ext (T.stratumObj a) Y q)) :
    Module.Finite k
        (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) ∧
      finrank k
          (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) ≤
        ∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q) ∧
      ∀ a (h : Maximal (· ∈ C) a), a ∉ D → D ≤ C.erase a →
        (∑ᶠ b ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q)) ≤ finrank k
          (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) →
        Function.Surjective (extPrecomp (k := k) (T.incl h) Y q) ∧
          ∀ hE : D < C.erase a,
            (∑ᶠ b ∈ (C.erase a : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q)) ≤ finrank k
              (Ext (T.closedObj (C.erase a)) Y q ⧸
                LinearMap.range (extPrecomp (k := k) (T.restr hE.le) Y q)) := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    -- the bound for the removal of one stratum
    suffices key : ∀ a (h : Maximal (· ∈ C) a), a ∉ D → D ≤ C.erase a → ∃ m : ℕ,
        (∀ hE : D < C.erase a, m = finrank k (Ext (T.closedObj (C.erase a)) Y q ⧸
          LinearMap.range (extPrecomp (k := k) (T.restr hE.le) Y q))) ∧
        m ≤ ∑ᶠ b ∈ (C.erase a : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q) ∧
        Module.Finite k
          (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) ∧
        finrank k
            (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) ≤
          finrank k (LinearMap.range (extPrecomp (k := k) (T.incl h) Y q)) + m by
      have hsplit : ∀ a, Maximal (· ∈ C) a → a ∉ D →
          ∑ᶠ b ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q) =
            finrank k (Ext (T.stratumObj a) Y q) +
              ∑ᶠ b ∈ (C.erase a : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q) :=
        fun a h ha => by
          rw [sdiff_eq_insert_erase h ha, finsum_mem_insert _
            (fun hb => hb.1.2 le_rfl) (Set.toFinite _)]
      obtain ⟨a, h, ha, hD⟩ := exists_maximal_not_mem hlt
      obtain ⟨m, -, hm, hf, hb⟩ := key a h ha hD
      have := hfin a h.1 ha
      refine ⟨hf, ?_, fun a h ha hD hle => ?_⟩
      · rw [hsplit a h ha]
        exact hb.trans (add_le_add (Submodule.finrank_le _) hm)
      · obtain ⟨m, hm', hm, -, hb⟩ := key a h ha hD
        have := hfin a h.1 ha
        have hr := Submodule.finrank_le (LinearMap.range (extPrecomp (k := k) (T.incl h) Y q))
        rw [hsplit a h ha] at hle
        refine ⟨LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (by omega)), fun hE => ?_⟩
        rw [← hm' hE]
        omega
    intro a h ha hD
    have hfa := hfin a h.1 ha
    let K := LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)
    let r := extPrecomp (k := k) (T.restr (LowerSet.erase_le (s := C) (a := a))) Y q
    have hK : K ≤ LinearMap.ker (extPrecomp (k := k) (T.incl h) Y q) := by
      rw [T.ker_incl_eq_range_restr Y h q]
      rintro _ ⟨β, rfl⟩
      exact ⟨_, LinearMap.congr_fun (T.extPrecomp_restr_restr Y LowerSet.erase_le hD q) β⟩
    let N := K.liftQ (extPrecomp (k := k) (T.incl h) Y q) hK
    have hN : LinearMap.range N = LinearMap.range (extPrecomp (k := k) (T.incl h) Y q) :=
      Submodule.range_liftQ _ _ _
    have hker : LinearMap.ker N = (LinearMap.range r).map K.mkQ := by
      rw [Submodule.ker_liftQ, T.ker_incl_eq_range_restr Y h q]
    -- it suffices to bound the kernel
    suffices hb : ∃ m : ℕ, (∀ hE : D < C.erase a, m = finrank k (Ext (T.closedObj (C.erase a)) Y q ⧸
          LinearMap.range (extPrecomp (k := k) (T.restr hE.le) Y q))) ∧
        m ≤ ∑ᶠ b ∈ (C.erase a : Set Λ) \ D, finrank k (Ext (T.stratumObj b) Y q) ∧
        Module.Finite k (LinearMap.ker N) ∧ finrank k (LinearMap.ker N) ≤ m by
      obtain ⟨m, h₁, h₂, h₃, h₄⟩ := hb
      have : Module.Finite k ((Ext (T.closedObj C) Y q ⧸ K) ⧸ LinearMap.ker N) :=
        Module.Finite.equiv N.quotKerEquivRange.symm
      have hQ : Module.Finite k (Ext (T.closedObj C) Y q ⧸ K) :=
        Module.Finite.of_submodule_quotient (LinearMap.ker N)
      refine ⟨m, h₁, h₂, hQ, ?_⟩
      rw [← N.finrank_range_add_finrank_ker, hN]
      exact Nat.add_le_add_left h₄ _
    rcases hD.eq_or_lt with heq | hE
    · subst heq
      have hbot : LinearMap.ker N = ⊥ := by
        rw [hker, Submodule.eq_bot_iff]
        rintro _ ⟨β, hβ, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).2 hβ
      refine ⟨0, fun hE => absurd hE (lt_irrefl _), Nat.zero_le _, ?_⟩
      rw [hbot]
      exact ⟨inferInstance, by rw [finrank_bot]⟩
    obtain ⟨hf, hle, -⟩ := ih (C.erase a) (LowerSet.erase_lt.2 h.1) hE
      fun b hb => hfin b hb.1
    let K' := LinearMap.range (extPrecomp (k := k) (T.restr hE.le) Y q)
    have hKK : K' ≤ K.comap r := by
      rintro _ ⟨β, rfl⟩
      exact ⟨β, (LinearMap.congr_fun (T.extPrecomp_restr_restr Y LowerSet.erase_le hE.le q) β).symm⟩
    have hker' : LinearMap.ker N = LinearMap.range (K'.mapQ K r hKK) := by
      rw [hker, Submodule.mapQ, Submodule.range_liftQ, LinearMap.range_comp]
    refine ⟨_, fun _ => rfl, hle, ?_⟩
    rw [hker']
    exact ⟨inferInstance, LinearMap.finrank_range_le _⟩

/-- **A closed union modulo a smaller one is at most the strata in between.** -/
theorem finrank_quotient_range_restr_le {C D : LowerSet Λ} (hlt : D < C) (q : ℕ)
    (hfin : ∀ a ∈ C, a ∉ D → Module.Finite k (Ext (T.stratumObj a) Y q)) :
    finrank k
        (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)) ≤
      ∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q) :=
  (T.quotient_range_restr_bound Y hlt q hfin).2.1

/-- Where the strata outside a smaller closed union have no classes, every class comes from it. -/
theorem surjective_restr_of_subsingleton {C D : LowerSet Λ} (hlt : D < C) (q : ℕ)
    (h0 : ∀ a ∈ C, a ∉ D → Subsingleton (Ext (T.stratumObj a) Y q)) :
    Function.Surjective (extPrecomp (k := k) (T.restr hlt.le) Y q) := by
  obtain ⟨hf, hle, -⟩ := T.quotient_range_restr_bound Y (k := k) hlt q fun a ha ha' =>
    have := h0 a ha ha'
    Module.Finite.of_finite
  have hsum : ∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun a ha => by
      have := h0 a ha.1 ha.2
      exact finrank_zero_of_subsingleton
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    ((finrank_zero_iff (R := k)).1 (by omega)))

/-- **Equality of dimensions in all degrees makes restriction injective.** -/
theorem injective_restr_of_finrank_le {C D : LowerSet Λ} (hlt : D < C)
    (hfin : ∀ q, ∀ a ∈ C, a ∉ D → Module.Finite k (Ext (T.stratumObj a) Y q))
    (hle : ∀ q, (∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q)) ≤ finrank k
      (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q)))
    (q : ℕ) : Function.Injective (extPrecomp (k := k) (T.restr hlt.le) Y q) := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction generalizing q with
  | ind C ih =>
    obtain ⟨a, h, ha, hD⟩ := exists_maximal_not_mem hlt
    have hstep := fun q => (T.quotient_range_restr_bound Y hlt q (hfin q)).2.2 a h ha hD (hle q)
    have hinj := T.injective_restr_erase Y h (fun q => (hstep q).1)
    rcases hD.eq_or_lt with heq | hE
    · subst heq
      exact hinj q
    · rw [show extPrecomp (k := k) (T.restr hlt.le) Y q = _ from
        (T.extPrecomp_restr_restr Y LowerSet.erase_le hE.le q).symm, LinearMap.coe_comp]
      exact (hinj q).comp (ih (C.erase a) (LowerSet.erase_lt.2 h.1) hE
        (fun q b hb => hfin q b hb.1) (fun q => (hstep q).2 hE) q)

/-- **Enough classes detected by pairing make restriction injective.** Classes out of `A` that
pair to zero with what comes from `D` and are detected by pairing into the scalars: if they are as
many as the classes of the strata outside `D`, restriction to `D` is injective on extensions. -/
theorem injective_restr_of_pairing {C D : LowerSet Λ} (hlt : D < C) {A : 𝒞} {n : ℕ}
    (τ : Ext A Y n →ₗ[k] k)
    (V : ∀ r, Submodule k (Ext A (T.closedObj C) r))
    (hV : ∀ r q (hrq : r + q = n), ∀ x ∈ V r, ∀ ψ : Ext (T.closedObj D) Y q,
      x.comp ((Ext.mk₀ (T.restr hlt.le)).comp ψ (zero_add q)) hrq = 0)
    (hnd : ∀ r q (hrq : r + q = n), ∀ x ∈ V r,
      (∀ β : Ext (T.closedObj C) Y q, τ (x.comp β hrq) = 0) → x = 0)
    (hfin : ∀ q, ∀ a ∈ C, a ∉ D → Module.Finite k (Ext (T.stratumObj a) Y q))
    (hzero : ∀ q, n < q → ∀ a ∈ C, a ∉ D → Subsingleton (Ext (T.stratumObj a) Y q))
    (hcount : ∑ q ∈ Finset.range (n + 1),
        (∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q)) ≤
      ∑ r ∈ Finset.range (n + 1), finrank k (V r))
    (q : ℕ) : Function.Injective (extPrecomp (k := k) (T.restr hlt.le) Y q) := by
  refine T.injective_restr_of_finrank_le Y hlt hfin (fun q => ?_) q
  let f : ℕ → ℕ := fun q => finrank k
    (Ext (T.closedObj C) Y q ⧸ LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y q))
  let g : ℕ → ℕ := fun q => ∑ᶠ a ∈ (C : Set Λ) \ D, finrank k (Ext (T.stratumObj a) Y q)
  change g q ≤ f q
  rcases lt_or_ge n q with hq | hq
  · refine (finsum_mem_eq_zero_of_forall_eq_zero fun a ha => ?_).trans_le (Nat.zero_le _)
    have := hzero q hq a ha.1 ha.2
    exact finrank_zero_of_subsingleton
  -- the pairing bounds each degree from below
  have hbd : ∀ m ∈ Finset.range (n + 1), finrank k (V (n - m)) ≤ f m := by
    intro m hm
    have hmn : n - m + m = n := by have := Finset.mem_range.1 hm; omega
    have := (T.quotient_range_restr_bound Y hlt m (hfin m)).1
    let B :=
      (Ext.bilinearCompOfLinear k A (T.closedObj C) Y (n - m) m n hmn).comp (V (n - m)).subtype
    have hB : ∀ x, LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y m) ≤
        LinearMap.ker (B x) := by
      rintro x _ ⟨ψ, rfl⟩
      exact hV _ _ hmn x.1 x.2 ψ
    let Φ : V (n - m) →ₗ[k] (Ext (T.closedObj C) Y m ⧸
        LinearMap.range (extPrecomp (k := k) (T.restr hlt.le) Y m)) →ₗ[k] k :=
      { toFun := fun x => τ.comp (Submodule.liftQ _ (B x) (hB x))
        map_add' := fun x y => Submodule.linearMap_qext _ (by ext β; simp)
        map_smul' := fun c x => Submodule.linearMap_qext _ (by ext β; simp) }
    have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx =>
      Subtype.ext (hnd _ _ hmn x.1 x.2 fun β =>
        LinearMap.congr_fun hx (Submodule.Quotient.mk β))
    simpa [Module.finrank_linearMap, f] using LinearMap.finrank_le_finrank_of_injective hΦ
  have hfg : ∀ m ∈ Finset.range (n + 1), f m ≤ g m := fun m _ =>
    T.finrank_quotient_range_restr_le Y hlt m (hfin m)
  have hsum : ∑ m ∈ Finset.range (n + 1), g m ≤ ∑ m ∈ Finset.range (n + 1), f m := by
    refine hcount.trans ?_
    rw [← Finset.sum_range_reflect (fun r => finrank k (V r)) (n + 1)]
    exact Finset.sum_le_sum fun m hm => by simpa using hbd m hm
  exact ((Finset.sum_eq_sum_iff_of_le hfg).1 (le_antisymm (Finset.sum_le_sum hfg) hsum) q
    (Finset.mem_range.2 (by omega))).ge

end LanglandsStatement.ExtStratification

end
