/-
Bordered Seifert groups are torsion free.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Bordered Seifert groups have no torsion

With a boundary circle the group modulo the fibre is the free product of the cyclic groups of the
cones and of free factors for all other generators but the last circle.  An element of finite
order goes to a conjugate of an element of a factor, and its lift has infinite order when the
invariants of each cone are coprime.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_toFreeProduct`: the map onto the free product.
* `LowDimensionalTopology.SeifertBordered.eq_one_of_isOfFinOrder`: no torsion.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Monoid

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The orders of the factors: those of the cones, and zero for the free ones. -/
abbrev factorOrder (ε : Bool) (g m : ℕ) (α : Fin r → ℕ) :
    Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) → ℕ :=
  Sum.elim α fun _ => 0

/-- The free product of the cyclic factors. -/
abbrev FactorProduct (ε : Bool) (g m : ℕ) (α : Fin r → ℕ) : Type :=
  CoprodI fun x => Multiplicative (ZMod (factorOrder ε g m α x))

/-- The generator that gives a factor. -/
def factorGen : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) → Gen ε g (r + (m + 1)) :=
  Sum.elim (fun i => cone (Fin.castAdd (m + 1) i))
    (Sum.elim (fun j => cone (Fin.natAdd r j.castSucc)) Sum.inr)

/-- The generator of a factor. -/
def factorUnit (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) : FactorProduct ε g m α :=
  CoprodI.of (i := x) (Multiplicative.ofAdd 1)

/-- Every element of a factor is a power of its generator. -/
theorem exists_zpow_factorUnit (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit))
    (a : Multiplicative (ZMod (factorOrder ε g m α x))) :
    ∃ e : ℤ, (e : ZMod (factorOrder ε g m α x)) = a.toAdd ∧
      (CoprodI.of (i := x) a : FactorProduct ε g m α) = factorUnit x ^ e := by
  obtain ⟨e, he⟩ := ZMod.intCast_surjective a.toAdd
  refine ⟨e, he, ?_⟩
  rw [factorUnit, ← map_zpow]
  congr 1
  exact Multiplicative.toAdd.injective (by simp [he])

/-- The value of the last circle. -/
def lastValue : FactorProduct ε g m α :=
  ((List.ofFn fun i => factorUnit (.inl i)).prod *
      (List.ofFn fun j => factorUnit (.inr (.inl j))).prod)⁻¹ *
    (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
      (surfaceWord ε g (r + (m + 1))))⁻¹

/-- The values of the generators of the base. -/
def baseValue : Gen ε g (r + (m + 1)) → FactorProduct ε g m α :=
  Sum.elim (Fin.addCases (fun i => factorUnit (.inl i))
      (Fin.lastCases lastValue fun j => factorUnit (.inr (.inl j))))
    fun p => factorUnit (.inr (.inr p))

/-- The value of the generator of a factor. -/
theorem baseValue_factorGen (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) :
    (baseValue (factorGen x) : FactorProduct ε g m α) = factorUnit x := by
  rcases x with i | j | p <;> simp [baseValue, factorGen]

/-- **The map onto the free product**: surjective, with the fibre as kernel. -/
theorem exists_toFreeProduct (ε : Bool) (g m : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) :
    ∃ ρ : BorderedGroup ε g (m + 1) α β →* FactorProduct ε g m α,
      Function.Surjective ρ ∧ ρ.ker = Subgroup.zpowers fibre ∧
        ∀ x, ρ (PresentedGroup.of (some (factorGen x))) = factorUnit x := by
  have := normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := m + 1) (α := α) (β := β)
  let f : Option (Gen ε g (r + (m + 1))) → FactorProduct ε g m α := fun a => a.elim 1 baseValue
  have hlift : ∀ W, FreeGroup.lift f (liftWord W) = FreeGroup.lift baseValue W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord) _
      fun a => by simp [liftWord, f]) W
  have hh : FreeGroup.lift f fibreGen = 1 := by simp [fibreGen, f]
  have hunit : ∀ i, (factorUnit (.inl i) : FactorProduct ε g m α) ^ α i = 1 := fun i => by
    rw [factorUnit, ← map_pow, show
      (Multiplicative.ofAdd (1 : ZMod (factorOrder ε g m α (.inl i)))) ^
      α i = 1 from Multiplicative.toAdd.injective
        (by rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_one]; exact ZMod.natCast_self _)]
    exact map_one _
  have hrels : ∀ W ∈ borderedRels ε g (m + 1) α β, FreeGroup.lift f W = 1 := fun W hW => by
    rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · simp [hh]
    · rw [hlift, baseWord_eq, map_mul, map_list_prod, List.map_ofFn,
        show (FreeGroup.lift baseValue : _ → FactorProduct ε g m α) ∘ coneGen ε g =
          Fin.append (fun i => factorUnit (.inl i))
            (Fin.lastCases lastValue fun j => factorUnit (.inr (.inl j))) from
          funext fun l => by simp [coneGen, baseValue, Fin.append],
        List.ofFn_fin_append, List.prod_append, List.ofFn_succ',
        List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      have hS : (FreeGroup.lift baseValue (surfaceWord ε g (r + (m + 1))) : FactorProduct ε g m α) =
          FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
            (surfaceWord ε g (r + (m + 1))) := by
        rw [surfaceWord_eq, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
        cases ε <;> simp [handleWord, baseValue]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, lastValue]
      rw [hS]
      group
    · rw [map_mul, map_pow, map_zpow, hh, one_zpow, mul_one]
      simp [f, baseValue, hunit]
  let ρ : BorderedGroup ε g (m + 1) α β →* FactorProduct ε g m α := PresentedGroup.toGroup hrels
  have hρ : ∀ x, ρ (PresentedGroup.of (some (factorGen x))) = factorUnit x := fun x =>
    (PresentedGroup.toGroup.of _).trans (baseValue_factorGen x)
  refine ⟨ρ, ?_, ?_, hρ⟩
  · intro y
    induction y using CoprodI.induction_on with
    | one => exact ⟨1, map_one _⟩
    | of x a =>
      obtain ⟨e, -, he⟩ := exists_zpow_factorUnit x a
      exact ⟨PresentedGroup.of (some (factorGen x)) ^ e, by rw [map_zpow, hρ, he]⟩
    | mul a b ha hb =>
      obtain ⟨A, rfl⟩ := ha
      obtain ⟨B, rfl⟩ := hb
      exact ⟨A * B, map_mul _ _ _⟩
  · -- the inverse modulo the fibre
    let q := QuotientGroup.mk' (Subgroup.zpowers (fibre : BorderedGroup ε g (m + 1) α β))
    have hq : q fibre = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
    let hom : ∀ x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit),
        Multiplicative (ZMod (factorOrder ε g m α x)) →* BorderedGroup ε g (m + 1) α β ⧸
          Subgroup.zpowers (fibre : BorderedGroup ε g (m + 1) α β) := fun x =>
      AddMonoidHom.toMultiplicativeLeft (ZMod.lift _
        ⟨zmultiplesHom _ (Additive.ofMul (q (PresentedGroup.of (some (factorGen x))))), by
          rcases x with i | x
          · rw [zmultiplesHom_apply]
            rw [← ofMul_zpow, factorOrder, Sum.elim_inl, zpow_natCast, ← map_pow]
            have hc := PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
              (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
            rw [map_mul, map_pow, map_zpow, mul_eq_one_iff_eq_inv] at hc
            rw [show PresentedGroup.of (some (factorGen (Sum.inl i))) ^ α i =
              (fibre ^ β i : BorderedGroup ε g (m + 1) α β)⁻¹ from hc, map_inv, map_zpow, hq]
            simp
          · simp [factorOrder]⟩)
    let ψ := CoprodI.lift hom
    have hψ : ∀ x, ψ (factorUnit x) = q (PresentedGroup.of (some (factorGen x))) := fun x => by
      show CoprodI.lift hom (CoprodI.of _) = _
      rw [CoprodI.lift_of]
      simp only [hom, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
      rw [show (1 : ZMod (factorOrder ε g m α x)) = ((1 : ℤ) : ZMod _) from Int.cast_one.symm,
        ZMod.lift_coe]
      simp
    refine le_antisymm (fun x hx => ?_)
      ((Subgroup.zpowers_le).2 (PresentedGroup.toGroup.of _))
    have hfac : ψ.comp ρ = q := by
      refine PresentedGroup.ext fun a => ?_
      rcases a with _ | a
      · rw [MonoidHom.comp_apply, show ρ (PresentedGroup.of none) = 1 from
          PresentedGroup.toGroup.of _,          map_one]
        exact hq.symm
      rcases a with l | p
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
        · exact (congrArg ψ (hρ (.inl i))).trans (hψ _)
        · cases j using Fin.lastCases with
          | cast j => exact (congrArg ψ (hρ (.inr (.inl j)))).trans (hψ _)
          | last =>
            rw [MonoidHom.comp_apply,
              show ρ (PresentedGroup.of (some (cone (Fin.natAdd r (Fin.last m))))) = lastValue from
                (PresentedGroup.toGroup.of _).trans (by
                  simp only [f, Option.elim_some, baseValue, Sum.elim_inl, Fin.addCases_right,
                    Fin.lastCases_last]), lastValue]
            have hb : q (PresentedGroup.mk (borderedRels ε g (m + 1) α β)
                (liftWord (baseWord ε g (r + (m + 1))))) = 1 :=
              (congrArg q (PresentedGroup.one_of_mem (Or.inr (Set.mem_insert _ _)))).trans
                (map_one q)
            rw [baseWord_eq, show coneGen ε g (r := r + (m + 1)) =
                Fin.append (fun i => coneGen ε g (Fin.castAdd (m + 1) i))
                  (Fin.lastCases (coneGen ε g (Fin.natAdd r (Fin.last m)))
                    fun j => coneGen ε g (Fin.natAdd r j.castSucc)) from funext fun l => by
                refine Fin.addCases (fun i => ?_) (fun j => ?_) l
                · simp
                · rw [Fin.append_right]
                  cases j using Fin.lastCases <;>
                    simp only [Fin.lastCases_last, Fin.lastCases_castSucc],
              List.ofFn_fin_append, List.prod_append, List.ofFn_succ',
              List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hb
            simp only [Fin.lastCases_castSucc, Fin.lastCases_last, map_mul, map_list_prod,
              List.map_ofFn] at hb
            simp only [map_mul, map_inv, map_list_prod, List.map_ofFn]
            have hS : ψ (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
                (surfaceWord ε g (r + (m + 1)))) =
                q (PresentedGroup.mk _ (liftWord (surfaceWord ε g (r + (m + 1))))) := by
              rw [surfaceWord_eq]
              simp only [map_list_prod, List.map_ofFn]
              refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
              cases ε <;>
                simp [handleWord, liftWord, hψ, factorGen, PresentedGroup.of]
            rw [hS]
            simp only [Function.comp_def, hψ, factorGen, Sum.elim_inl, Sum.elim_inr,
              coneGen, liftWord, FreeGroup.map.of] at hb ⊢
            rw [← eq_inv_of_mul_eq_one_left hb]
            simp only [PresentedGroup.of]
            group
      · exact (congrArg ψ (hρ (.inr (.inr p)))).trans (hψ _)
    refine (QuotientGroup.eq_one_iff x).1 ?_
    show q x = 1
    rw [← hfac, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]

/-- **A bordered group with coprime cones has no elements of finite order.** -/
theorem eq_one_of_isOfFinOrder {n : ℕ} (hn : 0 < n) (hα : ∀ i, α i ≠ 0)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) {x : BorderedGroup ε g n α β} (hx : IsOfFinOrder x) :
    x = 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, hsurj, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  have hh : ∀ k : ℤ, IsOfFinOrder ((fibre : BorderedGroup ε g (m + 1) α β) ^ k) → k = 0 :=
    fun k hk => by
      obtain ⟨N, hN, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hk
      rw [← zpow_natCast, ← zpow_mul] at h1
      rcases mul_eq_zero.1 (fibre_zpow_eq_one hα hn h1) with h | h
      exacts [h, absurd h (by omega)]
  have hmem : ∀ k : ℤ, IsOfFinOrder ((fibre : BorderedGroup ε g (m + 1) α β) ^ k) →
      (fibre : BorderedGroup ε g (m + 1) α β) ^ k = 1 := fun k hk => by rw [hh k hk, zpow_zero]
  by_cases hker' : ρ x = 1
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hker ▸ MonoidHom.mem_ker.2 hker' :
      x ∈ Subgroup.zpowers fibre)
    exact hmem k hx
  exfalso
  have : Nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have key : ∀ a : FactorProduct ε g m α, a = 1 := fun a => by
      induction a using CoprodI.induction_on with
      | one => rfl
      | of i _ => exact (hE.false i).elim
      | mul _ _ h₁ h₂ => rw [h₁, h₂, mul_one]
    exact hker' (key _)
  obtain ⟨i, a, u, hu⟩ := CoprodI.exists_conj_of_isOfFinOrder (ρ.isOfFinOrder hx)
  obtain ⟨e, hea, he⟩ := exists_zpow_factorUnit i a
  obtain ⟨Y, rfl⟩ := hsurj u
  set c : BorderedGroup ε g (m + 1) α β := PresentedGroup.of (some (factorGen i))
  have hx' : (Y * c ^ e * Y⁻¹)⁻¹ * x ∈ Subgroup.zpowers fibre := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_zpow, map_inv, hρ, hu,
      he, inv_mul_cancel]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx'
  set k' : ℤ := ((sign Y⁻¹ : ℤˣ) : ℤ) * k
  have hxc : x = Y * (c ^ e * fibre ^ k') * Y⁻¹ := by
    have : Y⁻¹ * fibre ^ k * Y⁻¹⁻¹ = (fibre : BorderedGroup ε g (m + 1) α β) ^ k' := by
      rw [← conj_zpow, conj_fibre_bordered, ← zpow_mul]
    rw [← this, show x = Y * c ^ e * Y⁻¹ * fibre ^ k by rw [hk]; group]
    group
  have hfin : IsOfFinOrder (c ^ e * fibre ^ k') := by
    have h1 := (MulAut.conj Y⁻¹).toMonoidHom.isOfFinOrder hx
    simpa [hxc, mul_assoc] using h1
  refine hker' ?_
  have hρc : ρ c = factorUnit i := hρ i
  rcases i with i | i
  · have hcomm : Commute c fibre := by
      have h := conj_fibre_bordered c
      rw [show sign c = 1 from (sign_of _).trans rfl, Units.val_one, zpow_one] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    have hα' : c ^ α i = fibre ^ (-β i) := by
      have hc := PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
        (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      rw [map_mul, map_pow, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at hc
      exact hc
    have hp : (c ^ e * fibre ^ k') ^ α i =
        (fibre : BorderedGroup ε g (m + 1) α β) ^ (-β i * e + k' * α i) := by
      rw [(hcomm.zpow_zpow _ _).mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hα', ← zpow_natCast _ (α i), ← zpow_mul, ← zpow_mul, ← zpow_add]
    have h0 := hh _ (hp ▸ hfin.pow)
    have hdvd : (α i : ℤ) ∣ e := (hco i).dvd_of_dvd_mul_left ⟨k', by linear_combination -h0⟩
    obtain ⟨q, rfl⟩ := hdvd
    rw [hu, he, zpow_mul, zpow_natCast, ← hρc, ← map_pow, hα', map_zpow,
      show ρ fibre = 1 from MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers _)]
    simp
  · have hfin' : IsOfFinOrder a := by
      have h2 := ρ.isOfFinOrder hx
      rw [hu] at h2
      have h3 := (MulAut.conj (ρ Y)⁻¹).toMonoidHom.isOfFinOrder h2
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h3
      rw [show ∀ z : FactorProduct ε g m α, (ρ Y)⁻¹ * (ρ Y * z * (ρ Y)⁻¹) * ρ Y = z from
        fun z => by group] at h3
      exact (CoprodI.of_injective (M := fun x => Multiplicative
        (ZMod (factorOrder ε g m α x))) (Sum.inr i)).isOfFinOrder_iff.1 h3
    have : a = 1 := by
      obtain ⟨N, hN, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin'
      have h4 : N • (Multiplicative.toAdd a : ℤ) = (0 : ℤ) :=
        (toAdd_pow _ _).symm.trans (congrArg Multiplicative.toAdd h1)
      rw [nsmul_eq_mul] at h4
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd (by exact_mod_cast h) hN.ne'
      · exact Multiplicative.toAdd.injective h
    rw [hu, this, map_one, mul_one, mul_inv_cancel]

end LowDimensionalTopology.SeifertBordered
