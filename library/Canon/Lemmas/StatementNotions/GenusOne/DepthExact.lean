/-
Exactness of a complex from the depth of its terms at every prime.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Acyclicity
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Exactness by depth at every prime

Lemmas only: a complex of modules over a Noetherian ring is exact, if at every prime there is a
degree `t` from which on it is exact there, and the term of each degree `i < t` has depth at least
`t - i` there.

## Main result

* `StatementNotions.GenusOne.exact_of_isWeaklyRegular`
-/

universe u

open CategoryTheory Abelian RingTheory.Sequence LinearMap

namespace StatementNotions.GenusOne

variable {R : Type u} [CommRing R]

/-- In a complex that is exact in lower degrees the images have no `Ext` in low degrees. -/
theorem subsingleton_ext_range_of_exact {C : ℕ → Type u} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (δ : ∀ i, C i →ₗ[R] C (i + 1)) (N : ModuleCat.{u} R) {t : ℕ}
    (h0 : Function.Injective (δ 0)) {i : ℕ}
    (hN : ∀ j ≤ i, ∀ k < t - j, Subsingleton (Ext N (ModuleCat.of R (C j)) k))
    (h : ∀ j < i, Function.Exact (δ j) (δ (j + 1))) {k : ℕ}
    (hk : k < t - i) : Subsingleton (Ext N (ModuleCat.of R (range (δ i))) k) := by
  induction i generalizing k with
  | zero =>
    have := hN 0 le_rfl k hk
    let e : ModuleCat.of R (C 0) ≅ ModuleCat.of R (range (δ 0)) :=
      (LinearEquiv.ofInjective (δ 0) h0).toModuleIso
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rw [← x.comp_mk₀_id, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      Subsingleton.elim (x.comp (Ext.mk₀ e.inv) (add_zero k)) 0, Ext.zero_comp]
  | succ i ih =>
    refine subsingleton_ext_of_shortExact
      (LinearMap.shortExact_shortComplexKer (δ (i + 1)).surjective_rangeRestrict) N ?_
      (hN _ le_rfl k hk)
    change Subsingleton (Ext N (ModuleCat.of R (ker (δ (i + 1)).rangeRestrict)) (k + 1))
    rw [ker_rangeRestrict, (h i (by omega)).linearMap_ker_eq]
    exact ih (fun j hj => hN j (by omega)) (fun j hj => h j (by omega)) (by omega)

/-- **Exactness by depth at every prime.** At each prime `ξ` let the complex be exact in degrees
from some `t` on, and let its term of degree `i < t` have depth at least `t - i`. Then it is
exact. -/
theorem exact_of_isWeaklyRegular [IsNoetherianRing R] {C : ℕ → Type u} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (δ : ∀ i, C i →ₗ[R] C (i + 1)) (h0 : Function.Injective (δ 0))
    (hδ : ∀ i x, δ (i + 1) (δ i x) = 0)
    (h : ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ t : ℕ,
      (∀ i, t ≤ i + 1 → ∀ x, δ (i + 1) x = 0 → ∃ s ∉ ξ, ∃ y, δ i y = s • x) ∧
      ∀ i < t, ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ t ≤ i + rs.length ∧
        IsWeaklyRegular (LocalizedModule ξ.primeCompl (C i)) rs) (i : ℕ) :
    Function.Exact (δ i) (δ (i + 1)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    refine LinearMap.exact_iff.2 (le_antisymm ?_ (by rintro _ ⟨x, rfl⟩; exact hδ i x))
    by_contra hne
    -- a prime that is the annihilator of a class
    let M := ker (δ (i + 1)) ⧸ (range (δ i)).comap (ker (δ (i + 1))).subtype
    have : Nontrivial M := Submodule.Quotient.nontrivial_iff.2 fun htop => hne fun x hx => by
      have := htop ▸ Submodule.mem_top (x := (⟨x, hx⟩ : ker (δ (i + 1))))
      exact this
    obtain ⟨ξ, hξ⟩ := associatedPrimes.nonempty R M
    obtain ⟨hp, m, hm⟩ := isAssociatedPrime_iff.1 hξ
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    replace hm (r : R) : r ∈ ξ ↔ r • x ∈ range (δ i) := by
      rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      rfl
    obtain ⟨t, ht, hd⟩ := h ξ
    have hit : i + 1 < t := by
      by_contra! hle
      obtain ⟨s, hs, y, hy⟩ := ht i hle x hx
      exact hs ((hm s).2 ⟨y, hy⟩)
    -- the complex over the local ring at this prime
    let S := ξ.primeCompl
    let δL (j : ℕ) : LocalizedModule S (C j) →ₗ[R] LocalizedModule S (C (j + 1)) :=
      IsLocalizedModule.map S (LocalizedModule.mkLinearMap S _) (LocalizedModule.mkLinearMap S _)
        (δ j)
    have hext : ∀ j < t, ∀ k < t - j, Subsingleton
        (Ext (ModuleCat.of R (R ⧸ ξ)) (ModuleCat.of R (LocalizedModule S (C j))) k) :=
      fun j hj k hk => by
        obtain ⟨rs, hrs, hlen, hreg⟩ := hd j hj
        exact subsingleton_ext_of_isWeaklyRegular _ rs (fun r hr y => Module.mem_annihilator.1
          (by rw [Ideal.annihilator_quotient]; exact hrs r hr) y) _ hreg (by omega)
    have hrange := subsingleton_ext_range_of_exact δL (ModuleCat.of R (R ⧸ ξ)) (t := t)
      (IsLocalizedModule.map_injective S _ _ (δ 0) h0) (i := i) (fun j hj => hext j (by omega))
      (fun j hj => LocalizedModule.map_exact S (δ j) (δ (j + 1)) (ih j hj)) (k := 1) (by omega)
    obtain ⟨y, hy⟩ := mem_of_subsingleton_ext (range (δL i)) ξ (hext (i + 1) hit 0 (by omega))
      hrange (x := LocalizedModule.mkLinearMap S (C (i + 1)) x) fun r hr => by
        obtain ⟨y, hy⟩ := (hm r).1 hr
        exact ⟨LocalizedModule.mkLinearMap S (C i) y, by
          rw [← map_smul, ← hy]
          exact IsLocalizedModule.map_apply ..⟩
    induction y using LocalizedModule.induction_on with
    | h y s =>
      have h1 : LocalizedModule.mk (δ i y) s = LocalizedModule.mk x 1 :=
        (IsLocalizedModule.map_LocalizedModules ..).symm.trans hy
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h1
      exact (u * s).2 ((hm _).2 ⟨(u : R) • y, by simpa [mul_smul, Submonoid.smul_def] using hu⟩)

end StatementNotions.GenusOne
