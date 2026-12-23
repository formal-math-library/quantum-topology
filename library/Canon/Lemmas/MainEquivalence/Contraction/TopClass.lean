import Canon.Lemmas.LanglandsStatement.Semipurity.RegularExt

/-!
# The top class of a regular family

A regular family of `n` commuting endomorphisms of a module `M` with quotient `N` has a class in
the extensions of degree `n` of `N` by `M`. If the extensions of `M` by `L` are concentrated in one
degree and the family acts there regularly, those of `N` by `L` are concentrated `n` degrees higher,
where they are the products with this class.

## Main results

* `Semipurity.exists_topClass`
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex

noncomputable section

namespace Semipurity

variable (k : Type t) [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

/-- **The top class**: extensions of the quotient by a regular family are products with it. -/
theorem exists_topClass : ∀ (n : ℕ) {M N : ModuleCat.{v} D} (f : Fin n → (M ⟶ M))
    (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) (a : M ⟶ N),
    IsRegularFamily (fun i => (f i).hom) a.hom → ∃ ω : Ext.{w} N M n,
      (∀ i, ω.comp (Ext.mk₀ (f i)) (add_zero n) = 0) ∧
      ∀ (L : ModuleCat.{v} D) (j : ℕ), (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
      ∀ {K : Type w} [AddCommGroup K] [Module k K] (b : Ext.{w} M L j →ₗ[k] K),
      IsRegularFamily (fun i => extPrecomp k (f i) L j) b → ∀ p (hp : n + j = p),
        (∀ i, i ≠ p → Subsingleton (Ext.{w} N L i)) ∧
          ∀ γ : Ext.{w} N L p, ∃ β : Ext.{w} M L j, ω.comp β hp = γ
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩ => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    have key (L : ModuleCat.{v} D) (i : ℕ) (γ : Ext.{w} N L i) :
        (Ext.mk₀ (inv a)).comp ((Ext.mk₀ a).comp γ (zero_add i)) (zero_add i) = γ := by
      rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
    refine ⟨Ext.mk₀ (inv a), fun i => i.elim0, fun L j hM K _ _ b _ p hp =>
      ⟨fun i hi => ⟨fun γ γ' => ?_⟩, fun γ => ?_⟩⟩
    · have := hM i (by omega)
      rw [← key L i γ, ← key L i γ', Subsingleton.elim ((Ext.mk₀ a).comp γ _)]
    · obtain rfl : j = p := by omega
      exact ⟨_, key L j γ⟩
  | n + 1, M, N, f, hf, a, hreg => by
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    obtain ⟨ω, hω₀, hω⟩ := exists_topClass n (cutEndo f hf) (cutEndo_comm f hf) (ModuleCat.ofHom a')
      hreg'
    refine ⟨ω.comp hS.extClass rfl, fun i => ?_, fun L j hM K _ _ b hb p hp => ?_⟩
    · refine (Ext.comp_assoc _ _ _ rfl (add_zero 1) rfl).trans ?_
      induction i using Fin.cases with
      | zero =>
        rw [show hS.extClass.comp (Ext.mk₀ (f 0)) (add_zero 1) = 0 from hS.extClass_comp,
          Ext.comp_zero]
      | succ i =>
        have h := ShortComplex.ShortExact.extClass_naturality hS hS (cutSequenceEndo f hf i)
        refine (congrArg (fun e => ω.comp e rfl) h).trans ?_
        refine (Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) rfl).symm.trans ?_
        exact (congrArg (fun e => Ext.comp e hS.extClass rfl) (hω₀ i)).trans
          (Ext.zero_comp _ _ _ _ _)
    obtain ⟨hM', b', -, hregb⟩ := exists_isRegularFamily_cut f hf (le_refl n) hS hM b hb
    obtain ⟨h₁, h₂⟩ := hω L (j + 1) hM' b' hregb p (by omega)
    refine ⟨h₁, fun γ => ?_⟩
    obtain ⟨β, rfl⟩ := h₂ γ
    obtain ⟨β, rfl⟩ := connecting_surjective hS L hM β
    exact ⟨β, Ext.comp_assoc _ _ _ _ _ (by omega)⟩

end Semipurity
