import Canon.Lemmas.LanglandsStatement.Semipurity.RegularExt

/-!
# Bounding the extensions of a quotient by a regular family from above

Let `N` be the quotient of a module `M` by a regular family of `n` commuting endomorphisms. If the
extensions of `M` by `L` are concentrated in degree `j` and the first `c` endomorphisms act there
coregularly, each onto the classes killed by the previous ones, then the extensions of `N` by `L`
vanish above `j + (n - c)`. For de Rham cohomology of a module on affine space this says that
every direction along which the module integrates lowers the possible degrees by one.

## Main results

* `SatakeTheory.subsingleton_ext_quotient_of_gt`: the bound with no endomorphism acting coregularly.
* `SatakeTheory.subsingleton_ext_quotient_of_coregular`: the general bound.
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex Semipurity

noncomputable section

namespace SatakeTheory

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

omit [Algebra k D] in
/-- If the extensions of `M` vanish above `j`, those of its quotient by a regular family of `n`
endomorphisms vanish above `j + n`. -/
theorem subsingleton_ext_quotient_of_gt : ∀ (n : ℕ) {M N : ModuleCat.{v} D} (f : Fin n → (M ⟶ M))
    (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) (a : M ⟶ N),
    IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, j < i → Subsingleton (Ext.{w} M L i)) →
    ∀ i, j + n < i → Subsingleton (Ext.{w} N L i)
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, L, j, hM, i, hi => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    have := hM i (by omega)
    refine subsingleton_of_forall_eq 0 fun γ => ?_
    have h : (Ext.mk₀ (inv a)).comp ((Ext.mk₀ a).comp γ (zero_add i)) (zero_add i) = γ := by
      rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
    rw [← h, Subsingleton.elim ((Ext.mk₀ a).comp γ (zero_add i)) 0, Ext.comp_zero]
  | n + 1, M, N, f, hf, a, hreg, L, j, hM, i, hi => by
    obtain ⟨hinj, a', -, hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    refine subsingleton_ext_quotient_of_gt n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hreg' L (j + 1) (fun p hp => ?_) i (by omega)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hp
    refine subsingleton_of_forall_eq 0 fun γ => ?_
    have := hM (j + 1 + p + 1) (by omega)
    obtain ⟨β, rfl⟩ :=
      Ext.contravariant_sequence_exact₃ hS L γ (Subsingleton.elim _ _) (add_comm 1 (j + 1 + p))
    have := hM (j + 1 + p) (by omega)
    rw [Subsingleton.elim β 0, Ext.comp_zero]

/-- If the extensions of `M` are concentrated in degree `j` and each of the first `c`
endomorphisms maps the classes there killed by the previous ones onto themselves, the extensions
of the quotient vanish above `j + (n - c)`. -/
theorem subsingleton_ext_quotient_of_coregular : ∀ (c n : ℕ) (hc : c ≤ n) {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N), IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
    (∀ l : Fin c, ∀ α : Ext.{w} M L j,
      (∀ i : Fin c, i < l → extPrecomp k (f (Fin.castLE hc i)) L j α = 0) →
      ∃ β : Ext.{w} M L j, (∀ i : Fin c, i < l → extPrecomp k (f (Fin.castLE hc i)) L j β = 0) ∧
        extPrecomp k (f (Fin.castLE hc l)) L j β = α) →
    ∀ i, j + (n - c) < i → Subsingleton (Ext.{w} N L i)
  | 0, n, _, M, N, f, hf, a, hreg, L, j, hM, _, i, hi =>
    subsingleton_ext_quotient_of_gt n f hf a hreg L j (fun p hp => hM p hp.ne') i (by omega)
  | c + 1, 0, hc, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hc (by omega)
  | c + 1, n + 1, hc, M, N, f, hf, a, hreg, L, j, hM, hco, i, hi => by
    obtain ⟨hinj, a', -, hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    have e0 : f (Fin.castLE hc 0) = f 0 := rfl
    have es : ∀ l : Fin c,
        f (Fin.castLE hc l.succ) = f (Fin.castLE (Nat.le_of_succ_le_succ hc) l).succ := fun _ => rfl
    simp only [Fin.forall_fin_succ, e0, es] at hco
    have h0 : ∀ α, ∃ β, extPrecomp k (f 0) L j β = α := fun α => by
      obtain ⟨β, -, hβ⟩ := hco.1 α ⟨fun h => absurd h (lt_irrefl _),
        fun i hi => absurd hi (Fin.not_lt_zero _)⟩
      exact ⟨β, hβ⟩
    let q : M ⟶ cutQuotient f := ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    have hqinj : Function.Injective (extPrecomp k q L j) :=
      (injective_iff_map_eq_zero _).2 fun γ hγ => by
        cases j with
        | zero =>
          have := hS.epi_g
          exact Ext.precomp_mk₀_injective_of_epi L q
            (hγ.trans (Ext.comp_zero (Ext.mk₀ q) L 0 0 (zero_add 0)).symm)
        | succ j =>
          obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L γ hγ (add_comm 1 j)
          have := hM j (by omega)
          rw [Subsingleton.elim β 0, Ext.comp_zero]
    have hker : ∀ γ, extPrecomp k (f 0) L j (extPrecomp k q L j γ) = 0 := fun γ => by
      rw [extPrecomp_comp, (cutSequence f).zero]
      exact (congrArg (fun e => Ext.comp e γ (zero_add j)) (Ext.mk₀_zero _ _)).trans
        (Ext.zero_comp _ _ _ _ _)
    have hlift : ∀ α, extPrecomp k (f 0) L j α = 0 → ∃ γ, extPrecomp k q L j γ = α :=
      fun α hα => Ext.contravariant_sequence_exact₂ hS L α hα
    have hnat : ∀ (l : Fin n) γ, extPrecomp k q L j (extPrecomp k (cutEndo f hf l) L j γ) =
        extPrecomp k (f l.succ) L j (extPrecomp k q L j γ) := fun l γ => by
      rw [extPrecomp_comp, extPrecomp_comp]
      rfl
    have hQ : ∀ p, p ≠ j → Subsingleton (Ext.{w} (cutQuotient f) L p) := fun p hp => by
      refine subsingleton_of_forall_eq 0 fun γ => ?_
      cases p with
      | zero =>
        have := hS.epi_g
        have := hM 0 hp
        exact Ext.precomp_mk₀_injective_of_epi L q (Subsingleton.elim _ _)
      | succ p =>
        have := hM (p + 1) hp
        obtain ⟨β, rfl⟩ :=
          Ext.contravariant_sequence_exact₃ hS L γ (Subsingleton.elim _ _) (add_comm 1 p)
        by_cases hpj : p = j
        · subst hpj
          exact (connecting_eq_zero_iff hS L β).2 (h0 β)
        · have := hM p hpj
          rw [Subsingleton.elim β 0, Ext.comp_zero]
    refine subsingleton_ext_quotient_of_coregular c n (Nat.le_of_succ_le_succ hc) (cutEndo f hf)
      (cutEndo_comm f hf) (ModuleCat.ofHom a') hreg' L j hQ (fun l γ hγ => ?_) i (by omega)
    obtain ⟨β, ⟨hβ0, hβs⟩, hβl⟩ := hco.2 l (extPrecomp k q L j γ) ⟨fun _ => hker γ,
      fun i hi => by rw [← hnat, hγ i (Fin.succ_lt_succ_iff.1 hi), map_zero]⟩
    obtain ⟨δ, rfl⟩ := hlift β (hβ0 (Fin.succ_pos l))
    refine ⟨δ, fun i hi => hqinj ?_, hqinj (by rw [hnat, hβl])⟩
    rw [hnat, map_zero]
    exact hβs i (Fin.succ_lt_succ_iff.2 hi)

end SatakeTheory
