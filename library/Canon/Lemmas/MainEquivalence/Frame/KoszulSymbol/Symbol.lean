import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Comm
import Mathlib.Algebra.DirectSum.Basic

open CochainComplex

namespace Koszul

variable {n : ℕ} {M : Type*} [AddCommGroup M] {S G : Type*} [CommRing S] [AddCommGroup G]
  [Module S G]

/-- An exhaustive filtration `K` of a group, which the operators `u i` lower by `κ i`, with the
graded group `𝒢`.  The symbols `σ m a` are the classes in degree `m`, and the operators act on them
as elements `η i` of a commutative ring. -/
structure IsSymbol (u : Fin n → M → M) (κ : Fin n → ℕ) (η : Fin n → S) (K : ℤ → AddSubgroup M)
    (𝒢 : ℤ → AddSubgroup G) (σ : ℤ → M → G) : Prop where
  monotone : Monotone K
  exists_mem (a : M) : ∃ m, a ∈ K m
  apply_mem {m : ℤ} {i : Fin n} {a : M} : a ∈ K (m + κ i) → u i a ∈ K m
  isInternal : DirectSum.IsInternal 𝒢
  symbol_mem {m : ℤ} {a : M} : a ∈ K m → σ m a ∈ 𝒢 m
  exists_symbol_eq {m : ℤ} {g : G} : g ∈ 𝒢 m → ∃ a ∈ K m, σ m a = g
  symbol_add {m : ℤ} {a b : M} : a ∈ K m → b ∈ K m → σ m (a + b) = σ m a + σ m b
  symbol_eq_zero_iff {m : ℤ} {a : M} : a ∈ K m → (σ m a = 0 ↔ a ∈ K (m - 1))
  symbol_apply {m : ℤ} {i : Fin n} {a : M} :
    a ∈ K (m + κ i) → σ m (u i a) = η i • σ (m + κ i) a

namespace IsSymbol

variable {u : Fin n → M → M} {κ : Fin n → ℕ} {η : Fin n → S} {K : ℤ → AddSubgroup M}
  {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G} (h : IsSymbol u κ η K 𝒢 σ)
include h

theorem exists_hom (m : ℤ) : ∃ f : K m →+ G, ∀ a, f a = σ m a :=
  ⟨AddMonoidHom.mk' (fun a => σ m a) fun a b => h.symbol_add a.2 b.2, fun _ => rfl⟩

/-- The homogeneous components of the elements of the graded group. -/
theorem exists_component : ∃ p : ℤ → G →+ G, (∀ j g, p j g ∈ 𝒢 j) ∧
    (∀ j, ∀ g ∈ 𝒢 j, p j g = g) ∧ ∀ j i g, p j (η i • g) = η i • p (j + κ i) g := by
  classical
  let e := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom 𝒢) h.isInternal
  let p (j : ℤ) : G →+ G :=
    ((𝒢 j).subtype.comp (DFinsupp.evalAddMonoidHom j)).comp e.symm.toAddMonoidHom
  have h1 (l j : ℤ) (g : 𝒢 l) : p j g = if l = j then (g : G) else 0 := by
    have h2 : e.symm (g : G) = DirectSum.of (fun j => 𝒢 j) l g :=
      e.symm_apply_eq.2 (DirectSum.coeAddMonoidHom_of 𝒢 l g).symm
    change ((e.symm (g : G) j : 𝒢 j) : G) = _
    rw [h2, DirectSum.coe_of_apply]
    split_ifs <;> rfl
  refine ⟨p, fun j g => (e.symm g j).2, fun j g hg => (h1 j j ⟨g, hg⟩).trans (if_pos rfl),
    fun j i g => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective g
  induction y using DirectSum.induction_on with
  | zero => simp
  | of l x =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + κ i := ⟨l - κ i, by ring⟩
    obtain ⟨a, ha, hx⟩ := h.exists_symbol_eq x.2
    have h2 : e (DirectSum.of (fun j => 𝒢 j) (m + κ i) x) = x := DirectSum.coeAddMonoidHom_of 𝒢 _ x
    rw [h2, h1, ← hx, ← h.symbol_apply ha]
    refine (h1 m j ⟨_, h.symbol_mem (h.apply_mem ha)⟩).trans ?_
    by_cases hmj : m = j
    · subst hmj
      simp [h.symbol_apply ha]
    · simp [hmj]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]

theorem symbol_sum {ι : Type*} (s : Finset ι) (z : ι → ℤ) {f : ι → M} {m : ℤ}
    (hf : ∀ i ∈ s, f i ∈ K m) : σ m (∑ i ∈ s, z i • f i) = ∑ i ∈ s, z i • σ m (f i) := by
  obtain ⟨F, hF⟩ := h.exists_hom m
  rw [← Finset.sum_attach, ← Finset.sum_attach s]
  have h1 : F (∑ i : s, z i • ⟨f i, hf i i.2⟩) = ∑ i : s, z i • F ⟨f i, hf i i.2⟩ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul F _ _
  simpa [hF] using h1

/-- An element whose symbol is a combination of those of the operators is a sum of their values, up
to an element of lower degree. -/
theorem exists_sub_sum_mem {m : ℤ} {a : M} (ha : a ∈ K m)
    (hσ : σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G)) :
    ∃ c : Fin n → M, a - ∑ i, u i (c i) ∈ K (m - 1) := by
  obtain ⟨p, hp, hp', hpη⟩ := h.exists_component
  obtain ⟨g, hg⟩ : ∃ g : Fin n → G, ∑ i, η i • g i = σ m a := by
    refine Submodule.smul_induction_on hσ (fun r hr y _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
      exact ⟨fun i => c i • y, by simp only [Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro x y ⟨g, rfl⟩ ⟨g', rfl⟩
      exact ⟨g + g', by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
  choose c hc hcσ using fun i => h.exists_symbol_eq (hp (m + κ i) (g i))
  have h1 : ∑ i, u i (c i) ∈ K m := sum_mem fun i _ => h.apply_mem (hc i)
  refine ⟨c, (h.symbol_eq_zero_iff (sub_mem ha h1)).1 ?_⟩
  have h2 : σ m (∑ i, u i (c i)) = σ m a := by
    have h3 := h.symbol_sum Finset.univ (fun _ => 1) fun i _ => h.apply_mem (hc i)
    simp only [one_smul] at h3
    rw [h3, ← hp' m _ (h.symbol_mem ha), ← hg, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h.symbol_apply (hc i), hcσ, hpη]
  have h3 := h.symbol_add (sub_mem ha h1) h1
  rwa [sub_add_cancel, h2, right_eq_add] at h3

end IsSymbol

section Comm

variable {P : Type*} [CommRing P] [Module P M] {x : Fin n → P} {κ : Fin n → ℕ} {η : Fin n → S}
  {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- The level of the component `t` in the degree `m` of the complex. -/
abbrev shift (κ : Fin n → ℕ) (m : ℤ) (t : Finset (Fin n)) : ℤ := m + ∑ i ∈ tᶜ, (κ i : ℤ)

theorem shift_univ (κ : Fin n → ℕ) (m : ℤ) : shift κ m Finset.univ = m := by simp [shift]

theorem shift_erase (κ : Fin n → ℕ) (m : ℤ) {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) :
    shift κ m (t.erase i) = shift κ m t + κ i := by
  rw [shift, shift, Finset.compl_erase, Finset.sum_insert (Finset.notMem_compl.2 hi)]
  ring

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

theorem smulDeriv_mem {m : ℤ} {a : Finset (Fin n) → M} (ha : ∀ t, a t ∈ K (shift κ m t))
    (t : Finset (Fin n)) : smulDeriv x a t ∈ K (shift κ m t) := by
  rw [smulDeriv_apply]
  exact sum_mem fun i hi => zsmul_mem (h.apply_mem (shift_erase κ m hi ▸ ha _)) _

theorem symbol_smulDeriv {m : ℤ} {a : Finset (Fin n) → M} (ha : ∀ t, a t ∈ K (shift κ m t))
    (t : Finset (Fin n)) : σ (shift κ m t) (smulDeriv x a t) =
      smulDeriv η (fun t => σ (shift κ m t) (a t)) t := by
  rw [smulDeriv_apply, smulDeriv_apply, h.symbol_sum _ _ fun i hi =>
    h.apply_mem (shift_erase κ m hi ▸ ha _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [shift_erase κ m hi, h.symbol_apply (shift_erase κ m hi ▸ ha _)]

/-- If the symbol is a coboundary, then a coboundary lowers the degree. -/
theorem exists_sub_mem {m : ℤ} {a : Finset (Fin n) → M} (ha : ∀ t, a t ∈ K (shift κ m t))
    {g : Finset (Fin n) → G} (hg : ∀ t, σ (shift κ m t) (a t) = smulDeriv η g t) :
    ∃ c : Finset (Fin n) → M, (∀ t, c t ∈ K (shift κ m t)) ∧
      ∀ t, a t - smulDeriv x c t ∈ K (shift κ (m - 1) t) := by
  obtain ⟨p, hp, hp', hpη⟩ := h.exists_component
  choose c hc hcσ using fun t => h.exists_symbol_eq (hp (shift κ m t) (g t))
  refine ⟨c, hc, fun t => ?_⟩
  have h1 : smulDeriv x c t ∈ K (shift κ m t) := h.smulDeriv_mem hc t
  have h2 : σ (shift κ m t) (smulDeriv x c t) = σ (shift κ m t) (a t) := by
    rw [h.symbol_smulDeriv hc, ← hp' _ _ (h.symbol_mem (ha t)), hg, smulDeriv_apply,
      smulDeriv_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, hpη, hcσ, shift_erase κ m hi]
  have h3 : shift κ (m - 1) t = shift κ m t - 1 := by simp only [shift]; ring
  rw [h3, ← h.symbol_eq_zero_iff (sub_mem (ha t) h1)]
  have h4 := h.symbol_add (sub_mem (ha t) h1) h1
  rwa [sub_add_cancel, h2, right_eq_add] at h4

end IsSymbol

end Comm

end Koszul
