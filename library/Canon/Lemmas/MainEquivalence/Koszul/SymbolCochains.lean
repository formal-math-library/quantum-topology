import Canon.Lemmas.MainEquivalence.Koszul.SymbolCalculus

/-!
# Symbols of Koszul cochains

The Koszul cochains of filtered operators have symbols, which are cochains of the symbols of the
operators. They are compatible with the differentials.

## Main definitions

* `Koszul.gradedPart`: the projection of the cochains of the symbols to one level.
* `Koszul.cochainSymbol`: the symbol of a cochain.
-/

noncomputable section

namespace Koszul

variable {n : ℕ} {A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G]
  [Module A G]

/-- The projection of cochains with values in a graded module to one level. -/
def gradedPart (p : ℤ → Module.End A G) (e : Fin n → ℤ) (m : ℤ) :
    Module.End A (Finset (Fin n) → G) :=
  LinearMap.pi fun t => p (m + ∑ i ∈ tᶜ, e i) ∘ₗ LinearMap.proj t

theorem gradedPart_apply (p : ℤ → Module.End A G) (e : Fin n → ℤ) (m : ℤ) (b : Finset (Fin n) → G)
    (t : Finset (Fin n)) : gradedPart p e m b t = p (m + ∑ i ∈ tᶜ, e i) (b t) :=
  rfl

theorem gradedPart_component (p : ℤ → Module.End A G) (e : Fin n → ℤ) (m l : ℤ)
    (b : Finset (Fin n) → G) : gradedPart p e m (component (R := A) l b) =
      component (R := A) l (gradedPart p e m b) := by
  funext t
  rw [component_apply, gradedPart_apply, component_apply, apply_ite (p _), map_zero]
  rfl

variable {F : ℤ → Submodule A M} {e : Fin n → ℤ} {f : Fin n → Module.End A M}

theorem component_mem_level {m : ℤ} {a : Finset (Fin n) → M} (ha : a ∈ level F e m) (l : ℤ) :
    component (R := A) l a ∈ level F e m := by
  rw [mem_level] at ha ⊢
  intro t
  rw [component_apply]
  split_ifs
  · exact ha t
  · exact zero_mem _

/-- The symbol of a cochain. -/
def cochainSymbol (σ : ∀ m, F m →ₗ[A] G) (e : Fin n → ℤ) (m : ℤ) :
    level F e m →ₗ[A] Finset (Fin n) → G :=
  LinearMap.pi fun t => σ (m + ∑ i ∈ tᶜ, e i) ∘ₗ
    (LinearMap.proj t ∘ₗ Submodule.subtype _).codRestrict _ fun a => mem_level.1 a.2 t

theorem cochainSymbol_apply (σ : ∀ m, F m →ₗ[A] G) {m : ℤ} (a : level F e m) (t : Finset (Fin n)) :
    cochainSymbol σ e m a t = σ (m + ∑ i ∈ tᶜ, e i) ⟨a.1 t, mem_level.1 a.2 t⟩ :=
  rfl

theorem cochainSymbol_component (σ : ∀ m, F m →ₗ[A] G) {m : ℤ} (a : level F e m) (l : ℤ) :
    cochainSymbol σ e m ⟨_, component_mem_level a.2 l⟩ =
      component (R := A) l (cochainSymbol σ e m a) := by
  funext t
  rw [component_apply]
  split_ifs with h
  · exact congrArg (σ _) (Subtype.ext ((component_apply l a.1 t).trans (if_pos h)))
  · exact (congrArg (σ _) (Subtype.ext ((component_apply l a.1 t).trans (if_neg h)))).trans
      (map_zero _)

namespace HasSymbols

variable {p : ℤ → Module.End A G} {φ : Fin n → Module.End A G} {σ : ∀ m, F m →ₗ[A] G}
  (h : HasSymbols F e f p φ σ)
include h

theorem gradedPart_gradedPart (i j : ℤ) (b : Finset (Fin n) → G) :
    gradedPart p e i (gradedPart p e j b) = if i = j then gradedPart p e j b else 0 := by
  funext t
  rw [gradedPart_apply, gradedPart_apply, h.proj_proj]
  split_ifs <;> first | rfl | omega

theorem exists_sum_gradedPart (b : Finset (Fin n) → G) :
    ∃ s : Finset ℤ, ∑ m ∈ s, gradedPart p e m b = b := by
  classical
  choose s hs using fun t => h.exists_sum_proj (b t)
  have h0 (t : Finset (Fin n)) (m : ℤ) (hm : m ∉ s t) : p m (b t) = 0 := by
    rw [← hs t, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h.proj_proj]
    exact if_neg fun h' : m = j => hm (h' ▸ hj)
  refine ⟨Finset.univ.biUnion fun t : Finset (Fin n) => (s t).image (· - ∑ i ∈ tᶜ, e i),
    funext fun t => ?_⟩
  rw [Finset.sum_apply]
  refine (Finset.sum_image (f := fun m => p m (b t)) (g := (· + ∑ i ∈ tᶜ, e i))
    fun _ _ _ _ h => add_right_cancel h).symm.trans ((Finset.sum_subset (fun m hm => ?_)
      fun m _ hm => h0 t m hm).symm.trans (hs t))
  exact Finset.mem_image.2 ⟨m - ∑ i ∈ tᶜ, e i, Finset.mem_biUnion.2
    ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hm⟩, sub_add_cancel _ _⟩

theorem deriv_gradedPart (m : ℤ) (b : Finset (Fin n) → G) :
    deriv φ (gradedPart p e m b) = gradedPart p e m (deriv φ b) := by
  funext t
  rw [gradedPart_apply, deriv_apply, deriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_zsmul, h.proj_apply, gradedPart_apply, add_sum_compl_erase e m hi]

theorem gradedPart_cochainSymbol {m : ℤ} (a : level F e m) :
    gradedPart p e m (cochainSymbol σ e m a) = cochainSymbol σ e m a := by
  funext t
  rw [gradedPart_apply]
  obtain ⟨g, hg⟩ := (h.range_symbol _).le
    ⟨⟨a.1 t, mem_level.1 a.2 t⟩, rfl⟩
  rw [cochainSymbol_apply, ← hg, h.proj_proj, if_pos rfl]

theorem exists_cochainSymbol_eq {m : ℤ} {b : Finset (Fin n) → G} (hb : gradedPart p e m b = b) :
    ∃ a, cochainSymbol σ e m a = b := by
  have h1 (t : Finset (Fin n)) : ∃ x, σ (m + ∑ i ∈ tᶜ, e i) x = b t :=
    (h.range_symbol _).ge ⟨b t, congrFun hb t⟩
  choose x hx using h1
  exact ⟨⟨fun t => x t, mem_level.2 fun t => (x t).2⟩, funext hx⟩

theorem cochainSymbol_eq_zero_iff {m : ℤ} (a : level F e m) :
    cochainSymbol σ e m a = 0 ↔ a.1 ∈ level F e (m - 1) := by
  rw [mem_level, funext_iff]
  refine forall_congr' fun t => ?_
  rw [cochainSymbol_apply, Pi.zero_apply, h.symbol_eq_zero_iff, sub_add_eq_add_sub]

theorem cochainSymbol_deriv {m : ℤ} (a : level F e m) :
    cochainSymbol σ e m ⟨_, deriv_mem_level h.apply_mem a.2⟩ =
      deriv φ (cochainSymbol σ e m a) := by
  funext t
  have h1 (i : t) : a.1 (t.erase i) ∈ F (m + ∑ i ∈ tᶜ, e i + e i) :=
    add_sum_compl_erase e m i.2 ▸ mem_level.1 a.2 _
  have h2 : (⟨deriv f a.1 t, mem_level.1 (deriv_mem_level h.apply_mem a.2) t⟩ :
      F (m + ∑ i ∈ tᶜ, e i)) = ∑ i ∈ t.attach, CochainComplex.koszulSign t i •
        ⟨f i (a.1 (t.erase i)), h.apply_mem _ _ _ (h1 i)⟩ := by
    refine Subtype.ext ((deriv_apply f a.1 t).trans ?_)
    rw [← Finset.sum_attach, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [deriv_apply, ← Finset.sum_attach]
  refine (congrArg (σ _) h2).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  refine congrArg _ ((h.symbol_apply _ i ⟨_, h1 i⟩).trans (congrArg (φ i) ?_))
  exact symbol_congr σ (add_sum_compl_erase e m i.2).symm rfl

end HasSymbols

end Koszul

end
