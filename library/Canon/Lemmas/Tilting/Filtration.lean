/-
Filtrations of a module whose successive quotients belong to a given family of modules.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Filtrations with prescribed subquotients

Let `A` be a ring and `W i` a family of `A`-modules.  A module `V` has a filtration with
subquotients in the family when there is a finite chain of submodules
`0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` in which every quotient `F (j + 1) / F j` is isomorphic to some
`W i`.  Weyl filtrations and dual Weyl filtrations of modules over a quantum group are of this
kind.

## Main definitions

* `Tilting.HasFiltration A W V`: the module `V` has such a filtration.
* `Tilting.IsFiltrationStep W N N'`: one step of a filtration, `N ≤ N'` with `N' / N` isomorphic
  to some `W i`.

## Main results

* `Tilting.hasFiltration_iff_reflTransGen`: a filtration is a chain of steps from `⊥` to `⊤`.
* `Tilting.hasFiltration_iff_subsingleton_or`: `V` has a filtration if and only if `V` is zero
  or has a submodule `N` with a filtration such that `V / N` is isomorphic to some `W i`.
* `Tilting.HasFiltration.of_linearEquiv`, `Tilting.HasFiltration.of_submodule_quotient`,
  `Tilting.HasFiltration.prod`: invariance under isomorphism, extensions and direct sums.
* `Tilting.HasFiltration.exists_surjective`: a nonzero module with a filtration maps onto some
  `W i`.
* `Tilting.HasFiltration.finite`: finiteness over a ring of scalars passes from the `W i` to `V`.
-/

namespace Tilting

variable (A : Type*) [Ring A] {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)]

/-- The `A`-module `V` has a filtration with subquotients in the family `W`: there are a
natural number `n` and submodules `F 0 ≤ F 1 ≤ ⋯ ≤ F n` of `V` with `F 0 = 0` and `F n = V`
such that, for every `j < n`, the quotient of `F (j + 1)` by `F j` is isomorphic, as an
`A`-module, to `W i` for some index `i`.  The zero module has the filtration with `n = 0`. -/
def HasFiltration (V : Type*) [AddCommGroup V] [Module A V] : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule A V), F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
    (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
    ∀ j : Fin n, ∃ i : ι,
      Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ)) ≃ₗ[A] W i)

variable {A} {V : Type*} [AddCommGroup V] [Module A V] {V' : Type*} [AddCommGroup V']
  [Module A V']

/-- One step of a filtration with subquotients in the family `W`: the submodule `N` lies in the
submodule `N'`, and the quotient of `N'` by `N` is isomorphic to `W i` for some index `i`. -/
def IsFiltrationStep (N N' : Submodule A V) : Prop :=
  N ≤ N' ∧ ∃ i : ι, Nonempty ((N' ⧸ N.submoduleOf N') ≃ₗ[A] W i)

/-- A linear map `f` that carries the submodule `N'` onto `M'`, and under which the elements of
`N'` sent into `M` are exactly those of `N`, identifies the subquotient `N' / N` of its source
with the subquotient `M' / M` of its target. -/
noncomputable def subquotientEquiv (f : V →ₗ[A] V') (N N' : Submodule A V)
    (M M' : Submodule A V') (h1 : N'.map f = M') (h2 : ∀ x ∈ N', f x ∈ M ↔ x ∈ N) :
    (N' ⧸ N.submoduleOf N') ≃ₗ[A] (M' ⧸ M.submoduleOf M') := by
  have hmem : ∀ x ∈ N', f x ∈ M' := fun x hx => h1 ▸ Submodule.mem_map_of_mem hx
  let g : N' →ₗ[A] M' ⧸ M.submoduleOf M' :=
    (M.submoduleOf M').mkQ ∘ₗ (f.restrict (p := N') (q := M') hmem)
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← h1] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker g = N.submoduleOf N' := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h2 x x.2
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)

variable {W}

/-- The image of a filtration step under an injective linear map is a filtration step. -/
theorem IsFiltrationStep.map {f : V →ₗ[A] V'} (hf : Function.Injective f)
    {N N' : Submodule A V} (h : IsFiltrationStep W N N') :
    IsFiltrationStep W (N.map f) (N'.map f) := by
  obtain ⟨hle, i, ⟨e⟩⟩ := h
  refine ⟨Submodule.map_mono hle, i, ⟨?_⟩⟩
  refine (subquotientEquiv f N N' (N.map f) (N'.map f) rfl ?_).symm.trans e
  intro x _
  exact hf.mem_set_image

/-- The preimage under a linear map of a filtration step whose larger submodule lies in the
range of the map is a filtration step. -/
theorem IsFiltrationStep.comap (f : V →ₗ[A] V') {M M' : Submodule A V'}
    (hM : M' ≤ LinearMap.range f) (h : IsFiltrationStep W M M') :
    IsFiltrationStep W (M.comap f) (M'.comap f) := by
  obtain ⟨hle, i, ⟨e⟩⟩ := h
  refine ⟨Submodule.comap_mono hle, i, ⟨?_⟩⟩
  refine (subquotientEquiv f (M.comap f) (M'.comap f) M M' ?_ ?_).trans e
  · exact Submodule.map_comap_eq_of_le hM
  · intro x _
    exact Iff.rfl

variable (W)

/-- A module has a filtration with subquotients in the family `W` if and only if its zero
submodule is joined to the whole module by a finite chain of filtration steps. -/
theorem hasFiltration_iff_reflTransGen :
    HasFiltration A W V ↔
      Relation.ReflTransGen (IsFiltrationStep W) (⊥ : Submodule A V) ⊤ := by
  constructor
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    rw [← h0, ← hn]
    clear h0 hn
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      have := ih (fun j => F j.castSucc) (fun j => hle j.castSucc) (fun j => hq j.castSucc)
      exact Relation.ReflTransGen.tail this ⟨hle (Fin.last n), hq (Fin.last n)⟩
  · intro h
    suffices H : ∀ N : Submodule A V, Relation.ReflTransGen (IsFiltrationStep W) ⊥ N →
        ∃ (n : ℕ) (F : Fin (n + 1) → Submodule A V), F 0 = ⊥ ∧ F (Fin.last n) = N ∧
          ∀ j : Fin n, IsFiltrationStep W (F j.castSucc) (F j.succ) by
      obtain ⟨n, F, h0, hn, hs⟩ := H ⊤ h
      exact ⟨n, F, h0, hn, fun j => (hs j).1, fun j => (hs j).2⟩
    intro N hN
    induction hN with
    | refl => exact ⟨0, fun _ => ⊥, rfl, rfl, fun j => j.elim0⟩
    | @tail b c _ hstep ih =>
      obtain ⟨n, F, h0, hn, hs⟩ := ih
      refine ⟨n + 1, Fin.snoc (α := fun _ => Submodule A V) F c, ?_, ?_, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
      · rw [Fin.snoc_last]
      · intro j
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hn]
          exact hstep
        | cast j =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hs j

variable {W}

/-- An injective linear map carries a chain of filtration steps to a chain of filtration
steps between the images. -/
theorem reflTransGen_isFiltrationStep_map {f : V →ₗ[A] V'} (hf : Function.Injective f)
    {P Q : Submodule A V} (h : Relation.ReflTransGen (IsFiltrationStep W) P Q) :
    Relation.ReflTransGen (IsFiltrationStep W) (P.map f) (Q.map f) :=
  Relation.ReflTransGen.lift (Submodule.map f) (fun _ _ h' => IsFiltrationStep.map hf h') _ _ h

/-- The preimages under a linear map of a chain of filtration steps that ends inside the range
of the map form a chain of filtration steps. -/
theorem reflTransGen_isFiltrationStep_comap (f : V →ₗ[A] V') {P Q : Submodule A V'}
    (hQ : Q ≤ LinearMap.range f) (h : Relation.ReflTransGen (IsFiltrationStep W) P Q) :
    Relation.ReflTransGen (IsFiltrationStep W) (P.comap f) (Q.comap f) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail (ih (hstep.1.trans hQ)) (hstep.comap f hQ)

variable (W)

/-- A submodule `N` is the last step of a filtration of `V` exactly when the quotient `V / N`
is isomorphic to a member of the family. -/
theorem isFiltrationStep_top_iff (N : Submodule A V) :
    IsFiltrationStep W N ⊤ ↔ ∃ i : ι, Nonempty ((V ⧸ N) ≃ₗ[A] W i) := by
  have e : ((⊤ : Submodule A V) ⧸ N.submoduleOf ⊤) ≃ₗ[A] (V ⧸ N) :=
    Submodule.Quotient.equiv (N.submoduleOf ⊤) N Submodule.topEquiv (by
      ext x
      simp [Submodule.submoduleOf])
  constructor
  · rintro ⟨_, i, ⟨e'⟩⟩
    exact ⟨i, ⟨e.symm.trans e'⟩⟩
  · rintro ⟨i, ⟨e'⟩⟩
    exact ⟨le_top, i, ⟨e.trans e'⟩⟩

/-- The zero module has a filtration with subquotients in any family: the empty one. -/
theorem hasFiltration_of_subsingleton [Subsingleton V] : HasFiltration A W V := by
  rw [hasFiltration_iff_reflTransGen, Subsingleton.elim (⊤ : Submodule A V) ⊥]

/-- A module isomorphic to a member of the family has a filtration, with a single step. -/
theorem hasFiltration_of_linearEquiv_apply {i : ι} (e : V ≃ₗ[A] W i) :
    HasFiltration A W V := by
  rw [hasFiltration_iff_reflTransGen]
  exact Relation.ReflTransGen.single
    ((isFiltrationStep_top_iff W ⊥).2 ⟨i, ⟨(Submodule.quotEquivOfEqBot ⊥ rfl).trans e⟩⟩)

/-- Every member of the family has a filtration with subquotients in the family. -/
theorem hasFiltration_apply (i : ι) : HasFiltration A W (W i) :=
  hasFiltration_of_linearEquiv_apply W (LinearEquiv.refl A (W i))

variable {W}

/-- Having a filtration with subquotients in the family `W` is invariant under isomorphism of
modules. -/
theorem HasFiltration.of_linearEquiv (e : V ≃ₗ[A] V') (h : HasFiltration A W V) :
    HasFiltration A W V' := by
  rw [hasFiltration_iff_reflTransGen] at h ⊢
  have := reflTransGen_isFiltrationStep_map (f := e.toLinearMap) e.injective h
  rwa [Submodule.map_bot, Submodule.map_top, LinearEquiv.range] at this

/-- Extensions: if a submodule `N` of `V` and the quotient `V / N` both have filtrations with
subquotients in the family `W`, then so does `V`. -/
theorem HasFiltration.of_submodule_quotient (N : Submodule A V) (hN : HasFiltration A W N)
    (hQ : HasFiltration A W (V ⧸ N)) : HasFiltration A W V := by
  rw [hasFiltration_iff_reflTransGen] at hN hQ ⊢
  have h1 := reflTransGen_isFiltrationStep_map (f := N.subtype) N.injective_subtype hN
  rw [Submodule.map_bot, Submodule.map_subtype_top] at h1
  have h2 := reflTransGen_isFiltrationStep_comap N.mkQ (by rw [Submodule.range_mkQ]) hQ
  rw [Submodule.comap_top, ← LinearMap.ker, Submodule.ker_mkQ] at h2
  exact h1.trans h2

/-- The direct sum of two modules that have filtrations with subquotients in the family `W`
has such a filtration. -/
theorem HasFiltration.prod (h : HasFiltration A W V) (h' : HasFiltration A W V') :
    HasFiltration A W (V × V') := by
  refine HasFiltration.of_submodule_quotient (LinearMap.range (LinearMap.inl A V V')) ?_ ?_
  · exact h.of_linearEquiv
      (LinearEquiv.ofInjective (LinearMap.inl A V V') LinearMap.inl_injective)
  · refine h'.of_linearEquiv (LinearEquiv.symm ?_)
    exact (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl A V V')).trans
      ((LinearMap.snd A V V').quotKerEquivOfSurjective LinearMap.snd_surjective)

variable (W)

/-- Inductive description of filtrations: a module has a filtration with subquotients in the
family `W` if and only if it is zero, or it has a submodule `N` with such a filtration whose
quotient `V / N` is isomorphic to a member of the family. -/
theorem hasFiltration_iff_subsingleton_or :
    HasFiltration A W V ↔ Subsingleton V ∨
      ∃ N : Submodule A V, HasFiltration A W N ∧ ∃ i : ι, Nonempty ((V ⧸ N) ≃ₗ[A] W i) := by
  constructor
  · intro h
    rw [hasFiltration_iff_reflTransGen] at h
    rcases h.cases_tail with h | ⟨N, hN, hstep⟩
    · exact Or.inl ((Submodule.subsingleton_iff A).1 (subsingleton_iff_bot_eq_top.1 h.symm))
    · refine Or.inr ⟨N, ?_, (isFiltrationStep_top_iff W N).1 hstep⟩
      rw [hasFiltration_iff_reflTransGen]
      have := reflTransGen_isFiltrationStep_comap N.subtype (by rw [Submodule.range_subtype]) hN
      rwa [Submodule.comap_subtype_self, ← LinearMap.ker, Submodule.ker_subtype] at this
  · rintro (h | ⟨N, hN, hi⟩)
    · exact hasFiltration_of_subsingleton W
    · rw [hasFiltration_iff_reflTransGen] at hN ⊢
      have h1 := reflTransGen_isFiltrationStep_map (f := N.subtype) N.injective_subtype hN
      rw [Submodule.map_bot, Submodule.map_subtype_top] at h1
      exact h1.tail ((isFiltrationStep_top_iff W N).2 hi)

variable {W}

/-- A nonzero module that has a filtration with subquotients in the family `W` maps onto a
member of the family: onto the last subquotient of the filtration. -/
theorem HasFiltration.exists_surjective [Nontrivial V] (h : HasFiltration A W V) :
    ∃ (i : ι) (f : V →ₗ[A] W i), Function.Surjective f := by
  rcases (hasFiltration_iff_subsingleton_or W).1 h with h0 | ⟨N, -, i, ⟨e⟩⟩
  · exact (not_subsingleton V h0).elim
  · exact ⟨i, e.toLinearMap ∘ₗ N.mkQ, e.surjective.comp (Submodule.mkQ_surjective N)⟩

/-- Finiteness passes along filtrations: if every member of the family `W` is a finite module
over a ring of scalars `k` acting compatibly, then so is every module that has a filtration
with subquotients in the family. -/
theorem HasFiltration.finite (k : Type*) [Ring k] [SMul k A] [Module k V] [IsScalarTower k A V]
    [∀ i, Module k (W i)] [∀ i, IsScalarTower k A (W i)] [∀ i, Module.Finite k (W i)]
    (h : HasFiltration A W V) : Module.Finite k V := by
  rw [hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule A V,
      Relation.ReflTransGen (IsFiltrationStep W) ⊥ N → Module.Finite k N by
    have := H ⊤ h
    exact Module.Finite.equiv ((Submodule.topEquiv (R := A) (M := V)).restrictScalars k)
  intro N hN
  induction hN with
  | refl => infer_instance
  | @tail N N' _ hstep ih =>
    obtain ⟨hle, i, ⟨e⟩⟩ := hstep
    let f : N →ₗ[k] N' := (Submodule.inclusion hle).restrictScalars k
    let g : N' →ₗ[k] W i := (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k
    refine Module.Finite.of_exact (f := f) (g := g) ?_ ?_
    · intro y
      change e ((N.submoduleOf N').mkQ y) = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨⟨y.1, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.2
    · exact e.surjective.comp (Submodule.mkQ_surjective _)

end Tilting
