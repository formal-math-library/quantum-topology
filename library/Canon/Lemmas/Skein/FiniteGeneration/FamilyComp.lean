/-
Composition of finitely many families of maps of a manifold with pairwise disjoint supports.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Families of maps with disjoint supports

Let `Φ j u : F → F`, for `j` in a finite set and a real parameter `u`, be smooth families of maps
of an oriented manifold, each starting at the identity and consisting, for `0 ≤ u ≤ 1`, of
injective orientation-preserving maps, and suppose that `Φ j u` is the identity off a set `A j`,
the sets `A j` being pairwise disjoint.  An injective map which is the identity off `A j` maps
`A j` into itself, so the maps `Φ j u` for different `j` do not interfere, and their composite
`Ψ u` is a family of the same kind which is `Φ j u` on `A j` and the identity off the union of
the `A j`.

This is used to push a compact set towards several ends of a surface at the same time.

## Main results

* `Skein.exists_family_of_pairwise_disjoint`: the composite family.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- An injective map which is the identity off a set maps the set into itself. -/
theorem apply_mem_of_injective_of_forall_notMem {α : Type*} {f : α → α} {A : Set α}
    (hf : Function.Injective f) (hA : ∀ x, x ∉ A → f x = x) {x : α} (hx : x ∈ A) : f x ∈ A := by
  by_contra h
  have hfx : f x = x := hf (hA (f x) h)
  exact h (hfx.symm ▸ hx)

variable [IsManifold I ∞ F] {o : Manifold.Orientation I F}

/-- The composite of finitely many families of maps with pairwise disjoint supports, for the
families indexed by a finite subset of the index type. -/
theorem exists_family_of_pairwise_disjoint_finset {ι : Type*} (A : ι → Set F)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (Φ : ι → ℝ → F → F)
    (hΦ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => Φ j p.1 p.2)
    (h0 : ∀ j x, Φ j 0 x = x)
    (hinj : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Φ j u))
    (ho : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ j u))
    (hsupp : ∀ j u x, x ∉ A j → Φ j u x = x) (s : Finset ι) :
    ∃ Ψ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Ψ u)) ∧
      (∀ j ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ A j, Ψ u x = Φ j u x) ∧
      ∀ u x, (∀ j ∈ s, x ∉ A j) → Ψ u x = x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ x => x, contMDiff_snd, fun _ => rfl, fun _ _ => Function.injective_id,
      fun _ _ x => o.preservesAt_id x, fun j hj => absurd hj (Finset.notMem_empty j),
      fun _ _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hΨinj, hΨo, hΨA, hΨoff⟩ := ih
    have hslice : ∀ (G : ℝ → F → F), ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => G p.1 p.2) →
        ∀ u, ContMDiff I I ∞ (G u) := fun G hG u =>
      hG.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨fun u x => Φ a u (Ψ u x), ?_, fun x => ?_, fun u hu => ?_, fun u hu x => ?_,
      fun j hj u hu x hx => ?_, fun u x hx => ?_⟩
    · exact (hΦ a).comp (contMDiff_fst.prodMk hΨ)
    · show Φ a 0 (Ψ 0 x) = x
      rw [hΨ0, h0]
    · exact (hinj a u hu).comp (hΨinj u hu)
    · exact Manifold.Orientation.PreservesAt.comp (ho a u hu (Ψ u x)) (hΨo u hu x)
        ((hslice (Φ a) (hΦ a) u).mdifferentiableAt (by simp))
        ((hslice Ψ hΨ u).mdifferentiableAt (by simp))
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · have hoff : ∀ i ∈ s, x ∉ A i := fun i hi hxi =>
          Set.disjoint_left.1 (hA (fun h => ha (h ▸ hi) : j ≠ i)) hx hxi
        show Φ j u (Ψ u x) = Φ j u x
        rw [hΨoff u x hoff]
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        have hmem : Φ j u x ∈ A j :=
          apply_mem_of_injective_of_forall_notMem (hinj j u hu) (hsupp j u) hx
        show Φ a u (Ψ u x) = Φ j u x
        rw [hΨA j hjs u hu x hx]
        exact hsupp a u _ fun h => Set.disjoint_left.1 (hA hja) hmem h
    · show Φ a u (Ψ u x) = x
      rw [hΨoff u x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
      exact hsupp a u x (hx a (Finset.mem_insert_self a s))

/-- **Composition of families with disjoint supports.**  Let `Φ j`, for `j` in a finite type, be
smooth families of maps of the oriented manifold `F`, starting at the identity, injective and
orientation-preserving for `0 ≤ u ≤ 1`, each `Φ j u` being the identity off a set `A j`, and let
the sets `A j` be pairwise disjoint.  Then there is a family `Ψ` of the same kind which is
`Φ j u` on `A j`, for `0 ≤ u ≤ 1`, and the identity off the union of the sets `A j`. -/
theorem exists_family_of_pairwise_disjoint {ι : Type*} [Finite ι] (A : ι → Set F)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (Φ : ι → ℝ → F → F)
    (hΦ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => Φ j p.1 p.2)
    (h0 : ∀ j x, Φ j 0 x = x)
    (hinj : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Φ j u))
    (ho : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ j u))
    (hsupp : ∀ j u x, x ∉ A j → Φ j u x = x) :
    ∃ Ψ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Ψ u)) ∧
      (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ A j, Ψ u x = Φ j u x) ∧
      ∀ u x, x ∉ ⋃ j, A j → Ψ u x = x := by
  cases nonempty_fintype ι
  obtain ⟨Ψ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_family_of_pairwise_disjoint_finset A hA Φ hΦ h0 hinj ho hsupp Finset.univ
  exact ⟨Ψ, h1, h2, h3, h4, fun j => h5 j (Finset.mem_univ j),
    fun u x hx => h6 u x fun j _ hxj => hx (mem_iUnion.2 ⟨j, hxj⟩)⟩

end Skein
