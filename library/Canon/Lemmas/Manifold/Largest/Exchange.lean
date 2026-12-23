/-
Values of families of functions that are joined by deformations and exchanges.
-/
import Canon.Lemmas.Manifold.Largest.Deformation
import Canon.Lemmas.Manifold.Largest.Transport

/-!
# Joined families

Smooth families of functions that are joined by deformations and exchanges, also through families
which are not smooth, are joined by smooth ones: a relation between smooth families that
deformations and exchanges keep holds between all joined ones.

## Main results

* `Manifold.AreJoined.isSmoothable_iff`
* `Manifold.AreJoined.rel_of_smooth`
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : ℕ} {F F' : M → Fin N → ℝ} {U : Set M}

/-- Renaming the functions and adding zeros, which are never the largest, keeps a family
smoothable. -/
theorem IsSmoothable.extend_zero (hF : IsSmoothable I U F) (hpos : ∀ x, ∃ i, 0 < F x i) {N' : ℕ}
    {e : Fin N → Fin N'} (he : Function.Injective e) :
    IsSmoothable I U fun x => Function.extend e (F x) 0 := by
  let A : (Fin N → ℝ) →L[ℝ] Fin N' → ℝ :=
    ContinuousLinearMap.pi (Function.extend e (fun i => ContinuousLinearMap.proj i) 0)
  have hA (v : Fin N → ℝ) : A v = Function.extend e v 0 := by
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [A, he.extend_apply]
    · simp [A, Function.extend_apply' _ _ _ hj]
  obtain ⟨K, hKU, hK, hs⟩ := hF.contMDiffAt
  simp only [← hA]
  refine ⟨A.continuous.comp hF.continuous, ⟨K, hKU, hK, fun x hx =>
    A.contMDiff.contMDiffAt.comp x (hs x hx)⟩, fun x hx =>
    A.lipschitz.isLipschitzAt_comp (hF.isLipschitzAt x hx), fun x hx c hc hc0 hm => ?_⟩
  have hk (j : Fin N') (hj : j ∉ range e) : c j = 0 := by
    by_contra hcj
    obtain ⟨i, hi⟩ := hpos x
    have := hm _ hcj (e i)
    rw [hA, he.extend_apply, Function.extend_apply' _ _ _ hj] at this
    exact absurd hi (not_lt.2 this)
  have hsum (b : Fin N' → ℝ) : ∑ i, c (e i) * b (e i) = ∑ j, c j * b j :=
    Finset.sum_of_injOn e he.injOn (by simp) (fun j _ hj => by simp [hk j (by simpa using hj)])
      fun _ _ => rfl
  obtain ⟨u, hu⟩ := hF.isIndependentAt x hx (fun i => c (e i))
    (fun h => hc (funext fun j => by
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun h i
      · exact hk j hj))
    (by simpa using (hsum 1).trans (by simpa using hc0)) fun i hi j => by
      simpa [hA, he.extend_apply] using hm _ hi (e j)
  exact ⟨u, by simpa [hA, he.extend_apply, ← hsum] using hu⟩

/-- An exchange keeps a family smoothable. -/
theorem IsExchange.isSmoothable_iff (hUI : U ⊆ I.interior M) (h : IsExchange I U F F') :
    IsSmoothable I U F ↔ IsSmoothable I U F' := by
  obtain ⟨x, g, Q, c, a, χ, s₀, h⟩ := h
  have key {F F' : M → Fin N → ℝ} (b : Fin N → ℝ) (hF : IsSmoothable I U F)
      (hF' : F' = fun y => F y + χ y • b) (hi : ∀ y ∈ tsupport χ, IsIndependentAt I F' y) :
      IsSmoothable I U F' := by
    obtain ⟨K, hKU, hK, hs⟩ := hF.contMDiffAt
    have hχ : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ fun y => χ y • b := h.contMDiff.smul contMDiff_const
    refine ⟨hF' ▸ hF.continuous.add hχ.continuous, ⟨K, hKU, hK, fun y hy =>
      hF' ▸ (hs y hy).add (hχ y)⟩, fun y hy => hF' ▸ (hF.isLipschitzAt y hy).add
        (((hχ y).of_le (by simp)).isLipschitzAt (hUI hy)), fun y hy => ?_⟩
    by_cases hyχ : y ∈ tsupport χ
    · exact hi y hyχ
    · refine (hF.isIndependentAt y hy).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hyχ] with z hz
      simp [hF', image_eq_zero_of_notMem_tsupport hz]
  refine ⟨fun hF => key c hF h.eq_add fun y hy => ?_, fun hF' => key (-c) hF' ?_ fun y hy => ?_⟩
  · simpa [h.eq_add] using h.isIndependentAt y hy 1 ⟨zero_le_one, le_rfl⟩ (Or.inr h.mem_Ioo.2.ne')
  · funext y
    simp [h.eq_add]
  · simpa using h.isIndependentAt y hy 0 ⟨le_rfl, zero_le_one⟩ (Or.inr h.mem_Ioo.1.ne)

theorem AreJoined.isSmoothable_iff [T2Space M] (hUI : U ⊆ I.interior M) (h : AreJoined I U F F') :
    IsSmoothable I U F ↔ IsSmoothable I U F' := by
  induction h with
  | rel F F' h => exact h.elim (fun h => isSmoothable_iff_of_eqvGen (.rel _ _ h)) fun h =>
      h.isSmoothable_iff hUI
  | refl F => exact Iff.rfl
  | symm F F' _ ih => exact ih.symm
  | trans F F' F'' _ _ ih ih' => exact ih.trans ih'

/-- **Joined families**: a relation between smooth families that is kept by deformations and by
exchanges, up to smoothing, holds between all joined ones. -/
theorem AreJoined.rel_of_smooth [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    {R : (M → Fin N → ℝ) → (M → Fin N → ℝ) → Prop} (hsymm : ∀ l l', R l l' → R l' l)
    (htrans : ∀ l l' l'', R l l' → R l' l'' → R l l'')
    (hR : ∀ l l', ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l → ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' →
      IsSmoothable I U l → Relation.EqvGen (IsDeformation I U) l l' → R l l')
    (hX : ∀ F F', IsSmoothable I U F → IsExchange I U F F' → ∃ l l',
      ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l ∧ ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' ∧
      Relation.EqvGen (IsDeformation I U) F l ∧ Relation.EqvGen (IsDeformation I U) F' l' ∧ R l l')
    (hF : IsSmoothable I U F) (hFs : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F)
    (hFs' : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F') (h : AreJoined I U F F') : R F F' := by
  suffices key : ∀ F F' : M → Fin N → ℝ, AreJoined I U F F' → IsSmoothable I U F →
      ∀ l l', ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l → ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' →
        Relation.EqvGen (IsDeformation I U) F l → Relation.EqvGen (IsDeformation I U) F' l' →
          R l l' from key F F' h hF F F' hFs hFs' (.refl F) (.refl F')
  intro F F' h
  induction h with
  | rel F F' h =>
    intro hF l l' hl hl' hFl hFl'
    have hll := (isSmoothable_iff_of_eqvGen hFl).1 hF
    rcases h with h | h
    · exact hR l l' hl hl' hll (.trans _ _ _ hFl.symm (.trans _ _ _ (.rel _ _ h) hFl'))
    · obtain ⟨k, k', hk, hk', hFk, hFk', hkk⟩ := hX F F' hF h
      exact htrans _ _ _ (hR l k hl hk hll (.trans _ _ _ hFl.symm hFk)) (htrans _ _ _ hkk
        (hR k' l' hk' hl' ((isSmoothable_iff_of_eqvGen hFk').1 ((h.isSmoothable_iff hUI).1 hF))
          (.trans _ _ _ hFk'.symm hFl')))
  | refl F =>
    exact fun hF l l' hl hl' hFl hFl' => hR l l' hl hl' ((isSmoothable_iff_of_eqvGen hFl).1 hF)
      (.trans _ _ _ hFl.symm hFl')
  | symm F F' h ih =>
    exact fun hF l l' hl hl' hFl hFl' => hsymm _ _
      (ih ((AreJoined.isSmoothable_iff hUI h).2 hF) l' l hl' hl hFl' hFl)
  | trans F F' F'' h _ ih ih' =>
    intro hF l l'' hl hl'' hFl hFl''
    have hF' := (AreJoined.isSmoothable_iff hUI h).1 hF
    obtain ⟨l', hl', hFl'⟩ := hF'.exists_isDeformation hU hUI
    exact htrans _ _ _ (ih hF l l' hl hl' hFl (.rel _ _ hFl'))
      (ih' hF' l' l'' hl' hl'' (.rel _ _ hFl') hFl'')

end Manifold
