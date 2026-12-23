/-
Lists of tetrahedra on arbitrary labels.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StairCells
import Canon.Lemmas.LowDimensionalTopology.Tower.TetrahedronList
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents

/-!
# Lists of tetrahedra on arbitrary labels

Sets of four labels of any finite type become a list of tetrahedra by numbering the labels that
occur from one; weights go over linearly, and back linearly on the space.

## Main results

* `LowDimensionalTopology.Tower.Bundle.image_pushWeights`, `weightsOn_eq_closedFace`, `exists_labelList`.
-/

open Set Function Manifold3 AbstractSimplicialComplex NormalSurfaces.Conjugacy
open NormalSurfaces.Haken (memberFace)

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

theorem weightsOn_eq_closedFace {ι : Type*} [Fintype ι] (s : Finset ι) :
    weightsOn s = closedFace s := by
  ext x
  simp [weightsOn, closedFace, stdSimplex, and_assoc]

/-- A label lies in the face of a simplex exactly when it occurs in it. -/
theorem mem_memberFace {d : ℕ × List (List ℕ)} {m : List ℕ} {i : Fin (d.1 + 1)} :
    i ∈ memberFace d m ↔ (i : ℕ) ∈ m := by
  simp [memberFace]

theorem mem_tetrahedraSpace_iff {d : ℕ × List (List ℕ)} {x : Fin (d.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace d ↔ ∃ m ∈ d.2, x ∈ weightsOn (memberFace d m) := by
  simp [weightsOn_eq_closedFace, NormalSurfaces.Haken.mem_tetrahedraSpace_iff]

theorem isCompact_weightsOn {ι : Type*} [Fintype ι] (s : Finset ι) :
    IsCompact (weightsOn s : Set (ι → ℝ)) := by
  rw [weightsOn_eq_closedFace]
  refine (isCompact_stdSimplex ℝ ι).of_isClosed_subset ?_ fun x hx => hx.1
  rw [closedFace, ofPred_and]
  refine (isClosed_stdSimplex ℝ ι).inter ?_
  simp only [ofPred_forall]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

variable {N N' : Type*} [Fintype N] [Fintype N'] [DecidableEq N'] {ρ : N → N'}

/-- Weights on a set go to weights on its image, exactly. -/
theorem image_pushWeights {s : Finset N} (hρ : InjOn ρ s) :
    pushWeights ρ '' weightsOn s = weightsOn (s.image ρ) := by
  classical
  have hval : ∀ x : N → ℝ, (∀ i ∉ s, x i = 0) → ∀ j, pushWeights ρ x j =
      ∑ i ∈ s, if ρ i = j then x i else 0 := fun x hx j => by
    rw [pushWeights_apply, Finset.sum_apply,
      ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hx i hi]]
    simp only [Pi.single_apply, eq_comm (a := j)]
  have hat : ∀ x : N → ℝ, (∀ i ∉ s, x i = 0) → ∀ i ∈ s, pushWeights ρ x (ρ i) = x i :=
    fun x hx i hi => by
      rw [hval x hx, Finset.sum_eq_single i
        (fun j hj hji => if_neg fun e => hji (hρ hj hi e)) (absurd hi), if_pos rfl]
  refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨fun j => ?_, ?_, fun j hj => ?_⟩)
    fun u hu => ?_
  · rw [hval x hx.2.2]
    exact Finset.sum_nonneg fun i _ => ite_nonneg (hx.1 i) le_rfl
  · simp only [hval x hx.2.2]
    rw [Finset.sum_comm, ← hx.2.1,
      ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2.2 i hi]
    exact Finset.sum_congr rfl fun i _ => by simp
  · rw [hval x hx.2.2]
    exact Finset.sum_eq_zero fun i hi => if_neg fun g =>
      hj (Finset.mem_image.2 ⟨i, hi, g⟩)
  · let x : N → ℝ := fun i => if i ∈ s then u (ρ i) else 0
    have hx0 : ∀ i ∉ s, x i = 0 := fun i hi => if_neg hi
    refine ⟨x, ⟨fun i => ite_nonneg (hu.1 _) le_rfl, ?_, hx0⟩, funext fun j => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx0 i hi, ← hu.2.1,
        ← Finset.sum_subset (Finset.subset_univ (s.image ρ)) fun j _ hj => hu.2.2 j hj,
        Finset.sum_image hρ]
      exact Finset.sum_congr rfl fun i hi => if_pos hi
    by_cases hj : j ∈ s.image ρ
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      rw [hat x hx0 i hi]
      exact if_pos hi
    · rw [hu.2.2 j hj, hval x hx0]
      exact Finset.sum_eq_zero fun i hi => if_neg fun g => hj (Finset.mem_image.2 ⟨i, hi, g⟩)

omit [Fintype N'] in
/-- Weights on the range of a map come from their values along it. -/
theorem pushWeights_comp_self (hρ : Injective ρ) {u : N' → ℝ}
    (hu : ∀ j, u j ≠ 0 → j ∈ range ρ) : pushWeights ρ (u ∘ ρ) = u := by
  funext j
  rw [pushWeights_apply, Finset.sum_apply]
  by_cases hj : j ∈ range ρ
  · obtain ⟨i, rfl⟩ := hj
    rw [Finset.sum_eq_single i (fun a _ ha => Pi.single_eq_of_ne (hρ.ne ha).symm _) (by simp),
      Pi.single_eq_same, comp_apply]
  · rw [Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne (fun e => hj ⟨a, e.symm⟩) _]
    exact (by_contra fun h => hj (hu j (Ne.symm h)))

open scoped Classical in
/-- **Sets of four labels as a list of tetrahedra.** -/
theorem exists_labelList (T : Finset (Finset N)) (h4 : ∀ s ∈ T, s.card = 4) :
    ∃ (d : ℕ × List (List ℕ)) (e : N → Fin (d.1 + 1))
      (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] (N → ℝ)),
      IsTetrahedronList d ∧ d.1 ≤ 4 * T.card ∧ d.2.length = T.card ∧
      BijOn (pushWeights e) (trianglesSpace ↑T) (tetrahedraSpace d) ∧
      (∀ x ∈ trianglesSpace (↑T : Set (Finset N)), R (pushWeights e x) = x) ∧
      ∀ t ∈ T, ∀ f ⊆ t, (∃ m ∈ d.2, ∀ v ∈ f.image e, (v : ℕ) ∈ m) ∧
        pushWeights e '' weightsOn f = closedFace (f.image e) := by
  obtain ⟨d, P, at', lab, hlist, hcard, hlen, hmem, hinj, hlab, hvert⟩ :=
    exists_numbering (T.image fun s => s.image fun i => (Pi.single i 1 : N → ℝ)) fun s hs => by
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
      rw [Finset.card_image_of_injective _ fun a b h => ?_, h4 s hs']
      by_contra g
      simpa [g] using congrFun h a
  have hvinj : Injective fun i : N => (Pi.single i 1 : N → ℝ) := fun a b h => by
    by_contra g
    simpa [g] using congrFun h a
  rw [Finset.card_image_of_injective _ (Finset.image_injective hvinj)] at hcard hlen
  let e : N → Fin (d.1 + 1) := fun i => at' (Pi.single i 1)
  have hel : ∀ t ∈ T, InjOn e (t : Set N) ∧ ∃ m ∈ d.2, memberFace d m = t.image e := by
    intro t ht
    have hs := Finset.mem_image_of_mem (fun s => s.image fun i => (Pi.single i 1 : N → ℝ)) ht
    refine ⟨fun a ha b hb h => hvinj (hinj _ hs (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image_of_mem _ hb) h), _, (hmem _).2 ⟨_, hs, rfl⟩, Finset.ext fun v => ?_⟩
    rw [mem_memberFace, hlab _ hs v, Finset.image_image]
    rfl
  have hspace : tetrahedraSpace d = ⋃ t ∈ T, weightsOn (t.image e) := by
    ext y
    simp only [mem_tetrahedraSpace_iff, mem_iUnion]
    constructor
    · rintro ⟨m, hm, hy⟩
      obtain ⟨s, hs, rfl⟩ := (hmem m).1 hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨-, m', -, hm'⟩ := hel t ht
      refine ⟨t, ht, ?_⟩
      convert hy using 2
      ext v
      rw [mem_memberFace, hlab _ hs v, Finset.image_image]
      rfl
    · rintro ⟨t, ht, hy⟩
      obtain ⟨-, m, hm, hm'⟩ := hel t ht
      exact ⟨m, hm, hm' ▸ hy⟩
  have hback : ∀ t ∈ T, ∀ x ∈ weightsOn t, P (pushWeights e x) = x := fun t ht x hx => by
    rw [pushWeights_apply, map_sum]
    conv_rhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ t
    · rw [show Pi.single (e i) (x i) = x i • Pi.single (e i) (1 : ℝ) by simp [← Pi.single_smul],
        map_smul, hvert _ (Finset.mem_image_of_mem _ ht) _ (Finset.mem_image_of_mem _ hi)]
      simp [← Pi.single_smul]
    · simp [hx.2.2 i hi]
  refine ⟨d, e, P, hlist, hcard, hlen, ⟨?_, ?_, ?_⟩, ?_, fun t ht f hf => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    rw [hspace]
    exact mem_iUnion₂.2 ⟨t, ht, image_pushWeights (hel t ht).1 ▸ mem_image_of_mem _ hxt⟩
  · intro x hx y hy h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
    rw [← hback t ht x hxt, ← hback u hu y hyu, h]
  · intro y hy
    rw [hspace] at hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    rw [← image_pushWeights (hel t ht).1] at hyt
    exact image_mono (subset_biUnion_of_mem (u := fun s : Finset N => weightsOn s) ht) hyt
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    exact hback t ht x hxt
  · obtain ⟨-, m, hm, hm'⟩ := hel t ht
    exact ⟨m, hm, fun v hv => mem_memberFace.1 (hm' ▸ Finset.image_subset_image hf hv)⟩
  · rw [image_pushWeights ((hel t ht).1.mono hf), weightsOn_eq_closedFace]

end LowDimensionalTopology.Tower.Bundle
