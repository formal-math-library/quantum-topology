import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth approximation relative to some faces of an extended simplex

A continuous map on an extended simplex which is smooth on some of the hyperplanes of the faces is
approximated uniformly by smooth maps equal to it on these hyperplanes. A smooth map with the same
values on the hyperplanes is found first: next to each vertex by correcting along the projections
onto the other hyperplanes one after another, and then by adding these up with the barycentric
coordinates as weights, of which the one of a vertex vanishes on the opposite hyperplane.

## Main results

* `TangleGeneral.exists_isSmooth_eq_on_faces`: the extension from the hyperplanes.
* `TangleGeneral.exists_isSmooth_near_of_pos`, `TangleGeneral.exists_isSmooth_near`: the
  approximation relative to them.
-/

open Function
open scoped ContDiff

namespace TangleGeneral

open HigherBord HigherBord.ExtSimplex

variable {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite sum of smooth maps on an extended simplex is smooth. -/
theorem isSmooth_finset_sum {ι : Type*} (t : Finset ι) {g : ι → ExtSimplex l → E}
    (h : ∀ v ∈ t, IsSmooth (g v)) : IsSmooth fun s => ∑ v ∈ t, g v s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSmooth_const (l := l) (0 : E)
  | insert v t hv ih =>
    simp only [Finset.sum_insert hv]
    exact (h v (Finset.mem_insert_self v t)).add
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {F : Finset (Fin (l + 1))} {g : ExtSimplex l → E}

/-- A map smooth on some hyperplanes of faces extends smoothly from them when none is opposite to
a given vertex. -/
theorem exists_isSmooth_eq_on_faces_of_notMem (v : Fin (l + 1)) (hv : v ∉ F)
    (hF : ∀ i ∈ F, ∃ h, IsSmooth h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = g s) :
    ∃ G : ExtSimplex l → E, IsSmooth G ∧ ∀ i ∈ F, ∀ s, s.1 i = 0 → G s = g s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, isSmooth_const (0 : E), by simp⟩
  | insert i F hi ih =>
    obtain ⟨G, hG, hG'⟩ := ih (fun h => hv (Finset.mem_insert_of_mem h))
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨h, hh, hh'⟩ := hF i (Finset.mem_insert_self i F)
    have hvi : v ≠ i := fun e => hv (e ▸ Finset.mem_insert_self i F)
    let f : Fin (l + 1) → Fin (l + 1) := Function.update id i v
    have hfi : ∀ k, f k ≠ i := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp [f, hvi]
      · simp [f, hk]
    refine ⟨fun s => G s + (h (map f s) - G (map f s)), hG.add ((hh.comp_map f).sub
      (hG.comp_map f)), fun j hj s hs => ?_⟩
    show G s + (h (map f s) - G (map f s)) = g s
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have e : map f s = s := HigherBord.ExtSimplex.ext (pushforward_eq_self fun k hk => by
        have : k ≠ j := fun e => hk (e ▸ hs)
        simp [f, this])
      rw [e, hh' s hs]
      abel
    · have hjv : j ≠ v := fun e => hv (e ▸ Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have h0 : (map f s).1 j = 0 := by
        rw [map_val, pushforward_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := (Finset.mem_filter.1 hk).2
        rcases eq_or_ne k i with rfl | hki
        · exact absurd (by simpa [f] using hk') (Ne.symm hjv)
        · rw [show k = j by simpa [f, hki] using hk']; exact hs
      rw [hh' _ (pushforward_apply_of_forall_ne s.1 hfi), hG' j hj _ h0, hG' j hj s hs]
      abel

/-- **A map smooth on some hyperplanes of faces extends smoothly from them.** -/
theorem exists_isSmooth_eq_on_faces
    (hF : ∀ i ∈ F, ∃ h, IsSmooth h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = g s) :
    ∃ G : ExtSimplex l → E, IsSmooth G ∧ ∀ i ∈ F, ∀ s, s.1 i = 0 → G s = g s := by
  classical
  choose G hG hG' using fun v : Fin (l + 1) => exists_isSmooth_eq_on_faces_of_notMem v
    (Finset.notMem_erase v F) fun i hi => hF i (Finset.mem_of_mem_erase hi)
  refine ⟨fun s => ∑ v, s.1 v • G v s,
    isSmooth_finset_sum _ fun v _ => (isSmooth_coord v).smul (hG v), fun i hi s hs => ?_⟩
  have e : ∀ v, s.1 v • G v s = s.1 v • g s := fun v => by
    rcases eq_or_ne i v with rfl | h
    · simp [hs]
    · rw [hG' v i (Finset.mem_erase.2 ⟨h, hi⟩) s hs]
  simp only [e, ← Finset.sum_smul, s.2, one_smul]

/-- **Smooth approximation relative to faces**: a continuous map smooth on some hyperplanes of
faces is nearer than any continuous positive bound to a smooth one equal to it on them. -/
theorem exists_isSmooth_near_of_pos (hg : Continuous g)
    (hF : ∀ i ∈ F, ∃ h, IsSmooth h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = g s)
    {ε : ExtSimplex l → ℝ} (hεc : Continuous ε) (hε : ∀ s, 0 < ε s) :
    ∃ G : ExtSimplex l → E, IsSmooth G ∧ (∀ s, ‖G s - g s‖ < ε s) ∧
      ∀ i ∈ F, ∀ s, s.1 i = 0 → G s = g s := by
  obtain ⟨G₀, hG₀, hG₀'⟩ := exists_isSmooth_eq_on_faces hF
  obtain ⟨G₁, hG₁, hG₁'⟩ := id hG₀
  let c : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ :=
    fun x => x + (1 - ∑ j, x j) • (Pi.single 0 1)
  have hc : ∀ x, ∑ j, c x j = 1 := fun x => by
    simp [c, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : ∀ s : ExtSimplex l, c s.1 = s.1 := fun s => by simp [c, s.2]
  let p : (Fin (l + 1) → ℝ) → ExtSimplex l := fun x => ⟨c x, hc x⟩
  have hp : Continuous p := Continuous.subtype_mk (by fun_prop) _
  have hps : ∀ s : ExtSimplex l, p s.1 = s := fun s => HigherBord.ExtSimplex.ext (hcs s)
  have hG₁c : Continuous fun x => G₁ (c x) := hG₁.continuous.comp (by fun_prop)
  obtain ⟨D, hD, hD', hDs⟩ := ((hg.comp hp).sub hG₁c).exists_contDiff_approx
    (⊤ : ℕ∞) (hεc.comp hp) (fun _ => hε _)
  refine ⟨fun s => G₁ s.1 + D s.1, ⟨fun x => G₁ x + D x, hG₁.add hD, fun s => rfl⟩, fun s => ?_,
    fun i hi s hs => ?_⟩
  · have h := hD' s.1
    simp only [Pi.sub_apply, comp_apply, hps, hcs, dist_eq_norm] at h
    rwa [show G₁ s.1 + D s.1 - g s = D s.1 - (g s - G₁ s.1) by abel]
  · have h0 : D s.1 = 0 := by
      by_contra h0
      refine hDs h0 ?_
      simp only [Pi.sub_apply, comp_apply, hps, hcs, sub_eq_zero]
      rw [hG₁' s, hG₀' i hi s hs]
    show G₁ s.1 + D s.1 = g s
    rw [h0, add_zero, hG₁' s, hG₀' i hi s hs]

/-- A continuous map smooth on some hyperplanes of faces is uniformly near a smooth one equal to
it on them. -/
theorem exists_isSmooth_near (hg : Continuous g)
    (hF : ∀ i ∈ F, ∃ h, IsSmooth h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = g s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : ExtSimplex l → E, IsSmooth G ∧ (∀ s, ‖G s - g s‖ < ε) ∧
      ∀ i ∈ F, ∀ s, s.1 i = 0 → G s = g s :=
  exists_isSmooth_near_of_pos hg hF continuous_const fun _ => hε

end TangleGeneral
