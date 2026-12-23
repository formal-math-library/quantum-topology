/-
The complex of the matrix of the generators with an action.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MatrixSquare
import Canon.Lemmas.MonopoleFloer.Levels.Window

/-!
# The complex of the matrix of the generators

If every part of a matrix on generators with an action belongs to a complex, with the same degrees,
then the matrix is the differential of a complex, and the map that takes the generators to their
counterparts identifies the parts of bounded action.

## Main results

* `MonopoleFloer.LevelComplex.IsCounterpart.exists_isCorrespondence`
-/

open Finsupp

namespace MonopoleFloer.LevelComplex.IsCounterpart

variable {N : ℕ} {R : Type*} [CommRing R] [Fact (∀ u : Rˣ, u * u = 1)] {G : Type} {A : G → ℝ}
  {n : G → G → R} {d : G → ZMod N}

/-- **The complex of the matrix** and its correspondences. -/
theorem exists_isCorrespondence (hA : ∀ b, {m | A m ≤ b}.Finite)
    (hn : ∀ p m, n p m ≠ 0 → A m < A p)
    (h : ∀ b : ℝ, ∃ a ≥ b, ∃ S η, ∃ K : LevelComplex N R, ∃ w ε, IsCounterpart A n d S a η K w ε) :
    ∃ C : LevelComplex N R, Nonempty (matrixHomology n ≃ₗ[R] C.totalHomology) ∧
      (∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b) ∧
      ∀ S a η (K : LevelComplex N R) w ε, η ≤ 1 → IsCounterpart A n d S a η K w ε →
        ∃ J, IsCorrespondence C K.withoutAction S a J := by
  have hd {p m : G} (hpm : n p m ≠ 0) : d m = d p - 1 := by
    obtain ⟨a, ha, S, η, K, w, ε, h⟩ := h (A p)
    exact h.degree_eq_sub_one ha ((hn p m hpm).le.trans ha) hpm
  have hne {p m : G} (h : m ∈ (matrixEndomorphism n (single p 1)).support) : n p m ≠ 0 := by
    rwa [mem_support_iff, matrixEndomorphism_single_apply (finite_support hA hn p)] at h
  let C : LevelComplex N R :=
    { Generator := G
      degree := d
      level := fun m _ => A m
      differential := matrixEndomorphism n
      action := 0
      differential_mem := fun p m hm => hd (hne hm)
      action_mem := fun _ => zero_mem _
      differential_differential := LinearMap.congr_fun (matrixEndomorphism_comp_self hA hn fun b =>
        (h b).imp fun a ha => ⟨ha.1, d, ha.2⟩)
      action_differential := fun _ => (map_zero _).symm }
  refine ⟨C, ⟨.refl R _⟩, fun k b x hx => ?_, fun S a η K w ε hη h => ⟨counterpartMap w ε, ?_⟩⟩
  · have h1 : C.chainsBelow k b ≤ (C.chainsBelow (k - 1) b).comap C.differential := by
      rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩ m hm
      refine ⟨?_, (hn p m (hne hm)).le.trans hp'⟩
      rw [Int.cast_sub, Int.cast_one, ← hp]
      exact hd (hne hm)
    exact h1 hx
  · have hC {k : ℤ} {b : ℝ} (hb : b ≤ a) : C.chainsBelow k b ≤ supported R R {m | A m ≤ a} :=
      supported_mono fun m hm => hm.2.trans hb
    exact
      { mem_chainsBelow {k} hk b hb x hx y hy := by
          obtain ⟨m, hm, rfl⟩ := counterpartMap_mem hx hy
          have h1 := hm.2.trans hb
          have h2 := le_of_abs_le (h.abs_level_sub_le h1 hk hm.1)
          exact ⟨(h.degree_eq h1).trans hm.1, by
            change K.level (w m) k ≤ b + 1
            have h3 : A m ≤ b := hm.2
            linarith⟩
        map_differential _ _ x hx := h.counterpartMap_matrixEndomorphism hA hn (hC le_rfl hx)
        map_action _ _ _ x _ _ := ⟨0, zero_mem _, by
          change counterpartMap w ε 0 - 0 = K.differential 0
          rw [map_zero, map_zero, sub_zero]⟩
        injOn _ := h.injOn_counterpartMap.mono (hC le_rfl)
        exists_eq {k} hk b hb y hy := by
          have h1 : K.chainsBelow k b ≤ (C.chainsBelow k (b + 1)).map (counterpartMap w ε) := by
            rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
            rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
            obtain ⟨m, hm, rfl, h2⟩ := h.exists_abs_le hk hx (by linarith)
            refine ⟨single m (ε m), single_mem_supported R _
              ⟨(h.degree_eq hm).symm.trans hx, ?_⟩, ?_⟩
            · change A m ≤ b + 1
              linarith [(abs_le.1 h2).1]
            · rw [counterpartMap_single, sign_mul_self]
          exact h1 hy }

end MonopoleFloer.LevelComplex.IsCounterpart
