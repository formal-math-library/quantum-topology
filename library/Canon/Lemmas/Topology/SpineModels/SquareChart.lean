/-
Closed neighbourhoods given by injective maps of compact sets, and square charts of surfaces.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Square charts

An injective continuous map of a compact set onto a neighbourhood is a homeomorphism onto a closed
neighbourhood.  The plane and the torus have such maps of a square at every point.
-/

noncomputable section

open Topology Set Filter

namespace SpineWitness

/-- A compact set mapped injectively onto a neighbourhood gives a closed neighbourhood homeomorphic
to it, the marked point going to the centre. -/
theorem exists_closed_nhds_homeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    {m : Set (Fin 3 → ℝ)} (hm : IsCompact m) (h0 : (0 : Fin 3 → ℝ) ∈ m) (φ : m → X)
    (hc : Continuous φ) (hinj : Function.Injective φ) {x : X} (hx : φ ⟨0, h0⟩ = x)
    (hn : range φ ∈ 𝓝 x) :
    ∃ N : Set X, N ∈ 𝓝 x ∧ IsClosed N ∧
      ∃ h : N ≃ₜ m, ∃ hxN : x ∈ N, (h ⟨x, hxN⟩ : Fin 3 → ℝ) = 0 := by
  have : CompactSpace m := isCompact_iff_compactSpace.mp hm
  have hcl : IsClosedEmbedding φ := hc.isClosedEmbedding hinj
  subst hx
  refine ⟨range φ, hn, hcl.isClosed_range, hcl.isEmbedding.toHomeomorph.symm, ⟨_, rfl⟩, ?_⟩
  have : hcl.isEmbedding.toHomeomorph.symm ⟨φ ⟨0, h0⟩, ⟨_, rfl⟩⟩ = ⟨0, h0⟩ := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  rw [this]

/-- The square in space is compact. -/
theorem isCompact_square :
    IsCompact {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  refine (isCompact_Icc (a := (-1 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (continuous_apply 2) continuous_const).inter
      ((isClosed_le (continuous_apply 0).abs continuous_const).inter
        (isClosed_le (continuous_apply 1).abs continuous_const))
  · rintro x ⟨h2, ha, hb⟩
    rw [abs_le] at ha hb
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [h2, ha, hb]

/-- Two coordinate maps of intervals give a square chart of the product. -/
theorem exists_square_nhds {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [T2Space B] (f : ℝ → A) (g : ℝ → B) (hf : Continuous f) (hg : Continuous g)
    (hfi : InjOn f (Icc (-1) 1)) (hgi : InjOn g (Icc (-1) 1))
    (hfn : f '' Icc (-1) 1 ∈ 𝓝 (f 0)) (hgn : g '' Icc (-1) 1 ∈ 𝓝 (g 0)) :
    ∃ N : Set (A × B), N ∈ 𝓝 (f 0, g 0) ∧ IsClosed N ∧
      ∃ h : N ≃ₜ {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1},
        ∃ hxN : (f 0, g 0) ∈ N, (h ⟨_, hxN⟩ : Fin 3 → ℝ) = 0 := by
  refine exists_closed_nhds_homeomorph isCompact_square ⟨rfl, by simp, by simp⟩
    (fun x => (f (x.1 0), g (x.1 1))) ?_ ?_ rfl ?_
  · exact (hf.comp ((continuous_apply 0).comp continuous_subtype_val)).prodMk
      (hg.comp ((continuous_apply 1).comp continuous_subtype_val))
  · rintro ⟨a, a2, a0, a1⟩ ⟨b, b2, b0, b1⟩ hab
    rw [Prod.mk.injEq] at hab
    have e0 := hfi (abs_le.mp a0) (abs_le.mp b0) hab.1
    have e1 := hgi (abs_le.mp a1) (abs_le.mp b1) hab.2
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact e0
    · exact e1
    · exact a2.trans b2.symm
  · refine mem_of_superset (prod_mem_nhds hfn hgn) ?_
    rintro ⟨a, b⟩ ⟨⟨s, hs, rfl⟩, t, ht, rfl⟩
    exact ⟨⟨![s, t, 0], rfl, by simpa using abs_le.mpr hs, by simpa using abs_le.mpr ht⟩, by simp⟩

/-- Every point of the plane has a square chart. -/
theorem exists_square_nhds_plane (p : ℝ × ℝ) :
    ∃ N : Set (ℝ × ℝ), N ∈ 𝓝 p ∧ IsClosed N ∧
      ∃ h : N ≃ₜ {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1},
        ∃ hxN : p ∈ N, (h ⟨p, hxN⟩ : Fin 3 → ℝ) = 0 := by
  have hn : ∀ a : ℝ, (fun s => a + s) '' Icc (-1) 1 ∈ 𝓝 (a + 0) := fun a =>
    (isOpenMap_add_left a).image_mem_nhds (Icc_mem_nhds (by norm_num) one_pos)
  have h := exists_square_nhds (fun s => p.1 + s) (fun s => p.2 + s)
    (by fun_prop) (by fun_prop) (fun a _ b _ h => by simpa using h)
    (fun a _ b _ h => by simpa using h) (hn _) (hn _)
  simp only [add_zero] at h
  exact h

/-- Every point of the torus has a square chart. -/
theorem exists_square_nhds_torus (p : Circle × Circle) :
    ∃ N : Set (Circle × Circle), N ∈ 𝓝 p ∧ IsClosed N ∧
      ∃ h : N ≃ₜ {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1},
        ∃ hxN : p ∈ N, (h ⟨p, hxN⟩ : Fin 3 → ℝ) = 0 := by
  have hc : ∀ a : ℝ, Continuous fun s => Circle.exp (a + s) := fun a => by fun_prop
  have hi : ∀ a : ℝ, InjOn (fun s => Circle.exp (a + s)) (Icc (-1) 1) := fun a s hs t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
    have hπ := Real.two_le_pi
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · simpa using hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hn : ∀ a : ℝ, (fun s => Circle.exp (a + s)) '' Icc (-1) 1 ∈ 𝓝 (Circle.exp (a + 0)) :=
    fun a => (isLocalHomeomorph_circleExp.isOpenMap.comp (isOpenMap_add_left a)).image_mem_nhds
      (Icc_mem_nhds (by norm_num) one_pos)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Circle.exp a = p.1 := ⟨_, Circle.exp_arg p.1⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, Circle.exp b = p.2 := ⟨_, Circle.exp_arg p.2⟩
  have h := exists_square_nhds (fun s => Circle.exp (a + s)) (fun s => Circle.exp (b + s))
    (hc a) (hc b) (hi a) (hi b) (hn a) (hn b)
  simp only [add_zero, ha, hb] at h
  exact h

end SpineWitness

end
