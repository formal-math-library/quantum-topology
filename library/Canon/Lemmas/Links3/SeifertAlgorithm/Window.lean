/-
The strands of a link over a window about a crossing of its diagram.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.StandardForms.AlexanderBreadth

/-!
# The link over a window

A window about a crossing of a plane diagram is a closed topological square which the diagram meets
in its diagonals.  If it contains no other crossing, a link that projects to the diagram lies over
the window in two arcs, its strands.

## Main statements

* `Published3.Window.carrier_inter`: the part of the link over the window.
-/

namespace Published3.Window

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)

/-- The point at any height over `q` projects to `q`. -/
theorem vertProj_lift (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : vertProj (lift q z) = q := by
  ext i
  fin_cases i <;> rfl

/-- A point of `ℝ³` is the point at its own height over its projection. -/
theorem lift_vertProj (p : EuclideanSpace ℝ (Fin 3)) : lift (vertProj p) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- A point over the plane is determined by its projection and its height. -/
theorem lift_inj {q q' : EuclideanSpace ℝ (Fin 2)} {z z' : ℝ} :
    lift q z = lift q' z' ↔ q = q' ∧ z = z' :=
  ⟨fun h => ⟨by rw [← vertProj_lift q z, h, vertProj_lift], congrFun (congrArg WithLp.ofLp h) 2⟩,
    fun h => by rw [h.1, h.2]⟩

/-- A map into `ℝ³` is continuous if its projection and its height are. -/
theorem continuousOn_lift {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin 2)}
    {g : X → ℝ} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => lift (f p) (g p)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  have h : ∀ i, ContinuousOn (fun p => f p i) s := fun i =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hf
  fin_cases i
  exacts [h 0, h 1, hg]

variable {n : ℕ} {P : PlaneDiagram n} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
  {σ τ : ℝ → ℝ}

/-- The two diagonals of a window belong to different points of the circles at the crossing. -/
theorem not_sameParam (hi : InjOn φ square) (hσ : StrictMonoOn σ (Icc (-1) 1))
    (hτ : StrictMonoOn τ (Icc (-1) 1)) (cσ : ContinuousOn σ (Icc (-1) 1))
    (cτ : ContinuousOn τ (Icc (-1) 1))
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, P i (σ y) = φ (y, y) ∧ P j (τ y) = φ (-y, y)) :
    ¬ SameParam i j (σ 0) (τ 0) := by
  rintro ⟨rfl, k, hk⟩
  have h01 : (0 : ℝ) < 1 := one_pos
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hs : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
  have s01 := hσ m0 m1 h01
  have t01 := hτ m0 m1 h01
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc h01.le (cσ.mono hs)
    (show min (σ 1) (τ 1 + k * (2 * Real.pi)) ∈ _ from
      ⟨le_min s01.le (by linarith), min_le_left _ _⟩)
  obtain ⟨z, hz, e'⟩ := intermediate_value_Icc h01.le (cτ.mono hs)
    (show min (σ 1) (τ 1 + k * (2 * Real.pi)) - k * (2 * Real.pi) ∈ _ from
      ⟨le_sub_iff_add_le.2 (le_min (by linarith) (by linarith)),
        sub_le_iff_le_add.2 (min_le_right _ _)⟩)
  have h1 : P i (σ y) = P i (τ z) := by
    rw [e, e', ← zsmul_eq_mul, (P.periodic i).sub_zsmul_eq]
  rw [(h y (hs hy)).1, (h z (hs hz)).2] at h1
  have hz' : -z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hi ⟨hs hy, hs hy⟩ ⟨hz', hs hz⟩ h1)
  simp only at h2 h3
  rw [show y = 0 by linarith] at e
  rcases min_choice (σ 1) (τ 1 + k * (2 * Real.pi)) with h | h <;> rw [h] at e <;> linarith

/-- **The link over a window** without a second crossing consists of two arcs over its diagonals. -/
theorem carrier_inter
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsProjectionOf L) (hi : InjOn φ square) (hne : ¬ SameParam i j (σ 0) (τ 0))
    (hx : ∀ q ∈ P.crossings, q ∈ φ '' square → q = φ (0, 0))
    (hd : (⋃ i, range (P i)) ∩ φ '' square = φ '' {p ∈ square | |p.1| = |p.2|})
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, P i (σ y) = φ (y, y) ∧ P j (τ y) = φ (-y, y)) :
    L.carrier ∩ vertProj ⁻¹' (φ '' square) =
      (fun y => lift (φ (y, y)) (L i (σ y) 2)) '' Icc (-1) 1 ∪
        (fun y => lift (φ (-y, y)) (L j (τ y) 2)) '' Icc (-1) 1 := by
  have e1 : ∀ y ∈ Icc (-1 : ℝ) 1, lift (φ (y, y)) (L i (σ y) 2) = L i (σ y) := fun y hy => by
    rw [← (h y hy).1, hP.1, lift_vertProj]
  have e2 : ∀ y ∈ Icc (-1 : ℝ) 1, lift (φ (-y, y)) (L j (τ y) 2) = L j (τ y) := fun y hy => by
    rw [← (h y hy).2, hP.1, lift_vertProj]
  have heq : ∀ {k l : Fin n} {s t : ℝ}, SameParam k l s t → L k s = L l t := by
    rintro k _ s t ⟨rfl, m, hm⟩
    rw [show s = t + m • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith]
    exact (L.periodic k).zsmul m t
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have neg : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → -y ∈ Icc (-1 : ℝ) 1 := fun h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have key : ∀ {k l : Fin n} {t s y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → P k t = P l s →
      P l s = φ (y, y) ∨ P l s = φ (-y, y) → SameParam k l t s ∨ y = 0 := by
    intro k l t s y hy e hl
    by_cases hs : SameParam k l t s
    · exact Or.inl hs
    · have hc : P l s ∈ P.crossings := ⟨k, l, t, s, e, rfl, hs⟩
      rcases hl with hl | hl
      · exact Or.inr (congrArg Prod.snd (hi ⟨hy, hy⟩ ⟨m0, m0⟩
          (hl.symm.trans (hx _ hc ⟨_, ⟨hy, hy⟩, hl.symm⟩))))
      · exact Or.inr (congrArg Prod.snd (hi ⟨neg hy, hy⟩ ⟨m0, m0⟩
          (hl.symm.trans (hx _ hc ⟨_, ⟨neg hy, hy⟩, hl.symm⟩))))
  have at0 : P i (σ 0) = P j (τ 0) := by rw [(h 0 m0).1, (h 0 m0).2, neg_zero]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro p ⟨hp, hw⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    rw [mem_preimage, ← hP.1] at hw
    obtain ⟨q, ⟨hq, hq'⟩, e⟩ := hd.subset ⟨mem_iUnion.2 ⟨k, t, rfl⟩, hw⟩
    have fin : SameParam k i t (σ q.2) ∨ SameParam k j t (τ q.2) := by
      rcases abs_eq_abs.1 hq' with h1 | h1
      · have e' : φ q = P i (σ q.2) := by
          rw [(h _ hq.2).1]; exact congrArg φ (Prod.ext h1 rfl)
        rcases key hq.2 (e.symm.trans e') (Or.inl (h _ hq.2).1) with h2 | h2
        · exact Or.inl h2
        · rw [h2] at e' ⊢
          by_contra! hcon
          rcases P.no_triple (e.symm.trans e') at0 with h3 | h3 | h3
          exacts [hcon.1 h3, hne h3, hcon.2 h3]
      · have e' : φ q = P j (τ q.2) := by
          rw [(h _ hq.2).2]; exact congrArg φ (Prod.ext h1 rfl)
        rcases key hq.2 (e.symm.trans e') (Or.inr (h _ hq.2).2) with h2 | h2
        · exact Or.inr h2
        · rw [h2] at e' ⊢
          by_contra! hcon
          rcases P.no_triple (e.symm.trans (e'.trans at0.symm)) at0 with h3 | h3 | h3
          exacts [hcon.1 h3, hne h3, hcon.2 h3]
    rcases fin with h2 | h2
    · exact Or.inl ⟨q.2, hq.2, (e1 _ hq.2).trans (heq h2).symm⟩
    · exact Or.inr ⟨q.2, hq.2, (e2 _ hq.2).trans (heq h2).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨by simp only [e1 y hy]; exact mem_iUnion.2 ⟨i, _, rfl⟩, by
      rw [mem_preimage, vertProj_lift]; exact ⟨_, ⟨hy, hy⟩, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨by simp only [e2 y hy]; exact mem_iUnion.2 ⟨j, _, rfl⟩, by
      rw [mem_preimage, vertProj_lift]; exact ⟨_, ⟨neg hy, hy⟩, rfl⟩⟩

end Published3.Window
