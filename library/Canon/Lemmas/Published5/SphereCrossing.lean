/-
Ribbons on a sphere along which two balls are glued.
-/
import Canon.Lemmas.Published5.SphereSumUnion
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Ribbons which cross a gluing sphere

A 3-manifold without two balls, glued along their boundary spheres by the inversion, contains the
common sphere.  A straight ribbon which runs out of the first ball through the sphere is, seen from
the second ball, a straight ribbon which runs into this ball.

* `Published5.IsSelfSum.IsGluing.move_line`: an arc across the sphere, seen from the two balls.
* `Published5.IsSelfSum.IsGluing.move_line_subset`: the arcs in the balls cross the sphere.
* `Published5.IsSelfSum.IsGluing.eq_and_neg_of_isArc`: the colours and the directions of the two
  arcs.
-/

universe u

open Metric Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.IsSelfSum.IsGluing

open IsSphereSum

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁}
  {j : M₁ → M}

/-- A point of the first ball other than its centre is none of the two centres. -/
theorem fst_mem_compl (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : i₁ x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁) := by
  rintro (h0 | h0)
  · exact hx (h.1.2.1 h0)
  · exact disjoint_left.1 h.2.2.1 ⟨x, rfl⟩ ⟨0, (mem_singleton_iff.1 h0).symm⟩

/-- A point of the second ball other than its centre is none of the two centres. -/
theorem snd_mem_compl (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : i₂ x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁) := by
  rintro (h0 | h0)
  · exact disjoint_left.1 h.2.2.1 ⟨0, h0.symm⟩ ⟨x, rfl⟩
  · exact hx (h.2.1.2.1 h0)

/-- The two balls are glued by the inversion in the unit sphere. -/
theorem apply_snd (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : j (i₂ x) = j (i₁ (EuclideanGeometry.inversion 0 1 x)) := by
  have hx' : EuclideanGeometry.inversion 0 1 x ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using hx
  refine ((h.2.2.2.2.2.2 _ (h.fst_mem_compl hx') _ (h.snd_mem_compl hx)).2 (Or.inr
    ⟨_, hx', Or.inl ⟨rfl, ?_⟩⟩)).symm
  rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- On the unit sphere the differentials of the two balls in the glued manifold differ by the
reflection in the tangent plane of the sphere. -/
theorem mfderiv_snd (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (u : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) I (j ∘ i₂) x u : E) = mfderiv (𝓡 3) I (j ∘ i₁) x ((ℝ ∙ x)ᗮ.reflection u) := by
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  have hinv : EuclideanGeometry.inversion 0 1 x = x := by
    simp [EuclideanGeometry.inversion, hx]
  have hev : j ∘ i₂ =ᶠ[𝓝 x] (j ∘ i₁) ∘ EuclideanGeometry.inversion 0 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact h.apply_snd hy
  have hd : MDifferentiableAt (𝓡 3) I (j ∘ i₁) (EuclideanGeometry.inversion 0 1 x) := by
    rw [hinv]
    exact ((h.2.2.2.1 ⟨_, h.fst_mem_compl hx0⟩).mdifferentiableAt (by simp)).comp x
      ((h.1.1 x).mdifferentiableAt (by simp))
  have hi := EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx0
  have hc := mfderiv_comp x hd hi.differentiableAt.mdifferentiableAt
  have hf : (mfderiv (𝓡 3) (𝓡 3) (EuclideanGeometry.inversion 0 1) x u : EuclideanSpace ℝ (Fin 3)) =
      (ℝ ∙ x)ᗮ.reflection u := by
    rw [mfderiv_eq_fderiv, hi.fderiv]
    simp only [sub_zero, dist_zero_right, hx, div_one, one_pow, one_smul]
    rfl
  rw [hev.mfderiv_eq, hc]
  have h' : ∀ y, y = x → (mfderiv (𝓡 3) I (j ∘ i₁) y (mfderiv (𝓡 3) (𝓡 3)
      (EuclideanGeometry.inversion 0 1) x u) : E) =
        mfderiv (𝓡 3) I (j ∘ i₁) x ((ℝ ∙ x)ᗮ.reflection u) := by
    rintro y rfl
    exact congrArg (mfderiv (𝓡 3) I (j ∘ i₁) y) hf
  exact h' _ hinv

/-- An arc which crosses the common sphere, seen from the two balls. -/
theorem move_line (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {C : Type*} (X : Option C)
    (p v : EuclideanSpace ℝ (Fin 3)) :
    move I (𝓡 3) (j ∘ i₂) {z ∈ line X (-p) v | ‖z.1‖ = 1} =
      move I (𝓡 3) (j ∘ i₁) {z ∈ line X p v | ‖z.1‖ = 1} := by
  -- the reflection in the tangent plane at the point `t • p`
  have hr : ∀ {t : ℝ}, ‖t • p‖ = 1 → ∀ a b c : ℝ, (ℝ ∙ (t • p))ᗮ.reflection (a • -p) = a • p ∧
      (ℝ ∙ (t • p))ᗮ.reflection (b • v + c • -p) =
        b • v + (c - 2 * b * t * inner ℝ (t • p) v) • p := by
    intro t ht a b c
    have h0 : (ℝ ∙ (t • p))ᗮ.reflection (t • p) = -(t • p) := by
      rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    have hp : (ℝ ∙ (t • p))ᗮ.reflection p = -p := by
      have h1 : p = t⁻¹ • t • p := (inv_smul_smul₀ ht0 p).symm
      rw [h1, map_smul, smul_inv_smul₀ ht0, h0, smul_neg]
    have hv : (ℝ ∙ (t • p))ᗮ.reflection v = v - (2 * t * inner ℝ (t • p) v) • p := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, ht]
      module
    refine ⟨by rw [map_smul, map_neg, hp, neg_neg], ?_⟩
    rw [map_add, map_smul, map_smul, map_neg, hp, hv, neg_neg]
    module
  have key : ∀ {t : ℝ}, ‖t • p‖ = 1 → ∀ (a b c : ℝ) (Y : C), (⟨(j ∘ i₂) (t • p),
      mfderiv (𝓡 3) I (j ∘ i₂) (t • p) (a • -p),
      mfderiv (𝓡 3) I (j ∘ i₂) (t • p) (b • v + c • -p), Y⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) =
      ⟨(j ∘ i₁) (t • p), mfderiv (𝓡 3) I (j ∘ i₁) (t • p) (a • p),
        mfderiv (𝓡 3) I (j ∘ i₁) (t • p) (b • v + (c - 2 * b * t * inner ℝ (t • p) v) • p), Y⟩ := by
    intro t ht a b c Y
    have h0 : t • p ≠ 0 := fun h0 => by simp [h0] at ht
    refine RibbonGraphB.sigma_tangent_ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (h.apply_snd h0).trans (by simp [EuclideanGeometry.inversion, ht])
    · exact (h.mfderiv_snd ht _).trans (congrArg (mfderiv (𝓡 3) I (j ∘ i₁) (t • p)) (hr ht a b c).1)
    · exact (h.mfderiv_snd ht _).trans (congrArg (mfderiv (𝓡 3) I (j ∘ i₁) (t • p)) (hr ht a b c).2)
  have e : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, x = y → ∀ (u w : EuclideanSpace ℝ (Fin 3)) (Y : C),
      (⟨(j ∘ i₂) x, mfderiv (𝓡 3) I (j ∘ i₂) x u, mfderiv (𝓡 3) I (j ∘ i₂) x w, Y⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C) =
      ⟨(j ∘ i₂) y, mfderiv (𝓡 3) I (j ∘ i₂) y u, mfderiv (𝓡 3) I (j ∘ i₂) y w, Y⟩ := by
    rintro x _ rfl u w Y
    rfl
  have hneg : ∀ t : ℝ, t • -p = -t • p := fun t => by rw [smul_neg, neg_smul]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨Y, hY, t, a, ha, b, hb, c, rfl⟩, ht⟩, rfl⟩
    have ht' : ‖-t • p‖ = 1 := hneg t ▸ ht
    exact ⟨_, ⟨⟨Y, hY, -t, a, ha, b, hb, _, rfl⟩, ht'⟩,
      ((e (hneg t) _ _ Y).trans (key ht' a b c Y)).symm⟩
  · rintro ⟨_, ⟨⟨Y, hY, t, a, ha, b, hb, c, rfl⟩, ht⟩, rfl⟩
    have ht' : -t • -p = t • p := by rw [neg_smul_neg]
    refine ⟨_, ⟨⟨Y, hY, -t, a, ha, b, hb, c + 2 * b * t * inner ℝ (t • p) v, rfl⟩,
      (congrArg norm ht').trans ht⟩, (e ht' _ _ Y).trans ((key ht a b _ Y).trans ?_)⟩
    rw [add_sub_cancel_right]

section Arc

open CategoryTheory RibbonGraphB

variable {C : Type*} [Category C] {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
  {F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
    Set ((unitSquare → M₁) × Arrow C)}

/-- An arc in one of the two balls crosses the common sphere. -/
theorem move_line_subset (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {i : EuclideanSpace ℝ (Fin 3) → M₁}
    (hi : i = i₁ ∨ i = i₂) (hc : IsArc i F X p v) :
    move I (𝓡 3) (j ∘ i) {z ∈ line X p v | ‖z.1‖ = 1} ⊆
      (outside I F (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j).1 := by
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ≠ 0 → i x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁) := by
    rcases hi with rfl | rfl
    exacts [h.fst_mem_compl, h.snd_mem_compl]
  have hd : MDifferentiable (𝓡 3) I₁ i := by
    rcases hi with rfl | rfl
    exacts [fun x => (h.1.1 x).mdifferentiableAt (by simp),
      fun x => (h.2.1.1 x).mdifferentiableAt (by simp)]
  have hK : ∀ {x : EuclideanSpace ℝ (Fin 3)}, ‖x‖ = 1 → i x ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1 := by
    rintro x hx (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩) <;> rw [mem_ball_zero_iff] at hy <;>
      rcases hi with rfl | rfl
    · exact hy.ne (h.1.2.1 hyx ▸ hx)
    · exact disjoint_left.1 h.2.2.1 ⟨y, rfl⟩ ⟨x, hyx.symm⟩
    · exact disjoint_left.1 h.2.2.1 ⟨x, rfl⟩ ⟨y, hyx⟩
    · exact hy.ne (h.2.1.2.1 hyx ▸ hx)
  rw [← move_move (fun z _ => hd _) fun z hz => (h.2.2.2.1 ⟨_, hmem fun h0 => by
    simpa [h0] using hz.2⟩).mdifferentiableAt (by simp)]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨_, ⟨(hc.1.superset ⟨z, hz.1, rfl⟩).1, hK hz.2⟩, rfl⟩

/-- A ribbon which crosses the common sphere has one colour, and it runs out of one of the balls and
into the other one. -/
theorem eq_and_neg_of_isArc [MonoidalCategory C] [RightRigidCategory C]
    (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) {T : InManifold C o}
    (hT : (outside I F (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j).1 ⊆ T.strands) {Y Z : C} {s : ℝ}
    (hs : s ≠ 0) {v' : EuclideanSpace ℝ (Fin 3)} (hY : IsArc i₁ F (some Y) p v)
    (hZ : IsArc i₂ F (some Z) (s • p) v') (hp : p ≠ 0) : Y = Z ∧ s < 0 := by
  have h₁ := (h.move_line_subset (Or.inl rfl) hY).trans hT
  have h₂ := (h.move_line_subset (Or.inr rfl) hZ).trans hT
  have h₃ := h.move_line (some Z) (-(s • p)) v'
  rw [neg_neg] at h₃
  rw [h₃] at h₂
  have he : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm hp
  have e : (-(s⁻¹ * ‖p‖⁻¹)) • -(s • p) = ‖p‖⁻¹ • p := by
    rw [neg_smul_neg, smul_smul, mul_right_comm, inv_mul_cancel₀ hs, one_mul]
  have m₁ := h₁ ⟨_, ⟨⟨Y, rfl, ‖p‖⁻¹, 1, one_pos, 1, one_pos, 0, rfl⟩, he⟩, rfl⟩
  have m₂ := h₂ ⟨⟨‖p‖⁻¹ • p, (1 : ℝ) • -(s • p), (1 : ℝ) • v' + (0 : ℝ) • -(s • p), Z⟩,
    ⟨⟨Z, rfl, _, 1, one_pos, 1, one_pos, 0, sigma_tangent_ext e.symm rfl⟩, he⟩, rfl⟩
  obtain ⟨hYZ, t, ht, htp⟩ := T.eq_of_mem_strands m₁ m₂
  have key : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E, L ((1 : ℝ) • p) ≠ 0 →
      L ((1 : ℝ) • -(s • p)) = t • L ((1 : ℝ) • p) → s < 0 := fun L h0 hL => by
    simp only [one_smul, map_neg, map_smul] at h0 hL
    rw [neg_eq_iff_eq_neg, ← neg_smul] at hL
    linarith [smul_left_injective ℝ h0 hL]
  exact ⟨hYZ, key _ ((T.linearIndependent_of_mem_strands m₁).ne_zero 0) htp⟩

end Arc

end Published5.IsSelfSum.IsGluing
