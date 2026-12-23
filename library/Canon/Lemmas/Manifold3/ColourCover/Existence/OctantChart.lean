/-
From a chart of the boundary with a quadrant and a half-plane to a chart into the octant.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Charts into the octant

The half-space is the octant: its edge is bent along the boundary of a quadrant and of a
half-plane.  So where two sets on the boundary of a three-manifold look in a planar chart of the
boundary like these two, the manifold looks like the octant with the two sets on its first sides.

## Main definitions

* `Manifold3.OctantChart.bend`: the homeomorphism.

## Main results

* `Manifold3.OctantChart.exists_chart_of_planar`, `Manifold3.OctantChart.exists_chart_of_notMem`.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.OctantChart

/-- The half-space, bent into the octant. -/
def bend : Ici (0 : ℝ) × ℝ × ℝ ≃ₜ EuclideanQuadrant 3 where
  toFun z := ⟨!₂[max (max z.2.1 (z.2.2 + max z.2.1 0)) 0 - z.2.1 + z.1,
      max (max z.2.1 (z.2.2 + max z.2.1 0)) 0 - (z.2.2 + max z.2.1 0) + z.1,
      max (max z.2.1 (z.2.2 + max z.2.1 0)) 0 + z.1], fun i => by
    have := le_max_left (max z.2.1 (z.2.2 + max z.2.1 0)) 0
    have := le_max_right (max z.2.1 (z.2.2 + max z.2.1 0)) 0
    have := le_max_left z.2.1 (z.2.2 + max z.2.1 0)
    have := le_max_right z.2.1 (z.2.2 + max z.2.1 0)
    have : (0 : ℝ) ≤ z.1 := z.1.2
    fin_cases i <;> simp <;> linarith⟩
  invFun y := (⟨min (min (y.1 0) (y.1 1)) (y.1 2), le_min (le_min (y.2 0) (y.2 1)) (y.2 2)⟩,
    y.1 2 - y.1 0, y.1 2 - y.1 1 - max (y.1 2 - y.1 0) 0)
  left_inv := fun ⟨⟨t, _⟩, a, b⟩ => by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      generalize b + max a 0 = c
      have h1 := le_max_left (max a c) 0
      have h2 := le_max_left a c
      have h3 := le_max_right a c
      have h4 := le_max_right (max a c) 0
      generalize hM : max (max a c) 0 = M at *
      refine le_antisymm ?_ (le_min (le_min (by linarith) (by linarith)) (by linarith))
      have m1 := min_le_left (min (M - a + t) (M - c + t)) (M + t)
      have m2 := min_le_right (min (M - a + t) (M - c + t)) (M + t)
      have m3 := min_le_left (M - a + t) (M - c + t)
      have m4 := min_le_right (M - a + t) (M - c + t)
      rcases max_choice (max a c) 0 with e | e <;> rw [hM] at e
      · rcases max_choice a c with e' | e' <;> rw [e'] at e <;> linarith
      · linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      generalize max (max a (b + max a 0)) 0 = M
      rw [show M + t - (M - a + t) = a by ring]
      ring
  right_inv := fun y => by
    apply EuclideanQuadrant.ext
    ext i
    have key : max (max (y.1 2 - y.1 0) (y.1 2 - y.1 1)) 0 =
        y.1 2 - min (min (y.1 0) (y.1 1)) (y.1 2) := by
      rw [max_sub_sub_left]
      conv_lhs => rw [← sub_self (y.1 2), max_sub_sub_left]
    fin_cases i <;> simp [key]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first side is the quadrant of the edge. -/
theorem bend_zero_iff (z : Ici (0 : ℝ) × ℝ × ℝ) :
    (bend z).1 0 = 0 ↔ (z.1 : ℝ) = 0 ∧ 0 ≤ z.2.1 ∧ z.2.2 ≤ 0 := by
  obtain ⟨⟨t, ht⟩, a, b⟩ := z
  change max (max a (b + max a 0)) 0 - a + t = 0 ↔ t = 0 ∧ 0 ≤ a ∧ b ≤ 0
  have h1 := le_max_left (max a (b + max a 0)) 0
  have h2 := le_max_left a (b + max a 0)
  have h3 := le_max_right a (b + max a 0)
  have h4 := le_max_right (max a (b + max a 0)) 0
  have ht0 : 0 ≤ t := ht
  refine ⟨fun h => ?_, fun ⟨h, ha, hb⟩ => ?_⟩
  · have ha : 0 ≤ a := by linarith
    refine ⟨by linarith, ha, ?_⟩
    rw [max_eq_left ha] at h h1 h3
    linarith
  · rw [h, max_eq_left ha, max_eq_left (by linarith : b + a ≤ a), max_eq_left ha]
    ring

/-- The second side is the half-plane of the edge. -/
theorem bend_one_iff (z : Ici (0 : ℝ) × ℝ × ℝ) :
    (bend z).1 1 = 0 ↔ (z.1 : ℝ) = 0 ∧ 0 ≤ z.2.2 := by
  obtain ⟨⟨t, ht⟩, a, b⟩ := z
  change max (max a (b + max a 0)) 0 - (b + max a 0) + t = 0 ↔ t = 0 ∧ 0 ≤ b
  have h1 := le_max_left (max a (b + max a 0)) 0
  have h2 := le_max_left a (b + max a 0)
  have h3 := le_max_right a (b + max a 0)
  have h4 := le_max_right (max a (b + max a 0)) 0
  have h5 := le_max_left a 0
  have h6 := le_max_right a 0
  have ht0 : 0 ≤ t := ht
  refine ⟨fun h => ⟨by linarith, ?_⟩, fun ⟨h, hb⟩ => ?_⟩
  · rcases le_total a 0 with e | e
    · rw [max_eq_right e] at h h1 h2 h3 h4
      linarith
    · rw [max_eq_left e] at h h1 h2 h3 h4
      linarith
  · rw [h, max_eq_right (by linarith : a ≤ b + max a 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ b + max a 0)]
    ring

/-- The height above the edge and the point of the edge. -/
def split : EuclideanHalfSpace 3 ≃ₜ Ici (0 : ℝ) × ℝ × ℝ where
  toFun z := (⟨z.1 0, z.2⟩, z.1 1, z.1 2)
  invFun w := ⟨!₂[(w.1 : ℝ), w.2.1, w.2.2], w.1.2⟩
  left_inv z := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {N : Type} [TopologicalSpace N] {S S' : Set N}

/-- **A planar chart of the boundary with a quadrant and a half-plane** gives a chart into the
octant with these on its first two sides. -/
theorem exists_chart_of_planar (hS : S ⊆ boundary 3 N) (hS' : S' ⊆ boundary 3 N) {x : N}
    (hx : x ∈ boundary 3 N) {O : Set N} (hO : IsOpen O) (hxO : x ∈ O) {f : N → ℝ × ℝ}
    (hf : ContinuousOn f (O ∩ boundary 3 N)) (hi : InjOn f (O ∩ boundary 3 N))
    (hspec : ∀ y ∈ O ∩ boundary 3 N,
      (y ∈ S ↔ 0 ≤ (f y).1 ∧ (f y).2 ≤ 0) ∧ (y ∈ S' ↔ 0 ≤ (f y).2)) :
    ∃ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3), x ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 0 = 0) ∧ (y ∈ S' ↔ (φ y).1 1 = 0) := by
  obtain ⟨Φ, hΦ, hΦ0⟩ := hx
  let Ψ := Φ.trans split.toOpenPartialHomeomorph
  have hΨs : Ψ.source = Φ.source := by simp [Ψ]
  have hΨt : ∀ w, w ∈ Ψ.target → Ψ.symm w ∈ Φ.source := fun w hw => hΨs ▸ Ψ.map_target hw
  have hbd : ∀ y ∈ Φ.source, (y ∈ boundary 3 N ↔ ((Ψ y).1 : ℝ) = 0) := fun y hy =>
    mem_boundary_iff_of_mem_source Φ hy
  let z₀ : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩
  let D : Set (ℝ × ℝ) := {p | (z₀, p) ∈ Ψ.target ∧ Ψ.symm (z₀, p) ∈ O}
  have hD : IsOpen D :=
    (Ψ.isOpen_inter_preimage_symm hO).preimage (continuous_const.prodMk continuous_id)
  have hmem : ∀ p ∈ D, Ψ.symm (z₀, p) ∈ O ∩ boundary 3 N := fun p hp =>
    ⟨hp.2, (hbd _ (hΨt _ hp.1)).2 (by rw [Ψ.right_inv hp.1])⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun p => f (Ψ.symm (z₀, p))
  have hgc : ContinuousOn g D :=
    hf.comp (Ψ.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      fun p hp => hp.1) hmem
  have hgi : InjOn g D := fun p hp q hq e =>
    (Prod.ext_iff.1 (Ψ.symm.injOn hp.1 hq.1 (hi (hmem p hp) (hmem q hq) e))).2
  let Θ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hgi.toPartialEquiv g D) hgc
    (fun V hV => by
      show IsOpen (D.domRestrict g '' V)
      rw [show D.domRestrict g '' V = g '' (Subtype.val '' V) from
        (image_image g Subtype.val V).symm]
      exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hD.isOpenMap_subtype_val V hV)
        (hgc.mono (Subtype.coe_image_subset D V)) (hgi.mono (Subtype.coe_image_subset D V))) hD
  let φ := (Ψ.trans ((OpenPartialHomeomorph.refl (Ici (0 : ℝ))).prod Θ)).trans
    bend.toOpenPartialHomeomorph
  have hsource : ∀ y, y ∈ φ.source ↔ y ∈ Φ.source ∧ (Ψ y).2 ∈ D := fun y => by
    simp [φ, hΨs, Θ]
  have hΨx : Ψ x = (z₀, (Ψ x).2) := Prod.ext (Subtype.ext hΦ0) rfl
  have hΦx : x ∈ Ψ.source := hΨs ▸ hΦ
  refine ⟨φ, (hsource x).2 ⟨hΦ, ?_, ?_⟩, fun y hy => ?_⟩
  · rw [← hΨx]
    exact Ψ.map_source hΦx
  · rw [← hΨx, Ψ.left_inv hΦx]
    exact hxO
  obtain ⟨hyΦ, hyD⟩ := (hsource y).1 hy
  have h0 := bend_zero_iff ((Ψ y).1, g (Ψ y).2)
  have h1 := bend_one_iff ((Ψ y).1, g (Ψ y).2)
  change (y ∈ S ↔ (bend ((Ψ y).1, g (Ψ y).2)).1 0 = 0) ∧
    (y ∈ S' ↔ (bend ((Ψ y).1, g (Ψ y).2)).1 1 = 0)
  rw [h0, h1]
  by_cases hyb : y ∈ boundary 3 N
  · have ht := (hbd y hyΦ).1 hyb
    have hΨy : Ψ y = (z₀, (Ψ y).2) := Prod.ext (Subtype.ext ht) rfl
    have hgy : g (Ψ y).2 = f y := by
      show f (Ψ.symm (z₀, (Ψ y).2)) = f y
      rw [← hΨy, Ψ.left_inv (hΨs ▸ hyΦ)]
    have hyO : y ∈ O := by
      have := hyD.2
      rwa [← hΨy, Ψ.left_inv (hΨs ▸ hyΦ)] at this
    obtain ⟨hs, hs'⟩ := hspec y ⟨hyO, hyb⟩
    simp only [ht, true_and, hgy, hs, hs', and_self]
  · have ht : ((Ψ y).1 : ℝ) ≠ 0 := fun h => hyb ((hbd y hyΦ).2 h)
    exact ⟨iff_of_false (fun h => hyb (hS h)) fun h => ht h.1,
      iff_of_false (fun h => hyb (hS' h)) fun h => ht h.1⟩

/-- The points with positive coordinates. -/
def positive : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanQuadrant 3) where
  toFun w := ⟨!₂[max (w 0) 0, max (w 1) 0, max (w 2) 0], fun i => by fin_cases i <;> simp⟩
  invFun y := y.1
  source := {w | ∀ i, 0 < w i}
  target := {y | ∀ i, 0 < y.1 i}
  map_source' := fun w hw i => by fin_cases i <;> simpa using hw _
  map_target' := fun y hy => hy
  left_inv' := fun w hw => by
    ext i
    fin_cases i <;> simp [(hw _).le]
  right_inv' := fun y hy => by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i <;> simp [(hy _).le]
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  open_target := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := continuous_subtype_val.continuousOn

/-- Off the boundary there is a chart into the octant that avoids both sets. -/
theorem exists_chart_of_notMem (hN : IsTopologicalManifold 3 N) (hS : S ⊆ boundary 3 N)
    (hS' : S' ⊆ boundary 3 N) {x : N} (hx : x ∉ boundary 3 N) :
    ∃ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3), x ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 0 = 0) ∧ (y ∈ S' ↔ (φ y).1 1 = 0) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source := by
    rcases hN.2.2 x with h | ⟨_, Φ, h, h0⟩
    · exact h
    · exact absurd ⟨Φ, h, h0⟩ hx
  let τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    Homeomorph.addRight (!₂[(1 : ℝ), 1, 1] - Ψ x)
  refine ⟨(Ψ.trans τ.toOpenPartialHomeomorph).trans positive, ?_, fun y hy => ?_⟩
  · have : τ (Ψ x) = !₂[(1 : ℝ), 1, 1] := by simp [τ]
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Function.comp_apply, this]
    exact ⟨hΨ, fun i => by fin_cases i <;> simp⟩
  · have hy' : y ∈ Ψ.source ∧ ∀ i, 0 < τ (Ψ y) i := by
      simpa [positive] using hy
    have hyb : y ∉ boundary 3 N := notMem_boundary_of_mem_source Ψ hy'.1
    refine ⟨iff_of_false (fun h => hyb (hS h)) ?_, iff_of_false (fun h => hyb (hS' h)) ?_⟩
    · show ¬ max (τ (Ψ y) 0) 0 = 0
      simp [hy'.2 0]
    · show ¬ max (τ (Ψ y) 1) 0 = 0
      simp [hy'.2 1]

/-- Near a boundary point the boundary goes injectively into a quadrant of given signs. -/
theorem exists_planar {x : N} (hx : x ∈ boundary 3 N) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    ∃ (O : Set N) (f : N → ℝ × ℝ), IsOpen O ∧ x ∈ O ∧ ContinuousOn f (O ∩ boundary 3 N) ∧
      InjOn f (O ∩ boundary 3 N) ∧
      ∀ y, 0 < (f y).1 * s ∧ 0 < (f y).2 * s' := by
  obtain ⟨Φ, hΦ, -⟩ := hx
  refine ⟨Φ.source, fun y => (s * Real.exp ((Φ y).1 1), s' * Real.exp ((Φ y).1 2)), Φ.open_source,
    hΦ, ?_, ?_, fun y => ⟨?_, ?_⟩⟩
  · have hc : ∀ i, ContinuousOn (fun y => (Φ y).1 i) (Φ.source ∩ boundary 3 N) := fun i =>
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
        continuous_subtype_val).comp_continuousOn (Φ.continuousOn.mono inter_subset_left)
    exact (continuousOn_const.mul (hc 1).rexp).prodMk (continuousOn_const.mul (hc 2).rexp)
  · intro y hy z hz e
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, Real.exp_eq_exp, hs, hs', or_false] at e
    refine Φ.injOn hy.1 hz.1 (Subtype.ext ?_)
    ext i
    fin_cases i
    · show (Φ y).1 0 = (Φ z).1 0
      rw [(mem_boundary_iff_of_mem_source Φ hy.1).1 hy.2,
        (mem_boundary_iff_of_mem_source Φ hz.1).1 hz.2]
    · exact e.1
    · exact e.2
  · show 0 < s * Real.exp _ * s
    rw [mul_right_comm]
    exact mul_pos (mul_self_pos.2 hs) (Real.exp_pos _)
  · show 0 < s' * Real.exp _ * s'
    rw [mul_right_comm]
    exact mul_pos (mul_self_pos.2 hs') (Real.exp_pos _)

end Manifold3.OctantChart
