/-
Braids of graphs over the height cut at a level, and placed side by side.
-/
import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Tangle.Category

/-!
# Products and tensor products of braids of graphs

The oriented image and the framing of a braid of graphs are unions over its strands
(`TangleB.IsGraphBraid.orientedCarrier_tangle`, `FramedTangleB.framing_graphBraid`) of sets that
depend only on the values of the strand and of its angle at the heights of the box
(`TangleB.Curve.graphRays_congr`, `TangleB.Curve.graphFrames_congr`). Hence

* `FramedTangleB.isProduct_graphBraid`: a braid of graphs cut at a level at which its strands
  lie on the line `y = 0` with the standard framing is the product of its two parts;
* `FramedTangleB.isTensor_graphBraid`: a braid of graphs whose first strand stays on the left of
  a vertical plane and whose other strands stay on its right is the tensor product of the first
  strand and of the braid of the others.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-- The points of the graph of the plane curve `p` over the heights from `0` to `H`, each with
the positive multiples of the velocity of the graph run upwards, or downwards when `s` holds. -/
def graphRays (H : ℝ) (p : ℝ → ℝ × ℝ) (s : Bool) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ z ∈ Icc (0 : ℝ) H, ∃ k : ℝ, 0 < k ∧ q = (((p z).1, (p z).2, z),
    (if s then -k else k) • ((deriv p z).1, (deriv p z).2, (1 : ℝ)))}

/-- The points of the graph of the plane curve `p` over the heights from `0` to `H`, each with
the horizontal vector of angle `θ`. -/
def graphFrames (H : ℝ) (p : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ z ∈ Icc (0 : ℝ) H,
    q = (((p z).1, (p z).2, z), (Real.sin (θ z), -Real.cos (θ z), (0 : ℝ)))}

/-- Two differentiable curves that agree on an interval have the same velocities on it, at its
end points too. -/
theorem deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (h : ∀ x ∈ Icc a b, f x = g x) : deriv f z = deriv g z := by
  have h1 : HasDerivWithinAt f (deriv f z) (Icc a b) z := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f (deriv g z) (Icc a b) z :=
    hg.hasDerivAt.hasDerivWithinAt.congr h (h z hz)
  exact (uniqueDiffOn_Icc hab z hz).eq_deriv _ h1 h2

theorem graphRays_congr {H : ℝ} (hH : 0 < H) {p p' : ℝ → ℝ × ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ p') (h : ∀ z ∈ Icc (0 : ℝ) H, p z = p' z) (s : Bool) :
    graphRays H p s = graphRays H p' s := by
  have key : ∀ {p p' : ℝ → ℝ × ℝ}, Differentiable ℝ p → Differentiable ℝ p' →
      (∀ z ∈ Icc (0 : ℝ) H, p z = p' z) → graphRays H p s ⊆ graphRays H p' s := by
    rintro p p' hp hp' h _ ⟨z, hz, k, hk, rfl⟩
    exact ⟨z, hz, k, hk, by rw [h z hz, deriv_eq_of_eqOn_Icc hH hz (hp z) (hp' z) h]⟩
  exact Subset.antisymm (key hp hp' h) (key hp' hp fun z hz => (h z hz).symm)

theorem graphFrames_congr {H : ℝ} {p p' : ℝ → ℝ × ℝ} {θ θ' : ℝ → ℝ}
    (h : ∀ z ∈ Icc (0 : ℝ) H, p z = p' z)
    (hs : ∀ z ∈ Icc (0 : ℝ) H, Real.sin (θ z) = Real.sin (θ' z))
    (hc : ∀ z ∈ Icc (0 : ℝ) H, Real.cos (θ z) = Real.cos (θ' z)) :
    graphFrames H p θ = graphFrames H p' θ' := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by rw [h z hz, hs z hz, hc z hz]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by rw [h z hz, hs z hz, hc z hz]⟩

/-- The graph over the heights from `0` to `H₁ + H₂` consists of its part up to the height `H₂`
and of the part above, which is the graph of the curve moved down by `H₂`, moved up again. -/
theorem graphRays_add {H₁ H₂ : ℝ} (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) (p : ℝ → ℝ × ℝ) (s : Bool) :
    graphRays (H₁ + H₂) p s = graphRays H₂ p s ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, H₂), q.2)) ''
        graphRays H₁ (fun z => p (z + H₂)) s := by
  have hd : ∀ z : ℝ, deriv (fun z => p (z + H₂)) z = deriv p (z + H₂) := fun z =>
    deriv_comp_add_const p H₂ z
  ext q
  constructor
  · rintro ⟨z, hz, k, hk, rfl⟩
    rcases le_total z H₂ with hle | hle
    · exact Or.inl ⟨z, ⟨hz.1, hle⟩, k, hk, rfl⟩
    · refine Or.inr ⟨_, ⟨z - H₂, ⟨by linarith, by linarith [hz.2]⟩, k, hk, rfl⟩, ?_⟩
      simp only [hd, sub_add_cancel, Prod.mk_add_mk, add_zero]
  · rintro (⟨z, hz, k, hk, rfl⟩ | ⟨_, ⟨z, hz, k, hk, rfl⟩, rfl⟩)
    · exact ⟨z, ⟨hz.1, by linarith [hz.2]⟩, k, hk, rfl⟩
    · refine ⟨z + H₂, ⟨by linarith [hz.1], by linarith [hz.2]⟩, k, hk, ?_⟩
      simp only [hd, Prod.mk_add_mk, add_zero]

theorem graphFrames_add {H₁ H₂ : ℝ} (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) (p : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) :
    graphFrames (H₁ + H₂) p θ = graphFrames H₂ p θ ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, H₂), q.2)) ''
        graphFrames H₁ (fun z => p (z + H₂)) (fun z => θ (z + H₂)) := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases le_total z H₂ with hle | hle
    · exact Or.inl ⟨z, ⟨hz.1, hle⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨z - H₂, ⟨by linarith, by linarith [hz.2]⟩, rfl⟩, ?_⟩
      simp only [sub_add_cancel, Prod.mk_add_mk, add_zero]
  · rintro (⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact ⟨z, ⟨hz.1, by linarith [hz.2]⟩, rfl⟩
    · refine ⟨z + H₂, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      simp only [Prod.mk_add_mk, add_zero]

/-- The graph of a curve moved to the right. -/
theorem image_graphRays_add (H w : ℝ) (p : ℝ → ℝ × ℝ) (s : Bool) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (w, 0, 0), q.2)) '' graphRays H p s =
      graphRays H (fun z => p z + (w, 0)) s := by
  have hd : ∀ z : ℝ, deriv (fun z => p z + (w, 0)) z = deriv p z := fun z =>
    deriv_add_const (w, (0 : ℝ))
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, k, hk, rfl⟩, rfl⟩
    exact ⟨z, hz, k, hk, by simp only [hd, Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]⟩
  · rintro ⟨z, hz, k, hk, rfl⟩
    exact ⟨_, ⟨z, hz, k, hk, rfl⟩,
      by simp only [hd, Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]⟩

theorem image_graphFrames_add (H w : ℝ) (p : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (w, 0, 0), q.2)) '' graphFrames H p θ =
      graphFrames H (fun z => p z + (w, 0)) θ := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]⟩

end Curve

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- **The oriented image of a braid of graphs** is the union of the oriented graphs of its
strands. -/
theorem IsGraphBraid.orientedCarrier_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    (h.tangle d).orientedCarrier = ⋃ i, Curve.graphRays H (P i) (d i) := by
  have hH := h.height_pos
  ext ⟨p, v⟩
  rw [mem_iUnion]
  constructor
  · intro hq
    obtain ⟨u, hu, k, hk, rfl⟩ := (h.tangle d).exists_mem_jets_of_mem_orientedCarrier hq
    obtain ⟨i, z, hz, e⟩ := (h.mem_jets_tangle d).1 hu
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    refine ⟨i, z, hz, H / k, div_pos hH hk, ?_⟩
    have hv : v = k⁻¹ • k • v := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [hv, e2, smul_smul]
    congr 2
    cases d i
    · simp only [Bool.false_eq_true, if_false]
      field_simp
    · simp only [if_true]
      field_simp
  · rintro ⟨i, z, hz, k, hk, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hj := (h.tangle d).jets_subset_orientedCarrier
      ((h.mem_jets_tangle d).2 ⟨i, z, hz, rfl⟩)
    have := (h.tangle d).smul_mem_orientedCarrier hj (div_pos hk hH)
    rw [smul_smul] at this
    convert this using 3
    cases d i
    · simp only [Bool.false_eq_true, if_false]
      field_simp
    · simp only [if_true]
      field_simp

namespace IsGraphBraid

/-- Smooth strands that agree with the strands of a braid of graphs at the heights of the box
form a braid of graphs. -/
theorem congr (h : IsGraphBraid W H P) {P' : Fin n → ℝ → ℝ × ℝ}
    (hP' : ∀ i, ContDiff ℝ ∞ (P' i)) (e : ∀ i, ∀ z ∈ Icc (0 : ℝ) H, P' i z = P i z) :
    IsGraphBraid W H P' where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff := hP'
  mem := fun i z hz => by
    rw [e i z hz]
    exact h.mem i z hz
  bot := fun i => by
    rw [e i 0 ⟨le_rfl, h.height_pos.le⟩]
    exact h.bot i
  top := fun i => by
    rw [e i H ⟨h.height_pos.le, le_rfl⟩]
    exact h.top i
  inj := fun i j z hz hij => by
    rw [e i z hz, e j z hz] at hij
    exact h.inj i j z hz hij

/-- The part of a braid of graphs below a level at which its strands lie on the line `y = 0`. -/
theorem lower {H₁ H₂ : ℝ} (h : IsGraphBraid W (H₁ + H₂) P) (h₁ : 0 ≤ H₁) (h₂ : 0 < H₂)
    (hy : ∀ i, (P i H₂).2 = 0) : IsGraphBraid W H₂ P where
  width_pos := h.width_pos
  height_pos := h₂
  contDiff := h.contDiff
  mem := fun i z hz => h.mem i z ⟨hz.1, by linarith [hz.2]⟩
  bot := h.bot
  top := hy
  inj := fun i j z hz => h.inj i j z ⟨hz.1, by linarith [hz.2]⟩

/-- The part of a braid of graphs above a level at which its strands lie on the line `y = 0`,
moved down to the bottom. -/
theorem upper {H₁ H₂ : ℝ} (h : IsGraphBraid W (H₁ + H₂) P) (h₁ : 0 < H₁) (h₂ : 0 ≤ H₂)
    (hy : ∀ i, (P i H₂).2 = 0) : IsGraphBraid W H₁ fun i z => P i (z + H₂) where
  width_pos := h.width_pos
  height_pos := h₁
  contDiff := fun i => (h.contDiff i).comp (contDiff_id.add contDiff_const)
  mem := fun i z hz => h.mem i (z + H₂) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  bot := fun i => by
    show (P i (0 + H₂)).2 = 0
    rw [zero_add]
    exact hy i
  top := h.top
  inj := fun i j z hz => h.inj i j (z + H₂) ⟨by linarith [hz.1], by linarith [hz.2]⟩

end IsGraphBraid

namespace IsGraphFraming

variable {θ : Fin n → ℝ → ℝ}

/-- The part of a framing of a braid of graphs below a level at which it is standard. -/
theorem lower {H₂ : ℝ} (hθ : IsGraphFraming H θ) (hs : ∀ i, Real.sin (θ i H₂) = 0)
    (hc : ∀ i, Real.cos (θ i H₂) = 1) : IsGraphFraming H₂ θ :=
  ⟨hθ.contDiff, hθ.sin_bot, hθ.cos_bot, hs, hc⟩

/-- The part of a framing of a braid of graphs above a level at which it is standard. -/
theorem upper {H₁ H₂ : ℝ} (hθ : IsGraphFraming (H₁ + H₂) θ) (hs : ∀ i, Real.sin (θ i H₂) = 0)
    (hc : ∀ i, Real.cos (θ i H₂) = 1) : IsGraphFraming H₁ fun i z => θ i (z + H₂) where
  contDiff := fun i => (hθ.contDiff i).comp (contDiff_id.add contDiff_const)
  sin_bot := fun i => by
    show Real.sin (θ i (0 + H₂)) = 0
    rw [zero_add]
    exact hs i
  cos_bot := fun i => by
    show Real.cos (θ i (0 + H₂)) = 1
    rw [zero_add]
    exact hc i
  sin_top := hθ.sin_top
  cos_top := hθ.cos_top

end IsGraphFraming

end TangleB

namespace FramedTangleB

open TangleB

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ} {θ : Fin n → ℝ → ℝ}

/-- **The framing of a braid of graphs** is the union of the framed graphs of its strands. -/
theorem framing_graphBraid (h : IsGraphBraid W H P) (hθ : IsGraphFraming H θ)
    (d : Fin n → Bool) :
    (graphBraid h hθ d).framing = ⋃ i, Curve.graphFrames H (P i) (θ i) := by
  have hH := h.height_pos
  ext ⟨p, ν⟩
  rw [mem_iUnion]
  constructor
  · rintro (⟨i, t, ht, e⟩ | ⟨j, -⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨i, H * (if d i then 1 - t else t), h.height_mem (d i) ht, ?_⟩
      rw [graphBraid_arcFrame]
      show ((h.tangle d).arc i t, _) = _
      rw [h.tangle_arc, h.arc_apply]
    · exact j.elim0
  · rintro ⟨i, z, hz, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hz1 : z / H ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩
    have hmul : H * (z / H) = z := mul_div_cancel₀ z hH.ne'
    cases hd : d i
    · refine Or.inl ⟨i, z / H, hz1, ?_⟩
      rw [graphBraid_arcFrame]
      show _ = ((h.tangle d).arc i (z / H), _)
      rw [h.tangle_arc, h.arc_apply]
      simp only [hd, Bool.false_eq_true, if_false, hmul]
    · refine Or.inl ⟨i, 1 - z / H, ⟨by linarith [hz1.2], by linarith [hz1.1]⟩, ?_⟩
      rw [graphBraid_arcFrame]
      show _ = ((h.tangle d).arc i (1 - z / H), _)
      rw [h.tangle_arc, h.arc_apply]
      simp only [hd, if_true, sub_sub_cancel, hmul]

/-- **A braid of graphs cut at a level.** Let the strands and the angles of a braid of graphs of
height `H₁ + H₂` agree up to the height `H₂` with those of a braid of height `H₂`, and above
this height with those of a braid of height `H₁`, moved up. Then the braid is the product of
the braid of height `H₁` on top of the braid of height `H₂`. -/
theorem isProduct_graphBraid {P₁ P₂ P : Fin n → ℝ → ℝ × ℝ} {θ₁ θ₂ θ : Fin n → ℝ → ℝ}
    {H₁ H₂ : ℝ} (h₁ : IsGraphBraid W H₁ P₁) (h₂ : IsGraphBraid W H₂ P₂)
    (h : IsGraphBraid W (H₁ + H₂) P) (hθ₁ : IsGraphFraming H₁ θ₁) (hθ₂ : IsGraphFraming H₂ θ₂)
    (hθ : IsGraphFraming (H₁ + H₂) θ) (d : Fin n → Bool)
    (hP₂ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₂, P₂ i z = P i z)
    (hP₁ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₁, P₁ i z = P i (z + H₂))
    (hs₂ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₂, Real.sin (θ₂ i z) = Real.sin (θ i z))
    (hc₂ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₂, Real.cos (θ₂ i z) = Real.cos (θ i z))
    (hs₁ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₁, Real.sin (θ₁ i z) = Real.sin (θ i (z + H₂)))
    (hc₁ : ∀ i, ∀ z ∈ Icc (0 : ℝ) H₁, Real.cos (θ₁ i z) = Real.cos (θ i (z + H₂))) :
    (graphBraid h₁ hθ₁ d).IsProduct (graphBraid h₂ hθ₂ d) (graphBraid h hθ d) := by
  have hH₁ := h₁.height_pos
  have hH₂ := h₂.height_pos
  have hd : ∀ i, Differentiable ℝ (P i) := fun i => (h.contDiff i).differentiable (by simp)
  have hd₁ : ∀ i, Differentiable ℝ (P₁ i) := fun i => (h₁.contDiff i).differentiable (by simp)
  have hd₂ : ∀ i, Differentiable ℝ (P₂ i) := fun i => (h₂.contDiff i).differentiable (by simp)
  have hds : ∀ i, Differentiable ℝ fun z => P i (z + H₂) := fun i =>
    (hd i).comp (differentiable_id.add_const H₂)
  have e₁ : ∀ i, Curve.graphRays H₁ (P₁ i) (d i) =
      Curve.graphRays H₁ (fun z => P i (z + H₂)) (d i) := fun i =>
    Curve.graphRays_congr hH₁ (hd₁ i) (hds i) (hP₁ i) (d i)
  have e₂ : ∀ i, Curve.graphRays H₂ (P₂ i) (d i) = Curve.graphRays H₂ (P i) (d i) := fun i =>
    Curve.graphRays_congr hH₂ (hd₂ i) (hd i) (hP₂ i) (d i)
  refine ⟨⟨rfl, rfl, rfl, fun x v => ?_, ?_⟩, ?_⟩
  · show ((x, 0, 0), v) ∈ (h₁.tangle d).orientedCarrier ↔
      ((x, 0, H₂), v) ∈ (h₂.tangle d).orientedCarrier
    rw [h₁.orientedCarrier_tangle, h₂.orientedCarrier_tangle, mem_iUnion, mem_iUnion]
    refine exists_congr fun i => ?_
    rw [e₁ i, e₂ i]
    have hdd : ∀ z : ℝ, deriv (fun z => P i (z + H₂)) z = deriv (P i) (z + H₂) := fun z =>
      deriv_comp_add_const (P i) H₂ z
    constructor
    · rintro ⟨z, hz, k, hk, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : (0 : ℝ) = z := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e1
      refine ⟨H₂, ⟨hH₂.le, le_rfl⟩, k, hk, ?_⟩
      rw [e2, hdd, zero_add]
      have e3 : x = (P i (0 + H₂)).1 := congrArg Prod.fst e1
      have e4 : (0 : ℝ) = (P i (0 + H₂)).2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1
      rw [zero_add] at e3 e4
      rw [← e3, ← e4]
    · rintro ⟨z, hz, k, hk, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : H₂ = z := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e1
      refine ⟨0, ⟨le_rfl, hH₁.le⟩, k, hk, ?_⟩
      rw [e2, hdd, zero_add]
      have e3 : x = (P i H₂).1 := congrArg Prod.fst e1
      have e4 : (0 : ℝ) = (P i H₂).2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1
      show _ = (((P i (0 + H₂)).1, (P i (0 + H₂)).2, (0 : ℝ)), _)
      rw [zero_add, ← e3, ← e4]
  · show (h.tangle d).orientedCarrier = (h₂.tangle d).orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, H₂), q.2)) ''
        (h₁.tangle d).orientedCarrier
    rw [h.orientedCarrier_tangle, h₁.orientedCarrier_tangle, h₂.orientedCarrier_tangle,
      image_iUnion, ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    rw [Curve.graphRays_add hH₁.le hH₂.le, e₁ i, e₂ i]
  · show (graphBraid h hθ d).framing = (graphBraid h₂ hθ₂ d).framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, H₂), q.2)) ''
        (graphBraid h₁ hθ₁ d).framing
    rw [framing_graphBraid, framing_graphBraid, framing_graphBraid, image_iUnion,
      ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    rw [Curve.graphFrames_add hH₁.le hH₂.le,
      Curve.graphFrames_congr (hP₁ i) (hs₁ i) (hc₁ i),
      Curve.graphFrames_congr (hP₂ i) (hs₂ i) (hc₂ i)]

/-- **A strand beside a braid of graphs.** Let the first strand of a braid of graphs in a box of
width `W₁ + W₂` be the strand of a braid in a box of width `W₁`, and let the other strands be
those of a braid in a box of width `W₂`, moved to the right by `W₁`, with the same angles. Then
the braid is the tensor product of the strand and of the braid of the other strands. -/
theorem isTensor_graphBraid {P₁ : Fin 1 → ℝ → ℝ × ℝ} {P₂ : Fin n → ℝ → ℝ × ℝ}
    {P : Fin (n + 1) → ℝ → ℝ × ℝ} {θ₁ : Fin 1 → ℝ → ℝ} {θ₂ : Fin n → ℝ → ℝ}
    {θ : Fin (n + 1) → ℝ → ℝ} {W₁ W₂ : ℝ} (h₁ : IsGraphBraid W₁ H P₁)
    (h₂ : IsGraphBraid W₂ H P₂) (h : IsGraphBraid (W₁ + W₂) H P) (hθ₁ : IsGraphFraming H θ₁)
    (hθ₂ : IsGraphFraming H θ₂) (hθ : IsGraphFraming H θ) (d : Fin (n + 1) → Bool)
    (hP₁ : ∀ z ∈ Icc (0 : ℝ) H, P₁ 0 z = P 0 z)
    (hP₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, P₂ j z + (W₁, 0) = P j.succ z)
    (hs₁ : ∀ z ∈ Icc (0 : ℝ) H, Real.sin (θ₁ 0 z) = Real.sin (θ 0 z))
    (hc₁ : ∀ z ∈ Icc (0 : ℝ) H, Real.cos (θ₁ 0 z) = Real.cos (θ 0 z))
    (hs₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, Real.sin (θ₂ j z) = Real.sin (θ j.succ z))
    (hc₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, Real.cos (θ₂ j z) = Real.cos (θ j.succ z)) :
    (graphBraid h₁ hθ₁ fun _ => d 0).IsTensor (graphBraid h₂ hθ₂ fun j => d j.succ)
      (graphBraid h hθ d) := by
  have hH := h.height_pos
  have hd : ∀ i, Differentiable ℝ (P i) := fun i => (h.contDiff i).differentiable (by simp)
  have hd₁ : Differentiable ℝ (P₁ 0) := (h₁.contDiff 0).differentiable (by simp)
  have hd₂ : ∀ j, Differentiable ℝ fun z => P₂ j z + (W₁, 0) := fun j =>
    ((h₂.contDiff j).differentiable (by simp)).add_const _
  have split : ∀ F : Fin (n + 1) → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      ⋃ i, F i = F 0 ∪ ⋃ j : Fin n, F j.succ := by
    intro F
    ext q
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩
    · rintro (hi | ⟨j, hj⟩)
      · exact ⟨0, hi⟩
      · exact ⟨j.succ, hj⟩
  have one : ∀ F : Fin 1 → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), ⋃ i, F i = F 0 := by
    intro F
    ext q
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim 0 i], fun hi => ⟨0, hi⟩⟩
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · show (h.tangle d).orientedCarrier = (h₁.tangle fun _ => d 0).orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (W₁, 0, 0), q.2)) ''
        (h₂.tangle fun j => d j.succ).orientedCarrier
    rw [h.orientedCarrier_tangle, h₁.orientedCarrier_tangle, h₂.orientedCarrier_tangle,
      image_iUnion, split, one]
    congr 1
    · exact (Curve.graphRays_congr hH hd₁ (hd 0) hP₁ (d 0)).symm
    · refine iUnion_congr fun j => ?_
      rw [Curve.image_graphRays_add]
      exact (Curve.graphRays_congr hH (hd₂ j) (hd j.succ) (hP₂ j) (d j.succ)).symm
  · show (graphBraid h hθ d).framing = (graphBraid h₁ hθ₁ fun _ => d 0).framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (W₁, 0, 0), q.2)) ''
        (graphBraid h₂ hθ₂ fun j => d j.succ).framing
    rw [framing_graphBraid, framing_graphBraid, framing_graphBraid, image_iUnion, split, one]
    congr 1
    · exact (Curve.graphFrames_congr hP₁ hs₁ hc₁).symm
    · refine iUnion_congr fun j => ?_
      rw [Curve.image_graphFrames_add]
      exact (Curve.graphFrames_congr (hP₂ j) (hs₂ j) (hc₂ j)).symm

end FramedTangleB
