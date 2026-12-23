/-
Two ribbon diagrams without coupons that agree above a height have tangles that agree above it.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Family

/-!
# Tangles of diagrams that agree above a height

* `RibbonGraphB.Diagram.HasStrands.mem_orientedCarrier_tangleVia`,
  `RibbonGraphB.Diagram.HasStrands.mem_framing_tangleVia`: the oriented image and the framing of
  a tangle of a diagram without coupons, in terms of the ribbons and the framings of the
  diagram.
* `RibbonGraphB.Diagram.HasStrands.tangleVia_agree`: let two diagrams without coupons have the
  same graph, and let their ribbons agree near every parameter at which one of them reaches the
  height `H`, with the same framing vectors there. Then their tangles have the same oriented
  image and the same framing at the heights from `H` on.
-/

open CategoryTheory MonoidalCategory Set Filter Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

namespace HasStrands

variable {A B : Boundary C} {D : Diagram A B} {Γ : RibbonGraphB}
  {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}

/-- The oriented image of a tangle of a diagram without coupons with the ribbons `γ`: the
rotated points of the ribbons with the rotated tangent vectors against the directions of the
ribbons. -/
theorem mem_orientedCarrier_tangleVia (h : D.HasStrands Γ γ ν) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (D.tangleVia h0 hA hB ea ec).toTangleB.orientedCarrier ↔
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
        q = (toBox (γ r s), -toBoxL ((a * outward (Γ.dir r)) • deriv (γ r) s)) := by
  rw [D.orientedCarrier_tangleVia h0 hA hB ea ec]
  constructor
  · rintro ⟨z, ⟨r₀, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ := h.exists_ribbon_eq r₀
    exact ⟨r, s, hs, a, ha, by simp only [h.strand_ribbon, h.dir_ribbon]⟩
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    refine ⟨_, ⟨h.ribbon r, s, hs, a, ha, 1, one_pos, 0, rfl⟩, ?_⟩
    simp only [h.strand_ribbon, h.dir_ribbon]

/-- The framing of a tangle of a diagram without coupons with the ribbons `γ` and the framings
`ν`: the rotated points of the ribbons with the rotated framing vectors. -/
theorem mem_framing_tangleVia (h : D.HasStrands Γ γ ν) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (D.tangleVia h0 hA hB ea ec).framing ↔
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, q = (toBox (γ r s), toBoxL (ν r s)) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · obtain ⟨r, hr⟩ := h.exists_ribbon_eq (ea i).1
      refine ⟨r, dirParam (!Γ.dir r) t, dirParam_mem_Icc ht, ?_⟩
      rw [← h.course_ribbon, ← h.courseFrame_ribbon, hr]
      rfl
    · obtain ⟨r, hr⟩ := h.exists_ribbon_eq (ec j).1
      obtain ⟨m, hm⟩ := exists_fract_eq t
      refine ⟨r, dirParam (!Γ.dir r) (t + m), dirParam_mem_Icc (Ico_subset_Icc_self hm), ?_⟩
      rw [← h.course_ribbon, ← h.courseFrame_ribbon, hr, D.course_add_intCast (ec j).2,
        D.courseFrame_add_intCast (ec j).2]
      rfl
  · rintro ⟨r, s, hs, rfl⟩
    have e1 : toBox (γ r s) = D.course (h.ribbon r) (dirParam (!Γ.dir r) s) := by
      rw [h.course_ribbon, dirParam_dirParam]
    have e2 : toBoxL (ν r s) = D.courseFrame (h.ribbon r) (dirParam (!Γ.dir r) s) := by
      rw [h.courseFrame_ribbon, dirParam_dirParam]
    rw [e1, e2]
    by_cases han : D.graph.annular (h.ribbon r) = true
    · refine Or.inr ⟨ec.symm ⟨h.ribbon r, han⟩, dirParam (!Γ.dir r) s, ?_⟩
      show _ = (D.course (ec (ec.symm ⟨h.ribbon r, han⟩)).1 _,
        D.courseFrame (ec (ec.symm ⟨h.ribbon r, han⟩)).1 _)
      rw [Equiv.apply_symm_apply]
    · refine Or.inl ⟨ea.symm ⟨h.ribbon r, Bool.eq_false_iff.2 han⟩, dirParam (!Γ.dir r) s,
        dirParam_mem_Icc hs, ?_⟩
      show _ = (D.course (ea (ea.symm ⟨h.ribbon r, Bool.eq_false_iff.2 han⟩)).1 _,
        D.courseFrame (ea (ea.symm ⟨h.ribbon r, Bool.eq_false_iff.2 han⟩)).1 _)
      rw [Equiv.apply_symm_apply]

/-- **Diagrams that agree above a height have tangles that agree above it.** Let two diagrams
without coupons have the graph `Γ`, the ribbons `γ` and `γ'` and the framings `ν` and `ν'`, and
let `γ r` and `γ' r` agree near every parameter at which one of them lies at the height `H` or
above it, with the same framing vector there. Then the tangles of the two diagrams, for any
numberings of their ribbons, have the same points with directions and the same points with
framing vectors at the heights from `H` on. -/
theorem tangleVia_agree {A' B' : Boundary C} {D' : Diagram A' B'}
    {γ' ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (h : D.HasStrands Γ γ ν)
    (h' : D'.HasStrands Γ γ' ν') (h0 : D.graph.coupons = 0) (h0' : D'.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) {H : ℝ}
    (hagree : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H ≤ (γ r s).2.2 ∨ H ≤ (γ' r s).2.2 →
      γ r =ᶠ[𝓝 s] γ' r ∧ ν r s = ν' r s)
    {n c n' c' : ℕ} (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})
    (ea' : Fin n' ≃ {r : Fin D'.graph.ribbons // D'.graph.annular r = false})
    (ec' : Fin c' ≃ {r : Fin D'.graph.ribbons // D'.graph.annular r = true})
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hq : H ≤ q.1.2.2) :
    (q ∈ (D.tangleVia h0 hA hB ea ec).toTangleB.orientedCarrier ↔
        q ∈ (D'.tangleVia h0' hA' hB' ea' ec').toTangleB.orientedCarrier) ∧
      (q ∈ (D.tangleVia h0 hA hB ea ec).framing ↔
        q ∈ (D'.tangleVia h0' hA' hB' ea' ec').framing) := by
  have hz : ∀ p : ℝ × ℝ × ℝ, (toBox p).2.2 = p.2.2 := fun p => rfl
  rw [h.mem_orientedCarrier_tangleVia, h'.mem_orientedCarrier_tangleVia,
    h.mem_framing_tangleVia, h'.mem_framing_tangleVia]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    obtain ⟨e1, -⟩ := hagree r s hs (Or.inl hq)
    exact ⟨r, s, hs, a, ha, by rw [e1.self_of_nhds, e1.deriv_eq]⟩
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    obtain ⟨e1, -⟩ := hagree r s hs (Or.inr hq)
    exact ⟨r, s, hs, a, ha, by rw [e1.self_of_nhds, e1.deriv_eq]⟩
  · rintro ⟨r, s, hs, rfl⟩
    obtain ⟨e1, e2⟩ := hagree r s hs (Or.inl hq)
    exact ⟨r, s, hs, by rw [e1.self_of_nhds, e2]⟩
  · rintro ⟨r, s, hs, rfl⟩
    obtain ⟨e1, e2⟩ := hagree r s hs (Or.inr hq)
    exact ⟨r, s, hs, by rw [e1.self_of_nhds, e2]⟩

end HasStrands

end Diagram

end RibbonGraphB
