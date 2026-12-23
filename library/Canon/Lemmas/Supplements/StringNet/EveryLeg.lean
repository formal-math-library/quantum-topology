import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath

/-!
# Every point of the plane with a signed colour is a leg

A square loop in the plane may be moved by any translation. A small round disc whose centre is the
middle of its lower side is crossed by one strand, from the left to the right. So every point of the
plane is a point at which a coloured graph enters a disc, and one at which it leaves one, with any
colour.

## Main results

* `Supplements.StringNet.exists_hasValue_leg`: every leg occurs.
-/

universe v u

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **Every leg occurs**: if the translations of the plane are discs of the orientation `σ`, then
each point of the plane with each signed colour is a leg of a coloured graph of the plane in a round
disc with the point on its rim. -/
theorem exists_hasValue_leg {σ : SurfaceOrientation ℂ}
    (hσ : ∀ w, IsEmbeddedDisc σ univ (similarity 1 w)) (p : ℂ) (a : C × Bool) :
    ∃ (G : ColouredGraph C σ univ) (m : ℂ) (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L),
      p ∈ Metric.sphere m (1 / 8) ∧ ⟨p, a⟩ ∈ L ∧
        HasValue G.toGraphData id (Metric.closedBall m (1 / 8)) L c := by
  obtain ⟨X, b⟩ := a
  -- the middle of the lower side goes to the centre of the disc
  let m : ℂ := p + cond b (-(1 / 8)) (1 / 8)
  let g : ℂ → ℂ := similarity 1 (m - ⟨1 / 2, 0⟩)
  have hloop : IsFreeLoop univ (ColouredGraph.empty σ univ : ColouredGraph C σ univ).toGraphData
      (g ∘ rim) :=
    { isPLPath := isPLPath_comp (hσ _) RimLoop.isPLPath_rim fun t => RimLoop.rim_mem
      closed := by simp [RimLoop.rim_zero, RimLoop.rim_one]
      injOn := fun s hs t ht e => rim_injOn hs ht ((hσ _).injOn
        (RimLoop.rim_mem (Ico_subset_Icc_self hs)) (RimLoop.rim_mem (Ico_subset_Icc_self ht)) e)
      mapsTo := fun t _ => ⟨trivial, by simp [GraphData.support, ColouredGraph.empty]⟩ }
  obtain ⟨G, hG⟩ := exists_loopGraph isOpen_univ _ hloop X
  have h8 : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hfr : m - 1 / 8 ∈ Metric.sphere m (1 / 8) ∧ m + 1 / 8 ∈ Metric.sphere m (1 / 8) := by
    constructor <;> simp
  -- the lower side, and the loop near the centre of the disc
  have hside : ∀ t ≤ 1 / 4, g (rim t) = m + ((4 * t - 1 / 2 : ℝ) : ℂ) := fun t ht => by
    rw [show g (rim t) = 1 * rim t + (m - ⟨1 / 2, 0⟩) from rfl, rim, if_pos ht]
    apply Complex.ext
    · simp
      ring
    · simp
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, g (rim t) ∈ Metric.closedBall m (1 / 8) →
      t ∈ Icc (3 / 32 : ℝ) (5 / 32) := by
    rintro t ⟨t0, t1⟩ ht
    rw [Metric.mem_closedBall, dist_eq_norm, show g (rim t) - m = rim t - ⟨1 / 2, 0⟩ by
      rw [show g (rim t) = 1 * rim t + (m - ⟨1 / 2, 0⟩) from rfl]; ring] at ht
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans ht)
    have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans ht)
    simp only [rim, Complex.sub_re, Complex.sub_im] at hr hi
    split_ifs at hr hi <;> simp only at hr hi <;> constructor <;> linarith
  refine ⟨G, m, ?_⟩
  rw [hG]
  refine ⟨_, _, ?_, ?_, .strand (Fin.last _) (m - 1 / 8) m (m + 1 / 8) (fun t => 3 / 32 + t / 32)
    (fun t => 1 / 8 + t / 32) (interior_closedBall m h8 ▸ Metric.mem_ball_self (by norm_num))
    (frontier_closedBall m h8 ▸ hfr.1) (frontier_closedBall m h8 ▸ hfr.2) (by norm_num)
    (fun a _ b _ h => by simp only; linarith) (by fun_prop)
    (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun a _ b _ h => by simp only; linarith) (by fun_prop)
    (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩) (fun t ht => ?_) ?_ ?_⟩
  · cases b <;> simp [m]
  · cases b <;> simp [m]
  · obtain ⟨t0, t1⟩ := ht
    simp only [Fin.snoc_last, comp_apply, id_eq]
    rw [hside _ (by linarith), hside _ (by linarith)]
    constructor <;> push_cast <;> ring
  · rw [support_loopData, image_id, image_id]
    rintro _ ⟨h | ⟨t, ht, rfl⟩, hm⟩
    · simp [GraphData.support, ColouredGraph.empty] at h
    obtain ⟨h1, h2⟩ := hnear t ht hm
    rw [comp_apply, hside t (by linarith)]
    rcases le_total t (1 / 8) with h | h
    · exact .inl ⟨4 - 32 * t, 32 * t - 3, by linarith, by linarith, by ring, by
        apply Complex.ext <;> simp <;> ring⟩
    · exact .inr ⟨5 - 32 * t, 32 * t - 4, by linarith, by linarith, by ring, by
        apply Complex.ext <;> simp <;> ring⟩
  · rw [image_id, Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ hm
    obtain rfl : v = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    have := hnear 0 ⟨le_rfl, zero_le_one⟩ (by simpa only [Fin.snoc_last, comp_apply] using hm)
    linarith [this.1]

end Supplements.StringNet
