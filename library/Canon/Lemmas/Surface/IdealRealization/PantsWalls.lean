/-
The pants curves of the closed pants model as walls with collars.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.IdealRealization.PantsPattern
import Canon.Lemmas.Surface.WallCrossing

/-!
# Walls in a glued space of closed triangles

Let closed triangles be glued along their sides, and let every corner carry a label which is
the same for glued corners: the label of its vertex.  The *mass* of a point at a label `c` is
the sum of its barycentric coordinates at the corners labelled `c`; it is a continuous function
on the glued space, equal to `1` exactly on the vertex `c` and the loop edges at it.  With a sign
for every triangle which agrees across the edges that are not loops, the signed distance
`± min (mass, 1 - mass)` is a continuous function which vanishes, near the vertex and its loops,
exactly on them.

For the triangulation of a pants pattern (`Surface.PantsPattern`) the labels are the pants
curves and the sign is the colour of the pair of pants: the pants curves, each with its vertex,
form a wall system (`Surface.IsWallSystem`), with pairwise disjoint collars and side functions.

## Main results

* `Surface.ClosedRealization.exists_mass_signedDist`: the mass and the signed distance on the
  glued space.
* `Surface.PuncturedIdealTriangulation.exists_pantsWalls`: the walls of a triangulation of a
  surface by a pants pattern.
-/

open Set Topology

noncomputable section

namespace Surface

variable {F E Γ : Type*} {side : F → Fin 3 → E}

/-- A sum over `Fin 3` is the sum of the three terms at `k`, `k + 1` and `k + 2`. -/
theorem sum_fin_three (g : Fin 3 → ℝ) (k : Fin 3) :
    ∑ i, g i = g k + g (k + 1) + g (k + 2) := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

namespace ClosedRealization

/-- **Mass and signed distance.**  Let the corners of the triangles carry labels `vert`, equal
on glued corners, and let the triangles carry numbers `sg` which agree on the two triangles
along every side whose two ends have different labels.  Then the glued space carries, for
every label `c`, a continuous mass function `μ c`, the sum of the barycentric coordinates at the
corners labelled `c`, and the continuous function `s c` equal to `sg f * min (μ c) (1 - μ c)`
on the triangle `f`. -/
theorem exists_mass_signedDist [DecidableEq Γ] (vert : F → Fin 3 → Γ)
    (hv : ∀ a b, CornerGlued side a b → vert a.1 a.2 = vert b.1 b.2) (sg : F → ℝ)
    (hsg : ∀ f k g l, (f, k) ≠ (g, l) → side f k = side g l →
      sg f = sg g ∨ vert f k = vert f (k + 1)) :
    ∃ μ s : Γ → ClosedRealization side → ℝ, (∀ c, Continuous (μ c)) ∧ (∀ c, Continuous (s c)) ∧
      (∀ c f x, μ c (mk side f x) = ∑ k, if vert f k = c then (x : Fin 3 → ℝ) k else 0) ∧
      ∀ c f x, s c (mk side f x) = sg f * min (μ c (mk side f x)) (1 - μ c (mk side f x)) := by
  let m : Γ → ((_ : F) × stdSimplex ℝ (Fin 3)) → ℝ := fun c p =>
    ∑ k, if vert p.1 k = c then (p.2 : Fin 3 → ℝ) k else 0
  -- the data of one gluing
  have key : ∀ c p q, ClosedSideGlued side p q → m c p = m c q ∧
      (sg p.1 = sg q.1 ∨ min (m c p) (1 - m c p) = 0) := by
    rintro c p q ⟨k, l, hne, hside, hp, hq, h1, h2⟩
    have hv1 : vert p.1 k = vert q.1 (l + 1) :=
      hv (p.1, k) (q.1, l + 1) ((cornerGlued_iff side _ _).2 ⟨l, rfl, hne, hside⟩)
    have hv2 : vert q.1 l = vert p.1 (k + 1) :=
      hv (q.1, l) (p.1, k + 1) ((cornerGlued_iff side _ _).2 ⟨k, rfl, hne.symm, hside.symm⟩)
    have e1 : m c p = (if vert p.1 k = c then (p.2 : Fin 3 → ℝ) k else 0) +
        (if vert p.1 (k + 1) = c then (p.2 : Fin 3 → ℝ) (k + 1) else 0) := by
      change ∑ i, (if vert p.1 i = c then (p.2 : Fin 3 → ℝ) i else 0) = _
      rw [sum_fin_three _ k, hp]
      simp
    have e2 : m c q = (if vert q.1 l = c then (q.2 : Fin 3 → ℝ) l else 0) +
        (if vert q.1 (l + 1) = c then (q.2 : Fin 3 → ℝ) (l + 1) else 0) := by
      change ∑ i, (if vert q.1 i = c then (q.2 : Fin 3 → ℝ) i else 0) = _
      rw [sum_fin_three _ l, hq]
      simp
    refine ⟨?_, ?_⟩
    · rw [e1, e2, hv2, ← hv1, h1, h2, add_comm]
    · rcases hsg p.1 k q.1 l hne hside with h | h
      · exact Or.inl h
      · right
        have hsum : (p.2 : Fin 3 → ℝ) k + (p.2 : Fin 3 → ℝ) (k + 1) = 1 := by
          have h3 : ∑ i, (p.2 : Fin 3 → ℝ) i = 1 := p.2.2.2
          rw [sum_fin_three _ k, hp, add_zero] at h3
          exact h3
        rw [e1, ← h]
        by_cases hc : vert p.1 k = c
        · rw [if_pos hc, if_pos hc, hsum]
          simp
        · rw [if_neg hc, if_neg hc]
          simp
  have hmc : ∀ c, Continuous (m c) := fun c => by
    refine continuous_sigma fun f => continuous_finsetSum _ fun k _ => ?_
    by_cases h : vert f k = c
    · simp only [h, if_true]
      exact (continuous_apply k).comp continuous_subtype_val
    · simp only [h, if_false]
      exact continuous_const
  refine ⟨fun c => Quot.lift (m c) fun p q h => (key c p q h).1,
    fun c => Quot.lift (fun p => sg p.1 * min (m c p) (1 - m c p)) fun p q h => ?_,
    fun c => ?_, fun c => ?_, fun c f x => rfl, fun c f x => rfl⟩
  · obtain ⟨h1, h2 | h2⟩ := key c p q h
    · rw [h1, h2]
    · rw [← h1, h2, mul_zero, mul_zero]
  · exact isQuotientMap_mk.continuous_iff.2 (hmc c)
  · refine isQuotientMap_mk.continuous_iff.2 ?_
    have h1 : Continuous fun p : (_ : F) × stdSimplex ℝ (Fin 3) => sg p.1 :=
      continuous_sigma fun f => (continuous_const : Continuous fun _ : stdSimplex ℝ (Fin 3) => sg f)
    exact h1.mul ((hmc c).min (continuous_const.sub (hmc c)))

end ClosedRealization

namespace PuncturedIdealTriangulation

variable {P : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

/-- **The pants curves are walls.**  Let `T` be a triangulation of the surface `S` by the
pattern `Q` of pairs of pants, the vertices being the punctures on the pants curves.  For every
pants curve `c` let `μ c` be the mass at its vertex: on every triangle, the sum of the
barycentric coordinates at the corners on `c`.  Then `μ c = 1` exactly on the closed curve `c`
(the loop edge with its vertex), the collars `1 / 2 < μ c` are open and pairwise disjoint, and
there is a function `s c`, continuous on the collar, which vanishes there exactly on the curve
and is positive on the side of the pair of pants of the colour `false`: on the triangle `f` it
is `1 - μ c` up to the sign of the colour of the pair of pants of `f`. -/
theorem exists_pantsWalls [DecidableEq Γ] [Finite Γ]
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) :
    ∃ μ s : Γ → S → ℝ,
      (∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0) ∧
      (∀ c f x, 1 / 2 < μ c (T.faceMap f x) → s c (T.faceMap f x) =
        (if Q.colour f.1 then -1 else 1) * (1 - μ c (T.faceMap f x))) ∧
      IsWallSystem (fun c => {z | μ c z = 1}) (fun c => {z | 1 / 2 < μ c z}) s := by
  have hv : ∀ a b, CornerGlued T.side a b → Q.vert a.1 a.2 = Q.vert b.1 b.2 := by
    rw [hT]
    exact fun a b h => PantsPattern.vert_eq_of_cornerGlued h
  have hsg : ∀ f k g l, (f, k) ≠ (g, l) → T.side f k = T.side g l →
      (if Q.colour f.1 then (-1 : ℝ) else 1) = (if Q.colour g.1 then (-1 : ℝ) else 1) ∨
        Q.vert f k = Q.vert f (k + 1) := by
    rw [hT]
    intro f k g l _ h
    rcases PantsPattern.side_eq_side_iff.1 h with ⟨j, j', h1, -, -⟩ | ⟨h1, -⟩
    · right
      rw [PantsPattern.vert_eq, PantsPattern.vert_eq,
        (PantsPattern.localPort_of_localSide_eq_inl _ _ k j h1).1,
        (PantsPattern.localPort_of_localSide_eq_inl _ _ k j h1).2]
    · left
      rw [h1]
  obtain ⟨μ₀, s₀, hμ₀, hs₀, hμf, hsf⟩ := ClosedRealization.exists_mass_signedDist Q.vert hv
    (fun f => if Q.colour f.1 then (-1 : ℝ) else 1) hsg
  have hμ : ∀ c, Continuous fun z => μ₀ c (T.toHomeomorph.symm z) := fun c =>
    (hμ₀ c).comp T.toHomeomorph.symm.continuous
  have hface : ∀ c f x, μ₀ c (T.toHomeomorph.symm (T.faceMap f x)) =
      ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0 := fun c f x => by
    rw [faceMap, Homeomorph.symm_apply_apply, hμf]
  have hrep : ∀ z : S, ∃ f x, T.faceMap f x = z := fun z => by
    obtain ⟨f, x, h⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm z)
    exact ⟨f, x, by rw [faceMap, h, Homeomorph.apply_symm_apply]⟩
  have hsum : ∀ (c c' : Γ), c ≠ c' → ∀ z,
      μ₀ c (T.toHomeomorph.symm z) + μ₀ c' (T.toHomeomorph.symm z) ≤ 1 := by
    intro c c' hcc z
    obtain ⟨f, x, rfl⟩ := hrep z
    rw [hface, hface, ← Finset.sum_add_distrib]
    have h1 : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
    rw [← h1]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ (x : Fin 3 → ℝ) k := x.2.1 k
    by_cases h : Q.vert f k = c
    · rw [if_pos h, if_neg (fun h' => hcc (h.symm.trans h')), add_zero]
    · rw [if_neg h, zero_add]
      split_ifs
      · exact le_rfl
      · exact h0
  have hsgn : ∀ f : P × (Bool ⊕ Fin 3), (if Q.colour f.1 then (-1 : ℝ) else 1) ≠ 0 := fun f => by
    split_ifs <;> norm_num
  have hs : ∀ c f x, 1 / 2 < μ₀ c (T.toHomeomorph.symm (T.faceMap f x)) →
      s₀ c (T.toHomeomorph.symm (T.faceMap f x)) = (if Q.colour f.1 then -1 else 1) *
        (1 - μ₀ c (T.toHomeomorph.symm (T.faceMap f x))) := fun c f x h => by
    have h' : 1 / 2 < μ₀ c (ClosedRealization.mk T.side f x) := by
      rwa [faceMap, Homeomorph.symm_apply_apply] at h
    rw [faceMap, Homeomorph.symm_apply_apply, hsf, min_eq_right (by linarith)]
  refine ⟨fun c z => μ₀ c (T.toHomeomorph.symm z), fun c z => s₀ c (T.toHomeomorph.symm z),
    hface, hs, isClosed_iUnion_of_finite fun c => isClosed_eq (hμ c) continuous_const,
    fun c => isOpen_lt continuous_const (hμ c), fun c c' hcc => ?_, fun c z hz => ?_,
    fun c => ((hs₀ c).comp T.toHomeomorph.symm.continuous).continuousOn, fun c z hz => ?_⟩
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h1 : 1 / 2 < μ₀ c (T.toHomeomorph.symm z) := hz
    have h2 : 1 / 2 < μ₀ c' (T.toHomeomorph.symm z) := hz'
    have := hsum c c' hcc z
    linarith
  · have h1 : μ₀ c (T.toHomeomorph.symm z) = 1 := hz
    change 1 / 2 < μ₀ c (T.toHomeomorph.symm z)
    rw [h1]
    norm_num
  · obtain ⟨f, x, rfl⟩ := hrep z
    have h1 : 1 / 2 < μ₀ c (T.toHomeomorph.symm (T.faceMap f x)) := hz
    change s₀ c (T.toHomeomorph.symm (T.faceMap f x)) = 0 ↔
      μ₀ c (T.toHomeomorph.symm (T.faceMap f x)) = 1
    rw [hs c f x h1, mul_eq_zero, or_iff_right (hsgn f), sub_eq_zero, eq_comm]

end PuncturedIdealTriangulation

end Surface
