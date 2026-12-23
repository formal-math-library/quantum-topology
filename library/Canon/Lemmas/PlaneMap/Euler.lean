import Canon.Lemmas.PlaneMap.Along
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Euler's formula for maps drawn in the plane with straight edges

A combinatorial map with vertex rotation `σ` and edge involution `α` that is drawn in the plane
with straight edges (`PlaneMap.IsDrawing`) has genus zero:

* `PlaneMap.IsDrawing.exists_potential`: every integer weight on the darts that changes sign
  under `α` and adds up to zero around every vertex is the difference, across every edge, of an
  integer function that is constant along the faces;
* `PlaneMap.IsDrawing.euler`: the numbers of vertices, edges, faces and connected components
  satisfy `V + F = E + 2 c`.

The function on the faces is the signed number of crossings of a vertical ray with the edges.  No
form of the Jordan curve theorem is used.
-/

open Filter Topology

namespace PlaneMap

/-- The shear of the plane that moves every point horizontally by `c` times its height. -/
def shear (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + c * p.2, p.2)

theorem shear_neg_shear (c : ℝ) (p : ℝ × ℝ) : shear (-c) (shear c p) = p := by
  refine Prod.ext ?_ rfl
  simp only [shear]
  ring

theorem shear_shear_neg (c : ℝ) (p : ℝ × ℝ) : shear c (shear (-c) p) = p := by
  refine Prod.ext ?_ rfl
  simp only [shear]
  ring

theorem shear_injective (c : ℝ) : Function.Injective (shear c) := fun p q h => by
  rw [← shear_neg_shear c p, h, shear_neg_shear]

theorem shear_sub (c : ℝ) (p q : ℝ × ℝ) : shear c p - shear c q = shear c (p - q) := by
  refine Prod.ext ?_ rfl
  simp only [shear, Prod.fst_sub, Prod.snd_sub]
  ring

theorem cross_shear (c : ℝ) (u v : ℝ × ℝ) : cross (shear c u) (shear c v) = cross u v := by
  simp only [cross, shear]
  ring

theorem ccw3_shear (c : ℝ) (u v w : ℝ × ℝ) :
    Ccw3 (shear c u) (shear c v) (shear c w) ↔ Ccw3 u v w := by
  unfold Ccw3
  rw [cross_shear, cross_shear, cross_shear]

theorem shear_mem_segment {c : ℝ} {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) :
    shear c p ∈ segment ℝ (shear c a) (shear c b) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  refine ⟨s, t, hs, ht, hst, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [shear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [shear, Prod.snd_add, Prod.smul_snd, smul_eq_mul]

/-- For all but finitely many shears, the images of any two different points of a finite family
have different abscissas. -/
theorem exists_shear_generic {X : Type*} [Finite X] (pos : X → ℝ × ℝ) :
    ∃ c : ℝ, ∀ d e, pos d ≠ pos e → (shear c (pos d)).1 ≠ (shear c (pos e)).1 := by
  have hfin : (⋃ p : X × X, {c : ℝ | pos p.1 ≠ pos p.2 ∧
      (shear c (pos p.1)).1 = (shear c (pos p.2)).1}).Finite := by
    refine Set.finite_iUnion fun p => Set.Subsingleton.finite ?_
    rintro c ⟨hne, hc⟩ c' ⟨_, hc'⟩
    simp only [shear] at hc hc'
    by_contra hcc
    apply hne
    have h2 : (pos p.1).2 = (pos p.2).2 := by
      have h3 : (c - c') * ((pos p.1).2 - (pos p.2).2) = 0 := by linear_combination hc - hc'
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (sub_eq_zero.1 h4) hcc
      · exact sub_eq_zero.1 h4
    have h1 : (pos p.1).1 = (pos p.2).1 := by
      rw [h2] at hc
      linarith
    exact Prod.ext h1 h2
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  exact ⟨c, fun d e hde heq => hc (Set.mem_iUnion.2 ⟨(d, e), hde, heq⟩)⟩

namespace IsDrawing

variable {X : Type*} {σ α : Equiv.Perm X} {pos : X → ℝ × ℝ}

/-- A shear of the plane takes a map drawn with straight edges to a map drawn with straight
edges. -/
theorem shear (h : IsDrawing σ α pos) (c : ℝ) : IsDrawing σ α fun d => shear c (pos d) where
  alpha_alpha := h.alpha_alpha
  pos_sigma d := congrArg (PlaneMap.shear c) (h.pos_sigma d)
  sameCycle d e hde := h.sameCycle d e (shear_injective c hde)
  pos_alpha d hd := h.pos_alpha d (shear_injective c hd)
  disjoint d e hed hed' p hp hp' := by
    have h1 := shear_mem_segment (c := -c) hp
    have h2 := shear_mem_segment (c := -c) hp'
    rw [shear_neg_shear, shear_neg_shear] at h1 h2
    rcases h.disjoint d e hed hed' _ h1 h2 with h3 | h3
    · left
      rw [← h3, shear_shear_neg]
    · right
      rw [← h3, shear_shear_neg]
  ccw d e hpos hed heσ := by
    have h1 := h.ccw d e (shear_injective c hpos) hed heσ
    rwa [shear_sub, shear_sub, shear_sub, ccw3_shear]

variable [Fintype X]

open Classical in
/-- The weights of the darts with tail in a given set add up to zero, if the weights add up to
zero around every vertex. -/
theorem sum_ite_mem_eq_zero (h : IsDrawing σ α pos) {z : X → ℤ}
    (hflow : ∀ u : X → ℤ, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0) (s : Set (ℝ × ℝ)) :
    ∑ d, (if pos d ∈ s then z d else 0) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    (hflow (fun d => if pos d ∈ s then 1 else 0) fun d => by rw [h.pos_sigma])
  by_cases hd : pos d ∈ s
  · rw [if_pos hd, if_pos hd, one_mul]
  · rw [if_neg hd, if_neg hd, zero_mul]

/-- The face function of a weight on a map drawn in the plane, when different vertices have
different abscissas. -/
theorem exists_potential_of_generic (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) (z : X → ℤ) (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ u : X → ℤ, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0) :
    ∃ g : X → ℤ, (∀ d, g (σ (α d)) = g d) ∧ ∀ d, z d = g d - g (α d) := by
  have hflow' := h.sum_ite_mem_eq_zero hflow
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d,
      rayCount α pos z (rightPt α pos d ε) - rayCount α pos z (leftPt α pos d ε) = z d :=
    eventually_all.2 fun d => h.eventually_rayCount_right_sub_left hG hz hflow' d
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d,
      rayCount α pos z (leftPt α pos d ε) = rayCount α pos z (rightPt α pos (σ d) ε) :=
    eventually_all.2 fun d => h.eventually_rayCount_left_eq_right hG hz hflow' d
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d,
      rayCount α pos z (rightPt α pos d ε) = rayCount α pos z (leftPt α pos (α d) ε) :=
    eventually_all.2 fun d => h.eventually_rayCount_right_eq_left hG hz hflow' d
  obtain ⟨ε, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨fun d => rayCount α pos z (rightPt α pos d ε), fun d => ?_, fun d => ?_⟩
  · change rayCount α pos z (rightPt α pos (σ (α d)) ε) = rayCount α pos z (rightPt α pos d ε)
    rw [← h2 (α d), ← h3 d]
  · change z d = rayCount α pos z (rightPt α pos d ε) - rayCount α pos z (rightPt α pos (α d) ε)
    rw [h3 (α d), h.alpha_alpha, h1 d]

/-- **Weights on a map drawn in the plane are differences of face functions.** Let a map be
drawn in the plane with straight edges, and let `z` be an integer function on its darts that
changes sign under `α` and whose weighted sum against every integer function that is constant
around the vertices vanishes.  Then there is an integer function `g` on the darts, constant along
every face (every cycle of `σ * α`), with `z d = g d - g (α d)` for every dart `d`. -/
theorem exists_potential (h : IsDrawing σ α pos) (z : X → ℤ) (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ u : X → ℤ, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0) :
    ∃ g : X → ℤ, (∀ d, g (σ (α d)) = g d) ∧ ∀ d, z d = g d - g (α d) := by
  obtain ⟨c, hc⟩ := exists_shear_generic pos
  exact (h.shear c).exists_potential_of_generic
    (fun d e hde => hc d e fun h' => hde (congrArg _ h')) z hz hflow

/-- **Euler's formula for maps drawn in the plane with straight edges.** The numbers `V`, `E`,
`F` of vertices, edges and faces (the orbits of `σ`, `α` and `σ * α`) and the number `c` of
connected components (the orbits of the group generated by `σ` and `α`) of a map drawn in the
plane with straight edges satisfy `V + F = E + 2 c`. -/
theorem euler (h : IsDrawing σ α pos) :
    CombinatorialMapB.numOrbits ({σ} : Set (Equiv.Perm X)) +
        CombinatorialMapB.numOrbits ({σ * α} : Set (Equiv.Perm X)) =
      CombinatorialMapB.numOrbits ({α} : Set (Equiv.Perm X)) +
        2 * CombinatorialMapB.numOrbits ({σ, α} : Set (Equiv.Perm X)) := by
  classical
  refine CombinatorialMapB.euler_of_integer_cycles_coboundaries σ α h.alpha_alpha
    (fun d hd => h.pos_alpha d (by rw [hd])) fun z hz hflow => ?_
  obtain ⟨g, hg1, hg2⟩ := h.exists_potential z hz hflow
  refine ⟨fun d => (g d : ℚ), fun d => congrArg Int.cast (hg1 d), fun d => ?_⟩
  rw [hg2 d, Int.cast_sub]

end IsDrawing

end PlaneMap
