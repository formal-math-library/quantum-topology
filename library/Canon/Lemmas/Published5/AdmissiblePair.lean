/-
Two isotopic diagrams of one knot in `S² × S¹`, one admissible and one not.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Published5.LinkDiagram

/-!
# An admissible and an inadmissible diagram of a knot

On the torus of two angles the circle `x = 0` and the circle `x = sin y` or `x = π`, with the
basepoints `(π / 2, 0)` and `(π / 2, π)`, give two diagrams of an unknot in `S² × S¹`.  The first is
admissible, since its two bigons get opposite multiplicities, and the second is not, since the
annulus between its circles has no basepoint.  An isotopy of the upper circle off the basepoints
takes the first to the second.

## Main definitions and results

* `Published5.AdmissiblePair.bigonLink`, `Published5.AdmissiblePair.parallelLink`: the diagrams.
* `Published5.AdmissiblePair.isMove_bigonLink`, `Published5.AdmissiblePair.isMove_parallelLink`:
  each is one move away from the other.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.GenusOneDiagrams

namespace Published5.AdmissiblePair

/-- The points with the first angle `π / 2` form a connected set off the upper circles. -/
theorem mem_component {C : Set AngleTorus} (h : ∀ q : AngleTorus, q.1 = Circle.exp (π / 2) → q ∉ C)
    (u v : Circle) : AngleTorus.mk (Circle.exp (π / 2)) u ∈
      connectedComponentIn Cᶜ (AngleTorus.mk (Circle.exp (π / 2)) v) := by
  refine ((isPreconnected_univ (α := Circle)).image
    (fun t => AngleTorus.mk (Circle.exp (π / 2)) t)
    (AngleTorus.continuous_mk continuous_const continuous_id).continuousOn
    ).subset_connectedComponentIn ⟨v, mem_univ _, rfl⟩ ?_ ⟨u, mem_univ _, rfl⟩
  rintro _ ⟨t, -, rfl⟩
  exact h _ rfl

/-- The points with the first angle `π / 2` lie off the circle `x = sin y`. -/
theorem notMem_upperCurve {q : AngleTorus} (hq : q.1 = Circle.exp (π / 2)) :
    q ∉ ⋃ j, range (TorusBigon.upperCurve j) := fun h => by
  have h' := TorusBigon.mem_circleSet_upper.1 h
  simp only [TorusBigon.angle, hq] at h'
  rw [Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h'
  linarith [(abs_le.1 (TorusBigon.abs_height_le q)).2, Real.pi_gt_three]

/-- The points with the first angle `π / 2` lie off the circles `x = 0` and `x = π`. -/
theorem notMem_longitudeCurve {c : Circle} (hc : Circle.exp (π / 2) ≠ c) {q : AngleTorus}
    (hq : q.1 = Circle.exp (π / 2)) : q ∉ ⋃ j, range (TorusCircles.longitudeCurve c j) := fun h =>
  hc (hq.symm.trans (TorusCircles.mem_longitude.1 h))

/-- The basepoint `(π / 2, π)`. -/
noncomputable def farPoint : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp π)

/-- The admissible diagram: the circles `x = 0` and `x = sin y`. -/
noncomputable def bigonLink : LinkDiagram 1 where
  toPointedDiagram := bigonDiagram
  z _ := farPoint
  component _ := 0
  z_ne_w _ h := exp_pi_ne_one (congrArg Prod.snd h)
  z_notMem _ h := h.elim (notMem_longitudeCurve secondPoint_ne_one rfl) (notMem_upperCurve rfl)
  lower_pair _ := mem_component (fun _ => notMem_longitudeCurve secondPoint_ne_one) _ _
  upper_pair := ⟨1, fun _ => mem_component (fun _ => notMem_upperCurve) _ _,
    fun i j => by simp [Subsingleton.elim i j, Equiv.Perm.SameCycle.refl]⟩
  component_surjective _ := ⟨0, Subsingleton.elim _ _⟩

/-- The inadmissible diagram: the circles `x = 0` and `x = π`. -/
noncomputable def parallelLink : LinkDiagram 1 where
  toPointedDiagram := parallelDiagram
  z _ := farPoint
  component _ := 0
  z_ne_w _ h := exp_pi_ne_one (congrArg Prod.snd h)
  z_notMem _ h := h.elim (notMem_longitudeCurve secondPoint_ne_one rfl)
    (notMem_longitudeCurve secondPoint_ne_exp_pi rfl)
  lower_pair _ := mem_component (fun _ => notMem_longitudeCurve secondPoint_ne_one) _ _
  upper_pair := ⟨1,
    fun _ => mem_component (fun _ => notMem_longitudeCurve secondPoint_ne_exp_pi) _ _,
    fun i j => by simp [Subsingleton.elim i j, Equiv.Perm.SameCycle.refl]⟩
  component_surjective _ := ⟨0, Subsingleton.elim _ _⟩

/-- The first angle of a basepoint is `π / 2`. -/
theorem fst_of_mem_basepoints {q : AngleTorus}
    (h : q ∈ LinkDiagram.basepoints parallelLink ∪ LinkDiagram.basepoints bigonLink) :
    q.1 = Circle.exp (π / 2) := by
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl

/-- The height of the circle `x = sin y` at the time `t` while it straightens and moves down to
`x = -π`. -/
noncomputable def slide (p : ℝ × ℂ) : ℝ := -π * p.1 + (1 - p.1) * p.2.im

theorem contDiff_slide : ContDiff ℝ ∞ slide :=
  (contDiff_const.mul contDiff_fst).add
    ((contDiff_const.sub contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))

/-- The circles between two times form an isotopy off the points with the first angle `π / 2`. -/
theorem isSmoothCircleIsotopy_slide {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1) {avoid : Set AngleTorus}
    (ha : ∀ q ∈ avoid, q.1 = Circle.exp (π / 2)) :
    IsSmoothCircleIsotopy avoid (TorusCross.graph fun q => slide (r 0, q))
      (TorusCross.graph fun q => slide (r 1, q)) := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℂ => slide (r p.1, p.2) :=
    contDiff_slide.comp ((hr.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨fun i p => TorusCross.graph (fun q => slide (r p.1, q)) i p.2,
    fun i => TorusCross.contMDiff_graph_family hd i, rfl, rfl, fun t ht => ⟨fun i =>
      ⟨TorusCross.isSmoothEmbedding_graph (g := fun q => slide (r t, q))
        (hd.comp (contDiff_const.prodMk contDiff_id)) i, disjoint_left.2 ?_⟩,
      fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
  rintro _ ⟨u, rfl⟩ hm
  have h3 := Real.pi_gt_three
  have hu := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  obtain ⟨ht0, ht1⟩ := h t ht
  have h1 : slide (r t, (u : ℂ)) ≤ 1 := by rw [slide]; nlinarith [hu.2]
  have h2 : -π ≤ slide (r t, (u : ℂ)) := by rw [slide]; nlinarith [hu.1]
  exact exp_ne_exp (x := π / 2) (y := slide (r t, (u : ℂ))) (by linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (ha _ hm).symm

/-- The circle `x = 0` stays where it is, off the points with the first angle `π / 2`. -/
theorem isSmoothCircleIsotopy_lower {avoid : Set AngleTorus}
    (ha : ∀ q ∈ avoid, q.1 = Circle.exp (π / 2)) :
    IsSmoothCircleIsotopy avoid TorusBigon.lowerCurve TorusBigon.lowerCurve :=
  ⟨fun i p => TorusBigon.lowerCurve i p.2,
    fun i => (TorusBigon.isSmoothEmbedding_lowerCurve i).contMDiff.comp contMDiff_snd, rfl, rfl,
    fun _ _ => ⟨fun i => ⟨TorusBigon.isSmoothEmbedding_lowerCurve i, disjoint_left.2 (by
      rintro _ ⟨u, rfl⟩ hm
      exact secondPoint_ne_one (ha _ hm).symm)⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩⟩

theorem graph_slide_zero : (TorusCross.graph fun q => slide (0, q)) = TorusBigon.upperCurve := by
  simp only [slide, mul_zero, zero_add, sub_zero, one_mul]
  rfl

theorem graph_slide_one : (TorusCross.graph fun q => slide (1, q)) =
    TorusCircles.longitudeCurve (Circle.exp π) := by
  have he : Circle.exp (-π) = Circle.exp π := Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  funext i u
  simp only [slide, mul_one, sub_self, zero_mul, add_zero, TorusCross.graph, he]
  rfl

/-- The points of the single pair form the same sets in both diagrams. -/
theorem carries_image (c : Fin 1) :
    id '' ((fun _ : Fin 1 => secondPoint) '' {_i | (0 : Fin 1) = c}) =
        (fun _ : Fin 1 => secondPoint) '' {j | (0 : Fin 1) = c ∧ j ∉ (∅ : Set (Fin 1))} ∧
      id '' ((fun _ : Fin 1 => farPoint) '' {_i | (0 : Fin 1) = c}) =
        (fun _ : Fin 1 => farPoint) '' {j | (0 : Fin 1) = c ∧ j ∉ (∅ : Set (Fin 1))} := by
  simp

/-- The first diagram goes to the second one by a move. -/
theorem isMove_bigonLink : bigonLink.IsMove parallelLink := by
  have h := isSmoothCircleIsotopy_slide (r := id) contDiff_id (fun _ h => h)
    (avoid := LinkDiagram.basepoints parallelLink) fun q h => fst_of_mem_basepoints (Or.inl h)
  simp only [id, graph_slide_zero, graph_slide_one] at h
  exact Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) AngleTorus ∞, carries_image, Or.inl
    ⟨isSmoothCircleIsotopy_lower fun q h => fst_of_mem_basepoints (Or.inl h), h⟩⟩)

/-- The second diagram goes to the first one by a move. -/
theorem isMove_parallelLink : parallelLink.IsMove bigonLink := by
  have h := isSmoothCircleIsotopy_slide (r := fun t => 1 - t) (contDiff_const.sub contDiff_id)
    (fun t h => ⟨by linarith [h.2], by linarith [h.1]⟩)
    (avoid := LinkDiagram.basepoints bigonLink) fun q h => fst_of_mem_basepoints (Or.inr h)
  simp only [sub_zero, sub_self, graph_slide_zero, graph_slide_one] at h
  exact Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) AngleTorus ∞, carries_image, Or.inl
    ⟨isSmoothCircleIsotopy_lower fun q h => fst_of_mem_basepoints (Or.inr h), h⟩⟩)

theorem isAdmissible_bigonLink : bigonLink.IsAdmissible := isAdmissible_bigonDiagram

theorem not_isAdmissible_parallelLink : ¬ parallelLink.IsAdmissible :=
  not_isAdmissible_parallelDiagram

end Published5.AdmissiblePair
