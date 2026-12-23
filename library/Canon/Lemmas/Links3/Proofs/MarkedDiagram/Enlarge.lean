import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Tails
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Window

/-!
# Enlarging the disc of a local change

The arcs that the closed disc of a disc chart contains of a marked diagram may touch its boundary,
and may leave it tangentially.  If the ends of the arcs are different points, the disc lies in a
slightly larger one, the unit disc of a window, which the diagram enters and leaves only once on
each arc and at no crossing, and which contains no new crossings.

## Main definitions and results

* `Published3.Links.MarkedDiagram.exists_isWindowChart_star`: star-shaped discs are discs.
* `Published3.Links.MarkedDiagram.HasArcs`: what a disc contains of a diagram.
* `Published3.Links.MarkedDiagram.exists_isWidened`: the larger disc.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
open SharedLemmasB.PlaneDiagram (coordPair)
open Diagram.MarkedDiagram (IsDiscChart disc)
open Skein.SignedHeight (mem_disc_iff)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- **Star-shaped discs.**  For a disc chart onto the plane and a positive smooth function `ρ` there
is another one, of the same handedness, whose closed disc is given by `‖v‖ ≤ 1 + ρ (direction v)` in
the first chart. -/
theorem exists_isWindowChart_star (hE : Module.finrank ℝ E = 2) (he : IsDiscChart J e)
    (ht : e.target = univ) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ y, 0 < ρ y) :
    ∃ φ e', Canon.IsSurfaceWindow J φ ∧ IsDiscChart J e' ∧ IsWindowChart φ e' ∧
      e'.source = e.source ∧ ∀ y ∈ e.source, e y = starMap ρ (e' y) := by
  obtain ⟨φ₀, hφ₀, h₀⟩ := exists_window_of_isDiscChart hE he ht
  let g : ℝ × ℝ → ℝ × ℝ := coordPair ∘ starMap ρ ∘ coordPair.symm
  have hg : ContDiff ℝ ∞ g :=
    coordPair.contDiff.comp ((contDiff_starMap hρ hpos).comp coordPair.symm.contDiff)
  have hg' : ∀ z, Injective (fderiv ℝ g z) := fun z => by
    rw [coordPair.comp_fderiv, coordPair.symm.comp_right_fderiv]
    exact coordPair.injective.comp ((LinearMap.equivOfDetNeZero _
      (det_fderiv_starMap_pos hρ hpos _).ne').injective.comp coordPair.symm.injective)
  have hφ : Canon.IsSurfaceWindow J (φ₀ ∘ g) := by
    refine ⟨hφ₀.1.comp hg.contMDiff, hφ₀.2.1.comp (coordPair.injective.comp
      ((injective_starMap hρ hpos).comp coordPair.symm.injective)), fun z => ⟨(hφ₀.2.2 _).1, ?_⟩⟩
    rw [mfderiv_comp z (hφ₀.1.mdifferentiable (by simp) _)
      (hg.contMDiff.mdifferentiable (by simp) z), mfderiv_eq_fderiv]
    exact (hφ₀.2.2 _).2.comp (hg' z)
  obtain ⟨e', he', h'⟩ := exists_isWindowChart_of_window hE hφ
  have hsymm : ∀ v, e'.symm v = e.symm (starMap ρ v) := fun v => by
    rw [h'.symm_apply, h₀.symm_apply]
    show φ₀ (coordPair (starMap ρ (coordPair.symm (coordPair v)))) = _
    rw [coordPair.symm_apply_apply]
  have hsrc : e'.source = e.source := by
    rw [← e'.symm_image_target_eq_source, ← e.symm_image_target_eq_source, h'.target_eq, ht,
      image_univ, image_univ, show (e'.symm : EuclideanSpace ℝ (Fin 2) → F) =
        e.symm ∘ starMap ρ from funext hsymm, (surjective_starMap hρ hpos).range_comp]
  refine ⟨_, e', hφ, he', h', hsrc, fun y hy => ?_⟩
  have h1 : e (e.symm (starMap ρ (e' y))) = starMap ρ (e' y) := e.right_inv (ht ▸ mem_univ _)
  rwa [← hsymm, e'.left_inv (hsrc.symm ▸ hy)] at h1

variable {n k : ℕ}

section Arcs

variable (α : Canon.DiagramArc n)

/-- The parameter at the distance `t` beyond one of the two ends of an arc. -/
def beyond (b : Bool) (t : ℝ) : ℝ := bif b then α.finish + t else α.start - t

/-- The parameters of the component of an arc that are not on it form the complementary arc. -/
lemma not_contains_iff {p : Fin n × ℝ} (hp : p.1 = α.component) :
    ¬ α.Contains p ↔ ∃ l : ℤ, p.2 + l ∈ Ioo α.finish (α.start + 1) := by
  constructor
  · intro h
    have h1 := Int.floor_le (p.2 - α.start)
    have h2 := Int.lt_floor_add_one (p.2 - α.start)
    refine ⟨-⌊p.2 - α.start⌋, ?_, ?_⟩ <;> push_cast
    · by_contra h3
      exact h ⟨hp, -⌊p.2 - α.start⌋, by push_cast; constructor <;> linarith⟩
    · linarith
  · rintro ⟨l, hl⟩ ⟨-, m, hm⟩
    have h1 : (0 : ℝ) < l - m ∧ (l : ℝ) - m < 1 :=
      ⟨by linarith [hl.1, hm.2], by linarith [hl.2, hm.1]⟩
    have h2 : 0 < l - m ∧ l - m < 1 := by exact_mod_cast h1
    omega

/-- The parameters that are not on an arc form an open set. -/
lemma isOpen_not_contains (i : Fin n) : IsOpen {s | ¬ α.Contains (i, s)} := by
  by_cases hi : i = α.component
  · simp_rw [not_contains_iff α (p := (i, _)) hi, ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_Ioo.preimage (by fun_prop)
  · convert isOpen_univ
    exact eq_univ_of_forall fun s h => hi h.1

/-- The ends of an arc are on it. -/
lemma beyond_zero_mem_Icc (b : Bool) : beyond α b 0 ∈ Icc α.start α.finish := by
  have := α.start_lt
  cases b <;> simp [beyond, this.le]

/-- The ends of an arc are on it. -/
lemma contains_beyond_zero (b : Bool) : α.Contains (α.component, beyond α b 0) :=
  ⟨rfl, 0, by simpa using beyond_zero_mem_Icc α b⟩

/-- The parameters just beyond an end of an arc are not on it. -/
lemma eventually_not_contains_beyond (b : Bool) :
    ∀ᶠ t in 𝓝[>] 0, ¬ α.Contains (α.component, beyond α b t) := by
  have h1 : 0 < α.start + 1 - α.finish := by linarith [α.finish_lt]
  filter_upwards [Ioo_mem_nhdsGT h1] with t ht
  rw [not_contains_iff α rfl]
  cases b
  · refine ⟨1, ?_, ?_⟩ <;> simp only [beyond, cond_false, Int.cast_one] <;> linarith [ht.1, ht.2]
  · refine ⟨0, ?_, ?_⟩ <;> simp only [beyond, cond_true, Int.cast_zero] <;> linarith [ht.1, ht.2]

end Arcs

/-- The closed disc of the chart `e` contains of the diagram exactly the given disjoint arcs. -/
structure HasArcs (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (D : Diagram.MarkedDiagram J F n) (arc : Fin k → Canon.DiagramArc n) : Prop where
  mem_iff : ∀ p : Fin n × ℝ, D p.1 (angle p.2) ∈ disc e ↔ ∃ m, (arc m).Contains p
  disjoint : ∀ m m' p, (arc m).Contains p → (arc m').Contains p → m = m'

/-- The diagram beyond an end of an arc, read in a chart. -/
def tail (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (D : Diagram.MarkedDiagram J F n)
    (arc : Fin k → Canon.DiagramArc n) (x : Fin k × Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  e (D (arc x.1).component (angle (beyond (arc x.1) x.2 t)))

namespace HasArcs

variable {D : Diagram.MarkedDiagram J F n} {arc : Fin k → Canon.DiagramArc n}

/-- The diagram just beyond an end of an arc is not in the disc. -/
lemma eventually_notMem_disc (h : HasArcs e D arc) (x : Fin k × Bool) :
    ∀ᶠ t in 𝓝[>] 0, D (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∉ disc e := by
  have hc : Continuous (beyond (arc x.1) x.2) := by
    cases x.2
    · exact continuous_const.sub continuous_id
    · exact continuous_const.add continuous_id
  have h1 : ∀ m, ∀ᶠ t in 𝓝[>] 0,
      ¬ (arc m).Contains ((arc x.1).component, beyond (arc x.1) x.2 t) := fun m => by
    by_cases hm : m = x.1
    · rw [hm]
      exact eventually_not_contains_beyond _ _
    · exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        ((isOpen_not_contains (arc m) (arc x.1).component).mem_nhds fun h' =>
          hm (h.disjoint _ _ _ h' (contains_beyond_zero _ _))))
  filter_upwards [eventually_all.2 h1] with t ht hmem
  obtain ⟨m, hm⟩ := (h.mem_iff (_, _)).1 hmem
  exact ht m hm

/-- The diagram beyond the ends of the arcs, followed for a short time, stays outside the disc. -/
lemma exists_isTail (he : IsDiscChart J e) (h : HasArcs e D arc) :
    ∃ δ > 0, ∀ x, IsTail δ (tail e D arc x) ∧
      ∀ t ∈ Icc 0 δ, D (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∈ e.source := by
  let y : Fin k × Bool → ℝ → F := fun x t =>
    D (arc x.1).component (angle (beyond (arc x.1) x.2 t))
  have hb : ∀ x : Fin k × Bool, ContDiff ℝ ∞ fun t => angle (beyond (arc x.1) x.2 t) := fun x => by
    simp only [angle, beyond]
    cases x.2
    · exact contDiff_const.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_const.mul (contDiff_const.add contDiff_id)
  have hy : ∀ x, Continuous (y x) := fun x => (D.contMDiff _).continuous.comp (hb x).continuous
  have h0 : ∀ x, y x 0 ∈ disc e := fun x =>
    (h.mem_iff (_, _)).2 ⟨x.1, contains_beyond_zero _ _⟩
  have hs : ∀ x, ∀ᶠ t in 𝓝[>] 0, y x t ∉ disc e ∧ y x t ∈ e.source := fun x =>
    (h.eventually_notMem_disc x).and (nhdsWithin_le_nhds ((hy x).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds ((mem_disc_iff he.2.2).1 (h0 x)).1)))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_all.2 hs)
  have hsrc : ∀ x, ∀ t ∈ Icc 0 δ, y x t ∈ e.source := fun x t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact ((mem_disc_iff he.2.2).1 (h0 x)).1
    · exact (hsub ⟨h1, ht.2⟩ x).2
  have hlt : ∀ x, ∀ t ∈ Ioc 0 δ, 1 < ‖e (y x t)‖ := fun x t ht => by
    by_contra h1
    exact (hsub ht x).1 ((mem_disc_iff he.2.2).2 ⟨(hsub ht x).2, not_lt.1 h1⟩)
  have hsm : ∀ x, ∀ t ∈ Icc 0 δ, ContDiffAt ℝ ∞ (tail e D arc x) t := fun x t ht =>
    ContDiffAt.comp (g := fun u => e (D _ u)) t (D.contDiffAt_chart he.1 _ (hsrc x t ht))
      (hb x).contDiffAt
  refine ⟨δ, hδ, fun x => ⟨⟨le_antisymm ((mem_disc_iff he.2.2).1 (h0 x)).2 ?_, hlt x, hsm x, ?_⟩,
    hsrc x⟩⟩
  · refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      ((hsm x 0 ⟨le_rfl, hδ.le⟩).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    exact (hlt x t ht).le
  · have h1 : HasDerivAt (fun t => angle (beyond (arc x.1) x.2 t))
        (2 * Real.pi * bif x.2 then 1 else -1) 0 := by
      simp only [angle, beyond]
      cases x.2
      · exact ((hasDerivAt_id (0 : ℝ)).const_sub _).const_mul _
      · exact ((hasDerivAt_id (0 : ℝ)).const_add _).const_mul _
    have hs0 := hsrc x 0 ⟨le_rfl, hδ.le⟩
    have h2 : HasDerivAt (tail e D arc x) _ 0 := HasDerivAt.scomp (g₁ := fun u => e (D _ u)) 0
      ((D.contDiffAt_chart he.1 _ hs0).differentiableAt (by simp)).hasDerivAt h1
    rw [h2.deriv]
    refine smul_ne_zero (mul_ne_zero (by positivity) ?_) (D.deriv_chart_ne_zero he.1 he.2.1 _ hs0)
    cases x.2 <;> norm_num

/-- The part of the diagram that is away from the arcs stays outside a larger disc. -/
lemma exists_far (ht : e.target = univ) (h : HasArcs e D arc) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, ∀ p : Fin n × ℝ, D p.1 (angle p.2) ∈ e.source →
      ‖e (D p.1 (angle p.2))‖ ≤ 1 + ε → ∃ m, p.1 = (arc m).component ∧
        ∃ l : ℤ, p.2 + l ∈ Ioo ((arc m).start - δ) ((arc m).finish + δ) := by
  have := D.t2Space
  let N : Fin n → Set ℝ := fun i => {s | ∃ m, i = (arc m).component ∧
    ∃ l : ℤ, s + l ∈ Ioo ((arc m).start - δ) ((arc m).finish + δ)}
  have hN : ∀ i, IsOpen (N i) := fun i => by
    simp only [N, ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun m => isOpen_const.inter
      (isOpen_iUnion fun l => isOpen_Ioo.preimage (by fun_prop))
  let K : Set F := ⋃ i, (fun s => D i (angle s)) '' (Icc 0 1 \ N i)
  have hK : IsClosed K := (isCompact_iUnion fun i => (isCompact_Icc.diff (hN i)).image
    ((D.contMDiff i).continuous.comp contMDiff_angle.continuous)).isClosed
  have hsymm : Continuous e.symm := continuousOn_univ.1 (ht ▸ e.continuousOn_symm)
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_cthickening_subset_open (hK.preimage hsymm).isOpen_compl fun v hv hvK => by
      obtain ⟨i, s, hs, hsv⟩ := mem_iUnion.1 hvK
      obtain ⟨m, hm, l, hl⟩ := (h.mem_iff (i, s)).1 ⟨v, hv, hsv.symm⟩
      exact hs.2 ⟨m, hm, l, by linarith [hl.1], by linarith [hl.2]⟩
  rw [cthickening_closedBall hε.le zero_le_one] at hsub
  refine ⟨ε, hε, fun p hp hpe => ?_⟩
  by_contra hcon
  refine hsub (mem_closedBall_zero_iff.2 (hpe.trans_eq (add_comm _ _))) ?_
  show e.symm (e (D p.1 (angle p.2))) ∈ K
  rw [e.left_inv hp]
  refine mem_iUnion.2 ⟨p.1, Int.fract p.2, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · rintro ⟨m, hm, l, hl⟩
    exact hcon ⟨m, hm, l - ⌊p.2⌋, by rw [Int.fract] at hl; push_cast; convert hl using 1; ring⟩
  · refine apply_congr D (sameParam_angle.2 ⟨rfl, ⌊p.2⌋, ?_⟩)
    simp

end HasArcs

/-- A parameter near an arc is on the arc or just beyond one of its ends. -/
lemma mem_or_eq_beyond {α : Canon.DiagramArc n} {τ : Bool → ℝ} {s : ℝ}
    (hs : s ∈ Icc (α.start - τ false) (α.finish + τ true)) :
    s ∈ Icc α.start α.finish ∨ ∃ b, ∃ t ∈ Ioc 0 (τ b), s = beyond α b t := by
  rcases lt_or_ge s α.start with h1 | h1
  · exact .inr ⟨false, α.start - s, ⟨by linarith, by linarith [hs.1]⟩, by simp [beyond]⟩
  · rcases le_or_gt s α.finish with h2 | h2
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨true, s - α.finish, ⟨by linarith, by linarith [hs.2]⟩, by simp [beyond]⟩

/-- A parameter near an end of an arc is on the enlarged arc. -/
lemma beyond_mem_Icc {α : Canon.DiagramArc n} {τ : Bool → ℝ} (hτ : ∀ b, 0 < τ b) {b : Bool} {t : ℝ}
    (ht : t ∈ Ioc 0 (τ b)) : beyond α b t ∈ Icc (α.start - τ false) (α.finish + τ true) := by
  have h1 := hτ true
  have h2 := hτ false
  have h3 := α.start_lt
  cases b <;> constructor <;> simp only [beyond, cond_true, cond_false] <;> linarith [ht.1, ht.2]

/-- The curves of two diagrams are the same off the given open arcs. -/
def AgreeOff (arc : Fin k → Canon.DiagramArc n) (D D' : Diagram.MarkedDiagram J F n) : Prop :=
  ∀ p : Fin n × ℝ, (∀ m, ¬ (arc m).ContainsInterior p) → D' p.1 (angle p.2) = D p.1 (angle p.2)

variable {D D' : Diagram.MarkedDiagram J F n} {arc : Fin k → Canon.DiagramArc n}

/-- A diagram that is changed on the arcs only is the same beyond their ends. -/
lemma AgreeOff.beyond_eq (h : HasArcs e D arc) (hag : AgreeOff arc D D') {x : Fin k × Bool} {t : ℝ}
    (hx : D (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∉ disc e) :
    D' (arc x.1).component (angle (beyond (arc x.1) x.2 t)) =
      D (arc x.1).component (angle (beyond (arc x.1) x.2 t)) :=
  hag (_, _) fun m hm =>
    hx ((h.mem_iff (_, _)).2 ⟨m, hm.1, hm.2.imp fun _ h => Ioo_subset_Icc_self h⟩)

/-- **No new crossings.**  If the diagram does not cross itself just beyond the ends of the arcs,
then a diagram that is changed on the arcs only has no other crossings on the arcs enlarged a
little. -/
lemma mem_arc_or_eq (he : IsDiscChart J e) (h : HasArcs e D arc) (h' : HasArcs e D' arc)
    (hag : AgreeOff arc D D') {δ : ℝ} (htail : ∀ x, IsTail δ (tail e D arc x))
    (hsep : ∀ x y, ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
      tail e D arc x s = tail e D arc y t → x = y ∧ s = t)
    {τ : Fin k × Bool → ℝ} (hτ : ∀ x, τ x ≤ δ) {m m' : Fin k} {s s' : ℝ}
    (hs : s ∈ Icc ((arc m).start - τ (m, false)) ((arc m).finish + τ (m, true)))
    (hs' : s' ∈ Icc ((arc m').start - τ (m', false)) ((arc m').finish + τ (m', true)))
    (heq : D' (arc m).component (angle s) = D' (arc m').component (angle s')) :
    s ∈ Icc (arc m).start (arc m).finish ∧ s' ∈ Icc (arc m').start (arc m').finish ∨
      m = m' ∧ s = s' := by
  have hnot : ∀ x, ∀ t ∈ Ioc 0 (τ x),
      D (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∉ disc e := fun x t ht hmem =>
    (((mem_disc_iff he.2.2).1 hmem).2).not_gt ((htail x).one_lt_norm t ⟨ht.1, ht.2.trans (hτ x)⟩)
  have hold : ∀ m, ∀ s ∈ Icc (arc m).start (arc m).finish,
      D' (arc m).component (angle s) ∈ disc e := fun m s hs =>
    (h'.mem_iff (_, s)).2 ⟨m, rfl, 0, by simpa using hs⟩
  rcases mem_or_eq_beyond (τ := fun b => τ (m, b)) hs with h1 | ⟨b, t, ht, rfl⟩ <;>
    rcases mem_or_eq_beyond (τ := fun b => τ (m', b)) hs' with h2 | ⟨b', t', ht', rfl⟩
  · exact .inl ⟨h1, h2⟩
  · refine (hnot (m', b') t' ht' ?_).elim
    rw [← hag.beyond_eq h (hnot (m', b') t' ht'), ← heq]
    exact hold m s h1
  · refine (hnot (m, b) t ht ?_).elim
    rw [← hag.beyond_eq h (hnot (m, b) t ht), heq]
    exact hold m' s' h2
  · rw [hag.beyond_eq h (hnot (m, b) t ht), hag.beyond_eq h (hnot (m', b') t' ht')] at heq
    obtain ⟨h3, rfl⟩ := hsep (m, b) (m', b') t ⟨ht.1.le, ht.2.trans (hτ _)⟩ t'
      ⟨ht'.1.le, ht'.2.trans (hτ _)⟩ (congrArg e heq)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
    exact .inr ⟨rfl, rfl⟩

/-- The window `φ` and the arcs `arc'` are at least as large as the disc of the chart `e` and the
arcs `arc`; the diagram `D` meets the window exactly in the arcs `arc'`, which have the crossings of
the arcs `arc` only, and in the disc the same branches are above. -/
structure IsWidened (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (arc arc' : Fin k → Canon.DiagramArc n) (φ : ℝ × ℝ → F) [IsManifold J ∞ F] [T2Space F]
    (D : Diagram.MarkedDiagram J F n) : Prop where
  hasArcs : HasArcs e D arc
  component_eq : ∀ m, (arc' m).component = (arc m).component
  start_le : ∀ m, (arc' m).start ≤ (arc m).start
  finish_le : ∀ m, (arc m).finish ≤ (arc' m).finish
  meetsWindowIn : (toPair D).MeetsWindowIn φ arc'
  mem_or_eq : ∀ m m' s s', s ∈ Icc (arc' m).start (arc' m).finish →
    s' ∈ Icc (arc' m').start (arc' m').finish →
      D (arc m).component (angle s) = D (arc m').component (angle s') →
        s ∈ Icc (arc m).start (arc m).finish ∧ s' ∈ Icc (arc m').start (arc m').finish ∨
          m = m' ∧ s = s'
  isAboveIn_iff : ∀ p q : Fin n × ℝ, D p.1 (angle p.2) ∈ disc e →
    D p.1 (angle p.2) = D q.1 (angle q.2) → ¬ Canon.SameParam p q →
      ((toPair D).IsAboveIn φ p q ↔ D.OverIn e p.1 (angle p.2) q.1 (angle q.2))

/-- **Enlarging the disc of a local change.** -/
theorem exists_isWidened [IsManifold J ∞ F] [T2Space F] (he : IsDiscChart J e) (h : HasArcs e D arc)
    (hinj : Injective fun x : Fin k × Bool =>
      D (arc x.1).component (angle (beyond (arc x.1) x.2 0))) :
    ∃ (φ : ℝ × ℝ → F) (arc' : Fin k → Canon.DiagramArc n),
      ∀ D' : Diagram.MarkedDiagram J F n, HasArcs e D' arc → AgreeOff arc D D' →
        IsWidened e arc arc' φ D' := by
  have hE := D.finrank_eq_two'
  obtain ⟨e₁, he₁, ht₁, hdisc, hsub, hover⟩ := exists_isDiscChart_target_eq_univ he
  have h₁ : HasArcs e₁ D arc := ⟨fun p => hdisc ▸ h.mem_iff p, h.disjoint⟩
  obtain ⟨δ₁, hδ₁, htail⟩ := h₁.exists_isTail he₁
  obtain ⟨δ, hδ, hle, hsep, hrad⟩ := exists_radius hδ₁ (fun x => (htail x).1) fun x y hxy =>
    hinj (e₁.injOn ((htail x).2 0 ⟨le_rfl, hδ₁.le⟩) ((htail y).2 0 ⟨le_rfl, hδ₁.le⟩) hxy)
  obtain ⟨ε, hε, hfar⟩ := h₁.exists_far ht₁ hδ
  obtain ⟨ρ, τ, hρ, hρb, hτ⟩ := hrad ε hε
  obtain ⟨φ, e₂, hφ, he₂, hφe₂, hsrc, hstar⟩ :=
    exists_isWindowChart_star hE he₁ ht₁ hρ fun y => (hρb y).1
  have htail' : ∀ x, IsTail δ (tail e₁ D arc x) := fun x => ⟨(htail x).1.norm_start,
    fun t ht => (htail x).1.one_lt_norm t ⟨ht.1, ht.2.trans hle⟩,
    fun t ht => (htail x).1.contDiffAt t ⟨ht.1, ht.2.trans hle⟩, (htail x).1.deriv_ne_zero⟩
  have key : ∀ D' : Diagram.MarkedDiagram J F n, HasArcs e D' arc → AgreeOff arc D D' →
      ∀ m m' s s', s ∈ Icc ((arc m).start - τ (m, false)) ((arc m).finish + τ (m, true)) →
        s' ∈ Icc ((arc m').start - τ (m', false)) ((arc m').finish + τ (m', true)) →
          D' (arc m).component (angle s) = D' (arc m').component (angle s') →
            s ∈ Icc (arc m).start (arc m).finish ∧ s' ∈ Icc (arc m').start (arc m').finish ∨
              m = m' ∧ s = s' := fun D' h' hag m m' s s' hs hs' =>
    mem_arc_or_eq he₁ h₁ ⟨fun p => hdisc ▸ h'.mem_iff p, h.disjoint⟩ hag htail' hsep
      (fun x => (hτ x).1.2.le) hs hs'
  have hpos : ∀ x, 0 < τ x := fun x => (hτ x).1.1
  let arc' : Fin k → Canon.DiagramArc n := fun m =>
    { component := (arc m).component
      start := (arc m).start - τ (m, false)
      finish := (arc m).finish + τ (m, true)
      start_lt := by linarith [hpos (m, false), hpos (m, true), (arc m).start_lt]
      finish_lt := by
        by_contra hcon
        have h1 := hpos (m, false)
        have h2 := hpos (m, true)
        have h3 := (arc m).start_lt
        rcases key D h (fun _ _ => rfl) m m ((arc m).start - τ (m, false))
          ((arc m).start - τ (m, false) + 1) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
          (by rw [angle_add_one, D.periodic]) with h4 | h4
        · linarith [h4.1.1]
        · linarith [h4.2] }
  have hsymm : ∀ v, e₁ (e₂.symm v) = starMap ρ v := fun v => by
    have h2 := e₂.map_target (hφe₂.target_eq ▸ mem_univ v)
    rw [hstar _ (hsrc ▸ h2), e₂.right_inv (hφe₂.target_eq ▸ mem_univ v)]
  have hclosed : ∀ y, y ∈ φ '' Canon.roundDisc 0 1 ↔
      y ∈ e₁.source ∧ ‖e₁ y‖ ≤ 1 + ρ (direction (e₁ y)) := fun y => by
    rw [← hφe₂.disc_eq, mem_disc_iff he₂.2.2, hsrc]
    refine and_congr_right fun hy => ?_
    rw [hstar y hy, norm_starMap_le_iff hρ fun y => (hρb y).1]
  have hopen : ∀ y, y ∈ φ '' Canon.openRoundDisc 0 1 ↔
      y ∈ e₁.source ∧ ‖e₁ y‖ < 1 + ρ (direction (e₁ y)) := fun y => by
    rw [← hφe₂.image_ball_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hsrc ▸ e₂.map_target (hφe₂.target_eq ▸ mem_univ v), ?_⟩
      rw [hsymm, norm_starMap_lt_iff hρ fun y => (hρb y).1]
      exact mem_ball_zero_iff.1 hv
    · rintro ⟨hy, hlt⟩
      rw [hstar y hy, norm_starMap_lt_iff hρ fun y => (hρb y).1] at hlt
      exact ⟨e₂ y, mem_ball_zero_iff.2 hlt, e₂.left_inv (hsrc ▸ hy)⟩
  refine ⟨φ, arc', fun D' h' hag => ⟨h', fun m => rfl, fun m => sub_le_self _ (hpos _).le,
    fun m => le_add_of_nonneg_right (hpos _).le, ?_, key D' h' hag, fun p q hp hpq hne => ?_⟩⟩
  · have hsame : ∀ (p : Fin n × ℝ) (m : Fin k) (l : ℤ), p.1 = (arc m).component →
        D' (arc m).component (angle (p.2 + l)) = D' p.1 (angle p.2) := fun p m l hm =>
      apply_congr D' (sameParam_angle.2 ⟨hm.symm, -l, by push_cast; ring⟩)
    have hold : ∀ m, ∀ s ∈ Icc (arc m).start (arc m).finish,
        D' (arc m).component (angle s) ∈ φ '' Canon.openRoundDisc 0 1 := fun m s hs => by
      have h1 : D' (arc m).component (angle s) ∈ disc e₁ :=
        hdisc ▸ (h'.mem_iff (_, s)).2 ⟨m, rfl, 0, by simpa using hs⟩
      obtain ⟨h2, h3⟩ := (mem_disc_iff he₁.2.2).1 h1
      exact (hopen _).2 ⟨h2, h3.trans_lt (lt_add_of_pos_right _ (hρb _).1)⟩
    have hin : ∀ x, ∀ t ∈ Ioc 0 δ,
        (D' (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∈ φ '' Canon.roundDisc 0 1 ↔
          t ≤ τ x) ∧ (D' (arc x.1).component (angle (beyond (arc x.1) x.2 t)) ∈
            φ '' Canon.openRoundDisc 0 1 ↔ t < τ x) := fun x t ht => by
      have h1 := (htail x).2 t ⟨ht.1.le, ht.2.trans hle⟩
      rw [hag.beyond_eq h₁ fun hmem => (((mem_disc_iff he₁.2.2).1 hmem).2).not_gt
        ((htail' x).one_lt_norm t ht), hclosed, hopen, and_iff_right h1, and_iff_right h1]
      exact ((hτ x).2 t ⟨ht.1.le, ht.2⟩).symm
    have hround : Canon.openRoundDisc 0 1 ⊆ Canon.roundDisc 0 1 := fun _ hz =>
      mem_ofPred.2 (mem_ofPred.1 hz).le
    have hmem : ∀ p : Fin n × ℝ, D' p.1 (angle p.2) ∈ φ '' Canon.roundDisc 0 1 ↔
        ∃ m, (arc' m).Contains p := fun p => by
      constructor
      · intro hp
        by_cases hint : ∃ m, (arc m).ContainsInterior p
        · obtain ⟨m, hm, l, hl⟩ := hint
          exact ⟨m, hm, l, by linarith [hl.1, hpos (m, false)], by linarith [hl.2, hpos (m, true)]⟩
        · obtain ⟨h1, h2⟩ := (hclosed _).1 hp
          rw [hag p (not_exists.1 hint)] at h1 h2
          obtain ⟨m, hm, l, hl⟩ := hfar p h1 (h2.trans (by linarith [(hρb (direction
            (e₁ (D p.1 (angle p.2))))).2]))
          refine ⟨m, hm, l, ?_⟩
          rcases mem_or_eq_beyond (τ := fun _ => δ) ⟨hl.1.le, hl.2.le⟩ with h3 | ⟨b, t, ht, h3⟩
          · exact ⟨by linarith [h3.1, hpos (m, false)], by linarith [h3.2, hpos (m, true)]⟩
          · rw [h3]
            refine beyond_mem_Icc (τ := fun b => τ (m, b)) (fun b => hpos _) ⟨ht.1, ?_⟩
            rw [← (hin (m, b) t ht).1, ← h3, hsame p m l hm]
            exact hp
      · rintro ⟨m, hm, l, hl⟩
        rw [← hsame p m l hm]
        rcases mem_or_eq_beyond (τ := fun b => τ (m, b)) hl with h3 | ⟨b, t, ht, h3⟩
        · exact image_mono hround (hold m _ h3)
        · rw [h3]
          exact (hin (m, b) t ⟨ht.1, ht.2.trans (hτ _).1.2.le⟩).1.2 ht.2
    refine ⟨hφ, hmem, ?_, fun m => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
    · rintro m m' p ⟨hm, l, hl⟩ ⟨hm', l', hl'⟩
      rcases key D' h' hag m m' _ _ hl hl' ((hsame p m l hm).trans (hsame p m' l' hm').symm) with
        h3 | h3
      · exact h.disjoint m m' p ⟨hm, l, h3.1⟩ ⟨hm', l', h3.2⟩
      · exact h3.1
    · rcases mem_or_eq_beyond (τ := fun b => τ (m, b)) ⟨hs.1.le, hs.2.le⟩ with h3 | ⟨b, t, ht, rfl⟩
      · exact hold m s h3
      · refine (hin (m, b) t ⟨ht.1, ht.2.trans (hτ _).1.2.le⟩).2.2 (lt_of_le_of_ne ht.2 ?_)
        rintro rfl
        cases b
        · exact hs.1.ne rfl
        · exact hs.2.ne rfl
    · obtain ⟨b, rfl⟩ : ∃ b, s = beyond (arc m) b (τ (m, b)) := by
        rcases hs with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      have ht : τ (m, b) ∈ Ioc 0 δ := ⟨hpos _, (hτ _).1.2.le⟩
      refine ⟨fun h3 => lt_irrefl _ ((hin (m, b) _ ht).2.1 h3), fun q hq => ?_⟩
      have h3 := (hin (m, b) _ ht).1.2 le_rfl
      change D' (arc m).component (angle (beyond (arc m) b (τ (m, b)))) = D' q.1 (angle q.2) at hq
      obtain ⟨m', hm', l, hl⟩ := (hmem q).1 (hq ▸ h3)
      rcases key D' h' hag m m' _ _ (beyond_mem_Icc (τ := fun b => τ (m, b)) (fun b => hpos _)
        ⟨hpos _, le_rfl⟩) hl (hq.trans (hsame q m' l hm').symm) with h4 | ⟨rfl, h4⟩
      · have h5 := hpos (m, b)
        have h6 := h4.1
        cases b <;> simp only [beyond, cond_true, cond_false, mem_Icc] at h6 <;>
          linarith [h6.1, h6.2]
      · exact ⟨hm'.symm, -l, by push_cast; linarith⟩
  · have hp₁ : D' p.1 (angle p.2) ∈ e₁.source := ((mem_disc_iff he₁.2.2).1 (hdisc ▸ hp)).1
    rw [isAboveIn_iff he₂ hφe₂ D' (hsrc ▸ hp₁) hpq hne, ← hover D' hp₁ hpq]
    refine (Skein.SignedHeight.overIn_iff_of_baseSign_eq_one D' ⟨he₂.1, he₂.2.1⟩ ⟨he₁.1, he₁.2.1⟩
      hpq (hsrc ▸ hp₁) hp₁ ?_).symm
    rw [Skein.SignedHeight.baseSign, funext hsymm,
      Real.sign_of_pos (det_fderiv_starMap_pos hρ (fun y => (hρb y).1) _)]

end Published3.Links.MarkedDiagram
