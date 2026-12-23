/-
Diagrams with a torus swept by a loop that moves.
-/
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Models.StatementNotions.Shapes.Compose
import Canon.Models.StatementNotions.Torus.AddClosed
import Canon.Models.StatementNotions.Torus.Loop

/-!
# Moving tori

The torus swept by a loop of pairs may be added to a diagram that the loop avoids.  If the loop
moves smoothly, embedded, with the vector `I` of the disc nowhere tangent and off the diagram, then
the diagrams at all times have equal maps.

## Main definitions and results

* `StatementNotions.IsLoopFamily`: the moving loops.
* `StatementNotions.exists_loopDiagram`: the diagram with the torus.
* `StatementNotions.totalMap_eq_of_loopFamily`: the maps are equal.
-/

open scoped Manifold ContDiff Topology
open Lasagna Lasagna.Shape Metric Set Function Filter

noncomputable section

namespace StatementNotions

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {i : Fin m}
  {K K' : SphereLink} {r : ℝ} {O : Set (ℝ × ℂ)} {S₀ : Shape m}

/-- The diagram `E` has the shape `S₀` in the shell outside the radius `r`, and the open set `O` of
pairs over the component `i` lies in the shell, off the shape. -/
structure IsFree (T : Knot.Tube L) (i : Fin m) (r : ℝ) (O : Set (ℝ × ℂ)) (S₀ : Shape m)
    (E : Diagram (fun _ : Unit => K) K') : Prop where
  /-- The inner radius. -/
  radius : r ∈ Ioo (0 : ℝ) 1
  /-- The ball. -/
  ball_eq : ∀ x, (E.ball ()).toFun x = r • x
  /-- The shape. -/
  hasShape : E.surface.HasShape T S₀
  /-- Its radii are positive. -/
  pos : ∀ j p v, (j, p, v) ∈ S₀ → 0 < p.1
  /-- The vector `I` is not tangent. -/
  re_ne_zero : ∀ j p v, (j, p, v) ∈ S₀ → v.1 = 0 → v.2.re ≠ 0
  /-- The set is open. -/
  isOpen : IsOpen O
  /-- It lies in the open shell. -/
  mem_Ioo : ∀ p ∈ O, p.1 ∈ Ioo r 1
  /-- It misses the shape. -/
  notMem : ∀ p v, (i, p, v) ∈ S₀ → p ∉ O

/-- **A torus added to a diagram.** -/
theorem IsFree.exists_loopDiagram {E : Diagram (fun _ : Unit => K) K'} (h : IsFree T i r O S₀ E)
    {c : ℝ → ℝ × ℂ} (hc : IsLoop c) (hcO : ∀ u, c u ∈ O) :
    ∃ D : Diagram (fun _ : Unit => K) K', (∀ x, (D.ball ()).toFun x = r • x) ∧
      D.surface.HasShape T (S₀ ∪ arc i c univ) := by
  obtain ⟨Z, hZ, hZb⟩ := hc.exists_surface T i
  have hZn : ∀ x ∈ Z.carrier, ‖x‖ ∈ Ioo r 1 := by
    intro x hx
    rw [hZ.carrier_eq] at hx
    obtain ⟨_, _, _, ⟨u, -, a, -, e⟩, t, rfl⟩ := hx
    cases e
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_of_nonneg (hc.pos u).le]
    exact h.mem_Ioo _ (hcO u)
  have hball : ∀ j, Disjoint Z.carrier (E.ball j).image := fun _ => by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    have h1 := (hZn _ hx).1
    rw [h.ball_eq, norm_smul, Real.norm_of_nonneg h.radius.1.le] at h1
    nlinarith [mem_closedBall_zero_iff.1 hp, h.radius.1]
  have hoff : Disjoint E.surface.carrier Z.carrier := disjoint_left.2 fun x hxE hxZ => by
    rw [h.hasShape.carrier_eq] at hxE
    rw [hZ.carrier_eq] at hxZ
    obtain ⟨j, p, v, hs, t, rfl⟩ := hxE
    obtain ⟨_, _, _, ⟨u, -, a, -, e⟩, t', e'⟩ := hxZ
    cases e
    obtain ⟨rfl, h1, h2, -⟩ := eq_of_shellMap_eq T (h.pos j p v hs) (hc.pos u) e'
    have e : c u = p := Prod.ext h1.symm h2.symm
    exact h.notMem p v hs (e ▸ hcO u)
  obtain ⟨D, hDb, hDc, -, hDf, hDn⟩ := exists_addClosed E Z hZb
    (fun x hx => mem_ball_zero_iff.2 (hZn x hx).2) hball hoff
  refine ⟨D, fun x => by rw [hDb]; exact h.ball_eq x, ?_, ?_, ?_⟩
  · rw [hDc, h.hasShape.carrier_eq, hZ.carrier_eq, carrier_union]
  · rw [hDf, h.hasShape.frames_eq, hZ.frames_eq, frames_union]
  · rw [hDn, h.hasShape.normal_eq, hZ.normal_eq, normal_union]

/-- **Moving loops** in a set of pairs. -/
structure IsLoopFamily (O : Set (ℝ × ℂ)) (c : ℝ → ℝ → ℝ × ℂ) : Prop where
  /-- The loops depend smoothly on time and parameter. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2
  /-- They have period `1` at all times. -/
  periodic : ∀ s, Periodic (c s) 1
  /-- They are embedded at the times of `[0, 1]`. -/
  isLoop : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (c s)
  /-- They stay in the set. -/
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, c s u ∈ O

/-- Small motions of a loop extend to perturbations of the identity. -/
theorem IsLoopFamily.exists_displacement {c : ℝ → ℝ → ℝ × ℂ} (h : IsLoopFamily O c)
    (hO : IsOpen O) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (G : ℝ → ℝ × ℂ → ℝ × ℂ) (C : Set (ℝ × ℂ)), ContDiff ℝ ∞ (uncurry G) ∧ (∀ x, G 0 x = 0) ∧
      IsCompact C ∧ C ⊆ O ∧ (∀ q, ∀ x ∉ C, G q x = 0) ∧
      ∀ q u, c s₀ u + G q (c s₀ u) = c (s₀ + q) u := by
  have hcs : Continuous (c s₀) := h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hshift : ∀ s (u : ℝ) (n : ℤ), c s (u + n) = c s u := fun s u n => by
    simpa using (h.periodic s).int_mul n u
  have hmod : ∀ a u : ℝ, ∃ w ∈ Ico a (a + 1), ∃ n : ℤ, u = w + n := fun a u => by
    refine ⟨toIcoMod one_pos a u, toIcoMod_mem_Ico _ _ _, toIcoDiv one_pos a u, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos (α := ℝ)) a u
    rw [zsmul_one] at this
    exact this.symm
  have hK : IsCompact (c s₀ '' univ) := by
    convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcs using 1
    refine subset_antisymm ?_ (image_mono (subset_univ _))
    rintro _ ⟨u, -, rfl⟩
    obtain ⟨w, hw, n, rfl⟩ := hmod 0 u
    exact ⟨w, ⟨hw.1, by linarith [hw.2]⟩, (hshift s₀ w n).symm⟩
  obtain ⟨g, hg, hg0, -, hgc, -⟩ := IsotopyExtension.exists_displacement_field
    (∅ : Set (ℝ × ℂ)) (fun _ : Unit => univ) (fun _ => c) s₀ (fun _ => h.contDiff)
    (by simpa only [iUnion_const] using hK)
    (fun _ u₀ _ ε hε => by
      have hQ : IsCompact (c s₀ '' (Icc (u₀ - 1 / 2) (u₀ - 1 / 2 + 1) \ ball u₀ ε)) :=
        (isCompact_Icc.diff isOpen_ball).image hcs
      refine ⟨_, hQ.isClosed.isOpen_compl.mem_nhds ?_, fun _ v _ hv => ?_⟩
      · rintro ⟨v, ⟨hv, hv'⟩, e⟩
        obtain ⟨n, rfl⟩ := (h.isLoop s₀ hs₀).injective v u₀ e
        have hn1 : (n : ℝ) < 1 := by linarith [hv.2]
        have hn2 : (-1 : ℝ) < n := by linarith [hv.1]
        have h1 : n < 1 := by exact_mod_cast hn1
        have h2 : -1 < n := by exact_mod_cast hn2
        obtain rfl : n = 0 := by omega
        simp [hε] at hv'
      · obtain ⟨w, hw, n, rfl⟩ := hmod (u₀ - 1 / 2) v
        refine ⟨w, ?_, fun s => hshift s w n⟩
        by_contra hw'
        rw [hshift] at hv
        exact hv ⟨w, ⟨Ico_subset_Icc_self hw, by simpa [Real.dist_eq] using hw'⟩, rfl⟩)
    (fun _ u _ => .inl ⟨fun h0 =>
      (h.isLoop s₀ hs₀).re_ne_zero u (by rw [h0]; rfl) (by rw [h0]; rfl), by simp⟩)
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO (by
    rintro _ ⟨u, -, rfl⟩
    exact h.mem s₀ hs₀ u)
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℂ)
    (isOpen_thickening (δ := δ) (E := c s₀ '' univ)).isClosed_compl hK.isClosed
    (disjoint_left.2 fun x hx hx' => hx (self_subset_thickening hδ _ hx'))
  refine ⟨fun q x => f x • g (s₀ + q, x), cthickening δ (c s₀ '' univ),
    (f.contMDiff.contDiff.comp contDiff_snd).smul
      (hg.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)),
    fun x => by simp [hg0], hK.cthickening, hδO, fun q x hx => ?_, fun q u => ?_⟩
  · have : f x = 0 := hf0 fun h' => hx (thickening_subset_cthickening _ _ h')
    simp [this]
  · have e1 : f (c s₀ u) = 1 := hf1 (mem_image_of_mem _ (mem_univ u))
    have e2 : g (s₀ + q, c s₀ u) = c (s₀ + q) u - c s₀ u := hgc (s₀ + q) () u (mem_univ u)
    simp only [e1, e2, one_smul, add_sub_cancel]

/-- Moving loops sweep the moved shapes. -/
theorem map_arc_loop {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} (hΦ : Differentiable ℝ (Φ i))
    {c c' : ℝ → ℝ × ℂ} (hc : Differentiable ℝ c) (h : ∀ u, Φ i (c u) = c' u) :
    Shape.map Φ (arc i c univ) = arc i c' univ := by
  rw [map_arc Φ i c univ hΦ hc]
  exact congrArg (arc i · univ) (funext h)

variable {R : Type w} [CommRing R] {N : ℕ}

/-- Diagrams at near times have equal maps. -/
theorem IsFree.eventually_totalMap_eq (A : Theory.{v} R N) {E : Diagram (fun _ : Unit => K) K'}
    (hE : IsFree T i r O S₀ E) {c : ℝ → ℝ → ℝ × ℂ} (h : IsLoopFamily O c) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 s₀, s ∈ Icc (0 : ℝ) 1 → ∀ D D' : Diagram (fun _ : Unit => K) K',
      (∀ x, (D.ball ()).toFun x = r • x) → (∀ x, (D'.ball ()).toFun x = r • x) →
      D.surface.HasShape T (S₀ ∪ arc i (c s₀) univ) →
      D'.surface.HasShape T (S₀ ∪ arc i (c s) univ) → A.totalMap D' = A.totalMap D := by
  classical
  obtain ⟨G, C, hG, hG0, hC, hCO, hGC, hGc⟩ := h.exists_displacement hE.isOpen hs₀
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    (Manifold.eventually_nnnorm_fderiv_le hG hG0 hC hGC (η := 1 / 2) (by norm_num))
  filter_upwards [ball_mem_nhds s₀ hδ] with s hs hs01 D D' hb hb' hD hD'
  rw [Metric.mem_ball, Real.dist_eq] at hs
  set σ : ℝ → ℝ := fun t => Real.smoothTransition t * (s - s₀)
  have hσ : ∀ t, dist (σ t) 0 < δ := fun t => by
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans_lt hs
  have hσ01 : ∀ t, s₀ + σ t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hs₀.1, mul_nonneg h0 hs01.1,
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs₀.2), mul_nonneg h0 (sub_nonneg.2 hs01.2)]
  have hid : Manifold.IsSupportedFamily (Ioo r 1 ×ˢ (univ : Set ℂ)) fun (_ : ℝ) (x : ℝ × ℂ) => x :=
    ⟨contDiff_snd, fun _ => rfl, ⟨fun _ x => x, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩, ∅,
      isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
  let Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun j t x => if j = i then x + G (σ t) x else x
  have hΦi : ∀ t, Φ i t = fun x => x + G (σ t) x := fun t => funext fun x => if_pos rfl
  have hΦ : ∀ j, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ j) := fun j => by
    by_cases hj : j = i
    · have e : Φ j = fun t x => x + G (σ t) x := funext fun t => funext fun x => if_pos hj
      rw [e]
      exact Manifold.isSupportedFamily_add
        (hG.comp ((((Real.smoothTransition.contDiff.mul contDiff_const).comp contDiff_fst)).prodMk
          contDiff_snd))
        (fun x => by simp [σ, Real.smoothTransition.zero, hG0]) hC
        (fun x hx => ⟨hE.mem_Ioo x (hCO hx), mem_univ _⟩) (fun t x hx => hGC _ x hx)
        fun t => hsmall (hσ t)
    · have e : Φ j = fun _ x => x := funext fun t => funext fun x => if_neg hj
      rw [e]
      exact hid
  have hd : ∀ t, Differentiable ℝ (c t) := fun t =>
    (h.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  -- the diagram stays
  have hfix : ∀ t j p v, (j, p, v) ∈ S₀ → Φ j t p = p ∧ fderiv ℝ (Φ j t) p v = v := by
    intro t j p v hs
    have e : Φ j t =ᶠ[𝓝 p] id := by
      by_cases hj : j = i
      · subst hj
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hp => hE.notMem p v hs (hCO hp)]
          with x hx
        simp only [hΦi, hGC _ x hx, add_zero, id]
      · exact Eventually.of_forall fun x => if_neg hj
    exact ⟨e.self_of_nhds, by rw [e.fderiv_eq, fderiv_id]; rfl⟩
  have hmap : ∀ t, Shape.map (fun j => Φ j t) (S₀ ∪ arc i (c s₀) univ) =
      S₀ ∪ arc i (c (s₀ + σ t)) univ := fun t => by
    rw [Shape.map, image_union]
    congr 1
    · refine (image_congr fun q hq => ?_).trans (image_id S₀)
      obtain ⟨j, p, v⟩ := q
      obtain ⟨e1, e2⟩ := hfix t j p v hq
      exact Prod.ext rfl (Prod.ext e1 e2)
    · exact map_arc_loop (Φ := fun j => Φ j t) (((hΦ i).contDiff t).differentiable (by simp))
        (hd s₀) fun u => by simp only [hΦi, hGc]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  refine A.of_evaluate_eq_of_shapeMove D D' hE.radius.1 (fun p _ => hb p) (fun p _ => hb' p) hD hD'
    hΦ ?_ ?_ ?_ d x
  · rw [hmap 1, show s₀ + σ 1 = s by simp [σ, Real.smoothTransition.one]]
  · rintro j p v (hs | ⟨u, -, a, -, e⟩)
    · exact hE.pos j p v hs
    · cases e
      exact (h.isLoop s₀ hs₀).pos u
  · intro t _ j p v hp hv
    have hm : (j, Φ j t p, fderiv ℝ (Φ j t) p v) ∈ S₀ ∪ arc i (c (s₀ + σ t)) univ :=
      (hmap t).le ⟨(j, p, v), hp, rfl⟩
    rcases hm with hs | ⟨u, -, a, ha, e⟩
    · exact hE.re_ne_zero _ _ _ hs hv
    · simp only [Prod.mk.injEq] at e
      rw [e.2.2] at hv ⊢
      simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, ha.ne', false_or] at hv
      simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
      exact mul_ne_zero ha.ne' ((h.isLoop _ (hσ01 t)).re_ne_zero u hv)

/-- **Moving a torus keeps the map.** -/
theorem IsFree.totalMap_eq_of_loopFamily (A : Theory.{v} R N) {E : Diagram (fun _ : Unit => K) K'}
    (hE : IsFree T i r O S₀ E) {c : ℝ → ℝ → ℝ × ℂ} (h : IsLoopFamily O c)
    (D D' : Diagram (fun _ : Unit => K) K') (hb : ∀ x, (D.ball ()).toFun x = r • x)
    (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    (hD : D.surface.HasShape T (S₀ ∪ arc i (c 0) univ))
    (hD' : D'.surface.HasShape T (S₀ ∪ arc i (c 1) univ)) : A.totalMap D' = A.totalMap D := by
  choose F hFb hF using fun s : Icc (0 : ℝ) 1 =>
    hE.exists_loopDiagram (h.isLoop s.1 s.2) (h.mem s.1 s.2)
  have loc := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hE.eventually_totalMap_eq A h hs
  have hf : IsLocallyConstant fun s => A.totalMap (F s) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually (loc s.1 s.2)] with t ht
      exact ht t.2 _ _ (hFb _) (hFb _) (hF _) (hF _)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rw [(loc 1 h1).self_of_nhds h1 (F ⟨1, h1⟩) D' (hFb _) hb' (hF _) hD',
    ← (loc 0 h0).self_of_nhds h0 D (F ⟨0, h0⟩) hb (hFb _) hD (hF _)]
  exact hf.apply_eq_of_preconnectedSpace ⟨1, h1⟩ ⟨0, h0⟩

end StatementNotions

end
