import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Conditions
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamColours
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The colours along the rims of a carving

In a transverse carving each fibre of a slab has one colour, the colour does not change along a
rim off the crossings, and every crossing is joined in each colour on the rim to a point that is
no crossing.

## Main results

* `Canon.Carving.IsTransverse.slab_mem_colour_iff`
* `Canon.Carving.IsTransverse.exists_noncrossing_mem_colour`
* `Canon.Carving.exists_path_rim`
* `Canon.Carving.IsTransverse.arc_colour`, `Canon.Carving.IsTransverse.not_both`: arcs of a rim
  between crossings have one colour, and adjacent ones differ.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A point of the rim of the disc has an arc round it free of a finite set. -/
theorem exists_circleArc {u : closedBall (0 : E2) 1} (hu : ‖(u : E2)‖ = 1)
    {P : Set (closedBall (0 : E2) 1)} (hP : P.Finite) :
    ∃ δ > 0, ∃ c : ℝ → closedBall (0 : E2) 1, Continuous c ∧ (∀ s, ‖(c s : E2)‖ = 1) ∧ c 0 = u ∧
      (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → c s ∉ P) ∧
      c '' Ioo (-δ) δ ∈ 𝓝[{z | ‖(z : E2)‖ = 1}] u := by
  let p : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let w₀ : Circle := ⟨p.symm (u : E2), mem_sphere_zero_iff_norm.2 (by simpa using hu)⟩
  let c : ℝ → closedBall (0 : E2) 1 := fun s =>
    ⟨p ((w₀ * Circle.exp s : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, p.norm_map, Circle.norm_coe]⟩
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = u := Subtype.ext (by
    show p ((w₀ * Circle.exp 0 : Circle) : ℂ) = u
    rw [Circle.exp_zero, mul_one]
    exact p.apply_symm_apply _)
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1
    (((hP.subset sdiff_subset).isClosed : IsClosed (P \ {u})).isOpen_compl.preimage hc) 0
    (fun h => h.2 hc0)
  have hπ := Real.pi_pos
  refine ⟨min ε Real.pi, lt_min hε hπ, c, hc,
    fun s => (p.norm_map _).trans (Circle.norm_coe _), hc0,
    fun s hs hs0 hsP => ?_, ?_⟩
  · refine hεP (show s ∈ ball 0 ε by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (abs_lt.2 hs).trans_le (min_le_left _ _)) ⟨hsP, fun he => hs0 ?_⟩
    have h : Circle.exp s = 1 := by
      have h1 := congrArg (fun z : closedBall (0 : E2) 1 => p.symm (z : E2)) (he.trans hc0.symm)
      simp only [c, LinearIsometryEquiv.symm_apply_apply, Circle.exp_zero, mul_one] at h1
      exact mul_eq_left.1 (Subtype.ext h1 : w₀ * Circle.exp s = w₀)
    have hsπ := abs_lt.1 ((abs_lt.2 hs).trans_le (min_le_right _ _))
    rw [← Circle.arg_exp hsπ.1 hsπ.2.le, h, Circle.coe_one, Complex.arg_one]
  · let f : closedBall (0 : E2) 1 → ℂ := fun z => p.symm (z : E2) / (w₀ : ℂ)
    have hfc : Continuous f := by fun_prop
    have hfu : f u = 1 := div_self (Circle.coe_ne_zero w₀)
    have h1 : ∀ᶠ z in 𝓝 u, |Complex.arg (f z)| < min ε Real.pi := by
      refine ((ContinuousAt.comp (Complex.continuousAt_arg ?_)
        hfc.continuousAt).abs).eventually_lt continuousAt_const ?_
      · rw [hfu]; simp
      · simp [hfu, lt_min hε hπ]
    refine Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin) fun z hz => ?_
    obtain ⟨hzarg, hz1⟩ := hz
    refine ⟨Complex.arg (f z), abs_lt.1 hzarg, Subtype.ext ?_⟩
    have hn : ‖f z‖ = 1 := by
      rw [norm_div, p.symm.norm_map, Circle.norm_coe, div_one]
      exact hz1
    have he : (Circle.exp (Complex.arg (f z)) : ℂ) = f z := by
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I (f z)
    show p ((w₀ : ℂ) * (Circle.exp (Complex.arg (f z)) : ℂ)) = z
    rw [he, mul_div_cancel₀ _ (Circle.coe_ne_zero w₀), p.apply_symm_apply]

namespace Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

theorem isOpen_openBand [T2Space W] : IsOpen (K.band '' {q | |(q.2 : ℝ)| < 1}) :=
  isClosed_compl_iff.1 (isClosed_body (K := K))

/-- The open slabs are open in the body. -/
theorem exists_isOpen_slab_image [T2Space W] (K : Carving W) (i : Fin K.numSlabs)
    {V : Set Slab} (hV : IsOpen V) (hV1 : ∀ w ∈ V, |(w.2 : ℝ)| < 1) :
    ∃ O : Set W, IsOpen O ∧ O ∩ K.body = K.slab i '' V := by
  have hh := K.slabsInBody
  let Z : Set W := (K.balls ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin K.numSlabs)), range (K.slab j)) ∪
    K.slab i '' Vᶜ
  have hZ : IsClosed Z := (hh.isCompact_slabComplement.isClosed.union
    ((toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hh.isEmbedding j).continuous).isClosed)).union
      (hV.isClosed_compl.isCompact.image (hh.isEmbedding i).continuous).isClosed
  refine ⟨Zᶜ, hZ.isOpen_compl, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hyb⟩
    by_contra hyV
    simp only [Z, mem_compl_iff, mem_union, not_or] at hy
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hy.1.1 ⟨hyb, hn⟩)
    obtain rfl : j = i := by_contra fun hji => hy.1.2 (mem_biUnion (x := j) hji (mem_range_self w))
    exact hy.2 ⟨w, fun hw' => hyV ⟨w, hw', rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, hh.range_subset i (mem_range_self w)⟩
    rintro ((h | h) | ⟨w', hw', h⟩)
    · exact h.2 ((slab_mem_iUnion_slabInterior_iff hh.isEmbedding hh.disjoint).2 (hV1 w hw))
    · obtain ⟨j, hj, w', h⟩ := mem_iUnion₂.1 h
      exact hj (slab_apply_eq hh.isEmbedding hh.disjoint h).1
    · obtain rfl := (hh.isEmbedding i).injective h
      exact hw' hw

variable {K} [T2Space W]

/-- A colour and the other cover the rims and meet in the seam, and next to a crossing the colour
is on the rim without the other. -/
private theorem exists_other_colour (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) :
    ∃ B : Set W, IsClosed X ∧ IsClosed B ∧ X ∪ B = K.outer ∪ K.bandSides ∧ X ∩ B = K.seam ∧
      ∀ i, ∀ z ∈ K.crossings i,
        K.slab i (z, bandMiddle) ∈ closure (K.rim i bandMiddle \ B) := by
  have h := fun i z (hz : z ∈ K.crossings i) =>
    ht.mem_closure_rim_sdiff hz (t := bandMiddle) (by simp)
  rcases hX with rfl | rfl
  · exact ⟨K.bandSides, isClosed_outer, isClosed_bandSides, rfl, outer_inter_bandSides,
      fun i z hz => (h i z hz).1⟩
  · exact ⟨K.outer, isClosed_bandSides, isClosed_outer, union_comm _ _, bandSides_inter_outer,
      fun i z hz => (h i z hz).2⟩

/-- A path in the rims that avoids the seam keeps its colour. -/
theorem IsTransverse.mem_colour_of_preconnected (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {g : T → W} (hg : Continuous g) (hF : ∀ s, g s ∈ K.outer ∪ K.bandSides)
    (hs : ∀ s, g s ∉ K.seam) {a : T} (ha : g a ∈ X) (s : T) : g s ∈ X := by
  obtain ⟨B, hXc, hBc, hcov, hXB, -⟩ := exists_other_colour ht hX
  refine ((hcov ▸ hF s : g s ∈ X ∪ B)).resolve_right fun hB => ?_
  obtain ⟨r, -, hrX, hrB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ (g ⁻¹' X) (g ⁻¹' B)
    (hXc.preimage hg) (hBc.preimage hg) (fun r _ => (hcov ▸ hF r : g r ∈ X ∪ B))
    ⟨a, trivial, ha⟩ ⟨s, trivial, hB⟩
  exact hs r (hXB ▸ ⟨hrX, hrB⟩)

/-- Each fibre of a slab has one colour. -/
theorem IsTransverse.slab_mem_colour_iff (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (i : Fin K.numSlabs) (w : (closedBall (0 : E2) 1))
    (t t' : Icc (-1 : ℝ) 1) : K.slab i (w, t) ∈ X ↔ K.slab i (w, t') ∈ X := by
  obtain ⟨B, -, -, hcov, hXB, -⟩ := exists_other_colour ht hX
  by_cases hw : ‖(w : E2)‖ = 1
  · by_cases hc : w ∈ K.crossings i
    · have : ∀ s, K.slab i (w, s) ∈ X := fun s =>
        (hXB.ge ((ht.slab_mem_iff (i := i) (w := (w, s))).2 hc)).1
      exact iff_of_true (this t) (this t')
    · have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      have key : ∀ s s', K.slab i (w, s) ∈ X → K.slab i (w, s') ∈ X := fun s s' h =>
        ht.mem_colour_of_preconnected hX ((K.slabsInBody.isEmbedding i).continuous.comp
          (by fun_prop : Continuous fun r : Icc (-1 : ℝ) 1 => (w, r)))
          (fun r => (K.slabsInBody.mem_iff i (w, r)).2 hw)
          (fun r hr => hc ((ht.slab_mem_iff (i := i) (w := (w, r))).1 hr)) h s'
      exact ⟨key t t', key t' t⟩
  · exact iff_of_false (fun h => hw ((K.slabsInBody.mem_iff i (w, t)).1 (hcov.subset (.inl h))))
      fun h => hw ((K.slabsInBody.mem_iff i (w, t')).1 (hcov.subset (.inl h)))

/-- A point of a colour on a middle rim is joined in it on the rim to one that is no crossing. -/
theorem IsTransverse.exists_noncrossing_mem_colour (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (i : Fin K.numSlabs) {u : (closedBall (0 : E2) 1)}
    (hu : ‖(u : E2)‖ = 1) (huX : K.slab i (u, bandMiddle) ∈ X) :
    ∃ v : (closedBall (0 : E2) 1), ∃ a : Path u v, v ∉ K.crossings i ∧
      (∀ s, ‖(a s : E2)‖ = 1) ∧ ∀ s, K.slab i (a s, bandMiddle) ∈ X := by
  by_cases hc : u ∈ K.crossings i
  swap
  · exact ⟨u, Path.refl u, hc, fun _ => hu, fun _ => huX⟩
  obtain ⟨B, -, -, hcov, hXB, hcl⟩ := exists_other_colour ht hX
  obtain ⟨δ, -, c, hcc, hc1, hc0, hfree, hnhds⟩ := exists_circleArc hu (ht.finite_crossings i)
  obtain ⟨N, hN, huN, hNsub⟩ := mem_nhdsWithin.1 hnhds
  have he : IsEmbedding fun w : (closedBall (0 : E2) 1) => K.slab i (w, bandMiddle) :=
    (K.slabsInBody.isEmbedding i).comp (isEmbedding_prodMkLeft _)
  obtain ⟨O, hO, hON⟩ := he.isInducing.isOpen_iff.1 hN
  obtain ⟨_, hyO, ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩, hyB⟩ := _root_.mem_closure_iff.1 (hcl i u hc) O hO
    (hON.ge huN)
  change r = bandMiddle at hr
  subst hr
  obtain ⟨s, hs, rfl⟩ := hNsub ⟨hON.le hyO, hw⟩
  have hs0 : s ≠ 0 := fun h => hyB (by
    rw [h, hc0]
    exact (hXB.ge hc.2).2)
  have hsX : K.slab i (c s, bandMiddle) ∈ X :=
    (hcov ▸ (K.slabsInBody.mem_iff i (c s, bandMiddle)).2 (hc1 s) :
      K.slab i (c s, bandMiddle) ∈ X ∪ B).resolve_right hyB
  let a : Path u (c s) :=
    { toFun := fun x => c ((x : ℝ) * s)
      continuous_toFun := by fun_prop
      source' := by simp [hc0]
      target' := by simp }
  refine ⟨c s, a, hfree s hs hs0, fun x => hc1 _, fun x => ?_⟩
  by_cases hx : (x : ℝ) = 0
  · show K.slab i (c ((x : ℝ) * s), bandMiddle) ∈ X
    rw [hx, zero_mul, hc0]
    exact huX
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  refine ht.mem_colour_of_preconnected hX (T := Ioc (0 : ℝ) 1)
    (g := fun r => K.slab i (c ((r : ℝ) * s), bandMiddle))
    ((K.slabsInBody.isEmbedding i).continuous.comp (by fun_prop))
    (fun r => (K.slabsInBody.mem_iff i _).2 (hc1 _)) (fun r hrs => ?_)
    (a := ⟨1, one_pos, le_rfl⟩) (by simpa using hsX) ⟨x, x.2.1.lt_of_ne' hx, x.2.2⟩
  refine hfree _ ?_ (mul_ne_zero r.2.1.ne' hs0) ⟨hc1 _, hrs⟩
  constructor <;> nlinarith [r.2.1, r.2.2, hs.1, hs.2]

/-- Points in one piece of a rim off a finite set are joined by a path there. -/
theorem exists_path_rim {P : Set (closedBall (0 : E2) 1)} (hP : P.Finite)
    {u v : closedBall (0 : E2) 1}
    (h : v ∈ connectedComponentIn ({w : closedBall (0 : E2) 1 | ‖(w : E2)‖ = 1} \ P) u) :
    ∃ a : Path u v, (∀ s, ‖(a s : E2)‖ = 1) ∧ ∀ s, a s ∉ P := by
  let p : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let e : Circle → closedBall (0 : E2) 1 := fun z => ⟨p (z : ℂ), by
    rw [mem_closedBall_zero_iff, p.norm_map, Circle.norm_coe]⟩
  have hec : Continuous e := by fun_prop
  have hei : Injective e := fun a b hab =>
    Subtype.ext (p.injective (congrArg Subtype.val hab))
  have he1 : ∀ z, ‖(e z : E2)‖ = 1 := fun z => (p.norm_map _).trans (Circle.norm_coe z)
  have hsurj : ∀ w : closedBall (0 : E2) 1, ‖(w : E2)‖ = 1 → ∃ z, e z = w := fun w hw =>
    ⟨⟨p.symm (w : E2), mem_sphere_zero_iff_norm.2 (by rw [p.symm.norm_map]; exact hw)⟩,
      Subtype.ext (p.apply_symm_apply _)⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hT : IsOpen (e ⁻¹' Pᶜ) := hP.isClosed.isOpen_compl.preimage hec
  obtain ⟨z₁, rfl⟩ := hsurj u (mem_of_mem_of_subset (mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨v, h⟩)) (connectedComponentIn_subset _ _)).1
  obtain ⟨z₂, rfl⟩ := hsurj v (connectedComponentIn_subset _ _ h).1
  have hmem : z₂ ∈ connectedComponentIn (e ⁻¹' Pᶜ) z₁ := by
    let S := e ⁻¹' connectedComponentIn ({w : closedBall (0 : E2) 1 | ‖(w : E2)‖ = 1} \ P) (e z₁)
    refine IsPreconnected.subset_connectedComponentIn (s := S) ?_
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)) ?_ h
    · rw [← (hec.isClosedEmbedding hei).isInducing.isPreconnected_image,
        image_preimage_eq_of_subset fun w hw => ?_]
      · exact isPreconnected_connectedComponentIn
      · obtain ⟨z, hz⟩ := hsurj w (connectedComponentIn_subset _ _ hw).1
        exact ⟨z, hz⟩
    · exact fun z hz => (connectedComponentIn_subset _ _ hz).2
  have hne := connectedComponentIn_nonempty_iff.1 ⟨z₂, hmem⟩
  have hpc : IsPathConnected (connectedComponentIn (e ⁻¹' Pᶜ) z₁) :=
    (hT.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hne)
  obtain ⟨a, ha⟩ := hpc.joinedIn z₁ (mem_connectedComponentIn hne) z₂ hmem
  exact ⟨a.map hec, fun s => he1 _, fun s => connectedComponentIn_subset _ _ (ha s)⟩

/-- The rim at an angle. -/
abbrev rimPt (t : ℝ) : closedBall (0 : E2) 1 := circleToDisc (Circle.exp t)

theorem norm_rimPt (t : ℝ) : ‖(rimPt t : E2)‖ = 1 :=
  range_circleToDisc.le (mem_range_self _)

/-- An arc of a rim free of crossings is all dark or all light, over every height. -/
theorem IsTransverse.arc_colour (hK : K.IsTransverse) (i : Fin K.numSlabs) {a b : ℝ} (hab : a < b)
    (hno : ∀ t ∈ Ioo a b, rimPt t ∉ K.crossings i) :
    (∀ t ∈ Icc a b, ∀ s, K.slab i (rimPt t, s) ∈ K.bandSides) ∨
      (∀ t ∈ Icc a b, ∀ s, K.slab i (rimPt t, s) ∈ K.outer) := by
  let g : ℝ × Icc (-1 : ℝ) 1 → W := fun q => K.slab i (rimPt q.1, q.2)
  have hg : Continuous g := (K.slabsInBody.isEmbedding i).continuous.comp
    (((continuous_circleToDisc.comp Circle.exp.continuous).comp continuous_fst).prodMk
      continuous_snd)
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected (g '' Ioo a b ×ˢ univ) :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image g hg.continuousOn
  have hext : ∀ A : Set W, IsClosed A → g '' Ioo a b ×ˢ univ ⊆ A →
      ∀ t ∈ Icc a b, ∀ s, g (t, s) ∈ A := fun A hA hsub t ht s => by
    refine closure_minimal hsub hA (image_closure_subset_closure_image hg ⟨(t, s), ?_, rfl⟩)
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_univ]
    exact ⟨ht, mem_univ s⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre K.bandSides K.outer
    isCompact_bandSides.isClosed isClosed_outer ?_ ?_).imp (hext _ isCompact_bandSides.isClosed)
      (hext _ isClosed_outer)
  · rintro _ ⟨⟨t, s⟩, -, rfl⟩
    exact ((K.slabsInBody.mem_iff i (rimPt t, s)).2 (norm_rimPt t)).symm
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩, hx⟩
    exact hno t ht ((hK.slab_mem_iff (w := (rimPt t, s))).1 (bandSides_inter_outer.le hx))

/-- The two arcs at a crossing have different colours. -/
theorem IsTransverse.not_both (hK : K.IsTransverse) (i : Fin K.numSlabs) {a b c : ℝ} (hab : a < b)
    (hbc : b < c) (hb : rimPt b ∈ K.crossings i) :
    ¬(∀ t ∈ Icc a c, ∀ s, K.slab i (rimPt t, s) ∈ K.bandSides) ∧
      ¬(∀ t ∈ Icc a c, ∀ s, K.slab i (rimPt t, s) ∈ K.outer) := by
  set h0 : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set far : Set (closedBall (0 : E2) 1) := rimPt '' Icc c (a + 2 * Real.pi)
  have hfar : IsClosed far := (isCompact_Icc.image
    (continuous_circleToDisc.comp Circle.exp.continuous)).isClosed
  have hbfar : rimPt b ∉ far := by
    rintro ⟨t, ht, h⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (injective_circleToDisc h)
    have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
    have h2 : 0 * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [ht.1]
    have h1' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    have h2' : (0 : ℝ) < k := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    norm_cast at h1' h2'
    omega
  obtain ⟨O, hO, hOeq⟩ := (K.slabsInBody.isEmbedding i).isInducing.isOpen_iff.1
    ((hfar.isOpen_compl.preimage continuous_fst).inter
      (isOpen_lt (f := fun w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 => |(w.2 : ℝ)|) (by fun_prop)
        continuous_const) : IsOpen {w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 |
      w.1 ∉ far ∧ |(w.2 : ℝ)| < 1})
  obtain ⟨O', hO', hO'eq⟩ := K.slabsInBody.exists_isOpen_slabInterior i
  have hx : K.slab i (rimPt b, h0) ∈ O ∩ O' :=
    ⟨hOeq.ge (show rimPt b ∉ far ∧ |(h0 : ℝ)| < 1 from ⟨hbfar, by simp [h0]⟩),
      (hO'eq.le ⟨(rimPt b, h0), show |(h0 : ℝ)| < 1 by simp [h0], rfl⟩).1⟩
  have hxs : K.slab i (rimPt b, h0) ∈ K.seam := (hK.slab_mem_iff (w := (rimPt b, h0))).2 hb
  have key : ∀ y ∈ O ∩ O', y ∈ K.outer ∪ K.bandSides →
      ∃ t ∈ Icc a c, ∃ s, K.slab i (rimPt t, s) = y := by
    intro y hy hyc
    obtain ⟨w, hw, rfl⟩ := hO'eq.ge (show y ∈ O' ∩ K.body from
      ⟨hy.2, K.slabsInBody.subset hyc⟩)
    obtain ⟨hwf, -⟩ := hOeq.le (show w ∈ K.slab i ⁻¹' O from hy.1)
    obtain ⟨u, hu⟩ := range_circleToDisc.ge ((K.slabsInBody.mem_iff i w).1 hyc :)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨toIcoMod Real.two_pi_pos a t, ?_, w.2, ?_⟩
    · refine ⟨(toIcoMod_mem_Ico _ _ _).1, le_of_not_gt fun hgt => hwf ?_⟩
      refine ⟨_, ⟨hgt.le, (toIcoMod_mem_Ico Real.two_pi_pos a t).2.le⟩, ?_⟩
      rw [← hu, rimPt, ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
    · refine congrArg (K.slab i) (Prod.ext ?_ rfl)
      rw [← hu, rimPt, ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
  constructor <;> intro hall
  · obtain ⟨y, hy, hyo, hyd⟩ := mem_closure_iff.1 (mem_closure_outer_diff hxs) _ (hO.inter hO') hx
    obtain ⟨t, ht, s, rfl⟩ := key y hy (Or.inl hyo)
    exact hyd (hall t ht s)
  · obtain ⟨y, hy, hyd, hyo⟩ :=
      mem_closure_iff.1 (mem_closure_bandSides_diff hxs) _ (hO.inter hO') hx
    obtain ⟨t, ht, s, rfl⟩ := key y hy (Or.inr hyd)
    exact hyo (hall t ht s)

end Carving

end Canon

end
