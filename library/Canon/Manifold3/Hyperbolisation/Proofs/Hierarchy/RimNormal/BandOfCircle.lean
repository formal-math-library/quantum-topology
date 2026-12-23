/-
A band from a circle of the boundary, crossing circles no more often than it.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.AnnulusChart
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LevelBand
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimSlide
import Canon.Lemmas.Jordan.FreeBigon
import Canon.Lemmas.Surface.PlaneCoveredCurves

/-!
# A band from a circle of the boundary

Let a simple closed curve of the boundary of a polyhedral 3-manifold span a singular disc and not
be null-homotopic in the boundary, and let it meet a union of circles of a graph finitely often.
Some disc with a band, transversal to the graph, has a rim that bounds no disc in the boundary and
crosses the circles no more often than the curve does.

The band given near the curve may cross short arcs of the circles round their common points
several times. Two crossings next to one another on such an arc and the rim, which winds round
the annulus about the curve, bound a bigon in the annulus, and a slide across it removes them.

## Main results

* `Manifold3.Hyperbolisation.exists_less_crossings`: two crossings are removed.
* `Manifold3.Hyperbolisation.exists_band_of_circle`: the band.
-/

noncomputable section

open Set Function Metric Topology Filter Geometry Geometry.SimplicialComplex Canon TopManifold

namespace Manifold3.Hyperbolisation

/-- A compact set of the annulus without zero inside has its inside in the annulus. -/
theorem inside_subset_openAnnulus {K : Set ℂ} (hK : IsCompact K) (hKA : K ⊆ openAnnulus)
    (h0 : (0 : ℂ) ∉ Jordan.inside K) : Jordan.inside K ⊆ openAnnulus := by
  have hdisj : Disjoint (closedBall (0 : ℂ) (1 / 2)) K := disjoint_left.2 fun z hz hzK =>
    (mem_closedBall_zero_iff.1 hz).not_gt (hKA hzK).1
  have hout : closedBall (0 : ℂ) (1 / 2) ⊆ Jordan.outside K :=
    Jordan.subset_outside_of_isPreconnected (convex_closedBall _ _).isPreconnected hdisj
      (mem_closedBall_self (by norm_num))
      ((Jordan.mem_inside_or_mem_outside
        fun h => ne_zero_of_mem_openAnnulus (hKA h) rfl).resolve_left h0)
  have hball := Jordan.inside_subset_of_convex (convex_ball (0 : ℂ) 2) hK
    fun z hz => mem_ball_zero_iff.2 (hKA hz).2
  exact fun z hz => ⟨lt_of_not_ge fun h => (Jordan.disjoint_inside_outside K).le_bot
    ⟨hz, hout (mem_closedBall_zero_iff.2 h)⟩, mem_ball_zero_iff.1 (hball hz)⟩

/-- The image of a Jordan curve of the annulus without zero inside is null-homotopic. -/
theorem nullhomotopic_of_notMem_inside {Y : Type*} [TopologicalSpace Y] {Ψ : ℂ → Y}
    (hΨ : ContinuousOn Ψ openAnnulus) {γ : Circle → ℂ} (hγ : Continuous γ) (hγi : Injective γ)
    (hγA : ∀ u, γ u ∈ openAnnulus) (h0 : (0 : ℂ) ∉ Jordan.inside (range γ)) (c : C(Circle, Y))
    (hc : ∀ u, c u = Ψ (γ u)) : c.Nullhomotopic := by
  obtain ⟨G, hGc, -, hG, hGγ⟩ := Jordan.schoenflies (γ := fun u : Circle => (u : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hγi
  have hcell : Jordan.cell (range fun u : Circle => (u : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hG hGc
  have hKA : range γ ⊆ openAnnulus := range_subset_iff.2 hγA
  have hGA : MapsTo G (closedBall 0 1) openAnnulus := fun z hz =>
    union_subset (inside_subset_openAnnulus (isCompact_range hγ) hKA h0) hKA
      (hG.le (mem_image_of_mem G hz))
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let F : C(closedBall (0 : ℂ) 1, Y) := ⟨fun z => Ψ (G z),
    (hΨ.comp hGc hGA).comp_continuous continuous_subtype_val fun z => z.2⟩
  let i : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  convert ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right F).comp_left i using 1
  ext u
  show c u = Ψ (G u)
  rw [hGγ, hc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A curve of the boundary that is not null-homotopic there bounds no disc in it. -/
theorem not_boundsDiscIn_range {B : Set E} (c : C(Circle, B)) (hc : ¬ c.Nullhomotopic) :
    ¬ Canon.BoundsDiscIn B (range fun u => (c u : E)) := by
  rintro ⟨f, hf, hfB, hrim⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
  have hmem : ∀ u, (c u : E) ∈ range f := fun u =>
    image_subset_range f _ (hrim.ge (mem_range_self u))
  let c₀ : C(Circle, range f) :=
    ⟨fun u => ⟨c u, hmem u⟩, (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  exact hc (((id_nullhomotopic (range f)).comp_right
    (⟨inclusion hfB, continuous_inclusion hfB⟩ : C(range f, B))).comp_left c₀)

omit [NormedSpace ℝ E] in
/-- A circle open in a set gives at each point a short open arc of the set. -/
theorem exists_short_line {A Q : Set E} {z : A}
    (hcirc : ∃ e : Circle → A, IsEmbedding e ∧
      range e = connectedComponentIn (Subtype.val ⁻¹' Q) z ∧
      ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U)
    (hz : (z : E) ∈ Q) (hQA : Q ⊆ A) {O : Set E} (hO : IsOpen O) (hzO : (z : E) ∈ O) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧ γ 0 = z ∧
      γ '' Icc (-1) 1 ⊆ Q ∩ O ∧ ∃ V, IsOpen V ∧ Q ∩ V = γ '' Ioo (-1) 1 := by
  obtain ⟨e, he, her, U, hU, heU⟩ := hcirc
  obtain ⟨u, hu⟩ := her.ge (mem_connectedComponentIn (show z ∈ Subtype.val ⁻¹' Q from hz))
  have hcont : Continuous fun t : ℝ => (e (u * Circle.exp t) : E) :=
    continuous_subtype_val.comp (he.continuous.comp (continuous_const.mul Circle.exp.continuous))
  have h0 : (e (u * Circle.exp 0) : E) = z := by rw [Circle.exp_zero, mul_one, hu]
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto 0).eventually (hO.eventually_mem (show _ ∈ O by rw [h0]; exact hzO)))
  set r := min (δ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (half_pos hδ) one_pos
  have hrt : ∀ t ∈ Icc (-1 : ℝ) 1, |r * t| ≤ r := fun t ht => by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le (abs_le.2 ht)
  refine ⟨fun t => e (u * Circle.exp (r * t)), (hcont.comp (continuous_const_mul r)).continuousOn,
    fun s hs t ht h => ?_, show (e (u * Circle.exp (r * 0)) : E) = z by rw [mul_zero, h0], ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (he.injective (Subtype.ext h)))
    have h1 := abs_le.1 (hrt s hs)
    have h2 := abs_le.1 (hrt t ht)
    have hpi := Real.two_le_pi
    have hr1 : r ≤ 1 := min_le_right _ _
    have hm0 : m = 0 := by
      have : (m : ℝ) < 1 := by nlinarith
      have : (-1 : ℝ) < m := by nlinarith
      have : m < 1 := by exact_mod_cast ‹(m : ℝ) < 1›
      have : -1 < m := by exact_mod_cast ‹(-1 : ℝ) < m›
      omega
    rw [hm0] at hm
    exact mul_left_cancel₀ hr0.ne' (by simpa using hm)
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(heU.le (mem_range_self _)).1, hδO ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [hrt t ht, min_le_left (δ / 2) 1]
  · obtain ⟨W, hW, hWe⟩ := he.isInducing.isOpen_iff.1
      ((Homeomorph.mulLeft u).isOpenMap _ (isLocalHomeomorph_circleExp.isOpenMap _
        (isOpen_Ioo (a := -r) (b := r))))
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (hU.inter hW)
    refine ⟨V, hV, Set.ext fun y => ⟨fun ⟨hyQ, hyV⟩ => ?_, ?_⟩⟩
    · obtain ⟨hyU, hyW⟩ := hVe.le (show (⟨y, hQA hyQ⟩ : A) ∈ Subtype.val ⁻¹' V from hyV)
      obtain ⟨v, hv⟩ := heU.ge (show (⟨y, hQA hyQ⟩ : A) ∈ Subtype.val ⁻¹' Q ∩ U from ⟨hyQ, hyU⟩)
      obtain ⟨_, ⟨s, hs, rfl⟩, hsv⟩ := hWe.le (show v ∈ e ⁻¹' W by rw [mem_preimage, hv]; exact hyW)
      refine ⟨s / r, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hr0]; linarith [hs.1]
      · rw [div_lt_iff₀ hr0]; linarith [hs.2]
      · show (e (u * Circle.exp (r * (s / r))) : E) = y
        rw [mul_div_cancel₀ _ hr0.ne', show u * Circle.exp s = v from hsv, hv]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(heU.le (mem_range_self _)).1, hVe.ge ⟨(heU.le (mem_range_self _)).2, hWe.ge
        ⟨_, ⟨r * t, ?_, rfl⟩, rfl⟩⟩⟩
      constructor <;> nlinarith [ht.1, ht.2]

variable [FiniteDimensional ℝ E]

/-- **Two crossings are removed.** A band whose essential rim runs in an annulus of the boundary
and crosses a short arc of a union of circles twice slides to one with fewer crossings. -/
theorem exists_less_crossings {A P Q L S H : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) (hP : IsPolyhedralGraph P) (hPA : P ⊆ setBoundary A)
    (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P)
    (hcirc : ∀ z ∈ (Subtype.val ⁻¹' Q : Set A), ∃ e : Circle → A, IsEmbedding e ∧
      range e = connectedComponentIn (Subtype.val ⁻¹' Q) z ∧
      ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U)
    {Ψ : ℂ → setBoundary A} (hΨ : ContinuousOn Ψ openAnnulus) (hΨi : InjOn Ψ openAnnulus)
    {O : Set E} (hO : IsOpen O) (hOΨ : Subtype.val ⁻¹' O = Ψ '' openAnnulus)
    (hb : IsPolyhedralBand A S H) (hPS : IsTransverseBand S H P) (hQS : IsTransverseBand S H Q)
    (hLQ : L ⊆ Q) (hLS : IsTransverseBand S H L)
    (hS : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (c : C(Circle, setBoundary A)) (hc : Injective c)
    (hcr : range (fun u => (c u : E)) = S ∩ setBoundary A) (hcn : ¬ c.Nullhomotopic)
    (hcO : ∀ u, (c u : E) ∈ O) {γ : ℝ → E} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hγi : InjOn γ (Icc (-1) 1)) (hγQ : γ '' Icc (-1) 1 ⊆ Q ∩ O) {s t : ℝ}
    (hs : s ∈ Icc (-1) 1) (ht : t ∈ Icc (-1) 1) (hst : s < t) (hsS : γ s ∈ S) (htS : γ t ∈ S) :
    ∃ S' H' : Set E, IsPolyhedralBand A S' H' ∧ IsTransverseBand S' H' P ∧
      IsTransverseBand S' H' Q ∧ IsTransverseBand S' H' L ∧
      Nonempty (S' ≃ₜ closedBall (0 : ℂ) 1) ∧
      (∃ c' : C(Circle, setBoundary A), Injective c' ∧
        range (fun u => (c' u : E)) = S' ∩ setBoundary A ∧ ¬ c'.Nullhomotopic ∧
        ∀ u, (c' u : E) ∈ O) ∧
      Q ∩ S' ⊆ S ∧ (Q ∩ S').ncard < (Q ∩ S).ncard := by
  classical
  have hQb : Q ⊆ setBoundary A := hQP.trans hPA
  have hQA : Q ⊆ A := hQb.trans (setBoundary_subset A)
  -- consecutive crossings on the arc
  have hTfin : (Ico s t ∩ γ ⁻¹' S).Finite := by
    have hin : Ico s t ∩ γ ⁻¹' S ⊆ Icc (-1) 1 := fun x hx =>
      ⟨hs.1.trans hx.1.1, hx.1.2.le.trans ht.2⟩
    refine Finite.of_finite_image (f := γ) (hQS.1.subset ?_) (hγi.mono hin)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hγQ ⟨x, hin hx, rfl⟩).1, hx.2⟩
  obtain ⟨s', ⟨⟨hss', hs't⟩, hs'S⟩, hmax⟩ :=
    hTfin.exists_maximalFor id _ (nonempty_of_mem (x := s) ⟨⟨le_rfl, hst⟩, hsS⟩)
  have hsub : Icc s' t ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (hs.1.trans hss') ht.2
  have hfree : ∀ x ∈ Icc s' t, γ x ∈ S → x = s' ∨ x = t := fun x hx hxS => by
    rcases hx.2.eq_or_lt with h | h
    · exact .inr h
    · exact .inl (le_antisymm (hmax ⟨⟨hss'.trans hx.1, h⟩, hxS⟩ hx.1) hx.1)
  set δ := γ '' Icc s' t
  have hδ : Jordan.IsArc δ (γ s') (γ t) :=
    Jordan.IsArc.of_Icc hs't (hγ.mono hsub) (hγi.mono hsub)
  have hδQO : δ ⊆ Q ∩ O := (image_mono hsub).trans hγQ
  have hδS : δ ∩ S = {γ s', γ t} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
      rcases hfree x hx hxS with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro _ (rfl | rfl)
      exacts [⟨hδ.left_mem, hs'S⟩, ⟨hδ.right_mem, htS⟩]
  -- the chart
  set ψ : ℂ → E := fun w => (Ψ w : E)
  have hψ : ContinuousOn ψ openAnnulus := continuous_subtype_val.comp_continuousOn hΨ
  have hψi : InjOn ψ openAnnulus := Subtype.val_injective.comp_injOn hΨi
  have hψO : MapsTo ψ openAnnulus O := fun w hw => hOΨ.ge (mem_image_of_mem Ψ hw)
  set g : E → ℂ := invFunOn ψ openAnnulus
  have hgO : ∀ x ∈ O ∩ setBoundary A, g x ∈ openAnnulus ∧ ψ (g x) = x := fun x hx => by
    obtain ⟨w, hw, hwx⟩ := hOΨ.le (show (⟨x, hx.2⟩ : setBoundary A) ∈ Subtype.val ⁻¹' O from hx.1)
    exact invFunOn_pos (f := ψ) ⟨w, hw, congrArg Subtype.val hwx⟩
  have hgc : ContinuousOn g (O ∩ setBoundary A) := by
    have hemb : IsOpenEmbedding (openAnnulus.domRestrict Ψ) :=
      .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hΨ)
        (injOn_iff_injective.1 hΨi) fun W hW => by
          obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
          rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe]
          exact isOpen_image_annulus hM hΨ hΨi (isOpen_openAnnulus.inter hW') inter_subset_left
    have hemb' : IsEmbedding (openAnnulus.domRestrict ψ) :=
      IsEmbedding.subtypeVal.comp hemb.isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : ∀ x : (O ∩ setBoundary A : Set E), (x : E) ∈ range (openAnnulus.domRestrict ψ) :=
      fun x => ⟨⟨g x, (hgO x x.2).1⟩, (hgO x x.2).2⟩
    refine Continuous.congr (continuous_subtype_val.comp (hemb'.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk hr))) fun x => ?_
    refine hψi (Subtype.coe_prop _) (hgO x x.2).1 ?_
    show ψ _ = ψ (g x)
    rw [(hgO x x.2).2]
    exact congrArg Subtype.val (hemb'.toHomeomorph.apply_symm_apply ⟨(x : E), hr x⟩)
  have hgi : InjOn g (O ∩ setBoundary A) := fun x hx y hy h => by
    rw [← (hgO x hx).2, h, (hgO y hy).2]
  -- the rim in the plane
  have hcOb : ∀ u, (c u : E) ∈ O ∩ setBoundary A := fun u => ⟨hcO u, (c u).2⟩
  set γ' : Circle → ℂ := fun u => g (c u)
  have hγ' : Continuous γ' :=
    hgc.comp_continuous (continuous_subtype_val.comp c.continuous) hcOb
  have hγ'i : Injective γ' := fun u v h => hc (Subtype.ext (hgi (hcOb u) (hcOb v) h))
  have hJ : Jordan.IsJordanCurve (range γ') := ⟨γ', hγ', hγ'i, rfl⟩
  have hJA : range γ' ⊆ openAnnulus := range_subset_iff.2 fun u => (hgO _ (hcOb u)).1
  have h0 : (0 : ℂ) ∈ Jordan.inside (range γ') := by
    by_contra h
    exact hcn (nullhomotopic_of_notMem_inside hΨ hγ' hγ'i (fun u => hJA (mem_range_self u)) h c
      fun u => Subtype.ext (hgO _ (hcOb u)).2.symm)
  have hJS : ∀ w ∈ range γ', ψ w ∈ S ∩ setBoundary A := by
    rintro _ ⟨u, rfl⟩
    rw [(hgO _ (hcOb u)).2]
    exact hcr.le (mem_range_self u)
  have hδO : δ ⊆ O ∩ setBoundary A := fun x hx => ⟨(hδQO hx).2, hQb (hδQO hx).1⟩
  have hδ' : Jordan.IsArc (g '' δ) (g (γ s')) (g (γ t)) := hδ.image (hgc.mono hδO) (hgi.mono hδO)
  have hδJ : g '' δ ∩ range γ' = {g (γ s'), g (γ t)} := by
    rw [show range γ' = g '' range (fun u => (c u : E)) from range_comp g _, ← hgi.image_inter hδO
      (range_subset_iff.2 hcOb), hcr, ← inter_assoc,
      inter_eq_left.2 ((inter_subset_left (t := S)).trans (hδO.trans inter_subset_right)), hδS,
      image_pair]
  have hδ'A : g '' δ ⊆ openAnnulus := image_subset_iff.2 fun x hx => (hgO x (hδO hx)).1
  obtain ⟨α, G, hα, hαJ, hG, hGi, hrim, hG0, hGJ⟩ := Jordan.exists_free_bigon hJ h0 hδ' hδJ
    fun h => ne_zero_of_mem_openAnnulus (hδ'A h) rfl
  have hrimA : G '' sphere 0 1 ⊆ openAnnulus :=
    hrim ▸ union_subset (hαJ.trans hJA) hδ'A
  have hGin : Jordan.inside (G '' sphere 0 1) = G '' ball 0 1 :=
    Jordan.inside_image_sphere hG hGi
  have hGA : MapsTo G (closedBall 0 1) openAnnulus := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
    · exact hrimA (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h))
    · refine inside_subset_openAnnulus ((isCompact_sphere 0 1).image_of_continuousOn
        (hG.mono sphere_subset_closedBall)) hrimA ?_
        (hGin.ge (mem_image_of_mem G (mem_ball_zero_iff.2 h)))
      rw [hGin]
      rintro ⟨w, hw, hw0⟩
      exact hG0 (ball_subset_closedBall hw) hw0
  have hαA : α ⊆ openAnnulus := hαJ.trans hJA
  have hψg : ψ '' (g '' δ) = δ := by
    rw [← image_comp]
    exact (image_congr fun x hx => (hgO x (hδO hx)).2).trans (image_id δ)
  obtain ⟨f, hf, hfU, hfP, hfQ, hfL, hfS, hlt, -⟩ :=
    exists_slide_of_bigon (U := O) hA hM hb hP hPA hPS
    (hP.mono hQ hQP) hQb hQS (fun x hx => by
      obtain ⟨γ₁, h₁, h₂, h₃, h₄, V, hV, hVγ⟩ := exists_short_line (z := ⟨x, hQA hx⟩)
        (hcirc _ hx) hx hQA isOpen_univ trivial
      refine ⟨γ₁, h₁, h₂, h₃, h₄.trans inter_subset_left, ?_⟩
      have hxV : x ∈ V := (hVγ.ge ⟨0, by norm_num, h₃⟩).2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)]
        with y hyQ hyV using hVγ.le ⟨hyQ, hyV⟩)
    (G := fun z => ψ (G z)) (hψ.comp hG hGA)
    (fun z hz w hw h => hGi hz hw (hψi (hGA hz) (hGA hw) h))
    (fun z hz => (Ψ (G z)).2) (α := ψ '' α) (δ := δ)
    (by
      have := hα.image (hψ.mono hαA) (hψi.mono hαA)
      rwa [(hgO _ (hδO hδ.left_mem)).2, (hgO _ (hδO hδ.right_mem)).2] at this)
    hδ (by rw [← image_image ψ G, hrim, image_union, hψg])
    (image_subset_iff.2 fun w hw => (hJS w (hαJ hw)).1) (fun x hx => (hδQO hx).1) hδS
    (disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ hzS
      obtain ⟨u, hu⟩ := hcr.ge (⟨hzS, (Ψ (G z)).2⟩ : ψ (G z) ∈ S ∩ setBoundary A)
      refine hGJ.le_bot ⟨mem_image_of_mem G hz, u, hψi (hgO _ (hcOb u)).1
        (hGA (ball_subset_closedBall hz)) ?_⟩
      show ψ (g (c u)) = _
      rw [(hgO _ (hcOb u)).2]
      exact hu))
    hO (fun z hz => hψO (hGA hz))
  obtain ⟨hb', e, he, -⟩ := hb.image hA hf hM
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hbd : ∀ x : A, f x ∈ setBoundary A ↔ (x : E) ∈ setBoundary A := fun x => by
    rw [← he, show ((e x : E) ∈ setBoundary A ↔ e x ∈ boundary 3 A) from
        Subtype.val_injective.mem_set_image,
      show ((x : E) ∈ setBoundary A ↔ x ∈ boundary 3 A) from Subtype.val_injective.mem_set_image,
      mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]
  let k : boundary 3 A ≃ₜ setBoundary A := IsEmbedding.subtypeVal.homeomorphImage _
  let σ : setBoundary A ≃ₜ setBoundary A := k.symm.trans ((e.subtype fun x =>
    (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).symm).trans k)
  have hσ : ∀ x, (σ x : E) = f x := fun x => by
    obtain ⟨y, rfl⟩ := k.surjective x
    show ((k ((e.subtype _) (k.symm (k y))) : setBoundary A) : E) = _
    rw [k.symm_apply_apply]
    exact he y
  refine ⟨f '' S, f '' H, hb', hfP, hfQ, hfL L hLQ hLS, ?_, ⟨(⟨σ, σ.continuous⟩ : C(_, _)).comp c,
    σ.injective.comp hc, ?_, fun h => hcn ?_, fun u => ?_⟩, fun x hx => hfS hx, hlt⟩
  · obtain ⟨h⟩ := hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron)
    exact ⟨(Continuous.homeoOfEquivCompactToT2
      (f := ((hf.bijOn.injOn.mono hSA).bijOn_image).equiv f)
      ((continuousOn_iff_continuous_domRestrict.1
        (hf.isPiecewiseAffineOn.1.mono hSA)).subtype_mk _)).symm.trans h⟩
  · calc range (fun u => (σ (c u) : E)) = f '' (S ∩ setBoundary A) := by
          rw [← hcr, ← range_comp]
          exact congrArg range (funext fun u => hσ (c u))
      _ = f '' S ∩ setBoundary A := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨x, hx, rfl⟩
            exact ⟨mem_image_of_mem f hx.1, (hbd ⟨x, hSA hx.1⟩).2 hx.2⟩
          · rintro _ ⟨⟨x, hx, rfl⟩, hxb⟩
            exact ⟨x, ⟨hx, (hbd ⟨x, hSA hx⟩).1 hxb⟩, rfl⟩
  · convert h.comp_right (⟨σ.symm, σ.symm.continuous⟩ : C(_, _)) using 1
    exact ContinuousMap.ext fun u => (σ.symm_apply_apply (c u)).symm
  · have hcA : (c u : E) ∈ A := setBoundary_subset A (c u).2
    show (σ (c u) : E) ∈ O
    rw [hσ]
    by_contra hout
    have hfix := hfU ⟨hf.bijOn.mapsTo hcA, hout⟩
    exact hout ((hf.bijOn.injOn (hf.bijOn.mapsTo hcA) hcA hfix).symm ▸ hcO u)

/-- **A band from a circle.** A disc with a band, transversal to the graph, whose rim bounds no
disc in the boundary and crosses the circles no more often than the given curve. -/
theorem exists_band_of_circle {A P Q L : Set E} (hA : IsCompactPolyhedron A)
    (hM : TopManifold.IsTopologicalManifold 3 A) (hP : IsPolyhedralGraph P)
    (hPA : P ⊆ setBoundary A) (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P)
    (hL : IsCompactPolyhedron L) (hLQ : L ⊆ Q)
    (hcirc : ∀ z ∈ (Subtype.val ⁻¹' Q : Set A), ∃ e : Circle → A, IsEmbedding e ∧
      range e = connectedComponentIn (Subtype.val ⁻¹' Q) z ∧
      ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U)
    (k : C(Circle, setBoundary A)) (hk : Injective k) (hkn : ¬ k.Nullhomotopic)
    {D : ℂ → E} (hD : ContinuousOn D (closedBall 0 1)) (hDA : MapsTo D (closedBall 0 1) A)
    (hDk : ∀ u : Circle, D u = k u) (hfin : (Q ∩ range fun u => (k u : E)).Finite) :
    ∃ S H : Set E, IsPolyhedralBand A S H ∧ IsTransverseBand S H P ∧ IsTransverseBand S H Q ∧
      IsTransverseBand S H L ∧ Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
      ¬ Canon.BoundsDiscIn (setBoundary A) (S ∩ setBoundary A) ∧
      (Q ∩ S).ncard ≤ (Q ∩ range fun u => (k u : E)).ncard := by
  classical
  obtain ⟨Ψ, hΨ, hΨi, hΨk⟩ := exists_annulusChart hA hM k hk hD hDA hDk
  obtain ⟨O, hO, hOΨ⟩ :=
    isOpen_induced_iff.1 (isOpen_image_annulus hM hΨ hΨi isOpen_openAnnulus Subset.rfl)
  have hQA : Q ⊆ A := (hQP.trans hPA).trans (setBoundary_subset A)
  have hkO : ∀ u, (k u : E) ∈ O := fun u =>
    hOΨ.ge ⟨u, circle_mem_openAnnulus u, hΨk u⟩
  -- short arcs about the common points
  set F := Q ∩ range fun u => (k u : E)
  have hFO : ∀ z ∈ F, z ∈ O := by rintro _ ⟨-, u, rfl⟩; exact hkO u
  choose γ hγ hγi hγ0 hγQ V hV hVγ using fun z : F =>
    exists_short_line (A := A) (z := ⟨(z : E), hQA z.2.1⟩) (hcirc _ z.2.1) z.2.1 hQA hO (hFO z z.2)
  set rest := Q \ ⋃ z, V z
  have hrest : IsClosed rest :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hQ).isClosed.sdiff (isOpen_iUnion hV)
  obtain ⟨S₀, H₀, hb₀, hP₀, hQ₀, hL₀, hS₀, c₀, hc₀, hc₀r, hc₀V, hc₀n⟩ :=
    exists_band_near_curve hA hM hP hPA hQ hQP hL (hLQ.trans hQP) (hO.inter hrest.isOpen_compl) k
      (fun u => ⟨hkO u, fun h => h.2 (mem_iUnion.2 ⟨⟨_, h.1, u, rfl⟩,
        ((hVγ ⟨_, h.1, u, rfl⟩).ge ⟨0, by norm_num, hγ0 _⟩).2⟩)⟩) hkn hD hDA hDk
  have key : ∀ n S H, (Q ∩ S).ncard = n → IsPolyhedralBand A S H → IsTransverseBand S H P →
      IsTransverseBand S H Q → IsTransverseBand S H L → Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) →
      ∀ c : C(Circle, setBoundary A), Injective c →
      range (fun u => (c u : E)) = S ∩ setBoundary A → ¬ c.Nullhomotopic →
      (∀ u, (c u : E) ∈ O) → Q ∩ S ⊆ ⋃ z, V z →
      ∃ S H : Set E, IsPolyhedralBand A S H ∧ IsTransverseBand S H P ∧ IsTransverseBand S H Q ∧
        IsTransverseBand S H L ∧ Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
        ¬ Canon.BoundsDiscIn (setBoundary A) (S ∩ setBoundary A) ∧
        (Q ∩ S).ncard ≤ F.ncard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S H hn hb hPS hQS hLS hS c hc hcr hcn hcO hQV
    by_cases hle : (Q ∩ S).ncard ≤ F.ncard
    · exact ⟨S, H, hb, hPS, hQS, hLS, hS, hcr ▸ not_boundsDiscIn_range c hcn, hle⟩
    have : Nonempty F := by
      obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := Q ∩ S) (by omega)
      obtain ⟨z, -⟩ := mem_iUnion.1 (hQV hx)
      exact ⟨z⟩
    choose! p hp using fun x (hx : x ∈ Q ∩ S) => mem_iUnion.1 (hQV hx)
    obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ Q ∩ S, ∃ y ∈ Q ∩ S, (p x : E) = p y ∧ x ≠ y := by
      by_contra! h
      exact hle (ncard_le_ncard_of_injOn (fun x => (p x : E)) (fun x _ => (p x).2)
        (fun x hx y hy he => h x hx y hy he) hfin)
    obtain ⟨s, hs, hsx⟩ := (hVγ (p x)).le ⟨hx.1, hp x hx⟩
    obtain ⟨t, ht, hty⟩ := (hVγ (p x)).le ⟨hy.1, Subtype.ext hxy ▸ hp y hy⟩
    have hst : s ≠ t := by rintro rfl; exact hne (hsx.symm.trans hty)
    obtain ⟨s, t, hs, ht, hlt, hsS, htS⟩ : ∃ s t, s ∈ Icc (-1 : ℝ) 1 ∧ t ∈ Icc (-1 : ℝ) 1 ∧
        s < t ∧ γ (p x) s ∈ S ∧ γ (p x) t ∈ S := by
      rcases hst.lt_or_gt with h | h
      · exact ⟨s, t, Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht, h,
          by rw [hsx]; exact hx.2, by rw [hty]; exact hy.2⟩
      · exact ⟨t, s, Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hs, h,
          by rw [hty]; exact hy.2, by rw [hsx]; exact hx.2⟩
    obtain ⟨S', H', hb', hP', hQ', hL', hS', ⟨c', hc', hc'r, hc'n, hc'O⟩, hsub, hlt'⟩ :=
      exists_less_crossings hA hM hP hPA hQ hQP hcirc hΨ hΨi hO hOΨ hb hPS
        hQS hLQ hLS hS c hc hcr hcn hcO (hγ _) (hγi _) (hγQ _) hs ht hlt hsS htS
    exact ih _ (hn ▸ hlt') S' H' rfl hb' hP' hQ' hL' hS' c' hc' hc'r hc'n hc'O
      fun w hw => hQV ⟨hw.1, hsub hw⟩
  refine key _ S₀ H₀ rfl hb₀ hP₀ hQ₀ hL₀ hS₀ c₀ hc₀ hc₀r hc₀n (fun u => (hc₀V u).1) fun x hx => ?_
  obtain ⟨u, rfl⟩ := hc₀r.ge ⟨hx.2, hPA (hQP hx.1)⟩
  by_contra h
  exact (hc₀V u).2 ⟨hx.1, h⟩

end Manifold3.Hyperbolisation

end
