/-
The discs round a square of a colour pattern.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.ColourCover.Cover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The discs round a square of a colour pattern

The four sides of a square lie in four different discs. A shaded disc is met by plain discs and
by squares only on its rim, by invariance of domain in an octant chart; so if the opposite sides
of a square lay in one disc of either colour, a side and the arcs of that shaded disc with the
plain discs at its ends would close up to the whole rim, and the disc would have fewer than three
plain neighbours.

## Main results

* `Manifold3.subset_union_of_not_isPreconnected_inter`: two connected subsets of a circle with
  disconnected intersection cover it.
* `Manifold3.ColourPattern.exists_rim`: the rim of a shaded disc.
* `Manifold3.ColourPattern.exists_square_faces`: the four discs round a square.
-/

noncomputable section

open Set Topology TopManifold Metric
open scoped unitInterval

namespace Manifold3

/-- Preconnected subsets of a circle that meet in a disconnected set cover the circle. -/
theorem subset_union_of_not_isPreconnected_inter {X : Type*} [TopologicalSpace X]
    {r : Circle → X} (hr : IsEmbedding r) {K L : Set X} (hK : IsPreconnected K)
    (hL : IsPreconnected L) (hKS : K ⊆ range r) (hLS : L ⊆ range r)
    (h : ¬ IsPreconnected (K ∩ L)) : range r ⊆ K ∪ L := by
  rintro _ ⟨a, rfl⟩
  by_contra hx
  apply h
  -- the circle without `a` is a part of the line
  set g : Circle → ℝ := fun z => Complex.arg ((z * a⁻¹ * Circle.exp Real.pi : Circle) : ℂ)
    with hg
  have hback : ∀ z, Circle.exp (g z) * (Circle.exp Real.pi)⁻¹ * a = z := fun z => by
    rw [hg, Circle.exp_arg, mul_inv_cancel_right, inv_mul_cancel_right]
  have hginj : Function.Injective g := fun z w hzw => by rw [← hback z, hzw, hback]
  have hgc : ∀ z, z ≠ a → ContinuousAt g z := fun z hz => by
    refine (Complex.continuousAt_arg ?_).comp (f := fun z : Circle =>
      ((z * a⁻¹ * Circle.exp Real.pi : Circle) : ℂ)) (by fun_prop)
    rcases eq_or_ne ((z * a⁻¹ * Circle.exp Real.pi : Circle) : ℂ).im 0 with him | him
    · refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have hn := Circle.normSq_coe (z * a⁻¹ * Circle.exp Real.pi)
      rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
      rcases mul_self_eq_one_iff.1 hn with hre | hre
      · rw [hre]; exact one_pos
      · refine absurd ?_ hz
        have hm : z * a⁻¹ * Circle.exp Real.pi = Circle.exp Real.pi :=
          Circle.ext (Complex.ext (hre.trans (by simp))
            (him.trans (by simp)))
        exact mul_inv_eq_one.1 (mul_eq_right.1 hm)
    · exact Complex.mem_slitPlane_iff.2 (Or.inr him)
  have key : ∀ {M : Set X}, IsPreconnected M → M ⊆ range r → r a ∉ M →
      OrdConnected (g '' (r ⁻¹' M)) := fun {M} hM hMS haM => by
    have hM' : IsPreconnected (r ⁻¹' M) :=
      hr.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset hMS])
    exact (hM'.image g fun z hz => (hgc z fun e => haM (e ▸ hz)).continuousWithinAt).ordConnected
  have h1 := key hK hKS fun hmem => hx (Or.inl hmem)
  have h2 := key hL hLS fun hmem => hx (Or.inr hmem)
  have hKL : K ∩ L = (r ∘ fun u => Circle.exp u * (Circle.exp Real.pi)⁻¹ * a) ''
      (g '' (r ⁻¹' K) ∩ g '' (r ⁻¹' L)) := by
    rw [← image_inter hginj, image_image, ← preimage_inter]
    conv_lhs => rw [← image_preimage_eq_of_subset (inter_subset_left.trans hKS :
      K ∩ L ⊆ range r)]
    exact image_congr fun z _ => by simp [hback]
  rw [hKL]
  exact ((isPreconnected_iff_ordConnected.2 (h1.inter h2)).image _
    ((hr.continuous.comp (by fun_prop)).continuousOn))

/-- Two points are not connected. -/
theorem not_isPreconnected_pair {X : Type*} [TopologicalSpace X] [T1Space X] {x y : X}
    (h : x ≠ y) : ¬ IsPreconnected ({x, y} : Set X) := fun hc => by
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hc {x} {y} isClosed_singleton
    isClosed_singleton (fun z hz => hz) ⟨x, by simp⟩ ⟨y, by simp⟩
  exact h (hz.symm.trans hz')

namespace ColourPattern

variable {N : Type} [TopologicalSpace N] (P : ColourPattern N)

/-- Discs of one colour with a common point are equal. -/
theorem face_injective {f g : P.Face} (h : P.colour f = P.colour g) {x : N} (hf : x ∈ P.face f)
    (hg : x ∈ P.face g) : f = g :=
  by_contra fun hne => (P.disjoint_face f g hne h).notMem_of_mem_left hf hg

/-- A connected part of one colour lies in one disc. -/
theorem exists_face_of_isPreconnected [T2Space N] {b : Bool} {S : Set N} (hS : IsPreconnected S)
    {x : N} (hx : x ∈ S) (h : S ⊆ P.colourSet b) : ∃ f, P.colour f = b ∧ S ⊆ P.face f := by
  have := P.finite_face
  obtain ⟨f, hf, hxf⟩ := P.mem_colourSet.1 (h hx)
  refine ⟨f, hf, fun y hy => by_contra fun hyf => ?_⟩
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hS (P.face f)
    (⋃ g ∈ {g | g ≠ f ∧ P.colour g = b}, P.face g) (P.isClosed_face f)
    ((toFinite _).isClosed_biUnion fun g _ => P.isClosed_face g)
    (fun z hz => by
      obtain ⟨g, hg, hzg⟩ := P.mem_colourSet.1 (h hz)
      rcases eq_or_ne g f with rfl | hne
      · exact Or.inl hzg
      · exact Or.inr (mem_biUnion (show g ∈ {g | g ≠ f ∧ P.colour g = b} from ⟨hne, hg⟩) hzg))
    ⟨x, hx, hxf⟩
    (by
      obtain ⟨g, hg, hyg⟩ := P.mem_colourSet.1 (h hy)
      exact ⟨y, hy, mem_biUnion (show g ∈ {g | g ≠ f ∧ P.colour g = b} from
        ⟨fun e => hyf (e ▸ hyg), hg⟩) hyg⟩)
  obtain ⟨g, ⟨hne, hg⟩, hzg⟩ := mem_iUnion₂.1 hz'
  exact hne (P.face_injective (hg.trans hf.symm) hzg hz)

/-- At a rim point off the plain discs a shaded disc is on two sides of a colour chart, for by
invariance of domain it has no planar neighbourhood there. -/
theorem coord_two_of_mem_rim [T2Space N] {f : P.Face} (hf : P.colour f = true)
    {e : closedBall (0 : ℂ) 1 → N} (he : IsEmbedding e) (hef : range e = P.face f) :
    ∀ x ∈ range (e ∘ fun u : Circle => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩),
      x ∉ P.colourSet false → ∀ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3),
        P.IsColourChart φ → x ∈ φ.source → (φ x).1 2 = 0 := by
  rintro _ ⟨u, rfl⟩ hplain φ hφ hx
  simp only [Function.comp_apply] at hplain hx ⊢
  by_contra h2
  set z : closedBall (0 : ℂ) 1 := ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have h1 : 0 < (φ (e z)).1 1 :=
    lt_of_le_of_ne ((φ (e z)).2 1) fun h => hplain ((hφ _ hx false).2 h.symm)
  have h2 : 0 < (φ (e z)).1 2 := lt_of_le_of_ne ((φ (e z)).2 2) (Ne.symm h2)
  have h0 : (φ (e z)).1 0 = 0 :=
    (hφ _ hx true).1 (P.mem_colourSet.2 ⟨f, hf, hef ▸ mem_range_self z⟩)
  -- the side of the chart, as a map of the plane
  let γ : ℂ → EuclideanQuadrant 3 := fun d => ⟨!₂[0, |d.re|, |d.im|], fun i => by
    fin_cases i
    exacts [le_rfl, abs_nonneg _, abs_nonneg _]⟩
  have hγ : Continuous γ := by fun_prop
  set d₀ : ℂ := ⟨(φ (e z)).1 1, (φ (e z)).1 2⟩
  have hγ₀ : γ d₀ = φ (e z) := by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i <;> simp [γ, d₀, h0, abs_of_pos h1, abs_of_pos h2]
  have := P.finite_face
  set V := φ.target ∩
    φ.symm ⁻¹' (⋃ g ∈ {g | g ≠ f ∧ P.colour g = true}, P.face g)ᶜ
  have hV : IsOpen V := φ.isOpen_inter_preimage_symm
    ((toFinite _).isClosed_biUnion fun g _ => P.isClosed_face g).isOpen_compl
  set O := {d : ℂ | 0 < d.re ∧ 0 < d.im} ∩ γ ⁻¹' V
  have hO : IsOpen O := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)).inter (hV.preimage hγ)
  have hd₀ : d₀ ∈ O := by
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mem_preimage, hγ₀]
    refine ⟨φ.map_source hx, fun hc => ?_⟩
    rw [φ.left_inv hx] at hc
    obtain ⟨g, ⟨hne, hg⟩, hzg⟩ := mem_iUnion₂.1 hc
    exact hne (P.face_injective (hg.trans hf.symm) hzg (hef ▸ mem_range_self z))
  have hmem : ∀ d ∈ O, φ.symm (γ d) ∈ range e := fun d hd => by
    obtain ⟨g, hg, hdg⟩ := P.mem_colourSet.1 ((hφ _ (φ.map_target hd.2.1) true).2
      (by rw [φ.right_inv hd.2.1]; simp [γ, sideCoord]))
    rw [hef]
    by_contra hdf
    exact hd.2.2 (mem_biUnion (show g ∈ {g | g ≠ f ∧ P.colour g = true} from
      ⟨fun e => hdf (e ▸ hdg), hg⟩) hdg)
  classical
  let F : ℂ → ℂ := fun d => if h : φ.symm (γ d) ∈ range e then
    (he.toHomeomorph.symm ⟨_, h⟩ : closedBall (0 : ℂ) 1) else 0
  have hFe : ∀ d ∈ O, ∃ w : closedBall (0 : ℂ) 1, F d = w ∧ e w = φ.symm (γ d) := fun d hd =>
    ⟨he.toHomeomorph.symm ⟨_, hmem d hd⟩, by simp only [F, dif_pos (hmem d hd)],
      congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, hmem d hd⟩)⟩
  have hFc : ContinuousOn F O := by
    have hc : ContinuousOn (fun d => φ.symm (γ d)) O :=
      φ.continuousOn_symm.comp hγ.continuousOn fun d hd => hd.2.1
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    refine (continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
      (hc.subtype_mk fun d => hmem d.1 d.2))).congr fun d => ?_
    simp only [Set.domRestrict, Function.comp_apply, F, dif_pos (hmem d.1 d.2)]
  have hFi : InjOn F O := fun a ha b hb hab => by
    obtain ⟨v, hv, hva⟩ := hFe a ha
    obtain ⟨w, hw, hwb⟩ := hFe b hb
    rw [hv, hw] at hab
    have h := φ.symm.injOn ha.2.1 hb.2.1 (hva.symm.trans ((congrArg e (Subtype.ext hab)).trans hwb))
    have hc : ∀ i, (γ a).1 i = (γ b).1 i := fun i => by rw [h]
    exact Complex.ext (by simpa [γ, abs_of_pos ha.1.1, abs_of_pos hb.1.1] using hc 1)
      (by simpa [γ, abs_of_pos ha.1.2, abs_of_pos hb.1.2] using hc 2)
  -- an open set of the plane in the closed disc misses the circle
  have hsub : F '' O ⊆ closedBall 0 1 := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨w, hw, -⟩ := hFe d hd
    exact hw ▸ w.2
  have hz : (u : ℂ) ∈ F '' O := by
    obtain ⟨w, hw, hwe⟩ := hFe d₀ hd₀
    rw [hγ₀, φ.left_inv hx] at hwe
    exact ⟨d₀, hd₀, by rw [hw, he.injective hwe]⟩
  have hball := interior_maximal hsub (Brouwer.isOpen_image_of_injOn hO hFc hFi) hz
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, Circle.norm_coe] at hball
  exact lt_irrefl _ hball

/-- **The rim of a shaded disc.** It is a circle; the disc meets the plain discs and what else
of the boundary is off the shaded discs only there, and each of its points is plain or on the third
side in every colour chart. -/
theorem exists_rim [T2Space N] {f : P.Face} (hf : P.colour f = true) :
    ∃ r : Circle → N, IsEmbedding r ∧ range r ⊆ P.face f ∧ (∀ x ∈ P.face f,
      x ∈ P.colourSet false ∨ x ∈ closure (boundary 3 N \ P.colourSet true) → x ∈ range r) ∧
      ∀ x ∈ range r, x ∉ P.colourSet false → ∀ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3),
        P.IsColourChart φ → x ∈ φ.source → (φ x).1 2 = 0 := by
  obtain ⟨e, he, hef⟩ := P.exists_disc f
  let j : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (f := j) (g := Subtype.val) (by fun_prop) continuous_subtype_val
      IsEmbedding.subtypeVal
  refine ⟨e ∘ j, he.comp hj, range_subset_iff.2 fun u => hef ▸ mem_range_self (j u),
    fun x hx hxout => ?_, ?_⟩
  swap
  · exact P.coord_two_of_mem_rim hf he hef
  obtain ⟨z, rfl⟩ := hef ▸ hx
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
  refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (le_of_not_gt fun hz => ?_)
  obtain ⟨φ, hzφ, hφ⟩ := P.exists_octantChart (e z)
  have h0 : ∀ w : closedBall (0 : ℂ) 1, e w ∈ φ.source → (φ (e w)).1 0 = 0 := fun w hw =>
    (hφ _ hw).1.1 ⟨f, hf, hef ▸ mem_range_self w⟩
  classical
  let E : ℂ → N := fun w => if h : ‖w‖ ≤ 1 then e ⟨w, mem_closedBall_zero_iff.2 h⟩ else e z
  have hE : ContinuousOn E (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (he.continuous.comp
      (continuous_inclusion (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)))).congr fun w => ?_
    simp [E, le_of_lt (mem_ball_zero_iff.1 w.2), Set.inclusion]
  set O : Set ℂ := ball 0 1 ∩ E ⁻¹' φ.source
  have hO : IsOpen O := hE.isOpen_inter_preimage isOpen_ball φ.open_source
  set g : ℂ → ℂ := fun w => ⟨(φ (E w)).1 1, (φ (E w)).1 2⟩
  have hEe : ∀ w ∈ O, ∃ w' : closedBall (0 : ℂ) 1, (w' : ℂ) = w ∧ E w = e w' := fun w hw =>
    ⟨⟨w, ball_subset_closedBall hw.1⟩, rfl, by
      simp [E, le_of_lt (mem_ball_zero_iff.1 hw.1)]⟩
  have hgc : ContinuousOn g O := by
    have h2 : ContinuousOn (fun w => (φ (E w)).1) O :=
      continuous_subtype_val.comp_continuousOn
        (φ.continuousOn.comp (hE.mono inter_subset_left) fun w hw => hw.2)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((((PiLp.continuous_apply 2 _ 1).comp_continuousOn h2).prodMk
        ((PiLp.continuous_apply 2 _ 2).comp_continuousOn h2)))
  have hgi : InjOn g O := fun v hv w hw hvw => by
    obtain ⟨v', hv', hEv⟩ := hEe v hv
    obtain ⟨w', hw', hEw⟩ := hEe w hw
    have key : φ (E v) = φ (E w) := by
      apply EuclideanQuadrant.ext
      ext i
      fin_cases i
      · exact ((hEv ▸ h0 v' (hEv ▸ hv.2) : (φ (E v)).1 0 = 0)).trans
          ((hEw ▸ h0 w' (hEw ▸ hw.2) : (φ (E w)).1 0 = 0)).symm
      · exact congrArg Complex.re hvw
      · exact congrArg Complex.im hvw
    rw [← hv', ← hw', he.injective (hEv.symm.trans ((φ.injOn hv.2 hw.2 key).trans hEw))]
  have hzO : (z : ℂ) ∈ O := ⟨mem_ball_zero_iff.2 hz, by
    simpa [E, le_of_lt hz] using hzφ⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1
    (Brouwer.isOpen_image_of_injOn hO hgc hgi) _ ⟨_, hzO, rfl⟩
  have hEz : E z = e z := by simp [E, le_of_lt hz]
  have hmem : ∀ d : ℂ, ‖d‖ < ρ →
      0 ≤ (g z - d).re ∧ 0 ≤ (g z - d).im := fun d hd => by
    obtain ⟨w, -, hw⟩ := hsub (show g z - d ∈ ball (g z) ρ by simpa [mem_ball_iff_norm] using hd)
    rw [← hw]
    exact ⟨(φ (E w)).2 1, (φ (E w)).2 2⟩
  have h1 : 0 < (φ (e z)).1 1 := by
    have := (hmem (ρ / 2 : ℝ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]; linarith)).1
    simp [g, hEz] at this
    linarith
  have h2 : 0 < (φ (e z)).1 2 := by
    have := (hmem ((ρ / 2 : ℝ) * Complex.I) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ),
        Complex.norm_I, mul_one]; linarith)).2
    simp [g, hEz] at this
    linarith
  rcases hxout with hplain | hcl
  · exact h1.ne' ((hφ _ hzφ).2.1 (P.mem_colourSet.1 hplain))
  set U := φ.source ∩ φ ⁻¹' {v | 0 < v.1 1 ∧ 0 < v.1 2}
  have hU : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source
    ((isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)))
  obtain ⟨y, ⟨hy, hy1, hy2⟩, hyb, hys⟩ :=
    mem_closure_iff.1 hcl U hU ⟨hzφ, h1, h2⟩
  refine hys (P.mem_colourSet.2 ((hφ y hy).1.2 (by_contra fun hy0 => ?_)))
  obtain ⟨c, hc⟩ := exists_chart_of_coord_ne_zero φ hy fun i => by
    fin_cases i
    exacts [hy0, hy1.ne', hy2.ne']
  exact notMem_boundary_of_mem_source c hc hyb

/-- A shaded side of a square is a limit of boundary points off the shaded discs. -/
theorem side_mem_closure {q : I × I → N} (hq : Continuous q) (hb : range q ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1))
    {s : I} (hs01 : s = 0 ∨ s = 1) (t : I) :
    q (s, t) ∈ closure (boundary 3 N \ P.colourSet true) := by
  have : DenselyOrdered I := inferInstance
  have h1 : s ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    rcases hs01 with rfl | rfl <;> simp
  refine map_mem_closure (f := fun s' => q (s', t)) (hq.comp (by fun_prop)) h1
    fun s' hs' => ⟨hb ⟨_, rfl⟩, fun hc => ?_⟩
  rcases (hs _).1.1 (P.mem_colourSet.1 hc) with e | e
  exacts [hs'.1.ne' e, hs'.2.ne e]

/-- **The four discs round a square.** The two shaded sides lie in different discs and so do the
two plain ones. -/
theorem exists_square_faces [T2Space N] {q : I × I → N} (hq : IsEmbedding q)
    (hb : range q ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) :
    ∃ f f' g g', P.colour f = true ∧ P.colour f' = true ∧ P.colour g = false ∧
      P.colour g' = false ∧ f ≠ f' ∧ g ≠ g' ∧ (∀ t, q (0, t) ∈ P.face f) ∧
      (∀ t, q (1, t) ∈ P.face f') ∧ (∀ t, q (t, 0) ∈ P.face g) ∧ ∀ t, q (t, 1) ∈ P.face g' := by
  have hside : ∀ (b : Bool) (γ : I → I × I), Continuous γ →
      (∀ t, ∃ f, P.colour f = b ∧ q (γ t) ∈ P.face f) →
      ∃ f, P.colour f = b ∧ ∀ t, q (γ t) ∈ P.face f := fun b γ hγ h => by
    obtain ⟨f, hf, hsub⟩ := P.exists_face_of_isPreconnected
      (isPreconnected_range (hq.continuous.comp hγ)) (mem_range_self 0)
      (range_subset_iff.2 fun t => P.mem_colourSet.2 (h t))
    exact ⟨f, hf, fun t => hsub (mem_range_self t)⟩
  obtain ⟨f, hf, hL⟩ := hside true (fun t => (0, t)) (by fun_prop)
    fun t => (hs _).1.2 (Or.inl rfl)
  obtain ⟨f', hf', hR⟩ := hside true (fun t => (1, t)) (by fun_prop)
    fun t => (hs _).1.2 (Or.inr rfl)
  obtain ⟨g, hg, hB⟩ := hside false (fun t => (t, 0)) (by fun_prop)
    fun t => (hs _).2.2 (Or.inl rfl)
  obtain ⟨g', hg', hT⟩ := hside false (fun t => (t, 1)) (by fun_prop)
    fun t => (hs _).2.2 (Or.inr rfl)
  -- a plain point of a shaded side is one of its ends
  have hends : ∀ {s : I} {h : P.Face} {t : I}, P.colour h = false → q (s, t) ∈ P.face h →
      h = g ∧ t = 0 ∨ h = g' ∧ t = 1 := fun {s h t} hh ht => by
    rcases (hs _).2.1 ⟨h, hh, ht⟩ with e | e <;> simp only at e <;> subst e
    · exact Or.inl ⟨P.face_injective (hh.trans hg.symm) ht (hB s), rfl⟩
    · exact Or.inr ⟨P.face_injective (hh.trans hg'.symm) ht (hT s), rfl⟩
  have hI : (0 : I) ≠ 1 := zero_ne_one
  have hout := fun s hs01 t => P.side_mem_closure hq.continuous hb hs (s := s) hs01 t
  have harc : ∀ {x : N} {h : P.Face}, P.colour h = false → x ∈ P.face f → x ∈ P.face h →
      IsPreconnected (P.face f ∩ P.face h) := fun {x h} hh hx hx' => by
    obtain ⟨α, hα, hαr⟩ := P.inter_arc f h (by simp [hf, hh]) ⟨x, hx, hx'⟩
    exact hαr ▸ isPreconnected_range hα.continuous
  obtain ⟨r, hr, -, hrim, -⟩ := P.exists_rim hf
  -- fewer than three discs meet `f` if a union of pieces of their kind covers the rim
  have hfew : ∀ (M : Set N) (T : Set P.Face), range r ⊆ M →
      (∀ x ∈ M, ∀ h, P.colour h = false → x ∈ P.face h → h ∈ T) → T ⊆ {g, g'} → False :=
    fun M T hM hMT hT' => by
    have hsub : {h | P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty} ⊆ {g, g'} := by
      rintro h ⟨hh, x, hx, hx'⟩
      exact hT' (hMT x (hM (hrim x hx (Or.inl (P.mem_colourSet.2 ⟨h, hh, hx'⟩)))) h hh hx')
    have h3 := ncard_le_ncard hsub (toFinite _)
    rw [P.ncard_shaded f hf] at h3
    exact absurd (h3.trans (ncard_insert_le g {g'})) (by simp)
  set L := range fun t => q (0, t)
  have hLc : IsPreconnected L := isPreconnected_range (hq.continuous.comp (by fun_prop))
  have hLr : L ⊆ range r :=
    range_subset_iff.2 fun t => hrim _ (hL t) (Or.inr (hout 0 (Or.inl rfl) t))
  have hAr : ∀ {h : P.Face}, P.colour h = false → P.face f ∩ P.face h ⊆ range r :=
    fun {h} hh x hx => hrim x hx.1 (Or.inl (P.mem_colourSet.2 ⟨h, hh, hx.2⟩))
  have hA := harc hg (hL 0) (hB 0)
  have hgg : g ≠ g' := fun e => by
    subst e
    have hint : L ∩ (P.face f ∩ P.face g) = {q (0, 0), q (0, 1)} := by
      refine Subset.antisymm ?_ (insert_subset ⟨⟨0, rfl⟩, hL 0, hB 0⟩
        (singleton_subset_iff.2 ⟨⟨1, rfl⟩, hL 1, hT 0⟩))
      rintro _ ⟨⟨t, rfl⟩, -, ht⟩
      rcases hends hg ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    refine hfew _ {g} (subset_union_of_not_isPreconnected_inter hr hLc hA hLr (hAr hg)
      (hint ▸ not_isPreconnected_pair fun e => hI (congrArg Prod.snd (hq.injective e)))) ?_
      (by simp)
    rintro x (⟨t, rfl⟩ | hx) h hh hx'
    · rcases hends hh hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    · exact P.face_injective (hh.trans hg.symm) hx' hx.2
  refine ⟨f, f', g, g', hf, hf', hg, hg', fun e => ?_, hgg, hL, hR, hB, hT⟩
  subst e
  set R := range fun t => q (1, t)
  have hRc : IsPreconnected R := isPreconnected_range (hq.continuous.comp (by fun_prop))
  have hRr : R ⊆ range r :=
    range_subset_iff.2 fun t => hrim _ (hR t) (Or.inr (hout 1 (Or.inr rfl) t))
  have hM : IsPreconnected ((L ∪ P.face f ∩ P.face g) ∪ R) :=
    IsPreconnected.union (q (1, 0)) (Or.inr ⟨hR 0, hB 1⟩) ⟨0, rfl⟩
      (hLc.union (q (0, 0)) ⟨0, rfl⟩ ⟨hL 0, hB 0⟩ hA) hRc
  have hint : ((L ∪ P.face f ∩ P.face g) ∪ R) ∩ (P.face f ∩ P.face g') =
      {q (0, 1), q (1, 1)} := by
    refine Subset.antisymm ?_ (insert_subset ⟨Or.inl (Or.inl ⟨1, rfl⟩), hL 1, hT 0⟩
      (singleton_subset_iff.2 ⟨Or.inr ⟨1, rfl⟩, hR 1, hT 1⟩))
    rintro x ⟨(⟨t, rfl⟩ | hx) | ⟨t, rfl⟩, -, ht⟩
    · rcases hends hg' ht with ⟨e, -⟩ | ⟨-, rfl⟩
      exacts [absurd e.symm hgg, by simp]
    · exact absurd (P.face_injective (hg.trans hg'.symm) hx.2 ht) hgg
    · rcases hends hg' ht with ⟨e, -⟩ | ⟨-, rfl⟩
      exacts [absurd e.symm hgg, by simp]
  refine hfew _ {g, g'} (subset_union_of_not_isPreconnected_inter hr hM (harc hg' (hL 1) (hT 0))
    (union_subset (union_subset hLr (hAr hg)) hRr) (hAr hg')
    (hint ▸ not_isPreconnected_pair fun e => hI (congrArg Prod.fst (hq.injective e)))) ?_ Subset.rfl
  rintro x (((⟨t, rfl⟩ | hx) | ⟨t, rfl⟩) | hx) h hh hx'
  · rcases hends hh hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · exact Or.inl (P.face_injective (hh.trans hg.symm) hx' hx.2)
  · rcases hends hh hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · exact Or.inr (P.face_injective (hh.trans hg'.symm) hx' hx.2)

end ColourPattern

end Manifold3

end
