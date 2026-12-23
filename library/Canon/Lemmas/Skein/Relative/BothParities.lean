/-
The basis theorem for relative skein modules fails when the bands may have half twists of both
parities.
-/
import Canon.Lemmas.FurtherNotions.ArcFraming.Multicurve
import Canon.Lemmas.FurtherNotions.LinkDirections.Span
import Canon.Lemmas.Skein.Relative.FamilyClasses
import Canon.Lemmas.Surface.SmoothRelMulticurveExamples
import Canon.Lemmas.MixedLemmas.Skein.LevelSkein

/-!
# Relative skein modules with bands of both parities

Przytycki's Theorem 3.10 describes a basis of the relative Kauffman bracket skein module of a bundle
of intervals over a surface: one framing of each system of curves of the surface.  It is a theorem
on the bands which respect the directions of the framed points, that is, which have half twists of
one parity.  For the bands of both parities it is false.  Over two framed points the framings of the
systems of curves never span, whichever framings are taken.

## Main results

* `Skein.BothParities.span_ne_top`: over two framed points no choice of framings spans the module of
  all relative framed links.
* `Skein.BothParities.exists_span_ne_top`: an example over the half-plane.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.BothParities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {ξ : Fin 2 → ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Two framed points have, up to a change of both directions, the given directions and one other
choice. -/
theorem redirect_cases {δ δ' : Fin 2 → ℝ} (hδ : ∀ i, |δ i| = 1) (hδ' : ∀ i, |δ' i| = 1)
    {q : (Fin 2 → ℝ → W) → Prop} (hq : ∀ ζ, q ζ → q fun i t => ζ i (-t))
    (h : q fun i t => ξ i (δ' i * t)) :
    q (fun i t => ξ i (δ i * t)) ∨ q (EitherWay.turned fun i t => ξ i (δ i * t)) := by
  refine EitherWay.redirect_cases (δ := fun i => δ i * δ' i)
    (fun i => by rw [abs_mul, hδ, hδ', one_mul]) hq ?_
  convert h using 4 with i t
  rw [← mul_assoc, ← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ i), one_mul]

/-- On two framed points the module of all relative framed links projects to that of the bands which
respect given directions. -/
theorem exists_linearMap (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ)
    (hξ : IsFramedPoints I univ ξ) {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| = 1) :
    ∃ G : FamilySkeinModule o univ ξ R A {K | IsRelLink I univ ξ K} →ₗ[R]
        Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A,
      ∀ L, IsRelLink I univ ξ L → G (.mk o univ ξ R A _ L) = .mk o univ _ R A L := by
  have hη := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ
  have hz : ∀ {L}, Directed.IsRelLink I univ (EitherWay.turned fun i t => ξ i (δ i * t)) L →
      Directed.RelSkeinModule.mk o univ (fun i t => ξ i (δ i * t)) R A L = 0 := fun h =>
    Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _ fun h' =>
      EitherWay.not_isRelLink_turned hη h' h
  refine ⟨FamilySkeinModule.lift (Directed.RelSkeinModule.mk o univ (fun i t => ξ i (δ i * t)) R A)
    (fun L L' h => ?_) (fun Lp L0 Li h => ?_) (fun L L' h => ?_), fun L hL =>
    FamilySkeinModule.lift_mk _ _ _ _ (FamilySkeinModule.Link.ofMem hL hL)⟩
  · obtain ⟨δ', hδ', h⟩ := h.exists_sign hξ
    rcases redirect_cases hδ hδ' (q := fun ζ => Directed.RelBandIsotopic I univ ζ L.1.1 L'.1.1)
      (fun ζ h => h.comp_neg) h with h | h
    · exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h
    · rw [hz h.isRelLink_fst, hz h.isRelLink_snd]
  · obtain ⟨δ', hδ', h⟩ := h.exists_sign
    rcases redirect_cases hδ hδ'
      (q := fun ζ => Directed.IsRelSkeinTriple o univ ζ Lp.1.1 L0.1.1 Li.1.1)
      (fun ζ h => h.comp_neg) h with h | h
    · exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ h
    · rw [hz h.isRelLink_pos, hz h.1, hz h.2.1, smul_zero, smul_zero, add_zero]
  · obtain ⟨δ', hδ', h⟩ := h.exists_sign
    rcases redirect_cases hδ hδ'
      (q := fun ζ => Directed.IsRelTrivialUnion o univ ζ L.1.1 L'.1.1)
      (fun ζ h => ⟨h.1.comp_neg, h.2.1.comp_neg, h.2.2⟩) h with h | h
    · exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ h
    · rw [hz h.1, hz h.2.1, smul_zero, neg_zero]

/-- A framing for directed framed points is one for the reversed directions. -/
theorem isRelFramingOf_comp_neg {k : ℕ} {ξ : Fin k → ℝ → W} {L K : Set W}
    (h : IsRelFramingOf I univ ξ L K) : IsRelFramingOf I univ (fun i t => ξ i (-t)) L K := by
  obtain ⟨hL, n, m, b, a, hp, rfl, rfl⟩ := h
  have h1 := (IsDirectedRelLink.comp_neg ⟨hL, n, m, b, a, hp, rfl⟩).1
  refine ⟨h1, n, m, b, _, hp.comp_neg, by rw [arcSet_reverse], ?_⟩
  ext x
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, s, h0, h1, rfl⟩
    exact ⟨j, 1 - s, by linarith, by linarith, by rw [sub_sub_cancel]⟩
  · rintro ⟨j, s, h0, h1, h⟩
    exact ⟨j, 1 - s, by linarith, by linarith, h⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **The basis theorem is false for bands of both parities.**  Let `W` be an oriented bundle of
intervals with zero section `s` over a surface `F` every component of which meets the boundary, and
let there be two framed points whose centres lie on the zero section over the boundary of `F`.  For
each isotopy class `c` of smooth relative multicurves with these end points let `L c` be a framing
of a member of `c`, by bands which run through the framed points in either direction.  If there is
such a class at all, the classes of the links `L c` do not span the skein module of all relative
framed links. -/
theorem span_ne_top (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    [Nontrivial R] (A : Rˣ) (hξ : IsFramedPoints I univ ξ)
    (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F)
    [Nonempty (Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0})]
    (L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W)
    (hL : ∀ c, ∃ C ∈ c, ∃ δ : Fin 2 → ℝ, (∀ i, |δ i| = 1) ∧
      IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) (L c) (s '' C)) :
    Submodule.span R (range fun c =>
      FamilySkeinModule.mk o univ ξ R A {K | IsRelLink I univ ξ K} (L c)) ≠ ⊤ := by
  intro htop
  obtain ⟨c₀⟩ := ‹Nonempty (Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0})›
  have hlink : ∀ {δ : Fin 2 → ℝ}, (∀ i, |δ i| = 1) → ∀ {K},
      IsRelLink I univ (fun i t => ξ i (δ i * t)) K → IsRelLink I univ ξ K := by
    rintro δ hδ K ⟨n, m, b, a, ⟨⟨δ', hδ', hp⟩, ht⟩, hK⟩
    exact ⟨n, m, b, a, ⟨⟨fun i => δ i * δ' i, fun i => by rw [abs_mul, hδ, hδ', one_mul],
      by simpa only [mul_assoc] using hp⟩, ht⟩, hK⟩
  -- the directions which the link `L c₀` does not respect
  obtain ⟨C₀, -, δ₀, hδ₀, -, n, m, b, a, hp, hab, -⟩ := hL c₀
  obtain ⟨δ, hδ, hδδ⟩ : ∃ δ : Fin 2 → ℝ, (∀ i, |δ i| = 1) ∧
      EitherWay.turned (fun i t => ξ i (δ₀ i * t)) = fun i t => ξ i (δ i * t) :=
    ⟨fun i => δ₀ i * (![-1, 1] : Fin 2 → ℝ) i, fun i => by
      rw [abs_mul, hδ₀, one_mul]
      fin_cases i <;> simp, by
      ext i t
      simp only [EitherWay.turned, mul_assoc]⟩
  have hη := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ
  have hnot : ¬ Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) (L c₀) := hδδ ▸
    EitherWay.not_isRelLink_turned (FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ₀)
      ⟨n, m, b, a, hp, hab⟩
  -- framings which respect them, among them those links `L c` which do
  have hex : ∀ c, ∃ K, (∃ C ∈ c, IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) K (s '' C)) ∧
      (Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) (L c) → K = L c) := fun c => by
    obtain ⟨C, hC, δ', hδ', h⟩ := hL c
    by_cases hd : Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) (L c)
    · refine ⟨L c, ⟨C, hC, ?_⟩, fun _ => rfl⟩
      refine (redirect_cases hδ hδ' (q := fun ζ => IsRelFramingOf I univ ζ (L c) (s '' C))
        (fun _ => isRelFramingOf_comp_neg) h).resolve_right fun h => ?_
      obtain ⟨-, n, m, b, a, hp, hab, -⟩ := h
      exact EitherWay.not_isRelLink_turned hη hd ⟨n, m, b, a, hp, hab⟩
    · obtain ⟨K, hK⟩ := FurtherNotions.ArcFraming.exists_isRelFramingOf_zeroSection hI hps hη
        (fun i => by simpa using image_subset_range _ _ (hc i)) (C := C) (by simpa using hC.1)
      exact ⟨K, ⟨C, hC, hK⟩, fun h => absurd h hd⟩
  choose L' hL' hLL' using hex
  have hbasis := (FurtherNotions.LinkDirections.free_and_basis hI o hps hF R A hη).2
  have hP : {x : F | ∃ i, s x = ξ i (δ i * 0)} = {x : F | ∃ i, s x = ξ i 0} := by
    simp only [mul_zero]
  rw [hP] at hbasis
  obtain ⟨G, hG⟩ := exists_linearMap o R A hξ hδ
  -- the link `L c₀` goes to zero, so that the image of `L' c₀` is a combination of other elements
  refine (hbasis (by simpa using hc) L' fun c => ?_).1.notMem_span_image (s := {c₀}ᶜ) (x := c₀)
    (by simp) ?_
  · obtain ⟨C, hC, -, n, m, b, a, hp, hab, h⟩ := hL' c
    exact ⟨C, hC, ⟨n, m, b, a, hp, hab⟩, n, m, b, a, hp, hab, h⟩
  obtain ⟨C, -, h₀, -⟩ := hL' c₀
  have hmem := Submodule.mem_map_of_mem (f := G) (htop ▸ Submodule.mem_top
    (x := FamilySkeinModule.mk o univ ξ R A {K | IsRelLink I univ ξ K} (L' c₀)))
  rw [hG _ (hlink hδ h₀), Submodule.map_span] at hmem
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨C, -, δ', hδ', h, -⟩ := hL c
  rw [hG _ (hlink hδ' h)]
  by_cases hd : Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) (L c)
  · exact Submodule.subset_span ⟨c, fun h => hnot (h ▸ hd), congrArg _ (hLL' c hd)⟩
  · rw [Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _ hd]
    exact Submodule.zero_mem _

section HalfPlane

open RelFibred Surface.HalfPlaneArcs MixedLemmas.Skein

attribute [local instance] HalfPlaneBand.t2Space_euclideanHalfSpace

/-- **An example.**  In the closed half-plane times the unit interval there are two framed points on
the middle level over the edge such that the framings of the systems of curves, whichever are taken,
do not span the skein module of all relative framed links, over any non-trivial ring. -/
theorem exists_span_ne_top (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    let J := (𝓡∂ 2).prod (𝓡∂ 1)
    let s : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 × unitInterval := fun y =>
      (y, unitInterval.half)
    ∃ (o : Manifold.Orientation J (EuclideanHalfSpace 2 × unitInterval))
      (ξ : Fin 2 → ℝ → EuclideanHalfSpace 2 × unitInterval), IsFramedPoints J univ ξ ∧
      (∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ∧
      ∀ L : Surface.SmoothRelMulticurveClass {x | ∃ i, s x = ξ i 0} → Set _,
        (∀ c, ∃ C ∈ c, ∃ δ : Fin 2 → ℝ, (∀ i, |δ i| = 1) ∧
          IsRelFramingOf J univ (fun i t => ξ i (δ i * t)) (L c) (s '' C)) →
        Submodule.span R (range fun c =>
          FamilySkeinModule.mk o univ ξ R A {K | IsRelLink J univ ξ K} (L c)) ≠ ⊤ := by
  intro J s
  have hps : Manifold.IsIBundleWithZeroSection J (𝓡∂ 2) Prod.fst s :=
    isIBundleWithZeroSection_fst
  let oF : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
    .ofModel (𝓡∂ 2) (Module.finBasis ℝ _).orientation
  -- half discs about the points `(0, -3)` and `(0, 3)`
  let c : Fin 2 → ℝ := ![-3, 3]
  let χ : Fin 2 → OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) := fun i =>
    (shiftChart (c i)).symm.trans (.ofSet {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2}
      (isOpen_lt (by fun_prop) continuous_const))
  have hχ : ∀ i x t, (χ i).symm (halfPoint x t) = halfPoint x (t + c i) := fun i x t =>
    Subtype.ext (by
      show (shiftChart (c i) (halfPoint x t)).1 = _
      rw [shiftChart, coe_stretchChart_apply, halfPoint_val, halfPoint_val]
      simp)
  have hst : IsStandardEnds s (fun i t => collarBand s (χ i) (0, t)) χ :=
    { isSmoothChart := fun i => by
        refine SurfaceDiagram.IsSmoothChart.trans ⟨?_, ?_⟩ contMDiffOn_id contMDiffOn_id
        · exact contMDiffOn_stretchChart_symm one_pos one_ne_zero _
            (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun y => y + -c i).contDiffOn
        · exact contMDiffOn_stretchChart one_pos one_ne_zero _
            (contDiff_id.add contDiff_const).contDiffOn
      ball_subset := fun i z hz => ⟨hz, mem_univ _⟩
      disjoint := fun i j hij => disjoint_left.2 fun x hi hj => by
        have key : ∀ i, x ∈ (χ i).source → |x.1 1 - c i| < 2 := fun i hx => by
          have h1 : ((shiftChart (c i)).symm x).1 1 = x.1 1 - c i := by
            show (1 : ℝ)⁻¹ * (x.1 1 + -c i) = x.1 1 - c i
            ring
          rw [← h1]
          exact (PiLp.norm_apply_le (p := 2) ((shiftChart (c i)).symm x).1 1).trans_lt hx.2
        have h0 := abs_lt.1 (key _ hi)
        have h1 := abs_lt.1 (key _ hj)
        fin_cases i <;> fin_cases j <;> simp [c] at hij h0 h1 <;> linarith
      apply_eq := fun _ _ _ => rfl }
  have hξ := isFramedPoints_of_isStandardEnds hps.isSectioned hst
  have hcentre : ∀ i, collarBand s (χ i) (0, 0) = s (bpt (c i)) := fun i => by
    show s ((χ i).symm (halfPoint 0 0)) = _
    rw [hχ, zero_add]
    exact congrArg s (Subtype.ext (by rw [halfPoint_val, max_self]; rfl))
  have hc : ∀ i, collarBand s (χ i) (0, 0) ∈ s '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    fun i => hcentre i ▸ mem_image_of_mem s (bpt_mem_boundary _)
  have hP : {x | ∃ i, s x = collarBand s (χ i) (0, 0)} =
      {bpt (-3), bpt 3} := by
    ext x
    simp only [hcentre, Fin.exists_fin_two]
    exact or_congr ⟨fun h => congrArg Prod.fst h, fun h => congrArg s h⟩
      ⟨fun h => congrArg Prod.fst h, fun h => congrArg s h⟩
  have hne : Nonempty (Surface.SmoothRelMulticurveClass
      {x | ∃ i, s x = collarBand s (χ i) (0, 0)}) := by
    rw [hP]
    exact ⟨.mk _ (isSmoothRelMulticurve_arch (by norm_num) one_pos)⟩
  exact ⟨oF.prod (Manifold.Orientation.icc 0 1), _, hξ, hc,
    span_ne_top (by simp) _ hps (fun x => ⟨bpt 0, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial, bpt_mem_boundary 0⟩) R A hξ hc⟩

end HalfPlane

end Skein.BothParities
