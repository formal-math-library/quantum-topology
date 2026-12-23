import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternSurface
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.MeridianBand

/-!
# Bands across regions between two tori

A band across a region between two tori is a thickened annulus which meets each torus in a
standard band round the meridian. The annulus across the region of a pattern tube becomes one
after a change of the parametrisations of the two tori.

## Main definitions

* `Canon.CompanionTorus.IsTorusBand`: a band across a region between two tori.

## Main results

* `Canon.CompanionTorus.IsPatternTube.exists_isTorusBand`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon

namespace CompanionTorus

/-- A band across a compact region of `S¹ × ℂ` bounded by two tori: a thickened annulus meeting
each torus in the standard band round its meridian, injective on fundamental groups, the first
torus carrying the fundamental group of the region. -/
structure IsTorusBand {X : Set (Circle × ℂ)} (b : C((Circle × I) × ℝ, X)) (o i : C(Torus, X)) :
    Prop where
  isCompact : IsCompact X
  isTopologicalManifoldWithBoundary : IsTopologicalManifoldWithBoundary 3 X
  manifoldBoundary_eq : manifoldBoundary 3 X = range o ∪ range i
  interior_eq : interior X = Subtype.val '' (range o ∪ range i)ᶜ
  isOpenEmbedding : IsOpenEmbedding b
  injective_outer : Injective o
  injective_inner : Injective i
  disjoint : Disjoint (range o) (range i)
  outer_iff : ∀ z r t, b ((z, r), t) ∈ range o ↔ r = 0
  inner_iff : ∀ z r t, b ((z, r), t) ∈ range i ↔ r = 1
  outer_eq : ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
    b ((z, 0), 1 / (2 * π) * s) = o (Circle.exp s, z)
  inner_eq : ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
    b ((z, 1), 1 / (2 * π) * s) = i (Circle.exp s, z)
  injective_core : ∀ a, Injective (FundamentalGroup.map
    (⟨fun a => b (a, 0), by fun_prop⟩ : C(Circle × I, X)) a)
  bijective_outer : ∀ x, Bijective (FundamentalGroup.map o x)

/-- The band induced on a torus by a band that meets it in one of its ends. -/
theorem exists_endBand {X : Type*} [TopologicalSpace X] [T2Space X]
    {b : C((Circle × I) × ℝ, X)} (hb : IsOpenEmbedding b) {o : C(Torus, X)} (ho : Injective o)
    {r₀ : I} (h : ∀ z r t, b ((z, r), t) ∈ range o ↔ r = r₀) :
    ∃ j : Circle × ℝ → Torus, IsOpenEmbedding j ∧ ∀ z t, o (j (z, t)) = b ((z, r₀), t) := by
  let E : Torus ≃ₜ range o := (o.continuous.isClosedEmbedding ho).isEmbedding.toHomeomorph
  let k : Circle × ℝ ≃ₜ (b ⁻¹' range o : Set ((Circle × I) × ℝ)) :=
    { toFun := fun p => ⟨((p.1, r₀), p.2), (h _ _ _).2 rfl⟩
      invFun := fun q => (q.1.1.1, q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟨z, r⟩, t⟩, hq⟩ =>
        Subtype.ext (Prod.ext (Prod.ext rfl ((h z r t).1 hq).symm) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨E.symm ∘ (range o).restrictPreimage b ∘ k,
    E.symm.isOpenEmbedding.comp ((hb.restrictPreimage _).comp k.isOpenEmbedding), fun z t => ?_⟩
  exact congrArg Subtype.val (E.apply_symm_apply _)

/-- A band meeting the curve `S¹` of meridian slope is straightened by a reparametrisation. -/
theorem exists_straightened_end {X : Type*} [TopologicalSpace X] [T2Space X]
    {b : C((Circle × I) × ℝ, X)} (hb : IsOpenEmbedding b) {o : C(Torus, X)} (ho : Injective o)
    {r₀ : I} (h : ∀ z r t, b ((z, r), t) ∈ range o ↔ r = r₀)
    (hm : range (fun z => b ((z, r₀), 0)) = o '' SolidTorus.meridian) :
    ∃ T : Torus ≃ₜ Torus, ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
      b ((z, r₀), 1 / (2 * π) * s) = o (T (Circle.exp s, z)) := by
  obtain ⟨j, hj, hjb⟩ := exists_endBand hb ho h
  have hrange : range (fun z => j (z, 0)) = range (torusCurve 1 0) := by
    refine ho.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans ?_ (hm.trans ?_)
    · exact congrArg range (funext fun z => hjb z 0)
    · ext x
      constructor
      · rintro ⟨⟨p, q⟩, (rfl : p = 1), rfl⟩
        exact ⟨q, by simp [torusCurve]⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(1, z), rfl, by simp [torusCurve]⟩
  obtain ⟨T, hT⟩ := exists_homeomorph_meridianBand hj (hrange.symm ▸ ⟨_, rfl⟩)
  exact ⟨T, fun z s hs => by rw [← hjb, hT z s hs]⟩

variable {f : Circle × ℂ → Circle × ℂ}

/-- **The straightened band.** If the outer torus carries the fundamental group of the region of
a pattern tube, a band crosses it. -/
theorem IsPatternTube.exists_isTorusBand (hf : IsPatternTube f)
    (hπ : ∀ x, Bijective (FundamentalGroup.map hf.outer x)) :
    ∃ (b : C((Circle × I) × ℝ, patternRegion f)) (T : Torus ≃ₜ Torus)
      (i : C(Torus, patternRegion f)), IsTorusBand b (hf.outer.comp (T : C(Torus, Torus))) i ∧
      range i = {x : patternRegion f | (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1)} := by
  obtain ⟨b, u, v, hb, hP, hQ, hm₀, hm₁, hcore⟩ := hf.exists_annulusBand hπ
  let o₀ : C(Torus, patternRegion f) :=
    hf.outer.comp (Homeomorph.mulLeft ((u, 1) : Torus) : C(Torus, Torus))
  have ho₀ : ∀ x : Torus, (o₀ x : Circle × ℂ) = (u * x.1, (x.2 : ℂ)) := fun x => by simp [o₀]
  have ho₀i : Injective o₀ := fun x y h => by
    have h' : ((u * x.1, (x.2 : ℂ)) : Circle × ℂ) = (u * y.1, (y.2 : ℂ)) :=
      (ho₀ x).symm.trans ((congrArg Subtype.val h).trans (ho₀ y))
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have ho₀r : range o₀ = {x : patternRegion f | ‖(x : Circle × ℂ).2‖ = 1} := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ⟨(u⁻¹ * (x : Circle × ℂ).1,
      ⟨_, mem_sphere_zero_iff_norm.2 hx⟩), Subtype.ext ?_⟩⟩
    · subst hy
      simp [ho₀, Circle.norm_coe]
    · rw [ho₀]
      exact Prod.ext (mul_inv_cancel_left _ _) rfl
  have hmem : ∀ x : Torus, f (v * x.1, (x.2 : ℂ)) ∈ patternRegion f := fun x =>
    ⟨(hf.norm_lt _).le, fun ⟨p, ⟨_, hp⟩, hpx⟩ => by
      obtain rfl := hf.isOpenEmbedding.injective hpx
      simp [Circle.norm_coe] at hp⟩
  let i₀ : C(Torus, patternRegion f) := ⟨fun x => ⟨_, hmem x⟩,
    Continuous.subtype_mk (hf.isOpenEmbedding.continuous.comp (by fun_prop)) _⟩
  have hi₀i : Injective i₀ := fun x y h => by
    have h' := hf.isOpenEmbedding.injective (congrArg Subtype.val h)
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hi₀r : range i₀ =
      {x : patternRegion f | (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1)} := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ ⟨_, ⟨trivial, by simp [Circle.norm_coe]⟩, rfl⟩,
      fun ⟨p, ⟨_, hp⟩, hpx⟩ => ⟨(v⁻¹ * p.1, ⟨p.2, hp⟩), Subtype.ext ?_⟩⟩
    show f (v * (v⁻¹ * p.1), p.2) = _
    rw [mul_inv_cancel_left]
    exact hpx
  obtain ⟨T₀, hT₀⟩ := exists_straightened_end hb ho₀i
    (r₀ := 0) (fun z r t => by rw [ho₀r]; exact hP z r t) (Subtype.val_injective.image_injective (by
      rw [← range_comp, show Subtype.val ∘ (fun z => b ((z, 0), 0)) =
        fun z => (b ((z, 0), 0) : Circle × ℂ) from rfl, hm₀]
      ext p
      constructor
      · rintro ⟨hp1, hp2⟩
        exact ⟨_, ⟨(1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp2⟩), rfl, rfl⟩, (ho₀ _).trans
          (Prod.ext ((mul_one u).trans hp1.symm) rfl)⟩
      · rintro ⟨_, ⟨⟨q, w⟩, (rfl : q = 1), rfl⟩, rfl⟩
        simp [ho₀, Circle.norm_coe]))
  obtain ⟨T₁, hT₁⟩ := exists_straightened_end hb hi₀i
    (r₀ := 1) (fun z r t => by rw [hi₀r]; exact hQ z r t) (Subtype.val_injective.image_injective (by
      rw [← range_comp, show Subtype.val ∘ (fun z => b ((z, 1), 0)) =
        fun z => (b ((z, 1), 0) : Circle × ℂ) from rfl, hm₁]
      ext p
      constructor
      · rintro ⟨⟨q, w⟩, ⟨(hq : q = v), hw⟩, rfl⟩
        exact ⟨_, ⟨(1, ⟨w, hw⟩), rfl, rfl⟩, congrArg f (Prod.ext ((mul_one v).trans hq.symm) rfl)⟩
      · rintro ⟨_, ⟨⟨q, w⟩, (rfl : q = 1), rfl⟩, rfl⟩
        exact ⟨(v * 1, (w : ℂ)), ⟨mul_one v, by simp [Circle.norm_coe]⟩, rfl⟩))
  obtain ⟨cs, hM, -, hbd⟩ := hf.exists_isManifold_patternRegion
  set T := T₀.trans (Homeomorph.mulLeft ((u, 1) : Torus))
  have hor : range (hf.outer.comp (T : C(Torus, Torus))) =
      {x : patternRegion f | ‖(x : Circle × ℂ).2‖ = 1} := by
    rw [← ho₀r, ← T₀.surjective.range_comp o₀]
    rfl
  have hir : range (i₀.comp (T₁ : C(Torus, Torus))) =
      {x : patternRegion f | (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1)} := by
    rw [← hi₀r, ← T₁.surjective.range_comp i₀]
    rfl
  have hbd' : manifoldBoundary 3 (patternRegion f) =
      range (hf.outer.comp (T : C(Torus, Torus))) ∪ range (i₀.comp (T₁ : C(Torus, Torus))) := by
    rw [hbd, hor, hir]
    rfl
  refine ⟨b, T, i₀.comp (T₁ : C(Torus, Torus)),
    ⟨hf.isCompact_patternRegion, isTopologicalManifoldWithBoundary_of_chartedSpace, hbd', ?_, hb,
      ho₀i.comp T₀.injective, hi₀i.comp T₁.injective, ?_,
      fun z r t => by rw [hor]; exact hP z r t, fun z r t => by rw [hir]; exact hQ z r t,
      hT₀, hT₁, hcore, fun x => ?_⟩, hir⟩
  · rw [hf.interior_patternRegion, ← hbd', hbd]
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨p, (le_of_lt h1 : ‖p.2‖ ≤ 1), fun h => h2 (image_mono (prod_mono subset_rfl
        ball_subset_closedBall) h)⟩, ?_, rfl⟩
      rintro (h | h)
      · exact (h1 : ‖p.2‖ < 1).ne h
      · exact h2 (image_mono (prod_mono subset_rfl sphere_subset_closedBall) h)
    · rintro ⟨⟨x, hx⟩, hn, rfl⟩
      rw [mem_compl_iff, mem_ofPred_eq, not_or] at hn
      refine ⟨hx.1.lt_of_ne hn.1, fun ⟨q, ⟨_, hq⟩, hqx⟩ => hn.2 ⟨q, ⟨trivial, ?_⟩, hqx⟩⟩
      exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq)
        (not_lt.1 fun h => hx.2 ⟨q, ⟨trivial, mem_ball_zero_iff.2 h⟩, hqx⟩))
  · rw [hor, hir]
    exact disjoint_left.2 fun x (hx : ‖_‖ = 1) ⟨p, _, hp⟩ => (hf.norm_lt p).ne (hp ▸ hx)
  · have h := (hπ (T x)).comp (fundamentalGroup_map_bijective_of_homeomorph T x)
    exact (funext fun q => fundamentalGroup_map_comp_apply hf.outer (T : C(Torus, Torus)) x q) ▸ h

end CompanionTorus

end Canon

end
