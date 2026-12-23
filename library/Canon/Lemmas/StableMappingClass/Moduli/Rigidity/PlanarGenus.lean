/-
A surface that is planar outside finitely many discs has genus zero.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Surface.PolygonIntersection.Chords
import Mathlib.Analysis.Complex.Tietze

/-!
# Planar pieces and genus

A nowhere vanishing function with continuous logarithms on the rims of a planar piece has one on
the piece.  So, if a compact space is a planar piece and finitely many discs, every such function
on it has a logarithm; on a surface of positive genus the collapse onto a handle circle has none.

## Main results

* `StableMappingClass.Moduli.hasLogOn_of_planar`: logarithms on a planar piece.
* `StableMappingClass.Moduli.genus_eq_zero_of_forall_hasLogOn`: logarithms everywhere give
  genus zero.
* `StableMappingClass.Moduli.genus_eq_zero_of_planar`: the criterion used for stable curves.
-/

open Set Function Metric Topology ContinuousLog Surface.PolygonIntersection

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X]

/-- Logarithms on closed pieces that meet the first in preconnected sets glue. -/
theorem hasLogOn_union_iUnion {ι : Type*} [Finite ι] {f : X → ℂ} {A : Set X} {P : ι → Set X}
    (hA : IsClosed A) (hP : ∀ i, IsClosed (P i)) (hdisj : Pairwise (Disjoint on P))
    (hconn : ∀ i, IsPreconnected (A ∩ P i)) (hfA : HasLogOn f A) (hfP : ∀ i, HasLogOn f (P i)) :
    HasLogOn f (A ∪ ⋃ i, P i) := by
  suffices ∀ t : Set ι, t.Finite → HasLogOn f (A ∪ ⋃ i ∈ t, P i) by
    simpa using this univ finite_univ
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using hfA
  | @insert a t ha ht ih =>
    have hcl : IsClosed (A ∪ ⋃ i ∈ t, P i) :=
      hA.union (ht.isClosed_biUnion fun i _ => hP i)
    have hint : (A ∪ ⋃ i ∈ t, P i) ∩ P a = A ∩ P a := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
      rintro x ⟨hx | hx, hxa⟩
      · exact ⟨hx, hxa⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact absurd hxi (disjoint_left.1 (hdisj fun h : a = i => ha (h ▸ hi)) hxa)
    rw [biUnion_insert, union_comm (P a), ← union_assoc]
    exact ih.union hcl (hP a) (hint.symm ▸ hconn a) (hfP a)

/-- **Logarithms on a planar piece.**  The piece `T` is embedded in the plane by `φ`, with the
points off `R` interior to the image; a logarithm on `R` extends to `T`. -/
theorem hasLogOn_of_planar {f : X → ℂ} {T R : Set X} (hT : IsCompact T) (hR : IsCompact R)
    (hRT : R ⊆ T) {φ : X → ℂ} (hφ : ContinuousOn φ T) (hinj : InjOn φ T)
    (hint : ∀ x ∈ T, x ∉ R → φ '' T ∈ 𝓝 (φ x)) (hf : ContinuousOn f T) (hf0 : ∀ x ∈ T, f x ≠ 0)
    (hlog : HasLogOn f R) : HasLogOn f T := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, continuousOn_const, fun x => (hX.false x).elim⟩
  obtain ⟨L, hL, hfL⟩ := hlog
  set ψ := invFunOn φ T
  have hψ : ContinuousOn ψ (φ '' T) := Jordan.continuousOn_invFunOn hT hφ hinj
  have hψφ : ∀ x ∈ T, ψ (φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hclT : IsClosed (φ '' T) := (hT.image_of_continuousOn hφ).isClosed
  have hclR : IsClosed (φ '' R) := (hR.image_of_continuousOn (hφ.mono hRT)).isClosed
  have hLψ : ContinuousOn (L ∘ ψ) (φ '' R) := hL.comp (hψ.mono (image_mono hRT)) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hψφ x (hRT hx)).symm ▸ hx)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hclR
    ⟨(φ '' R).domRestrict (L ∘ ψ), continuousOn_iff_continuous_domRestrict.1 hLψ⟩
  have hGR : ∀ x ∈ R, G (φ x) = L x := fun x hx => by
    have := congrArg (fun F : C(φ '' R, ℂ) => F ⟨φ x, mem_image_of_mem φ hx⟩) hG
    simpa [hψφ x (hRT hx)] using this
  set F : ℂ → ℂ := fun w => if w ∈ φ '' T then f (ψ w) else Complex.exp (G w)
  have hF : Continuous F := by
    refine continuous_if (fun w hw => ?_) ?_
      (Complex.continuous_exp.comp G.continuous).continuousOn
    · obtain ⟨x, hx, rfl⟩ := hclT.closure_eq ▸ hw.1
      have hxR : x ∈ R := not_not.1 fun h => hw.2 (mem_interior_iff_mem_nhds.2 (hint x hx h))
      rw [hψφ x hx, hfL x hxR, hGR x hxR]
    · rw [show {w | w ∈ φ '' T} = φ '' T from rfl, hclT.closure_eq]
      exact hf.comp hψ fun w hw => invFunOn_mem hw
  have hF0 : ∀ w, F w ≠ 0 := fun w => by
    simp only [F]
    split_ifs with h
    · exact hf0 _ (invFunOn_mem h)
    · exact Complex.exp_ne_zero _
  obtain ⟨R₀, hR₀⟩ := (hT.image_of_continuousOn hφ).isBounded.subset_closedBall 0
  obtain ⟨Λ, hΛ, hFΛ⟩ := hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) R₀)
    (convex_closedBall _ _) hF.continuousOn fun w _ => hF0 w
  refine ⟨Λ ∘ φ, hΛ.comp hφ fun x hx => hR₀ (mem_image_of_mem φ hx), fun x hx => ?_⟩
  rw [comp_apply, ← hFΛ _ (hR₀ (mem_image_of_mem φ hx))]
  simp only [F]
  rw [if_pos (mem_image_of_mem φ hx), hψφ x hx]

/-- If every nowhere vanishing function on a compact space has a logarithm, it has genus zero. -/
theorem genus_eq_zero_of_forall_hasLogOn {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (h : ∀ f : S → ℂ, Continuous f → (∀ x, f x ≠ 0) → HasLogOn f univ) :
    Surface.genus S = 0 := by
  refine Nat.sInf_eq_zero.2 ((Set.eq_empty_or_nonempty _).symm.imp_left ?_)
  rintro ⟨g, B, hBg, ⟨e⟩⟩
  suffices g = 0 from this ▸ ⟨B, hBg, ⟨e⟩⟩
  by_contra hg
  subst hBg
  set c : Canon.Skein.ClosedSurface B.genus → ℂ := fun x => (collapse B.genus 0 x : ℂ)
  have hc : Continuous c := continuous_subtype_val.comp (collapse B.genus 0).continuous
  set v : S → Canon.Skein.ClosedSurface B.genus := fun x => (e x).1
  have hv : Continuous v := continuous_subtype_val.comp e.continuous
  have hvinj : Injective v := fun x y h => e.injective (Subtype.ext h)
  have hT : IsCompact (range v) := isCompact_range hv
  have hlogT : HasLogOn c (range v) := by
    obtain ⟨Λ, hΛ, hcΛ⟩ := h (c ∘ v) (hc.comp hv) fun x => Circle.coe_ne_zero _
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨0, continuousOn_const, fun _ ⟨x, _⟩ => (hS.false x).elim⟩
    have hψ := Jordan.continuousOn_invFunOn isCompact_univ hv.continuousOn hvinj.injOn
    rw [image_univ] at hψ
    refine ⟨Λ ∘ invFunOn v univ, hΛ.comp hψ (mapsTo_univ _ _), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [comp_apply, hvinj.injOn.leftInvOn_invFunOn (mem_univ x)]
    exact hcΛ x (mem_univ x)
  have hhole : ∀ i, HasLogOn c (range (B.hole i)) := fun i => by
    have hball := convex_closedBall (0 : ℂ) 1
    have hcont : ContinuousOn (fun w => B.hole i (Canon.Skein.toDisc w)) (closedBall 0 1) := by
      refine ((B.isEmbedding_hole i).continuous.comp (Continuous.subtype_mk
        (continuous_id.div (Complex.continuous_ofReal.comp
          (continuous_const.max continuous_norm)) fun z => ?_) _)).continuousOn
      exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
    have hto : ∀ z : Canon.Skein.Disc, Canon.Skein.toDisc (z : ℂ) = z := fun z =>
      Subtype.ext (by simp [Canon.Skein.toDisc, max_eq_left (mem_closedBall_zero_iff.1 z.2)])
    have himg : (fun w => B.hole i (Canon.Skein.toDisc w)) '' closedBall 0 1 = range (B.hole i) :=
      Subset.antisymm (image_subset_iff.2 fun w _ => mem_range_self _)
        (range_subset_iff.2 fun z => ⟨z, z.2, congrArg _ (hto z)⟩)
    rw [← himg]
    refine Jordan.isLogTrivial_image (isCompact_closedBall 0 1) hball hcont ?_ c hc.continuousOn
      fun x _ => Circle.coe_ne_zero _
    intro w hw w' hw' he
    have := congrArg Subtype.val ((B.isEmbedding_hole i).injective he)
    rwa [hto ⟨w, hw⟩, hto ⟨w', hw'⟩] at this
  have hrim : ∀ i, range v ∩ range (B.hole i) = B.hole i '' {z | ‖(z : ℂ)‖ = 1} := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, z, hz⟩
      refine ⟨z, le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_), hz⟩
      exact (e x).2 i z hlt hz
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨e.symm ⟨B.hole i z, fun j w hw hjw => ?_⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩, mem_range_self z⟩
      rcases eq_or_ne j i with rfl | hji
      · exact hw.ne ((B.isEmbedding_hole j).injective hjw ▸ hz)
      · exact disjoint_left.1 (B.pairwise_disjoint_hole hji) (mem_range_self w)
          (hjw ▸ mem_range_self z)
  have hcov : range v ∪ ⋃ i, range (B.hole i) = univ := eq_univ_of_forall fun y => by
    by_cases hy : ∀ i (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → B.hole i z ≠ y
    · exact Or.inl ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    · push Not at hy
      obtain ⟨i, z, -, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self z⟩)
  have hconn : ∀ i, IsPreconnected (range v ∩ range (B.hole i)) := fun i => by
    rw [hrim i]
    refine IsPreconnected.image ?_ _ (B.isEmbedding_hole i).continuous.continuousOn
    let ι : C(Circle, Canon.Skein.Disc) :=
      ⟨fun t => ⟨t, mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have : {z : Canon.Skein.Disc | ‖(z : ℂ)‖ = 1} = range ι :=
      Subset.antisymm (fun z hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩)
        (range_subset_iff.2 fun t => Circle.norm_coe t)
    rw [this]
    exact isPreconnected_range ι.continuous
  obtain ⟨Λ, hΛ, hcΛ⟩ : HasLogOn c univ := hcov ▸ hasLogOn_union_iUnion hT.isClosed
    (fun i => (isCompact_range (B.isEmbedding_hole i).continuous).isClosed)
    B.pairwise_disjoint_hole hconn hlogT hhole
  have hre : ∀ x, (Λ x).re = 0 := fun x => by
    have h1 := congrArg (fun w : ℂ => ‖w‖) (hcΛ x (mem_univ x))
    simp only [c, Circle.norm_coe, Complex.norm_exp] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1.symm
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set γ := chord B.genus 1 (1 / 2)
  have h1 := winding_chord (g := B.genus) (k := 1) (l := 0) (by norm_num) (by omega) (by norm_num)
    (by omega) hr
  have h0 : winding γ 0 = 0 := by
    refine Circle.degree_eq_of_lift (F := fun t => (Λ (γ (Circle.exp t))).im) ?_ (fun t => ?_)
      (t := 0) ?_
    · exact Complex.continuous_im.comp ((continuousOn_univ.1 hΛ).comp
        (γ.continuous.comp Circle.exp.continuous))
    · refine Subtype.ext ?_
      rw [Circle.coe_exp]
      refine Eq.trans ?_ (hcΛ _ (mem_univ _)).symm
      congr 1
      refine Complex.ext ?_ (by simp)
      simpa using (hre _).symm
    · simp [Circle.exp_two_pi]
  rw [h0] at h1
  simp [sideJump] at h1

/-- **Planar implies genus zero.**  The compact set `K` is covered by a planar piece `T` and
finitely many discs meeting it in preconnected rims. -/
theorem genus_eq_zero_of_planar [T2Space X] {ι : Type*} [Finite ι] {K T : Set X}
    {P : ι → Set X} (hK : IsCompact K) (hT : IsCompact T) (hcov : T ∪ ⋃ i, P i = K)
    (hP : ∀ i, IsCompact (P i) ∧ Jordan.IsLogTrivial (P i)) (hdisj : Pairwise (Disjoint on P))
    (hconn : ∀ i, IsPreconnected (T ∩ P i)) {φ : X → ℂ} (hφ : ContinuousOn φ T)
    (hinj : InjOn φ T) (hint : ∀ x ∈ T, (∀ i, x ∉ P i) → φ '' T ∈ 𝓝 (φ x)) :
    Surface.genus K = 0 := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine genus_eq_zero_of_forall_hasLogOn fun f hf hf0 => ?_
  set f' : X → ℂ := fun x => if h : x ∈ K then f ⟨x, h⟩ else 1
  have hf' : ContinuousOn f' K := by
    refine continuousOn_iff_continuous_domRestrict.2 (hf.congr fun x => ?_)
    simp [f', Set.domRestrict]
  have hf'0 : ∀ x, f' x ≠ 0 := fun x => by
    simp only [f']
    split_ifs
    exacts [hf0 _, one_ne_zero]
  have hPK : ∀ i, P i ⊆ K := fun i => hcov ▸ (subset_iUnion P i).trans subset_union_right
  have hTK : T ⊆ K := hcov ▸ subset_union_left
  have hlogP : ∀ i, HasLogOn f' (P i) := fun i =>
    (hP i).2 f' (hf'.mono (hPK i)) fun x _ => hf'0 x
  set R : Set X := ⋃ i, T ∩ P i
  have hR : IsCompact R := isCompact_iUnion fun i => hT.inter (hP i).1
  have hlogR : HasLogOn f' R := by
    rw [show R = (∅ : Set X) ∪ R from (empty_union R).symm]
    exact hasLogOn_union_iUnion isClosed_empty (fun i => (hT.inter (hP i).1).isClosed)
      (hdisj.mono fun _ _ h => h.mono inter_subset_right inter_subset_right)
      (fun _ => by simpa using isPreconnected_empty) ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
      fun i => (hlogP i).mono inter_subset_right
  have hlogT : HasLogOn f' T := hasLogOn_of_planar hT hR
    (iUnion_subset fun i => inter_subset_left) hφ hinj
    (fun x hx hxR => hint x hx fun i hi => hxR (mem_iUnion.2 ⟨i, hx, hi⟩)) (hf'.mono hTK)
    (fun x _ => hf'0 x) hlogR
  obtain ⟨Λ, hΛ, hfΛ⟩ : HasLogOn f' K := hcov ▸ hasLogOn_union_iUnion hT.isClosed
    (fun i => (hP i).1.isClosed) hdisj hconn hlogT hlogP
  refine ⟨fun x => Λ x, (hΛ.comp_continuous continuous_subtype_val fun x => x.2).continuousOn,
    fun x _ => ?_⟩
  rw [← hfΛ x x.2]
  simp [f']

end StableMappingClass.Moduli
