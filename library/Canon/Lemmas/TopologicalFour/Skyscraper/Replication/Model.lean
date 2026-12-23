/-
A map near a small fibre is modelled on a map of balls.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Schoenflies
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.SphereCollapse
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Models of small fibres

Let `f` map a space onto a neighbourhood of the closed ball `closedBall y r` of a normed space `E`,
with countably many singular values, nowhere dense.  If the preimage of this ball embeds in `E`
with the preimage of the open ball open, then near the fibre over `y` the map `f` is a copy of a
map `φ` of the unit ball onto itself with the same properties which is the identity on the sphere.

To build `φ`, put `E` into the sphere and send what is outside the preimage of the open ball to a
point: a map of the sphere.  Over a small round ball at a regular value it is a homeomorphism, so
by the Schoenflies theorem that ball leaves a ball, and `exists_sphereCollapse` maps it to a ball.

* `TopologicalFour.Skyscraper.exists_model`.
-/

open Metric Set Topology Function
open scoped OnePoint

namespace TopologicalFour.Skyscraper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinates about a round sphere, in which it is the unit sphere. -/
theorem exists_sphereChart (u : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : E → E, IsOpenEmbedding β ∧ (∀ z, β z ∈ closedBall u (2 * ρ)) ∧
      (∀ z ∈ sphere (0 : E) 1, β z = u + ρ • z) ∧ β '' ball 0 1 = ball u ρ := by
  set U := OpenPartialHomeomorph.univUnitBall (E := E) with hU
  have h2 : 0 < √2 * ρ := by positivity
  set β : E → E := fun z => u + (√2 * ρ) • U z with hβ
  have hd : ∀ z, dist (β z) u = ρ * (√2 * (‖z‖ / √(1 + ‖z‖ ^ 2))) := fun z => by
    rw [hβ, dist_self_add_left, norm_smul, Real.norm_of_nonneg h2.le, hU,
      OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    ring
  have hlt : ∀ z : E, dist (β z) u < ρ ↔ ‖z‖ < 1 := fun z => by
    rw [hd, mul_lt_iff_lt_one_right hρ, mul_div_assoc', div_lt_one (by positivity),
      ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity),
      ← pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
    constructor <;> intro h <;> linarith
  have hβe : IsOpenEmbedding β :=
    ((Homeomorph.smulOfNeZero _ h2.ne').trans (Homeomorph.addLeft u)).isOpenEmbedding.comp
      (U.isOpenEmbedding (by simp [hU, OpenPartialHomeomorph.univUnitBall]))
  refine ⟨β, hβe, fun z => mem_closedBall.2 ?_, fun z hz => ?_, Subset.antisymm ?_ fun v hv => ?_⟩
  · have h1 : ‖U z‖ < 1 := mem_ball_zero_iff.1 (U.map_source (x := z) trivial)
    rw [hβ, dist_self_add_left, norm_smul, Real.norm_of_nonneg h2.le]
    have h3 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith [norm_nonneg (U z)]
  · rw [mem_sphere_zero_iff_norm] at hz
    simp only [hβ, hU, OpenPartialHomeomorph.univUnitBall_apply, hz, smul_smul]
    norm_num
    rw [mul_comm √2, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_ball.2 ((hlt z).2 (mem_ball_zero_iff.1 hz))
  · have hv' : (√2 * ρ)⁻¹ • (v - u) ∈ U.target := by
      refine mem_ball_zero_iff.2 ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_lt_one₀ h2, ← dist_eq_norm]
      refine (mem_ball.1 hv).trans_le (le_mul_of_one_le_left hρ.le ?_)
      exact Real.one_le_sqrt.2 one_le_two
    have e : β (U.symm ((√2 * ρ)⁻¹ • (v - u))) = v := by
      simp only [hβ]
      rw [U.right_inv hv', smul_smul, mul_inv_cancel₀ h2.ne', one_smul, add_sub_cancel]
    exact ⟨_, mem_ball_zero_iff.2 ((hlt _).1 (e.symm ▸ mem_ball.1 hv)), e⟩

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The model at the centre, for the unit ball, in a compact space in place of the sphere. -/
theorem exists_model_unit {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (hrk : 1 < Module.rank ℝ E)
    (hM : ∀ p : M, ∃ σ : E → M, IsOpenEmbedding σ ∧ range σ = {p}ᶜ) {f : X → E} {S : Set E}
    (hK : IsCompact (f ⁻¹' closedBall 0 1)) (hfc : ContinuousOn f (f ⁻¹' closedBall 0 1))
    (hon : closedBall 0 1 ⊆ range f) (hScount : S.Countable) (hSnd : interior (closure S) = ∅)
    (hinj : ∀ x y, f x ∈ closedBall (0 : E) 1 → f x = f y → f x ∉ S → x = y) {ι : X → M}
    (hι : ContinuousOn ι (f ⁻¹' closedBall 0 1)) (hιi : InjOn ι (f ⁻¹' closedBall 0 1))
    (hιo : IsOpen (ι '' (f ⁻¹' ball 0 1))) :
    ∃ (φ : E → E) (T : Set E) (z : E) (r : ℝ) (a : E → X) (c : E → E),
      (ContinuousOn φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
        SurjOn φ (closedBall 0 1) (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : E) 1, φ x = x) ∧
        (∀ x ∈ closedBall (0 : E) 1, φ x ∈ sphere 0 1 → x ∈ sphere 0 1) ∧ T.Countable ∧
        T ⊆ ball 0 1 ∧ interior (closure T) = ∅ ∧
        ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, φ x = φ y → φ x ∉ T → x = y) ∧
      0 < r ∧ closedBall z r ⊆ ball 0 1 ∧ ContinuousOn c (closedBall z r) ∧
      InjOn c (closedBall z r) ∧ IsOpen (c '' ball z r) ∧ c z = 0 ∧
      ContinuousOn a (closedBall 0 1 ∩ φ ⁻¹' closedBall z r) ∧
      InjOn a (closedBall 0 1 ∩ φ ⁻¹' closedBall z r) ∧
      a '' (closedBall 0 1 ∩ φ ⁻¹' closedBall z r) = f ⁻¹' (c '' closedBall z r) ∧
      ∀ x ∈ closedBall (0 : E) 1 ∩ φ ⁻¹' closedBall z r, f (a x) = c (φ x) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrk)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set B : Set E := closedBall 0 1
  set K : Set X := f ⁻¹' B with hKdef
  have hBb : ball (0 : E) 1 ⊆ B := ball_subset_closedBall
  -- a small ball of regular values
  obtain ⟨u, ρ, hρ, hu⟩ : ∃ (u : E) (ρ : ℝ), 0 < ρ ∧
      closedBall u (2 * ρ) ⊆ ball 0 1 \ (closure S ∪ {0}) := by
    have hne : (ball (0 : E) 1 \ (closure S ∪ {0})).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hcon
      have h1 : interior (closure S ∪ {(0 : E)}) = ∅ := by
        rw [interior_union_isClosed_of_interior_empty isClosed_closure (interior_singleton _)]
        exact hSnd
      have h2 := interior_maximal hcon isOpen_ball
      rw [h1] at h2
      exact h2 (mem_ball_self zero_lt_one)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_ball.sdiff (isClosed_closure.union isClosed_singleton)).mem_nhds hu)
    exact ⟨u, δ / 2, by positivity, by rwa [mul_div_cancel₀ δ two_ne_zero]⟩
  have hu2 : ∀ v ∈ closedBall u (2 * ρ), v ∈ ball (0 : E) 1 ∧ v ∉ S ∧ v ≠ 0 := fun v hv =>
    ⟨(hu hv).1, fun h => (hu hv).2 (Or.inl (subset_closure h)), fun h => (hu hv).2 (Or.inr h)⟩
  have hle : closedBall u ρ ⊆ closedBall u (2 * ρ) := closedBall_subset_closedBall (by linarith)
  obtain ⟨q, θ, hqc, hqB, hqu, hq0, hqs, hθs, hθt, hθq⟩ :=
    exists_sphereCollapse (R := (1 : ℝ)) hρ fun v hv => (hu2 v (hle hv)).1
  -- the inverse of `ι` and of `f` over regular values
  have : Nonempty X := by
    obtain ⟨x, -⟩ := hon (mem_closedBall_self (zero_le_one' ℝ))
    exact ⟨x⟩
  set ι' : M → X := invFunOn ι K with hι'
  have hι'l : ∀ x ∈ K, ι' (ι x) = x := fun x hx => hιi.leftInvOn_invFunOn hx
  have hι'c : ContinuousOn ι' (ι '' K) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    refine ⟨ι '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
      (hι.mono inter_subset_left)).isClosed, ?_⟩
    ext m
    constructor
    · rintro ⟨h, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, hι'l x hx ▸ h⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, hm⟩
      exact ⟨show ι' (ι x) ∈ C by rw [hι'l x hx.1]; exact hx.2, hm⟩
  set f' : E → X := invFunOn f K with hf'
  have hf'r : ∀ v ∈ B, f' v ∈ K ∧ f (f' v) = v := fun v hv => by
    obtain ⟨x, rfl⟩ := hon hv
    exact ⟨invFunOn_mem ⟨x, hv, rfl⟩, invFunOn_eq ⟨x, hv, rfl⟩⟩
  -- the map of `M` that collapses what is outside the preimage of the open ball
  classical
  set h := OpenPartialHomeomorph.univUnitBall (E := E) with hh
  set κ : E → OnePoint E := fun v => if v ∈ ball (0 : E) 1 then ↑(h.symm v) else ∞ with hκ
  have hκc : ContinuousOn κ B := fun v hv => by
    by_cases hv1 : v ∈ ball (0 : E) 1
    · refine (ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv1)
        fun w hw => (if_pos hw).symm)).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp
        (h.continuousOn_symm.continuousAt (h.open_target.mem_nhds hv1))
    · rw [ContinuousWithinAt, show κ v = ∞ from if_neg hv1]
      intro N hN
      obtain ⟨C, hC, -, hsub⟩ : ∃ C : Set E, IsCompact C ∧ IsClosed C ∧ (↑) '' Cᶜ ∪ {∞} ⊆ N := by
        rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hN
        obtain ⟨C, ⟨h1, h2⟩, h3⟩ := hN
        exact ⟨C, h2, h1, h3⟩
      refine Filter.mem_map.2 (mem_nhdsWithin.2 ⟨(h '' C)ᶜ,
        (hC.image_of_continuousOn (h.continuousOn.mono fun x _ => trivial)).isClosed.isOpen_compl,
        ?_, fun w hw => hsub ?_⟩)
      · rintro ⟨c, -, rfl⟩
        exact hv1 (h.map_source (x := c) trivial)
      · by_cases hw1 : w ∈ ball (0 : E) 1
        · refine Or.inl ⟨_, fun hc => hw.1 ⟨_, hc, h.right_inv hw1⟩, (if_pos hw1).symm⟩
        · exact Or.inr (if_neg hw1)
  set U : Set M := ι '' (f ⁻¹' ball 0 1) with hU
  have hKc : IsClosed (ι '' K) := (hK.image_of_continuousOn hι).isClosed
  set Φ : M → OnePoint E := fun m => if m ∈ ι '' K then κ (f (ι' m)) else ∞ with hΦdef
  have hΦK : ∀ x ∈ K, Φ (ι x) = κ (f x) := fun x hx => by
    simp only [hΦdef, if_pos (mem_image_of_mem ι hx), hι'l x hx]
  have hΦU : ∀ m ∉ U, Φ m = ∞ := fun m hm => by
    by_cases h : m ∈ ι '' K
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hΦK x hx]
      exact if_neg fun h => hm ⟨x, h, rfl⟩
    · simp only [hΦdef, if_neg h]
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, show (univ : Set M) = ι '' K ∪ Uᶜ from
      (eq_univ_of_forall fun m => or_iff_not_imp_left.2 fun h hU' =>
        h (image_mono (preimage_mono hBb) hU')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hΦU) hKc
      hιo.isClosed_compl
    refine ((hκc.comp hfc fun x hx => hx).comp hι'c ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩; rw [hι'l x hx]; exact hx
    · rintro _ ⟨x, hx, rfl⟩; simp only [comp_apply, hι'l x hx, hΦK x hx]
  have hΦv : ∀ v ∈ ball (0 : E) 1, ∀ m, Φ m = ↑(h.symm v) → ∃ x ∈ K, f x = v ∧ ι x = m := by
    intro v hv m hm
    have hmU : m ∈ U := not_not.1 fun hmU => OnePoint.coe_ne_infty _ (hm ▸ hΦU m hmU)
    obtain ⟨x, hx, rfl⟩ := hmU
    rw [hΦK x (hBb hx), show κ (f x) = _ from if_pos hx, OnePoint.coe_eq_coe] at hm
    exact ⟨x, hBb hx, h.symm.injOn hx hv hm, rfl⟩
  -- its preimage of a round ball at a regular value is a ball, and so is the rest
  obtain ⟨β, hβe, hβball, hβsph, hβimg⟩ := exists_sphereChart u hρ
  set b : E → OnePoint E := fun z => ↑(h.symm (β z)) with hb
  have hβ1 : ∀ z, β z ∈ ball (0 : E) 1 := fun z => (hu2 _ (hβball z)).1
  have hbe : IsOpenEmbedding b := by
    refine OnePoint.isOpenEmbedding_coe.comp (.of_continuous_injective_isOpenMap
      (h.continuousOn_symm.comp_continuous hβe.continuous hβ1) (fun z z' e =>
        hβe.injective (h.symm.injOn (hβ1 z) (hβ1 z') e)) fun V hV => ?_)
    rw [show (fun z => h.symm (β z)) '' V = h.symm '' (β '' V) from (image_image _ β V).symm]
    exact h.symm.isOpen_image_of_subset_source (hβe.isOpenMap _ hV)
      (by rintro _ ⟨z, -, rfl⟩; exact hβ1 z)
  obtain ⟨-, g₁, -, hg₁, -, hgr', -, hg₁s'⟩ := exists_closedBalls_preimage hrk hM hΦc hbe
    fun z _ _ => by
      obtain ⟨hxK, hxv⟩ := hf'r _ (hBb (hβ1 z))
      refine ⟨ι (f' (β z)), ?_, fun m hm => ?_⟩
      · show Φ (ι (f' (β z))) = b z
        rw [hΦK _ hxK, hxv]
        exact if_pos (hβ1 z)
      · obtain ⟨x, hxK', hx, rfl⟩ := hΦv _ (hβ1 z) m hm
        exact congrArg ι (hinj _ _ hxK' (hx.trans hxv.symm) (hx ▸ (hu2 _ (hβball z)).2.1))
  set W : Set M := ι '' (f ⁻¹' ball u ρ) with hW
  have hball : ball u ρ ⊆ ball (0 : E) 1 := fun v hv => (hu2 v (hle (ball_subset_closedBall hv))).1
  have hgr : range g₁ = Wᶜ := by
    rw [hgr', preimage_compl, compl_inj_iff]
    ext m
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨x, -, hx, rfl⟩ := hΦv _ (hβ1 z) m e.symm
      exact ⟨x, show f x ∈ ball u ρ by rw [hx, ← hβimg]; exact mem_image_of_mem β hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : f x ∈ β '' ball 0 1 := hβimg.symm ▸ hx
      obtain ⟨z, hz, e⟩ := hx'
      refine ⟨z, hz, ?_⟩
      rw [hΦK x (hBb (hball hx)), show κ (f x) = _ from if_pos (hball hx)]
      simp only [hb, e]
  have hg₁s : ∀ s : sphere (0 : E) 1,
      ∃ x ∈ K, f x = u + ρ • (s : E) ∧ ι x = g₁ ⟨s, sphere_subset_closedBall s.2⟩ := fun s => by
    obtain ⟨x, hxK, hx, e⟩ := hΦv _ (hβ1 s) _ (hg₁s' s)
    exact ⟨x, hxK, hx.trans (hβsph _ s.2), e⟩
  -- the map of the complementary side
  set A : Set E := B \ ball u ρ with hA
  set ψ : M → E := fun m => if m ∈ ι '' K then q (f (ι' m)) else 0 with hψ
  have hψK : ∀ x ∈ K, ψ (ι x) = q (f x) := fun x hx => by
    simp only [hψ, if_pos (mem_image_of_mem ι hx), hι'l x hx]
  have hψU : ∀ m ∉ U, ψ m = 0 := fun m hm => by
    by_cases h : m ∈ ι '' K
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hψK x hx]
      refine hq0 _ ?_
      rcases eq_or_lt_of_le (mem_closedBall.1 hx) with e | l
      · exact e
      · exact absurd ⟨x, mem_ball.2 l, rfl⟩ hm
    · simp only [hψ, if_neg h]
  have hK₁ : IsCompact (K ∩ f ⁻¹' (ball u ρ)ᶜ) := hK.of_isClosed_subset
    (hfc.preimage_isClosed_of_isClosed hK.isClosed isOpen_ball.isClosed_compl) inter_subset_left
  set C₁ : Set M := ι '' (K ∩ f ⁻¹' (ball u ρ)ᶜ) with hC₁
  have hψc : ContinuousOn ψ (C₁ ∪ Uᶜ) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hψU)
      (hK₁.image_of_continuousOn (hι.mono inter_subset_left)).isClosed hιo.isClosed_compl
    refine (hqc.comp (hfc.comp (hι'c.mono (image_mono inter_subset_left)) ?_) ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩; rw [hι'l x hx.1]; exact hx.1
    · rintro _ ⟨x, hx, rfl⟩
      show f (ι' (ι x)) ∈ A
      rw [hι'l x hx.1]; exact ⟨hx.1, hx.2⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [comp_apply, hι'l x hx.1, hψK x hx.1]
  have hL : ∀ m, m ∉ W → m ∈ C₁ ∪ Uᶜ := fun m hm => by
    by_cases h : m ∈ U
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl ⟨x, ⟨hBb hx, fun h' => hm ⟨x, h', rfl⟩⟩, rfl⟩
    · exact Or.inr h
  have hψ0 : ∀ m, m ∉ W → ψ m ≠ 0 → ∃ x ∈ K, f x ∉ ball u ρ ∧ f x ∉ sphere 0 1 ∧ ι x = m ∧
      ψ m = q (f x) := fun m hm h => by
    rcases hL m hm with ⟨x, hx, rfl⟩ | h'
    · exact ⟨x, hx.1, hx.2, fun e => h (by rw [hψK x hx.1, hq0 _ e]), rfl, hψK x hx.1⟩
    · exact absurd (hψU m h') h
  have hψB : ∀ m, m ∉ W → ψ m ∈ B := fun m hm => by
    by_cases h : ψ m = 0
    · rw [h]; exact mem_closedBall_self zero_le_one
    · obtain ⟨x, hx, hxρ, -, -, e⟩ := hψ0 m hm h
      exact e ▸ hqB _ ⟨hx, hxρ⟩
  set φ : E → E := fun x => if h : x ∈ B then ψ (g₁ ⟨x, h⟩) else 0 with hφdef
  have hφe : ∀ x : B, φ x = ψ (g₁ x) := fun x => dif_pos x.2
  have hg₁W : ∀ x : B, g₁ x ∉ W := fun x => hgr.subset (mem_range_self x)
  have hφc : ContinuousOn φ B := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (hψc.comp_continuous hg₁.continuous fun x => hL _ (hg₁W x)).congr fun x => (hφe x).symm
  have hmem : ∀ m, m ∉ W → ∃ x : B, g₁ x = m := fun m hm => by
    have : m ∈ range g₁ := by rw [hgr]; exact hm
    exact this
  have hφid : ∀ x ∈ sphere (0 : E) 1, φ x = x := fun x hx => by
    have hv : u + ρ • x ∈ sphere u ρ := by
      simp [mem_sphere_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hx, abs_of_pos hρ]
    obtain ⟨w, hwK, hfw, hwm⟩ := hg₁s ⟨x, hx⟩
    rw [hφe ⟨x, sphere_subset_closedBall hx⟩, ← hwm, hψK _ hwK, hfw, hqu _ hv,
      add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hρ.ne', one_smul]
  have hsph : ∀ x ∈ B, φ x ∈ sphere (0 : E) 1 → x ∈ sphere (0 : E) 1 := fun x hx h => by
    rw [hφe ⟨x, hx⟩] at h
    have hne : ψ (g₁ ⟨x, hx⟩) ≠ 0 := fun e => by simp [e] at h
    obtain ⟨w, hw, hwρ, -, hwm, e⟩ := hψ0 _ (hg₁W _) hne
    rw [e] at h
    have hsu := hqs _ ⟨hw, hwρ⟩ h
    have hs' : ρ⁻¹ • (f w - u) ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_iff_norm] at hsu
      simp [norm_smul, hsu, abs_of_pos hρ, hρ.ne']
    obtain ⟨w', hw', hfw', hwm'⟩ := hg₁s ⟨_, hs'⟩
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel] at hfw'
    have := hinj w w' hw hfw'.symm (hu2 _ (hle (sphere_subset_closedBall hsu))).2.1
    subst this
    have e : ρ⁻¹ • (f w - u) = x := congrArg Subtype.val (hg₁.injective (hwm'.symm.trans hwm))
    exact e ▸ hs'
  have hsurj : SurjOn φ B B := fun w hw => by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with e | l
    · exact ⟨w, hw, hφid w (mem_sphere_zero_iff_norm.2 e)⟩
    · have key : ∀ v ∈ A, ∃ x ∈ B, φ x = q v := fun v hv => by
        obtain ⟨hvK, hvv⟩ := hf'r v hv.1
        obtain ⟨x, hx⟩ := hmem (ι (f' v)) fun ⟨x', hx', e⟩ => hv.2 (by
          have := hιi (hBb (hball hx')) hvK e
          rw [← hvv, ← this]; exact hx')
        exact ⟨x, x.2, by rw [hφe, hx, hψK _ hvK, hvv]⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
        have hvA : v ∈ A := ⟨sphere_subset_closedBall hv, fun h =>
          (mem_ball_zero_iff.1 (hball h)).ne (mem_sphere_zero_iff_norm.1 hv)⟩
        obtain ⟨x, hx, e⟩ := key v hvA
        exact ⟨x, hx, e.trans (hq0 v hv)⟩
      · have ht := θ.map_source (x := w) (by rw [hθs]; exact ⟨mem_ball_zero_iff.2 l, hw0⟩)
        rw [hθt] at ht
        obtain ⟨x, hx, e⟩ := key (θ w) ⟨hBb ht.1, fun h => ht.2 (ball_subset_closedBall h)⟩
        refine ⟨x, hx, e.trans ?_⟩
        rw [← hθq, θ.left_inv (by rw [hθs]; exact ⟨mem_ball_zero_iff.2 l, hw0⟩)]
  -- the singular values
  set T : Set E := q '' (S ∩ A) ∪ {0} with hT
  have hTball : T ⊆ ball 0 1 := by
    rintro _ (⟨v, ⟨hvS, hv⟩, rfl⟩ | h)
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 (hqB v hv)) with e | l
      · exact absurd hvS (hu2 v (hle (sphere_subset_closedBall
          (hqs v hv (mem_sphere_zero_iff_norm.2 e))))).2.1
      · exact mem_ball_zero_iff.2 l
    · exact h ▸ mem_ball_self zero_lt_one
  have hTnd : interior (closure T) = ∅ := by
    set C : Set E := q '' (closure S ∩ A) ∪ {0} with hC
    have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
    have hCc : IsClosed C := ((hAc.inter_left isClosed_closure).image_of_continuousOn
      (hqc.mono inter_subset_right)).isClosed.union isClosed_singleton
    have hTC : closure T ⊆ C := closure_minimal
      (union_subset_union_left _ (image_mono (inter_subset_inter_left _ subset_closure))) hCc
    refine subset_empty_iff.1 ((interior_mono hTC).trans fun w hw => ?_)
    have hCB : C ⊆ B := by
      rintro _ (⟨v, ⟨-, hv⟩, rfl⟩ | h)
      · exact hqB v hv
      · exact h ▸ mem_closedBall_self zero_le_one
    have hwb : w ∈ ball (0 : E) 1 := by
      have := interior_mono hCB hw
      rwa [interior_closedBall _ one_ne_zero] at this
    -- an open part away from the centre goes back into the closure of `S`
    set O : Set E := interior C ∩ ball 0 1 ∩ {0}ᶜ with hO
    have hOo : IsOpen O := (isOpen_interior.inter isOpen_ball).inter isOpen_compl_singleton
    have hOne : O.Nonempty :=
      (dense_compl_singleton (0 : E)).inter_open_nonempty _ (isOpen_interior.inter isOpen_ball)
        ⟨w, hw, hwb⟩
    have hOs : O ⊆ θ.source := fun x hx => hθs ▸ ⟨hx.1.2, hx.2⟩
    have him : θ '' O ⊆ interior (closure S) := interior_maximal (by
      rintro _ ⟨x, hx, rfl⟩
      rcases interior_subset hx.1.1 with ⟨v, ⟨hvS, hv⟩, rfl⟩ | h
      · have hvt : v ∈ θ.target := by
          rw [hθt]
          refine ⟨?_, fun h => ?_⟩
          · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hv.1) with e | l
            · exact absurd (hq0 v (mem_sphere_zero_iff_norm.2 e)) hx.2
            · exact mem_ball_zero_iff.2 l
          · rcases eq_or_lt_of_le (mem_closedBall.1 h) with e | l
            · refine (mem_ball_zero_iff.1 hx.1.2).ne ?_
              rw [hqu v e, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, e]
              field_simp
            · exact hv.2 l
        rw [← hθq, θ.right_inv hvt]
        exact hvS
      · exact absurd h hx.2) (θ.isOpen_image_of_subset_source hOo hOs)
    obtain ⟨x, hx⟩ := hOne
    rw [hSnd] at him
    exact (him (mem_image_of_mem θ hx)).elim
  have hφinj : ∀ x ∈ B, ∀ y ∈ B, φ x = φ y → φ x ∉ T → x = y := fun x hx y hy h hT' => by
    have hne : φ x ≠ 0 := fun e => hT' (Or.inr e)
    rw [hφe ⟨x, hx⟩] at hne h hT'
    rw [hφe ⟨y, hy⟩] at h
    obtain ⟨a, ha, haρ, has, ham, ea⟩ := hψ0 _ (hg₁W _) hne
    obtain ⟨b, hb, hbρ, hbs, hbm, eb⟩ := hψ0 _ (hg₁W _) (h ▸ hne)
    have hin : ∀ v, v ∈ A → v ∉ sphere (0 : E) 1 → v ∈ sphere u ρ ∨ v ∈ θ.target := fun v hv hs =>
      or_iff_not_imp_left.2 fun hu' => by
        rw [hθt]
        exact ⟨mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hv.1) hs),
          fun h => hu' (mem_sphere.2 (le_antisymm (mem_closedBall.1 h) (not_lt.1 hv.2)))⟩
    have hqab : q (f a) = q (f b) := ea ▸ eb ▸ h
    have hfab : f a = f b := by
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 (hqB _ ⟨ha, haρ⟩)) with e | l
      · have e1 := hqs _ ⟨ha, haρ⟩ (mem_sphere_zero_iff_norm.2 e)
        have e2 := hqs _ ⟨hb, hbρ⟩ (mem_sphere_zero_iff_norm.2 (hqab ▸ e))
        rw [hqu _ e1, hqu _ e2] at hqab
        simpa using smul_right_injective E (one_div_ne_zero hρ.ne') hqab
      · have ht : ∀ v, v ∈ A → v ∉ sphere (0 : E) 1 → ‖q v‖ < 1 → v ∈ θ.target :=
          fun v hv hs hl => (hin v hv hs).resolve_left fun e => hl.ne (by
            rw [hqu v e, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
              mem_sphere.1 e]
            field_simp)
        exact θ.symm.injOn (ht _ ⟨ha, haρ⟩ has l) (ht _ ⟨hb, hbρ⟩ hbs (hqab ▸ l))
          (by rw [hθq]; exact hqab)
    have : a = b := hinj a b ha hfab fun hS => hT' (ea.symm ▸ Or.inl ⟨f a, ⟨hS, ha, haρ⟩, rfl⟩)
    subst this
    exact congrArg Subtype.val (hg₁.injective (ham.symm.trans hbm))
  -- the chart at the centre
  have h0t : (0 : E) ∈ θ.target := hθt ▸ ⟨mem_ball_self zero_lt_one,
    fun h => (hu2 0 (hle h)).2.2 rfl⟩
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
    (θ.open_source.mem_nhds (θ.map_target h0t))
  set z := θ.symm 0 with hz
  set P : Set E := B ∩ φ ⁻¹' closedBall z r with hP
  set a : E → X := fun x => if h : x ∈ B then ι' (g₁ ⟨x, h⟩) else ι' (g₁ ⟨0,
    mem_closedBall_self zero_le_one⟩) with hadef
  have hPK : ∀ x (hx : x ∈ B), φ x ∈ closedBall z r →
      ∃ w ∈ K, f w ∈ θ.target ∧ ι w = g₁ ⟨x, hx⟩ ∧ φ x = q (f w) ∧ a x = w := fun x hx hxz => by
    have hs := hrs hxz
    rw [hθs] at hs
    have e0 := hφe ⟨x, hx⟩
    obtain ⟨w, hw, hwρ, hws, hwm, e⟩ := hψ0 _ (hg₁W _) (e0 ▸ hs.2)
    refine ⟨w, hw, ?_, hwm, e0.trans e, ?_⟩
    · rw [hθt]
      refine ⟨mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hw) hws), fun h => ?_⟩
      rcases eq_or_lt_of_le (mem_closedBall.1 h) with e' | l
      · refine (mem_ball_zero_iff.1 hs.1).ne ?_
        rw [e0, e, hqu _ e', norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, e']
        field_simp
      · exact hwρ l
    · simp only [hadef, dif_pos hx, ← hwm, hι'l w hw]
  have hac : ContinuousOn a P := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (hι'c.comp_continuous (hg₁.continuous.comp (continuous_inclusion inter_subset_left))
      fun x => ?_).congr fun x => ?_
    · obtain ⟨w, hw, -, hwm, -⟩ := hPK x x.2.1 x.2.2
      exact ⟨w, hw, hwm⟩
    · simp only [comp_apply, domRestrict_apply, hadef]
      split_ifs with hx
      · rfl
      · exact absurd x.2.1 hx
  refine ⟨φ, T, z, r, a, θ, ⟨hφc, fun x hx => by rw [hφe ⟨x, hx⟩]; exact hψB _ (hg₁W _), hsurj,
      hφid, hsph, ((hScount.mono inter_subset_left).image q).union (countable_singleton 0), hTball,
      hTnd, hφinj⟩, hr, fun x hx => (hθs ▸ hrs hx : x ∈ ball (0 : E) 1 \ {0}).1,
    θ.continuousOn.mono hrs, θ.injOn.mono hrs,
    θ.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hrs),
    θ.right_inv h0t, hac, fun x hx y hy e => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨v, -, -, hvm, -, ev⟩ := hPK x hx.1 hx.2
    obtain ⟨w, -, -, hwm, -, ew⟩ := hPK y hy.1 hy.2
    obtain rfl : v = w := ev ▸ ew ▸ e
    exact congrArg Subtype.val (hg₁.injective (hvm.symm.trans hwm))
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, -, hwt, -, e, ew⟩ := hPK x hx.1 hx.2
      refine ⟨φ x, hx.2, ?_⟩
      rw [e, ew, ← hθq, θ.right_inv hwt]
    · rintro ⟨v, hv, e⟩
      have hwt : f w ∈ θ.target := e ▸ θ.map_source (hrs hv)
      have hwt' := hwt
      rw [hθt] at hwt'
      have hwK : w ∈ K := hBb hwt'.1
      have hwW : ι w ∉ W := fun ⟨w', hw', e'⟩ =>
        hwt'.2 (ball_subset_closedBall (hιi (hBb (hball hw')) hwK e' ▸ hw'))
      obtain ⟨x, hx⟩ := hmem _ hwW
      refine ⟨x, ⟨x.2, ?_⟩, ?_⟩
      · show φ x ∈ closedBall z r
        rw [hφe, hx, hψK w hwK, ← hθq, ← e, θ.left_inv (hrs hv)]
        exact hv
      · simp only [hadef, dif_pos x.2, Subtype.coe_eta, hx, hι'l w hwK]
  · obtain ⟨w, -, hwt, -, e, ew⟩ := hPK x hx.1 hx.2
    rw [ew, e, ← hθq, θ.right_inv hwt]

/-- A map near a fibre whose neighbourhood lies in a copy of the model space is, there, a copy of
a map of the unit ball. -/
theorem exists_model (hrk : 1 < Module.rank ℝ E) {f : X → E} {S : Set E} {y : E} {r : ℝ}
    (hr : 0 < r) (hK : IsCompact (f ⁻¹' closedBall y r))
    (hfc : ContinuousOn f (f ⁻¹' closedBall y r)) (hon : closedBall y r ⊆ range f)
    (hScount : S.Countable) (hSnd : interior (closure S) = ∅)
    (hinj : ∀ x x', f x ∈ closedBall y r → f x = f x' → f x ∉ S → x = x') {j : X → E}
    (hj : ContinuousOn j (f ⁻¹' closedBall y r)) (hji : InjOn j (f ⁻¹' closedBall y r))
    (hjo : IsOpen (j '' (f ⁻¹' ball y r))) :
    ∃ (φ : E → E) (T : Set E) (z : E) (s : ℝ) (a : E → X) (c : E → E),
      (ContinuousOn φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
        SurjOn φ (closedBall 0 1) (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : E) 1, φ x = x) ∧
        (∀ x ∈ closedBall (0 : E) 1, φ x ∈ sphere 0 1 → x ∈ sphere 0 1) ∧ T.Countable ∧
        T ⊆ ball 0 1 ∧ interior (closure T) = ∅ ∧
        ∀ x ∈ closedBall (0 : E) 1, ∀ x' ∈ closedBall (0 : E) 1, φ x = φ x' → φ x ∉ T → x = x') ∧
      0 < s ∧ closedBall z s ⊆ ball 0 1 ∧ ContinuousOn c (closedBall z s) ∧
      InjOn c (closedBall z s) ∧ IsOpen (c '' ball z s) ∧ c z = y ∧
      ContinuousOn a (closedBall 0 1 ∩ φ ⁻¹' closedBall z s) ∧
      InjOn a (closedBall 0 1 ∩ φ ⁻¹' closedBall z s) ∧
      a '' (closedBall 0 1 ∩ φ ⁻¹' closedBall z s) = f ⁻¹' (c '' closedBall z s) ∧
      ∀ x ∈ closedBall (0 : E) 1 ∩ φ ⁻¹' closedBall z s, f (a x) = c (φ x) := by
  set n := Module.finrank ℝ E
  have L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hM : ∀ p : M, ∃ σ : E → M, IsOpenEmbedding σ ∧ range σ = {p}ᶜ := fun p => by
    obtain ⟨σ, hσ, hσr⟩ := exists_isOpenEmbedding_compl_singleton_sphere p
    exact ⟨σ ∘ L, hσ.comp L.toHomeomorph.isOpenEmbedding,
      by rw [range_comp, L.surjective.range_eq, image_univ, hσr]⟩
  obtain ⟨p₀⟩ : Nonempty M := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨σ, hσ, -⟩ := hM p₀
  -- move the ball to the unit ball
  let e : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y)
  have he : ∀ v, e v = y + r • v := fun _ => rfl
  have hcball : ∀ v, e v ∈ closedBall y r ↔ v ∈ closedBall (0 : E) 1 := fun v => by
    simp [he, norm_smul, abs_of_pos hr, hr]
  have hball : ∀ v, e v ∈ ball y r ↔ v ∈ ball (0 : E) 1 := fun v => by
    simp [he, norm_smul, abs_of_pos hr, hr]
  have hpc : (e.symm ∘ f) ⁻¹' closedBall 0 1 = f ⁻¹' closedBall y r := by
    ext x; simp [← hcball]
  have hpb : (e.symm ∘ f) ⁻¹' ball 0 1 = f ⁻¹' ball y r := by
    ext x; simp [← hball]
  obtain ⟨φ, T, z, s, a, c, hφ, hs, hsub, hc, hci, hco, hcz, hac, hai, him, heq⟩ :=
    exists_model_unit hrk hM (f := e.symm ∘ f) (S := e.symm '' S) (ι := σ ∘ j)
      (hpc ▸ hK) (hpc ▸ e.symm.continuous.comp_continuousOn hfc)
      (fun v hv => by
        obtain ⟨x, hx⟩ := hon ((hcball v).2 hv)
        exact ⟨x, by simp [hx]⟩)
      (hScount.image _)
      (by rw [← e.symm.image_closure, ← e.symm.image_interior, hSnd, image_empty])
      (fun x x' hx h hn => hinj x x' (hpc.subset hx) (e.symm.injective h)
        fun hS => hn ⟨_, hS, rfl⟩)
      (hpc ▸ hσ.continuous.comp_continuousOn hj)
      (hpc ▸ hσ.injective.comp_injOn hji)
      (by rw [hpb, image_comp]; exact hσ.isOpenMap _ hjo)
  refine ⟨φ, T, z, s, a, e ∘ c, hφ, hs, hsub, e.continuous.comp_continuousOn hc,
    e.injective.comp_injOn hci, ?_, by simp [he, hcz], hac, hai, ?_, fun x hx => ?_⟩
  · rw [image_comp]; exact e.isOpenMap _ hco
  · rw [him, preimage_comp, image_comp, e.image_eq_preimage_symm]
  · rw [comp_apply, ← heq x hx, comp_apply, e.apply_symm_apply]

end TopologicalFour.Skyscraper
