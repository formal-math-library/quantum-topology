/-
Limits of bounded functions with simple poles on curves converging to a nodal curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Basic

/-!
# Limits of functions with simple poles

Let glued surfaces converge to a glued surface and let functions with simple poles at points
tending to fixed points be bounded on fixed circles round these.  Along every ultrafilter they
converge, uniformly on compact sets off the special points and the poles, to such a function on
the limit; near the poles the numerators converge.  Equal values at the two points of a pair come
from the maximum principle on the linked pieces.

## Main results

* `StableMappingClass.Moduli.PoleCoordinates.exists_limit`.
-/

open Set Filter Topology Metric Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The numerator of a function with a simple pole at the point with coordinate `b`: the limit
of the function times the coordinate minus `b`. -/
def numerator {Z : Type*} [TopologicalSpace Z] (φ : OpenPartialHomeomorph Z ℂ) (b : ℂ)
    (F : Z → ℂ) (w : ℂ) : ℂ :=
  limUnder (𝓝[≠] w) fun v => (v - b) * F (φ.symm v)

/-- A continuous function which agrees near a point with the product is the numerator there. -/
theorem numerator_eq {Z : Type*} [TopologicalSpace Z] {φ : OpenPartialHomeomorph Z ℂ} {b w : ℂ}
    {F : Z → ℂ} {G : ℂ → ℂ} (hG : ContinuousAt G w)
    (heq : ∀ᶠ v in 𝓝[≠] w, (v - b) * F (φ.symm v) = G v) : numerator φ b F w = G w :=
  ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h => h.symm)).limUnder_eq

/-- On an open set where the function is a continuous function over the coordinate minus `b`,
this function is the numerator. -/
theorem numerator_eqOn {Z : Type*} [TopologicalSpace Z] {φ : OpenPartialHomeomorph Z ℂ} {b : ℂ}
    {F : Z → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hG : ContinuousOn G U)
    (heq : ∀ w ∈ U, w ≠ b → F (φ.symm w) = G w / (w - b)) : EqOn (numerator φ b F) G U := by
  intro w hw
  refine numerator_eq (hG.continuousAt (hU.mem_nhds hw)) ?_
  have hb : ∀ᶠ v in 𝓝[≠] w, v ≠ b := by
    rcases eq_or_ne w b with rfl | hne
    · exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)
  filter_upwards [hb, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hw)] with v hv hvU
  rw [heq v hvU hv, mul_div_cancel₀ _ (sub_ne_zero.2 hv)]

namespace PoleCoordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
  {α : Type*} {Y : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]
  [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)] [∀ a, IsManifold 𝓘(ℂ) ω (Y a)]
  {κ : Type*} {κ' : α → Type*} {ι : Type*} [Finite ι] [Nonempty ι]
  {l : Filter α} {h : ∀ a, X → Y a} {node : κ → X × X} {nodeY : ∀ a, κ' a → Y a × Y a}
  {p : ι → X} {B : Set X} (P : PoleCoordinates l h p B) {F : ∀ a, Y a → ℂ} {M : ℝ}
  {u : Ultrafilter α} {q : ∀ a, ι → Y a}

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Round each point off `B` and the poles the functions converge uniformly on a closed disc to a
holomorphic function of the coordinate. -/
private theorem exists_local_limit (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) (hu : (u : Filter α) ≤ l)
    (hF : ∀ᶠ a in (u : Filter α), F a ∈ polarFunctions (nodeY a) (q a) ∧
      P.IsBoundedOnCircles a (F a) M) {x : X} (hx : x ∉ B ∪ range p) :
    ∃ (z : OpenPartialHomeomorph X ℂ) (r : ℝ) (L : ℂ → ℂ),
      z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ x ∈ z.source ∧ 0 < r ∧
      closedBall (z x) r ⊆ z.target ∧
      Disjoint (z.symm '' closedBall (z x) r) (B ∪ range p) ∧
      DifferentiableOn ℂ L (ball (z x) r) ∧
      TendstoUniformlyOn (fun a w => F a (h a (z.symm w))) L (u : Filter α)
        (closedBall (z x) (r / 2)) := by
  obtain ⟨z, r, C, φ, hxz, hz, hoff, hev⟩ := P.exists_coordinate_bound H hq hx
  have hr := hz.pos
  obtain ⟨L, hL, hlim⟩ := exists_limit_of_bounded u (G := fun a => F a ∘ (φ a).symm)
    (c := z x) (R := r / 2) (M := C * M) (by
      filter_upwards [hF, hu hev, hu hz.eventually_chart] with a ha he hc
      exact ⟨polarFunctions.differentiableOn_comp_symm ha.1 hc.1 hc.2.2.1 fun w hw => (he w hw).1,
        fun w hw => (he w hw).2 _ ha.1 M ha.2⟩)
  refine ⟨z, r / 2, L, hz.mem_atlas, hxz, by linarith,
    (closedBall_subset_closedBall (by linarith)).trans hz.subset_target,
    hoff.mono_left (image_mono (closedBall_subset_closedBall (by linarith))), hL, ?_⟩
  have hsub : closedBall (z x) (r / 2 / 2) ⊆ ball (z x) r :=
    closedBall_subset_ball (by linarith)
  refine (hlim _ (by linarith) _ (fun U hU => hu (hz.tendsto.mono hsub U hU))).congr ?_
  filter_upwards [hu hz.eventually_chart] with a hc w hw
  show F a ((φ a).symm (φ a (h a (z.symm w)))) = F a (h a (z.symm w))
  rw [(φ a).left_inv (hc.2.1 (hsub hw))]

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] in
/-- Off the discs the limit is bounded by the bound on the circles. -/
private theorem norm_limit_le (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) (hu : (u : Filter α) ≤ l)
    (hF : ∀ᶠ a in (u : Filter α), F a ∈ polarFunctions (nodeY a) (q a) ∧
      P.IsBoundedOnCircles a (F a) M) {y : X} (hy : y ∉ B) (hd : ∀ j, y ∉ P.disc j) {g : ℂ}
    (hg : Tendsto (fun a => F a (h a y)) (u : Filter α) (𝓝 g)) : ‖g‖ ≤ M := by
  refine le_of_tendsto hg.norm ?_
  have hK : IsCompact ({y} ∪ ⋃ j, P.disc j) :=
    isCompact_singleton.union P.isCompact_iUnion_disc.1
  have hKB : Disjoint ({y} ∪ ⋃ j, P.disc j) B :=
    (Set.disjoint_singleton_left.2 hy).union_left P.isCompact_iUnion_disc.2
  filter_upwards [hF, hu (P.eventually_norm_le_outside H hq), hu (H.eventually_injOn _ hK hKB),
    hu (eventually_all.2 fun j => (P.isLimit j).eventually_chart)] with a ha hout hinj hc
  refine hout _ ha.1 M ha.2 _ fun j ⟨w, hw, hwy⟩ => ?_
  have hj := (P.isLimit j).pos
  obtain ⟨x, ⟨v, hv, hvx⟩, hxw⟩ :=
    (hc j).2.2.2 (mem_image_of_mem _ (ball_subset_ball (by linarith) hw))
  have hxd : x ∈ P.disc j := ⟨v, ball_subset_closedBall hv, hvx⟩
  exact hd j ((hinj.1 (Or.inr (mem_iUnion.2 ⟨j, hxd⟩)) (Or.inl rfl) (hxw.trans hwy)) ▸ hxd)

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)]
  [Nonempty ι] in
/-- At a pole the numerators converge. -/
private theorem exists_numerator_limit (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q)
    (hu : (u : Filter α) ≤ l)
    (hF : ∀ᶠ a in (u : Filter α), F a ∈ polarFunctions (nodeY a) (q a) ∧
      P.IsBoundedOnCircles a (F a) M) (j : ι) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (P.centre j) (P.radius j / 4)) ∧
      (∀ ρ < P.radius j / 4,
        TendstoUniformlyOn (fun a => numerator (P.coord j a) (P.pole q j a) (F a)) L (u : Filter α)
          (closedBall (P.centre j) ρ)) ∧
      ∀ w ∈ ball (P.centre j) (P.radius j / 4), w ≠ P.centre j →
        Tendsto (fun a => F a (h a ((P.chart j).symm w))) (u : Filter α)
          (𝓝 (L w / (w - P.centre j))) := by
  have hpos := (P.isLimit j).pos
  set c := P.centre j with hc
  set r := P.radius j with hr
  have hnum : ∀ᶠ a in (u : Filter α),
      (DifferentiableOn ℂ (numerator (P.coord j a) (P.pole q j a) (F a)) (ball c (r / 2)) ∧
        (∀ w ∈ ball c (r / 2), w ≠ P.pole q j a → F a ((P.coord j a).symm w) =
          numerator (P.coord j a) (P.pole q j a) (F a) w / (w - P.pole q j a))) ∧
      ∀ w ∈ ball c (r / 4), ‖numerator (P.coord j a) (P.pole q j a) (F a) w‖ ≤ r * M := by
    filter_upwards [hF, hu (P.eventually_exists_eq_div H hq)] with a ha hdiv
    obtain ⟨G, hGd, hG, hGM⟩ := hdiv _ ha.1 M ha.2 j
    have he := numerator_eqOn isOpen_ball hGd.continuousOn hG
    refine ⟨⟨hGd.congr he, fun w hw hne => by rw [hG w hw hne, he hw]⟩, fun w hw => ?_⟩
    rw [he (ball_subset_ball (by linarith) hw)]
    exact hGM w (ball_subset_closedBall hw)
  obtain ⟨L, hL, hlim⟩ := exists_limit_of_bounded u
    (hnum.mono fun a ha => ⟨ha.1.1.mono (ball_subset_ball (by linarith)), ha.2⟩)
  have hid : ∀ ρ < r / 4,
      TendstoUniformlyOn (fun _ : α => (id : ℂ → ℂ)) id (u : Filter α) (closedBall c ρ) :=
    fun ρ _ U hU => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU
  refine ⟨L, hL, fun ρ hρ => hlim ρ hρ _ (hid ρ hρ), fun w hw hne => ?_⟩
  have hw' : dist w c < r / 4 := hw
  have hcr : ball c r ⊇ closedBall c (dist w c) := closedBall_subset_ball (by linarith)
  have hχ : TendstoUniformlyOn (fun a v => P.coord j a (h a ((P.chart j).symm v))) id
      (u : Filter α) (closedBall c (dist w c)) :=
    fun U hU => hu ((P.isLimit j).tendsto.mono hcr U hU)
  have h1 : Tendsto (fun a => numerator (P.coord j a) (P.pole q j a) (F a)
      (P.coord j a (h a ((P.chart j).symm w)))) (u : Filter α) (𝓝 (L w)) :=
    (hlim _ hw' _ hχ).tendsto_at (mem_closedBall.2 le_rfl)
  have h2 : Tendsto (fun a => P.coord j a (h a ((P.chart j).symm w))) (u : Filter α) (𝓝 w) :=
    hχ.tendsto_at (mem_closedBall.2 le_rfl)
  have h3 : Tendsto (fun a => P.pole q j a) (u : Filter α) (𝓝 c) :=
    (P.tendsto_pole hq j).mono_left hu
  have hsep : ∀ᶠ a in (u : Filter α),
      P.coord j a (h a ((P.chart j).symm w)) - P.pole q j a ≠ 0 :=
    (h2.sub h3).eventually_ne (sub_ne_zero.2 hne)
  refine (h1.div (h2.sub h3) (sub_ne_zero.2 hne)).congr' ?_
  filter_upwards [hnum, hsep, hu (P.isLimit j).eventually_chart,
    h2.eventually (isOpen_ball.mem_nhds (mem_ball.2 (show dist w c < r / 2 by linarith)))]
    with a ha hne' hc' hball
  have h5 := ha.1.2 _ hball (sub_ne_zero.1 hne')
  rw [(P.coord j a).left_inv (hc'.2.1 (hcr (mem_closedBall.2 le_rfl)))] at h5
  exact h5.symm

/-- **Limits of bounded functions with simple poles.**  Along an ultrafilter, functions with
simple poles at points tending to the given ones, bounded on the circles round them, converge to
such a function on the limit, uniformly on compact sets off the special points and the poles;
near each pole the numerators converge uniformly. -/
theorem exists_limit (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) (hu : (u : Filter α) ≤ l)
    (hF : ∀ᶠ a in (u : Filter α), F a ∈ polarFunctions (nodeY a) (q a) ∧
      P.IsBoundedOnCircles a (F a) M) :
    ∃ G ∈ polarFunctions node p,
      (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
        TendstoUniformlyOn (fun a x => F a (h a x)) G (u : Filter α) K) ∧
      ∀ j, ∀ ρ < P.radius j / 4,
        TendstoUniformlyOn (fun a => numerator (P.coord j a) (P.pole q j a) (F a))
          (numerator (P.chart j) (P.centre j) G) (u : Filter α)
          (closedBall (P.centre j) ρ) := by
  classical
  choose L hLd hLu hLval using P.exists_numerator_limit H hq hu hF
  -- the limit off the special points
  have hloc : ∀ x, x ∉ B ∪ range p → ∃ g, Tendsto (fun a => F a (h a x)) (u : Filter α) (𝓝 g) := by
    intro x hx
    obtain ⟨z, r, Lx, -, hxz, hr, -, -, -, hlim⟩ := P.exists_local_limit H hq hu hF hx
    have h1 := hlim.tendsto_at (mem_closedBall_self (by linarith : 0 ≤ r / 2))
    rw [z.left_inv hxz] at h1
    exact ⟨_, h1⟩
  let G₀ : X → ℂ := fun x => if hx : x ∈ B ∪ range p then 0 else (hloc x hx).choose
  have hG₀ : ∀ x, x ∉ B ∪ range p → Tendsto (fun a => F a (h a x)) (u : Filter α) (𝓝 (G₀ x)) :=
    fun x hx => by
      simp only [G₀, dif_neg hx]
      exact (hloc x hx).choose_spec
  let G : X → ℂ := fun x => if x ∈ B then
    limUnder (𝓝[≠] chartAt ℂ x x) (G₀ ∘ (chartAt ℂ x).symm) else G₀ x
  have hGG₀ : ∀ x ∉ B, G x = G₀ x := fun x hx => if_neg hx
  have hnhd : ∀ x, x ∉ B ∪ range p → ∃ V ∈ 𝓝 x,
      TendstoUniformlyOn (fun a y => F a (h a y)) G (u : Filter α) V ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x := by
    intro x hx
    obtain ⟨z, r, Lx, hzat, hxz, hr, htgt, hoff, hLx, hlim⟩ := P.exists_local_limit H hq hu hF hx
    have hsub : closedBall (z x) (r / 2) ⊆ closedBall (z x) r :=
      closedBall_subset_closedBall (by linarith)
    have heq : ∀ w ∈ closedBall (z x) (r / 2), G (z.symm w) = Lx w := fun w hw => by
      have hno : z.symm w ∉ B ∪ range p :=
        Set.disjoint_left.1 hoff (mem_image_of_mem _ (hsub hw))
      rw [hGG₀ _ fun h => hno (Or.inl h)]
      exact tendsto_nhds_unique (hG₀ _ hno) (hlim.tendsto_at hw)
    have hV : z.source ∩ z ⁻¹' ball (z x) (r / 2) ∈ 𝓝 x :=
      (z.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxz, mem_ball_self (by linarith)⟩
    refine ⟨_, hV, ?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
      intro ε hε
      filter_upwards [hlim ε hε] with a ha y hy
      have h1 := ha (z y) (ball_subset_closedBall hy.2)
      rw [z.left_inv hy.1] at h1
      rwa [← heq _ (ball_subset_closedBall hy.2), z.left_inv hy.1] at h1
    · refine MDifferentiableAt.congr_of_eventuallyEq
        ((mdifferentiableAt_iff_differentiableAt.2 (hLx.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self hr)))).comp x
          ((contMDiffAt_of_mem_maximalAtlas hzat hxz).mdifferentiableAt (n := ω) (by simp))) ?_
      filter_upwards [hV] with y hy
      show G y = Lx (z y)
      rw [← heq _ (ball_subset_closedBall hy.2), z.left_inv hy.1]
  -- the special points
  have hB : ∀ b ∈ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G b := by
    intro b hb
    set χ := chartAt ℂ b with hχ
    have hbs : b ∈ χ.source := mem_chart_source ℂ b
    have hmem : (B \ {b} ∪ ⋃ j, P.disc j)ᶜ ∈ 𝓝 b := by
      refine ((H.finite_special.sdiff).isClosed.union
        (P.isCompact_iUnion_disc.1).isClosed).isOpen_compl.mem_nhds ?_
      rintro (h1 | h1)
      · exact h1.2 rfl
      · exact Set.disjoint_left.1 P.isCompact_iUnion_disc.2 h1 hb
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((χ.continuousAt_symm (χ.map_source hbs)).preimage_mem_nhds
        (by rw [χ.left_inv hbs]; exact hmem)) (χ.open_target.mem_nhds (χ.map_source hbs)))
    have hgood : ∀ w ∈ ball (χ b) ε, w ≠ χ b →
        χ.symm w ∉ B ∪ range p ∧ ∀ j, χ.symm w ∉ P.disc j := by
      intro w hw hne
      obtain ⟨h1, h2⟩ := hεV hw
      have hd : ∀ j, χ.symm w ∉ P.disc j := fun j hj => h1 (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
      refine ⟨?_, hd⟩
      rintro (hwB | ⟨i, hi⟩)
      · refine h1 (Or.inl ⟨hwB, fun he => hne ?_⟩)
        rw [← χ.right_inv h2, show χ.symm w = b from he]
      · exact hd i (hi ▸ P.mem_disc i)
    have hd : DifferentiableOn ℂ (G₀ ∘ χ.symm) (ball (χ b) ε \ {χ b}) := by
      intro w hw
      obtain ⟨hno, -⟩ := hgood w hw.1 hw.2
      obtain ⟨V, -, -, hm⟩ := hnhd _ hno
      have h1 : DifferentiableAt ℂ (G ∘ χ.symm) w := by
        refine mdifferentiableAt_iff_differentiableAt.1 (hm.comp w ?_)
        exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b)
          ).mdifferentiableOn (n := ω) (by simp) w (hεV hw.1).2).mdifferentiableAt
          (χ.open_target.mem_nhds (hεV hw.1).2)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hw] with v hv
      exact (hGG₀ _ fun h => (hgood v hv.1 hv.2).1 (Or.inl h)).symm
    have hbd : BddAbove (norm ∘ (G₀ ∘ χ.symm) '' (ball (χ b) ε \ {χ b})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hno, hdisc⟩ := hgood w hw.1 hw.2
      exact P.norm_limit_le H hq hu hF (fun h => hno (Or.inl h)) hdisc (hG₀ _ hno)
    have hext := Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds (χ b) hε) hd hbd
    refine MDifferentiableAt.congr_of_eventuallyEq
      ((mdifferentiableAt_iff_differentiableAt.2
        (hext.differentiableAt (ball_mem_nhds (χ b) hε))).comp b
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b)
          hbs).mdifferentiableAt (n := ω) (by simp))) ?_
    filter_upwards [χ.open_source.mem_nhds hbs,
      (χ.continuousAt hbs).preimage_mem_nhds (ball_mem_nhds (χ b) hε)] with y hys hyb
    show G y = Function.update (G₀ ∘ χ.symm) (χ b) _ (χ y)
    by_cases hyb' : χ y = χ b
    · obtain rfl : y = b := χ.injOn hys hbs hyb'
      rw [Function.update_self]
      exact if_pos hb
    · have hno := (hgood _ hyb hyb').1
      rw [χ.left_inv hys] at hno
      rw [Function.update_of_ne hyb', Function.comp_apply, χ.left_inv hys]
      exact hGG₀ _ fun h => hno (Or.inl h)
  have hGd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (range p)ᶜ := fun x hx => by
    by_cases hxB : x ∈ B
    · exact (hB x hxB).mdifferentiableWithinAt
    · obtain ⟨V, -, -, hm⟩ := hnhd x (by rintro (h | h); exacts [hxB h, hx h])
      exact hm.mdifferentiableWithinAt
  have hK : ∀ K, IsCompact K → Disjoint K (B ∪ range p) →
      TendstoUniformlyOn (fun a x => F a (h a x)) G (u : Filter α) K := fun K hKc hKd => by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 fun s hs x hx => ?_
    obtain ⟨V, hV, hlim, -⟩ := hnhd x (Set.disjoint_left.1 hKd hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hlim s hs⟩
  -- the poles
  have hpole : ∀ j, ∀ w ∈ ball (P.centre j) (P.radius j / 4), w ≠ P.centre j →
      G ((P.chart j).symm w) = L j w / (w - P.centre j) := by
    intro j w hw hne
    have hr := (P.isLimit j).pos
    have hsm : w ∈ closedBall (P.centre j) (P.radius j) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    have hd : (P.chart j).symm w ∈ P.disc j := mem_image_of_mem _ hsm
    have hnB : (P.chart j).symm w ∉ B := fun h => Set.disjoint_left.1 (P.disjoint_special j) hd h
    have hno : (P.chart j).symm w ∉ B ∪ range p := by
      rintro (h | ⟨i, hi⟩)
      · exact hnB h
      · obtain rfl : i = j := by
          by_contra hij
          exact Set.disjoint_left.1 (P.pairwise_disjoint hij) (P.mem_disc i) (hi ▸ hd)
        refine hne ?_
        rw [← (P.chart i).right_inv ((P.isLimit i).subset_target hsm), ← hi]
        rfl
    rw [hGG₀ _ hnB]
    exact tendsto_nhds_unique (hG₀ _ hno) (hLval j w hw hne)
  refine ⟨G, ⟨hGd, fun j => ?_, fun j => ?_, fun k => ?_⟩, hK, fun j ρ hρ => ?_⟩
  · rw [hGG₀ _ (P.notMem_special j)]
    exact dif_pos (Or.inr (mem_range_self j))
  · have hr := (P.isLimit j).pos
    refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas _)
      (P.isLimit j).mem_atlas (mem_chart_source ℂ _) (P.mem_source j) ?_
    have h1 : ∀ᶠ y in 𝓝[≠] (p j),
        L j (P.chart j y) = (P.chart j y - P.chart j (p j)) * G y := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((P.chart j).open_source.mem_nhds (P.mem_source j)),
        mem_nhdsWithin_of_mem_nhds (((P.chart j).continuousAt (P.mem_source j)).preimage_mem_nhds
          (ball_mem_nhds (P.centre j) (show 0 < P.radius j / 4 by linarith)))] with y hne hys hyb
      have hne' : P.chart j y ≠ P.centre j := fun he =>
        hne ((P.chart j).injOn hys (P.mem_source j) he)
      have h2 := hpole j _ hyb hne'
      rw [(P.chart j).left_inv hys] at h2
      rw [h2]
      exact (mul_div_cancel₀ _ (sub_ne_zero.2 hne')).symm
    have hc : ContinuousAt (fun y => L j (P.chart j y)) (p j) :=
      ContinuousAt.comp (g := L j) (f := fun y => P.chart j y)
        ((hLd j).continuousOn.continuousAt (isOpen_ball.mem_nhds
          (show P.centre j ∈ ball (P.centre j) (P.radius j / 4) from
            mem_ball_self (by linarith))))
        ((P.chart j).continuousAt (P.mem_source j))
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ).congr' h1 EventuallyEq.rfl
  · -- equal values at a pair
    by_contra hne
    obtain ⟨hb₀, hb₁⟩ := H.node_mem k
    set g₀ := G (node k).1 with hg₀
    set g₁ := G (node k).2 with hg₁
    set d := ‖g₀ - g₁‖ with hdd
    have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hKo : IsOpen (⋃ j, P.disc j)ᶜ := P.isCompact_iUnion_disc.1.isClosed.isOpen_compl
    have hV : ∀ b ∈ B, (⋃ j, P.disc j)ᶜ ∩ {x | ‖G x - G b‖ < d / 12} ∈ 𝓝 b := fun b hb =>
      inter_mem (hKo.mem_nhds fun h => Set.disjoint_left.1 P.isCompact_iUnion_disc.2 h hb)
        (((hB b hb).continuousAt.sub continuousAt_const).norm.preimage_mem_nhds
          (Iio_mem_nhds (show ‖G b - G b‖ < d / 12 by rw [sub_self, norm_zero]; linarith)))
    obtain ⟨R₀, R₁, hR₀, hR₁, hR₀n, hR₁n, hR₀V, hR₁V, hneck⟩ :=
      H.exists_neck k _ (hV _ hb₀) _ (hV _ hb₁)
    have hoff : ∀ {R : Set X} {b : X},
        R ⊆ ((⋃ j, P.disc j)ᶜ ∩ {x | ‖G x - G b‖ < d / 12}) \ B →
          Disjoint R (B ∪ range p) := fun hR => Set.disjoint_left.2 fun x hx hxb =>
      hxb.elim (hR hx).2 fun ⟨i, hi⟩ => (hR hx).1.1 (mem_iUnion.2 ⟨i, hi ▸ P.mem_disc i⟩)
    have h0 := Metric.tendstoUniformlyOn_iff.1 (hK R₀ hR₀ (hoff hR₀V)) (d / 12) (by linarith)
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hK R₁ hR₁ (hoff hR₁V)) (d / 12) (by linarith)
    have hfin := hneck _ P.isCompact_iUnion_disc.1 P.isCompact_iUnion_disc.2
      (Set.disjoint_left.2 fun x hx hxv => hxv.1 hx) (Set.disjoint_left.2 fun x hx hxv => hxv.1 hx)
    obtain ⟨a, hFa, ⟨N, hN, hsat, hlink, hfr, hfrR, hR₀N, hR₁N, hNE⟩, hq', ha0, ha1⟩ :=
      (hF.and ((hfin.filter_mono hu).and (((P.eventually_mem_image hq
        (η := P.radius) fun i => (P.isLimit i).pos).filter_mono hu).and (h0.and h1)))).exists
    have hNp : N ⊆ (range (q a))ᶜ := by
      rintro y hy ⟨i, rfl⟩
      obtain ⟨v, hv, hvq⟩ := hq' i
      exact Set.disjoint_left.1 hNE hy ⟨_, mem_iUnion.2
        ⟨i, mem_image_of_mem _ (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hv))⟩,
        hvq⟩
    have hnear : ∀ {R : Set X} {b : X},
        R ⊆ ((⋃ j, P.disc j)ᶜ ∩ {x | ‖G x - G b‖ < d / 12}) \ B →
          (∀ x ∈ R, dist (G x) (F a (h a x)) < d / 12) →
          ∀ x ∈ R, ‖F a (h a x) - G b‖ < d / 6 := fun {R b} hR hu x hx => by
      have h2 := hu x hx
      rw [dist_comm, dist_eq_norm] at h2
      have h3 : ‖G x - G b‖ < d / 12 := (hR hx).1.2
      calc ‖F a (h a x) - G b‖ ≤ ‖F a (h a x) - G x‖ + ‖G x - G b‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < d / 6 := by linarith
    have hn0 := hnear hR₀V ha0
    have hn1 := hnear hR₁V ha1
    have hcont : ContinuousOn (F a) N := hFa.1.1.continuousOn.mono hNp
    have hQ : ∀ y ∈ N, ‖F a y - g₀‖ * ‖F a y - g₁‖ ≤ 7 / 36 * d ^ 2 := by
      intro y hy
      rw [← norm_mul]
      refine norm_le_of_linked (node := nodeY a) hN hfr hsat hlink
        (F := fun y => (F a y - g₀) * (F a y - g₁))
        (((hFa.1.1.sub mdifferentiableOn_const).mul
          (hFa.1.1.sub mdifferentiableOn_const)).mono (interior_subset.trans hNp))
        ((hcont.sub continuousOn_const).mul (hcont.sub continuousOn_const))
        (fun m _ => by simp only [hFa.1.2.2.2 m]) (fun x hx => ?_) y hy
      rw [norm_mul]
      rcases hfrR hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · have h2 := hn0 v hv
        have h3 : ‖F a (h a v) - g₁‖ ≤ d / 6 + d :=
          (norm_sub_le_norm_sub_add_norm_sub _ g₀ _).trans (by linarith)
        nlinarith [mul_le_mul h2.le h3 (norm_nonneg _) (by linarith)]
      · have h2 := hn1 v hv
        have h3 : ‖F a (h a v) - g₀‖ ≤ d / 6 + d :=
          (norm_sub_le_norm_sub_add_norm_sub _ g₁ _).trans
            (by rw [norm_sub_rev g₁ g₀]; linarith)
        nlinarith [mul_le_mul h2.le h3 (norm_nonneg _) (by linarith)]
    have hexcl : ∀ y ∈ N, ¬(d / 2 ≤ ‖F a y - g₀‖ ∧ d / 2 ≤ ‖F a y - g₁‖) := fun y hy hh => by
      nlinarith [hQ y hy, mul_le_mul hh.1 hh.2 (by linarith) (norm_nonneg _), mul_pos hd hd]
    let A : Set (Y a) := N ∩ (fun y => ‖F a y - g₀‖) ⁻¹' Iic (d / 2)
    have hA : N \ A = N ∩ (fun y => ‖F a y - g₁‖) ⁻¹' Iic (d / 2) := by
      ext y
      constructor
      · rintro ⟨hy, hnA⟩
        have h2 : d / 2 < ‖F a y - g₀‖ := not_le.1 fun h => hnA ⟨hy, h⟩
        exact ⟨hy, (not_le.1 fun h => hexcl y hy ⟨h2.le, h⟩).le⟩
      · rintro ⟨hy, hy1⟩
        refine ⟨hy, fun hyA => ?_⟩
        have h2 : ‖F a y - g₀‖ ≤ d / 2 := hyA.2
        have h3 : ‖F a y - g₁‖ ≤ d / 2 := hy1
        have h4 : d ≤ ‖F a y - g₀‖ + ‖F a y - g₁‖ := by
          rw [hdd, norm_sub_rev (F a y) g₀]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        exact hexcl y hy ⟨by linarith, by linarith⟩
    have hAsat : ∀ m, (nodeY a m).1 ∈ A ↔ (nodeY a m).2 ∈ A := fun m => by
      show _ ∧ ‖F a _ - g₀‖ ≤ d / 2 ↔ _ ∧ ‖F a _ - g₀‖ ≤ d / 2
      rw [hsat m, hFa.1.2.2.2 m]
    rcases hlink A inter_subset_left
      ((hcont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed hN isClosed_Iic)
      (hA ▸ (hcont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed hN isClosed_Iic)
      hAsat with hempty | hfull
    · obtain ⟨v, hv⟩ := hR₀n
      exact hempty.subset (show h a v ∈ A from
        ⟨hR₀N ⟨v, hv, rfl⟩, (hn0 v hv).le.trans (by linarith)⟩)
    · obtain ⟨v, hv⟩ := hR₁n
      have h2 : ‖F a (h a v) - g₀‖ ≤ d / 2 := (hfull.symm.subset (hR₁N ⟨v, hv, rfl⟩)).2
      have h3 := hn1 v hv
      have h4 : d ≤ ‖F a (h a v) - g₀‖ + ‖F a (h a v) - g₁‖ := by
        rw [hdd, norm_sub_rev (F a (h a v)) g₀]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  · have hr := (P.isLimit j).pos
    refine (hLu j ρ hρ).congr_right fun w hw => ?_
    exact (numerator_eqOn (φ := P.chart j) (F := G) isOpen_ball (hLd j).continuousOn (hpole j)
      (closedBall_subset_ball hρ hw)).symm

end PoleCoordinates

end StableMappingClass.Moduli
