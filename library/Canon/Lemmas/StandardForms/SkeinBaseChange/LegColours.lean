/-
The colours and directions at a coupon are seen in the manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.ShapeFigure
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Signed colours of the bases of a coupon from the image in a manifold

Let two sets of data of ribbon graphs be placed in a manifold so that a coupon of the first and
one of the second are the same coupon and the ribbons near it are the same. Then the two coupons
have the same list of colours with directions along each base. The maps into the manifold and
the parametrisations of the two coupons may differ: along a ribbon that ends at a coupon the
direction is told by whether the directed velocity points into the ribbon.

## Main definitions

* `StandardForms.SkeinBaseChange.HasLegs`: ribbons are attached to coupons as in a diagram.
* `StandardForms.SkeinBaseChange.signedLeg`: the colour and direction of a base of a ribbon.

## Main results

* `StandardForms.SkeinBaseChange.map_signedLeg_eq_of_image_on`,
  `StandardForms.SkeinBaseChange.map_signedLeg_eq_of_image`.
* `StandardForms.SkeinBaseChange.baseColour_eq_of_signedLeg`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbons of the data are attached to the coupons as in a diagram. -/
structure HasLegs (S : Shape C) : Prop where
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (S.strand r)
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (S.strand r) s, S.framing r s]
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (S.plaque c)
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    S.strand r s = S.strand r' s' → r = r' ∧ (s = s' ∨ S.graph.annular r = true ∧ |s - s'| = 1)
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    S.plaque c q = S.plaque c' q' → c = c' ∧ q = q'
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    S.strand r s = S.plaque c q → ∃ e top, (r, e) ∈ S.graph.legs c top ∧ s = level e ∧
      q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x)
      (S.graph.legs c top) xs

/-- The data of a diagram, free ends allowed, have their ribbons attached. -/
theorem hasLegs_shape {A B : Boundary C} (D : Diagram A B) : HasLegs D.shape :=
  ⟨D.strand_contDiff, D.framing_independent, D.plaque_contDiff,
    fun r r' s hs s' hs' h => D.strand_injective r r' s s' hs hs' h,
    fun c c' q hq q' hq' h => D.plaque_injective c c' q q' hq hq' h,
    fun r c s hs q hq h => D.strand_plaque r c s q hs hq h, D.legs_attached⟩

/-- The colour of the ribbon of a base and whether it points upwards at a coupon. -/
def signedLeg (S : Shape C) (top : Bool) (b : Fin S.graph.ribbons × Bool) : C × Bool :=
  (S.colouring.ribbon b.1, S.graph.upward b !top)

/-! ### The direction at an end of a curve -/

section Curve

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A curve that runs from an end inside the image of a second one starts in the direction in
which the second starts: directed velocities that agree point both into or both out of the
curves. -/
theorem beq_eq_of_subset_curve {a b : ℝ → G} {A B : G} {e e' d d' : Bool}
    (ha : HasDerivAt a A (level e)) (hb : HasDerivAt b B (level e')) (hB : B ≠ 0)
    (heq : a (level e) = b (level e'))
    (hsub : ∀ W ∈ 𝓝 (level e'), ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
      ∃ x ∈ W, x ∈ Icc (0 : ℝ) 1 ∧ a s = b x)
    {t : ℝ} (ht : 0 < t) (hAB : outward d • A = (t * outward d') • B) :
    (e == d) = (e' == d') := by
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hB
  have hlam : L A = t * outward d' * outward d := by
    have h := congrArg L hAB
    simp only [map_smul, smul_eq_mul, hL, mul_one] at h
    cases d <;> simp_all [outward]
    linarith
  have hbL : HasDerivAt (fun x => L (b x)) 1 (level e') := hL ▸ L.hasFDerivAt.comp_hasDerivAt _ hb
  have haL : HasDerivAt (fun s => L (a s)) (L A) (level e) := L.hasFDerivAt.comp_hasDerivAt _ ha
  -- the second curve leaves its end in the inward direction
  have hg : ∀ᶠ x in 𝓝 (level e'), x ∈ Icc (0 : ℝ) 1 →
      0 ≤ -outward e' * (L (b x) - L (b (level e'))) := by
    have h := eventually_nhdsWithin_iff.1
      ((hasDerivAt_iff_tendsto_slope.1 hbL).eventually (eventually_gt_nhds one_pos))
    filter_upwards [h] with x hx hxI
    rcases eq_or_ne x (level e') with rfl | hne
    · simp
    · have h0 : 0 < slope (fun x => L (b x)) (level e') x := hx hne
      rw [slope_def_field] at h0
      cases e'
      · have hx0 : 0 < x - level false := by
          have : level false = 0 := rfl
          rw [this] at hne ⊢
          simpa using lt_of_le_of_ne hxI.1 hne.symm
        have := (div_pos_iff_of_pos_right hx0).1 h0
        simp [outward] at this ⊢
        linarith
      · have hx0 : x - level true < 0 := by
          have : level true = 1 := rfl
          rw [this] at hne ⊢
          linarith [lt_of_le_of_ne hxI.2 hne]
        rcases div_pos_iff.1 h0 with ⟨-, h1⟩ | ⟨h1, -⟩
        · linarith
        · simp [outward] at h1 ⊢
          linarith
  have key : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {level e}] (level e),
      0 ≤ outward e * outward e' * slope (fun s => L (a s)) (level e) s := by
    have h1 := (hsub _ hg).filter_mono
      (nhdsWithin_mono (level e) (sdiff_subset : Icc (0 : ℝ) 1 \ {level e} ⊆ Icc 0 1))
    filter_upwards [h1, self_mem_nhdsWithin] with s ⟨x, hx, hxI, hax⟩ hs
    have h2 := hx hxI
    rw [← hax, ← heq] at h2
    rw [slope_def_field]
    cases e
    · have hs0 : 0 < s - level false := by
        have : level false = 0 := rfl
        rw [this]
        simpa using lt_of_le_of_ne hs.1.1 (fun h => hs.2 (by simp [← h, this]))
      rw [show outward false = -1 from rfl, neg_one_mul, ← mul_div_assoc]
      exact div_nonneg (by linarith) hs0.le
    · have hs0 : s - level true < 0 := by
        have : level true = 1 := rfl
        rw [this]
        linarith [lt_of_le_of_ne hs.1.2 (fun h => hs.2 (by simp [h, this]))]
      rw [show outward true = 1 from rfl, one_mul, ← mul_div_assoc]
      exact div_nonneg_of_nonpos (by linarith) hs0.le
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {level e}] (level e)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    cases e
    · rw [show level false = 0 from rfl, Icc_sdiff_left, closure_Ioc (by norm_num)]
      simp
    · rw [show level true = 1 from rfl, Icc_sdiff_right, closure_Ico (by norm_num)]
      simp
  have hpos : 0 ≤ outward e * outward e' * L A :=
    ge_of_tendsto (((hasDerivAt_iff_tendsto_slope.1 haL).mono_left
      (nhdsWithin_mono _ fun s hs => hs.2)).const_mul _) key
  rw [hlam] at hpos
  cases e <;> cases e' <;> cases d <;> cases d' <;> simp [outward] at hpos ⊢ <;> linarith

end Curve

/-! ### Images in a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of equal coloured points of the manifold are equal. -/
theorem colour_eq_of_eq {z z' : Σ x : M, TangentSpace I x × TangentSpace I x × C} (h : z = z') :
    z.2.2.2 = z'.2.2.2 := by
  rw [h]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The first vectors of equal coloured points, read in the model space, are equal. -/
theorem vector_eq_of_eq {z z' : Σ x : M, TangentSpace I x × TangentSpace I x × C} (h : z = z') :
    (z.2.1 : E) = z'.2.1 := by
  rw [h]

variable [IsManifold I ∞ M] [T2Space M] {ψ ψ' : ℝ × ℝ × ℝ → M} {S S' : Shape C}

/-- **Signed colours from the image near a coupon.** As
`StandardForms.SkeinBaseChange.map_signedLeg_eq_of_image`, with only a set `A` of points of the
first data, containing the coupon and the ribbons that end at it, read by the map: ribbons outside
of `A` may be carried anywhere. -/
theorem map_signedLeg_eq_of_image_on (hS : HasLegs S) (hS' : HasLegs S')
    {c : Fin S.graph.coupons} {c' : Fin S'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (S.plaque c))
      (ψ' ∘ unitSquare.domRestrict (S'.plaque c')))
    {A : Set (ℝ × ℝ × ℝ)} (hplaque : ∀ q ∈ unitSquare, S.plaque c q ∈ A)
    (hlegs : ∀ top, ∀ b ∈ S.graph.legs c top, ∀ s ∈ Icc (0 : ℝ) 1, S.strand b.1 s ∈ A)
    (hinj : InjOn ψ A) (hinj' : InjOn ψ' (shapePoints S'))
    (hcont' : ContinuousOn ψ' (shapePoints S'))
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (S.plaque c q))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q)))
    {U : Set M} (hU : ∀ q ∈ unitSquare, ∀ᶠ p in 𝓝[shapePoints S] (S.plaque c q), ψ p ∈ U)
    (hto : ∀ z ∈ (Figure.image I ψ ({w ∈ (shapeFigure S).1 | w.1 ∈ A}, (shapeFigure S).2)).1,
      z.1 ∈ U → z ∈ (Figure.image I ψ' (shapeFigure S')).1)
    (hfrom : ∀ z ∈ (Figure.image I ψ' (shapeFigure S')).1,
      z.1 ∈ range (ψ' ∘ unitSquare.domRestrict (S'.plaque c')) →
      z ∈ (Figure.image I ψ ({w ∈ (shapeFigure S).1 | w.1 ∈ A}, (shapeFigure S).2)).1)
    (top : Bool) :
    (S'.graph.legs c' top).map (signedLeg S' top) = (S.graph.legs c top).map (signedLeg S top) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := hsame
  have hρ' : ∀ q : unitSquare, ψ' (S'.plaque c' q) = ψ (S.plaque c (ρ q)) := hρ
  have ann : ∀ {T : Shape C} {d : Fin T.graph.coupons} {t : Bool}
      {b : Fin T.graph.ribbons × Bool}, b ∈ T.graph.legs d t → T.graph.annular b.1 = false := by
    intro T d t b hb'
    by_contra hann
    exact T.graph.annular_not_leg b.1 b.2 d t (by simpa using hann) hb'
  have uniq : ∀ {T : Shape C}, HasLegs T → ∀ {b : Fin T.graph.ribbons × Bool} {r s},
      T.graph.annular b.1 = false → s ∈ Icc (0 : ℝ) 1 →
      T.strand b.1 (level b.2) = T.strand r s → r = b.1 ∧ s = level b.2 := by
    intro T hT b r s hann hs h
    obtain ⟨h1, h2⟩ := hT.strand_injective b.1 r _ (Diagram.level_mem _) s hs h
    rcases h2 with h2 | h2
    · exact ⟨h1.symm, h2.symm⟩
    · rw [hann] at h2
      exact absurd h2.1 (by simp)
  -- two bases at one point of the coupons have one colour and one direction
  have key : ∀ {b : Fin S.graph.ribbons × Bool} {b' : Fin S'.graph.ribbons × Bool}
      {x x' : ℝ}, b ∈ S.graph.legs c top → b' ∈ S'.graph.legs c' top → x ∈ Ioo (0 : ℝ) 1 →
      x' ∈ Ioo (0 : ℝ) 1 → S.strand b.1 (level b.2) = S.plaque c (x, level top) →
      S'.strand b'.1 (level b'.2) = S'.plaque c' (x', level top) →
      ψ' (S'.plaque c' (x', level top)) = ψ (S.plaque c (x, level top)) →
      signedLeg S' top b' = signedLeg S top b := by
    intro b b' x x' hbm hbm' hx hx' hp hp' hpt
    have hq : (x, level top) ∈ unitSquare := Diagram.mem_unitSquare_level hx top
    have hq' : (x', level top) ∈ unitSquare := Diagram.mem_unitSquare_level hx' top
    obtain ⟨r, e⟩ := b
    obtain ⟨r', e'⟩ := b'
    have hs : level e ∈ Icc (0 : ℝ) 1 := Diagram.level_mem e
    have hs' : level e' ∈ Icc (0 : ℝ) 1 := Diagram.level_mem e'
    have hann' : S'.graph.annular r' = false := ann hbm'
    have hUp : ψ (S.plaque c (x, level top)) ∈ U :=
      (hU _ hq).self_of_nhdsWithin (plaque_mem_shapePoints c hq)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ψ (S.strand r s) ∈ U →
        ∃ r₂, ∃ s₂ ∈ Icc (0 : ℝ) 1, ψ' (S'.strand r₂ s₂) = ψ (S.strand r s) ∧
          S'.colouring.ribbon r₂ = S.colouring.ribbon r ∧ ∃ t > (0 : ℝ),
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (S.strand r s)
              (outward (S.graph.dir r) • deriv (S.strand r) s) : E) =
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.strand r₂ s₂)
              ((t * outward (S'.graph.dir r₂)) • deriv (S'.strand r₂) s₂) := by
      intro s hs hsU
      have hz : (S.strand r s, ((1 : ℝ) * outward (S.graph.dir r)) • deriv (S.strand r) s,
          (1 : ℝ) • S.framing r s + (0 : ℝ) • deriv (S.strand r) s, S.colouring.ribbon r) ∈
          (shapeFigure S).1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨_, ⟨r₂, s₂, hs₂, t, ht, β, -, γ, rfl⟩, h⟩ :=
        hto _ (mem_image_of_mem _ ⟨hz, hlegs top (r, e) hbm s hs⟩) hsU
      refine ⟨r₂, s₂, hs₂, congrArg Sigma.fst h, colour_eq_of_eq h, t, ht, ?_⟩
      have h1 := vector_eq_of_eq h
      simp only [one_mul] at h1
      exact h1.symm
    obtain ⟨r₂, s₂, hs₂, hpt₂, hcol, t, ht, hvel⟩ := hmem _ hs (hp ▸ hUp)
    have hinj₂ : S'.strand r' (level e') = S'.strand r₂ s₂ :=
      hinj' (strand_mem_shapePoints r' hs') (strand_mem_shapePoints r₂ hs₂)
        (by rw [hp', hpt, hpt₂, hp])
    obtain ⟨rfl, rfl⟩ := uniq hS' (b := (r', e')) hann' hs₂ hinj₂
    refine Prod.ext hcol ?_
    -- the direction
    set χ := extChartAt I (ψ (S.strand r (level e)))
    have hsrc : ψ (S.strand r (level e)) ∈ χ.source := mem_extChartAt_source _
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (S.strand r (level e)) := hp ▸ hψ _ hq
    obtain ⟨hd', hi'⟩ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.strand r₂ (level e')) ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.strand r₂ (level e'))) :=
      hp' ▸ hψ' _ hq'
    have hχ : HasMFDerivAt I 𝓘(ℝ, E) χ (ψ (S.strand r (level e)))
        (mfderiv I 𝓘(ℝ, E) χ (ψ (S.strand r (level e)))) :=
      (mdifferentiableAt_extChartAt (by simp)).hasMFDerivAt
    have hA : HasDerivAt (fun s => χ (ψ (S.strand r s)))
        (mfderiv I 𝓘(ℝ, E) χ (ψ (S.strand r (level e))) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
          (S.strand r (level e)) (deriv (S.strand r) (level e)))) (level e) := by
      exact HasFDerivAt.comp_hasDerivAt (l := fun p => χ (ψ p)) (level e)
        (hasMFDerivAt_iff_hasFDerivAt.1 (hχ.comp (S.strand r (level e)) hd.hasMFDerivAt))
        (((hS.strand_contDiff r).differentiable (by simp)) (level e)).hasDerivAt
    have hχ' : HasMFDerivAt I 𝓘(ℝ, E) χ (ψ' (S'.strand r₂ (level e')))
        (mfderiv I 𝓘(ℝ, E) χ (ψ' (S'.strand r₂ (level e')))) := by
      rw [hpt₂]
      exact hχ
    have hB : HasDerivAt (fun s => χ (ψ' (S'.strand r₂ s)))
        (mfderiv I 𝓘(ℝ, E) χ (ψ' (S'.strand r₂ (level e'))) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ'
          (S'.strand r₂ (level e')) (deriv (S'.strand r₂) (level e')))) (level e') := by
      exact HasFDerivAt.comp_hasDerivAt (l := fun p => χ (ψ' p)) (level e')
        (hasMFDerivAt_iff_hasFDerivAt.1 (hχ'.comp (S'.strand r₂ (level e')) hd'.hasMFDerivAt))
        (((hS'.strand_contDiff r₂).differentiable (by simp)) (level e')).hasDerivAt
    have hv : deriv (S'.strand r₂) (level e') ≠ 0 := by
      simpa using (hS'.framing_independent r₂ _ hs').ne_zero 0
    -- the end of the second curve is isolated from the rest of the second ribbons
    have hsub : ∀ W ∈ 𝓝 (level e'), ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
        ∃ x ∈ W, x ∈ Icc (0 : ℝ) 1 ∧ χ (ψ (S.strand r s)) = χ (ψ' (S'.strand r₂ x)) := by
      intro W hW
      obtain ⟨W', hW'W, hW', hW'e⟩ := mem_nhds_iff.1 hW
      let K : Fin S'.graph.ribbons → Set ℝ := fun i =>
        Icc 0 1 \ (if i = r₂ then W' else ∅)
      have hK : IsCompact (⋃ i, ψ' '' (S'.strand i '' K i)) := by
        refine isCompact_iUnion fun i => ?_
        have hKc : IsCompact (S'.strand i '' K i) := by
          refine (isCompact_Icc.diff ?_).image (hS'.strand_contDiff i).continuous
          split
          · exact hW'
          · exact isOpen_empty
        refine hKc.image_of_continuousOn (hcont'.mono ?_)
        rintro _ ⟨s, hs, rfl⟩
        exact strand_mem_shapePoints i hs.1
      have hnot : ψ (S.strand r (level e)) ∉ ⋃ i, ψ' '' (S'.strand i '' K i) := by
        rw [mem_iUnion]
        rintro ⟨i, _, ⟨s, hsK, rfl⟩, h⟩
        obtain ⟨rfl, rfl⟩ := uniq hS' (b := (r₂, e')) hann' hsK.1
          (hinj' (strand_mem_shapePoints r₂ hs') (strand_mem_shapePoints i hsK.1)
            (hpt₂.trans h.symm))
        exact hsK.2 (by simpa using hW'e)
      have hpts : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e), ψ (S.strand r s) ∈ U := by
        have htend : Tendsto (S.strand r) (𝓝[Icc (0 : ℝ) 1] (level e))
            (𝓝[shapePoints S] (S.plaque c (x, level top))) := by
          rw [← hp]
          exact ((hS.strand_contDiff r).continuous.continuousWithinAt).tendsto_nhdsWithin
            fun s hs => strand_mem_shapePoints r hs
        exact htend.eventually (hU _ hq)
      have hfar : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
          ψ (S.strand r s) ∉ ⋃ i, ψ' '' (S'.strand i '' K i) :=
        ((hd.continuousAt.comp ((hS.strand_contDiff r).continuous.continuousAt)).mono_left
          nhdsWithin_le_nhds).eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)
      filter_upwards [hpts, hfar, self_mem_nhdsWithin] with s hsU hsK hsI
      obtain ⟨i, x₁, hx₁, h1, -⟩ := hmem s hsI hsU
      by_cases hi : i = r₂
      · subst hi
        refine ⟨x₁, hW'W ?_, hx₁, by rw [h1]⟩
        by_contra hW₁
        exact hsK (mem_iUnion.2 ⟨i, (mem_image _ _ _).2
          ⟨_, mem_image_of_mem _ (show x₁ ∈ K i from ⟨hx₁, by simpa using hW₁⟩), h1⟩⟩)
      · exact absurd (mem_iUnion.2 ⟨i, (mem_image _ _ _).2
          ⟨_, mem_image_of_mem _ (show x₁ ∈ K i from ⟨hx₁, by simp [hi]⟩), h1⟩⟩) hsK
    have hχinj : Function.Injective (mfderiv I 𝓘(ℝ, E) χ (ψ' (S'.strand r₂ (level e')))) :=
      (isInvertible_mfderiv_extChartAt (by rw [hpt₂]; exact hsrc)).bijective.1
    have hdir := beq_eq_of_subset_curve (d := S.graph.dir r) (d' := S'.graph.dir r₂) hA hB
      (fun h => hv (hi' ((hχinj (h.trans (map_zero _).symm)).trans (map_zero _).symm)))
      (congrArg χ hpt₂.symm) hsub ht (by
        rw [hpt₂]
        refine ((map_smul _ _ _).symm.trans ((congrArg _ (map_smul _ _ _).symm).trans ?_)).trans
          ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _))
        exact congrArg (mfderiv I 𝓘(ℝ, E) χ (ψ (S.strand r (level e)))) hvel)
    change S'.graph.upward (r₂, e') (!top) = S.graph.upward (r, e) (!top)
    simp only [RibbonGraphB.upward, hdir]
  -- the positions of attachment correspond
  obtain ⟨xs, hxs, hxsI, hl⟩ := hS.legs_attached c top
  obtain ⟨ys, hys, hysI, hl'⟩ := hS'.legs_attached c' top
  have hor : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hlev : ∀ q : unitSquare, (ρ q : ℝ × ℝ).2 = level top ↔ (q : ℝ × ℝ).2 = level top := by
    intro q
    cases top
    · exact (hb q).1
    · exact (hb q).2
  obtain ⟨bp, hbp, hbp₂⟩ : ∃ bp : ℝ → unitSquare,
      (∀ y ∈ Icc (0 : ℝ) 1, (bp y : ℝ × ℝ) = (y, level top)) ∧
        ∀ y, (bp y : ℝ × ℝ).2 = level top :=
    ⟨fun y => ⟨(projIcc (0 : ℝ) 1 zero_le_one y, level top), Subtype.prop _, Diagram.level_mem top⟩,
      fun y hy => by simp [projIcc_of_mem, hy], fun _ => rfl⟩
  set f : ℝ → ℝ := fun y => (ρ (bp y) : ℝ × ℝ).1
  have hf : ∀ y, (ρ (bp y) : ℝ × ℝ) = (f y, level top) := fun y =>
    Prod.ext rfl ((hlev _).2 (hbp₂ y))
  have hfpt : ∀ y ∈ Icc (0 : ℝ) 1,
      ψ' (S'.plaque c' (y, level top)) = ψ (S.plaque c (f y, level top)) := fun y hy => by
    rw [← hf, ← hbp _ hy, hρ']
  have hfI : ∀ y, f y ∈ Icc (0 : ℝ) 1 := fun y => (ρ (bp y)).2.1
  have pts : ∀ {y : ℝ}, y ∈ ys → ∃ b ∈ S.graph.legs c top, f y ∈ xs ∧
      S.strand b.1 (level b.2) = S.plaque c (f y, level top) := by
    intro y hy
    obtain ⟨b', -, hb'⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl' hy
    have hyI := Ioo_subset_Icc_self (hysI y hy)
    have hq : (f y, level top) ∈ unitSquare := ⟨hfI y, Diagram.level_mem top⟩
    have hz : (S'.strand b'.1 (level b'.2),
        ((1 : ℝ) * outward (S'.graph.dir b'.1)) • deriv (S'.strand b'.1) (level b'.2),
        (1 : ℝ) • S'.framing b'.1 (level b'.2) + (0 : ℝ) • deriv (S'.strand b'.1) (level b'.2),
        S'.colouring.ribbon b'.1) ∈ (shapeFigure S').1 :=
      ⟨b'.1, level b'.2, Diagram.level_mem _, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨_, ⟨⟨r, s, hs, t, -, β, -, γ, rfl⟩, hsA⟩, h⟩ := hfrom _ (mem_image_of_mem _ hz)
      ⟨⟨(y, level top), hyI, Diagram.level_mem top⟩, congrArg ψ' hb'.1.symm⟩
    have hst : S.strand r s = S.plaque c (f y, level top) := by
      refine hinj hsA (hplaque _ hq) ?_
      rw [← hfpt y hyI]
      exact (congrArg Sigma.fst h).trans (congrArg ψ' hb'.1)
    obtain ⟨e, top₁, hb₁, rfl, htop⟩ := hS.strand_plaque r c s hs _ hq hst
    obtain rfl := Diagram.level_inj htop
    obtain ⟨x, hx, hRx⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl.flip hb₁
    obtain rfl : x = f y := congrArg Prod.fst (hS.plaque_injective c c _
      (Diagram.mem_unitSquare_level (hxsI x hx) top) _ hq (hRx.1.symm.trans hst)).2
    exact ⟨_, hb₁, hx, hst⟩
  have hmono : StrictMonoOn f (Icc 0 1) := by
    intro y hy y' hy' hlt
    refine lt_of_le_of_ne (hm (bp y) (bp y') ((hbp₂ y).trans (hbp₂ y').symm) (by rw [hbp₂]; exact hor) ?_) fun he => hlt.ne ?_
    · rw [hbp _ hy, hbp _ hy']
      exact hlt.le
    · have h := congrArg Subtype.val (ρ.injective (Subtype.ext ((hf y).trans
        ((congrArg (·, level top) he).trans (hf y').symm))))
      rw [hbp _ hy, hbp _ hy'] at h
      exact congrArg Prod.fst h
  have hlist : ys.map f = xs := by
    refine List.SortedLT.eq_of_mem_iff ?_ hxs fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · refine List.Pairwise.sortedLT (List.pairwise_map.2 ?_)
      exact hys.pairwise.imp_of_mem fun ha hb' hab =>
        hmono (Ioo_subset_Icc_self (hysI _ ha)) (Ioo_subset_Icc_self (hysI _ hb')) hab
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, -, h, -⟩ := pts hy
      exact h
    · obtain ⟨b, hbm, hbx⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl hx
      set q : unitSquare := ρ.symm (bp x)
      have hq2 : (q : ℝ × ℝ).2 = level top := (hlev q).1 (by rw [ρ.apply_symm_apply]; exact hbp₂ x)
      have hqp : bp (q : ℝ × ℝ).1 = q :=
        Subtype.ext ((hbp _ q.2.1).trans (Prod.ext rfl hq2.symm))
      have hfq : f (q : ℝ × ℝ).1 = x := by
        simp only [f, hqp, q, ρ.apply_symm_apply]
        rw [hbp _ (Ioo_subset_Icc_self (hxsI x hx))]
      have hz : (S.strand b.1 (level b.2),
          ((1 : ℝ) * outward (S.graph.dir b.1)) • deriv (S.strand b.1) (level b.2),
          (1 : ℝ) • S.framing b.1 (level b.2) + (0 : ℝ) • deriv (S.strand b.1) (level b.2),
          S.colouring.ribbon b.1) ∈ (shapeFigure S).1 :=
        ⟨b.1, level b.2, Diagram.level_mem _, 1, one_pos, 1, one_pos, 0, rfl⟩
      have hqx := Diagram.mem_unitSquare_level (hxsI x hx) top
      have hUx : ψ (S.strand b.1 (level b.2)) ∈ U := by
        rw [hbx.1]
        exact (hU _ hqx).self_of_nhdsWithin (plaque_mem_shapePoints c hqx)
      obtain ⟨_, ⟨r, s, hs, t, -, β, -, γ, rfl⟩, h⟩ :=
        hto _ (mem_image_of_mem _ ⟨hz, hlegs top b hbm _ (Diagram.level_mem _)⟩) hUx
      have hst : S'.strand r s = S'.plaque c' ((q : ℝ × ℝ).1, level top) := by
        refine hinj' (strand_mem_shapePoints r hs)
          (plaque_mem_shapePoints c' ⟨q.2.1, Diagram.level_mem top⟩) ?_
        rw [hfpt _ q.2.1, hfq]
        exact (congrArg Sigma.fst h).trans (congrArg ψ hbx.1)
      obtain ⟨e, top₁, hb₁, rfl, htop⟩ := hS'.strand_plaque r c' s hs
        ((q : ℝ × ℝ).1, level top) ⟨q.2.1, Diagram.level_mem top⟩ hst
      obtain rfl := Diagram.level_inj htop
      obtain ⟨y, hy, hRy⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl'.flip hb₁
      obtain rfl : y = (q : ℝ × ℝ).1 := congrArg Prod.fst (hS'.plaque_injective c' c' (y, level top)
        (Diagram.mem_unitSquare_level (hysI y hy) top) ((q : ℝ × ℝ).1, level top)
        ⟨q.2.1, Diagram.level_mem top⟩ (hRy.1.symm.trans hst)).2
      exact List.mem_map.2 ⟨_, hy, hfq⟩
  subst hlist
  rw [List.forall₂_map_right_iff] at hl
  have : ∀ {l : List (Fin S.graph.ribbons × Bool)} {l' : List (Fin S'.graph.ribbons × Bool)}
      {zs : List ℝ}, List.Forall₂ (fun b x => IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c)
        b.2 top (f x)) l zs →
      List.Forall₂ (fun b x => IsLegAt (S'.strand b.1) (S'.framing b.1) (S'.plaque c') b.2 top x)
        l' zs → (∀ b ∈ l, b ∈ S.graph.legs c top) → (∀ b ∈ l', b ∈ S'.graph.legs c' top) →
      (∀ x ∈ zs, x ∈ ys) → l'.map (signedLeg S' top) = l.map (signedLeg S top) := by
    intro l l' zs h₁
    induction h₁ generalizing l' with
    | nil => rintro ⟨⟩ - - -; rfl
    | @cons b x l zs hbx _ ih =>
      intro h₂ hm₁ hm₂ hI
      obtain ⟨b', m', hb'x, h₃, rfl⟩ := List.forall₂_cons_right_iff.1 h₂
      have hxy := hysI x (hI x List.mem_cons_self)
      have hfx := hxsI (f x) (List.mem_map_of_mem (hI x List.mem_cons_self))
      rw [List.map_cons, List.map_cons, key (hm₁ b List.mem_cons_self)
        (hm₂ b' List.mem_cons_self) hfx hxy hbx.1 hb'x.1 (hfpt x (Ioo_subset_Icc_self hxy)),
        ih h₃ (fun b hb => hm₁ b (List.mem_cons_of_mem _ hb))
          (fun b hb => hm₂ b (List.mem_cons_of_mem _ hb))
          fun x hx => hI x (List.mem_cons_of_mem _ hx)]
  exact this hl hl' (fun _ h => h) (fun _ h => h) fun _ h => h

/-- **Signed colours from the image.** If a coupon of one set of data and one of a second are the
same coupon of the manifold, the ribbons of the first near it are ribbons of the second and the
ribbons of the second on it are ribbons of the first, then along each base the two coupons have
the same colours with the same directions, in the same order. -/
theorem map_signedLeg_eq_of_image (hS : HasLegs S) (hS' : HasLegs S')
    {c : Fin S.graph.coupons} {c' : Fin S'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (S.plaque c))
      (ψ' ∘ unitSquare.domRestrict (S'.plaque c')))
    (hinj : InjOn ψ (shapePoints S)) (hinj' : InjOn ψ' (shapePoints S'))
    (hcont' : ContinuousOn ψ' (shapePoints S'))
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (S.plaque c q))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q)))
    {U : Set M} (hU : ∀ q ∈ unitSquare, ∀ᶠ p in 𝓝[shapePoints S] (S.plaque c q), ψ p ∈ U)
    (hto : ∀ z ∈ (Figure.image I ψ (shapeFigure S)).1, z.1 ∈ U →
      z ∈ (Figure.image I ψ' (shapeFigure S')).1)
    (hfrom : ∀ z ∈ (Figure.image I ψ' (shapeFigure S')).1,
      z.1 ∈ range (ψ' ∘ unitSquare.domRestrict (S'.plaque c')) →
      z ∈ (Figure.image I ψ (shapeFigure S)).1) (top : Bool) :
    (S'.graph.legs c' top).map (signedLeg S' top) = (S.graph.legs c top).map (signedLeg S top) :=
  map_signedLeg_eq_of_image_on hS hS' hsame (fun _ hq => plaque_mem_shapePoints c hq)
    (fun _ b _ _ hs => strand_mem_shapePoints b.1 hs) hinj hinj' hcont' hψ hψ' hU
    (fun _ hz => hto _ (Set.image_mono (sep_subset _ _) hz))
    (fun z hz hr => by
      obtain ⟨w, hw, rfl⟩ := hfrom z hz hr
      obtain ⟨r, s, hs, hw'⟩ := id hw
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      obtain ⟨a, -, b, -, g, rfl⟩ := hw'
      exact strand_mem_shapePoints r hs) top

/-- The objects at a base are determined by its signed colours. -/
theorem map_legColour_eq (S : Shape C) (top : Bool) (l : List (Fin S.graph.ribbons × Bool)) :
    l.map (S.graph.legColour S.colouring.ribbon !top) =
      (l.map (signedLeg S top)).map fun a => if a.2 then a.1 else (a.1ᘁ : C) := by
  rw [List.map_map]
  rfl

/-- **The objects at the bases from the image.** -/
theorem baseColour_eq_of_signedLeg {c : Fin S.graph.coupons} {c' : Fin S'.graph.coupons}
    {top : Bool}
    (h : (S'.graph.legs c' top).map (signedLeg S' top) =
      (S.graph.legs c top).map (signedLeg S top)) :
    S'.graph.baseColour S'.colouring.ribbon c' top =
      S.graph.baseColour S.colouring.ribbon c top := by
  rw [baseColour, baseColour, map_legColour_eq, map_legColour_eq, h]

end StandardForms.SkeinBaseChange

end
