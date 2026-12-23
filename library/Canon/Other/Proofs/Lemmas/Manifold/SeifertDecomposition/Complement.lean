import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# A Seifert decomposition as a filling

The part of the product over the base less the open unit discs of the charts, parametrised by any
map onto that part of the base, is filled by the closed unit tubes about the cores; on the `i`-th
torus the meridian has the slope of `p i` turns round the disc and `q i` along the circle.

## Main results

* `Canon.SeifertDecomposition.continuousOn_trivialisation`;
* `Canon.SeifertDecomposition.isDehnFillingBy_trivialisation`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

/-- The two numbers of a meridian are coprime. -/
theorem isCoprime (i : Fin D.count) : IsCoprime (D.p i : ℤ) (D.q i) :=
  ⟨D.a i, -D.b i, by linarith [D.det_eq_one i]⟩

/-- Over the punctured base the product is continuous. -/
theorem continuousOn_trivialisation :
    ContinuousOn D.trivialisation ((range fun i => D.chart i 0)ᶜ ×ˢ univ) := fun p hp => by
  obtain ⟨c, hc, h0, hO⟩ := exists_isPositiveDiscChart _ p.1
    ((finite_range _).isClosed.isOpen_compl.mem_nhds hp.1)
  have ht := D.isOrientedTube_trivialisation c hc fun i hi => hO hi ⟨i, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = fun x : ℂ × Circle => (c x.1, x.2) := ⟨_, rfl⟩
  have hφo : IsOpenEmbedding φ := hφ ▸ hc.isOpenEmbedding.prodMap IsOpenEmbedding.id
  refine ContinuousAt.continuousWithinAt ?_
  have hp' : φ (0, p.2) = p := by subst hφ; exact Prod.ext h0 rfl
  rw [← hp']
  refine (hφo.continuousAt_iff).1 ?_
  exact (ht.isOpenEmbedding.continuous.comp continuous_swap).continuousAt.congr
    (.of_forall fun x => by subst hφ; rfl)

/-- Off the core a point of the tube in polar coordinates, and every such point of the product. -/
theorem exists_tube_eq (i : Fin D.count) {r : ℝ} (hr : 0 < r) (u ζ : Circle) :
    ∃ z w : Circle, D.tube i (z, r * w) = D.trivialisation (D.chart i (r * (u : ℂ)), ζ) := by
  refine ⟨u ^ (-D.q i) * ζ ^ (D.p i : ℤ), u ^ D.a i * ζ ^ (-D.b i), ?_⟩
  have hd := D.det_eq_one i
  rw [D.tube_eq i _ _ r hr, ← zpow_natCast (u ^ D.a i * _)]
  simp only [mul_zpow, ← zpow_mul, mul_mul_mul_comm _ (ζ ^ (-D.b i * _)), ← zpow_add]
  rw [show D.a i * (D.p i : ℤ) + -D.q i * D.b i = 1 by linarith,
    show -D.b i * (D.p i : ℤ) + (D.p i : ℤ) * D.b i = 0 by ring,
    show D.a i * D.q i + -D.q i * D.a i = 0 by ring,
    show -D.b i * D.q i + (D.p i : ℤ) * D.a i = 1 by linarith]
  simp

/-- A point of a tube off its core, in polar coordinates. -/
private theorem exists_polar {x : ℂ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : Circle), 0 < r ∧ x = r * u :=
  ⟨‖x‖, Circle.exp x.arg, norm_pos_iff.2 hx,
    by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

private theorem polar_mem_range (i : Fin D.count) {r : ℝ} (hr : 0 < r) (u : Circle) :
    D.chart i (r * (u : ℂ)) ∈ (range fun j => D.chart j 0)ᶜ := by
  rintro ⟨j, hj⟩
  rcases eq_or_ne j i with rfl | h
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
      ((D.isPositiveDiscChart j).injective hj).symm
  · exact disjoint_left.1 (D.disjoint_chart h) ⟨0, hj⟩ ⟨_, rfl⟩

variable {B : Type*} [TopologicalSpace B] {Kb : Set B}
  {E : B → (StandardCollar.surface D.genus).carrier} {b : Fin D.count → Circle → B}

/-- The product over the base less the open unit discs, parametrised from `Kb`, is filled by the
closed unit tubes; the meridian of the `i`-th has slope `p i / q i`. -/
theorem isDehnFillingBy_trivialisation [T2Space M.carrier] (hK : IsCompact Kb)
    (hE : ContinuousOn E Kb) (himage : E '' Kb = (⋃ i, D.chart i '' ball 0 1)ᶜ)
    (hb : ∀ i w, b i w ∈ Kb) (hbE : ∀ i w, E (b i w) = D.chart i w)
    (hbc : ∀ i, Continuous (b i)) :
    IsDehnFillingBy
      (fun i (t : Torus) => (⟨D.trivialisation (E (b i t.2), t.1),
          mem_image_of_mem (fun x : B × Circle => D.trivialisation (E x.1, x.2))
            (show (b i t.2, t.1) ∈ Kb ×ˢ univ from ⟨hb i t.2, mem_univ _⟩)⟩ :
        (fun x : B × Circle => D.trivialisation (E x.1, x.2)) '' (Kb ×ˢ univ)))
      (fun i => Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)) Subtype.val
      fun i x => D.tube i (x.1, (x.2 : ℂ)) := by
  set g : B × Circle → M.carrier := fun x => D.trivialisation (E x.1, x.2)
  have hmem : ∀ {x}, x ∈ Kb → E x ∈ (range fun j => D.chart j 0)ᶜ := by
    intro x hx ⟨j, hj⟩
    exact (himage ▸ mem_image_of_mem E hx : E x ∈ (⋃ i, D.chart i '' ball 0 1)ᶜ)
      (mem_iUnion.2 ⟨j, 0, mem_ball_self one_pos, hj⟩)
  have hgc : ContinuousOn g (Kb ×ˢ univ) :=
    D.continuousOn_trivialisation.comp
      ((hE.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk continuous_snd.continuousOn)
      fun x hx => ⟨hmem hx.1, mem_univ _⟩
  have hcl : IsClosed (g '' (Kb ×ˢ univ)) :=
    ((hK.prod isCompact_univ).image_of_continuousOn hgc).isClosed
  -- a point of a tube over the punctured part lies on the boundary
  have hmeet : ∀ (i : Fin D.count) (p : SolidTorus) (x : B × Circle), x ∈ Kb ×ˢ univ →
      g x = D.tube i (p.1, (p.2 : ℂ)) → ∃ t : Torus, p = SolidTorus.boundaryMap t ∧
        E x.1 = D.chart i ((t.2 ^ D.p i * t.1 ^ D.b i : Circle) : ℂ) ∧
        x.2 = t.2 ^ D.q i * t.1 ^ D.a i := by
    intro i p x hx e
    rcases eq_or_ne (p.2 : ℂ) 0 with h0 | h0
    · exact absurd ⟨_, ⟨hmem hx.1, mem_univ _⟩, by rw [h0] at e; exact e⟩ (D.core_notMem i p.1)
    obtain ⟨r, w, hr, hw⟩ := exists_polar h0
    rw [hw, D.tube_eq i _ _ r hr] at e
    have he := D.injOn ⟨hmem hx.1, mem_univ _⟩ ⟨polar_mem_range D i hr _, mem_univ _⟩ e
    simp only [Prod.mk.injEq] at he
    have hr1 : r = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
      · simpa [hw, abs_of_pos hr, Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2
      · exact (himage ▸ mem_image_of_mem E hx.1 : E x.1 ∈ (⋃ i, D.chart i '' ball 0 1)ᶜ)
          (mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2
            (by simpa [abs_of_pos hr, Circle.norm_coe] using hlt), he.1.symm⟩)
    subst hr1
    refine ⟨(p.1, w), Prod.ext rfl (Subtype.ext (by simpa [SolidTorus.boundaryMap] using hw)), ?_,
      he.2⟩
    simpa using he.1
  have hbd : ∀ (i : Fin D.count) (t : Torus),
      D.tube i ((SolidTorus.boundaryMap t).1, ((SolidTorus.boundaryMap t).2 : ℂ)) =
        g (b i (t.2 ^ D.p i * t.1 ^ D.b i), t.2 ^ D.q i * t.1 ^ D.a i) := fun i t => by
    have := D.tube_eq i t.1 t.2 1 one_pos
    simpa [SolidTorus.boundaryMap, g, hbE] using this
  have hbd' : ∀ (i : Fin D.count) (t : Torus), ∃ s : Torus,
      D.tube i ((SolidTorus.boundaryMap s).1, ((SolidTorus.boundaryMap s).2 : ℂ)) =
        g (b i t.2, t.1) := fun i t => by
    obtain ⟨z, w, h⟩ := D.exists_tube_eq i one_pos t.2 t.1
    exact ⟨(z, w), by simpa [SolidTorus.boundaryMap, g, hbE] using h⟩
  have hinj : ∀ i, Function.Injective fun t : Torus => g (b i t.2, t.1) := fun i t t' e => by
    have he := D.injOn ⟨hmem (hb i _), mem_univ _⟩ ⟨hmem (hb i _), mem_univ _⟩ e
    simp only [Prod.mk.injEq, hbE] at he
    exact Prod.ext he.2 (Circle.ext ((D.isPositiveDiscChart i).injective he.1))
  have : CompactSpace (g '' (Kb ×ˢ univ)) := isCompact_iff_compactSpace.1
    ((hK.prod isCompact_univ).image_of_continuousOn hgc)
  refine
    { isEmbedding := fun i => (Continuous.isClosedEmbedding ?_ fun t t' e =>
        hinj i (congrArg Subtype.val e)).isEmbedding
      isClosedEmbedding := hcl.isClosedEmbedding_subtypeVal
      isClosedEmbedding_solidTorus := fun i => Continuous.isClosedEmbedding
        ((D.isOrientedTube i).isOpenEmbedding.continuous.comp (by fun_prop)) fun p p' e => by
          have := (D.isOrientedTube i).isOpenEmbedding.injective e
          simp only [Prod.mk.injEq] at this
          exact Prod.ext this.1 (Subtype.ext this.2)
      disjoint := ?_
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }
  · exact (hgc.comp_continuous ((hbc i |>.comp continuous_snd).prodMk continuous_fst)
      fun t => ⟨hb i _, mem_univ _⟩).subtype_mk _
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    rcases eq_or_ne (p.2 : ℂ) 0 with h | h <;> rcases eq_or_ne (p'.2 : ℂ) 0 with h' | h'
    · simp only [h, h'] at e
      exact disjoint_left.1 (D.disjoint_core hij) ⟨p.1, rfl⟩ ⟨p'.1, e⟩
    · obtain ⟨r, w, hr, hw⟩ := exists_polar h'
      simp only [h, hw, D.tube_eq j _ _ r hr] at e
      exact D.core_notMem i p.1 ⟨_, ⟨polar_mem_range D j hr _, mem_univ _⟩, e⟩
    · obtain ⟨r, w, hr, hw⟩ := exists_polar h
      simp only [h', hw, D.tube_eq i _ _ r hr] at e
      exact D.core_notMem j p'.1 ⟨_, ⟨polar_mem_range D i hr _, mem_univ _⟩, e.symm⟩
    · obtain ⟨r, w, hr, hw⟩ := exists_polar h
      obtain ⟨r', w', hr', hw'⟩ := exists_polar h'
      simp only [hw, hw', D.tube_eq i _ _ r hr, D.tube_eq j _ _ r' hr'] at e
      have := D.injOn ⟨polar_mem_range D j hr' _, mem_univ _⟩
        ⟨polar_mem_range D i hr _, mem_univ _⟩ e
      exact disjoint_left.1 (D.disjoint_chart hij) ⟨_, rfl⟩
        ⟨_, congrArg Prod.fst this⟩
  · refine eq_univ_of_forall fun x => ?_
    rw [Subtype.range_coe]
    rcases (D.cover ▸ mem_univ x : x ∈ _ ∪ ⋃ i, _) with ⟨⟨s, ζ⟩, ⟨hs, -⟩, rfl⟩ | hx
    · by_cases hball : s ∈ ⋃ i, D.chart i '' ball 0 1
      · obtain ⟨i, x₀, hx₀, rfl⟩ := mem_iUnion.1 hball
        obtain ⟨r, u, hr, rfl⟩ := exists_polar (fun h : x₀ = 0 => hs ⟨i, by rw [h]⟩)
        obtain ⟨z, w, h⟩ := D.exists_tube_eq i hr u ζ
        exact .inr (mem_iUnion.2 ⟨i, (z, ⟨r * w, mem_closedBall_zero_iff.2 (by
          have := (mem_ball_zero_iff.1 hx₀).le
          simpa [abs_of_pos hr, Circle.norm_coe] using this)⟩), h⟩)
      · obtain ⟨y, hy, rfl⟩ := himage.symm ▸ (show s ∈ (⋃ i, D.chart i '' ball 0 1)ᶜ from hball)
        exact .inl ⟨(y, ζ), ⟨hy, mem_univ _⟩, rfl⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨i, SolidTorus.core z, rfl⟩)
  · rw [Subtype.range_coe]
    ext x
    constructor
    · rintro ⟨⟨y, hy, e⟩, p, rfl⟩
      obtain ⟨t, ht, -, -⟩ := hmeet i p y hy e
      exact ⟨p, ⟨t, ht.symm⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨hb i _, mem_univ _⟩, (hbd i t).symm⟩, _, rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hbd' i t
      exact ⟨_, ⟨s, rfl⟩, hs⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t.2 ^ D.q i * t.1 ^ D.a i, t.2 ^ D.p i * t.1 ^ D.b i), rfl⟩, (hbd i t).symm⟩
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext t
    simp only [mem_preimage, mem_image, Function.comp_apply, mem_range]
    constructor
    · rintro ⟨s, hs, e⟩
      rw [hbd i s] at e
      have := hinj i (a₁ := (s.2 ^ D.q i * s.1 ^ D.a i, s.2 ^ D.p i * s.1 ^ D.b i)) e
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hs
      exact ⟨s.2, by rw [← this]; simp [torusCurve, hs]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(1, u), rfl, by rw [hbd i (1, u)]; simp [torusCurve, g]⟩

end Canon.SeifertDecomposition

end
