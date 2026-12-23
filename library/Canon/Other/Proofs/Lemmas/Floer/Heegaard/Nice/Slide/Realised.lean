import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.MorseMoves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.CapMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.CapTwist
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Twist
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchMove
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm

/-!
# Band slides realised on a flow which carries a knot

Circles and points read off from a flow which carries a knot stay so after a band slide of the
second family at a site free of the two points: the flow is twisted at an ascending branch of the
saddle over whose core the circle is slid.

## Main results

* `Canon.Floer.Heegaard.IsReadFromKnotFlow.slide`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology Real

namespace Canon.Floer.Heegaard

open CurveSystem HeegaardFlow.MiddleSurface Slide

/-- Let `G` read the feet of the small points of a punctured plane in the coordinates `Q ∘ j`, and
let `T` be the map `P`, fixed outside a small disc, in these coordinates. Replacing the preimage of
`P '' L` over the feet by its preimage under `T` gives the preimage of `L`. -/
theorem preimage_push_eq {X Y E F : Type*} [Zero E] [NormedAddCommGroup F] {G : X → Y}
    (hG : Injective G) {foot : E → X} {j : E → F} {i : F → E} {Q : F → Y} {P : F → F} {T : E → E}
    {Dom L : Set F} {ρ b : ℝ} (hρb : ρ ≤ b) (hfoot : InjOn foot {0}ᶜ)
    (hij : ∀ w, i (j w) = w) (hji : ∀ v ∈ ball 0 b, j (i v) = v) (hj0 : j 0 = 0)
    (hkey : ∀ w, w ≠ 0 → ‖j w‖ < ρ → G (foot w) = Q (j w))
    (hQ : InjOn Q Dom) (hDom : ∀ v, v ≠ 0 → ‖v‖ < ρ → v ∈ Dom)
    (hL : L ⊆ Dom) (hPL : P '' L ⊆ Dom) (h0 : (0 : F) ∉ Dom)
    (hP : Injective P) (hfix : ∀ v, ρ ≤ ‖v‖ → P v = v) (hball : ∀ v, ‖v‖ < ρ → ‖P v‖ < ρ)
    (hT : ∀ w, j (T w) = P (j w)) :
    ((G ⁻¹' (Q '' (P '' L))) \ foot '' {0}ᶜ) ∪
        foot '' {w | w ≠ 0 ∧ T w ≠ 0 ∧ foot (T w) ∈ G ⁻¹' (Q '' (P '' L))} =
      G ⁻¹' (Q '' L) := by
  have jne : ∀ {w}, w ≠ 0 → j w ≠ 0 := fun {w} hw h =>
    hw (by rw [← hij w, h, ← hj0, hij])
  -- points which are not small
  have far : ∀ p, (∀ w, w ≠ 0 → p = foot w → ρ ≤ ‖j w‖) →
      (G p ∈ Q '' (P '' L) ↔ G p ∈ Q '' L) := fun p hp => by
    have big : ∀ {v}, v ∈ Dom → Q v = G p → ρ ≤ ‖v‖ := fun {v} hv e => by
      by_contra! hlt
      have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
      have hvb : v ∈ ball (0 : F) b := mem_ball_zero_iff.2 (hlt.trans_le hρb)
      have hne : i v ≠ 0 := fun h => hv0 (by rw [← hji v hvb, h, hj0])
      have he : G (foot (i v)) = G p := by
        rw [hkey _ hne (by rwa [hji v hvb]), hji v hvb, e]
      have := hp _ hne (hG he).symm
      rw [hji v hvb] at this
      exact this.not_gt hlt
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, e⟩
      have h1 := hfix _ (big (hPL (mem_image_of_mem P hy)) e)
      exact ⟨y, hy, by rw [← e, hP h1]⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨y, ⟨y, hy, hfix _ (big (hL hy) e)⟩, e⟩
  have small : ∀ w, w ≠ 0 →
      (T w ≠ 0 ∧ G (foot (T w)) ∈ Q '' (P '' L) ↔ G (foot w) ∈ Q '' L) := fun w hw => by
    rcases lt_or_ge ‖j w‖ ρ with hlt | hge
    · have hjw := hDom _ (jne hw) hlt
      have hlt' : ‖j (T w)‖ < ρ := (hT w).symm ▸ hball _ hlt
      constructor
      · rintro ⟨hne, v, ⟨y, hy, rfl⟩, e⟩
        rw [hkey _ hne hlt'] at e
        have h1 := hQ (hPL (mem_image_of_mem P hy)) (hDom _ (jne hne) hlt') e
        rw [hT] at h1
        exact ⟨y, hy, by rw [hkey w hw hlt, hP h1]⟩
      · rintro ⟨y, hy, e⟩
        rw [hkey w hw hlt] at e
        obtain rfl := hQ (hL hy) hjw e
        have hne : T w ≠ 0 := fun h =>
          h0 (hPL ⟨_, hy, by rw [← hT, h, hj0]⟩)
        exact ⟨hne, P (j w), ⟨_, hy, rfl⟩, by rw [hkey _ hne hlt', hT]⟩
    · have e : T w = w := by rw [← hij (T w), hT, hfix _ hge, hij]
      rw [e]
      exact (and_iff_right hw).trans (far _ fun w' hw' he => by rwa [← hfoot hw hw' he])
  ext p
  by_cases hp : p ∈ foot '' {0}ᶜ
  · obtain ⟨w, hw, rfl⟩ := hp
    refine ⟨?_, fun h => Or.inr ⟨w, ⟨hw, (small w hw).2 h⟩, rfl⟩⟩
    rintro (h | ⟨w', ⟨hw', h⟩, e⟩)
    · exact absurd ⟨w, hw, rfl⟩ h.2
    · rw [← hfoot hw' hw e]
      exact (small w' hw').1 h
  · have hfar := far p fun w hw e => absurd ⟨w, hw, e.symm⟩ hp
    refine ⟨?_, fun h => Or.inl ⟨hfar.2 h, hp⟩⟩
    rintro (h | ⟨w, ⟨hw, -⟩, e⟩)
    · exact hfar.1 h.1
    · exact absurd ⟨w, hw, e⟩ hp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {n k : ℕ} {o : ManifoldOrientation (𝓡 2) S}
  {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {a : Fin n → Set S} {w z : S}

/-- Circles read off from a flow are closed. -/
theorem IsReadFromKnotFlow.isClosed_beta {b : Fin n → Set S}
    (h : IsReadFromKnotFlow o M K a b w z) (i : Fin n) : IsClosed (b i) := by
  obtain ⟨H, m, e, p, q, -, -, -, hb, -, -⟩ := h
  obtain ⟨B⟩ := m.reverse.nonempty_saddleBands
  have hqm : (q i).1 ∈ H.reverse.zeros 1 :=
    (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)).symm.subset (q i).2
  rw [hb, ← B.range_core ⟨(q i).1, hqm⟩]
  exact ((B.core ⟨(q i).1, hqm⟩).isCompact_range.image e.continuous).isClosed

/-- A band slide at a site free of the two points is realised by a change of the flow: the slid
circle takes the place of the circle which is slid. -/
theorem IsReadFromKnotFlow.slide {c : CurveSystem S n k}
    (h : IsReadFromKnotFlow o M K a c.beta w z) (hd : Pairwise (Disjoint on c.beta))
    (site : c.SlideSite o) (hw : w ∈ range c.base) (hz : z ∈ range c.base) :
    IsReadFromKnotFlow o M K a site.slidSystem.beta w z := by
  classical
  have hclosed := h.isClosed_beta
  obtain ⟨H, m, e, p, q, hK, ho, ha, hb, hwe, hze⟩ := h
  obtain ⟨lw, hlw⟩ := hw
  obtain ⟨lz, hlz⟩ := hz
  -- the region in which everything happens
  set V : Set S := (⋃ l ∈ ({site.src, site.over}ᶜ : Set (Fin n)), c.beta l)ᶜ ∩ {w, z}ᶜ
  have hVo : IsOpen V :=
    ((Set.toFinite _).isClosed_biUnion fun l _ => hclosed l).isOpen_compl.inter
      ((toFinite _).isClosed.isOpen_compl)
  have hVbeta : ∀ {l}, l ≠ site.src → l ≠ site.over → ∀ x ∈ c.beta l, x ∉ V :=
    fun {l} hs ho' x hx hV => hV.1 (mem_biUnion (x := l) (by simp [hs, ho']) hx)
  have hwV : w ∉ V := fun hV => hV.2 (Or.inl rfl)
  have hzV : z ∉ V := fun hV => hV.2 (Or.inr rfl)
  have hbelowV : site.belowOver ⊆ V := fun x hx => ⟨fun hx' => by
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hl
      exact Set.disjoint_left.1 (site.disjoint_belowOver_beta hd hl.1) hxl hx, by
      rintro (rfl | rfl)
      exacts [site.base_notMem_belowOver lw (hlw ▸ hx), site.base_notMem_belowOver lz (hlz ▸ hx)]⟩
  have hoverV : c.beta site.over ⊆ V \ c.beta site.src := fun x hx => by
    have hxd : ∀ {l}, l ≠ site.over → x ∉ c.beta l := fun {l} hl hxl =>
      Set.disjoint_left.1 (hd hl) hxl hx
    refine ⟨⟨fun hx' => ?_, ?_⟩, hxd site.src_ne_over⟩
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hl
      exact hxd hl.2 hxl
    · rw [← site.range_over] at hx
      obtain ⟨x, rfl⟩ := hx
      have hmem : ((x, 3) : ℝ × ℝ) ∈ bridgeDomain site.width :=
        Or.inr (Or.inl (show (2 : ℝ) < 3 by norm_num))
      rintro (h' | h')
      exacts [site.base_notMem lw ⟨_, hmem, h'.trans hlw.symm⟩,
        site.base_notMem lz ⟨_, hmem, h'.trans hlz.symm⟩]
  -- the band of the branch and the band of the site
  obtain ⟨β, hβ, hβcore, hβV, hdiscs⟩ := m.exists_branchDiscs (q site.over).2
    ((hVo.sdiff (hclosed site.src)).preimage e.continuous) fun y hy =>
      hoverV ((hb site.over).symm ▸ mem_image_of_mem e hy)
  set E₁ : ℝ × ℝ → S := fun v => site.levelBand 3 (v.1, Real.tan (1 * openScale v.2))
  have hE₁ : IsAnnularBand (𝓡 2) E₁ :=
    (site.isOrientedBand_levelBand (c := 3) (Or.inr (by norm_num))).1.comp_tan_openScale one_pos
      (by linarith [Real.pi_gt_three])
  have hE₁val : ∀ x s, E₁ (x, s) = site.map (x, 3 + openScale s / π) := fun x s => by
    have hlt := abs_lt.1 (abs_openScale_lt s)
    simp only [E₁, CurveSystem.SlideSite.levelBand, squeezeLine, one_mul]
    rw [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    congr 2
    ring
  have hE₁core : ∀ x, E₁ (x, 0) = site.map (x, 3) := fun x => by
    rw [hE₁val]
    simp [openScale]
  have hcore₁ : range (fun x => E₁ (x, 0)) = c.beta site.over := by
    simp only [hE₁core]
    exact site.range_over
  obtain ⟨σ', τ, hσ', hτ, g, hg, ε, hε, hlin⟩ :=
    (hβ.diffeomorph_comp e).exists_isIsotopicToIdIn_linear hE₁ (by
      rw [hcore₁, hb, ← hβcore, ← range_comp]
      rfl) (hVo.sdiff (hclosed site.src)) fun x => hoverV (hcore₁ ▸ mem_range_self x)
  obtain ⟨D, hD, hDside⟩ := hdiscs (-τ) (by rcases hτ with rfl | rfl <;> simp)
  obtain ⟨j, i, hj, hi, hj0, hi0, hjb, hij, hji, hjpol⟩ := exists_capScale hσ'
  -- the sizes
  obtain ⟨δ, hδ, hδi⟩ := Metric.continuousAt_iff.1
    (hi.continuousOn.continuousAt (ball_mem_nhds 0 (inv_pos.2 Real.pi_pos))) ε hε
  set η := min (1 / 16) (δ / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := (min_le_left _ _).trans (by norm_num)
  have hηπ : 3 * η < π⁻¹ := by
    have h1 : 1 / 4 ≤ π⁻¹ := by
      rw [one_div]; exact inv_anti₀ Real.pi_pos Real.pi_le_four
    linarith [show η ≤ 1 / 16 from min_le_left _ _]
  obtain ⟨d, hp⟩ := exists_isPushParameter site.width_pos site.width_le hη0 hη8
  have hjsmall : ∀ {v}, ‖j v‖ < 3 * η → ‖v‖ < ε := fun {v} hv => by
    have := hδi (x := j v) (by
      rw [dist_zero_right]
      linarith [show η ≤ δ / 4 from min_le_right _ _])
    rwa [hij, hi0, dist_zero_right] at this
  -- the disc read in the site
  have hread : ∀ v, v ≠ 0 → ‖v‖ < ε → g (e (D.foot v)) = site.capMap (j v) ∧
      g (e (D.foot v)) = E₁ (σ' * ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π)),
        -‖v‖) := by
    intro v hv0 hv
    have hn := norm_pos_iff.2 hv0
    set x := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π)
    have hlin' : g (e (D.foot v)) = E₁ (σ' * x, -‖v‖) := by
      conv_lhs => rw [← turnPolar_arg v, hD _ _ hn]
      refine (hlin (x, -τ * ‖v‖) ?_).trans ?_
      · rcases hτ with rfl | rfl <;> simpa using hv
      · rcases hτ with rfl | rfl <;> simp
    refine ⟨?_, hlin'⟩
    rw [hlin', hE₁val]
    conv_rhs => rw [← turnPolar_arg v, hjpol _ _ hn, site.capMap_turnPolar
      (p := (σ' * x, openScale ‖v‖ / π)) (div_pos (div_pos hn (by positivity)) Real.pi_pos)]
    congr 2
    simp [openScale, neg_div]
    ring
  -- the change of coordinates
  obtain ⟨f₁, hf₁, hf₁img⟩ := site.exists_isotopy_to_pushed hp
  obtain ⟨f₂, hf₂, hf₂img⟩ := site.exists_isotopy_to_slidCircle hp.cap
  have hgV : IsIsotopicToIdIn (𝓡 2) V g := hg.mono sdiff_subset
  have hfV : IsIsotopicToIdIn (𝓡 2) V (f₁ ∘ g) := (hf₁.mono hbelowV).comp hgV
  obtain ⟨φ₁, hφ₁⟩ := hf₁.exists_diffeomorph
  obtain ⟨ψ, hψ⟩ := hg.exists_diffeomorph
  set A : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier :=
    (e.trans ((ψ.trans φ₁.symm).trans ψ.symm)).trans e.symm
  have hAe : ∀ y, f₁ (g (e (A y))) = g (e y) := fun y => by
    simp [A, ← hφ₁, ← hψ]
  obtain ⟨Φ₁, -, -, -, hΦ₁, Ks, hKs, hKsU, hKsfix⟩ := hf₁
  have hf₁K : ∀ x ∉ Ks, f₁ x = x := fun x hx => by rw [← hΦ₁]; exact hKsfix 1 x hx
  have hover_below : ∀ x ∈ c.beta site.over, x ∉ Ks := fun x hx hx' =>
    Set.disjoint_left.1 (site.disjoint_belowOver_beta hd site.src_ne_over.symm) hx (hKsU hx')
  have hA : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → A (D.foot v) = D.foot v := by
    obtain ⟨r₀, hr₀, hstrip⟩ := hE₁.exists_pos_forall_strip_mem hKs.isClosed.isOpen_compl
      fun x => hover_below _ (hcore₁ ▸ mem_range_self x)
    filter_upwards [ball_mem_nhds 0 (lt_min hr₀ hε)] with v hv hv0
    rw [mem_ball_zero_iff, lt_min_iff] at hv
    obtain ⟨-, h2⟩ := hread v hv0 hv.2
    refine e.injective (ψ.injective (φ₁.injective ?_))
    change φ₁ (ψ (e (A (D.foot v)))) = φ₁ (ψ (e (D.foot v)))
    rw [hφ₁, hψ, hAe]
    refine (hf₁K _ ?_).symm
    rw [h2]
    exact hstrip _ _ (by rw [abs_neg, abs_norm]; exact hv.1.le)
  set D' := D.move A hA
  set G : m.surface.carrier → S := fun y => f₁ (g (e y))
  have hG : Injective G := hfV.bijective.1.comp e.injective
  have hkey : ∀ v, v ≠ 0 → ‖j v‖ < 3 * η → G (D'.foot v) = site.capMap (j v) := fun v hv0 hv => by
    rw [D.foot_move A hA hv0]
    exact (hAe _).trans (hread v hv0 (hjsmall hv)).1
  have hside : ∀ y ∈ D'.side, e y ∈ V ∧ e y ∉ c.beta site.over := by
    intro y hy
    rw [D.side_move A hA] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨⟨x, s⟩, hs, rfl⟩ := hDside.le hy₀
    have hV₀ : g (e (β (x, s))) ∈ V := hgV.mapsTo (hβV (mem_range_self (x, s))).1
    refine ⟨?_, fun hover => ?_⟩
    · by_contra hn
      rw [← hAe] at hV₀
      exact hn (by rwa [show f₁ (g (e _)) = _ from hfV.apply_of_notMem hn] at hV₀)
    · obtain ⟨y₁, hy₁, he₁⟩ := (hb site.over).le hover
      obtain ⟨x₁, rfl⟩ := hβcore.symm.le hy₁
      have h1 := hlin (x₁, 0) (by simpa using hε)
      rw [comp_apply, mul_zero, hE₁core] at h1
      have h2 := congrArg (fun v => f₁ (g v)) he₁
      simp only [hAe] at h2
      have h3 : site.map (σ' * x₁, 3) ∈ c.beta site.over := site.map_mem_beta_over
      rw [h1, hf₁K _ (hover_below _ h3), ← h1] at h2
      obtain ⟨hs0, -⟩ := hβ.injective_mod _ _ (e.injective (hg.bijective.1 h2))
      simp only at hs0
      rw [← hs0] at hs
      exact lt_irrefl (0 : ℝ) (by simp at hs)
  -- the upper cores in these coordinates
  obtain ⟨Φ, hΦ, hΦ', hΦ0, ⟨C, hC, hfix⟩, hΦj⟩ := hp.exists_capTwist hj hi hjb hij hji hηπ
  set L := range (capLoop site.width d)
  set P := pushPoint d η
  have hPL : P '' L ⊆ capDomain site.width := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [show P (capLoop site.width d s) = capFamily site.width d η 0 s from
      (hp.capFamily_zero s).symm]
    exact hp.capFamily_mem_capDomain ⟨le_rfl, zero_le_one⟩ s
  have hL : L ⊆ capDomain site.width := by
    rintro _ ⟨s, rfl⟩
    rcases le_or_gt (site.width / 4) (Real.sin s) with hs | hs
    · exact mem_capDomain_of_lt_one (capLoop_ne_zero site.width_pos site.width_le hp.cap s)
        ((hp.norm_capLoop_le hs).trans_lt (by linarith [site.width_le]))
    rcases le_or_gt (Real.sin s) (-(site.width / 4)) with hs' | hs'
    · refine mem_capDomain_of_two_lt ?_
      rw [norm_capLoop site.width_pos site.width_le hp.cap,
        capRadius_eq_three site.width_pos hs']
      norm_num
    · obtain ⟨h0, h1⟩ := hp.capLoop_cone (abs_lt.2 ⟨hs', hs⟩)
      exact mem_capDomain_of_cone site.width_pos h0 h1
  have hsrc : m.reverse.comingFrom (q site.src).1 = G ⁻¹' (site.capMap '' (P '' L)) := by
    have hgsrc : ∀ x ∈ c.beta site.src, g x = x := fun x hx =>
      hg.apply_of_notMem fun hx' => hx'.2 hx
    have e1 : f₁ '' c.beta site.src = (f₁ ∘ g) '' c.beta site.src :=
      image_congr fun x hx => (congrArg f₁ (hgsrc x hx)).symm
    rw [← hf₁img, e1, show G = (f₁ ∘ g) ∘ e from rfl, preimage_comp,
      preimage_image_eq _ hfV.bijective.1, hb site.src]
    exact (preimage_image_eq _ e.injective).symm
  have hother : ∀ l, l ≠ site.src → ∀ y ∈ D'.side, y ∉ m.reverse.comingFrom (q l).1 :=
    fun l hl y hy hy' => by
      have hm : e y ∈ c.beta l := (hb l).symm.le (mem_image_of_mem e hy')
      by_cases ho' : l = site.over
      · exact (hside y hy).2 (ho' ▸ hm)
      · exact hVbeta hl ho' _ hm (hside y hy).1
  have hcentre : ∀ l ∈ H.zeros 2, (Φ 1).symm 0 ≠ 0 →
      D'.foot ((Φ 1).symm 0) ∉ m.reverse.comingFrom l := fun l hl hne hm => by
    obtain ⟨l', hl'⟩ := q.surjective ⟨l, hl⟩
    obtain rfl : (q l').1 = l := congrArg Subtype.val hl'
    by_cases hs : l' = site.src
    · subst hs
      rw [hsrc] at hm
      have hP0 : j ((Φ 1).symm 0) = P 0 := by rw [hΦj, hj0]
      have hlt : ‖j ((Φ 1).symm 0)‖ < 3 * η :=
        hP0.symm ▸ hp.norm_pushPoint_lt (by simp [hη0])
      obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hm
      rw [hkey _ hne hlt, hP0] at he
      have hjne : j ((Φ 1).symm 0) ≠ 0 := fun h' => hne (by rw [← hij ((Φ 1).symm 0), h', hi0])
      have hdom : j ((Φ 1).symm 0) ∈ capDomain site.width :=
        mem_capDomain_of_lt_one hjne (hlt.trans_le (by linarith))
      rw [hP0] at hdom
      exact (hL hv).1 (hp.injective (site.injOn_capMap (hPL (mem_image_of_mem P hv)) hdom he))
    · exact hother l' hs _ ⟨_, hne, rfl⟩ hm
  have hu : m.upperFoot K ∉ D'.side := fun hy => hwV (hwe ▸ (hside _ hy).1)
  have hl : m.lowerFoot K ∉ D'.side := fun hy => hzV (hze ▸ (hside _ hy).1)
  obtain ⟨hfu, hfl⟩ := D'.upperFoot_lowerFoot_twistSurface hΦ hΦ' hΦ0 hC hfix hcentre hK hu hl
  -- after the twist
  have hstep : IsReadFromKnotFlow o M K a
      (update c.beta site.src (e '' (G ⁻¹' (site.capMap '' L)))) w z := by
    refine ⟨_, D'.twistSurface hΦ hΦ' hΦ0 hC hfix hcentre, e,
      p.trans (Equiv.subtypeEquivRight fun x => by rw [D'.twistFlow_zeros]),
      q.trans (Equiv.subtypeEquivRight fun x => by rw [D'.twistFlow_zeros]),
      D'.carriesKnot_twistFlow hΦ hΦ' hΦ0 hC hfix hcentre hK hu hl, ho, fun l => ?_, fun l => ?_,
      hwe.trans (congrArg e hfu.symm), hze.trans (congrArg e hfl.symm)⟩
    · rw [ha l]
      exact congrArg (image e) (D'.comingFrom_twistSurface hΦ hΦ' hΦ0 hC hfix hcentre (p l).1).symm
    · show _ = e '' (D'.twistSurface hΦ hΦ' hΦ0 hC hfix hcentre).reverse.comingFrom (q l).1
      erw [D'.comingFrom_reverse_twistSurface hΦ hΦ' hΦ0 hC hfix hcentre (q l).2]
      by_cases hs : l = site.src
      · subst hs
        rw [update_self, hsrc]
        exact congrArg (image e) (preimage_push_eq hG hηπ.le D'.injOn_foot hij hji hj0 hkey
          site.injOn_capMap (fun v hv0 hv => mem_capDomain_of_lt_one hv0 (by linarith)) hL hPL
          (fun h0 => h0.1 rfl) hp.injective (fun v hv => pushPoint_eq_self hη0 hv)
          (fun v hv => hp.norm_pushPoint_lt hv) hΦj).symm
      · rw [update_of_ne hs, hb l]
        refine congrArg (image e) (Subset.antisymm (fun y hy => Or.inl ⟨hy, fun hy' =>
          hother l hs y hy' hy⟩) ?_)
        rintro y (⟨hy, -⟩ | ⟨v, ⟨-, hv0, hv⟩, -⟩)
        · exact hy
        · exact absurd hv (hother l hs _ ⟨_, hv0, rfl⟩)
  -- back to the site
  have hover : (fun x => f₁ (g x)) '' c.beta site.over = c.beta site.over := by
    conv_lhs => rw [hb site.over, ← hβcore, image_image, ← range_comp]
    rw [← hcore₁]
    have hg0 : ∀ x, f₁ (g (e (β (x, 0)))) = E₁ (σ' * x, 0) := fun x => by
      have h1 := hlin (x, 0) (by simpa using hε)
      rw [comp_apply, mul_zero] at h1
      rw [h1, hf₁K _ (hover_below _ (hcore₁ ▸ mem_range_self (σ' * x)))]
    simp only [comp_def, hg0]
    exact (mul_left_surjective₀ (show σ' ≠ 0 by rcases hσ' with rfl | rfl <;> norm_num)).range_comp
      fun x => E₁ (x, 0)
  have hlast := (hstep.image_beta hfV hwV hzV).image_beta (hf₂.mono hbelowV) hwV hzV
  convert hlast using 1
  funext l
  simp only [SlideSite.slidSystem, CurveSystem.beta_triple]
  by_cases hs : l = site.src
  · subst hs
    rw [update_self, update_self, show G = (f₁ ∘ g) ∘ e from rfl, preimage_comp,
      image_preimage_eq _ (show Surjective ⇑e from e.surjective),
      image_preimage_eq _ hfV.bijective.2, hf₂img]
  · rw [update_of_ne hs, update_of_ne hs]
    have e2 : ∀ {f : S → S}, IsIsotopicToIdIn (𝓡 2) site.belowOver f →
        f '' c.beta l = c.beta l := fun {f} hf =>
      (image_congr fun x hx => hf.apply_of_notMem
        (Set.disjoint_left.1 (site.disjoint_belowOver_beta hd hs) hx)).trans (image_id' _)
    by_cases ho' : l = site.over
    · subst ho'
      rw [show (f₁ ∘ g) '' c.beta site.over = c.beta site.over from hover, e2 hf₂]
    · rw [show (f₁ ∘ g) '' c.beta l = c.beta l from (image_congr fun x hx =>
        hfV.apply_of_notMem (hVbeta hs ho' x hx)).trans (image_id' _), e2 hf₂]

end Canon.Floer.Heegaard

end
