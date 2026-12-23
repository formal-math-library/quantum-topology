import Canon.Other.Proofs.Lemmas.Manifold.Axis.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Topology.AxisComplement
import Canon.Other.Proofs.Lemmas.Topology.FiniteComplementSimplyConnected

/-!
# The meridians of a graph in a region of space generate the homology of its complement

An open region that stays simply connected without finitely many points stays so without the
coupons of a graph inside it: shrunk about their centres they miss any given loop and contraction
that miss the centres. If no free end lies in the region, the strands are there the axes of
copies of space about every point off the coupons. So a homomorphism on the first homology of the
region less the graph is determined by its values on the meridians. The whole space is such a
region for a closed graph.

## Main results

* `Canon.EmbeddedRibbonGraph.isSimplyConnected_compl_coupons`
* `Canon.EmbeddedRibbonGraph.exists_isMeridianLoop`
* `Canon.EmbeddedRibbonGraph.isPathConnected_compl_image`
* `Canon.EmbeddedRibbonGraph.hom_ext_meridians_of_isSimplyConnected`
* `Canon.EmbeddedRibbonGraph.hom_ext_meridians_region`
* `Canon.EmbeddedRibbonGraph.hom_ext_meridians`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- A map takes the class of a based loop to that of its image. -/
theorem singularHomologyMap_hurewiczHom_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (l : Path x x) :
    singularHomologyMap 1 f
        (hurewiczHom x (abelianizedClass
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))) =
      hurewiczHom (f x)
        (abelianizedClass
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous)))) := by
  have h := Hurewicz.toHomology_naturality (x₀ := x) f
    (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))
  rw [hurewiczHom_eq_toHomology, hurewiczHom_eq_toHomology]
  exact h

namespace EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- The space covered by the coupons. -/
def couponImage : Set E3 := ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1

/-- The coupons cover a compact set. -/
theorem isCompact_couponImage : IsCompact T.couponImage :=
  isCompact_iUnion fun c => isCompact_Icc.image (T.smooth_coupon c).continuous

/-- The centres of the coupons. -/
private def centres : Set E3 := range fun c => T.coupon c (1 / 2, 1 / 2)

private lemma centres_subset : T.centres ⊆ T.couponImage := by
  rintro _ ⟨c, rfl⟩
  exact mem_iUnion.2 ⟨c, mem_image_of_mem _ (Icc_prod_eq (0 : ℝ × ℝ) 1 ▸
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)⟩

/-- A compact set off the centres in an open set that holds the coupons is pushed in it off the
coupons by a map fixing a given compact set that is off them. -/
private lemma exists_push {Ω A R : Set E3} (hΩ : IsOpen Ω) (hcp : T.couponImage ⊆ Ω)
    (hA : IsCompact A) (hAQ : A ⊆ T.couponImageᶜ) (hR : IsCompact R) (hRZ : R ⊆ Ω \ T.centres) :
    ∃ g : E3 → E3, Continuous g ∧ (∀ x ∈ A, g x = x) ∧ MapsTo g R (Ω \ T.couponImage) := by
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.coupon c ((1 / 2, 1 / 2) + μ • (p - (1 / 2, 1 / 2))) ∉ R :=
    eventually_all.2 fun c => isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => by
      have hcont : Continuous fun x : ℝ × (ℝ × ℝ) =>
          T.coupon c ((1 / 2, 1 / 2) + x.1 • (x.2 - (1 / 2, 1 / 2))) :=
        (T.smooth_coupon c).continuous.comp (by fun_prop)
      refine hcont.continuousAt.eventually_mem (hR.isClosed.isOpen_compl.mem_nhds ?_)
      exact fun h => (hRZ h).2 ⟨c, by simp⟩
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨h, hh, hs⟩ := Skein.exists_shrink_coupons T (hA.isClosed.isOpen_compl.inter hΩ)
    (fun c x hx => ⟨fun hxA => hAQ hxA (mem_iUnion.2 ⟨c, hx⟩), hcp (mem_iUnion.2 ⟨c, hx⟩)⟩)
    hμ0 hμ1
  obtain ⟨g, hg, hgl, hgr⟩ := hh.exists_inverse
  refine ⟨g, hg.contMDiff.continuous, fun x hx => hg.apply_of_notMem fun hx' => hx'.1 hx,
    fun y hy => ⟨by_contra fun hyΩ => ?_, fun hyQ => ?_⟩⟩
  · have e : h (g y) = g y := hh.apply_of_notMem fun h' => hyΩ h'.2
    rw [hgr] at e
    exact hyΩ (e ▸ (hRZ hy).1)
  obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hyQ
  exact hμ c p hp (by rw [← hs c p hp, e, hgr]; exact hy)

/-- An open set that holds the coupons of a graph is simply connected without them if it is
simply connected without finitely many points. -/
theorem isSimplyConnected_diff_couponImage {Ω : Set E3} (hΩ : IsOpen Ω)
    (hsc : ∀ Z, Z.Finite → Z ⊆ Ω → IsSimplyConnected (Ω \ Z)) (hcp : T.couponImage ⊆ Ω) :
    IsSimplyConnected (Ω \ T.couponImage) := by
  have hZ : IsSimplyConnected (Ω \ T.centres) :=
    hsc _ (finite_range _) (T.centres_subset.trans hcp)
  have hVZ : Ω \ T.couponImage ⊆ Ω \ T.centres := fun x hx =>
    ⟨hx.1, fun h => hx.2 (T.centres_subset h)⟩
  obtain ⟨z₀, hz₀⟩ := hZ.nonempty
  obtain ⟨g₀, -, -, hg₀⟩ := T.exists_push hΩ hcp isCompact_empty (empty_subset _)
    isCompact_singleton (singleton_subset_iff.2 hz₀)
  have hz : g₀ z₀ ∈ Ω \ T.couponImage := hg₀ rfl
  have hpc : PathConnectedSpace ↥(Ω \ T.couponImage) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_iff.2 ⟨⟨_, hz⟩, ?_⟩)
    intro a ha b hb
    obtain ⟨P, hP⟩ := hZ.isPathConnected.joinedIn a (hVZ ha) b (hVZ hb)
    obtain ⟨g, hgc, hgA, hgR⟩ := T.exists_push hΩ hcp (A := {a, b}) (toFinite _).isCompact
      (by rintro x (rfl | rfl); exacts [ha.2, hb.2]) (isCompact_range P.continuous)
      (range_subset_iff.2 hP)
    refine ⟨(P.map hgc).cast (hgA a (by simp)).symm (hgA b (by simp)).symm, fun t => ?_⟩
    exact hgR (mem_range_self t)
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hpc, fun x₀ γ => ?_⟩
  let ι : C(↥(Ω \ T.couponImage), ↥(Ω \ T.centres)) :=
    ⟨fun x => ⟨x.1, hVZ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have : SimplyConnectedSpace ↥(Ω \ T.centres) := hZ.simplyConnectedSpace
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (γ.map ι.continuous) (Path.refl (ι x₀))
  obtain ⟨g, hgc, hgA, hgR⟩ := T.exists_push hΩ hcp (A := range fun t => (γ t).1)
    (isCompact_range (continuous_subtype_val.comp γ.continuous))
    (range_subset_iff.2 fun t => (γ t).2.2) (R := range fun q => (H q).1)
    (isCompact_range (continuous_subtype_val.comp H.continuous))
    (range_subset_iff.2 fun q => (H q).2)
  have h0 : g x₀.1 = x₀.1 := hgA _ ⟨0, by simp⟩
  refine ⟨{ toFun := fun q => ⟨g (H q).1, hgR (mem_range_self q)⟩
            continuous_toFun :=
              (hgc.comp (continuous_subtype_val.comp H.continuous)).subtype_mk _
            map_zero_left := fun t => Subtype.ext ?_
            map_one_left := fun t => Subtype.ext ?_
            prop' := fun t x hx => Subtype.ext ?_ }⟩
  · show g (H (0, t)).1 = (γ t).1
    rw [H.apply_zero]
    exact hgA _ ⟨t, rfl⟩
  · show g (H (1, t)).1 = x₀.1
    rw [H.apply_one]
    exact h0
  · show g (H (t, x)).1 = (γ x).1
    rw [H.eq_fst t hx]
    exact hgA _ ⟨x, rfl⟩

/-- Space without the coupons of a graph is simply connected. -/
theorem isSimplyConnected_compl_coupons : IsSimplyConnected T.couponImageᶜ := by
  rw [compl_eq_univ_sdiff]
  refine T.isSimplyConnected_diff_couponImage isOpen_univ (fun Z hZ _ => ?_) (subset_univ _)
  rw [← compl_eq_univ_sdiff]
  exact isSimplyConnected_compl_finite (by simp) hZ

/-- About a parameter of a strand off the coupons an interval of parameters covers the strand
once, and the rest of the graph is closed and misses the point. -/
private lemma exists_strandData {e : T.Strand} {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.domain e) (hpQ : T.curve e t₀ ∉ T.couponImage)
    (hend : ∀ i b f, T.endpoint (i, b) = Sum.inr f →
      (T.edge i ((b : ℕ) : ℝ)).proj ≠ T.curve e t₀) :
    ∃ (a b : ℝ) (C : Set E3), t₀ ∈ Ioo a b ∧ Icc a b ⊆ T.domain e ∧
      ContinuousOn (T.curve e) (Icc a b) ∧ ContDiffOn ℝ ∞ (T.curve e) (Ioo a b) ∧
      deriv (T.curve e) t₀ ≠ 0 ∧ (∀ t ∈ Icc a b, T.curve e t = T.curve e t₀ → t = t₀) ∧
      IsClosed C ∧ T.curve e t₀ ∉ C ∧ C ∪ T.curve e '' Icc a b = T.image := by
  -- an interval of parameters that covers the strand once
  obtain ⟨a, b, hab, himg, hsub, hd, hv, hinj⟩ : ∃ a b : ℝ, t₀ ∈ Ioo a b ∧
      T.curve e '' Icc a b = T.curve e '' T.domain e ∧ Icc a b ⊆ T.domain e ∧
      (ContinuousOn (T.curve e) (Icc a b) ∧ ContDiffOn ℝ ∞ (T.curve e) (Ioo a b)) ∧
      deriv (T.curve e) t₀ ≠ 0 ∧ ∀ t ∈ Icc a b, T.curve e t = T.curve e t₀ → t = t₀ := by
    rcases e with i | i
    · have hc : ContDiff ℝ ∞ (T.curve (.inl i)) :=
        (T.isFramedLinkBand.contMDiff_proj i).contDiff
      refine ⟨t₀ - 1 / 2, t₀ + 1 / 2, ⟨by linarith, by linarith⟩, ?_, subset_univ _,
        ⟨hc.continuous.continuousOn, hc.contDiffOn⟩, fun h0 => ?_, fun t ht e => ?_⟩
      · show _ = T.curve (.inl i) '' univ
        rw [image_univ, ← Periodic.image_Icc (f := T.curve (.inl i))
          (fun t => congrArg (fun q => q.proj)
          (T.isFramedLinkBand.periodic i t)) one_pos (t₀ - 1 / 2),
          show t₀ - 1 / 2 + 1 = t₀ + 1 / 2 by ring]
      · refine (T.isFramedLinkBand.independent i t₀).ne_zero 0 ?_
        show curveVelocity (𝓡 3) (T.curve (.inl i)) t₀ = 0
        rw [curveVelocity, mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (f := T.curve (.inl i)) (x := t₀)).trans h0
      · obtain ⟨-, k, hk⟩ := T.isFramedLinkBand.injective i i t₀ t e.symm
        have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        simpa [this] using hk
    · have hc : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (T.curve (.inr i)) (Icc 0 1) :=
        (Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn (T.smooth_edge i)
      have ht : t₀ ∈ Ioo (0 : ℝ) 1 := by
        change t₀ ∈ Icc (0 : ℝ) 1 at ht₀
        by_contra h
        obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t₀ := by
          rcases ht₀.1.eq_or_lt with h0 | h0
          · exact ⟨0, by simpa using h0⟩
          · exact ⟨1, by simpa using le_antisymm (not_lt.1 fun h' => h ⟨h0, h'⟩) ht₀.2⟩
        rcases hq : T.endpoint (i, b) with ⟨c, q⟩ | f
        · exact hpQ (mem_iUnion.2 ⟨c, _, (T.label c).portPoint_mem q,
            (T.attached i b c q hq).2.2.1.symm⟩)
        · exact hend i b f hq rfl
      refine ⟨0, 1, ht, rfl, Subset.rfl, ⟨hc.continuousOn,
        contMDiffOn_iff_contDiffOn.1 (hc.mono Ioo_subset_Icc_self)⟩,
        fun h0 => ?_, fun t htI e => ?_⟩
      · refine (T.independent_edge i t₀ (Ioo_subset_Icc_self ht)).ne_zero 0 ?_
        show mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve (.inr i)) (Icc 0 1) t₀ (1 : ℝ) = 0
        rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (f := T.curve (.inr i)) (x := t₀)).trans h0
      · exact congrArg Prod.snd
          (T.injOn_edge (x₁ := (i, t)) (x₂ := (i, t₀)) htI (Ioo_subset_Icc_self ht) e)
  -- the rest of the graph
  set C := T.couponImage ∪ ⋃ e', ⋃ _ : e' ≠ e, T.curve e' '' T.domain e'
  have hC : IsClosed C := by
    refine (T.isCompact_couponImage.union (isCompact_iUnion fun e' => ?_)).isClosed
    refine isCompact_iUnion fun _ => ?_
    rcases e' with i | i
    · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T.isFramedLinkBand.periodic i t)) one_pos 0]
      exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact isCompact_Icc.image_of_continuousOn
        ((Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn (T.smooth_edge i)).continuousOn
  have hpC : T.curve e t₀ ∉ C := by
    rintro (h | h)
    · exact hpQ h
    obtain ⟨e', hne, t, ht, heq⟩ := mem_iUnion₂.1 h
    rcases e with i | i <;> rcases e' with j | j
    · exact hne (congrArg _ (T.isFramedLinkBand.injective j i t t₀ heq).1)
    · exact T.loop_ne_edge i j t₀ t ht heq.symm
    · exact T.loop_ne_edge j i t t₀ ht₀ heq
    · exact hne (congrArg _ (congrArg Prod.fst
        (T.injOn_edge (x₁ := (j, t)) (x₂ := (i, t₀)) ht ht₀ heq)))
  have himage : C ∪ T.curve e '' Icc a b = T.image := by
    rw [himg]
    ext x
    simp only [C, image, couponImage, mem_union, mem_iUnion]
    constructor
    · rintro ((h | ⟨e', -, h⟩) | h)
      exacts [Or.inr h, Or.inl ⟨e', h⟩, Or.inl ⟨e, h⟩]
    · rintro (⟨e', h⟩ | h)
      · by_cases he : e' = e
        · exact Or.inr (he ▸ h)
        · exact Or.inl (Or.inr ⟨e', he, h⟩)
      · exact Or.inl (Or.inl h)
  exact ⟨a, b, C, hab, hsub, hd.1, hd.2, hv, hinj, hC, hpC, himage⟩

/-- About every point of a graph off the coupons and the free ends there is a positively oriented
copy of space, inside any neighbourhood, that meets the graph in the vertical axis, run upwards
by a strand. -/
theorem exists_strandChart_of_ne_ends {p : E3} (hp : p ∈ T.image) (hpQ : p ∉ T.couponImage)
    (hend : ∀ i b f, T.endpoint (i, b) = Sum.inr f → (T.edge i ((b : ℕ) : ℝ)).proj ≠ p)
    {N : Set E3} (hN : N ∈ 𝓝 p) :
    ∃ (e : T.Strand) (φ : E3 → E3), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      Injective φ ∧ IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      range φ ⊆ N ∧ φ 0 = p ∧ (∀ x, φ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      p ∈ T.curve e '' T.domain e ∧
      ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
        ∀ z, s z ∈ T.domain e ∧ φ !₂[0, 0, z] = T.curve e (s z) := by
  rcases hp with hp | hp
  swap
  · exact absurd hp hpQ
  obtain ⟨e, t₀, ht₀, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨a, b, C, hab, hsub, hc, hd, hv, hinj, hC, hpC, himage⟩ :=
    T.exists_strandData ht₀ hpQ hend
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, s, hs, hsc, hsz⟩ :=
    exists_spaceAxisChart hab hc hd hv hinj hC hpC hN
  exact ⟨e, φ, h1, h2, h3, h4, h5, fun x => himage ▸ h6 x, ⟨t₀, ht₀, rfl⟩,
    s, hs, hsc, fun z => ⟨hsub (hsz z).1, (hsz z).2⟩⟩

/-- About every point of a closed graph off the coupons there is a positively oriented copy of
space, inside any neighbourhood, that meets the graph in the vertical axis, run upwards by a
strand. -/
theorem exists_strandChart (hT : T.numEnds = 0) {p : E3} (hp : p ∈ T.image)
    (hpQ : p ∉ T.couponImage) {N : Set E3} (hN : N ∈ 𝓝 p) :
    ∃ (e : T.Strand) (φ : E3 → E3), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      Injective φ ∧ IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      range φ ⊆ N ∧ φ 0 = p ∧ (∀ x, φ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      p ∈ T.curve e '' T.domain e ∧
      ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
        ∀ z, s z ∈ T.domain e ∧ φ !₂[0, 0, z] = T.curve e (s z) :=
  T.exists_strandChart_of_ne_ends hp hpQ (fun _ _ f _ => absurd f.2 (by omega)) hN

/-- A surface through a point of a strand off the coupons that crosses the strand positively is
the horizontal plane of a positively oriented copy of space that meets the graph in the vertical
axis, run upwards by the strand. -/
theorem exists_strandChart_of_plane (hT : T.numEnds = 0) {e : T.Strand} {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.domain e) (hpQ : T.curve e t₀ ∉ T.couponImage) {H : ℝ × ℝ → E3}
    (hH : ContDiff ℝ ∞ H) (hH0 : H 0 = T.curve e t₀)
    (hdet : 0 < LinearMap.det
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv (T.curve e) t₀) +
        ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (0, 1)))).toLinearMap) :
    ∃ φ : E3 → E3, (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      (∀ x, φ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∃ k : ℝ, 0 < k ∧ ∀ u v, φ !₂[u, v, 0] = H (k * Real.arctan u, k * Real.arctan v)) ∧
      ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
        ∀ z, s z ∈ T.domain e ∧ φ !₂[0, 0, z] = T.curve e (s z) := by
  obtain ⟨a, b, C, hab, hsub, hc, hd, -, hinj, hC, hpC, himage⟩ :=
    T.exists_strandData ht₀ hpQ fun _ _ f _ => absurd f.2 (by omega)
  obtain ⟨φ, h1, h2, h3, -, -, h6, hk, s, hs, hsc, hsz⟩ :=
    exists_spaceAxisChart_of_plane hab hc hd hinj hC hpC univ_mem hH hH0 hdet
  exact ⟨φ, h1, h2, h3, fun x => himage ▸ h6 x, hk, s, hs, hsc,
    fun z => ⟨hsub (hsz z).1, (hsz z).2⟩⟩

/-- The circle of a chart about the axis, off the graph. -/
private def chartLoop {K : Set E3} {φ : E3 → E3} (hc : Continuous φ)
    (hK : ∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0) : C(↥vertAxisCompl, ↥Kᶜ) :=
  ⟨fun x => ⟨φ x.1, fun h => x.2 ((hK _).1 h)⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩

/-- Every strand of a closed graph of space has a meridian. -/
theorem exists_isMeridianLoop (hT : T.numEnds = 0) (e : T.Strand) :
    ∃ γ : C(Circle, ↥T.imageᶜ),
      IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) γ := by
  obtain ⟨t, ht, htQ⟩ : ∃ t ∈ T.domain e, T.curve e t ∉ T.couponImage := by
    rcases e with i | i
    · exact ⟨0, mem_univ _, fun h => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 h; exact T.loop_notMem_coupon i 0 c hc⟩
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact T.edge_notMem_coupon i _ ⟨by norm_num, by norm_num⟩ c hc⟩
  have hp : T.curve e t ∈ T.image := Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  obtain ⟨e', φ, hloc, hinj, hor, -, -, hK, hpe, hs⟩ := T.exists_strandChart hT hp htQ univ_mem
  obtain rfl : e' = e := by
    obtain ⟨t', ht', heq⟩ := hpe
    rcases e with i | i <;> rcases e' with j | j
    · exact congrArg _ (T.isFramedLinkBand.injective j i t' t heq).1
    · exact absurd heq.symm (T.loop_ne_edge i j t t' ht')
    · exact absurd heq (T.loop_ne_edge j i t' t ht)
    · exact congrArg _ (congrArg Prod.fst
        (T.injOn_edge (x₁ := (j, t')) (x₂ := (i, t)) ht' ht heq))
  exact ⟨(chartLoop (IsLocalDiffeomorph.contMDiff hloc).continuous hK).comp vertAxisCircle,
    φ, hloc, hinj, hor, hK, hs, fun w => rfl⟩

/-- A region that is simply connected without the coupons of a graph is path connected without
the graph. -/
theorem isPathConnected_compl_image_union_of_isSimplyConnected {Ω : Set E3} (hΩ : IsOpen Ω)
    (hsd : IsSimplyConnected (Ω \ T.couponImage)) :
    IsPathConnected (T.image ∪ Ωᶜ)ᶜ := by
  have hV : IsOpen (Ω \ T.couponImage) := hΩ.sdiff T.isCompact_couponImage.isClosed
  have hVc := hsd.isPathConnected.isConnected
  set K := ⋃ e, T.curve e '' T.domain e
  have hK : IsClosed K := by
    refine (isCompact_iUnion fun e => ?_).isClosed
    rcases e with i | i
    · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T.isFramedLinkBand.periodic i t)) one_pos 0]
      exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact isCompact_Icc.image_of_continuousOn
        ((Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn (T.smooth_edge i)).continuousOn
  have e : (T.image ∪ Ωᶜ)ᶜ = (Ω \ T.couponImage) \ K := by
    ext x
    simp only [mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff, image, couponImage, K]
    tauto
  have hcurve : ∀ i : T.Strand ⊕ T.Strand × Fin 2,
      ∀ t ∈ Sum.elim (fun e => interior (T.domain e)) (fun _ => univ) i,
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (Sum.elim T.curve
          (fun (e : T.Strand × Fin 2) (_ : ℝ) => T.curve e.1 ((e.2 : ℕ) : ℝ)) i) t := by
    rintro (e | e) t ht
    · rcases e with i | i
      · exact ((T.isFramedLinkBand.contMDiff_proj i).of_le (by simp)).contMDiffAt
      · exact (((Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn (T.smooth_edge i)).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt (mem_interior_iff_mem_nhds.1 ht)
    · exact contMDiffAt_const
  have hoff : K ⊆ ⋃ i, Sum.elim T.curve
      (fun (e : T.Strand × Fin 2) (_ : ℝ) => T.curve e.1 ((e.2 : ℕ) : ℝ)) i ''
        Sum.elim (fun e => interior (T.domain e)) (fun _ => univ) i := by
    intro x hx
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    by_cases hti : t ∈ interior (T.domain e)
    · exact mem_iUnion.2 ⟨.inl e, t, hti, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
      rcases e with i | i
      · exact absurd (show t ∈ interior (univ : Set ℝ) by simp) hti
      · change t ∈ Icc (0 : ℝ) 1 at ht
        change t ∉ interior (Icc (0 : ℝ) 1) at hti
        rw [interior_Icc] at hti
        rcases ht.1.eq_or_lt with h | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using le_antisymm (not_lt.1 fun h' => hti ⟨h, h'⟩) ht.2⟩
    exact mem_iUnion.2 ⟨.inr (e, b), 0, mem_univ _, rfl⟩
  rw [e]
  refine (hV.sdiff hK).isConnected_iff_isPathConnected.1 ⟨?_,
    isPreconnected_diff_of_subset_curveImages (I := 𝓡 3) (by simp) hV hVc.isPreconnected
      hcurve hK hoff⟩
  by_contra hne
  have hsub : Ω \ T.couponImage ⊆ K :=
    Set.sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hne)
  obtain ⟨z, hz⟩ := hVc.nonempty
  exact (interior_eq_empty_of_subset_curves (I := 𝓡 3) (by simp) hcurve hoff).le
    (mem_interior.2 ⟨_, hsub, hV, hz⟩)

/-- A region that stays simply connected without finitely many points is path connected without
a graph whose coupons it holds. -/
theorem isPathConnected_compl_image_union {Ω : Set E3} (hΩ : IsOpen Ω)
    (hsc : ∀ Z, Z.Finite → Z ⊆ Ω → IsSimplyConnected (Ω \ Z)) (hcp : T.couponImage ⊆ Ω) :
    IsPathConnected (T.image ∪ Ωᶜ)ᶜ :=
  T.isPathConnected_compl_image_union_of_isSimplyConnected hΩ
    (T.isSimplyConnected_diff_couponImage hΩ hsc hcp)

/-- The complement of a closed graph of space is path connected. -/
theorem isPathConnected_compl_image : IsPathConnected T.imageᶜ := by
  have h := T.isPathConnected_compl_image_union isOpen_univ
    (fun Z hZ _ => by
      rw [← compl_eq_univ_sdiff]
      exact isSimplyConnected_compl_finite (by simp) hZ) (subset_univ _)
  simpa using h

/-- Two homomorphisms on the first homology of an open region less a graph are equal if they
agree on the meridians in it along the parts of the strands inside, when the region holds no
free end and is simply connected without the coupons. -/
theorem hom_ext_meridians_of_isSimplyConnected {Ω : Set E3} (hΩ : IsOpen Ω)
    (hsd : IsSimplyConnected (Ω \ T.couponImage))
    (hend : ∀ i b f, T.endpoint (i, b) = Sum.inr f → (T.edge i ((b : ℕ) : ℝ)).proj ∉ Ω)
    {A : Type*} [AddCommGroup A] {χ χ' : singularHomology 1 ↥(T.image ∪ Ωᶜ)ᶜ →+ A}
    (h : ∀ e (γ : C(Circle, ↥(T.image ∪ Ωᶜ)ᶜ)),
      IsMeridianLoop (standardOrientation 3) (T.image ∪ Ωᶜ) (T.curve e)
        {u | u ∈ T.domain e ∧ T.curve e u ∈ Ω} γ →
        χ (loopHomologyClass γ) = χ' (loopHomologyClass γ)) : χ = χ' := by
  set d := χ - χ'
  have hV : IsOpen (Ω \ T.couponImage) := hΩ.sdiff T.isCompact_couponImage.isClosed
  have hUV : (T.image ∪ Ωᶜ)ᶜ ⊆ Ω \ T.couponImage := fun x hx =>
    ⟨not_not.1 fun h => hx (.inr h), fun h => hx (.inl (.inr h))⟩
  have hKo : IsOpen (T.image ∪ Ωᶜ)ᶜ :=
    (T.isCompact_image.isClosed.union hΩ.isClosed_compl).isOpen_compl
  -- a chart about a missing point, inside the region
  have hchart : ∀ p : ↥(Ω \ T.couponImage), p.1 ∈ T.image ∪ Ωᶜ → ∀ N ∈ 𝓝 p.1,
      ∃ (e : T.Strand) (φ : E3 → E3), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
        Injective φ ∧ IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
        range φ ⊆ N ∧ φ 0 = p.1 ∧ (∀ x, φ x ∈ T.image ∪ Ωᶜ ↔ x 0 = 0 ∧ x 1 = 0) ∧
        ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
          ∀ z, s z ∈ T.domain e ∧ φ !₂[0, 0, z] = T.curve e (s z) := fun p hp N hN => by
    obtain ⟨e, φ, hloc, hinj, hor, hrange, hφ0, hK, -, hs⟩ := T.exists_strandChart_of_ne_ends
      (hp.resolve_right (not_not.2 p.2.1)) p.2.2
      (fun i b f hf e => hend i b f hf (e ▸ p.2.1)) (inter_mem hN (hΩ.mem_nhds p.2.1))
    exact ⟨e, φ, hloc, hinj, hor, hrange.trans inter_subset_left, hφ0, fun x =>
      ⟨fun hx => (hK x).1 (hx.resolve_right (not_not.2 (hrange (mem_range_self x)).2)),
        fun hx => .inl ((hK x).2 hx)⟩, hs⟩
  set U : Set ↥(Ω \ T.couponImage) := Subtype.val ⁻¹' (T.image ∪ Ωᶜ)ᶜ
  let ι : C(↥U, ↥(T.image ∪ Ωᶜ)ᶜ) :=
    ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let ρ : C(↥(T.image ∪ Ωᶜ)ᶜ, ↥U) :=
    ⟨fun x => ⟨⟨x.1, hUV x.2⟩, x.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have := isPathConnected_iff_pathConnectedSpace.1
    (T.isPathConnected_compl_image_union_of_isSimplyConnected hΩ hsd)
  have : PathConnectedSpace ↥U :=
    (show Surjective ρ from fun y => ⟨ι y, rfl⟩).pathConnectedSpace ρ.continuous
  have : SimplyConnectedSpace ↥(Ω \ T.couponImage) :=
    hsd.simplyConnectedSpace
  have : LocallyPathConnectedSpace ↥(Ω \ T.couponImage) := hV.locallyPathConnectedSpace
  obtain ⟨w₀⟩ := (inferInstance : Nonempty ↥(T.image ∪ Ωᶜ)ᶜ)
  let x₀ : ↥U := ρ w₀
  let D : FundamentalGroup ↥(T.image ∪ Ωᶜ)ᶜ w₀ →* Multiplicative A :=
    { toFun := fun g => Multiplicative.ofAdd (d (hurewiczHom w₀ (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥(T.image ∪ Ωᶜ)ᶜ w₀) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  let ψ : FundamentalGroup ↥U x₀ →* Multiplicative A := D.comp (FundamentalGroup.map ι x₀)
  -- the value on a conjugate of a loop that comes from a test space is that of the loop there
  have hval : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, ↥(T.image ∪ Ωᶜ)ᶜ)),
      (∀ y (L : Path y y), d (singularHomologyMap 1 f
        (hurewiczHom y
          (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))))) = 0) →
      ∀ (a : ↥U) (c : Path x₀ a) (l : Path a a) (q : C(unitInterval, Y)), q 0 = q 1 →
        (∀ t, (f (q t) : E3) = (l t).1.1) →
        ψ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1 := by
    intro Y _ f hf a c l q hq01 hql
    show Multiplicative.ofAdd (d (hurewiczHom w₀ (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((c.trans l).trans c.symm).map ι.continuous)))))) = 1
    rw [Path.map_trans, Path.map_trans, show c.symm.map ι.continuous =
      (c.map ι.continuous).symm from rfl, hurewiczHom_conj]
    let L : Path (q 0) (q 0) := ⟨q, rfl, hq01.symm⟩
    have hb : f (q 0) = ι a := Subtype.ext ((hql 0).trans (by rw [l.source]; rfl))
    have key := hf (q 0) L
    rw [singularHomologyMap_hurewiczHom_loop] at key
    have e : ∀ {b b' : ↥(T.image ∪ Ωᶜ)ᶜ} (P : Path b b) (P' : Path b' b'), b = b' →
        (∀ t, P t = P' t) →
        hurewiczHom b
            (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))) =
          hurewiczHom b'
            (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P'))) := by
      rintro b _ P P' rfl hPP'
      rw [Path.ext (funext hPP')]
    rw [← e (L.map f.continuous) (l.map ι.continuous) hb fun t => Subtype.ext (hql t), key]
    rfl
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending ψ (hKo.preimage continuous_subtype_val)
    (fun p hp W hW => by
      obtain ⟨e, φ, hloc, hinj, hor, hrange, hφ0, hK, -⟩ := hchart p (not_not.1 hp)
        (Subtype.val '' W) (hV.isOpenMap_subtype_val.image_mem_nhds hW)
      have hφc : Continuous φ := (IsLocalDiffeomorph.contMDiff hloc).continuous
      refine ⟨Subtype.val ⁻¹' range φ, (IsLocalDiffeomorph.isOpen_range hloc).preimage
        continuous_subtype_val, ⟨0, hφ0⟩, fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, e⟩ := hrange hx
        rwa [← Subtype.val_injective e]
      · have hr : range (ρ.comp (chartLoop hφc hK)) =
            (Subtype.val ⁻¹' (Subtype.val ⁻¹' range φ) : Set ↥U) := by
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            exact ⟨y.1, rfl⟩
          · rintro ⟨y, hy⟩
            exact ⟨⟨y, fun hy' => x.2 (hy ▸ (hK y).2 hy')⟩, Subtype.ext (Subtype.ext hy)⟩
        rw [← hr]
        have := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_vertAxisCompl
        exact isPathConnected_range (map_continuous _))
    fun p => by
      by_cases hp : p ∈ U
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKo p.1 hp
        refine ⟨Subtype.val ⁻¹' ball p.1 r,
          continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),
          fun a c l hl => ?_⟩
        have := (convex_ball p.1 r).contractibleSpace ⟨p.1, mem_ball_self hr⟩
        refine hval (⟨fun y => ⟨y.1, hball y.2⟩, continuous_subtype_val.subtype_mk _⟩ :
          C(↥(ball p.1 r), ↥(T.image ∪ Ωᶜ)ᶜ)) (fun y L => ?_) a c l
          ⟨fun t => ⟨(l t).1.1, hl t⟩, by fun_prop⟩ (by simp) fun t => rfl
        rw [show Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.mk (Path.refl y) from
          Path.Homotopic.Quotient.eq.2
          (SimplyConnectedSpace.paths_homotopic L _), show abelianizedClass
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))) = 0 from
            congrArg Additive.ofMul (map_one _), map_zero, map_zero, map_zero]
      · obtain ⟨e, φ, hloc, hinj, hor, hr, hφ0, hK, ⟨σ, hσ, hσc, hσa⟩⟩ :=
          hchart p (not_not.1 hp) Ω (hΩ.mem_nhds p.2.1)
        have hopen : IsOpen (range φ) := IsLocalDiffeomorph.isOpen_range hloc
        refine ⟨Subtype.val ⁻¹' range φ, (hopen.preimage continuous_subtype_val).mem_nhds
          ⟨0, hφ0⟩, fun a c l hl => ?_⟩
        have hemb : IsOpenEmbedding φ :=
          IsOpenEmbedding.of_continuous_injective_isOpenMap
            (IsLocalDiffeomorph.contMDiff hloc).continuous hinj
            (IsLocalDiffeomorph.isLocalHomeomorph hloc).isOpenMap
        choose q hq using hl
        have hqc : Continuous q := hemb.isInducing.continuous_iff.2 <| by
          rw [show φ ∘ q = fun t => (l t).1.1 from funext hq]
          fun_prop
        refine hval (chartLoop hemb.continuous hK) (fun y L => ?_) a c l
          ⟨fun t => ⟨q t, fun hx => (l t).2 (hq t ▸ (hK _).2 hx)⟩, hqc.subtype_mk _⟩
          (Subtype.ext (hinj (by show φ (q 0) = φ (q 1); rw [hq, hq, l.source, l.target]))) hq
        obtain ⟨n, hn⟩ := exists_eq_zsmul_vertAxisCircle
          (hurewiczHom y
            (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))))
        rw [hn, map_zsmul, map_zsmul, singularHomologyMap_loopHomologyClass,
          show d _ = 0 from sub_eq_zero.2 (h e _ ⟨φ, hloc, hinj, hor, hK,
            ⟨σ, hσ, hσc, fun z => ⟨⟨(hσa z).1, (hσa z).2 ▸ hr (mem_range_self _)⟩, (hσa z).2⟩⟩,
            fun w => rfl⟩),
          smul_zero]
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := w₀)).2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  have h1 := hΨ (FundamentalGroup.map ρ w₀ g)
  rw [Subsingleton.elim (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, ↥(Ω \ T.couponImage))) x₀
      (FundamentalGroup.map ρ w₀ g)) 1, map_one] at h1
  have h2 : ψ (FundamentalGroup.map ρ w₀ g) = 1 := by
    simpa using congrArg (fun e : Equiv.Perm _ => e 1) h1.symm
  have h3 : FundamentalGroup.map ι x₀ (FundamentalGroup.map ρ w₀ g) = g := by
    induction g using Quotient.inductionOn with | _ γ => rfl
  have h4 : d (hurewiczHom w₀ (abelianizedClass g)) = 0 := by
    have := congrArg Multiplicative.toAdd h2
    rw [show ψ (FundamentalGroup.map ρ w₀ g) = D g from congrArg D h3] at this
    exact this
  exact sub_eq_zero.1 h4

/-- Two homomorphisms on the first homology of an open region less a graph are equal if they
agree on the meridians in it, when the region holds the coupons and no free end and stays simply
connected without finitely many points. -/
theorem hom_ext_meridians_region {Ω : Set E3} (hΩ : IsOpen Ω)
    (hsc : ∀ Z, Z.Finite → Z ⊆ Ω → IsSimplyConnected (Ω \ Z)) (hcp : T.couponImage ⊆ Ω)
    (hend : ∀ i b f, T.endpoint (i, b) = Sum.inr f → (T.edge i ((b : ℕ) : ℝ)).proj ∉ Ω)
    {A : Type*} [AddCommGroup A] {χ χ' : singularHomology 1 ↥(T.image ∪ Ωᶜ)ᶜ →+ A}
    (h : ∀ e (γ : C(Circle, ↥(T.image ∪ Ωᶜ)ᶜ)),
      IsMeridianLoop (standardOrientation 3) (T.image ∪ Ωᶜ) (T.curve e) (T.domain e) γ →
        χ (loopHomologyClass γ) = χ' (loopHomologyClass γ)) : χ = χ' :=
  T.hom_ext_meridians_of_isSimplyConnected hΩ (T.isSimplyConnected_diff_couponImage hΩ hsc hcp)
    hend fun e γ ⟨φ, h1, h2, h3, h4, ⟨σ, hσ, hσc, hσa⟩, h5⟩ =>
      h e γ ⟨φ, h1, h2, h3, h4, ⟨σ, hσ, hσc, fun z => ⟨(hσa z).1.1, (hσa z).2⟩⟩, h5⟩

/-- Two homomorphisms on the first homology of the complement of a closed graph of space that
agree on all meridians of its strands are equal. -/
theorem hom_ext_meridians (hT : T.numEnds = 0) {A : Type*} [AddCommGroup A]
    {χ χ' : singularHomology 1 ↥T.imageᶜ →+ A}
    (h : ∀ e (γ : C(Circle, ↥T.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) γ →
        χ (loopHomologyClass γ) = χ' (loopHomologyClass γ)) : χ = χ' := by
  revert h χ χ'
  rw [show T.image = T.image ∪ (univ : Set E3)ᶜ by simp]
  exact fun {χ χ'} h => T.hom_ext_meridians_region isOpen_univ
    (fun Z hZ _ => by
      rw [← compl_eq_univ_sdiff]
      exact isSimplyConnected_compl_finite (by simp) hZ)
    (subset_univ _) (fun _ _ f _ => absurd f.2 (by omega)) h

end EmbeddedRibbonGraph

end Canon

end
