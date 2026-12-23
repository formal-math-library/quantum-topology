/-
Relative links with directed ends over marked points, as links of the marked surface.
-/
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Lemmas.MixedLemmas.Skein.EndHeights
import Canon.Lemmas.MixedLemmas.Skein.MarkedEnd
import Canon.Lemmas.MixedLemmas.Skein.Proofs.UntwistedEnds

/-!
# Relative links with directed ends over marked points, as links of the marked surface

A relative link of the thickened surface whose framed points are directed ends over marked points is
a link of the marked surface, and forgetting the ends is a linear map from the relative skein module
to the skein module of the marked surface.  The class in the latter does not change when the ends of
a link are cut down to smaller ones, nor when their heights are moved to the standard heights.

## Main definitions

* `MixedLemmas.Skein.linkClass`: the class of a link in the skein module of the marked surface.

## Main results

* `MixedLemmas.Skein.isMarkedLinkParam_of_isMarkedEnd`: relative links as links of the marked
  surface.
* `MixedLemmas.Skein.exists_linearMap_linkClass`: forgetting the ends.
* `MixedLemmas.Skein.exists_linkClass_subRect_eq`: cutting down the ends.
* `MixedLemmas.Skein.linkClass_image_standardHeights`: changing the heights of the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred Skein.MarkedBridge

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {ξ : Fin k → ℝ → F × ℝ}

/-- Relative links whose framed points are directed ends over marked points are links of the marked
surface. -/
theorem isMarkedLinkParam_of_isMarkedEnd (hκ : IsEndCharts o B κ) (hξ : ∀ e, IsMarkedEnd B κ (ξ e))
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ b a) : IsMarkedLinkParam (𝓡∂ 2) B b a := by
  have hsys := h.isBandSystem
  choose i₀ i₁ hi using h.2.2.2.2.2.2.2.1
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have h0 := fun j {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) => (hi j t ht).1
  have h1 := fun j {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) => (hi j t ht).2
  have hh : ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (a j p).2 = (a j q).2 := by
    rintro j ⟨s, t⟩ hp ⟨s', t'⟩ hq (rfl : s = s') (rfl | rfl)
    · rw [h0 j hp.2, h0 j hq.2, (hξ _).snd_eq _ (hneg t hp.2), (hξ _).snd_eq _ (hneg t' hq.2)]
    · rw [h1 j hp.2, h1 j hq.2, (hξ _).snd_eq _ hp.2, (hξ _).snd_eq _ hq.2]
  refine ⟨hsys, hh, fun j s hs => ?_, fun j => ?_⟩
  · rcases hs with rfl | rfl
    · obtain ⟨t, ⟨ht, htB⟩, hu⟩ := (hξ (i₀ j)).existsUnique
      refine ⟨(0, -t), ⟨⟨by norm_num, hneg t ht⟩, rfl, ?_⟩, ?_⟩
      · rwa [h0 j (hneg t ht), neg_neg]
      · rintro ⟨s', t'⟩ ⟨hp, rfl, hpB⟩
        rw [h0 j hp.2] at hpB
        rw [← hu _ ⟨hneg t' hp.2, hpB⟩, neg_neg]
    · obtain ⟨t, ⟨ht, htB⟩, hu⟩ := (hξ (i₁ j)).existsUnique
      refine ⟨(1, t), ⟨⟨by norm_num, ht⟩, rfl, ?_⟩, ?_⟩
      · rwa [h1 j ht]
      · rintro ⟨s', t'⟩ ⟨hp, rfl, hpB⟩
        rw [h1 j hp.2] at hpB
        rw [← hu _ ⟨hp.2, hpB⟩]
  · have hg : IsRectBand (𝓡∂ 2) (a j) := ⟨hsys.2.1 j, hsys.2.2.1 j, fun p hp q hq hpq =>
      (hsys.2.2.2.1 j j p hp q hq hpq).2, hsys.2.2.2.2.1 j⟩
    have hmark : ∀ e, ∃ i, ∃ p ∈ Icc (-1 : ℝ) 1, (ξ e p).1 ∈ (κ i).source := fun e => by
      obtain ⟨t, ⟨ht, htB⟩, -⟩ := (hξ e).existsUnique
      rw [← hκ.range_eq] at htB
      obtain ⟨i, hi⟩ := htB
      exact ⟨i, t, ht, hi ▸ hκ.symm_mem _ _⟩
    obtain ⟨l₀, p₀, hp₀, hx₀⟩ := hmark (i₀ j)
    obtain ⟨l₁, p₁, hp₁, hx₁⟩ := hmark (i₁ j)
    refine (hκ.isUntwistedBand_iff hg (hh j) (i₀ := l₀) (i₁ := l₁) (hneg p₀ hp₀) hp₁
      (by rwa [h0 j (hneg p₀ hp₀), neg_neg]) (by rwa [h1 j hp₁])).2 ?_
    refine mul_neg_of_neg_of_pos ?_ ?_
    · rw [derivWithin_congr (f := fun t => (κ l₀ (ξ (i₀ j) (-t)).1).1 1)
        (fun t ht => by beta_reduce; rw [h0 j ht]) (by rw [h0 j (hneg p₀ hp₀)]),
        derivWithin_comp_neg (fun t => (κ l₀ (ξ (i₀ j) t).1).1 1), Set.neg_Icc, neg_neg, neg_neg]
      exact neg_neg_of_pos ((hξ _).deriv_pos l₀ p₀ hp₀ hx₀)
    · rw [derivWithin_congr (f := fun t => (κ l₁ (ξ (i₁ j) t).1).1 1)
        (fun t ht => by beta_reduce; rw [h1 j ht]) (by rw [h1 j hp₁])]
      exact (hξ _).deriv_pos l₁ p₁ hp₁ hx₁

/-- Linear maps from a relative skein module to an algebra. -/
theorem exists_linearMap_algebra {R : Type*} [CommRing R] {A : Rˣ} {M : Type*} [Ring M]
    [Algebra R M] (Φ : Set (F × ℝ) → M)
    (hiso : ∀ L L', Directed.RelBandIsotopic ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L L' → Φ L = Φ L')
    (htriple : ∀ Lp L0 Li, Directed.IsRelSkeinTriple (thickenedOrientation o) univ ξ Lp L0 Li →
      Φ Lp = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li)
    (hunion : ∀ L L', Directed.IsRelTrivialUnion (thickenedOrientation o) univ ξ L L' →
      Φ L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L)) :
    ∃ f : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A →ₗ[R] M,
      ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L →
        f (Directed.RelSkeinModule.mk _ univ ξ R A L) = Φ L :=
  ⟨Directed.RelSkeinModule.lift Φ hiso htriple hunion,
    fun _ hL => Directed.RelSkeinModule.lift_mk _ _ _ _ hL⟩

/-- Linear maps from relative skein modules to an algebra which agree on the links for a given
identification of the modules agree everywhere. -/
theorem eq_of_forall_mk {R : Type*} [CommRing R] {A : Rˣ} {M : Type*} [Ring M] [Algebra R M]
    {ξ' : Fin k → ℝ → F × ℝ} (e : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule (thickenedOrientation o) univ ξ' R A)
    {f : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A →ₗ[R] M}
    {f' : Directed.RelSkeinModule (thickenedOrientation o) univ ξ' R A →ₗ[R] M}
    (h : ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L →
      f (Directed.RelSkeinModule.mk _ univ ξ R A L) =
        f' (e (Directed.RelSkeinModule.mk _ univ ξ R A L)))
    (x : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A) : f x = f' (e x) :=
  DFunLike.congr_fun (Directed.RelSkeinModule.hom_ext (f := f) (g := f' ∘ₗ e.toLinearMap) h) x

/-- The class of a subset of the thickened surface in the skein module of the marked surface, zero
for a subset which is no link. -/
def linkClass (o : Manifold.Orientation (𝓡∂ 2) F) (B : Set F) (R : Type*) [CommRing R] (A : Rˣ)
    (L : Set (F × ℝ)) : MarkedSkeinModule o B R A :=
  open Classical in if h : IsMarkedLink (𝓡∂ 2) B L then MarkedSkeinModule.mk o R A ⟨L, h⟩ else 0

omit [T2Space F] in
/-- The class of a link. -/
theorem linkClass_eq (L : MarkedLink (𝓡∂ 2) B) (R : Type*) [CommRing R] (A : Rˣ) :
    linkClass o B R A L.1 = MarkedSkeinModule.mk o R A L :=
  dif_pos L.2

omit [T2Space F] in
/-- Moving links keep their class. -/
theorem linkClass_eq_of_family {b : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hs : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b a)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (b u) (a u)) (R : Type*) [CommRing R]
    (A : Rˣ) : linkClass o B R A (bandSet (b 0) ∪ arcSet (a 0)) =
      linkClass o B R A (bandSet (b 1) ∪ arcSet (a 1)) := by
  have hL : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLink (𝓡∂ 2) B (bandSet (b u) ∪ arcSet (a u)) :=
    fun u hu => ⟨n, m, b u, a u, h u hu, (bandSystemSet_eq_bandSet_union_arcSet _ _).symm⟩
  rw [linkClass_eq ⟨_, hL 0 (left_mem_Icc.2 zero_le_one)⟩,
    linkClass_eq ⟨_, hL 1 (right_mem_Icc.2 zero_le_one)⟩]
  exact congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q 1) : MarkedSkeinModule o B R A))
    (Quot.sound ⟨n, m, b, a, hs, h, (bandSystemSet_eq_bandSet_union_arcSet _ _).symm,
      (bandSystemSet_eq_bandSet_union_arcSet _ _).symm⟩)

/-- **Forgetting the ends.**  When the framed points are directed ends over marked points there is
a linear map from the relative skein module to the skein module of the marked surface which takes
the class of a link to its class. -/
theorem exists_linearMap_linkClass (hκ : IsEndCharts o B κ) (hξ : ∀ e, IsMarkedEnd B κ (ξ e))
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A →ₗ[R]
      MarkedSkeinModule o B R A,
      ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L →
        f (Directed.RelSkeinModule.mk _ univ ξ R A L) = linkClass o B R A L := by
  have hlink : ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L →
      IsMarkedLink (𝓡∂ 2) B L := by
    rintro _ ⟨n, m, b, a, h, rfl⟩
    exact ⟨n, m, b, a, isMarkedLinkParam_of_isMarkedEnd hκ hξ h,
      (bandSystemSet_eq_bandSet_union_arcSet _ _).symm⟩
  refine exists_linearMap_algebra (linkClass o B R A) ?_ ?_ ?_
  · rintro _ _ ⟨n, m, b, a, hb, ha, h, rfl, rfl⟩
    exact linkClass_eq_of_family ⟨hb, ha⟩
      (fun u hu => isMarkedLinkParam_of_isMarkedEnd hκ hξ (h u hu)) R A
  · rintro Lp L0 Li ⟨h0, hi, φ, hφ, -, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, hrest⟩
    rw [linkClass_eq ⟨Lp, hlink Lp ⟨n, m, b, a, hp, hLp⟩⟩, linkClass_eq ⟨L0, hlink L0 h0⟩,
      linkClass_eq ⟨Li, hlink Li hi⟩]
    exact MarkedSkeinModule.mk_skeinTriple _ _ _ ⟨φ, hφ, ⟨n, m, b, a,
      isMarkedLinkParam_of_isMarkedEnd hκ hξ hp,
      hLp.trans (bandSystemSet_eq_bandSet_union_arcSet _ _).symm, hover, hunder⟩, hrest⟩
  · rintro L L' ⟨h, h', φ, hφ, -, hrest⟩
    rw [linkClass_eq ⟨L, hlink L h⟩, linkClass_eq ⟨L', hlink L' h'⟩]
    exact MarkedSkeinModule.mk_trivialUnion _ _ _ ⟨φ, hφ, hrest⟩

/-- **Narrow links.**  When the ends of a link over marked points are cut down to sub-arcs which
contain the marked points, sub-bands of the link with these ends have the same class. -/
theorem exists_linkClass_subRect_eq (hκ : IsEndCharts o B κ)
    (hξf : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ) (hξ : ∀ e, IsMarkedEnd B κ (ξ e))
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ b a) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ e, IsSubArcParam (ψ e)) (hm : ∀ e, ∃ t ∈ Icc (-1 : ℝ) 1, (ξ e (ψ e t)).1 ∈ B)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ ν, IsSubBandParam ξ (fun e t => ξ e (ψ e t)) a ν ∧
      linkClass o B R A (bandSet b ∪ arcSet (subRect a ν)) =
        linkClass o B R A (bandSet b ∪ arcSet a) := by
  choose i₀ i₁ hi using h.2.2.2.2.2.2.2.1
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  -- the sub-arcs
  set w : ℝ → ℝ := Real.smoothTransition with hw
  have hwI : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set χ : ℝ → Fin k → ℝ → ℝ := fun u e t => (1 - w u) * t + w u * ψ e t with hχd
  have hχ : ∀ u e, IsSubArcParam (χ u e) := fun u e => isSubArcParam_convex (hψ e) (hwI u)
  have hχm : ∀ u e, ∃ t ∈ Icc (-1 : ℝ) 1, (ξ e (χ u e t)).1 ∈ B := fun u e => by
    obtain ⟨t, ht, htB⟩ := hm e
    have h1 := (hψ e).strictMonoOn.monotoneOn (left_mem_Icc.2 (by norm_num)) ht ht.1
    have h2 := (hψ e).strictMonoOn.monotoneOn ht (right_mem_Icc.2 (by norm_num)) ht.2
    have h3 := (hψ e).2.2 ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (hχ u e).1.continuousOn (show ψ e t ∈ Icc (χ u e (-1)) (χ u e 1) from
        ⟨by simp only [hχd]; nlinarith [(hwI u).1, (hwI u).2, h3.1],
          by simp only [hχd]; nlinarith [(hwI u).1, (hwI u).2, h3.2]⟩)
    exact ⟨s, hs, by rwa [hst]⟩
  have hν : ∀ u, IsSubBandParam ξ (fun e t => ξ e (χ u e t)) a
      fun j => blendArcs (χ u (i₀ j)) (χ u (i₁ j)) := fun u =>
    isSubBandParam_blendArcs hξf hi (hχ u) fun _ _ _ => rfl
  have h1 : χ 1 = ψ := by
    funext e t
    simp [hχd, hw]
  have h0 : subRect a (fun j => blendArcs (χ 0 (i₀ j)) (χ 0 (i₁ j))) = a := by
    funext j q
    have : blendArcs (χ 0 (i₀ j)) (χ 0 (i₁ j)) q = q.2 := by
      simp only [blendArcs, hχd, hw, Real.smoothTransition.zero]
      ring
    rw [subRect, this]
  refine ⟨fun j => blendArcs (ψ (i₀ j)) (ψ (i₁ j)), h1 ▸ hν 1, ?_⟩
  have key := linkClass_eq_of_family (o := o) (B := B) (b := fun _ => b)
    (a := fun u => subRect a fun j => blendArcs (χ u (i₀ j)) (χ u (i₁ j)))
    ⟨fun i => ?_, fun j => ?_⟩ (fun u _ => isMarkedLinkParam_of_isMarkedEnd hκ (fun e =>
      (hξ e).comp hκ (hξf.1 e) (hχ u e) (hχm u e)) ((hν u).isRelLinkParam h hξf)) R A
  · rw [h0, h1] at key
    exact key.symm
  · exact (h.1.1 i).comp contDiff_snd.contMDiff
  · have hc : ∀ e (g : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ g → MapsTo g (univ ×ˢ bandRect) (Icc (-1) 1) →
        ContDiffOn ℝ ∞ (fun p => χ p.1 e (g p)) (univ ×ˢ bandRect) := fun e g hg hm =>
      have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => w p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      ((contDiff_const.sub hw').mul hg).contDiffOn.add
        (hw'.contDiffOn.mul ((hψ e).1.comp hg.contDiffOn hm))
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact (h.2.2.1 j).comp (contMDiffOn_iff_contDiffOn.2 (h2.contDiffOn.prodMk
      (((contDiff_const.sub h2).contDiffOn.mul
        (hc (i₀ j) _ h3.neg fun p hp => hneg _ hp.2.2).neg).add
        (h2.contDiffOn.mul (hc (i₁ j) _ h3 fun p hp => hp.2.2)))))
      fun p hp => ⟨hp.2.1, (hν p.1).mem j _ hp.2⟩

/-- **Changing heights.**  Moving the heights of the ends of a link to the standard heights does not
change its class. -/
theorem linkClass_image_standardHeights (hκ : IsEndCharts o B κ) {β : Fin k → Fin r}
    (hβ : Monotone β) {c : F → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
    (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) {H : Fin k → ℝ}
    (hH : IsIncreasing β H) {θ : Fin k → ℝ → ℝ} (hθ : ∀ e, IsSubArcParam (θ e))
    (hm : ∀ e, ∃ t ∈ Icc (-1 : ℝ) 1, θ e t = 0) {b : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (endArc κ β H θ) b a) (R : Type*) [CommRing R]
    (A : Rˣ) : linkClass o B R A (standardHeights β c H '' (bandSet b ∪ arcSet a)) =
      linkClass o B R A (bandSet b ∪ arcSet a) := by
  set φ : ℝ → ℝ := (exists_lineHeights k).choose (spreadHeights β H) with hφd
  obtain ⟨hs, hφ⟩ := (exists_lineHeights k).choose_spec
  obtain ⟨hd, htop, hbot, -⟩ := hφ _ (strictMono_spreadHeights hβ hH)
  have hφs : ContDiff ℝ ∞ φ := by
    rw [← contDiffOn_univ]
    exact hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ =>
      ⟨strictMono_spreadHeights hβ hH, trivial⟩
  set w : ℝ → ℝ := Real.smoothTransition with hw
  have hwI : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hconv : ∀ u y z, min y z ≤ (1 - w u) * y + w u * z := fun u y z => by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left y z) (sub_nonneg.2 (hwI u).2),
      mul_le_mul_of_nonneg_left (min_le_right y z) (hwI u).1]
  have hconv' : ∀ u y z, (1 - w u) * y + w u * z ≤ max y z := fun u y z => by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left y z) (sub_nonneg.2 (hwI u).2),
      mul_le_mul_of_nonneg_left (le_max_right y z) (hwI u).1]
  have hΘ : ∀ u, ∃ Θ : (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ),
      ⇑Θ = changeHeight (fun x => w u * (heightSpread H * c x))
        fun y => (1 - w u) * y + w u * φ y := fun u => by
    have h1 : ∀ y, 0 < deriv (fun y => (1 - w u) * y + w u * φ y) y := fun y => by
      rw [(((hasDerivAt_id' y).const_mul (1 - w u)).fun_add
        ((hφs.differentiable (by simp) y).hasDerivAt.const_mul (w u))).deriv, mul_one]
      exact (lt_min one_pos (hd y)).trans_le (by simpa only [mul_one] using hconv u 1 (deriv φ y))
    have h2 : Tendsto (fun y => (1 - w u) * y + w u * φ y) atTop atTop :=
      tendsto_atTop.2 fun z => by
        filter_upwards [eventually_ge_atTop z, htop.eventually_ge_atTop z] with y h3 h4
        exact (le_min h3 h4).trans (hconv u y (φ y))
    have h3 : Tendsto (fun y => (1 - w u) * y + w u * φ y) atBot atBot :=
      tendsto_atBot.2 fun z => by
        filter_upwards [eventually_le_atBot z, hbot.eventually_le_atBot z] with y h3 h4
        exact (hconv' u y (φ y)).trans (max_le h3 h4)
    obtain ⟨Θ, hΘ, -⟩ := exists_diffeomorph_changeHeight o
      (contMDiff_const.mul (contMDiff_const.mul hc))
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hφs)) h1 h2 h3
    exact ⟨Θ, hΘ⟩
  choose Θ hΘ using hΘ
  have hV : ∀ u e, ∀ t ∈ Icc (-1 : ℝ) 1, Θ u (endArc κ β H θ e t) =
      endArc κ β (fun e => (1 - w u) * (H e + w u * (heightSpread H * (β e : ℕ))) +
        w u * φ (H e + w u * (heightSpread H * (β e : ℕ)))) θ e t := fun u e t ht => by
    rw [hΘ, changeHeight, endArc, endArc, hc1 _ _ ((hθ e).2.2 ht)]
  have hsm : ∀ {s : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ → F × ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ p s →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q => Θ q.1 (p q)) s := fun hp => by
    simp only [hΘ, changeHeight]
    have h1 := contMDiff_fst.comp_contMDiffOn hp
    have hw' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => w q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have h2 := (contMDiff_snd.comp_contMDiffOn hp).add (hw'.contMDiff.contMDiffOn.mul
      ((contMDiffOn_const (c := heightSpread H)).mul (hc.comp_contMDiffOn h1)))
    exact h1.prodMk (((contDiff_const.sub hw').contMDiff.contMDiffOn.mul h2).add
      (hw'.contMDiff.contMDiffOn.mul (hφs.contMDiff.comp_contMDiffOn h2)))
  have key := linkClass_eq_of_family (o := o) (B := B) (b := fun u i p => Θ u (b i p))
    (a := fun u j p => Θ u (a j p)) ⟨fun i => contMDiffOn_univ.1
      (hsm ((h.1.1 i).comp contDiff_snd.contMDiff).contMDiffOn), fun j => hsm ((h.2.2.1 j).comp
        contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)⟩ (fun u _ =>
      isMarkedLinkParam_of_isMarkedEnd hκ (fun e => isMarkedEnd_endArc hκ _ (hθ e) (hm e))
        (h.image_diffeomorph (Θ u) (hV u))) R A
  have h0 : ⇑(Θ 0) = id := by
    funext p
    simp [hΘ, changeHeight, hw]
  have h1 : ⇑(Θ 1) = standardHeights β c H := by
    funext p
    simp [hΘ, changeHeight, hw, standardHeights, hφd]
  simp only [h0, h1, id] at key
  rw [image_union, ← bandSet_comp, ← arcSet_map]
  exact key.symm

end MixedLemmas.Skein
