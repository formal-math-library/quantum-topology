/-
Ambient thinning of the bands of a relative framed link.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Local
import Canon.Lemmas.Skein.Relative.AmbientFix
import Canon.Lemmas.Skein.Relative.FlatChart

/-!
# Ambient thinning of the bands of a relative framed link

The bands of a relative framed link of a region of a three-manifold are made narrower by an
ambient isotopy: every cross-section `t ↦ b i (s, t)`, `t ↦ a j (s, t)` is shrunk towards its
point on the centre line, by a factor which depends smoothly on the cross-section.  The isotopy
fixes every point of a given closed set `Z`, provided the cross-sections which are shrunk do
not meet `Z`; in particular the ends of the rectangles keep their full width.

The family of the narrowed links is a moving parametrised set in the sense of
`Skein.isotopyCarriesFixing_of_charts`; its flat charts are the flat charts of the link
(`Skein.IsRelLinkParam.exists_flatChart`), in which a narrower link is the same plane.

As an application the bands are made so narrow that the link misses a closed set `C` which its
centre lines miss: the cross-sections which meet `C` are shrunk, those which meet `Z` are not.

## Main results

* `Skein.IsRelLinkParam.isotopyCarriesFixing_narrow`: the link is carried to the link with the
  widths `wd`, by an ambient isotopy which fixes `Z`.
* `Skein.IsRelLinkParam.exists_diffeomorph_family_thin`: a family of diffeomorphisms which fix
  `Z` and move the link off `C`.
* `Skein.IsRelLinkParam.exists_diffeomorph_family_thin_region`: the case of the complement of
  the interior of the region, the boundary of the manifold and a closed set saturated by the
  cross-sections, as the ball of a skein relation.
-/

open scoped Manifold ContDiff Topology

open Set Function Metric

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] [ChartedSpace H W] in
/-- The bands of a parametrised relative framed link, as one map of the band index and the
parameters together, are continuous on the rectangles. -/
theorem continuousOn_sumElim (hb : ∀ i, Continuous (b i))
    (ha : ∀ j, ContinuousOn (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  rw [continuousOn_prod_of_discrete_left]
  rintro (i | j)
  · exact (hb i).continuousOn
  · refine (ha j).mono fun q hq => ?_
    exact hq.2

/-- **Narrowing by an ambient isotopy.**  Let `b`, `a` be the bands of a relative framed link of
a region of a Hausdorff three-manifold, `Z` a closed set, and `wd c s ∈ (0, 1]` widths depending
smoothly on the parameter `s` along the band `c`, with period `1` along the closed bands.
Suppose that `wd c s = 1` for the parameters `s ∈ [0, 1]` outside closed sets `S c`, that the
sets `S c` of the rectangles lie in the open interval `(0, 1)`, and that the cross-sections of
the band `c` at the parameters of `S c` do not meet `Z`.  Then the link is carried to the link
with the widths `wd`, cross-section by cross-section, by an ambient isotopy which fixes every
point of `Z` at all times. -/
theorem IsRelLinkParam.isotopyCarriesFixing_narrow (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) {Z : Set W} (hZ : IsClosed Z)
    {wd : Fin n ⊕ Fin m → ℝ → ℝ} (hwd : ∀ c, ContDiff ℝ ∞ (wd c)) (hwd0 : ∀ c s, 0 < wd c s)
    (hwd1 : ∀ c s, wd c s ≤ 1) (hper : ∀ i s, wd (Sum.inl i) (s + 1) = wd (Sum.inl i) s)
    {S : Fin n ⊕ Fin m → Set ℝ} (hS : ∀ c, IsClosed (S c))
    (hS1 : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S c → wd c s = 1)
    (hSr : ∀ j, S (Sum.inr j) ⊆ Ioo 0 1)
    (hSZ : ∀ c, ∀ s ∈ S c, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim b a c (s, t) ∉ Z) :
    IsotopyCarriesFixing I Z
      ((univ : Set (Fin n ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun x => Sum.elim b a x.1 x.2)
      (fun x => Sum.elim b a x.1 (x.2.1, wd x.1 x.2.1 * x.2.2)) := by
  -- the widths at the times
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ → Fin n ⊕ Fin m → ℝ → ℝ,
      lam = fun u c s => 1 - Real.smoothTransition u * (1 - wd c s) := ⟨_, rfl⟩
  have hlam_app : ∀ u c s, lam u c s = 1 - Real.smoothTransition u * (1 - wd c s) :=
    fun u c s => by rw [hlam]
  have hlam0 : ∀ u c s, 0 < lam u c s := fun u c s => by
    rw [hlam_app]
    have h1 := Real.smoothTransition.le_one u
    have h2 := Real.smoothTransition.nonneg u
    nlinarith [hwd0 c s, hwd1 c s]
  have hlam1 : ∀ u c s, lam u c s ≤ 1 := fun u c s => by
    rw [hlam_app]
    have h2 := Real.smoothTransition.nonneg u
    nlinarith [hwd1 c s]
  have hlamI : ∀ u c s, ∀ t ∈ Icc (-1 : ℝ) 1, lam u c s * t ∈ Icc (-1 : ℝ) 1 := by
    intro u c s t ht
    have h0 := hlam0 u c s
    have h1 := hlam1 u c s
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hlam_zero : ∀ c s, lam 0 c s = 1 := fun c s => by
    rw [hlam_app, Real.smoothTransition.zero]
    ring
  have hlam_one : ∀ c s, lam 1 c s = wd c s := fun c s => by
    rw [hlam_app, Real.smoothTransition.one]
    ring
  have hlam_sm : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => lam p.1 c p.2 := fun c => by
    rw [hlam]
    exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub ((hwd c).comp contDiff_snd)))
  have hlam_per : ∀ i u s (z : ℤ), lam u (Sum.inl i) (s + z) = lam u (Sum.inl i) s := by
    intro i u s z
    have hp : Function.Periodic (wd (Sum.inl i)) 1 := hper i
    have := (hp.int_mul z) s
    rw [hlam_app, hlam_app]
    simp only [mul_one] at this
    rw [this]
  have hlam_stat : ∀ u c, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S c → lam u c s = 1 := by
    intro u c s hs hsS
    rw [hlam_app, hS1 c s hs hsS]
    ring
  -- the parameters and the moving part
  obtain ⟨A, hAdef⟩ : ∃ A : Set ((Fin n ⊕ Fin m) × ℝ × ℝ),
      A = (univ : Set (Fin n ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : Set ((Fin n ⊕ Fin m) × ℝ × ℝ),
      A₁ = ⋃ c, ({c} : Set (Fin n ⊕ Fin m)) ×ˢ ((S c ∩ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨_, rfl⟩
  have hA : IsCompact A := by
    rw [hAdef]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hA₁ : IsCompact A₁ := by
    rw [hA₁def]
    exact isCompact_iUnion fun c =>
      isCompact_singleton.prod ((isCompact_Icc.inter_left (hS c)).prod isCompact_Icc)
  have hmemA : ∀ x : (Fin n ⊕ Fin m) × ℝ × ℝ,
      x ∈ A ↔ x.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.2 ∈ Icc (-1 : ℝ) 1 := by
    intro x
    rw [hAdef]
    simp only [mem_prod, mem_univ, true_and]
  have hmemA₁ : ∀ x : (Fin n ⊕ Fin m) × ℝ × ℝ,
      x ∈ A₁ ↔ x.2.1 ∈ S x.1 ∧ x.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.2 ∈ Icc (-1 : ℝ) 1 := by
    intro x
    rw [hA₁def]
    simp only [mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff]
    constructor
    · rintro ⟨c, rfl, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨x.1, rfl, ⟨h1, h2⟩, h3⟩
  have hA₁A : A₁ ⊆ A := fun x hx => (hmemA x).2 ((hmemA₁ x).1 hx).2
  -- the moving link
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → (Fin n ⊕ Fin m) × ℝ × ℝ → W,
      G = fun u x => Sum.elim b a x.1 (x.2.1, lam u x.1 x.2.1 * x.2.2) := ⟨_, rfl⟩
  have hGapp : ∀ u x, G u x = Sum.elim b a x.1 (x.2.1, lam u x.1 x.2.1 * x.2.2) :=
    fun u x => by rw [hGdef]
  have hbandc := continuousOn_sumElim (fun i => (h.1.1 i).continuous)
    fun j => (h.2.2.1 j).continuousOn
  have hGc : ContinuousOn (fun z : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ => G z.1 z.2) (univ ×ˢ A) := by
    have hlamc : Continuous fun z : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ => lam z.1 z.2.1 z.2.2.1 := by
      have h1 : Continuous fun y : (Fin n ⊕ Fin m) × ℝ × ℝ => lam y.2.1 y.1 y.2.2 :=
        continuous_prod_of_discrete_left.2 fun c => (hlam_sm c).continuous
      exact h1.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd.fst))
    have hmap : Continuous fun z : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ =>
        ((z.2.1, (z.2.2.1, lam z.1 z.2.1 z.2.2.1 * z.2.2.2)) : (Fin n ⊕ Fin m) × ℝ × ℝ) :=
      continuous_snd.fst.prodMk
        (continuous_snd.snd.fst.prodMk (hlamc.mul continuous_snd.snd.snd))
    have hcomp := hbandc.comp hmap.continuousOn (s := univ ×ˢ A) (by
      rintro z ⟨-, hz⟩
      have hz' := (hmemA z.2).1 hz
      exact ⟨mem_univ _, hz'.1, hlamI _ _ _ _ hz'.2⟩)
    refine hcomp.congr fun z _ => ?_
    rw [hGapp]
    rfl
  have hstat : ∀ x ∈ A, x ∉ A₁ → ∀ u ∈ Icc (0 : ℝ) 1, G u x = G 0 x := by
    intro x hx hx₁ u _
    have hx' := (hmemA x).1 hx
    have hns : x.2.1 ∉ S x.1 := fun hs => hx₁ ((hmemA₁ x).2 ⟨hs, hx'⟩)
    rw [hGapp, hGapp, hlam_stat u _ _ hx'.1 hns, hlam_stat 0 _ _ hx'.1 hns]
  have key : IsotopyCarriesFixing I Z A (G 0) (G 1) := by
    refine isotopyCarriesFixing_of_charts hA hA₁ hA₁A hGc hstat ?_
    rintro u₀ - ⟨c₀, s₀, t₀⟩ hx₀
    obtain ⟨hs₀S, hs₀, ht₀⟩ := (hmemA₁ _).1 hx₀
    have hs₀S : s₀ ∈ S c₀ := hs₀S
    have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hs₀
    have ht₀ : t₀ ∈ Icc (-1 : ℝ) 1 := ht₀
    have hq₀ : (s₀, lam u₀ c₀ s₀ * t₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hs₀, hlamI _ _ _ _ ht₀⟩
    obtain ⟨χ, κ, β, δ, -, hχinj, hχloc, hχZ, hκ, hβ, hχ0, hχβ, hκδ, hβeq, hsep⟩ :=
      h.exists_flatChart hE hZ c₀ hq₀ (fun j hj => hSr j (hj ▸ hs₀S))
        (hSZ c₀ s₀ hs₀S hs₀ _ (hlamI _ _ _ _ ht₀))
    have hκ1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (κ z.2).1 := (hκ.comp contDiff_snd).fst
    have hκ2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (κ z.2).2 := (hκ.comp contDiff_snd).snd
    have hnum : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => lam (u₀ + z.1) c₀ (κ z.2).1 :=
      (hlam_sm c₀).comp ((contDiff_const.add contDiff_fst).prodMk hκ1)
    have hden : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => lam u₀ c₀ (κ z.2).1 :=
      (hlam_sm c₀).comp (contDiff_const.prodMk hκ1)
    have hin : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
        ((κ z.2).1, lam (u₀ + z.1) c₀ (κ z.2).1 / lam u₀ c₀ (κ z.2).1 * (κ z.2).2) :=
      hκ1.prodMk ((hnum.div hden fun z => (hlam0 _ _ _).ne').mul hκ2)
    refine ⟨χ, fun z => β ((κ z.2).1,
      lam (u₀ + z.1) c₀ (κ z.2).1 / lam u₀ c₀ (κ z.2).1 * (κ z.2).2), hχinj, hχloc, hχZ,
      hβ.comp hin.contMDiff, fun p => ?_, ?_, ?_⟩
    · rw [hχβ p]
      simp only [add_zero]
      rw [div_self (hlam0 _ _ _).ne', one_mul]
    · rintro ⟨c, s, t⟩ hx hmem
      obtain ⟨hs, ht⟩ := (hmemA _).1 hx
      have hs : s ∈ Icc (0 : ℝ) 1 := hs
      have ht : t ∈ Icc (-1 : ℝ) 1 := ht
      rw [hGapp] at hmem
      obtain ⟨rfl, p, z, hp, hκp, hz⟩ := hsep c (s, lam u₀ c s * t) ⟨hs, hlamI _ _ _ _ ht⟩ hmem
      refine ⟨p, by rw [hGapp]; exact hp, fun u _ => ?_⟩
      have hper' : ∀ u', lam u' c (s + z) = lam u' c s := by
        intro u'
        rcases c with i | j
        · exact hlam_per i u' s z
        · rw [hz ⟨j, rfl⟩]
          simp
      have hκp1 : (κ p).1 = s + z := by rw [hκp]
      have hκp2 : (κ p).2 = lam u₀ c s * t := by rw [hκp]
      have e1 : u₀ + (u - u₀) = u := by ring
      have e2 : lam u c s / lam u₀ c s * (lam u₀ c s * t) = lam u c s * t := by
        field_simp [(hlam0 u₀ c s).ne']
      have hδ' : |s + z - s₀| < δ := by
        have := hκδ p
        rwa [hκp1] at this
      rw [hGapp]
      simp only [hκp1, hκp2, e1, hper', e2]
      rw [hβeq (s + z, lam u c s * t) hδ' (abs_le.2 (hlamI _ _ _ _ ht))]
      rcases c with i | j
      · exact (apply_add_int_of_periodic (h.1.2.1 i) z s _).symm
      · rw [hz ⟨j, rfl⟩]
        simp
    · rw [hχ0, hGapp]
  have e0 : ∀ x, G 0 x = Sum.elim b a x.1 x.2 := fun x => by
    rw [hGapp, hlam_zero, one_mul]
  have e1 : ∀ x, G 1 x = Sum.elim b a x.1 (x.2.1, wd x.1 x.2.1 * x.2.2) := fun x => by
    rw [hGapp, hlam_one]
  rw [← hAdef]
  exact (key.congr_left fun x _ => e0 x).congr_right fun x _ => e1 x

/-- **Thinning off a closed set.**  Let `b`, `a` be the bands of a relative framed link of a
region of a Hausdorff three-manifold, and `Z`, `C` closed sets.  Suppose that every
cross-section of a band which meets `Z` lies in `Z` and misses `C`, that the end points of the
centre lines of the rectangles lie in `Z`, and that the centre lines of the bands miss `C`.
Then there is a family of diffeomorphisms `Θ u` of the manifold, smooth in the time `u` and the
point together, which starts at the identity, fixes every point of `Z` at all times, and ends
at a diffeomorphism which moves the link off `C`: it makes the bands narrow where their
cross-sections meet `C`. -/
theorem IsRelLinkParam.exists_diffeomorph_family_thin (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) {Z C : Set W} (hZ : IsClosed Z) (hC : IsClosed C)
    (hcross : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Sum.elim b a c q ∈ Z →
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim b a c (q.1, t) ∈ Z ∧ Sum.elim b a c (q.1, t) ∉ C)
    (hend : ∀ j, a j (0, 0) ∈ Z ∧ a j (1, 0) ∈ Z)
    (hcore : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, Sum.elim b a c (s, 0) ∉ C) :
    ∃ Θ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ u, ∀ x ∈ Z, Θ u x = x) ∧
      Disjoint (Θ 1 '' (bandSet b ∪ arcSet a)) C := by
  classical
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrect0 : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨hs, h00⟩
  have hbandc := continuousOn_sumElim (fun i => (h.1.1 i).continuous)
    fun j => (h.2.2.1 j).continuousOn
  obtain ⟨A, hAdef⟩ : ∃ A : Set ((Fin n ⊕ Fin m) × ℝ × ℝ),
      A = (univ : Set (Fin n ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ⟨_, rfl⟩
  have hA : IsCompact A := by
    rw [hAdef]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hmemA : ∀ x : (Fin n ⊕ Fin m) × ℝ × ℝ,
      x ∈ A ↔ x.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.2 ∈ Icc (-1 : ℝ) 1 := by
    intro x
    rw [hAdef]
    simp only [mem_prod, mem_univ, true_and]
  rw [← hAdef] at hbandc
  -- the parameters of the points of the link in `C`
  obtain ⟨K, hKdef⟩ : ∃ K : Set ((Fin n ⊕ Fin m) × ℝ × ℝ),
      K = A ∩ (fun x => Sum.elim b a x.1 x.2) ⁻¹' C := ⟨_, rfl⟩
  have hmemK : ∀ x : (Fin n ⊕ Fin m) × ℝ × ℝ,
      x ∈ K ↔ x ∈ A ∧ Sum.elim b a x.1 x.2 ∈ C := fun x => by
    rw [hKdef]
    exact Iff.rfl
  have hK : IsCompact K := by
    rw [hKdef]
    exact hA.of_isClosed_subset (hbandc.preimage_isClosed_of_isClosed hA.isClosed hC)
      inter_subset_left
  -- a width below which no point of the link lies in `C`
  obtain ⟨ε, hε0, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      |t| ≤ ε → Sum.elim b a c (s, t) ∉ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hne
        (f := fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => |x.2.2|)
        (continuous_abs.comp continuous_snd.snd).continuousOn
      obtain ⟨hx₁A, hx₁C⟩ := (hmemK x₁).1 hx₁
      have hpos : 0 < |x₁.2.2| := by
        rw [abs_pos]
        intro h0
        refine hcore x₁.1 x₁.2.1 ((hmemA _).1 hx₁A).1 ?_
        have e : x₁.2 = (x₁.2.1, 0) := Prod.ext rfl h0
        rw [← e]
        exact hx₁C
      refine ⟨min 1 (|x₁.2.2| / 2), lt_min one_pos (half_pos hpos), min_le_left _ _,
        fun c s hs t ht hC' => ?_⟩
      have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
      have hmem : ((c, (s, t)) : (Fin n ⊕ Fin m) × ℝ × ℝ) ∈ K :=
        (hmemK _).2 ⟨(hmemA _).2 ⟨hs, abs_le.1 ht1⟩, hC'⟩
      have h1 : |x₁.2.2| ≤ |t| := isMinOn_iff.1 hmin _ hmem
      have h2 : |t| ≤ |x₁.2.2| / 2 := ht.trans (min_le_right _ _)
      linarith
    · refine ⟨1, one_pos, le_refl 1, fun c s hs t ht hC' => hne ⟨(c, (s, t)), ?_⟩⟩
      exact (hmemK _).2 ⟨(hmemA _).2 ⟨hs, abs_le.1 ht⟩, hC'⟩
  -- the points of the centre lines on the cross-sections which meet `C`
  obtain ⟨T, hTdef⟩ : ∃ T : Set W,
      T = (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 (x.2.1, 0)) '' K := ⟨_, rfl⟩
  have hT : IsCompact T := by
    rw [hTdef]
    refine hK.image_of_continuousOn ?_
    have hmap : Continuous fun x : (Fin n ⊕ Fin m) × ℝ × ℝ =>
        ((x.1, (x.2.1, (0 : ℝ))) : (Fin n ⊕ Fin m) × ℝ × ℝ) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const)
    exact hbandc.comp hmap.continuousOn fun x hx =>
      (hmemA _).2 ⟨((hmemA x).1 ((hmemK x).1 hx).1).1, h00⟩
  have hTZ : ∀ y ∈ T, y ∉ Z := by
    intro y hy hyZ
    rw [hTdef] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hxA, hxC⟩ := (hmemK x).1 hx
    have hx' := (hmemA x).1 hxA
    exact (hcross x.1 (x.2.1, 0) (hrect0 _ hx'.1) hyZ x.2.2 hx'.2).2 hxC
  -- a chart off `Z` and a bump function at every such point
  have key : ∀ y : T, ∃ (χ : E3 → W) (ρ : W → ℝ), Injective χ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ Disjoint (range χ) Z ∧ χ 0 = y ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ v : E3, ‖v‖ ≤ 1 → ρ (χ v) = 1) ∧ ∀ x, x ∉ χ '' closedBall 0 2 → ρ x = 0 := by
    rintro ⟨y, hy⟩
    have hyZ := hTZ y hy
    rw [hTdef] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := (hmemA x).1 ((hmemK x).1 hx).1
    have hIoo : ∀ j, x.1 = Sum.inr j → x.2.1 ∈ Ioo (0 : ℝ) 1 := by
      intro j hj
      have hyZ' : a j (x.2.1, 0) ∉ Z := by
        have e : Sum.elim b a x.1 (x.2.1, 0) = a j (x.2.1, 0) := by rw [hj, Sum.elim_inr]
        rw [← e]
        exact hyZ
      refine ⟨lt_of_le_of_ne hx'.1.1 fun h0 => hyZ' ?_, lt_of_le_of_ne hx'.1.2 fun h1 => hyZ' ?_⟩
      · rw [← h0]
        exact (hend j).1
      · rw [h1]
        exact (hend j).2
    obtain ⟨χ, κ, β, δ, -, hχinj, hχloc, hχZ, -, -, hχ0, -⟩ :=
      h.exists_flatChart hE hZ x.1 (hrect0 _ hx'.1) hIoo hyZ
    obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := exists_contMDiff_chartBump (I := I) hχinj hχloc
    exact ⟨χ, ρ, hχinj, hχloc, hχZ, hχ0, hρ1, hρ2, hρ3, hρ4⟩
  choose χ ρ hχinj hχloc hχZ hχ0 hρs hρ01 hρ1 hρ0 using key
  obtain ⟨t, ht⟩ := hT.elim_nhds_subcover' (fun y hy => χ ⟨y, hy⟩ '' ball 0 1)
    (fun y hy => ((hχloc ⟨y, hy⟩).isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, hχ0 ⟨y, hy⟩⟩)
  -- a function which is `1` on these points and `0` off a closed set `K'` which misses `Z`
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : W → ℝ, ψ = fun x => 1 - ∏ y ∈ t, (1 - ρ y x) := ⟨_, rfl⟩
  have hψapp : ∀ x, ψ x = 1 - ∏ y ∈ t, (1 - ρ y x) := fun x => by rw [hψdef]
  have hψs : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := by
    rw [hψdef]
    exact contMDiff_const.sub
      (contMDiff_finsetProd fun y _ => contMDiff_const.sub (hρs y))
  have hψ01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := by
    intro x
    rw [hψapp]
    have h1 : 0 ≤ ∏ y ∈ t, (1 - ρ y x) :=
      Finset.prod_nonneg fun y _ => sub_nonneg.2 (hρ01 y x).2
    have h2 : ∏ y ∈ t, (1 - ρ y x) ≤ 1 :=
      Finset.prod_le_one (fun y _ => sub_nonneg.2 (hρ01 y x).2)
        fun y _ => by linarith [(hρ01 y x).1]
    exact ⟨by linarith, by linarith⟩
  have hψT : ∀ x ∈ T, ψ x = 1 := by
    intro x hx
    obtain ⟨y, hyt, v, hv, rfl⟩ := mem_iUnion₂.1 (ht hx)
    have h0 : ∏ y' ∈ t, (1 - ρ y' (χ y v)) = 0 :=
      Finset.prod_eq_zero hyt (by rw [hρ1 y v (mem_ball_zero_iff.1 hv).le, sub_self])
    rw [hψapp, h0, sub_zero]
  obtain ⟨K', hK'def⟩ : ∃ K' : Set W, K' = ⋃ y ∈ t, χ y '' closedBall 0 2 := ⟨_, rfl⟩
  have hK'c : IsClosed K' := by
    rw [hK'def]
    exact (t.isCompact_biUnion fun y _ =>
      (isCompact_closedBall 0 2).image (hχloc y).contMDiff.continuous).isClosed
  have hK'Z : ∀ x ∈ K', x ∉ Z := by
    intro x hx hxZ
    rw [hK'def] at hx
    obtain ⟨y, -, v, -, rfl⟩ := mem_iUnion₂.1 hx
    exact Set.disjoint_left.1 (hχZ y) (mem_range_self v) hxZ
  have hψ0 : ∀ x, x ∉ K' → ψ x = 0 := by
    intro x hx
    have h1 : ∏ y ∈ t, (1 - ρ y x) = 1 := Finset.prod_eq_one fun y hy => by
      rw [hρ0 y x fun hv => hx (by rw [hK'def]; exact mem_iUnion₂.2 ⟨y, hy, hv⟩), sub_zero]
    rw [hψapp, h1, sub_self]
  -- the parameters of the cross-sections whose centre points lie in `K'`
  have hcorec : ∀ j, ContinuousOn (fun s : ℝ => a j (s, 0)) (Icc (0 : ℝ) 1) := fun j =>
    (h.2.2.1 j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => hrect0 s hs
  obtain ⟨S, hSdef⟩ : ∃ S : Fin n ⊕ Fin m → Set ℝ,
      S = Sum.elim (fun i => {s | b i (s, 0) ∈ K'})
        (fun j => Icc (0 : ℝ) 1 ∩ (fun s => a j (s, 0)) ⁻¹' K') := ⟨_, rfl⟩
  have hSc : ∀ c, IsClosed (S c) := by
    rw [hSdef]
    rintro (i | j)
    · exact hK'c.preimage ((h.1.1 i).continuous.comp (continuous_id.prodMk continuous_const))
    · exact (hcorec j).preimage_isClosed_of_isClosed isClosed_Icc hK'c
  have hSmem : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ S c → Sum.elim b a c (s, 0) ∈ K' := by
    rw [hSdef]
    rintro (i | j) s - hs
    · exact hs
    · exact hs.2
  have hSr : ∀ j, S (Sum.inr j) ⊆ Ioo 0 1 := by
    intro j s hs
    rw [hSdef] at hs
    obtain ⟨hs01, hsK⟩ := hs
    have hsK : a j (s, 0) ∈ K' := hsK
    refine ⟨lt_of_le_of_ne hs01.1 fun h0 => hK'Z _ hsK ?_,
      lt_of_le_of_ne hs01.2 fun h1 => hK'Z _ hsK ?_⟩
    · rw [← h0]
      exact (hend j).1
    · rw [h1]
      exact (hend j).2
  -- the cut-off along the bands
  obtain ⟨ψ', hψ'def⟩ : ∃ ψ' : Fin n ⊕ Fin m → ℝ → ℝ,
      ψ' = Sum.elim (fun i s => ψ (b i (s, 0)))
        (fun j s => if s ∈ Icc (0 : ℝ) 1 then ψ (a j (s, 0)) else 0) := ⟨_, rfl⟩
  have hψ'eq : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ψ' c s = ψ (Sum.elim b a c (s, 0)) := by
    rw [hψ'def]
    rintro (i | j) s hs
    · rfl
    · simp only [Sum.elim_inr]
      rw [if_pos hs]
  have hψ'01 : ∀ c s, ψ' c s ∈ Icc (0 : ℝ) 1 := by
    rw [hψ'def]
    rintro (i | j) s
    · exact hψ01 _
    · simp only [Sum.elim_inr]
      split_ifs
      · exact hψ01 _
      · exact ⟨le_refl 0, zero_le_one⟩
  have hψ'0 : ∀ c s, s ∉ S c → ψ' c s = 0 := by
    rw [hψ'def, hSdef]
    rintro (i | j) s hs
    · exact hψ0 _ hs
    · simp only [Sum.elim_inr] at hs ⊢
      split_ifs with h01
      · exact hψ0 _ fun hK => hs ⟨h01, hK⟩
      · rfl
  have hψ's : ∀ c, ContDiff ℝ ∞ (ψ' c) := by
    rintro (i | j)
    · have e : ψ' (Sum.inl i) = fun s => ψ (b i (s, 0)) := by rw [hψ'def, Sum.elim_inl]
      rw [e]
      exact contMDiff_iff_contDiff.1
        (hψs.comp ((h.1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff))
    · rw [contDiff_iff_contDiffAt]
      intro s₀
      by_cases hs₀ : s₀ ∈ Ioo (0 : ℝ) 1
      · have hev : ψ' (Sum.inr j) =ᶠ[𝓝 s₀] fun s => ψ (a j (s, 0)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
          exact hψ'eq (Sum.inr j) s ⟨hs.1.le, hs.2.le⟩
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        have hrect : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) :=
          prod_mem_nhds (Icc_mem_nhds hs₀.1 hs₀.2) (Icc_mem_nhds (by norm_num) (by norm_num))
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (s₀, 0) := (h.2.2.1 j).contMDiffAt hrect
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s₀ :=
          (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
        exact contMDiffAt_iff_contDiffAt.1 (hψs.contMDiffAt.comp s₀ (h1.comp s₀ h2))
      · have hs₀S : s₀ ∉ S (Sum.inr j) := fun hs => hs₀ (hSr j hs)
        have hev : ψ' (Sum.inr j) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [(hSc (Sum.inr j)).isOpen_compl.mem_nhds hs₀S] with s hs
          exact hψ'0 _ s hs
        exact contDiffAt_const.congr_of_eventuallyEq hev
  -- the widths
  obtain ⟨wd, hwddef⟩ : ∃ wd : Fin n ⊕ Fin m → ℝ → ℝ,
      wd = fun c s => 1 - (1 - ε) * ψ' c s := ⟨_, rfl⟩
  have hwdapp : ∀ c s, wd c s = 1 - (1 - ε) * ψ' c s := fun c s => by rw [hwddef]
  have hwd0 : ∀ c s, 0 < wd c s := fun c s => by
    rw [hwdapp]
    nlinarith [(hψ'01 c s).1, (hψ'01 c s).2]
  have hwd1 : ∀ c s, wd c s ≤ 1 := fun c s => by
    rw [hwdapp]
    nlinarith [(hψ'01 c s).1, (hψ'01 c s).2]
  have hcarry := h.isotopyCarriesFixing_narrow hE hZ (wd := wd) (S := S)
    (fun c => by
      rw [hwddef]
      exact contDiff_const.sub (contDiff_const.mul (hψ's c)))
    hwd0 hwd1
    (fun i s => by
      have e : ψ' (Sum.inl i) (s + 1) = ψ' (Sum.inl i) s := by
        rw [hψ'def]
        simp only [Sum.elim_inl]
        rw [h.1.2.1 i s 0]
      rw [hwdapp, hwdapp, e])
    hSc
    (fun c s _ hs => by
      rw [hwdapp, hψ'0 c s hs]
      ring)
    hSr
    (fun c s hsS hs t ht hZ' =>
      hK'Z _ (hSmem c s hs hsS) (hcross c (s, t) ⟨hs, ht⟩ hZ' 0 h00).1)
  obtain ⟨Θ, hΘ, hΘ0, hΘZ, hΘA⟩ := hcarry.exists_diffeomorph_family
  refine ⟨Θ, hΘ, hΘ0, hΘZ, ?_⟩
  -- the narrow link misses `C`
  have hmiss : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim b a c (s, wd c s * t) ∉ C := by
    intro c s hs t ht
    have hwt : wd c s * t ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [ht.1, hwd0 c s, hwd1 c s], by nlinarith [ht.2, hwd0 c s, hwd1 c s]⟩
    by_cases hex : ∃ t' ∈ Icc (-1 : ℝ) 1, Sum.elim b a c (s, t') ∈ C
    · obtain ⟨t', ht', hC'⟩ := hex
      have hK' : ((c, (s, t')) : (Fin n ⊕ Fin m) × ℝ × ℝ) ∈ K :=
        (hmemK _).2 ⟨(hmemA _).2 ⟨hs, ht'⟩, hC'⟩
      have hT' : Sum.elim b a c (s, 0) ∈ T := by
        rw [hTdef]
        exact ⟨_, hK', rfl⟩
      have hw : wd c s = ε := by
        rw [hwdapp, hψ'eq c s hs, hψT _ hT']
        ring
      rw [hw]
      refine hεC c s hs _ ?_
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_of_le_one_right hε0.le (abs_le.2 ht)
    · push Not at hex
      exact hex _ hwt
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have e : b i (s, t) = b i (Int.fract s, t) := by
      have h1 := apply_add_int_of_periodic (h.1.2.1 i) ⌊s⌋ (Int.fract s) t
      rwa [Int.fract_add_floor] at h1
    have h2 : Θ 1 (b i (Int.fract s, t)) =
        b i (Int.fract s, wd (Sum.inl i) (Int.fract s) * t) :=
      hΘA ((Sum.inl i, (Int.fract s, t)) : (Fin n ⊕ Fin m) × ℝ × ℝ)
        ⟨mem_univ _, hfr, abs_le.1 ht⟩
    rw [e, h2]
    exact hmiss (Sum.inl i) _ hfr t (abs_le.1 ht)
  · have h2 : Θ 1 (a j (s, t)) = a j (s, wd (Sum.inr j) s * t) :=
      hΘA ((Sum.inr j, (s, t)) : (Fin n ⊕ Fin m) × ℝ × ℝ)
        ⟨mem_univ _, ⟨hs0, hs1⟩, abs_le.1 ht⟩
    rw [h2]
    exact hmiss (Sum.inr j) s ⟨hs0, hs1⟩ t (abs_le.1 ht)

/-- **Thinning off a closed set inside a region.**  Let `b`, `a` be the bands of a relative
framed link of a region `N` of a Hausdorff three-manifold, `B` a closed set such that every
cross-section of a band which meets `B` lies in `B`, and `C` a closed set which misses `B`, the
centre lines of the bands and the ends of the rectangles.  Then there is a family of
diffeomorphisms `Θ u` of the manifold, smooth in the time `u` and the point together, which
starts at the identity, fixes at all times every point outside the interior of `N`, every
boundary point of the manifold and every point of `B`, and ends at a diffeomorphism which moves
the link off `C`. -/
theorem IsRelLinkParam.exists_diffeomorph_family_thin_region (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) {B C : Set W} (hB : IsClosed B) (hC : IsClosed C)
    (hBC : Disjoint B C)
    (hBcross : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Sum.elim b a c q ∈ B →
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim b a c (q.1, t) ∈ B)
    (hcore : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, Sum.elim b a c (s, 0) ∉ C)
    (hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) ∉ C ∧ a j (1, t) ∉ C) :
    ∃ Θ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ u, ∀ x ∈ (interior N)ᶜ ∪ I.boundary W ∪ B, Θ u x = x) ∧
      Disjoint (Θ 1 '' (bandSet b ∪ arcSet a)) C := by
  have hZ : IsClosed ((interior N)ᶜ ∪ I.boundary W ∪ B) :=
    (isOpen_interior.isClosed_compl.union
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))).union hB
  have hregion : ∀ x ∈ regionBoundary I N, x ∈ (interior N)ᶜ ∪ I.boundary W ∪ B := fun x hx =>
    Or.inl (regionBoundary_subset_of_fixing subset_union_left subset_union_right hx)
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the ends of the rectangles
  have hendc : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (q.1, t) ∈ (interior N)ᶜ ∪ I.boundary W ∪ B ∧
        a j (q.1, t) ∉ C := by
    intro j q hq h01 t ht
    have hrb : a j (q.1, t) ∈ regionBoundary I N :=
      (h.2.2.2.2.2.2.1 j (q.1, t) ⟨hq.1, ht⟩).2.2 h01
    refine ⟨hregion _ hrb, ?_⟩
    rcases h01 with h0 | h1
    · rw [h0]
      exact (hends j t ht).1
    · rw [h1]
      exact (hends j t ht).2
  refine h.exists_diffeomorph_family_thin hE hZ hC ?_ (fun j => ?_) hcore
  · intro c q hq hZq t ht
    rcases hZq with (hZq | hZq) | hZq
    · rcases c with i | j
      · exact absurd (h.2.1 i q.1 q.2 (abs_le.2 hq.2)) hZq
      · have hN := h.2.2.2.2.2.2.1 j q hq
        exact hendc j q hq (hN.2.1 (Or.inl ⟨subset_closure hN.1, hZq⟩)) t ht
    · rcases c with i | j
      · exact absurd hZq ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (h.1.2.2.2.2 i q.1 q.2 (abs_le.2 hq.2)))
      · have hN := h.2.2.2.2.2.2.1 j q hq
        exact hendc j q hq (hN.2.1 (Or.inr ⟨hN.1, hZq⟩)) t ht
    · have hmem := hBcross c q hq hZq t ht
      exact ⟨Or.inr hmem, fun hC' => Set.disjoint_left.1 hBC hmem hC'⟩
  · exact ⟨hregion _ ((h.2.2.2.2.2.2.1 j (0, 0) ⟨⟨le_refl 0, zero_le_one⟩, h00⟩).2.2
        (Or.inl rfl)),
      hregion _ ((h.2.2.2.2.2.2.1 j (1, 0) ⟨⟨zero_le_one, le_refl 1⟩, h00⟩).2.2 (Or.inr rfl))⟩

end Skein
