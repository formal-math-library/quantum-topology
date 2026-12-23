import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandClimb
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Banded
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Cleared
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GeneralPosition

/-!
# Banded sheets

A turning sheet with a straight band is cleared off the band and then made to climb in it on
chosen sides of the sutures: all its shifts are banded in the band of half the width.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_banded`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {δ : ℝ}

private theorem exp_two_pi_add_intCast (a : ℝ) (n : ℤ) :
    Circle.exp (2 * π * (a + n)) = Circle.exp (2 * π * a) :=
  Circle.exp_eq_exp.2 ⟨n, by ring⟩

private theorem exp_two_pi_intCast (n : ℤ) : Circle.exp (2 * π * (n : ℝ)) = 1 :=
  Circle.exp_eq_one.2 ⟨n, by ring⟩

/-- The chart of a band restricts to thinner bands. -/
theorem IsBandChart.mono {e : N × ℝ → N} (he : P.IsBandChart δ e) {δ' : ℝ} (h : δ' ≤ δ) :
    P.IsBandChart δ' e := by
  have hI : Icc (-δ') δ' ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg h) h
  refine ⟨he.continuousOn.mono (prod_mono le_rfl hI), ⟨fun p hp => ?_,
    he.bijOn.injOn.mono (prod_mono le_rfl hI), fun z hz => ?_⟩,
    fun x hx t ht => he.sign x hx t (hI ht), he.zero⟩
  · exact ⟨(he.bijOn.mapsTo ⟨hp.1, hI hp.2⟩).1, abs_le.2 (he.sign _ hp.1 _ (hI hp.2) ▸ hp.2)⟩
  · obtain ⟨p, hp, rfl⟩ := he.bijOn.surjOn (show z ∈ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} from
      ⟨hz.1, hz.2.trans h⟩)
    exact ⟨p, ⟨hp.1, abs_le.1 (he.sign _ hp.1 _ hp.2 ▸ hz.2)⟩, rfl⟩

/-- A map that agrees with a straight one in a thinner band is straight there. -/
private theorem IsStraight.mono_of_eqOn (hs : P.IsStraight φ δ) {ψ : N → ℂ} {δ' : ℝ}
    (h0 : 0 < δ') (h : δ' ≤ δ) (he : EqOn ψ φ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ'}) :
    P.IsStraight ψ δ' := by
  obtain ⟨-, hδ1, U, e, hU, hSU, hc, hbij, hfib⟩ := hs
  have hI : Icc (-δ') δ' ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg h) h
  refine ⟨h0, h.trans hδ1, U, e, hU, hSU, hc, ⟨fun p hp => ?_,
    hbij.injOn.mono (prod_mono le_rfl hI), fun z hz => ?_⟩, fun x hx t ht => ?_⟩
  · exact ⟨(hbij.mapsTo ⟨hp.1, hI hp.2⟩).1, abs_le.2 ((hfib _ hp.1 _ (hI hp.2)).1 ▸ hp.2)⟩
  · obtain ⟨p, hp, rfl⟩ := hbij.surjOn (show z ∈ {x | P.height x = 0 ∧ |P.sign x| ≤ δ} from
      ⟨hz.1, hz.2.trans h⟩)
    exact ⟨p, ⟨hp.1, abs_le.1 ((hfib _ hp.1 _ hp.2).1 ▸ hz.2)⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := hfib x hx t (hI ht)
    refine ⟨h1, ?_⟩
    rw [he ⟨(hbij.mapsTo ⟨hx, hI ht⟩).1, by rw [h1]; exact abs_le.2 ht⟩,
      he ⟨hx.1, by rw [hx.2, abs_zero]; exact h0.le⟩, h2]

variable [T2Space N]

/-- A map that is constant on the fibres between the strips has no part off the thinner band to
clear, if there is none off the wider. -/
private theorem not_border_of_cleared {e : N × ℝ → N} (he : P.IsBandChart δ e) (hδ : 0 < δ)
    (hfib : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ (e (x, t)) = φ x) {d : N → ℝ} {φ' : N → ℂ}
    (hfar : ∀ y ∈ P.edge, δ / 4 ≤ |P.sign y| →
      φ' y = φ y * (Circle.exp (2 * π * d y) : ℂ))
    (hmid : ∀ y ∈ P.edge, δ / 8 ≤ |P.sign y| → |P.sign y| ≤ δ / 4 → φ' y = φ y)
    (hint : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → |P.sign x| ≤ δ / 2 →
      ∃ n : ℤ, ∀ᶠ y in 𝓝 x, d y = n)
    (hcl : ∀ W ⊆ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}, ∀ s : ℝ,
      (∀ x ∈ W, W ∈ 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x) → (closure W \ W).Nonempty →
      (∀ x ∈ closure W \ W, δ / 2 < |P.sign x|) →
      ¬ ∀ x ∈ closure W \ W, φ x * (Circle.exp (2 * π * d x) : ℂ) = 1 ∧
        ∀ᶠ y in 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x,
          y ∈ W ↔ 0 < s * (φ y * (Circle.exp (2 * π * d y) : ℂ)).im)
    {W : Set N} (hWX : W ⊆ {y | y ∈ P.edge ∧ δ / 8 ≤ |P.sign y|}) (s : ℝ)
    (hW : ∀ x ∈ W, W ∈ 𝓝[{y | y ∈ P.edge ∧ δ / 8 ≤ |P.sign y|}] x)
    (hne : (closure W \ W).Nonempty) (hF : ∀ x ∈ closure W \ W, δ / 4 < |P.sign x|) :
    ¬ ∀ x ∈ closure W \ W, φ' x = 1 ∧
      ∀ᶠ y in 𝓝[{y | y ∈ P.edge ∧ δ / 8 ≤ |P.sign y|}] x, y ∈ W ↔ 0 < s * (φ' y).im := by
  set X' := {y | y ∈ P.edge ∧ δ / 8 ≤ |P.sign y|}
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  set B := {x | x ∈ P.edge ∧ |P.sign x| ≤ δ}
  intro hall
  have hX'c : IsClosed X' :=
    P.isCompact_edge.isClosed.inter (isClosed_le continuous_const P.continuous_sign.abs)
  have hXc : IsClosed X :=
    P.isCompact_edge.isClosed.inter (isClosed_le continuous_const P.continuous_sign.abs)
  have hXX' : X ⊆ X' := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have hcW : closure W ⊆ X' := closure_minimal hWX hX'c
  obtain ⟨O, hO, hOW⟩ : ∃ O, IsOpen O ∧ W = X' ∩ O := by
    choose! O hOo hxO hOs using fun x hx => mem_nhdsWithin.1 (hW x hx)
    exact ⟨⋃ x ∈ W, O x, isOpen_biUnion hOo, Subset.antisymm
      (fun y hy => ⟨hWX hy, mem_iUnion₂.2 ⟨y, hy, hxO y hy⟩⟩) fun y ⟨hy, hyO⟩ => by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyO
        exact hOs x hx ⟨hyx, hy⟩⟩
  have hFc : IsClosed (closure W \ W) := by
    rw [show closure W \ W = closure W ∩ Oᶜ from Set.ext fun y =>
      ⟨fun h => ⟨h.1, fun hyO => h.2 (hOW ▸ ⟨hcW h.1, hyO⟩)⟩,
        fun h => ⟨h.1, fun hy => h.2 (hOW.subset hy).2⟩⟩]
    exact isClosed_closure.inter hO.isClosed_compl
  -- the border is beyond the strips
  have hfar' : ∀ x ∈ closure W \ W, δ / 2 < |P.sign x| := by
    by_contra! hcon
    obtain ⟨x₀, hx₀, hx₀t⟩ := hcon
    have hx₀X := hcW hx₀.1
    have hxB : x₀ ∈ B := ⟨hx₀X.1, by linarith⟩
    obtain ⟨⟨y₀, t₀⟩, ⟨hy₀, ht₀⟩, he₀⟩ := he.bijOn.surjOn hxB
    have : Nonempty N := ⟨x₀⟩
    set p := invFunOn e (P.sutures ×ˢ Icc (-δ) δ)
    have hp : ContinuousOn p B := (continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc)
      he.continuousOn he.bijOn.injOn).mono he.bijOn.surjOn
    obtain ⟨a, b, hab, ht₁, htI, hend⟩ : ∃ a b : ℝ, a ≤ b ∧ t₀ ∈ Icc a b ∧
        (∀ t ∈ Icc a b, δ / 4 ≤ |t| ∧ |t| ≤ δ / 2) ∧ ∃ t ∈ Icc a b, |t| = δ / 4 := by
      have hs : P.sign x₀ = t₀ := by rw [← he₀]; exact he.sign y₀ hy₀ t₀ ht₀
      have h4 := hs ▸ hF x₀ hx₀
      rw [hs] at hx₀t
      obtain ⟨h5, h6⟩ := abs_le.1 hx₀t
      rcases lt_abs.1 h4 with h | h
      · exact ⟨δ / 4, δ / 2, by linarith, ⟨h.le, h6⟩, fun t ht =>
          ⟨le_abs.2 (.inl ht.1), abs_le.2 ⟨by linarith [ht.1], ht.2⟩⟩,
          δ / 4, ⟨le_rfl, by linarith⟩, abs_of_pos (by linarith)⟩
      · exact ⟨-(δ / 2), -(δ / 4), by linarith, ⟨h5, by linarith⟩, fun t ht =>
          ⟨le_abs.2 (.inr (by linarith [ht.2])), abs_le.2 ⟨ht.1, by linarith [ht.2]⟩⟩,
          -(δ / 4), ⟨by linarith, le_rfl⟩, by rw [abs_neg]; exact abs_of_pos (by linarith)⟩
    have hIB : ∀ t ∈ Icc a b, t ∈ Icc (-δ) δ := fun t ht =>
      abs_le.1 (by linarith [(htI t ht).2])
    have hcont : ContinuousOn (fun t => e (y₀, t)) (Icc a b) :=
      he.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hy₀, hIB t ht⟩
    set A : Set (Icc a b) := {t | e (y₀, (t : ℝ)) ∈ closure W \ W}
    have hAc : IsClosed A := hFc.preimage hcont.domRestrict
    have hAo : IsOpen A := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro ⟨t, ht⟩ (hz : e (y₀, t) ∈ closure W \ W)
      set z := e (y₀, t)
      have hzB : z ∈ B := he.bijOn.mapsTo (mk_mem_prod hy₀ (hIB t ht))
      have hzt : P.sign z = t := he.sign y₀ hy₀ t (hIB t ht)
      obtain ⟨hz1, hzev⟩ := hall z hz
      obtain ⟨n, hn⟩ := hint z hzB.1 (hzt.symm ▸ (htI t ht).1) (hzt.symm ▸ (htI t ht).2)
      have hzφ : ∀ᶠ w in 𝓝[X'] z, φ' w = φ w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with w hw hwX
        rcases le_or_gt |P.sign w| (δ / 4) with h | h
        · exact hmid w hwX.1 hwX.2 h
        · rw [hfar w hwX.1 h.le, show d w = n from hw, exp_two_pi_intCast, Circle.coe_one,
            mul_one]
      obtain ⟨O', hO's, hO', hzO'⟩ :=
        _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hzev.and hzφ))
      have hpz : p z = (y₀, t) :=
        he.bijOn.injOn.leftInvOn_invFunOn (mk_mem_prod hy₀ (hIB t ht))
      have hg : ContinuousOn (fun q : N × ℝ => e ((p q.1).1, q.2)) (B ×ˢ Icc a b) :=
        he.continuousOn.comp ((continuous_fst.comp_continuousOn
          (hp.comp continuous_fst.continuousOn fun q hq => hq.1)).prodMk
            continuous_snd.continuousOn) fun q hq =>
          ⟨(invFunOn_mem (he.bijOn.surjOn hq.1)).1, hIB _ hq.2⟩
      have hgz := hg (z, t) ⟨hzB, ht⟩
      have hev : ∀ᶠ q in 𝓝[B] z ×ˢ 𝓝[Icc a b] t, e ((p q.1).1, q.2) ∈ O' := by
        rw [← nhdsWithin_prod_eq]
        refine hgz.eventually (hO'.mem_nhds ?_)
        simpa [hpz] using hzO'
      obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hev
      refine mem_of_superset (preimage_coe_mem_nhds_subtype.2 hpb) ?_
      rintro ⟨t', ht'⟩ (hb' : pb t')
      have hmemX : ∀ w ∈ B, e ((p w).1, t') ∈ X' := fun w hw => by
        have hm := (invFunOn_mem (he.bijOn.surjOn hw)).1
        exact ⟨(he.bijOn.mapsTo (mk_mem_prod hm (hIB t' ht'))).1,
          by rw [he.sign _ hm t' (hIB t' ht')]; linarith [(htI t' ht').1]⟩
      have hconst : ∀ w ∈ B, φ (e ((p w).1, t')) = φ w := fun w hw => by
        have hm := invFunOn_mem (he.bijOn.surjOn hw)
        rw [hfib _ hm.1 t' (hIB t' ht')]
        conv_rhs => rw [← invFunOn_eq (he.bijOn.surjOn hw)]
        exact (hfib _ hm.1 _ hm.2).symm
      refine ⟨?_, fun hW' => ?_⟩
      · have : (𝓝[W] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.1
        have hWB : ∀ᶠ w in 𝓝[W] z, w ∈ B := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds
              (show |P.sign z| < δ by rw [hzt]; linarith [(htI t ht).2]))] with w hw hws
          exact ⟨(hWX hw).1, (show |P.sign w| < δ from hws).le⟩
        have hWB' : 𝓝[W] z ≤ 𝓝[B] z := nhdsWithin_le_of_mem hWB
        have htend : Tendsto (fun w => e ((p w).1, t')) (𝓝[W] z) (𝓝 (e (y₀, t'))) := by
          have h := (hg.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun w hw => (⟨hw, ht'⟩ : (w, t') ∈ B ×ˢ Icc a b))) z hzB
          have h' := h.tendsto.mono_left hWB'
          simpa [hpz, Function.comp_def] using h'
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [hWB, self_mem_nhdsWithin, hWB' hpa,
          mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hzO')] with w hwB hwW hwa hwO
        obtain ⟨h1, h2⟩ := hO's w hwO (hWX hwW)
        obtain ⟨h3, h4⟩ := hO's _ (hpab hwa hb') (hmemX w hwB)
        rw [h3, h4, hconst w hwB, ← h2]
        exact h1.1 hwW
      · have hzX := hcW hz.1
        obtain ⟨h3, h4⟩ := hO's (e ((p z).1, t')) (hpab (hpa.self_of_nhdsWithin hzB) hb')
          (hmemX z hzB)
        rw [h4, hconst z hzB, ← (hO's z hzO' hzX).2, hz1, Complex.one_im, mul_zero, hpz] at h3
        exact lt_irrefl _ (h3.1 hW')
    have : PreconnectedSpace (Icc a b) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hA := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨⟨t₀, ht₁⟩, by
      show e (y₀, t₀) ∈ closure W \ W
      rw [he₀]; exact hx₀⟩
    obtain ⟨t, ht, habs⟩ := hend
    have h := hF _ (show (⟨t, ht⟩ : Icc a b) ∈ A from hA ▸ mem_univ _)
    rw [he.sign y₀ hy₀ t (hIB t ht), habs] at h
    exact lt_irrefl _ h
  have hsub : closure (W ∩ X) \ (W ∩ X) ⊆ closure W \ W := fun x hx =>
    ⟨closure_mono inter_subset_left hx.1, fun hxW =>
      hx.2 ⟨hxW, closure_minimal inter_subset_right hXc hx.1⟩⟩
  refine hcl (W ∩ X) inter_subset_right s (fun x hx => ?_) ?_
    (fun x hx => hfar' x (hsub hx)) fun x hx => ?_
  · exact inter_mem (nhdsWithin_mono _ hXX' (hW x hx.1)) self_mem_nhdsWithin
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_, fun h => hx.2 h.1⟩
    have hV : IsOpen {y | δ / 4 < |P.sign y|} := isOpen_lt continuous_const P.continuous_sign.abs
    refine closure_mono (t := W ∩ X)
      (fun y hy => ⟨hy.2, (hWX hy.2).1, (show δ / 4 < |P.sign y| from hy.1).le⟩)
      (hV.inter_closure ⟨hF x hx, hx.1⟩)
  · obtain ⟨h1, h2⟩ := hall x (hsub hx)
    have hxX : x ∈ X := closure_minimal inter_subset_right hXc hx.1
    refine ⟨(hfar x hxX.1 hxX.2).symm.trans h1, ?_⟩
    filter_upwards [h2.filter_mono (nhdsWithin_mono _ hXX'), self_mem_nhdsWithin] with y hy hyX
    rw [← hfar y hyX.1 hyX.2]
    exact ⟨fun h => hy.1 h.1, fun h => ⟨hy.2 h, hyX⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- A turning sheet, cleared off a straight band and made to climb in it on the sides `o`: every
shift of it by copies of `R₊` is banded in the band of half the width. -/
theorem IsSheet.exists_banded {o : N → ℝ} (hφ : P.IsSheet φ) (hs : P.IsStraight φ δ)
    (ho : P.IsSideChoice δ o)
    (ht : ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, φ y = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t))) :
    ∃ (φ₀ : N → ℂ) (δ₀ : ℝ) (e : N × ℝ → N) (u : N → ℝ), δ₀ ∈ Ioc 0 (δ / 2) ∧
      ContinuousOn u P.side ∧ (∀ x ∈ P.side, φ₀ x = φ x * (Circle.exp (2 * π * u x) : ℂ)) ∧
      P.IsSheet φ₀ ∧ P.IsStraight φ₀ δ₀ ∧ EqOn φ₀ φ P.sutures ∧
      ∀ k φ', P.IsSheet φ' → P.IsShifted φ₀ δ₀ o k φ' → P.IsBanded (δ / 2) o e φ' := by
  have hδ := hs.1
  have hδ1 := hs.2.1
  obtain ⟨e, he, hfib⟩ := hs.exists_isBandChart
  obtain ⟨d, hd, hsurj, hint', hcl⟩ := hφ.exists_cleared hs
  have hint : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → |P.sign x| ≤ δ / 2 →
      ∃ n : ℤ, ∀ᶠ y in 𝓝 x, d y = n := fun x hx h1 h2 => hint' x ⟨hx, h1⟩ h2
  obtain ⟨u, hu, hout, hin, hnear, hband⟩ := he.exists_climb hδ ho hd hint
  set ψ : N → ℂ := fun y => φ y * (Circle.exp (2 * π * u y) : ℂ)
  have hexp : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ y * (Circle.exp (2 * π * g y) : ℂ) := fun {g} hg => by
    have h : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * ((Circle.exp (2 * π * p.2) : Circle) : ℂ) := by
      simp only [Circle.coe_exp]
      exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
    exact h.contMDiff.comp (hφ.contMDiff.prodMk_space hg)
  have hψ := hexp hu
  have hψX : ∀ y ∈ P.edge, δ / 4 ≤ |P.sign y| →
      ψ y = φ y * (Circle.exp (2 * π * d y) : ℂ) := fun y hy h => by
    obtain ⟨m, hm⟩ := hout y hy h
    simp only [ψ, hm, exp_two_pi_add_intCast]
  have hψφ : ∀ y ∈ P.edge, |P.sign y| ≤ δ / 4 → δ / 8 ≤ |P.sign y| ∨ |P.sign y| ≤ δ / 16 →
      ψ y = φ y := fun y hy h1 h2 => by
    obtain ⟨m, hm⟩ := hin y hy h1 h2
    simp only [ψ, hm, exp_two_pi_intCast, Circle.coe_one, mul_one]
  have hψS : EqOn ψ φ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ / 16} := fun y hy =>
    hψφ y hy.1 (hy.2.trans (by linarith)) (.inr hy.2)
  have him : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x := fun hf x =>
    (Complex.imCLM.contDiff.contMDiff.comp hf x).mdifferentiableAt (by simp)
  have htr : ∀ x, P.height x = 0 → ψ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ y).im)) x) := by
    intro x hx h1
    rcases le_or_gt (δ / 4) |P.sign x| with h4 | h4
    · refine (surjective_mfderiv_congr_edge hx (him hψ x) (him (hexp hd) x) ?_).2
        (hsurj x ⟨hx, h4⟩ ((hψX x hx h4).symm.trans h1))
      rcases h4.eq_or_lt with h | h
      · obtain ⟨n, hn⟩ := hint x hx h.le (h ▸ by linarith)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn,
          mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
            P.continuous_sign.abs).mem_nhds (show δ / 8 < |P.sign x| by linarith))] with y hy hyn h8
        rcases le_or_gt (δ / 4) |P.sign y| with h' | h'
        · exact congrArg Complex.im (hψX y hy h')
        · refine congrArg Complex.im
            ((hψφ y hy h'.le (.inl (show δ / 8 < |P.sign y| from h8).le)).trans ?_)
          rw [show d y = n from hyn, exp_two_pi_intCast, Circle.coe_one, mul_one]
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds h)] with y hy hy4
        exact congrArg Complex.im (hψX y hy (show δ / 4 < |P.sign y| from hy4).le)
    · obtain ⟨n, j, hj, hev⟩ := hnear x hx h4
      set Q : ℝ → ℝ := fun t => n + j * bandClimb δ (o x) t
      have hQ : ContDiff ℝ ∞ Q := contDiff_const.add (contDiff_const.mul
        ((contDiff_bandClimb δ).comp (contDiff_const.prodMk contDiff_id)))
      have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
          fun y => φ y * (Circle.exp (2 * π * Q (P.sign y)) : ℂ) :=
        hexp (hQ.contMDiff.comp P.contMDiff_sign)
      refine (surjective_mfderiv_congr_edge hx (him hψ x) (him hG x) ?_).2
        (hφ.surjective_mfderiv_climb hs hx (by linarith) hQ (fun hd0 => ?_) ?_)
      · filter_upwards [hev] with y hy
        simp only [Q, hy]
      · have hb : DifferentiableAt ℝ (bandClimb δ (o x)) (P.sign x) :=
          ((contDiff_bandClimb δ).comp (contDiff_const.prodMk contDiff_id)).differentiable
            (by simp) _
        have hd' : deriv (bandClimb δ (o x)) (P.sign x) = 0 := by
          rw [deriv_const_add, deriv_const_mul _ hb] at hd0
          exact (mul_eq_zero.1 hd0).resolve_left (Int.cast_ne_zero.2 hj.ne')
        rcases bandClimb_of_deriv_eq_zero hδ (ho.eq_zero_or_one hx (by linarith)) hd' with h | h
        · simp only [Q, h, mul_zero, add_zero, exp_two_pi_intCast]
        · simp only [Q, h, mul_one, ← Int.cast_add, exp_two_pi_intCast]
      · rw [show Q (P.sign x) = u x from (hev.self_of_nhdsWithin hx).symm]
        exact h1
  have hts : ∀ x, P.height x = 0 → P.sign x = 0 → ψ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (ψ y).im)) x) := fun x hx hx0 h1 => by
    have hsd := (P.contMDiff_sign x).mdifferentiableAt (n := ∞) (by simp)
    refine (surjective_mfderiv_congr_edge (V := ℝ × ℝ) hx (hsd.prodMk_space (him hψ x))
      (hsd.prodMk_space (him hφ.contMDiff x)) ?_).2
      (hφ.transverse_sutures x hx hx0
        ((hψS ⟨hx, by rw [hx0, abs_zero]; positivity⟩).symm.trans h1))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds
        (show |P.sign x| < δ / 16 by rw [hx0, abs_zero]; positivity))] with y hy hys
    exact congrArg (fun z : ℂ => (P.sign y, z.im))
      (hψS ⟨hy, (show |P.sign y| < δ / 16 from hys).le⟩)
  have hSband : P.sutures ⊆ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ / 16} := fun y hy =>
    ⟨hy.1, by rw [hy.2, abs_zero]; positivity⟩
  obtain ⟨d', hd', hd'0, hsheet⟩ := exists_isSheet_turn hψ
    (fun x hx => by rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, one_mul]) htr hts
    fun x hx => (hψS (hSband (P.filled_subset hx))).trans_ne (hφ.ne_one_of_filled x hx)
  set φ₀ : N → ℂ := fun x => ψ x * (Circle.exp (2 * π * d' x) : ℂ)
  have h₀ψ : ∀ y ∈ P.edge, φ₀ y = ψ y := fun y hy => by
    simp [φ₀, (hd'0 y hy).self_of_nhds]
  have hS₀ : EqOn φ₀ φ P.sutures := fun y hy => (h₀ψ y hy.1).trans (hψS (hSband hy))
  refine ⟨φ₀, δ / 16, e, fun x => u x + d' x, ⟨by linarith, by linarith⟩,
    (hu.continuous.add hd'.continuous).continuousOn, fun x _ => ?_, hsheet,
    hs.mono_of_eqOn (by linarith) (by linarith)
      fun y hy => (h₀ψ y hy.1).trans (hψS hy), hS₀, fun k φ' _ hsh => ?_⟩
  · simp only [φ₀, ψ, mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  have ho' : P.IsSideChoice (δ / 16) o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx (h.trans (by linarith))⟩
  have hS' : EqOn φ' φ P.sutures := (hsh.eq_on_sutures ho' (by linarith)).trans hS₀
  have hX' : ∀ y ∈ P.edge, δ / 8 ≤ |P.sign y| → φ' y = ψ y := fun y hy h =>
    (hsh.eq_of_notMem_band (by linarith) hy (by linarith)).trans (h₀ψ y hy)
  obtain ⟨a, b, v, ha, hb, -, hφ', hv⟩ := hsh
  refine ⟨by linarith, by linarith, he.mono (by linarith), fun x hx => ?_, fun x hx => ?_,
    fun W hW s hWo hne hF => ?_⟩
  · have hC := connectedComponentIn_subset P.sutures x
    obtain ⟨h1, c, θ, h2, h3, h4⟩ := ht x hx
    exact ⟨fun h y hy => (hS' (hC hy)).trans
      (h1 (fun z hz => hS' (hC hz) ▸ h z hz) y hy),
      c, θ, h2, h3, fun t => (h4 t).trans (hS' (hC (c.symm _).2)).symm⟩
  · obtain ⟨n, j, hj, hbd⟩ := hband x hx
    have hox := ho.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ.le)
    set U : ℝ → ℝ := fun t => (j : ℝ) * (bandClimb δ (o x) t - o x) + (1 - o x) * a t +
      o x * (b (t + δ / 16) - k)
    have hU : Monotone U := fun t t' htt => by
      have := monotone_bandClimb hδ (ho.mem_Icc x) htt
      have := ha.monotone htt
      have := hb.monotone (show t + δ / 16 ≤ t' + δ / 16 by linarith)
      have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj.le
      obtain ⟨h0, h1⟩ := ho.mem_Icc x
      simp only [U]
      gcongr
    have hUc : Continuous U := ((continuous_const.mul (((contDiff_bandClimb δ).continuous.comp
      (continuous_const.prodMk continuous_id)).sub continuous_const)).add
      (continuous_const.mul ha.contDiff.continuous)).add
      (continuous_const.mul ((hb.contDiff.continuous.comp
        (continuous_id.add continuous_const)).sub continuous_const))
    refine ⟨U, hUc.continuousOn, hU.monotoneOn _, ?_, fun h t ht => ?_, fun h t ht => ?_,
      fun t ht h4 => ?_, fun y hy t ht => ?_⟩
    · simp only [U]
      rw [bandClimb_eq_self hδ _ (by rw [abs_zero]; positivity), ha.eq_zero 0 le_rfl,
        hb.eq_natCast _ (by linarith)]
      ring
    · have hb0 : bandClimb δ (o x) t = 0 := le_antisymm
        ((monotone_bandClimb hδ (ho.mem_Icc x) ht.2).trans_eq
          ((bandClimb_eq_self hδ _ (by rw [abs_zero]; positivity)).trans h))
        ((bandClimb_eq_zero hδ _ (min_le_left _ t)).symm.trans_le
          (monotone_bandClimb hδ (ho.mem_Icc x) (min_le_right (-(δ / 8)) t)))
      simp only [U]
      rw [hb0, h, ha.eq_zero t ht.2]
      ring
    · have hb1 : bandClimb δ (o x) t = 1 := le_antisymm
        ((monotone_bandClimb hδ (ho.mem_Icc x) (le_max_left t (δ / 8))).trans_eq
          (bandClimb_eq_one hδ _ (le_max_right _ _)))
        (h ▸ (bandClimb_eq_self hδ _ (show |(0 : ℝ)| ≤ δ / 16 by
          rw [abs_zero]; positivity)).symm.trans_le
            (monotone_bandClimb hδ (ho.mem_Icc x) ht.1))
      simp only [U]
      rw [hb1, h, hb.eq_natCast _ (by linarith [ht.1])]
      ring
    · obtain ⟨i, hi⟩ : ∃ i : ℤ, o x = i :=
        hox.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
      simp only [U]
      rcases le_abs.1 h4 with h | h
      · refine ⟨j * (1 - i) + (1 - i) * k, ?_⟩
        rw [bandClimb_eq_one hδ _ (by linarith), ha.eq_natCast _ (by linarith),
          hb.eq_natCast _ (by linarith), hi]
        push_cast
        ring
      · refine ⟨j * (0 - i) - i * k, ?_⟩
        rw [bandClimb_eq_zero hδ _ (by linarith), ha.eq_zero _ (by linarith),
          hb.eq_zero _ (by linarith), hi]
        push_cast
        ring
    · have hyS := connectedComponentIn_subset P.sutures x hy
      have htI : t ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hoz, huz⟩ := hbd y hy t ht
      set z := e (y, t)
      have hze : z ∈ P.edge := (he.bijOn.mapsTo (mk_mem_prod hyS htI)).1
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = n + j * o x + o x * k := by
        rcases hox with h | h
        · exact ⟨n, by rw [h]; ring⟩
        · exact ⟨n + j + k, by rw [h]; push_cast; ring⟩
      rw [hφ' z (edge_subset_side hze), h₀ψ z hze, hv z hze, hoz, he.sign y hyS t htI, hS' hyS]
      simp only [ψ]
      rw [huz, hfib y hyS t htI, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add,
        show (n : ℝ) + j * bandClimb δ (o x) t + ((1 - o x) * a t + o x * b (t + δ / 16)) =
          U t + m from by rw [hm]; simp only [U]; ring,
        exp_two_pi_add_intCast]
  · simp only [show δ / 2 / 4 = δ / 8 by ring] at hW hWo ⊢
    rw [show δ / 2 / 2 = δ / 4 by ring] at hF
    exact not_border_of_cleared he hδ hfib
      (fun y hy h => (hX' y hy (by linarith)).trans (hψX y hy h))
      (fun y hy h1 h2 => (hX' y hy h1).trans (hψφ y hy h2 (.inl h1)))
      hint hcl hW s hWo hne hF

end Canon.Sutured.Piece

end
