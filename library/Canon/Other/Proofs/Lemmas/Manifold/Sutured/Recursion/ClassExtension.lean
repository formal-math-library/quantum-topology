import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CutRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.SheetPush

/-!
# Classes of a cut extended to the piece

Let `p` and `m` carry the sheet into an admissible cut along its two sides. A class of the cut
extends to the piece as soon as its two pullbacks to the sheet differ by a map with a lift. When the
rim misses the sutures, the extension of a class that vanishes on the sutures of the cut vanishes
on those of the piece, and the pullbacks of such a class vanish on the rim in `R₊` and in `R₋`.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_sides`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- The two sides of a sheet in an admissible cut, by which classes of the cut extend to the
piece. -/
theorem Piece.IsAdmissibleWidth.exists_sides (hε : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ) :
    ∃ p m : N → N, ContinuousOn p (P.sheet φ) ∧ ContinuousOn m (P.sheet φ) ∧
      MapsTo p (P.sheet φ) {x | 0 ≤ P.cutHeight φ ε x} ∧
      MapsTo m (P.sheet φ) {x | 0 ≤ P.cutHeight φ ε x} ∧
      (∀ g : N → Circle, ContinuousOn g {x | 0 ≤ P.cutHeight φ ε x} →
        HasLiftOn (fun a => g (p a) * (g (m a))⁻¹) (P.sheet φ) →
        ∃ G : N → Circle, ContinuousOn G P.side ∧
          HasLiftOn (fun x => G x * (g x)⁻¹) {x | 0 ≤ P.cutHeight φ ε x} ∧
          (Disjoint (P.rim φ) P.sutures →
            HasLiftOn g {x | P.cutHeight φ ε x = 0 ∧ P.cutSign φ x = 0} →
            HasLiftOn G P.sutures)) ∧
      (Disjoint (P.rim φ) P.sutures → ∀ g : N → Circle,
        ContinuousOn g {x | 0 ≤ P.cutHeight φ ε x} →
        HasLiftOn g {x | P.cutHeight φ ε x = 0 ∧ P.cutSign φ x = 0} →
        HasLiftOn (fun a => g (p a)) (P.rim φ ∩ P.rPlus) ∧
          HasLiftOn (fun a => g (m a)) (P.rim φ ∩ P.rMinus)) := by
  classical
  set cut := {x | 0 ≤ P.cutHeight φ ε x}
  have hcont := hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hcont
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hcont
  set u : N → ℝ := fun x => cutGauge φ x * P.height x
  have hu : Continuous u :=
    (Complex.continuous_normSq.comp (hcont.sub continuous_const)).mul P.continuous_height
  have hcut : IsCompact cut := (hε.2 ε ⟨hε.1, le_rfl⟩).1.isCompact
  have hcutP : cut ⊆ {x | 0 < P.height x} \ P.sheet φ := P.cutHeight_nonneg_subset hε.1
  have hcut0 : cut ⊆ P.side := fun x hx => le_of_lt (show 0 < P.height x from (hcutP hx).1)
  -- the sutures and the rim that are pushed into the films
  obtain ⟨S, R, hS, hSs, hS1, hR, hRr, hR0, hSR⟩ : ∃ S R : Set N, IsCompact S ∧ S ⊆ P.sutures ∧
      (∀ x ∈ S, φ x ≠ 1) ∧ IsCompact R ∧ R ⊆ P.rim φ ∧ (∀ x ∈ R, P.sign x ≠ 0) ∧
      (Disjoint (P.rim φ) P.sutures → S = P.sutures ∧ R = P.rim φ) := by
    by_cases hd : Disjoint (P.rim φ) P.sutures
    · exact ⟨_, _, P.isCompact_sutures, subset_rfl, fun x hx h1 => hd.le_bot ⟨⟨hx.1, h1⟩, hx⟩,
        P.isCompact_edge.inter_right (isClosed_eq hcont continuous_const), subset_rfl,
        fun x hx hs => hd.le_bot ⟨hx, hx.1, hs⟩, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨∅, ∅, isCompact_empty, empty_subset _, fun _ h => h.elim, isCompact_empty,
        empty_subset _, fun _ h => h.elim, fun h => absurd h hd⟩
  obtain ⟨Φ, hΦ, hΦ0, O, hO, hRO, τ₀, hτ₀, hpush⟩ := hφ.exists_push hS hSs hS1 hR hRr hR0
  obtain ⟨Ψ, Y, η, hΨf, hη, hΨ⟩ := hφ.exists_sheet_flow
  have hΨc : Continuous fun p : ℝ × N => Ψ p.1 p.2 := hΨf.contMDiff.continuous
  -- the sides of the sheet are where the imaginary part is plus or minus `w`
  obtain ⟨d, hd, hoff⟩ : ∃ d > (0 : ℝ), ∀ x ∈ cut ∪ S, 0 ≤ (φ x).re → d ≤ |(φ x).im| := by
    rcases ((cut ∪ S) ∩ {x | 0 ≤ (φ x).re}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx hr => absurd (he.le ⟨hx, hr⟩) (notMem_empty x)⟩
    obtain ⟨z, hz, hmin⟩ := ((hcut.union hS).inter_right (isClosed_le continuous_const
      hre)).exists_isMinOn hne him.abs.continuousOn
    refine ⟨_, abs_pos.2 fun h0 => ?_, fun x hx hr => hmin ⟨hx, hr⟩⟩
    rcases hz.1 with hz1 | hz1
    · exact (hcutP hz1).2 ⟨(hcutP hz1).1.le, hφ.eq_one_of_im_eq_zero (hcutP hz1).1.le h0 hz.2⟩
    · exact hS1 z hz1 (hφ.eq_one_of_im_eq_zero (hSs hz1).1.ge h0 hz.2)
  obtain ⟨r₁, hr₁, hr₁P⟩ := exists_pos_forall_abs_le
    (hΨ.and (hR.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun q x => Ψ q x ∈ O ∧ 0 < P.sign (Ψ q x) * P.sign x) fun x hx =>
        ((hΨc.tendsto (0, x)).eventually_mem
          (hO.mem_nhds (by simpa [hΨf.map_zero] using hRO hx))).and
          (((P.continuous_sign.comp hΨc).mul (P.continuous_sign.comp continuous_snd)).tendsto
            ((0 : ℝ), x) |>.eventually_const_lt (by
              simpa [hΨf.map_zero] using mul_self_pos.2 (hR0 x hx)))))
  obtain ⟨w, hσ0, hσd, hσr, hσ1, hση⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ d ∧ w ≤ r₁ ∧ w ≤ 1 / 2 ∧ w ≤ η :=
    ⟨min (min d r₁) (min (1 / 2) η), lt_min (lt_min hd hr₁) (lt_min (by norm_num) hη),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hflow : ∀ q : ℝ, |q| ≤ w → ∀ z ∈ P.side, |(φ z).im| ≤ w → 0 ≤ (φ z).re →
      Ψ q z ∈ P.side ∧ (φ (Ψ q z)).im = (φ z).im + q ∧ 0 < (φ (Ψ q z)).re ∧
        (z ∈ P.edge → Ψ q z ∈ P.edge) := by
    intro q hq z hz h1 h2
    obtain ⟨e1, e2, e3, e4⟩ := (hr₁P q (hq.trans hσr)).1 z hz (h1.trans hση) h2
    refine ⟨?_, e1, e2, fun hze => ?_⟩
    · rcases le_or_gt (P.height z) η with h | h
      · show 0 ≤ P.height (Ψ q z)
        rw [e3 h]
        exact hz
      · exact ((half_pos hη).trans (e4 h)).le
    · show P.height (Ψ q z) = 0
      rw [e3 ((show P.height z = 0 from hze).trans_le hη.le)]
      exact hze
  have hsheet : ∀ {a}, a ∈ P.sheet φ → |(φ a).im| ≤ w ∧ 0 ≤ (φ a).re := fun ha => by
    simp [ha.2, hσ0.le]
  -- the piece off the slab about the sheet, and the slab
  set K : Set N := P.side ∩ {x | w ≤ |(φ x).im| ∨ (φ x).re ≤ 0}
  set T : Set N := P.side ∩ {x | |(φ x).im| ≤ w ∧ 0 ≤ (φ x).re}
  have hK : IsCompact K := P.isCompact_side.inter_right
    ((isClosed_le continuous_const him.abs).union (isClosed_le hre continuous_const))
  have hT : IsClosed T := (P.isCompact_side.inter_right
    ((isClosed_le him.abs continuous_const).inter (isClosed_le continuous_const hre))).isClosed
  have hin : ∀ x ∈ cut ∪ S, x ∈ P.side → x ∈ K := fun x hx hs =>
    ⟨hs, (le_total (φ x).re 0).symm.imp_left fun h => hσd.trans (hoff x hx h)⟩
  have hedges : ∀ q, |q| = w → ∀ a ∈ P.sheet φ, Ψ q a ∈ K := fun q hq a ha => by
    obtain ⟨h0, h1, -, -⟩ := hflow q hq.le a ha.1 (hsheet ha).1 (hsheet ha).2
    exact ⟨h0, .inl (by rw [h1, ha.2, Complex.one_im, zero_add, hq])⟩
  -- the push
  set Z : Set (ℝ × N) := (Icc (-w) w ×ˢ R) ∩ {q | 0 ≤ P.sign q.2 * q.1}
  have hZ : IsCompact Z := (isCompact_Icc.prod hR).inter_right (isClosed_le continuous_const
    ((P.continuous_sign.comp continuous_snd).mul continuous_fst))
  obtain ⟨r₂, hr₂, hr₂P⟩ := exists_pos_forall_abs_le
    ((hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun t x => φ (Φ (t, x)) ≠ 1)
        fun x hx => ((hcont.comp hΦ).tendsto (0, x)).eventually_ne (by
          show φ (Φ (0, x)) ≠ 1
          rw [hΦ0]
          rintro h1
          rcases hx.2 with h | h
          · rw [h1, Complex.one_im, abs_zero] at h
            linarith
          · rw [h1, Complex.one_re] at h
            linarith)).and
      ((hS.union hR).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t x => u (Φ (t, x)) < ε) fun x hx =>
          ((hu.comp hΦ).tendsto (0, x)).eventually_lt_const (by
            show u (Φ (0, x)) < ε
            rw [hΦ0, show u x = 0 from mul_eq_zero_of_right _
              (hx.elim (fun h => (hSs h).1) fun h => (hRr h).1)]
            exact hε.1)))
  set τ := min τ₀ r₂
  have hτ : τ ∈ Ioc 0 τ₀ := ⟨lt_min hτ₀ hr₂, min_le_left _ _⟩
  have hτr : ∀ {t}, t ∈ Icc 0 τ → |t| ≤ r₂ := fun ht => by
    rw [abs_of_nonneg ht.1]; exact ht.2.trans (min_le_right _ _)
  have hupos : ∀ x, φ x ≠ 1 → 0 < P.height x → 0 < u x := fun x h1 h0 =>
    mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 h1)) h0
  have hτK : ∀ x ∈ K, 0 < u (Φ (τ, x)) := fun x hx =>
    hupos _ ((hr₂P τ (hτr (right_mem_Icc.2 hτ.1.le))).1 x hx) (hpush τ hτ x hx.1).1
  have hcutΦ : ∀ t ∈ Icc 0 τ, ∀ x ∈ cut, 0 < u (Φ (t, x)) := fun t ht x hx => by
    refine hupos _ ((hr₂P t (hτr ht)).1 x (hin x (.inl hx) (hcut0 hx))) ?_
    rcases ht.1.eq_or_lt with rfl | h
    · rw [hΦ0]; exact (hcutP hx).1
    · exact (hpush t ⟨h, ht.2.trans hτ.2⟩ x (hcut0 hx)).1
  have hZu : ∀ q ∈ Z, 0 < u (Φ (τ, Ψ q.1 q.2)) := by
    rintro ⟨q, x⟩ ⟨⟨hq, hx⟩, hsq⟩
    have hq' : |q| ≤ w := abs_le.2 ⟨hq.1, hq.2⟩
    have hxs : x ∈ P.sheet φ := ⟨(hRr hx).1.ge, (hRr hx).2⟩
    obtain ⟨h0, h1, -, h3⟩ := hflow q hq' x hxs.1 (hsheet hxs).1 (hsheet hxs).2
    obtain ⟨hxO, hxsign⟩ := (hr₁P q (hq'.trans hσr)).2 x hx
    obtain ⟨hpos, -, hside⟩ := hpush τ hτ (Ψ q x) h0
    refine hupos _ (fun he => ?_) hpos
    have hside' := hside hxO (h3 (hRr hx).1) (by
      rw [h1, hxs.2, Complex.one_im, zero_add]
      by_contra hc
      have := mul_neg_of_pos_of_neg hxsign (not_le.1 hc)
      nlinarith [mul_nonneg (mul_self_nonneg (P.sign (Ψ q x))) (show 0 ≤ P.sign x * q from hsq)])
    rw [he, Complex.one_im, mul_zero] at hside'
    exact lt_irrefl _ hside'
  set W := ((fun q : ℝ × N => Φ q) '' (Icc 0 τ ×ˢ cut)) ∪ ((fun x => Φ (τ, x)) '' K) ∪
    ((fun q : ℝ × N => Φ (τ, Ψ q.1 q.2)) '' Z)
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ ∈ Ioo 0 ε, ∀ y ∈ W, δ ≤ u y := by
    have hW : IsCompact W := (((isCompact_Icc.prod hcut).image hΦ).union
      (hK.image (hΦ.comp (Continuous.prodMk_right τ)))).union
      (hZ.image (hΦ.comp (continuous_const.prodMk hΨc)))
    have hpos : ∀ y ∈ W, 0 < u y := by
      rintro _ ((⟨q, hq, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨q, hq, rfl⟩)
      exacts [hcutΦ q.1 hq.1 q.2 hq.2, hτK x hx, hZu q hq]
    rcases W.eq_empty_or_nonempty with he | hne
    · exact ⟨ε / 2, ⟨half_pos hε.1, half_lt_self hε.1⟩,
        fun y hy => absurd (he.le hy) (notMem_empty y)⟩
    obtain ⟨z, hz, hmin⟩ := hW.exists_isMinOn hne hu.continuousOn
    exact ⟨min (ε / 2) (u z), ⟨lt_min (half_pos hε.1) (hpos z hz),
      (min_le_left _ _).trans_lt (half_lt_self hε.1)⟩,
      fun y hy => (min_le_right _ _).trans (hmin hy)⟩
  obtain ⟨r, hrc, hrm, hrfix, hrfilm⟩ := hε.exists_cut_retraction hφ hδ
  set D := {x | 0 ≤ P.cutHeight φ δ x}
  have hD : ∀ {y}, δ ≤ u y → y ∈ D := fun h => sub_nonneg.2 h
  set ρ : N → N := fun x => r (Φ (τ, x))
  have hΦK : MapsTo (fun x => Φ (τ, x)) K D := fun x hx => hD (hδW _ (.inl (.inr ⟨x, hx, rfl⟩)))
  have hρ : ContinuousOn ρ K :=
    hrc.comp (hΦ.comp (Continuous.prodMk_right τ)).continuousOn hΦK
  have hρm : MapsTo ρ K cut := fun x hx => hrm (hΦK hx)
  have hside : ∀ q, |q| = w → ContinuousOn (fun a => ρ (Ψ q a)) (P.sheet φ) ∧
      MapsTo (fun a => ρ (Ψ q a)) (P.sheet φ) cut := fun q hq =>
    ⟨hρ.comp (hΨc.comp (Continuous.prodMk_right q)).continuousOn (hedges q hq),
      fun a ha => hρm (hedges q hq a ha)⟩
  have hσp : |w| = w := abs_of_pos hσ0
  have hσm : |(-w)| = w := by rw [abs_neg, hσp]
  refine ⟨_, _, (hside w hσp).1, (hside (-w) hσm).1, (hside w hσp).2, (hside (-w) hσm).2,
    fun g hg ⟨θ, hθ, hθg⟩ => ?_, fun hdis g hg hgS => ?_⟩
  · set π : N → N := fun z => Ψ (-(φ z).im) z
    have hπc : Continuous π := hΨc.comp (him.neg.prodMk continuous_id)
    have hπ : MapsTo π T (P.sheet φ) := fun z hz => by
      obtain ⟨h0, h1, h2, -⟩ :=
        hflow (-(φ z).im) (by rw [abs_neg]; exact hz.2.1) z hz.1 hz.2.1 hz.2.2
      exact ⟨h0, hφ.eq_one_of_im_eq_zero h0 (by rw [h1, add_neg_cancel]) h2.le⟩
    set B : N → Circle := fun z => g (ρ (Ψ (-w) (π z))) *
      Circle.exp (((φ z).im + w) / (2 * w) * θ (π z))
    have hB : ContinuousOn B T :=
      (hg.comp ((hside (-w) hσm).1.comp hπc.continuousOn hπ)
        fun z hz => (hside (-w) hσm).2 (hπ hz)).mul
        (Circle.exp.continuous.comp_continuousOn
          (((him.add continuous_const).div_const _).continuousOn.mul (hθ.comp hπc.continuousOn hπ)))
    have hagree : ∀ z ∈ K, z ∈ T → B z = g (ρ z) := by
      intro z hz hzT
      have hinv : Ψ ((φ z).im) (π z) = z := by
        rw [← hΨf.map_add, add_neg_cancel, hΨf.map_zero]
      rcases hz.2 with h | h
      · rcases abs_eq hσ0.le |>.1 (le_antisymm hzT.2.1 h) with h' | h'
        · simp only [B, h']
          rw [show (w + w) / (2 * w) = 1 by field_simp; ring, one_mul, hθg _ (hπ hzT)]
          simp only
          rw [mul_left_comm, mul_inv_cancel, mul_one, ← h', hinv]
        · simp only [B, h', neg_add_cancel, zero_div, zero_mul, Circle.exp_zero, mul_one]
          rw [← h', hinv]
      · exfalso
        have h0 := le_antisymm h hzT.2.2
        have h1 : (φ z).re * (φ z).re + (φ z).im * (φ z).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one z hz.1, one_pow]
        nlinarith [sq_abs (φ z).im, abs_nonneg (φ z).im, hzT.2.1]
    set G : N → Circle := fun z => if z ∈ K then g (ρ z) else B z
    have hGK : EqOn G (fun z => g (ρ z)) K := fun z hz => if_pos hz
    have hGT : EqOn G B T := fun z hz => by
      by_cases h : z ∈ K
      · rw [hGK h, hagree z h hz]
      · exact if_neg h
    have hG : ContinuousOn G P.side := by
      refine ((hg.comp hρ hρm).congr hGK |>.union_of_isClosed (hB.congr hGT)
        hK.isClosed hT).mono fun z hz => ?_
      rcases le_total w |(φ z).im| with h | h
      · exact .inl ⟨hz, .inl h⟩
      · exact (le_total (φ z).re 0).imp (fun h' => ⟨hz, .inr h'⟩) fun h' => ⟨hz, h, h'⟩
    refine ⟨G, hG, ?_, fun hdis ⟨θS, hθS, hθSg⟩ => ?_⟩
    · refine (hasLiftOn_of_homotopy (H := fun q : ℝ × N => g (r (Φ (q.1 * τ, q.2))) * (g q.2)⁻¹)
        ?_ ⟨fun _ => 0, continuousOn_const, fun x hx => ?_⟩).congr fun x hx => ?_
      · have hmap : MapsTo (fun q : ℝ × N => Φ (q.1 * τ, q.2)) (Icc 0 1 ×ˢ cut) D :=
          fun q hq => hD (hδW _ (.inl (.inl ⟨(q.1 * τ, q.2), ⟨⟨mul_nonneg hq.1.1 hτ.1.le,
            mul_le_of_le_one_left hτ.1.le hq.1.2⟩, hq.2⟩, rfl⟩)))
        exact (hg.comp (hrc.comp (hΦ.comp (by fun_prop)).continuousOn hmap)
          fun q hq => hrm (hmap hq)).mul (hg.comp continuous_snd.continuousOn fun q hq => hq.2).inv
      · simp only [zero_mul, hΦ0, hrfix x hx, mul_inv_cancel, Circle.exp_zero]
      · simp only [one_mul, hGK (hin x (.inl hx) (hcut0 hx)), ρ]
    · obtain ⟨rfl, -⟩ := hSR hdis
      have hmap : MapsTo ρ P.sutures {x | P.cutHeight φ ε x = 0 ∧ P.cutSign φ x = 0} := by
        intro a ha
        have haK : a ∈ K := hin a (.inr ha) ha.1.ge
        exact hrfilm _ ⟨⟨hτK a haK, ((hr₂P τ (hτr (right_mem_Icc.2 hτ.1.le))).2 a (.inl ha)).le⟩,
          (hpush τ hτ a ha.1.ge).2.1 (.inl ha)⟩ (hΦK haK)
      have haK : P.sutures ⊆ K := fun a ha => hin a (.inr ha) ha.1.ge
      exact ⟨θS ∘ ρ, hθS.comp (hρ.mono haK) hmap, fun a ha => by
        rw [hGK (haK ha)]; exact hθSg _ (hmap ha)⟩
  · obtain ⟨-, rfl⟩ := hSR hdis
    have key : ∀ q, |q| = w → ∀ A ⊆ P.rim φ, (∀ x ∈ A, 0 ≤ P.sign x * q) →
        HasLiftOn (fun a => g (ρ (Ψ q a))) A := by
      intro q hq A hA hAq
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, (t * q, x) ∈ Z := fun t ht x hx =>
        ⟨⟨abs_le.1
          (by rw [abs_mul, abs_of_nonneg ht.1, hq]; exact mul_le_of_le_one_left hσ0.le ht.2),
          hA hx⟩, show 0 ≤ P.sign x * (t * q) by
            rw [mul_left_comm]; exact mul_nonneg ht.1 (hAq x hx)⟩
      have hmap : MapsTo (fun p : ℝ × N => Φ (τ, Ψ (p.1 * q) p.2)) (Icc 0 1 ×ˢ A) D :=
        fun p hp => hD (hδW _ (.inr ⟨_, hmem p.1 hp.1 p.2 hp.2, rfl⟩))
      refine (hasLiftOn_of_homotopy (H := fun p : ℝ × N => g (r (Φ (τ, Ψ (p.1 * q) p.2))))
        (hg.comp (hrc.comp (hΦ.comp (continuous_const.prodMk
          (hΨc.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)))).continuousOn
          hmap) fun p hp => hrm (hmap hp)) ?_).congr fun x _ => by simp [ρ]
      obtain ⟨θS, hθS, hθSg⟩ := hgS
      have h0 : MapsTo (fun x => r (Φ (τ, x))) A
          {x | P.cutHeight φ ε x = 0 ∧ P.cutSign φ x = 0} := fun x hx => by
        have hu0 := hZu _ (hmem 0 (left_mem_Icc.2 zero_le_one) x hx)
        have hxD := hmap (x := ((0 : ℝ), x)) ⟨left_mem_Icc.2 zero_le_one, hx⟩
        simp only [zero_mul, hΨf.map_zero] at hu0 hxD
        exact hrfilm _ ⟨⟨hu0, ((hr₂P τ (hτr (right_mem_Icc.2 hτ.1.le))).2 x (.inr (hA hx))).le⟩,
          (hpush τ hτ x (hA hx).1.ge).2.1 (.inr (hA hx))⟩ hxD
      refine ⟨fun x => θS (r (Φ (τ, x))), hθS.comp (hrc.comp
        (hΦ.comp (Continuous.prodMk_right τ)).continuousOn fun x hx => ?_) h0, fun x hx => ?_⟩
      · simpa [hΨf.map_zero] using hmap (x := ((0 : ℝ), x)) ⟨left_mem_Icc.2 zero_le_one, hx⟩
      · simp only [zero_mul, hΨf.map_zero]
        exact hθSg _ (h0 hx)
    exact ⟨key w hσp _ inter_subset_left fun x hx => mul_nonneg hx.2.2 hσ0.le,
      key (-w) hσm _ inter_subset_left fun x hx =>
        mul_nonneg_of_nonpos_of_nonpos hx.2.2 (neg_nonpos.2 hσ0.le)⟩

end Canon.Sutured

end
