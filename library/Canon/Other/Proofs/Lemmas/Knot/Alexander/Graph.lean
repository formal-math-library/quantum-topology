import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Revolution

/-!
# Graphs over the open disc

A surface without vertical tangents over a connected open set of the plane, proper over it, is a
graph if it has one point over some point. A standard cap closed off by a graph over the disc
which is rotationally symmetric near the rim is roundable: a vertical motion makes it a surface of
revolution.

## Main results

* `Canon.Alexander.exists_graph`
* `Canon.Alexander.isRoundable_cap_graph`
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- Near a point without vertical tangent the surface is the graph of a smooth function. -/
lemma exists_section {E : Set (ℂ × ℝ)} {p : ℂ × ℝ} {N : Set (ℂ × ℝ)} {v : ℂ × ℝ → ℝ}
    (hN : IsOpen N) (hp : p ∈ N) (hv : ContDiffOn ℝ ∞ v N) (hd : fderiv ℝ v p (0, 1) ≠ 0)
    (hmem : ∀ q ∈ N, q ∈ E ↔ v q = 0) (hpE : p ∈ E) :
    ∃ (V : Set (ℂ × ℝ)) (O : Set ℂ) (g : ℂ → ℝ), IsOpen V ∧ p ∈ V ∧ IsOpen O ∧ p.1 ∈ O ∧
      ContDiffOn ℝ ∞ g O ∧ g p.1 = p.2 ∧ (∀ x ∈ O, (x, g x) ∈ E ∩ V) ∧
      ∀ q ∈ E, q ∈ V → q.1 ∈ O → q.2 = g q.1 := by
  set f : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, v q)
  have hf : ContDiffOn ℝ ∞ f N := contDiff_fst.contDiffOn.prodMk hv
  have hfd : fderiv ℝ f p = (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ v p) :=
    ((hasFDerivAt_fst).prodMk
      ((hv.contDiffAt (hN.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hinj : Injective (fderiv ℝ f p) := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [hfd] at hw
    obtain ⟨h1, h2⟩ : w.1 = 0 ∧ fderiv ℝ v p w = 0 := Prod.mk.inj hw
    have hw' : w = w.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
    rw [hw', map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [hw', h2.resolve_right hd, zero_smul]
  obtain ⟨ψ, hpψ, hψN, hψf, -, hψi⟩ := exists_smoothChart hN hf hp
    ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) hinj⟩
  have hp0 : ψ p = (p.1, (0 : ℝ)) := by
    rw [hψf hpψ]
    exact Prod.ext rfl ((hmem p hp).1 hpE)
  set O : Set ℂ := (fun x => (x, (0 : ℝ))) ⁻¹' ψ.target
  have hO : IsOpen O := ψ.open_target.preimage (Continuous.prodMk_left 0)
  have hsec : ∀ x ∈ O, (ψ.symm (x, 0)).1 = x ∧ v (ψ.symm (x, 0)) = 0 ∧
      ψ.symm (x, 0) ∈ ψ.source := fun x hx => by
    have h := ψ.right_inv hx
    rw [hψf (ψ.map_target hx)] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, ψ.map_target hx⟩
  refine ⟨ψ.source, O, fun x => (ψ.symm (x, 0)).2, ψ.open_source, hpψ, hO,
    show (p.1, (0 : ℝ)) ∈ ψ.target from hp0 ▸ ψ.map_source hpψ,
    contDiff_snd.comp_contDiffOn (hψi.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun x hx => hx), ?_, fun x hx => ?_, fun q hq hqV hqO => ?_⟩
  · show (ψ.symm (p.1, 0)).2 = p.2
    rw [← hp0, ψ.left_inv hpψ]
  · obtain ⟨h1, h2, h3⟩ := hsec x hx
    have e : (x, (ψ.symm (x, 0)).2) = ψ.symm (x, 0) := Prod.ext h1.symm rfl
    rw [e]
    exact ⟨(hmem _ (hψN h3)).2 h2, h3⟩
  · show q.2 = (ψ.symm (q.1, 0)).2
    have : ψ q = (q.1, (0 : ℝ)) := by
      rw [hψf hqV]
      exact Prod.ext rfl ((hmem q (hψN hqV)).1 hq)
    rw [← this, ψ.left_inv hqV]

/-- A surface without vertical tangents over a connected open set of the plane, proper over it,
with one point over some point of it, is the graph of a smooth function. -/
theorem exists_graph {E : Set (ℂ × ℝ)} {D : Set ℂ} (hD : IsPreconnected D) (hDo : IsOpen D)
    (hbd : IsBounded E) (hsub : ∀ p ∈ E, p.1 ∈ D) (hprop : ∀ p ∈ closure E, p.1 ∈ D → p ∈ E)
    (hloc : ∀ p ∈ E, ∃ (N : Set (ℂ × ℝ)) (v : ℂ × ℝ → ℝ), IsOpen N ∧ p ∈ N ∧
      ContDiffOn ℝ ∞ v N ∧ fderiv ℝ v p (0, 1) ≠ 0 ∧ ∀ q ∈ N, q ∈ E ↔ v q = 0)
    {x₀ : ℂ} (hx₀ : x₀ ∈ D) (hone : ∃! z, (x₀, z) ∈ E) :
    ∃ F : ℂ → ℝ, ContDiffOn ℝ ∞ F D ∧ E = {p | p.1 ∈ D ∧ p.2 = F p.1} := by
  classical
  choose! N v hN hpN hv hd hmem using hloc
  have hsec := fun p hp => exists_section (hN p hp) (hpN p hp) (hv p hp) (hd p hp) (hmem p hp) hp
  choose! V O g hV hpV hO hpO hg hgp hgE hgu using hsec
  have hcl : IsCompact (closure E) := hbd.isCompact_closure
  -- near a point, no further points appear
  have hnew : ∀ (x : ℂ) (U : Set (ℂ × ℝ)), x ∈ D → IsOpen U → (∀ z, (x, z) ∈ E → (x, z) ∈ U) →
      ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ E → (y, z) ∈ U := fun x U hx hU h => by
    have hC : IsClosed (Prod.fst '' (closure E \ U)) :=
      ((hcl.diff hU).image continuous_fst).isClosed
    have hxC : x ∉ Prod.fst '' (closure E \ U) := by
      rintro ⟨⟨y, z⟩, ⟨hp, hpU⟩, rfl⟩
      exact hpU (h z (hprop _ hp hx))
    filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy z hz
    by_contra hn
    exact hy ⟨(y, z), ⟨subset_closure hz, hn⟩, rfl⟩
  have hhere : ∀ x z, (x, z) ∈ E →
      ∀ᶠ y in 𝓝 x, y ∈ O (x, z) ∧ (y, g (x, z) y) ∈ E ∩ V (x, z) := fun x z h => by
    filter_upwards [(hO _ h).mem_nhds (hpO _ h)] with y hy using ⟨hy, hgE _ h y hy⟩
  set A : Set ℂ := {x | ∃! z, (x, z) ∈ E}
  have key : ∀ x ∈ D, (∀ᶠ y in 𝓝 x, y ∈ A) ∨ ∀ᶠ y in 𝓝 x, y ∉ A := fun x hx => by
    rcases Classical.em (∃ z, (x, z) ∈ E) with ⟨z, hz⟩ | h
    · rcases Classical.em (∃ z', (x, z') ∈ E ∧ z' ≠ z) with ⟨z', hz', hne⟩ | h'
      · refine Or.inr ?_
        have hc : ∀ w (hw : (x, w) ∈ E), ContinuousAt (g (x, w)) x := fun w hw =>
          ((hg _ hw).continuousOn).continuousAt ((hO _ hw).mem_nhds (hpO _ hw))
        have hne' : g (x, z) x ≠ g (x, z') x := by
          rw [show g (x, z) x = z from hgp _ hz, show g (x, z') x = z' from hgp _ hz']
          exact hne.symm
        filter_upwards [hhere x z hz, hhere x z' hz',
          ((hc z hz).sub (hc z' hz')).eventually_ne (sub_ne_zero.2 hne')] with y h1 h2 h3 hy
        exact sub_ne_zero.1 h3 (hy.unique h1.2.1 h2.2.1)
      · refine Or.inl ?_
        filter_upwards [hhere x z hz, hnew x (V (x, z)) hx (hV _ hz) fun w hw => by
          rw [show w = z from by_contra fun hne => h' ⟨w, hw, hne⟩]; exact hpV _ hz] with y h1 h2
        exact ⟨g (x, z) y, h1.2.1, fun w hw => hgu _ hz (y, w) hw (h2 w hw) h1.1⟩
    · refine Or.inr ?_
      filter_upwards [hnew x ∅ hx isOpen_empty fun w hw => absurd ⟨w, hw⟩ h] with y hy ⟨w, hw, _⟩
      exact hy w hw
  have hall : D ⊆ A := by
    have h := hD.subset_or_subset (u := interior A) (v := interior Aᶜ) isOpen_interior
      isOpen_interior (disjoint_compl_right.mono interior_subset interior_subset)
      fun x hx => (key x hx).imp mem_interior_iff_mem_nhds.2 mem_interior_iff_mem_nhds.2
    exact h.elim (fun h => h.trans interior_subset) fun h => absurd hone (interior_subset (h hx₀))
  have hall' : ∀ x, x ∈ D → ∃ z, (x, z) ∈ E ∧ ∀ w, (x, w) ∈ E → w = z := fun x hx => hall hx
  choose! F hF hFu using hall'
  refine ⟨F, fun x hx => ?_, ?_⟩
  · refine (((hg _ (hF x hx)).contDiffAt ((hO _ (hF x hx)).mem_nhds (hpO _ (hF x hx)))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [hhere x _ (hF x hx), hDo.mem_nhds hx] with y hy hyD
    exact (hFu y hyD _ hy.2.1).symm
  · ext ⟨x, z⟩
    exact ⟨fun h => ⟨hsub _ h, hFu x (hsub _ h) z h⟩, fun ⟨hx, hz⟩ => by
      rw [show z = F x from hz]; exact hF x hx⟩

/-- A standard cap closed off by a graph over the open disc, which near the rim is a surface of
revolution with falling radius, is roundable. -/
theorem isRoundable_cap_graph {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F (ball 0 1))
    (hF2 : ∀ x ∈ ball (0 : ℂ) 1, 2 < F x) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ0 : ∀ z, 0 < μ z) (hμ1 : ∀ z ≤ 2, μ z = 1) (hμd : ∀ z, 2 < z → deriv μ z < 0)
    {T r : ℝ} (hT : 2 < T) (hr : r < 1)
    (hrim : ∀ x ∈ ball (0 : ℂ) 1, r < ‖x‖ → F x ≤ T ∧ ‖x‖ ^ 2 = μ (F x)) :
    IsRoundable (capBelow 2 ∪ {p : ℂ × ℝ | p.1 ∈ ball 0 1 ∧ p.2 = F p.1}) := by
  classical
  set q : ℝ → ℝ := fun z => μ z * capProfile (z - T)
  have hqs : ContDiff ℝ ∞ q := hμ.mul (contDiff_capProfile.comp (contDiff_id.sub contDiff_const))
  set R : Set (ℂ × ℝ) := {p | 2 < p.2 ∧ ‖p.1‖ ^ 2 = q p.2}
  have hμle : ∀ z, 2 < z → μ z < 1 := fun z hz => by
    have h := strictAntiOn_of_deriv_neg (convex_Ici 2) hμ.continuous.continuousOn
      fun w hw => hμd w (by simpa using hw)
    simpa [hμ1 2 le_rfl] using h (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz
  have hRle : ∀ p ∈ R, p.2 ≤ T + 1 := fun p hp => by
    by_contra h
    have hneg : capProfile (p.2 - T) < 0 := by
      rw [capProfile_eq_mul]
      nlinarith [capFactor_pos (p.2 - T)]
    have h2 : ‖p.1‖ ^ 2 = μ p.2 * capProfile (p.2 - T) := hp.2
    nlinarith [mul_neg_of_pos_of_neg (hμ0 p.2) hneg, sq_nonneg ‖p.1‖]
  have hRball : ∀ p ∈ R, p.1 ∈ ball (0 : ℂ) 1 := fun p hp => by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hp.2]
    calc μ p.2 * capProfile (p.2 - T) ≤ μ p.2 * 1 :=
          mul_le_mul_of_nonneg_left (capProfile_le_one _) (hμ0 _).le
      _ < 1 := by rw [mul_one]; exact hμle _ hp.1
  have hRbd : IsBounded R := ((isBounded_ball (x := (0 : ℂ)) (r := 1)).prod
    (isBounded_Icc 2 (T + 1))).subset fun p hp => ⟨hRball p hp, hp.1.le, hRle p hp⟩
  have hqd : ∀ p ∈ R, deriv q p.2 < 0 := fun p hp => by
    have hd : HasDerivAt q (deriv μ p.2 * capProfile (p.2 - T) +
        μ p.2 * deriv capProfile (p.2 - T)) p.2 :=
      ((hμ.differentiable (by simp) p.2).hasDerivAt).mul
        ((contDiff_capProfile.differentiable (by simp) _).hasDerivAt.comp_sub_const p.2 T)
    rw [hd.deriv]
    have hcp : 0 ≤ capProfile (p.2 - T) := by
      rw [capProfile_eq_mul]
      exact mul_nonneg (by linarith [hRle p hp]) (capFactor_pos _).le
    rcases le_or_gt p.2 T with h | h
    · rw [capProfile_of_nonpos (by linarith)]
      have : deriv capProfile (p.2 - T) ≤ 0 := antitone_capProfile.deriv_nonpos
      nlinarith [hμd _ hp.1, hμ0 p.2]
    · nlinarith [mul_neg_of_pos_of_neg (hμ0 p.2) (deriv_capProfile_neg (sub_pos.2 h)),
        mul_nonpos_of_nonpos_of_nonneg (hμd _ hp.1).le hcp]
  obtain ⟨F₀, hF₀, hR⟩ := exists_graph (E := R) (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    hRbd hRball
    (fun p hp hpb => by
      have hc : closure R ⊆ {p : ℂ × ℝ | 2 ≤ p.2 ∧ ‖p.1‖ ^ 2 = q p.2} :=
        closure_minimal (fun p hp => ⟨hp.1.le, hp.2⟩)
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_eq (continuous_fst.norm.pow 2) (hqs.continuous.comp continuous_snd)))
      obtain ⟨h1, h2⟩ := hc hp
      refine ⟨h1.lt_of_ne fun h => ?_, h2⟩
      have h3 : q p.2 = 1 := by
        show μ p.2 * capProfile (p.2 - T) = 1
        rw [← h, hμ1 2 le_rfl, capProfile_of_nonpos (by linarith), mul_one]
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), h2, h3] at hpb
      exact lt_irrefl _ hpb)
    (fun p hp => ⟨{p | 2 < p.2}, fun p => ‖p.1‖ ^ 2 - q p.2,
      isOpen_lt continuous_const continuous_snd, hp.1,
      (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hqs.comp contDiff_snd)).contDiffOn, by
        have hd : HasFDerivAt (fun p : ℂ × ℝ => ‖p.1‖ ^ 2 - q p.2)
            ((fderiv ℝ (fun x : ℂ => ‖x‖ ^ 2) p.1).comp (.fst ℝ ℂ ℝ) -
              (fderiv ℝ q p.2).comp (.snd ℝ ℂ ℝ)) p :=
          ((((contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) p.1).hasFDerivAt).comp p
            hasFDerivAt_fst).sub (((hqs.differentiable (by simp) p.2).hasFDerivAt).comp p
              hasFDerivAt_snd)
        rw [hd.fderiv]
        simpa using (hqd p hp).ne,
      fun x hx => ⟨fun h => sub_eq_zero.2 h.2, fun h => ⟨hx, sub_eq_zero.1 h⟩⟩⟩)
    (mem_ball_self one_pos) ⟨T + 1, ⟨by dsimp only; linarith, by simp [q, capProfile_eq_mul]⟩,
      fun z hz => by
        have h2 : q z = 0 := by simpa using hz.2.symm
        rw [show q z = μ z * ((1 - (z - T)) * capFactor (z - T)) by simp only [q, capProfile_eq_mul],
          mul_eq_zero, mul_eq_zero] at h2
        simp only [(hμ0 z).ne', (capFactor_pos _).ne', or_false, false_or] at h2
        linarith⟩
  have hR' : ∀ x ∈ ball (0 : ℂ) 1, (x, F₀ x) ∈ R := fun x hx => by rw [hR]; exact ⟨hx, rfl⟩
  have hFeq : ∀ x ∈ ball (0 : ℂ) 1, r < ‖x‖ → F x = F₀ x := fun x hx hxr => by
    obtain ⟨h1, h2⟩ := hrim x hx hxr
    have hm : (x, F x) ∈ R := ⟨hF2 x hx, by
      show ‖x‖ ^ 2 = μ (F x) * capProfile (F x - T)
      rw [capProfile_of_nonpos (by linarith), mul_one, h2]⟩
    rw [hR] at hm
    exact hm.2
  -- the amount of the vertical motion
  set s : ℂ → ℝ := fun x => if x ∈ ball (0 : ℂ) 1 then F₀ x - F x else 0
  set r' := max r 0
  have hr' : r' < 1 := max_lt hr one_pos
  have hs0 : ∀ x, r' < ‖x‖ → s x = 0 := fun x hx => by
    simp only [s]
    split_ifs with h
    · rw [hFeq x h (lt_of_le_of_lt (le_max_left _ _) hx), sub_self]
    · rfl
  have hs : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ ball (0 : ℂ) 1
    · refine ((hF₀.sub hF).contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [s, if_pos hy]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      rw [mem_ball_zero_iff, not_lt] at hx
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show r' < ‖x‖ by linarith)] with y hy using hs0 y hy
  have hKsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr'
  set C : Set ℝ := (F '' closedBall 0 r') ∪ (F₀ '' closedBall 0 r')
  have hC : IsCompact C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hKsub)).union
      ((isCompact_closedBall _ _).image_of_continuousOn (hF₀.continuousOn.mono hKsub))
  have hCne : C.Nonempty := ⟨F 0, Or.inl ⟨0, mem_closedBall_self (le_max_right _ _), rfl⟩⟩
  obtain ⟨lo, hlo, hlomin⟩ := hC.exists_isMinOn hCne continuousOn_id
  obtain ⟨hi, -, himax⟩ := hC.exists_isMaxOn hCne continuousOn_id
  have hlo2 : 2 < lo := by
    rcases hlo with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hF2 x (hKsub hx)
    · exact (hR' x (hKsub hx)).1
  obtain ⟨B, hB⟩ := (hs.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r') fun x hx => hs0 x
      (by simpa using hx)))
  obtain ⟨Φ, hΦ1, -, hΦs, hΦ0⟩ := exists_diffeomorph_shift hs (fun x => hB x)
    (l := 2) (a := lo) (b := hi) (u := hi + 1) hlo2 (lt_add_one hi)
  have hmove : ∀ x ∈ ball (0 : ℂ) 1, Φ (x, F x) = (x, F₀ x) := fun x hx => by
    rcases lt_or_ge r' ‖x‖ with h | h
    · rw [hΦ0 x _ (Or.inl (hs0 x h)), hFeq x hx (lt_of_le_of_lt (le_max_left _ _) h)]
    · have hxK : x ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 h
      have e : F x + s x = F₀ x := by simp only [s, if_pos hx]; ring
      have hm : F x ∈ C := Or.inl ⟨x, hxK, rfl⟩
      have hm' : F₀ x ∈ C := Or.inr ⟨x, hxK, rfl⟩
      have h1 : F x ∈ Icc lo hi := ⟨hlomin hm, himax hm⟩
      have h2 : F₀ x ∈ Icc lo hi := ⟨hlomin hm', himax hm'⟩
      rw [hΦs x _ h1 (by rw [e]; exact h2), e]
  have hcap : ∀ p ∈ capBelow 2, Φ p = p := fun p hp =>
    hΦ0 p.1 p.2 (Or.inr fun h => not_lt.2 hp.1 h.1)
  refine IsRoundable.of_image Φ ?_
  have htarget : IsRoundable {p : ℂ × ℝ | ‖p.1‖ ^ 2 = capProfile (2 - p.2) * q p.2} := by
    refine isRoundable_revolution (m := 1) (M := T + 1) (q := fun z => capProfile (2 - z) * q z)
      (k := fun z => capFactor (2 - z) * μ z * capFactor (z - T)) (by linarith)
      (((contDiff_capFactor.comp (contDiff_const.sub contDiff_id)).mul hμ).mul
        (contDiff_capFactor.comp (contDiff_id.sub contDiff_const)))
      (fun z => mul_pos (mul_pos (capFactor_pos _) (hμ0 z)) (capFactor_pos _)) fun z => ?_
    simp only [q, capProfile_eq_mul]
    ring
  convert htarget using 1
  ext p
  rw [image_union, mem_union, mem_ofPred_eq]
  have hcapim : Φ '' capBelow 2 = capBelow 2 := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ (hcap q hq).symm ▸ hq, fun h => ⟨p, h, hcap p h⟩⟩
  have hgraph : Φ '' {p : ℂ × ℝ | p.1 ∈ ball 0 1 ∧ p.2 = F p.1} = R := by
    rw [hR]
    ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨y, w⟩, ⟨hy, rfl : w = F y⟩, e⟩
      rw [hmove y hy] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, rfl : z = F₀ x⟩
      exact ⟨(x, F x), ⟨hx, rfl⟩, hmove x hx⟩
  rw [hcapim, hgraph]
  rcases le_or_gt p.2 2 with h | h
  · have hq1 : q p.2 = 1 := by
      show μ p.2 * capProfile (p.2 - T) = 1
      rw [hμ1 _ h, capProfile_of_nonpos (by linarith), mul_one]
    rw [hq1, mul_one]
    exact ⟨fun hh => hh.elim (fun hh => hh.2) fun hh => absurd hh.1 (not_lt.2 h),
      fun hh => Or.inl ⟨h, hh⟩⟩
  · rw [capProfile_of_nonpos (show 2 - p.2 ≤ 0 by linarith), one_mul]
    exact ⟨fun hh => hh.elim (fun hh => absurd hh.1 (not_le.2 h)) fun hh => hh.2,
      fun hh => Or.inr ⟨h, hh⟩⟩

end Canon.Alexander

end
