import Canon.Lemmas.Skein.SLnCut.SweepGeneric
import Canon.Lemmas.Skein.SLnCut.SweepSeparate
import Canon.Lemmas.Skein.SLnCut.SweepChain

/-!
# Small parameters of a window agree

By steps a web becomes generic for the sweep.  Between two events the sum does not depend on the
level, on one level it does not depend on `ε` if exchanges keep sums, and events keep sums.  So
small good parameters give equal sums.

## Main results

* `Skein.SLnCut.IsSweepWindow.hasSweepSum_eq_of_isSweepGeneric`: two parameters of a generic web.
* `Skein.SLnCut.IsSweepWindow.paramsAgree`: small parameters agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Relation

universe u

noncomputable section

namespace Skein.SLnCut.IsSweepWindow

open KRel Fibred

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {f : FramedWeb (𝓡∂ 2) S₀ n → M}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  (hw : IsSweepWindow o A ch ψ χ U Kc)
include hw

omit [T2Space S₀] [T2Space S] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- The level of a good parameter has no events. -/
theorem notMem_sweepEvents_of_isSweepGood {a : ℝ × ℝ}
    (hd : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
    (hg : IsSweepGood n A ψ χ Kc {a} c e) {δ : ℝ} :
    ∀ q ∈ sweepEvents ψ U δ c e, q 0 + a.1 ≠ 0 := by
  obtain ⟨Φ, hΦ, hΦb⟩ := hd
  obtain ⟨hp, hK, hT⟩ := hg
  have hpm : IsWebParam n (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) := by
    rw [← hΦ]
    exact hp.tangentMap_diffeomorph Φ hΦb
  have hF := hw.isWallChart.isFibreChart
  have key : ∀ (γ γ' : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t : ℝ)
      (q : Coords), (∀ r, (γ' r).proj = wallPush ψ χ a (γ r).proj) → IsFramedCurve γ' s →
      IsFramedCurve γ s → s ∈ 𝓝 t → q ∈ U → (γ t).proj = ψ q → (γ' t).proj.1 ∈ A →
      IsTransverseAtB (𝓡∂ 2) A (fun r => (γ' r).proj.1) t → deriv (coordX ψ γ) t ≠ 0 := by
    intro γ γ' s t q hγ hfr' hfr hs hq hγt hA htr hd0
    have hr' : (γ' t).proj ∈ range ψ := by
      rw [hγ, hγt, wallPush, hF.implant_apply]
      exact mem_range_self _
    refine fibreCoord_zero_ne_zero hw.isWallChart hs hfr'.1 hr' hA htr ?_
    refine (hw.deriv_coordX hfr' hs hr').symm.trans ?_
    have hc : ContinuousAt (fun r => (γ r).proj) t :=
      (hfr.1.continuousOn t (mem_of_mem_nhds hs)).continuousAt hs
    have heq : coordX ψ γ' =ᶠ[𝓝 t] fun r => coordX ψ γ r + a.1 := by
      filter_upwards [hc.preimage_mem_nhds (hw.isOpen_image.mem_nhds ⟨q, hq, hγt.symm⟩)]
        with r ⟨q', hq', hr⟩
      have hr : ψ q' = (γ r).proj := hr
      rw [coordX, coordX, hγ, ← hr, hw.wallPush_apply a hq', hF.fibreInv_apply, hF.fibreInv_apply]
      simp
    rw [heq.deriv_eq, deriv_add_const, hd0]
  obtain ⟨hend, hcirc, hedge, -⟩ := hT a rfl
  rintro q ⟨hqU, -, hq⟩ h0
  have hmemA : ∀ p ∈ Sigma.fst '' webFrames c e, p = ψ q → (wallPush ψ χ a p).1 ∈ A :=
    fun p hp' hpq => (hiff p (interior_subset (hK hp'))).2 ⟨q, hqU, hpq.symm, h0⟩
  rcases hq with ⟨i, t, ht, hd0⟩ | ⟨j, t, ht, htq, hd0⟩ | ⟨x, hx⟩
  · have hA := hmemA _ (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)) ht
    exact key (c i) (moved (wallPush ψ χ a) c i) univ t q (fun _ => rfl) (hpm.1 i).1 (hp.1 i).1
      univ_mem hqU ht hA (hcirc i t hA) hd0
  · have hA := hmemA _ (mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) htq
    exact key (e j) (moved (wallPush ψ χ a) e j) (Icc 0 1) t q (fun _ => rfl) (hpm.2.1 j).1
      (hp.2.1 j).1 (Icc_mem_nhds ht.1 ht.2) hqU htq hA (hedge j t ht hA) hd0
  · exact hend x (hmemA _ (mem_fst_webFrames_iff.2
      (.inr ⟨x.1, endTime x.2, by cases x.2 <;> simp [endTime], rfl⟩)) hx)

variable (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) (hj : IsCutMap pr A)
  (hn : 2 ≤ n) (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f) {r : ℝ}
  (hd : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r,
    ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
  (hiff : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r, ∀ p ∈ Kc,
    (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
  (hHX : IsExchangeInvariant pr A ψ χ U f Kc (Metric.ball 0 r))
  (hEV : IsEventInvariant pr A ψ χ U f Kc (Metric.ball 0 r)) {δ : ℝ}
  (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ Kc → |q 0| ≤ δ → q ∈ U) (hrδ : r ≤ δ)
include hchart hj hn hfun htwist hd hiff hHX hEV hmargin hrδ

/-- **Two parameters of a generic web.**  If exchanges and events keep sums, two small good
parameters of a generic web give equal sums. -/
theorem hasSweepSum_eq_of_isSweepGeneric {a a' : ℝ × ℝ} (ha : a ∈ Metric.ball (0 : ℝ × ℝ) r)
    (ha' : a' ∈ Metric.ball (0 : ℝ × ℝ) r) (hgood : IsSweepGood n A ψ χ Kc {a, a'} c e)
    (hgen : IsSweepGeneric ψ U δ c e) {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) {m m' : M}
    (hm : HasSweepSum pr A ψ χ f a W m) (hm' : HasSweepSum pr A ψ χ f a' W m') : m = m' := by
  wlog hle : a.1 ≤ a'.1 generalizing a a' m m'
  · exact (this ha' ha (by rwa [pair_comm]) hm' hm (le_of_not_ge hle)).symm
  obtain ⟨hp, hK, hT⟩ := hgood
  have hKK : Sigma.fst '' webFrames c e ⊆ Kc := hK.trans interior_subset
  have hga : IsSweepGood n A ψ χ Kc {a} c e :=
    ⟨hp, hK, fun b hb => hT b (.inl hb)⟩
  have hga' : IsSweepGood n A ψ χ Kc {a'} c e :=
    ⟨hp, hK, fun b hb => hT b (.inr hb)⟩
  have hcoord : ∀ w z : ℝ, |w| < r → |z| < r → (w, z) ∈ Metric.ball (0 : ℝ × ℝ) r :=
    fun w z h1 h2 => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨h1, h2⟩
  have habs : ∀ {b : ℝ × ℝ}, b ∈ Metric.ball (0 : ℝ × ℝ) r → |b.1| < r ∧ |b.2| < r :=
      fun {b} hb => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hb
    exact hb
  have hwin : ∀ w ∈ Icc a.1 a'.1, |w| < r := fun w hw' => abs_lt.2
    ⟨by linarith [(abs_lt.1 (habs ha).1).1, hw'.1], by linarith [(abs_lt.1 (habs ha').1).2, hw'.2]⟩
  set B : Set ℝ := (fun q : Coords => -q 0) '' sweepEvents ψ U δ c e
  have hB : B.Finite := (hw.finite_sweepEvents_of_isSweepGeneric hp hKK hmargin hgen).image _
  have hreg : ∀ w, w ∉ B → ∀ q ∈ sweepEvents ψ U δ c e, q 0 + w ≠ 0 :=
    fun w hw' q hq h => hw' ⟨q, hq, by linarith⟩
  have hnotB : ∀ {b : ℝ × ℝ}, b ∈ Metric.ball (0 : ℝ × ℝ) r → IsSweepGood n A ψ χ Kc {b} c e →
      b.1 ∉ B := by
    rintro b hb hg ⟨q, hq, hqb⟩
    exact hw.notMem_sweepEvents_of_isSweepGood (hd b hb) (hiff b hb) hg q hq (by linarith)
  have hgd : ∀ w z, |w| < r → |z| < r → w ∉ B →
      InjOn (levelHeight z) (levelPoints ψ U (webFrames c e) w) →
      IsSweepGood n A ψ χ Kc {(w, z)} c e := fun w z h1 h2 h3 h4 =>
    hw.isSweepGood_of_notMem_sweepEvents (hiff _ (hcoord w z h1 h2)) hp hK
      (h1.le.trans hrδ) (hreg w h3) h4
  have hex : ∀ b ∈ Metric.ball (0 : ℝ × ℝ) r, IsSweepGood n A ψ χ Kc {b} c e →
      ∃ k, HasSweepSum pr A ψ χ f b W k := fun b hb hg =>
    (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd b hb) hp hf hv hs (hf ▸ hKK)
      (hg.2.2 b rfl)).exists
  -- the value on a level
  set F : ℝ → M := fun w => Classical.epsilon fun k => ∃ z, (w, z) ∈ Metric.ball (0 : ℝ × ℝ) r ∧
    IsSweepGood n A ψ χ Kc {(w, z)} c e ∧ HasSweepSum pr A ψ χ f (w, z) W k
  have hF : ∀ w z, (w, z) ∈ Metric.ball (0 : ℝ × ℝ) r → IsSweepGood n A ψ χ Kc {(w, z)} c e →
      ∀ k, HasSweepSum pr A ψ χ f (w, z) W k → k = F w := by
    intro w z hb hg k hk
    obtain ⟨k₀, hk₀⟩ := hex _ hb hg
    obtain ⟨z₁, hb₁, hg₁, hk₁⟩ : ∃ z₁, (w, z₁) ∈ Metric.ball (0 : ℝ × ℝ) r ∧
        IsSweepGood n A ψ χ Kc {(w, z₁)} c e ∧ HasSweepSum pr A ψ χ f (w, z₁) W (F w) :=
      Classical.epsilon_spec (p := fun k => ∃ z, (w, z) ∈ Metric.ball (0 : ℝ × ℝ) r ∧
        IsSweepGood n A ψ χ Kc {(w, z)} c e ∧ HasSweepSum pr A ψ χ f (w, z) W k)
        ⟨k₀, z, hb, hg, hk₀⟩
    exact hw.hasSweepSum_eq_of_level hchart hj hn hfun htwist hd hiff hHX hmargin
      ((habs hb).1.trans_le hrδ) hb hb₁ hf hv hs
      ⟨hp, hK, by rintro _ (rfl | rfl); exacts [hg.2.2 _ rfl, hg₁.2.2 _ rfl]⟩
      (hf ▸ hw.finite_levelPoints hp hKK hmargin hgen ((habs hb).1.le.trans hrδ)) hk hk₁
  have hpick : ∀ w, |w| < r → ∃ z, |z| < r ∧
      ∀ᶠ w' in 𝓝 w, InjOn (levelHeight z) (levelPoints ψ U (webFrames c e) w') := by
    intro w hwr
    obtain ⟨z, hz, hz'⟩ := ((Ioo_infinite (neg_lt_self ((abs_nonneg w).trans_lt hwr))).sdiff
      (eventually_cofinite.1 (hw.eventually_injOn_levelHeight hp hKK hmargin hgen
        (hwr.trans_le hrδ)))).nonempty
    exact ⟨z, abs_lt.2 ⟨hz.1, hz.2⟩, not_not.1 hz'⟩
  rw [hF a.1 a.2 ha hga m hm, hF a'.1 a'.2 ha' hga' m' hm']
  refine eq_of_forall_crossing hB hle (hnotB ha hga) (hnotB ha' hga')
    (fun x y hx hxy hy hdis => ?_) fun z hzB hz hz' η₀ hη₀ honly hz₁ hz₂ => ?_
  · have : PreconnectedSpace (Icc x y) := Subtype.preconnectedSpace isPreconnected_Icc
    suffices hloc : IsLocallyConstant fun w : Icc x y => F w from
      hloc.apply_eq_of_preconnectedSpace ⟨x, left_mem_Icc.2 hxy⟩ ⟨y, right_mem_Icc.2 hxy⟩
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨w, hwI⟩ => ?_
    have hwr : ∀ u ∈ Icc x y, |u| < r ∧ u ∉ B := fun u hu =>
      ⟨hwin u ⟨hx.trans hu.1, hu.2.trans hy⟩, disjoint_left.1 hdis hu⟩
    obtain ⟨z, hzr, hz⟩ := hpick w (hwr w hwI).1
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hz
    filter_upwards [(continuous_subtype_val.tendsto (⟨w, hwI⟩ : Icc x y)).eventually
      (Metric.ball_mem_nhds w hρ)] with ⟨w', hw'I⟩ hw'
    have hseg : ∀ u ∈ Icc (0 : ℝ) 1, w + u * (w' - w) ∈ Icc x y ∧ dist (w + u * (w' - w)) w < ρ :=
      fun u hu => by
        refine ⟨⟨by nlinarith [hu.1, hu.2, hwI.1, hw'I.1],
          by nlinarith [hu.1, hu.2, hwI.2, hw'I.2]⟩, ?_⟩
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu.2)
          (by simpa [Real.dist_eq] using hw')
    have hg : ∀ u ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ Kc {(w + u * (w' - w), z)} c e :=
      fun u hu => hgd _ _ (hwr _ (hseg u hu).1).1 hzr (hwr _ (hseg u hu).1).2 (hball (hseg u hu).2)
    have hg0 : IsSweepGood n A ψ χ Kc {(w, z)} c e := by simpa using hg 0 (by simp)
    have hg1 : IsSweepGood n A ψ χ Kc {(w', z)} c e := by simpa using hg 1 (by simp)
    have hb0 := hcoord w z (hwr w hwI).1 hzr
    have hb1 := hcoord w' z (hwr w' hw'I).1 hzr
    obtain ⟨k, hk⟩ := hex _ hb0 hg0
    obtain ⟨k', hk'⟩ := hex _ hb1 hg1
    show F w' = F w
    rw [← hF w z hb0 hg0 k hk, ← hF w' z hb1 hg1 k' hk']
    symm
    exact hw.hasSweepSum_eq_of_family hj hn hfun htwist (C := fun _ => c) (D := fun _ => e)
      (fun i => ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
        (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩)
      (fun j => ⟨(hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
        (hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
      (b := fun u => (w + u * (w' - w), z))
      ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const)
      (fun u hu => hd _ (hcoord _ _ (hwr _ (hseg u hu).1).1 hzr)) hg (W := W) (W' := W) (s := s)
      hf hv hs hf hv hs (by simpa using hk) (by simpa using hk')
  obtain ⟨q, hq, rfl⟩ := hzB
  obtain ⟨ε, hεr, hε⟩ := hpick (-q 0) (hwin _ ⟨hz.le, hz'.le⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hε
  set η₁ := min η₀ ρ
  have hη₁ : 0 < η₁ := lt_min hη₀ hρ
  have hnear : ∀ η : ℝ, |η| < η₁ → |-q 0 + η| < r ∧
      InjOn (levelHeight ε) (levelPoints ψ U (webFrames c e) (-q 0 + η)) := fun η hη => by
    have h0 := lt_min_iff.1 hη
    obtain ⟨h1, h2⟩ := abs_lt.1 h0.1
    exact ⟨hwin _ ⟨by linarith, by linarith⟩, hball (by simpa [Real.dist_eq] using h0.2)⟩
  have hgood' : ∀ η : ℝ, η ≠ 0 → |η| < η₁ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e :=
    fun η hne hη => hgd _ _ (hnear η hη).1 hεr (fun h => hne (by
      have h0 := lt_min_iff.1 hη
      have h1 := honly ⟨⟨by linarith [(abs_lt.1 h0.1).1], by linarith [(abs_lt.1 h0.1).2]⟩, h⟩
      rw [mem_singleton_iff] at h1
      linarith)) (hnear η hη).2
  have hlevel : |q 0| + η₁ ≤ δ := by
    have h1 := hwin (-q 0 - η₀) ⟨hz₁, by linarith⟩
    have h2 := hwin (-q 0 + η₀) ⟨by linarith, hz₂⟩
    rw [abs_lt] at h1 h2
    have h3 : η₁ ≤ η₀ := min_le_left _ _
    rcases abs_cases (q 0) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨η, hη, heq⟩ := hEV hp hf hv (hf ▸ hK) hgen hq hη₁
    (fun η hη => hcoord _ _ (hnear η hη).1 hεr) hlevel
    (hf ▸ (by simpa using hball (dist_self (-q 0) ▸ hρ))) hgood'
  refine ⟨η, ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩, ?_⟩
  have hp1 := hnear η (by rw [abs_of_pos hη.1]; exact hη.2)
  have hm1 := hnear (-η) (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2)
  have hg1 := hgood' η hη.1.ne' (by rw [abs_of_pos hη.1]; exact hη.2)
  have hg2 := hgood' (-η) (neg_ne_zero.2 hη.1.ne') (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2)
  simp only [← sub_eq_add_neg] at hm1 hg2
  obtain ⟨k, hk⟩ := hex _ (hcoord _ _ hm1.1 hεr) hg2
  obtain ⟨k', hk'⟩ := hex _ (hcoord _ _ hp1.1 hεr) hg1
  rw [← hF _ _ (hcoord _ _ hm1.1 hεr) hg2 k hk, ← hF _ _ (hcoord _ _ hp1.1 hεr) hg1 k' hk']
  exact heq hk hk'

omit hd hiff hHX hEV hmargin hrδ in
/-- **Small parameters agree**, if exchanges and events with small parameters keep sums. -/
theorem paramsAgree (hHX : ∃ T ∈ 𝓝 (0 : ℝ × ℝ), IsExchangeInvariant pr A ψ χ U f Kc T)
    (hEV : ∃ T ∈ 𝓝 (0 : ℝ × ℝ), IsEventInvariant pr A ψ χ U f Kc T) :
    ParamsAgree pr A ψ χ f Kc := by
  obtain ⟨δ, hδ, hmargin, hgeneric⟩ := hw.exists_isSweepGeneric hchart
  obtain ⟨T₁, hT₁, hHX⟩ := hHX
  obtain ⟨T₂, hT₂, hEV⟩ := hEV
  obtain ⟨r₀, hr₀, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hT₁ (inter_mem hT₂ hw.eventually_fst_mem_iff))
  set r := min δ (min r₀ r₁)
  have hr : 0 < r := lt_min hδ (lt_min hr₀ hr₁)
  have hsub' : Metric.ball (0 : ℝ × ℝ) r ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hd : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r,
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x := fun a ha => by
    obtain ⟨φ, -, hφ, hb⟩ := hfam a ((mem_ball_zero_iff.1 ha).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨φ 1, funext fun x => by rw [hφ, Real.smoothTransition.one, one_smul], hb 1⟩
  have hiff : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r, ∀ p ∈ Kc,
      (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0 :=
    fun a ha => (hsub (hsub' ha)).2.2
  have hHX' : IsExchangeInvariant pr A ψ χ U f Kc (Metric.ball 0 r) :=
    fun _ _ _ _ _ hp hf hv hK _ _ _ h0 hT => hHX hp hf hv hK h0
      fun η hη => (hsub (hsub' (hT η hη))).1
  have hEV' : IsEventInvariant pr A ψ χ U f Kc (Metric.ball 0 r) :=
    fun _ _ _ _ _ hp hf hv hK _ hg _ hq _ _ h0 hT => hEV hp hf hv hK hg hq h0
      fun η hη => (hsub (hsub' (hT η hη))).2.1
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, ?_⟩
  rintro ⟨a, a'⟩ hz nC₀ nE₀ c₀ e₀ W hf₀ hv₀ hg₀ m m' hm hm'
  rw [Prod.dist_eq, max_lt_iff] at hz
  have ha : a ∈ Metric.ball (0 : ℝ × ℝ) r := hz.1
  have ha' : a' ∈ Metric.ball (0 : ℝ × ℝ) r := hz.2
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  have hg : IsSweepGood n A ψ χ Kc {a, a'} c e := by
    have h1 := isSweepGood_congr (b := a) hj (hd a ha)
      (⟨hg₀.1, hg₀.2.1, fun b hb => hg₀.2.2 b (.inl hb)⟩ : IsSweepGood n A ψ χ Kc {a} c₀ e₀)
      hp (hf.symm.trans hf₀) (hv.symm.trans hv₀)
    have h2 := isSweepGood_congr (b := a') hj (hd a' ha')
      (⟨hg₀.1, hg₀.2.1, fun b hb => hg₀.2.2 b (.inr hb)⟩ : IsSweepGood n A ψ χ Kc {a'} c₀ e₀)
      hp (hf.symm.trans hf₀) (hv.symm.trans hv₀)
    exact ⟨hp, h1.2.1, by rintro b (rfl | rfl); exacts [h1.2.2 _ rfl, h2.2.2 _ rfl]⟩
  obtain ⟨c', e', hchain, -, hgen⟩ := hgeneric n nC nE c e {a, a'} ((finite_singleton _).insert _)
    (fun b hb => hd b (by rcases hb with rfl | rfl <;> assumption)) hg
  -- the steps keep the two sums
  obtain ⟨W', hf', hv', hs', hm₁, hm₂, hg'⟩ : ∃ W' : FramedWeb (𝓡∂ 2) S n,
      W'.frames = webFrames c' e' ∧ W'.vertices = webVertices e' ∧ W'.states = webStates e' s ∧
      HasSweepSum pr A ψ χ f a W' m ∧ HasSweepSum pr A ψ χ f a' W' m' ∧
      IsSweepGood n A ψ χ Kc {a, a'} c' e' := by
    clear hgen
    suffices key : ∀ y, ReflTransGen (SweepStep n A ψ χ Kc {a, a'}) (c, e) y →
        ∃ W' : FramedWeb (𝓡∂ 2) S n, W'.frames = webFrames y.1 y.2 ∧
          W'.vertices = webVertices y.2 ∧ W'.states = webStates y.2 s ∧
          HasSweepSum pr A ψ χ f a W' m ∧ HasSweepSum pr A ψ χ f a' W' m' ∧
          IsSweepGood n A ψ χ Kc {a, a'} y.1 y.2 from key _ hchain
    intro y hy
    induction hy with
    | refl => exact ⟨W, hf, hv, hs, hm, hm', hg⟩
    | @tail y z _ hyz ih =>
      obtain ⟨V, h1, h2, h3, h4, h5, -⟩ := ih
      obtain ⟨hpz, hKz, hTz⟩ := hyz.isSweepGood
      let V' : FramedWeb (𝓡∂ 2) S n :=
        ⟨_, _, _, nC, nE, z.1, z.2, s, hpz, rfl, rfl, rfl⟩
      obtain ⟨k, hk, -⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist (hd a ha) (W := V')
        hpz rfl rfl rfl (hKz.trans interior_subset) (hTz a (.inl rfl))
      obtain ⟨k', hk', -⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist (hd a' ha') (W := V')
        hpz rfl rfl rfl (hKz.trans interior_subset) (hTz a' (.inr rfl))
      refine ⟨V', rfl, rfl, rfl, ?_, ?_, hyz.isSweepGood⟩
      · rwa [hw.hasSweepSum_sweepStep hj hn hfun htwist (hd a ha)
          (.inl rfl : a ∈ ({a, a'} : Set (ℝ × ℝ))) hyz h1 h2 h3 (W' := V') rfl rfl rfl h4 hk]
      · rwa [hw.hasSweepSum_sweepStep hj hn hfun htwist (hd a' ha')
          (.inr rfl : a' ∈ ({a, a'} : Set (ℝ × ℝ))) hyz h1 h2 h3 (W' := V') rfl rfl rfl h5 hk']
  exact hw.hasSweepSum_eq_of_isSweepGeneric hchart hj hn hfun htwist hd hiff hHX' hEV' hmargin
    (min_le_left _ _) ha ha' hg' hgen hf' hv' hs' hm₁ hm₂

end Skein.SLnCut.IsSweepWindow
