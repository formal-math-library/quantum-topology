import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Rounding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The rounded corner of two half spaces

Where a function is regular on a compact side and transversal to its edge, the part of the side
where the function is not negative is pushed by a flow into a compact side inside it, whose edge
has the Euler characteristics of the two faces together.

Route: outside the side the function is changed to one that is regular at all its zeros; the inner
side is the rounded corner of the two functions lowered a little, and the flow that raises both at
unit speed carries each face onto its part of the new edge.

## Main results

* `Canon.Sutured.exists_roundedCorner`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k v p q u : N → ℝ} {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
  {τ δ : ℝ}

/-- A raising flow raises the two functions in either order. -/
private theorem raisingFlow_symm (h : IsRaisingFlow Φ X p q τ) : IsRaisingFlow Φ X q p τ :=
  ⟨h.isFlow, h.pos, h.contMDiff_right, h.contMDiff_left, h.rises_right, h.rises_left⟩

/-- A raising flow raises the functions lowered by a small constant. -/
private theorem raisingFlow_sub (h : IsRaisingFlow Φ X p q τ) {c : ℝ} (hc : 0 ≤ c)
    (hcτ : c < τ) : IsRaisingFlow Φ X (fun x => p x - c) (fun x => q x - c) (τ - c) := by
  have key : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ y, |f y| < τ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = (1 : ℝ)) →
      ∀ y, |f y - c| < τ - c →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f x - c) y (X y) = (1 : ℝ) := fun {f} hf hr y hy => by
    have hlt : |f y| < τ := by
      have := abs_sub_abs_le_abs_sub (f y) c
      rw [abs_of_nonneg hc] at this
      linarith
    obtain ⟨γ, hγ, -, hd⟩ := exists_curve_hasDerivAt y (X y)
    exact ((hd _ ((hf.sub contMDiff_const).mdifferentiableAt (by simp))).unique
      ((hd f (hf.mdifferentiableAt (by simp))).sub_const c)).trans (hr y hlt)
  exact ⟨h.isFlow, sub_pos.2 hcτ, h.contMDiff_left.sub contMDiff_const,
    h.contMDiff_right.sub contMDiff_const, key h.contMDiff_left h.rises_left,
    key h.contMDiff_right h.rises_right⟩

variable [T2Space N] [CompactSpace N]

omit [CompactSpace N] [T2Space N] in
/-- A face crosses to its part of the new edge: a homeomorphism along the orbits. -/
private theorem hasEulerChar_face (h : IsRaisingFlow Φ X p q τ) (hu : Continuous u)
    (hδ : 0 < δ) (hδτ : 128 * δ ≤ τ)
    (hlin : ∀ x t, 0 ≤ p x → 0 ≤ q x → |t| ≤ 5 * δ → u x + t < 7 * δ → u (Φ t x) = u x + t)
    (hzero : ∀ x, p x = 0 → 0 ≤ q x → -(4 * δ) ≤ u x ∧ u x ≤ -δ)
    (hedge : ∀ y, u y = 0 → 0 ≤ p y ∧ 0 ≤ q y ∧ (p y ≤ q y → p y ≤ 4 * δ)) {a : ℤ}
    (ha : HasEulerChar ↥{x | p x = 0 ∧ 0 ≤ q x} a) :
    HasEulerChar ↥({x | u x = 0} ∩ {x | p x ≤ q x}) a := by
  have hp := h.contMDiff_left.continuous
  have hτ : ∀ {t : ℝ}, |t| ≤ 5 * δ → |t| < τ / 8 := fun ht => by linarith
  have hback : ∀ s z, Φ (-s) (Φ s z) = z := fun s z => by
    rw [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero]
  have hto : ∀ x, p x = 0 → 0 ≤ q x → u (Φ (-u x) x) = 0 ∧ p (Φ (-u x) x) = -u x ∧
      -u x ≤ q (Φ (-u x) x) := fun x hx hx' => by
    obtain ⟨h1, h2⟩ := hzero x hx hx'
    have ht : |-u x| ≤ 5 * δ := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨(hlin x _ hx.ge hx' ht (by linarith)).trans (add_neg_cancel _),
      ((raisingFlow_symm h).apply_right (by linarith [h.pos]) (hτ ht) (by linarith)).trans
        (by rw [hx, zero_add]),
      h.le_right (by linarith [h.pos]) (hτ ht) (by linarith) (by linarith)⟩
  have hfrom : ∀ y, u y = 0 → p y ≤ q y → p (Φ (-p y) y) = 0 ∧ 0 ≤ q (Φ (-p y) y) ∧
      u (Φ (-p y) y) = -p y := fun y hy hle => by
    obtain ⟨h1, h2, h3⟩ := hedge y hy
    have h4 := h3 hle
    have ht : |-p y| ≤ 5 * δ := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨((raisingFlow_symm h).apply_right (by linarith [h.pos]) (hτ ht) (by linarith)).trans
        (add_neg_cancel _),
      h.le_right (by linarith [h.pos]) (hτ ht) (by linarith) (by linarith [h.pos]),
      (hlin y _ h1 h2 ht (by linarith)).trans (by rw [hy, zero_add])⟩
  let e : {x | p x = 0 ∧ 0 ≤ q x} ≃ₜ ↥({x | u x = 0} ∩ {x | p x ≤ q x}) :=
    { toFun := fun x => ⟨Φ (-u x) x, (hto x x.2.1 x.2.2).1,
        (hto x x.2.1 x.2.2).2.1.trans_le (hto x x.2.1 x.2.2).2.2⟩
      invFun := fun y => ⟨Φ (-p y) y, (hfrom y y.2.1 y.2.2).1, (hfrom y y.2.1 y.2.2).2.1⟩
      left_inv := fun x => Subtype.ext (by simp only [(hto x x.2.1 x.2.2).2.1, hback])
      right_inv := fun y => Subtype.ext (by simp only [(hfrom y y.2.1 y.2.2).2.2, hback])
      continuous_toFun := ((h.isFlow.contMDiff.continuous.comp
        (hu.neg.prodMk continuous_id)).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((h.isFlow.contMDiff.continuous.comp
        (hp.neg.prodMk continuous_id)).comp continuous_subtype_val).subtype_mk _ }
  exact ha.of_homeomorph e

/-- A function regular at its zeros in a side, changed outside it to one regular at all its
zeros, is transversal to the edge as before; a flow raises the two, and where both are small they
are independent. -/
private theorem exists_raising (hk : Chartwise.IsCompactSide k)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ x, 0 ≤ k x → v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x)) :
    ∃ (v' : N → ℝ) (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ),
      (∀ x, 0 ≤ k x → v' x = v x) ∧ IsRaisingFlow Φ X k v' τ ∧
      ∀ x, |k x| < τ → |v' x| < τ →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v' y)) x) := by
  have hn0 : ∀ x, expNegInvGlue (-k x) = 0 ↔ 0 ≤ k x := fun x =>
    ⟨fun h => le_of_not_gt fun hlt => (expNegInvGlue.pos_of_pos (neg_pos.2 hlt)).ne' h,
      fun h => expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h)⟩
  obtain ⟨v', hv', hreg', hzero⟩ := exists_regular_sub_mul hv
    (n := fun x => expNegInvGlue (-k x))
    (expNegInvGlue.contDiff.contMDiff.comp hk.contMDiff.neg) (fun x => expNegInvGlue.nonneg _)
    fun x hx => hreg x ((hn0 x).1 hx)
  have hin : ∀ x, 0 ≤ k x → v' x = v x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v' x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x :=
    fun x hx => hzero x ((hn0 x).2 hx)
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => hf.mdifferentiableAt (by simp)
  have htr' : ∀ x, k x = 0 → v' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v' y)) x) := fun x hx hx' w => by
    obtain ⟨h1, h2⟩ := hin x hx.ge
    obtain ⟨z, hz⟩ := htr x hx (h1 ▸ hx') w
    refine ⟨z, Eq.trans ?_ hz⟩
    refine (mfderiv_pair_apply (hd hk.contMDiff x) (hd hv' x) z).trans
      (Eq.trans ?_ (mfderiv_pair_apply (hd hk.contMDiff x) (hd hv x) z).symm)
    rw [h2]
    rfl
  obtain ⟨Φ, X, τ, V, hflow, -, -, -⟩ := exists_isRaisingFlow hk.contMDiff hv'
    (d := fun _ => (0 : ℝ)) contMDiff_const hk.regular hreg' htr' (C := ∅) isCompact_empty
    (fun x hx => absurd hx (notMem_empty x)) fun x hx => absurd hx (notMem_empty x)
  set S := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v' y)) x)}ᶜ
  have hS : IsCompact S := (IsOpen.isClosed_compl (isOpen_iff_mem_nhds.2 fun x hx =>
    eventually_surjective_mfderiv_prod hk.contMDiff hv' hx)).isCompact
  obtain ⟨r, hr, hrS⟩ := hS.exists_forall_le' (a := (0 : ℝ))
    (hk.contMDiff.continuous.abs.max hv'.continuous.abs).continuousOn fun x hx => by
      refine (le_max_of_le_left (abs_nonneg _)).lt_of_ne' fun h0 => hx ?_
      obtain ⟨h1, h2⟩ := max_le_iff.1 h0.le
      exact htr' x (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)
  refine ⟨v', Φ, X, min τ r, fun x hx => (hin x hx).1,
    ⟨hflow.isFlow, lt_min hflow.pos hr, hflow.contMDiff_left, hflow.contMDiff_right,
      fun y hy => hflow.rises_left y (hy.trans_le (min_le_left _ _)),
      fun y hy => hflow.rises_right y (hy.trans_le (min_le_left _ _))⟩,
    fun x hx hx' => by_contra fun hxS => ?_⟩
  exact ((max_lt hx hx').trans_le (min_le_right _ _)).not_ge (hrS x hxS)

/-- The part `0 ≤ k, 0 ≤ v` of a compact side is pushed within itself into a compact side inside
it, whose edge has the Euler characteristics of the two faces together. What it leaves out is
joined outside it to the faces. -/
theorem exists_roundedCorner (hk : Chartwise.IsCompactSide k)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ x, 0 ≤ k x → v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x)) :
    ∃ (h : N → ℝ) (H : ℝ → N → N), Chartwise.IsCompactSide h ∧
      {x | 0 ≤ h x} ⊆ {x | 0 < k x ∧ 0 < v x} ∧
      Continuous (fun p : ℝ × N => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ x, 0 ≤ k x → 0 ≤ v x → ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k (H t x) ∧ 0 ≤ v (H t x)) ∧
      (∀ x, 0 ≤ k x → 0 ≤ v x → 0 ≤ h (H 1 x)) ∧
      (∀ x, 0 ≤ h x → ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h (H t x)) ∧
      (∀ x, 0 ≤ k x → 0 ≤ v x → h x ≤ 0 → ∃ S ⊆ {y | h y ≤ 0}, IsPreconnected S ∧ x ∈ S ∧
        ∃ y ∈ S, 0 ≤ k y ∧ 0 ≤ v y ∧ (k y = 0 ∨ v y = 0)) ∧
      ∀ a b : ℤ, HasEulerChar ↥{x | k x = 0 ∧ 0 ≤ v x} a →
        HasEulerChar ↥{x | 0 ≤ k x ∧ v x = 0} b → HasEulerChar ↥{x | h x = 0} (a + b) := by
  obtain ⟨w, Φ, X, τ, hwv, F, hpair⟩ := exists_raising hk hv hreg htr
  set δ := τ / 128
  have hδ : 0 < δ := div_pos F.pos (by norm_num)
  have hτ : τ = 128 * δ := by simp only [δ]; ring
  have F₃ := raisingFlow_sub F (c := 3 * δ) (by linarith) (by linarith)
  set h := roundedMeet δ (fun x => k x - 3 * δ) (fun x => w x - 3 * δ)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h :=
    contMDiff_roundedMeet F₃.contMDiff_left F₃.contMDiff_right δ
  have hδ₃ : δ ≤ (τ - 3 * δ) / 64 := by linarith
  have hΦc := F.isFlow.contMDiff.continuous
  -- the bounds on the rounded corner
  have hk4 : ∀ x, h x ≤ k x - 4 * δ := fun x =>
    (roundedMeet_le_left hδ _ _ x).trans (by linarith)
  have hw1 : ∀ x, h x ≤ w x - δ := fun x =>
    (roundedMeet_le_right hδ _ _ x).trans (by linarith)
  have hlow : ∀ x, min (k x - 4 * δ) (w x - 2 * δ) ≤ h x := fun x =>
    (min_le_min (by linarith) (by linarith)).trans (min_le_roundedMeet hδ _ _ x)
  have hlin : ∀ x t, 0 ≤ k x → 0 ≤ w x → |t| ≤ 5 * δ → h x + t < 14 * δ →
      h (Φ t x) = h x + t := fun x t hx hx' ht hlt =>
    F₃.roundedMeet_apply hδ (by linarith) (by linarith) (by linarith) (by
      show h x + t < _
      linarith)
  have hrise : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x) = (1 : ℝ) := fun x hx =>
    F₃.mfderiv_roundedMeet hδ hδ₃ hx
  have hin : ∀ x, 0 ≤ h x → 0 ≤ k x ∧ 0 ≤ w x := fun x hx =>
    ⟨by linarith [hk4 x], by linarith [hw1 x]⟩
  have hcs : Chartwise.IsCompactSide h :=
    ⟨hsmooth, fun x hx => F₃.roundedMeet_regular hδ hδ₃ hx,
      (isClosed_le continuous_const hsmooth.continuous).isCompact⟩
  -- the moves along the flow
  have hup : ∀ x, 0 ≤ k x → 0 ≤ w x → ∀ t ∈ Icc 0 (5 * δ), t ≤ k (Φ t x) ∧ t ≤ w (Φ t x) :=
    fun x hx hx' t ht =>
      have hta : |t| < τ / 8 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
      ⟨F.le_left (by linarith) hta (by linarith) (by linarith [ht.2]),
        F.le_right (by linarith) hta (by linarith) (by linarith [ht.2])⟩
  refine ⟨h, fun t x => Φ (t * (5 * δ)) x, hcs, fun x hx => ?_,
    hΦc.comp ((continuous_fst.mul (continuous_const (y := 5 * δ))).prodMk continuous_snd),
    fun x => by simp [F.isFlow.map_zero], fun x hx hx' t ht => ?_, fun x hx hx' => ?_,
    fun x hx t ht => ?_, fun x hx hx' hle => ?_, fun a b ha hb => ?_⟩
  · have hx0 : 0 ≤ h x := hx
    exact ⟨by linarith [hk4 x], hwv x (hin x hx0).1 ▸ (by linarith [hw1 x] : 0 < w x)⟩
  · have htδ : t * (5 * δ) ∈ Icc 0 (5 * δ) :=
      ⟨mul_nonneg ht.1 (by linarith), mul_le_of_le_one_left (by linarith) ht.2⟩
    obtain ⟨h1, h2⟩ := hup x hx ((hwv x hx).symm ▸ hx') _ htδ
    exact ⟨htδ.1.trans h1, hwv _ (htδ.1.trans h1) ▸ htδ.1.trans h2⟩
  · obtain ⟨h1, h2⟩ := hup x hx ((hwv x hx).symm ▸ hx') _ ⟨by linarith, le_rfl⟩
    show 0 ≤ h (Φ (1 * (5 * δ)) x)
    rw [one_mul]
    exact (le_min (by linarith) (by linarith)).trans (hlow _)
  · have hs0 : 0 ≤ t * (5 * δ) := mul_nonneg ht.1 (by linarith)
    have hs5 : t * (5 * δ) ≤ 5 * δ := mul_le_of_le_one_left (by linarith) ht.2
    obtain ⟨h1, h2⟩ := hin x hx
    have hsa : |t * (5 * δ)| ≤ 5 * δ := by rwa [abs_of_nonneg hs0]
    rcases lt_or_ge (h x + t * (5 * δ)) (14 * δ) with hlt | hge
    · show 0 ≤ h (Φ (t * (5 * δ)) x)
      rw [hlin x _ h1 h2 hsa hlt]
      linarith
    · refine (le_min ?_ ?_).trans (hlow (Φ (t * (5 * δ)) x))
      · linarith [F.le_left (a := 13 * δ) (x := x) (by linarith) (hsa.trans_lt (by linarith))
          (by linarith [hk4 x]) (by linarith)]
      · linarith [F.le_right (a := 10 * δ) (x := x) (by linarith) (hsa.trans_lt (by linarith))
          (by linarith [hw1 x]) (by linarith)]
  · -- back along the orbit to a face
    have hwx : 0 ≤ w x := (hwv x hx).symm ▸ hx'
    set m := min (k x) (w x)
    have hm0 : 0 ≤ m := le_min hx hwx
    have hm : m ≤ 4 * δ := by
      rcases min_le_iff.1 ((hlow x).trans hle) with h' | h'
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have hma : |-m| < τ / 8 := by rw [abs_neg, abs_of_nonneg hm0]; linarith
    have hky : 0 ≤ k (Φ (-m) x) :=
      F.le_left (by linarith) hma (by linarith [min_le_left (k x) (w x)]) (by linarith)
    refine ⟨(fun s => Φ s x) '' Icc (-m) 0, ?_, isPreconnected_Icc.image _
      (hΦc.comp (continuous_id.prodMk continuous_const)).continuousOn,
      ⟨0, ⟨by linarith, le_rfl⟩, F.isFlow.map_zero x⟩, Φ (-m) x, ⟨-m, ⟨le_rfl, by linarith⟩, rfl⟩,
      hky, hwv _ hky ▸ F.le_right (by linarith) hma (by linarith [min_le_right (k x) (w x)])
        (by linarith), ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      show h (Φ s x) ≤ 0
      rw [hlin x s hx hwx (by rw [abs_of_nonpos hs.2]; linarith [hs.1]) (by linarith [hs.2])]
      linarith [hs.2]
    · rcases min_choice (k x) (w x) with h' | h'
      · refine .inl (((raisingFlow_symm F).apply_right (by linarith) hma (by linarith)).trans ?_)
        linarith
      · refine .inr (hwv _ hky ▸ (F.apply_right (by linarith) hma (by linarith)).trans ?_)
        linarith
  · -- the faces cross to the new edge
    have hedge : ∀ y, h y = 0 → 0 ≤ k y ∧ 0 ≤ w y ∧ (k y ≤ w y → k y ≤ 4 * δ) ∧
        (w y ≤ k y → w y ≤ 4 * δ) := fun y hy => by
      obtain ⟨h1, h2⟩ := hin y hy.ge
      rcases min_le_iff.1 ((hlow y).trans hy.le) with h' | h'
      · exact ⟨h1, h2, fun _ => by linarith, fun h'' => by linarith⟩
      · exact ⟨h1, h2, fun h'' => by linarith, fun _ => by linarith⟩
    have hzero : ∀ x, 0 ≤ k x → 0 ≤ w x → k x = 0 ∨ w x = 0 →
        -(4 * δ) ≤ h x ∧ h x ≤ -δ := fun x h1 h2 h0 =>
      ⟨(le_min (by linarith) (by linarith)).trans (hlow x),
        h0.elim (fun h' => by linarith [hk4 x]) fun h' => by linarith [hw1 x]⟩
    have hA := hasEulerChar_face F hsmooth.continuous hδ (by linarith)
      (fun x t h1 h2 ht hlt => hlin x t h1 h2 ht (by linarith))
      (fun x h1 h2 => hzero x h1.ge h2 (.inl h1))
      (fun y hy => have := hedge y hy; ⟨this.1, this.2.1, this.2.2.1⟩)
      (ha.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => and_congr_right fun h' => by
        show 0 ≤ v x ↔ 0 ≤ w x
        rw [hwv x h'.ge])))
    have hB := hasEulerChar_face (raisingFlow_symm F) hsmooth.continuous hδ (by linarith)
      (fun x t h1 h2 ht hlt => hlin x t h2 h1 ht (by linarith))
      (fun x h1 h2 => hzero x h2 h1.ge (.inr h1))
      (fun y hy => have := hedge y hy; ⟨this.2.1, this.1, this.2.2.2⟩)
      (hb.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => by
        show 0 ≤ k x ∧ v x = 0 ↔ w x = 0 ∧ 0 ≤ k x
        exact ⟨fun h' => ⟨(hwv x h'.1).trans h'.2, h'.1⟩,
          fun h' => ⟨h'.2, (hwv x h'.2).symm.trans h'.1⟩⟩)))
    refine IsLevelSplit.hasEulerChar (T := {x | h x = 0}) (O := univ) (G := h)
      (s := fun x => k x - w x) ?_ hA hB
    have hkc := F.contMDiff_left.continuous
    have hwc := F.contMDiff_right.continuous
    refine ⟨isOpen_univ, hsmooth, F.contMDiff_left.sub F.contMDiff_right, hcs.isCompact_zeros,
      (isClosed_eq hsmooth.continuous continuous_const).inter (isClosed_le hkc hwc),
      (isClosed_eq hsmooth.continuous continuous_const).inter (isClosed_le hwc hkc),
      Set.ext fun x => ⟨fun h' => h'.elim And.left And.left,
        fun h' => (le_total (k x) (w x)).imp (And.intro h') (And.intro h')⟩,
      fun _ _ => mem_univ _, fun _ _ => Iff.rfl,
      fun x _ hx => by simp [show h x = 0 from hx],
      fun x _ hx => by simp [show h x = 0 from hx], ?_⟩
    rintro x ⟨⟨hx, hkw⟩, -, hwk⟩ z
    obtain ⟨h1, h2, h3, h4⟩ := hedge x hx
    have hks : |k x| < τ := by rw [abs_of_nonneg h1]; linarith [h3 hkw]
    have hws : |w x| < τ := by rw [abs_of_nonneg h2]; linarith [h4 hwk]
    have hkd := F.contMDiff_left.mdifferentiableAt (x := x) (by simp)
    have hwd := F.contMDiff_right.mdifferentiableAt (x := x) (by simp)
    have hhd := hsmooth.mdifferentiableAt (x := x) (by simp)
    have hsd := (F.contMDiff_left.sub F.contMDiff_right).mdifferentiableAt (x := x) (by simp)
    -- the difference rises along some vector and stands still along the field
    have hds : ∀ (u : TangentSpace (𝓡 3) x) (A B : ℝ),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x u = A → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x u = B →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y - w y) x u = A - B := fun u A B hA hB => by
      obtain ⟨γ, hγ, -, hd⟩ := exists_curve_hasDerivAt x u
      exact (hd _ hsd).unique ((hA ▸ hd k hkd).sub (hB ▸ hd w hwd))
    obtain ⟨u, hu⟩ := hpair x hks hws ((1 : ℝ), (0 : ℝ))
    have hu' := (mfderiv_pair_apply hkd hwd u).symm.trans hu
    have hsu := hds u 1 0 (congrArg Prod.fst hu') (congrArg Prod.snd hu')
    have hsX := hds (X x) 1 1 (F.rises_left x hks) (F.rises_right x hws)
    set d : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x u
    let W : TangentSpace (𝓡 3) x := X x
    refine ⟨(show ℝ from z.1) • u + ((show ℝ from z.2) - (show ℝ from z.1) * d) • W,
      (mfderiv_pair_apply hsd hhd _).trans (Prod.ext ?_ ?_)⟩
    · rw [map_add, map_smul, map_smul, hsu,
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y - w y) x W = (1 - 1 : ℝ) from hsX]
      show (show ℝ from z.1) * (1 - 0) + _ * (1 - 1) = (show ℝ from z.1)
      ring
    · have hW : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x W) = 1 := hrise x hx
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ((show ℝ from z.1) • u +
        ((show ℝ from z.2) - (show ℝ from z.1) * d) • W) = _
      rw [map_add, map_smul, map_smul]
      show (show ℝ from z.1) * d + ((show ℝ from z.2) - (show ℝ from z.1) * d) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x W) = (show ℝ from z.2)
      rw [hW]
      ring

end Canon.Sutured

end
