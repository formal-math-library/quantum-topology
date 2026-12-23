import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.LocalChain
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfFine
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Path
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SmallWindows
import Mathlib.Topology.Connected.Clopen

/-!
# Chains of fine surfaces changing in one window at a time

Finitely many pairs of surfaces isotopic relative to ends in general position are, after one
small shift, joined by finitely many fine surfaces, each the one before except in one window of
the same kind for both.

## Main definitions

* `LinkCobordism.WindowStep`.

## Main results

* `LinkCobordism.exists_fine_chain`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}

/-- Two surfaces with one window of one kind for both, outside which they agree with their
orientations, the one carried to the other by a homeomorphism that rests there. An end of the
slab at which the window begins or finishes counts as inside it. -/
def WindowStep (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∃ (centre : ℝ × ℝ) (radius a b : ℝ),
    (G.IsIsotopyWindow centre radius a b ∧ G'.IsIsotopyWindow centre radius a b ∨
      G.IsLayeredWindow centre radius a b ∧ G'.IsLayeredWindow centre radius a b ∨
      G.IsFlatWindow centre radius a b ∧ G'.IsFlatWindow centre radius a b) ∧
    (∀ p u v, ¬ (shadowPoint p ∈ openRoundDisc centre radius ∧ (a < p.2 ∨ a = 0) ∧
      (p.2 < b ∨ b = 1)) → (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v)) ∧
    ∃ e : SpaceTime ≃ₜ SpaceTime, e '' G.carrier = G'.carrier ∧
      ∀ p, ¬ (shadowPoint p ∈ openRoundDisc centre radius ∧ (a < p.2 ∨ a = 0) ∧
        (p.2 < b ∨ b = 1)) → e p = p

/-- A window step is one in either direction. -/
theorem WindowStep.symm {G G' : LinkCobordism L₀ L₁} (h : WindowStep G G') : WindowStep G' G :=
  let ⟨c, r, a, b, hk, hf, e, he, hfix⟩ := h
  ⟨c, r, a, b, hk.imp And.symm (Or.imp And.symm And.symm), fun p u v hp => (hf p u v hp).symm,
    e.symm, by rw [← he, image_image]; simp,
    fun p hp => e.symm_apply_eq.2 (hfix p hp).symm⟩

/-- A window step that survives every common small shift. -/
private def StableStep (G G' : LinkCobordism L₀ L₁) : Prop :=
  (∀ t : ℝ, t = 0 ∨ t = 1 → G.IsGenericOver t univ ∧ G'.IsGenericOver t univ) ∧
  ∃ δ > 0, ∀ v H H', IsSmallShift δ v → G.IsShifted v H → G'.IsShifted v H' → WindowStep H H'

private lemma StableStep.symm {G G' : LinkCobordism L₀ L₁} (h : StableStep G G') :
    StableStep G' G :=
  ⟨fun t ht => (h.1 t ht).symm,
    let ⟨δ, hδ, hs⟩ := h.2
    ⟨δ, hδ, fun v H H' hv hH hH' => (hs v H' H hv hH' hH).symm⟩⟩

/-- Near a surface with small windows every shifted one is joined to it by stable steps. -/
private lemma exists_forall_reflTransGen_stableStep (hT : T.HasSmallWindows)
    (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver 1 univ) :
    ∃ η > 0, ∀ u G, IsSmallShift η u → T.IsShifted u G →
      Relation.ReflTransGen StableStep T G := by
  obtain ⟨n, centre, radius, a, b, A, C, ε, hC, hε, hwin, hA, hchain⟩ := hT.exists_localChain
  have hm : 0 < min (1 / 4) (ε / 2) := lt_min (by norm_num) (by linarith)
  set η := min (1 / 4) (ε / 2) / max C 1
  have hC1 : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
  have hCη : C * η ≤ min (1 / 4) (ε / 2) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (div_pos hm hC1).le).trans ?_
    rw [mul_div_cancel₀ _ hC1.ne']
  have hη : η ≤ 1 / 2 := ((div_le_self hm.le (le_max_right C 1)).trans (min_le_left _ _)).trans
    (by norm_num)
  refine ⟨η, div_pos hm hC1, fun u G hu hG => ?_⟩
  have hzero : IsSmallShift η (0 : SpaceTime → SpaceTime) := by
    refine ⟨contDiff_const, fun _ => rfl, fun _ => rfl, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
      simp [Pi.zero_def, hu.nonneg]
    exact (norm_zero (E := SpaceTime →L[ℝ] SpaceTime →L[ℝ] SpaceTime)).trans_le hu.nonneg
  obtain ⟨w, hw0, hwn, hw, hwA⟩ := hchain η 0 u hzero hu
  have hhalf : C * η ≤ 1 / 2 := hCη.trans ((min_le_left _ _).trans (by norm_num))
  choose S hiso hS using fun k => T.exists_isShifted (hw k) hhalf
  have hd : ∀ k, Differentiable ℝ (w k) := fun k => (hw k).contDiff.differentiable (by simp)
  have hfirst : S 0 = T :=
    (hS 0).eq T.isShifted_zero (hw 0) hhalf (differentiable_const _) (by simp [hw0, EqOn])
  have hlast : S n = G :=
    (hS n).eq hG (hw n) hhalf (hu.contDiff.differentiable (by simp)) hwn
  have hstep : ∀ i : Fin n, StableStep (S i) (S ((i : ℕ) + 1)) := fun i => by
    refine ⟨fun t ht => ?_, min ε 1 / 12, div_pos (lt_min hε one_pos) (by norm_num),
      fun v H H' hv hH hH' => ?_⟩
    · rcases ht with rfl | rfl
      exacts [⟨h₀.of_isIsotopicRelBoundary (.inl rfl) (hiso _),
          h₀.of_isIsotopicRelBoundary (.inl rfl) (hiso _)⟩,
        ⟨h₁.of_isIsotopicRelBoundary (.inr rfl) (hiso _),
          h₁.of_isIsotopicRelBoundary (.inr rfl) (hiso _)⟩]
    have hvd := hv.contDiff.differentiable (by simp)
    have hz : ∀ k, IsSmallShift (C * η + 3 * (min ε 1 / 12)) fun p => w k p + v (p + w k p) :=
      fun k => (hw k).comp hv hhalf
    have hle : C * η + 3 * (min ε 1 / 12) ≤ ε := by
      linarith [hCη, min_le_right (1 / 4 : ℝ) (ε / 2), min_le_left ε 1]
    have hle' : C * η + 3 * (min ε 1 / 12) ≤ 1 / 2 := by
      linarith [hCη, min_le_left (1 / 4 : ℝ) (ε / 2), min_le_right ε 1]
    have hH := (hS i).comp hH (hd _) hvd
    have hH' := (hS ((i : ℕ) + 1)).comp hH' (hd _) hvd
    obtain ⟨-, hsub, hkind⟩ := hwin i
    have hwA' : EqOn (fun q => w i q + v (q + w i q))
        (fun q => w ((i : ℕ) + 1) q + v (q + w ((i : ℕ) + 1) q)) (A i)ᶜ := fun q hq => by
      show _ = w ((i : ℕ) + 1) q + v (q + w ((i : ℕ) + 1) q)
      rw [hwA i hq]
    obtain ⟨e, he, hfix⟩ := hH.exists_homeomorph hH' (hz _) (hz _) hle' hwA'
    refine ⟨centre i, radius i, a i, b i, ?_, fun p c d hp => ?_, e, he,
      fun p hp => hfix p fun hq => hp ((hA i).2 p (cthickening_mono hle _ hq))⟩
    · have h0 : |a i - a i| ≤ ε ∧ |b i - b i| ≤ ε := by simp [hε.le]
      exact hkind.imp
        (fun W => ⟨W _ ((hz _).mono hle) H hH.carrier_eq _ _ hsub h0.1 h0.2 id id,
          W _ ((hz _).mono hle) H' hH'.carrier_eq _ _ hsub h0.1 h0.2 id id⟩)
        (Or.imp (fun W => ⟨W _ ((hz _).mono hle) H hH.carrier_eq _ _ hsub h0.1 h0.2 id id,
            W _ ((hz _).mono hle) H' hH'.carrier_eq _ _ hsub h0.1 h0.2 id id⟩)
          fun W => ⟨W _ ((hz _).mono hle) H hH.carrier_eq _ _ hsub h0.1 h0.2 id id,
            W _ ((hz _).mono hle) H' hH'.carrier_eq _ _ hsub h0.1 h0.2 id id⟩)
    · exact hH.isPositiveFrame_iff_of_notMem hH' (hz _) (hz _) hle' (hA i).1.isClosed hwA'
        fun hq => hp ((hA i).2 p (cthickening_mono hle _ hq))
  have hall : ∀ k ≤ n, Relation.ReflTransGen StableStep T (S k) := fun k hk => by
    induction k with
    | zero => rw [hfirst]
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).tail (hstep ⟨k, hk⟩)
  exact hlast ▸ hall n le_rfl

/-- The surfaces carried by an isotopy are, near each parameter, small shifts of one of them. -/
private lemma eventually_exists_isShifted_map {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2)
    (hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1))
    (hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1)
    (he : ∀ s, ContDiff ℝ ∞ (F s)) (he' : ∀ s, ContDiff ℝ ∞ (F s).symm)
    (T : LinkCobordism L₀ L₁) (s₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 s₀, ∃ u, IsSmallShift η u ∧
      (T.map (F s₀) (he s₀) (he' s₀) (hends s₀) (hslab s₀)).IsShifted u
        (T.map (F s) (he s) (he' s) (hends s) (hslab s)) := by
  obtain ⟨R, hR⟩ := (T.isCompact.image (he s₀).continuous).isBounded.exists_norm_le
  let χ : ContDiffBump (0 : SpaceTime) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  let X : ℝ → SpaceTime → SpaceTime := fun r q => χ q • (F (s₀ + r) ((F s₀).symm q) - q)
  have hX : ContDiff ℝ ∞ (uncurry X) := by
    show ContDiff ℝ ∞ fun x : ℝ × SpaceTime =>
      χ x.2 • (F (s₀ + x.1) ((F s₀).symm x.2) - x.2)
    exact (χ.contDiff.comp contDiff_snd).smul ((hF.comp ((contDiff_const.add contDiff_fst).prodMk
      ((he' s₀).comp contDiff_snd))).sub contDiff_snd)
  have hends' : ∀ r x, X r (x, 0) = 0 ∧ X r (x, 1) = 0 := fun r x => by
    simp [X, (F s₀).symm_apply_eq.2 (hends s₀ x).1.symm,
      (F s₀).symm_apply_eq.2 (hends s₀ x).2.symm, (hends (s₀ + r) x).1, (hends (s₀ + r) x).2]
  have hev := eventually_isSmallShift hX (funext fun q => by simp [X])
    (isCompact_closedBall (0 : SpaceTime) χ.rOut) (fun r q hq => by
      simp [X, χ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hq)).le]) hends' hη
  have hsub : Tendsto (fun s => s - s₀) (𝓝 s₀) (𝓝 0) :=
    (continuous_sub_right s₀).tendsto' s₀ 0 (sub_self s₀)
  filter_upwards [hsub.eventually hev] with s hs
  refine ⟨X (s - s₀), hs, ?_⟩
  have hloc : ∀ p ∈ T.carrier, X (s - s₀) =ᶠ[𝓝 (F s₀ p)]
      fun q => F s ((F s₀).symm q) - q := fun p hp => by
    have hp' : F s₀ p ∈ ball (0 : SpaceTime) χ.rIn := by
      rw [mem_ball_zero_iff]
      exact (hR _ ⟨p, hp, rfl⟩).trans_lt (lt_add_of_le_of_pos (le_max_left R 0) one_pos)
    filter_upwards [isOpen_ball.mem_nhds hp'] with q hq
    simp [X, χ.one_of_mem_closedBall (ball_subset_closedBall hq)]
  have hval : ∀ p ∈ T.carrier, F s₀ p + X (s - s₀) (F s₀ p) = F s p := fun p hp => by
    simp [(hloc p hp).self_of_nhds]
  refine ⟨?_, fun q c d h => ?_⟩
  · simp only [map, pushforward]
    rw [image_image]
    exact image_congr fun p hp => (hval p hp).symm
  · simp only [map, pushforward] at h ⊢
    obtain ⟨p, rfl⟩ := (F s₀).surjective q
    rw [Equiv.symm_apply_apply] at h
    have hp := mem_carrier_of_isPositiveFrame T h
    have hd : ∀ r, Differentiable ℝ (F r) := fun r => (he r).differentiable (by simp)
    have hd' : ∀ r, Differentiable ℝ (F r).symm := fun r => (he' r).differentiable (by simp)
    have hD : ∀ z, z + fderiv ℝ (X (s - s₀)) (F s₀ p) z =
        fderiv ℝ (F s) p (fderiv ℝ (F s₀).symm (F s₀ p) z) := fun z => by
      rw [(hloc p hp).fderiv_eq]
      have h1 : HasFDerivAt (fun q => F s ((F s₀).symm q) - q)
          ((fderiv ℝ (F s) p).comp (fderiv ℝ (F s₀).symm (F s₀ p)) -
            ContinuousLinearMap.id ℝ SpaceTime) (F s₀ p) :=
        (HasFDerivAt.comp (F s₀ p) (by simpa using (hd s p).hasFDerivAt)
          (hd' s₀ _).hasFDerivAt).sub (hasFDerivAt_id _)
      simp [h1.fderiv]
    rw [hval p hp, hD, hD, Equiv.symm_apply_apply, EndFixed.fderiv_symm_fderiv (hd s) (hd' s),
      EndFixed.fderiv_symm_fderiv (hd s) (hd' s)]
    exact h

/-- A chain of stable steps passes finitely many surfaces, and becomes one of window steps under
each small shift that makes them fine. -/
private lemma exists_finite_of_reflTransGen {G G' : LinkCobordism L₀ L₁}
    (h₀ : G.IsGenericOver 0 univ) (h₁ : G.IsGenericOver 1 univ)
    (h : Relation.ReflTransGen StableStep G G') :
    ∃ l : Set (LinkCobordism L₀ L₁), G ∈ l ∧ G' ∈ l ∧
      (l.Finite ∧ ∀ S ∈ l, S.IsGenericOver 0 univ ∧ S.IsGenericOver 1 univ) ∧ ∃ δ > 0,
      ∀ v, IsSmallShift δ v → ∀ H : LinkCobordism L₀ L₁ → LinkCobordism L₀ L₁,
        (∀ S ∈ l, S.IsShifted v (H S) ∧ (H S).IsFine) →
          Relation.ReflTransGen (fun A B => A.IsFine ∧ B.IsFine ∧ WindowStep A B)
            (H G) (H G') := by
  induction h with
  | refl => exact ⟨{G}, rfl, rfl, ⟨finite_singleton G, fun S hS => by
      rw [mem_singleton_iff.1 hS]
      exact ⟨h₀, h₁⟩⟩, 1, one_pos, fun _ _ _ _ => .refl⟩
  | @tail B D _ hBD ih =>
    obtain ⟨l, hlG, hlB, ⟨hfin, hgen⟩, δ, hδ, hrel⟩ := ih
    obtain ⟨hBgen, δ', hδ', hstep⟩ := hBD
    refine ⟨insert D l, .inr hlG, mem_insert D l, ⟨hfin.insert D, ?_⟩, min δ δ', lt_min hδ hδ',
      fun v hv H hH => ?_⟩
    · rintro S (rfl | hS)
      exacts [⟨(hBgen 0 (.inl rfl)).2, (hBgen 1 (.inr rfl)).2⟩, hgen S hS]
    · obtain ⟨hB, hBfine⟩ := hH B (.inr hlB)
      obtain ⟨hD, hDfine⟩ := hH D (mem_insert D l)
      exact (hrel v (hv.mono (min_le_left _ _)) H fun S hS => hH S (.inr hS)).tail
        ⟨hBfine, hDfine, hstep v _ _ (hv.mono (min_le_right _ _)) hB hD⟩

/-- Finitely many chains of stable steps become, after one small shift, chains of window steps
between fine surfaces. -/
private lemma exists_fine_of_reflTransGen {κ : Type*} [Finite κ] {A B : κ → Link}
    {G G' : ∀ j, LinkCobordism (A j) (B j)} (h₀ : ∀ j, (G j).IsGenericOver 0 univ)
    (h₁ : ∀ j, (G j).IsGenericOver 1 univ)
    (h : ∀ j, Relation.ReflTransGen StableStep (G j) (G' j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, IsSmallShift ε v ∧ ∀ j, ∃ H H', (G j).IsShifted v H ∧ (G' j).IsShifted v H' ∧
      H.IsFine ∧ H'.IsFine ∧
      Relation.ReflTransGen (fun A B => A.IsFine ∧ B.IsFine ∧ WindowStep A B) H H' := by
  choose l hlG hlG' hl δ hδ hrel using
    fun j => exists_finite_of_reflTransGen (h₀ j) (h₁ j) (h j)
  have := fun j => (hl j).1.to_subtype
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hle : ∀ {t : ℝ}, 0 < t → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ t :=
    fun ht => (eventually_le_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hηε, hηδ⟩ :=
    (hpos.and ((hle hε).and (eventually_all.2 fun j => hle (hδ j)))).exists
  obtain ⟨v, hv, hshift⟩ := exists_shift_forall_isFine (fun S : Σ j, l j => S.2.1)
    (fun S => ((hl S.1).2 S.2.1 S.2.2).1) (fun S => ((hl S.1).2 S.2.1 S.2.2).2) hη
  choose H _ hcar hfr hfine using hshift
  classical
  refine ⟨v, hv.mono hηε, fun j => ?_⟩
  set H' : LinkCobordism (A j) (B j) → LinkCobordism (A j) (B j) := fun S =>
    if hS : S ∈ l j then H ⟨j, S, hS⟩ else S
  have hH' : ∀ S ∈ l j, S.IsShifted v (H' S) ∧ (H' S).IsFine := fun S hS => by
    simp only [H', dif_pos hS]
    exact ⟨⟨hcar ⟨j, S, hS⟩, hfr ⟨j, S, hS⟩⟩, hfine ⟨j, S, hS⟩⟩
  exact ⟨H' (G j), H' (G' j), (hH' _ (hlG j)).1, (hH' _ (hlG' j)).1, (hH' _ (hlG j)).2,
    (hH' _ (hlG' j)).2, hrel j v (hv.mono (hηδ j)) H' hH'⟩

/-- Nice surfaces isotopic relative to ends in general position are joined by stable steps. -/
private lemma reflTransGen_stableStep (h : T.IsIsotopicRelBoundary T')
    (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver 1 univ) (hn : T.IsNice) (hn' : T'.IsNice) :
    Relation.ReflTransGen StableStep T T' := by
  obtain ⟨F, hF, hF', hF0, hends, hslab, himg, hpos, hnice⟩ :=
    exists_isotopy_forall_isNice h hn hn'
  have he : ∀ s, ContDiff ℝ ∞ (F s) := fun s => hF.comp (contDiff_const.prodMk contDiff_id)
  have he' : ∀ s, ContDiff ℝ ∞ (F s).symm := fun s => hF'.comp (contDiff_const.prodMk contDiff_id)
  let P : ℝ → LinkCobordism L₀ L₁ := fun s =>
    T.map (F s) (he s) (he' s) (hends s) (hslab s)
  have hgen : ∀ s, (P s).IsGenericOver 0 univ ∧ (P s).IsGenericOver 1 univ := fun s => by
    have hd := (he s).differentiable (by simp)
    have hd' := (he' s).differentiable (by simp)
    exact ⟨h₀.map_end (.inl rfl) hd hd' (hslab s) (fun y => (hends s y).1) rfl,
      h₁.map_end (.inr rfl) hd hd' (hslab s) (fun y => (hends s y).2) rfl⟩
  have hP0 : P 0 = T := eq_of_isPositiveFrame_imp
    (by simp [P, map, pushforward, hF0]) fun p c d hf => by
      simpa [P, map, pushforward, hF0] using hf
  have hP1 : P 1 = T' := eq_of_isPositiveFrame_imp himg fun p c d hf => by
    have := hpos _ _ _ hf
    rwa [Equiv.apply_symm_apply,
      EndFixed.fderiv_fderiv_symm ((he 1).differentiable (by simp))
        ((he' 1).differentiable (by simp)),
      EndFixed.fderiv_fderiv_symm ((he 1).differentiable (by simp))
        ((he' 1).differentiable (by simp))] at this
  have : Std.Symm (StableStep (L₀ := L₀) (L₁ := L₁)) := ⟨fun _ _ => StableStep.symm⟩
  have key := isPreconnected_Icc.induction₂ (fun s t => Relation.ReflTransGen StableStep (P s)
    (P t)) (fun s hs => ?_) (fun _ _ _ _ _ _ => Relation.ReflTransGen.trans)
    (fun _ _ _ _ hst => Std.Symm.symm _ _ hst) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  · exact hP1 ▸ hP0 ▸ key
  · obtain ⟨η, hη, hjoin⟩ := exists_forall_reflTransGen_stableStep
      (hnice s hs _ _ _ _).hasSmallWindows (hgen s).1 (hgen s).2
    refine ((eventually_exists_isShifted_map hF hends hslab he he' T s hη).mono
      fun t ht => ?_).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hP⟩ := ht
    exact hjoin u _ hu hP

/-- Finitely many pairs of surfaces isotopic relative to ends in general position are, after one
shift as small as wished, joined by fine surfaces, each the one before except in one window. -/
theorem exists_fine_chain {κ : Type*} [Finite κ] {A B : κ → Link}
    {T T' : ∀ j, LinkCobordism (A j) (B j)} (h : ∀ j, (T j).IsIsotopicRelBoundary (T' j))
    (h₀ : ∀ j, (T j).IsGenericOver 0 univ) (h₁ : ∀ j, (T j).IsGenericOver 1 univ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ v, IsSmallShift ε v ∧ ∀ j, ∃ G G' : LinkCobordism (A j) (B j), (T j).IsShifted v G ∧
      (T' j).IsShifted v G' ∧ G.IsFine ∧ G'.IsFine ∧
      Relation.ReflTransGen (fun A B => A.IsFine ∧ B.IsFine ∧ WindowStep A B) G G' := by
  set θ := min ε (1 / 2) / 4
  have hθ : 0 < θ := div_pos (lt_min hε one_half_pos) (by norm_num)
  have hθle : θ ≤ ε / 4 ∧ θ ≤ 1 / 8 := by
    constructor <;> simp only [θ] <;> linarith [min_le_left ε (1 / 2), min_le_right ε (1 / 2)]
  obtain ⟨v₁, hv₁, hfirst⟩ := exists_shift_forall_isFine
    (fun i : κ × Bool => bif i.2 then T i.1 else T' i.1)
    (fun i => by
      obtain ⟨j, _ | _⟩ := i
      exacts [(h₀ j).of_isIsotopicRelBoundary (.inl rfl) (h j), h₀ j])
    (fun i => by
      obtain ⟨j, _ | _⟩ := i
      exacts [(h₁ j).of_isIsotopicRelBoundary (.inr rfl) (h j), h₁ j]) hθ
  choose T₁ hiso₁ hcar₁ hfr₁ hfine₁ using fun j => hfirst (j, true)
  choose T₁' hiso₁' hcar₁' hfr₁' hfine₁' using fun j => hfirst (j, false)
  have hstable : ∀ j, Relation.ReflTransGen StableStep (T₁ j) (T₁' j) := fun j =>
    reflTransGen_stableStep (((hiso₁ j).symm.trans (h j)).trans (hiso₁' j))
      ((h₀ j).of_isIsotopicRelBoundary (.inl rfl) (hiso₁ j))
      ((h₁ j).of_isIsotopicRelBoundary (.inr rfl) (hiso₁ j))
      (hfine₁ j).isNice (hfine₁' j).isNice
  obtain ⟨v, hv, hG⟩ := exists_fine_of_reflTransGen
    (fun j => (h₀ j).of_isIsotopicRelBoundary (.inl rfl) (hiso₁ j))
    (fun j => (h₁ j).of_isIsotopicRelBoundary (.inr rfl) (hiso₁ j)) hstable hθ
  refine ⟨_, (hv₁.comp hv (hθle.2.trans (by norm_num))).mono
    (show θ + 3 * θ ≤ ε by linarith [hθle.1]), fun j => ?_⟩
  obtain ⟨G, G', hTG, hTG', hfineG, hfineG', hchain⟩ := hG j
  have hd₁ := hv₁.contDiff.differentiable (by simp)
  have hd := hv.contDiff.differentiable (by simp)
  exact ⟨G, G', IsShifted.comp ⟨hcar₁ j, hfr₁ j⟩ hTG hd₁ hd,
    IsShifted.comp ⟨hcar₁' j, hfr₁' j⟩ hTG' hd₁ hd, hfineG, hfineG', hchain⟩

end Canon.LinkCobordism
