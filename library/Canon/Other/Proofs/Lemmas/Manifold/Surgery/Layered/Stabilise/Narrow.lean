import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# Narrowing the bands of a word

A band is joined to a band in any given strip about its core by squeezing its height. Along
smooth families of bands the twists of a word change by an isotopy of the surface.

## Main results

* `SignedBand.exists_narrowing`: the family;
* `TwistWord.exists_isotopy_of_families`: the twists at the two ends.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

/-- The height squeezed by the share `ρ r` into the interval of half width `w`. -/
private def squeezedHeight (w r s : ℝ) : ℝ :=
  s + smoothTransition r * (squeezeLine w s - s)

/-- The squeezed height is smooth in both variables. -/
private theorem contDiff_squeezedHeight (w : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezedHeight w p.1 p.2 :=
  contDiff_snd.add ((smoothTransition.contDiff.comp contDiff_fst).mul
    (((contDiff_squeezeLine w).comp contDiff_snd).sub contDiff_snd))

/-- The squeezed height increases. -/
private theorem deriv_squeezedHeight_pos {w : ℝ} (hw : 0 < w) (r s : ℝ) :
    0 < deriv (squeezedHeight w r) s := by
  have hq : HasDerivAt (squeezeLine w) (w * (2 / π) * (1 / (1 + s ^ 2))) s :=
    (hasDerivAt_arctan s).const_mul _
  have h := (hasDerivAt_id' s).add ((hq.sub (hasDerivAt_id' s)).const_mul (smoothTransition r))
  rw [show deriv (squeezedHeight w r) s = _ from h.deriv]
  have h0 := smoothTransition.nonneg r
  have h1 := smoothTransition.le_one r
  have hk : 0 < w * (2 / π) * (1 / (1 + s ^ 2)) := by positivity
  rcases h1.lt_or_eq with h1 | h1
  · nlinarith [mul_nonneg h0 hk.le]
  · rw [h1]; linarith

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A band is joined to a band in a strip about its core, keeping the core, sign and sense. -/
theorem SignedBand.exists_narrowing (b : SignedBand F) {w : ℝ} (hw : 0 < w) :
    ∃ B : ℝ → SignedBand F,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ (fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2) ∧
      (∀ r, (B r).sign = b.sign) ∧ B 0 = b ∧ (∀ r x, (B r).band (x, 0) = b.band (x, 0)) ∧
      range (B 1).band ⊆ b.band '' strip w ∧
      ∀ o : ManifoldOrientation (𝓡 2) F, b.IsPositive o → ∀ r, (B r).IsPositive o := by
  have hs : ∀ r, ContDiff ℝ ∞ (squeezedHeight w r) := fun r =>
    (contDiff_squeezedHeight w).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ r s, deriv (squeezedHeight w r) s ≠ 0 := fun r s =>
    (deriv_squeezedHeight_pos hw r s).ne'
  let B : ℝ → SignedBand F := fun r =>
    ⟨fun q => b.band (q.1, squeezedHeight w r q.2), b.isAnnularBand.comp_height (hs r)
      (strictMono_of_deriv_pos (deriv_squeezedHeight_pos hw r)).injective (hd r), b.sign⟩
  refine ⟨B, b.isAnnularBand.contMDiff.comp
      ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space
        ((contDiff_squeezedHeight w).contMDiff.comp
          (contMDiff_fst.prodMk_space (contDiff_snd.contMDiff.comp contMDiff_snd)))),
    fun _ => rfl, ?_, fun r x => ?_, ?_, fun o ho r => ?_⟩
  · cases b
    simp [B, squeezedHeight, smoothTransition.zero]
  · simp [B, squeezedHeight, squeezeLine]
  · rintro _ ⟨q, rfl⟩
    refine ⟨(q.1, squeezeLine w q.2), abs_squeezeLine_lt hw q.2, ?_⟩
    simp [B, squeezedHeight, smoothTransition.one]
  · have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, squeezedHeight w r q.2) :=
      contDiff_fst.prodMk ((hs r).comp contDiff_snd)
    refine b.isAnnularBand.isOrientationPreserving_comp
      (prodOrientation realOrientation realOrientation) ho hG fun q => ?_
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      (((hs r).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    rw [show fderiv ℝ (fun q : ℝ × ℝ => (q.1, squeezedHeight w r q.2)) q = _ from h.fderiv,
      det_of_apply_fst (a := 1) (by simp)]
    simpa using deriv_squeezedHeight_pos hw r q.2

variable [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The inverse twist along a band. -/
theorem SignedBand.twist_symm_apply (b : SignedBand F) (x : F) :
    b.twist.symm x = Band.twist b.band (-(b.sign : ℤ)) x := rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twists of words of bands moving in smooth families form smooth families. -/
private theorem contMDiff_toDiffeomorph_family : ∀ W : List (ℝ → SignedBand F),
    (∀ B ∈ W,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2) →
    (∀ B ∈ W, ∀ r, (B r).sign = (B 0).sign) →
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × F => TwistWord.toDiffeomorph (W.map (· p.1)) p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × F => (TwistWord.toDiffeomorph (W.map (· p.1))).symm p.2)
  | [], _, _ => ⟨contMDiff_snd, contMDiff_snd⟩
  | B :: W, hs, he => by
    obtain ⟨h, h'⟩ := contMDiff_toDiffeomorph_family W
      (fun A hA => hs A (List.mem_cons_of_mem _ hA))
      (fun A hA => he A (List.mem_cons_of_mem _ hA))
    have ht : ∀ n : ℤ, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × F => Band.twist (B p.1).band n p.2) := fun n =>
      Band.contMDiff_twist_family (hs B List.mem_cons_self) (fun r => (B r).isAnnularBand) n
    have e := he B List.mem_cons_self
    refine ⟨(h.comp (contMDiff_fst.prodMk (ht ((B 0).sign : ℤ)))).congr fun p => ?_,
      ((ht (-((B 0).sign : ℤ))).comp (contMDiff_fst.prodMk h')).congr fun p => ?_⟩
    · show TwistWord.toDiffeomorph (W.map (· p.1)) ((B p.1).twist p.2) = _
      simp only [SignedBand.twist, bandTwist, e p.1]
      rfl
    · show (B p.1).twist.symm ((TwistWord.toDiffeomorph (W.map (· p.1))).symm p.2) = _
      rw [SignedBand.twist_symm_apply, e p.1]
      rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Bands moving in smooth families change the twists of a word by an isotopy. -/
theorem TwistWord.exists_isotopy_of_families [CompactSpace F] (W : List (ℝ → SignedBand F))
    (hs : ∀ B ∈ W,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2)
    (he : ∀ B ∈ W, ∀ r, (B r).sign = (B 0).sign) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧
      ⇑(TwistWord.toDiffeomorph (W.map (· 1))) = h ∘ TwistWord.toDiffeomorph (W.map (· 0)) := by
  obtain ⟨h, h'⟩ := contMDiff_toDiffeomorph_family W hs he
  set T := TwistWord.toDiffeomorph (W.map (· 0))
  let Φ : ℝ → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := fun r =>
    T.symm.trans (TwistWord.toDiffeomorph (W.map (· r)))
  refine ⟨_, ⟨Φ,
    h.comp (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd)),
    T.contMDiff.comp h', fun x => T.apply_symm_apply x, rfl, univ, isCompact_univ,
    fun _ x hx => absurd (mem_univ x) hx⟩, funext fun x => ?_⟩
  show _ = TwistWord.toDiffeomorph (W.map (· 1)) (T.symm (T x))
  rw [T.symm_apply_apply]

end Canon
