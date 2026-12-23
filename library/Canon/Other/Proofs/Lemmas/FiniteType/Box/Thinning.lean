import Canon.Other.Proofs.Lemmas.FiniteType.Box.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox

/-!
# Thin boxes

A box that carries straight strands contains thin boxes around waved segments that cross all
strands once, and putting strands into a thin box gives, up to isotopy, the same link as putting
them into the whole box.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The affine squeeze of space in the last two coordinates towards the waved line
`(x, f x, g x)`. -/
def thinMap (f g : ℝ → ℝ) (ε : ℝ) (x : V) : V :=
  !₂[x 0, f (x 0) + ε * x 1, g (x 0) + ε * x 2]

variable {f g : ℝ → ℝ} {z₀ ε : ℝ}

lemma contDiff_thinMap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (thinMap f g ε) := by
  refine contDiff_euclidean.2 fun j => ?_
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : V => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases j <;> simp [thinMap]
  exacts [hc 0, (hf.comp (hc 0)).add ((hc 1).const_smul ε), (hg.comp (hc 0)).add
      ((hc 2).const_smul ε)]

lemma thinMap_injective (hε : ε ≠ 0) : Injective (thinMap f g ε) := fun x y e => by
  have h₀ := congrArg (fun v : V => v 0) e
  have h₁ := congrArg (fun v : V => v 1) e
  have h₂ := congrArg (fun v : V => v 2) e
  simp [thinMap] at h₀ h₁ h₂
  rw [h₀] at h₁ h₂
  ext j
  fin_cases j
  exacts [h₀, mul_left_cancel₀ hε (add_left_cancel h₁), mul_left_cancel₀ hε (add_left_cancel h₂)]

lemma det_fderiv_thinMap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) :
    LinearMap.det (fderiv ℝ (thinMap f g ε) x).toLinearMap = ε * ε := by
  set P : Fin 3 → V →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  set d : Fin 3 → V →L[ℝ] ℝ := ![P 0, deriv f (x 0) • P 0 + ε • P 1,
    deriv g (x 0) • P 0 + ε • P 2]
  have hd : ∀ i, HasFDerivAt (fun v => thinMap f g ε v i) (d i) x := fun i => by
    have hp : ∀ k : Fin 3, HasFDerivAt (fun v : V => v k) (P k) x := fun k => (P k).hasFDerivAt
    fin_cases i
    · simpa [thinMap, d] using hp 0
    · have := (((hf.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hp 0)).add
        ((hp 1).const_mul ε)
      simpa [thinMap, d, Function.comp_def, Pi.add_def] using this
    · have := (((hg.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hp 0)).add
        ((hp 2).const_mul ε)
      simpa [thinMap, d, Function.comp_def, Pi.add_def] using this
  have key : ∀ i j : Fin 3, fderiv ℝ (thinMap f g ε) x (EuclideanSpace.single j 1) i =
      d i (EuclideanSpace.single j 1) := fun i j =>
    congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (((P i).hasFDerivAt.comp x
        ((contDiff_thinMap hf hg).differentiable (by simp) x).hasFDerivAt).unique (hd i))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key, d, P]

lemma isOrientationPreserving_thinMap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hε : ε ≠ 0) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (thinMap f g ε) :=
  fun x => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
      det_fderiv_thinMap hf hg]
    exact mul_self_pos.2 hε

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c b m : ℕ}
  {e : V → M} {L : ProperLink J M c b} {o : ManifoldOrientation J M}

omit [T2Space M] in
/-- The box squeezed to the waved line is a positive embedding. -/
lemma isPositiveEmbedding_comp_thinMap (he : Skein.IsPositiveEmbedding o e)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hε : ε ≠ 0) :
    Skein.IsPositiveEmbedding o (e ∘ thinMap f g ε) :=
  Skein.isPositiveEmbedding_of_isOrientationPreserving
    (he.2.1.comp (contDiff_thinMap hf hg).contMDiff)
    (he.1.injective.comp (thinMap_injective hε))
    (he.isOrientationPreserving.comp (isOrientationPreserving_thinMap hf hg hε)
      (he.2.1.mdifferentiable (by simp))
      ((contDiff_thinMap hf hg).contMDiff.mdifferentiable (by simp)))

lemma thinMap_strand_nil (hf0 : ∀ p : Fin m, f ((p : ℝ) + 1) = 0) (p : Fin m) (z : ℝ) :
    thinMap f (fun _ => z₀) ε (strand ([] : BraidWord m) p z) = strand [] p (z₀ + ε * z) := by
  ext j
  fin_cases j <;> simp [thinMap, strand_nil, hf0]

/-- The thin box lies in the box. -/
lemma thinMap_mem_box (hε : 0 ≤ ε) (hfb : ∀ t ∈ Icc (0 : ℝ) (m + 1), |f t| + ε ≤ 1) (hz : 0 ≤ z₀)
    (hz' : z₀ + ε ≤ 1) {x : V} (hx : x ∈ box m) : thinMap f (fun _ => z₀) ε x ∈ box m := by
  obtain ⟨hx0, hx1, hx2⟩ := hx
  refine ⟨by simpa [thinMap] using hx0, ?_, ?_⟩
  · have h₁ := abs_le.1 (le_sub_iff_add_le.2 (hfb _ hx0))
    simp [thinMap]
    constructor <;> nlinarith [hx1.1, hx1.2]
  · simp [thinMap]
    constructor <;> nlinarith [hx2.1, hx2.2]

/-- The strands in a thin box. -/
def thinStrands (P : Fin m → ℝ → V) (f : ℝ → ℝ) (z₀ ε s : ℝ) (p : Fin m) (z : ℝ) : V :=
  !₂[P p ((z - s * z₀) / (1 - s + s * ε)) 0,
    s * f (P p ((z - s * z₀) / (1 - s + s * ε)) 0) +
      (1 - s + s * ε) * P p ((z - s * z₀) / (1 - s + s * ε)) 1, z]

/-- Straight strands pass through thin boxes, and putting strands into a thin box gives the same
link up to isotopy as putting them into the whole box. -/
theorem SeesBraidIn.exists_thin (h : SeesBraidIn e ([] : BraidWord m) L)
    (he : Skein.IsPositiveEmbedding o e) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p : Fin m, f ((p : ℝ) + 1) = 0) (hε : 0 < ε)
    (hfb : ∀ t ∈ Icc (0 : ℝ) (m + 1), |f t| + ε ≤ 1) (hz : 0 ≤ z₀) (hz' : z₀ + ε ≤ 1) :
    ∃ h' : SeesBraidIn (e ∘ thinMap f (fun _ => z₀) ε) ([] : BraidWord m) L,
      ∀ {P : Fin m → ℝ → V} (hP : IsStrands P),
        (h'.relinkLink hP).IsIsotopic (h.relinkLink hP) := by
  have hpos : Skein.IsPositiveEmbedding o (e ∘ thinMap f (fun _ => z₀) ε) :=
    isPositiveEmbedding_comp_thinMap he hf contDiff_const hε.ne'
  have hsub : (e ∘ thinMap f (fun _ => z₀) ε) '' box m ⊆ e '' box m := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem e (thinMap_mem_box hε.le hfb hz hz' hx)
  have hbox : L.image ∩ (e ∘ thinMap f (fun _ => z₀) ε) '' box m =
      (e ∘ thinMap f (fun _ => z₀) ε) '' geometricBraid ([] : BraidWord m) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hb⟩
      obtain ⟨q, hq, rfl⟩ := hb
      obtain ⟨y, hy, hye⟩ := h.inter_box.subset ⟨hx, hsub (mem_image_of_mem _ hq)⟩
      obtain ⟨p, z, -, rfl⟩ := mem_iUnion.1 hy
      refine ⟨q, mem_iUnion.2 ⟨p, q 2, hq.2.2, ?_⟩, rfl⟩
      have h₀ := h.isOpenEmbedding.injective hye
      refine thinMap_injective (f := f) (g := fun _ => z₀) hε.ne' ?_
      have hz2 := congrArg (fun v : V => v 2) h₀
      simp [thinMap, strand_nil] at hz2
      rw [thinMap_strand_nil hf0, ← hz2]
      exact h₀
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, z, hz1, rfl⟩ := mem_iUnion.1 hq
      refine ⟨?_, mem_image_of_mem _ (strand_mem [] p hz1)⟩
      refine (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z₀ + ε * z, ⟨?_, ?_⟩, rfl⟩, ?_⟩).1
      · nlinarith [hz1.1]
      · nlinarith [hz1.2]
      · simp [thinMap_strand_nil hf0]
  refine ⟨⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, h.isPure, hbox⟩, fun {P} hP => ?_⟩
  set Q : ℝ → Fin m → ℝ → V := fun s => thinStrands P f z₀ ε (Real.smoothTransition s) with hQdef
  have hσI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s + s * ε := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · linarith
    · nlinarith [hs.1]
  have hζ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, z ∉ Ioo (0 : ℝ) 1 →
      (z - s * z₀) / (1 - s + s * ε) ∉ Ioo (0 : ℝ) 1 := fun s hs z hz0 hmem => by
    obtain ⟨h₁, h₂⟩ := hmem
    rw [lt_div_iff₀ (hc s hs), zero_mul] at h₁
    rw [div_lt_iff₀ (hc s hs), one_mul] at h₂
    exact hz0 ⟨by nlinarith [hs.1], by nlinarith [hs.1]⟩
  have hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, Q s p z = strand ([] : BraidWord m) p z := fun s p z hz0
      =>
    by
    simp only [hQdef, thinStrands, hP.straight p _ (hζ _ (hσI s) z hz0)]
    ext j
    fin_cases j <;> simp [strand_nil, hf0]
  have hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => Q x.1 p x.2 := fun p => by
    have hs' : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hin : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : ℝ × ℝ => P p
        ((x.2 - Real.smoothTransition x.1 * z₀) /
          (1 - Real.smoothTransition x.1 + Real.smoothTransition x.1 * ε)) k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp <| (hP.contDiff p).comp <|
        ((contDiff_snd.sub (hs'.mul contDiff_const)).div
          ((contDiff_const.sub hs').add (hs'.mul contDiff_const)) fun x => (hc _ (hσI x.1)).ne')
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [hQdef, thinStrands]
    · exact hin 0
    · exact (hs'.mul (hf.comp (hin 0))).add
          (((contDiff_const.sub hs').add (hs'.mul contDiff_const)).mul (hin 1))
    · exact contDiff_snd
  have hcoord : ∀ p ζ, P p ζ 0 ∈ Icc (0 : ℝ) (m + 1) ∧ P p ζ 1 ∈ Icc (-1 : ℝ) 1 := fun p ζ => by
    by_cases hζI : ζ ∈ Icc (0 : ℝ) 1
    · exact ⟨(hP.mem p ζ hζI).1, (hP.mem p ζ hζI).2.1⟩
    · rw [hP.straight p ζ fun hh => hζI (Ioo_subset_Icc_self hh)]
      simp [strand_nil]
      positivity
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (Q s) := by
    intro s _
    refine ⟨⟨fun p => (hsm p).comp (contDiff_const.prodMk contDiff_id),
      fun p z => by simp [hQdef, thinStrands], hout s, fun p z hzI => ?_⟩, fun p q z _ heq => ?_⟩
    all_goals
      set t := Real.smoothTransition s
      obtain ⟨ht0, ht1⟩ := hσI s
      have hct := hc t (hσI s)
      set ζ := (z - t * z₀) / (1 - t + t * ε) with hζdef
    · obtain ⟨hx0, hx1⟩ := hcoord p ζ
      refine ⟨by simpa [hQdef, thinStrands, ← hζdef] using hx0, ?_,
        by simpa [hQdef, thinStrands] using hzI⟩
      have h₁ := abs_le.1 (le_sub_iff_add_le.2 (hfb _ hx0))
      simp [hQdef, thinStrands, ← hζdef, t]
      constructor <;> nlinarith [hx1.1, hx1.2, h₁.1, h₁.2, abs_nonneg (f (P p ζ 0))]
    · have h₀ := congrArg (fun v : V => v 0) heq
      have h₁ := congrArg (fun v : V => v 1) heq
      simp [hQdef, thinStrands, ← hζdef, t] at h₀ h₁
      rw [h₀] at h₁
      have hy : P p ζ 1 = P q ζ 1 := mul_left_cancel₀ hct.ne' (add_left_cancel h₁)
      by_cases hζI : ζ ∈ Icc (0 : ℝ) 1
      · refine hP.injective p q ζ hζI (PiLp.ext fun j => ?_)
        fin_cases j
        exacts [h₀, hy, by simp [hP.height]]
      · have hζo : ζ ∉ Ioo (0 : ℝ) 1 := fun hh => hζI (Ioo_subset_Icc_self hh)
        rw [hP.straight p ζ hζo, hP.straight q ζ hζo] at h₀
        simpa [strand_nil, Fin.val_inj] using h₀
  have hiso := h.isIsotopic_relinkLink (P := Q) hsm hs hout
  have hQ0 : Q 0 = P := by
    funext p z
    ext j
    fin_cases j <;> simp [hQdef, thinStrands, hP.height]
  have hQ1 : ∀ p ζ, Q 1 p (z₀ + ε * ζ) = thinMap f (fun _ => z₀) ε (P p ζ) := fun p ζ => by
    ext j
    fin_cases j <;> simp [hQdef, thinStrands, thinMap, hP.height, hε.ne']
  refine .trans _ _ _ ?_ (.trans _ _ _ (.symm _ _ hiso) (ProperLink.isIsotopic_of_eqOn
    (fun i t => congrArg (fun R => relink e _ R _) hQ0)
    fun i t _ => congrArg (fun R => relink e _ R _) hQ0))
  have key : ∀ x ∈ L.image, relink (e ∘ thinMap f (fun _ => z₀) ε) (strand ([] : BraidWord m)) P x =
      relink e (strand ([] : BraidWord m)) (Q 1) x := fun x hx => by
    have hn : SeesBraidIn (e ∘ thinMap f (fun _ => z₀) ε) ([] : BraidWord m) L :=
      ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, h.isPure, hbox⟩
    rcases hn.inside_or_outside hx with ⟨p, ζ, hζI, rfl⟩ | hx'
    · rw [hn.relink_strand P p hζI, comp_apply, comp_apply, thinMap_strand_nil hf0,
        h.relink_strand (Q 1) p ⟨by nlinarith [hζI.1], by nlinarith [hζI.2]⟩, hQ1]
    · rw [relink_of_notMem _ hx']
      rcases h.inside_or_outside hx with ⟨p, z, hzI, rfl⟩ | hx''
      · rw [h.relink_strand (Q 1) p hzI]
        set ζ := (z - z₀) / ε with hζdef
        have hzζ : z = z₀ + ε * ζ := by rw [hζdef]; field_simp; ring
        have hζn : ζ ∉ Icc (0 : ℝ) 1 := fun hh => hx' ⟨_, strand_mem [] p hh, by
          rw [comp_apply, thinMap_strand_nil hf0, ← hzζ]⟩
        rw [hzζ, hQ1, hP.straight p ζ fun hh => hζn (Ioo_subset_Icc_self hh), thinMap_strand_nil
            hf0]
      · rw [relink_of_notMem _ hx'']
  exact ProperLink.isIsotopic_of_eqOn (fun i t => key _ (circle_mem_image L i t))
    fun i t ht => key _ (arc_mem_image L i ht)

end Canon.BraidWord
