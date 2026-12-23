import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBoxFollow
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBoxSquare
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLineEnds

/-!
# General position keeping a straight box

A straight band with the crossing, or nothing, in a clear straight box is moved to one with a
generic projection, fixed near the box. The bands with the same points outside the box follow.

## Main results

* `Canon.IsSlabModel.exists_generic_box`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {p : E} {ε : ℝ} {K : Set (E × E)} {S : Set E}

/-- Curves mixed with the curves of the band by a weight of the point on the band. -/
private def mixCurves (ψ : E → ℝ) (γ f : Fin a ⊕ Fin l → ℝ → E) : Fin a ⊕ Fin l → ℝ → E :=
  fun c t => f c t + ψ (γ c t) • (γ c t - f c t)

/-- **General position keeping the box.** A straight band with a model in the crossing in a clear
straight box, the other points seen over a larger square being in the plane of the box,
is homotopic to a generic one with the model in the box. Every band with the same points outside
the box is homotopic to a straight one with the same new points outside. -/
theorem IsSlabModel.exists_generic_box (hm : IsSlabModel (slabBoxPoint p ε) S K γ W)
    (h : IsStraightBand e γ W) (hε : 0 < ε) {R : ℝ} (hεR : ε < R) (hlo : R ≤ p 2)
    (hhi : p 2 + R ≤ 1) (hS : S ⊆ Skein.crossingModel) (hK : IsClearBox p ε K)
    (hflat : ∀ x ∈ K, |x.1 0 - p 0| < R → |x.1 2 - p 2| < R → x.1 1 = p 1) :
    ∃ (γ' : Fin a ⊕ Fin l → ℝ → E) (h' : IsStraightBand e γ' W) (K' : Set (E × E)),
      h'.tangle.IsGeneric ∧ SlabHomotopic e (γ, W) (γ', W) ∧
      IsSlabModel (slabBoxPoint p ε) S K' γ' W ∧ IsClearBox p ε K' ∧
      ∀ {a' l' : ℕ} {e' : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {κ V : Fin a' ⊕ Fin l' → ℝ → E}
        {S' : Set E}, IsSlabBand e' κ V → IsSlabModel (slabBoxPoint p ε) S' K κ V →
        ∃ κ' V', IsStraightBand e' κ' V' ∧ SlabHomotopic e' (κ, V) (κ', V') ∧
          IsSlabModel (slabBoxPoint p ε) S' K' κ' V' := by
  -- the sizes
  obtain ⟨r₁, hεr₁, hr₁⟩ := exists_between hεR
  obtain ⟨r₂, hr₁₂, hr₂⟩ := exists_between hr₁
  let b : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hε.trans hεr₁, hr₁₂⟩
  set ψ : E → ℝ := fun x => b (x 0 - p 0) * b (x 2 - p 2)
  have hψc : ContDiff ℝ ∞ ψ :=
    (b.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)).mul
      (b.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const))
  have hψone : ∀ x : E, |x 0 - p 0| ≤ r₁ → |x 2 - p 2| ≤ r₁ → ψ x = 1 := fun x h0 h2 => by
    simp [ψ, b.one_of_mem_closedBall (x := x 0 - p 0) (by simpa using h0),
      b.one_of_mem_closedBall (x := x 2 - p 2) (by simpa using h2)]
  have hψzero : ∀ x : E, r₂ ≤ |x 0 - p 0| ∨ r₂ ≤ |x 2 - p 2| → ψ x = 0 := by
    rintro x (hx | hx)
    · simp [ψ, b.zero_of_le_dist (x := x 0 - p 0) (by simpa using hx)]
    · simp [ψ, b.zero_of_le_dist (x := x 2 - p 2) (by simpa using hx)]
  have hψface : ∀ x : E, x 2 ∉ Ioo (0 : ℝ) 1 → r₂ < |x 2 - p 2| := fun x hx => by
    rcases not_and_or.1 hx with hz | hz
    · exact lt_abs.2 (.inr (by linarith [not_lt.1 hz]))
    · exact lt_abs.2 (.inl (by linarith [not_lt.1 hz]))
  set U : Fin a ⊕ Fin l → Set ℝ := fun c => {t | r₂ < |γ c t 0 - p 0| ∨ r₂ < |γ c t 2 - p 2|}
  have hUo : ∀ c, IsOpen (U c) := fun c => by
    have hc := (h.contDiff c).continuous
    exact (isOpen_lt (g := fun t => |γ c t 0 - p 0|) continuous_const (by fun_prop)).union
      (isOpen_lt (g := fun t => |γ c t 2 - p 2|) continuous_const (by fun_prop))
  have hoff := hm.isGenericOff_square h hε hlo hhi hS hK hflat hr₂
  have hcur : h.tangle.curve = γ := h.tangle_curve
  have hadm : h.tangle.Admits γ := by
    have := h.tangle.admits_curve
    rwa [hcur] at this
  let H : h.tangle.Motion :=
    { curve := fun c p => γ c p.2
      contDiff := fun c => (h.contDiff c).comp contDiff_snd
      admits := fun _ _ => hadm
      fixed := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩ }
  let P : (Fin a ⊕ Fin l → ℝ → E) → Prop := fun f => h.tangle.Admits f →
    h.tangle.Admits (mixCurves ψ γ f) ∧ h.tangle.IsGenericOff (mixCurves ψ γ f) U ∧
      (∀ c, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (mixCurves ψ γ f c) t, W c t]) ∧
      ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, mixCurves ψ γ f c t = γ c t ∨
        ε ≤ |mixCurves ψ γ f c t 0 - p 0| ∨ ε ≤ |mixCurves ψ γ f c t 2 - p 2|
  obtain ⟨G, hends, hP, hev, δ, hδ, hsame⟩ := H.exists_perturbation (P := P)
    (fun u₀ _ Z L f hf => by
      set L' := L ⊓ 𝓟 {z | h.tangle.Admits (f z)}
      suffices hQ : ∀ᶠ z in L', h.tangle.Admits (mixCurves ψ γ (f z)) ∧
          h.tangle.IsGenericOff (mixCurves ψ γ (f z)) U ∧
          (∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
            LinearIndependent ℝ ![deriv (mixCurves ψ γ (f z) c) t, W c t]) ∧
          ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, mixCurves ψ γ (f z) c t = γ c t ∨
            ε ≤ |mixCurves ψ γ (f z) c t 0 - p 0| ∨ ε ≤ |mixCurves ψ γ (f z) c t 2 - p 2| from
        eventually_inf_principal.1 hQ
      have hA : ∀ᶠ z in L', h.tangle.Admits (f z) :=
        eventually_inf_principal.2 (Eventually.of_forall fun _ hz => hz)
      have hcd : ∀ᶠ z in L', ∀ c, ContDiff ℝ ∞ (mixCurves ψ γ (f z) c) := hA.mono fun z hz c =>
        (hz.contDiff c).add ((hψc.comp (h.contDiff c)).smul ((h.contDiff c).sub (hz.contDiff c)))
      have hdiff : ∀ᶠ z in L', ∀ c, Differentiable ℝ (mixCurves ψ γ (f z) c) :=
        hcd.mono fun z hz c => (hz c).differentiable (by simp)
      have hper : ∀ᶠ z in L', ∀ i, Periodic (mixCurves ψ γ (f z) (.inr i)) 1 :=
        hA.mono fun z hz i t => by
          have e1 : f z (Sum.inr i) (t + 1) = f z (Sum.inr i) t := hz.periodic i t
          have e2 : γ (Sum.inr i) (t + 1) = γ (Sum.inr i) t := h.periodic i t
          exact (congrArg (fun v => f z (Sum.inr i) (t + 1) + ψ v • (v - f z (Sum.inr i) (t + 1)))
            e2).trans (congrArg (fun v => v + ψ (γ (Sum.inr i) t) • (γ (Sum.inr i) t - v)) e1)
      have hl : h.tangle.TendsToCurves (fun z => mixCurves ψ γ (f z)) L' γ := by
        intro c t ht
        have hft : Tendsto (fun x : Z × ℝ => (f x.1 c x.2, deriv (f x.1 c) x.2))
            (L' ×ˢ 𝓝[h.tangle.paramSet c] t) (𝓝 (γ c t, deriv (γ c) t)) :=
          Tangle.TendsToCurves.mono hf (inf_le_left : L' ≤ L) c t ht
        set g : ℝ → ℝ := fun s => ψ (γ c s)
        have hg : ContDiff ℝ ∞ g := hψc.comp (h.contDiff c)
        have hs : Tendsto (fun x : Z × ℝ => x.2) (L' ×ˢ 𝓝[h.tangle.paramSet c] t) (𝓝 t) :=
          tendsto_snd.mono_right nhdsWithin_le_nhds
        have hsub : Tendsto (fun x : Z × ℝ => γ c x.2 - f x.1 c x.2)
            (L' ×ˢ 𝓝[h.tangle.paramSet c] t) (𝓝 0) := by
          simpa using (((h.contDiff c).continuous.tendsto t).comp hs).sub hft.fst_nhds
        have hsub' : Tendsto (fun x : Z × ℝ => deriv (γ c) x.2 - deriv (f x.1 c) x.2)
            (L' ×ˢ 𝓝[h.tangle.paramSet c] t) (𝓝 0) := by
          simpa using ((((h.contDiff c).continuous_deriv (by simp)).tendsto t).comp hs).sub
            hft.snd_nhds
        refine Tendsto.prodMk_nhds ?_ (Tendsto.congr' (f₁ := fun x : Z × ℝ =>
          deriv (f x.1 c) x.2 + (g x.2 • (deriv (γ c) x.2 - deriv (f x.1 c) x.2) +
            deriv g x.2 • (γ c x.2 - f x.1 c x.2))) ?_ ?_)
        · simpa [mixCurves] using
            hft.fst_nhds.add (((hg.continuous.tendsto t).comp hs).smul hsub)
        · filter_upwards [hA.prod_inl _] with x hx
          have hd := ((hx.contDiff c).differentiable (by simp) x.2).hasDerivAt
          exact ((hd.add (((hg.differentiable (by simp) x.2).hasDerivAt).smul
            ((((h.contDiff c).differentiable (by simp) x.2).hasDerivAt).sub hd)))).deriv.symm
        · simpa using hft.snd_nhds.add ((((hg.continuous.tendsto t).comp hs).smul hsub').add
            ((((hg.continuous_deriv (by simp)).tendsto t).comp hs).smul hsub))
      have hedge : ∀ i (b : Fin 2), ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), ψ (γ (.inl i) t) = 0 := fun i b => by
        have hb : r₂ < |γ (.inl i) ((b : ℕ) : ℝ) 2 - p 2| := hψface _ (by
          rw [h.end_height, tangleBoundaryPoint_two]; split_ifs <;> simp)
        have hc := (h.contDiff (.inl i)).continuous
        filter_upwards [(isOpen_lt continuous_const (by fun_prop :
          Continuous fun s => |γ (.inl i) s 2 - p 2|)).mem_nhds hb] with s hs
        exact hψzero _ (.inr (le_of_lt hs))
      refine (hl.eventually_admits hadm hdiff hper hcd (hA.mono fun z hz i b => ?_)
        (hA.mono fun z hz i b => ?_)).and ((hl.eventually_isGenericOff hadm hdiff hper hUo
          hoff).and (Eventually.and ?_ ?_))
      · have e0 : ψ (γ (Sum.inl i) ((b : ℕ) : ℝ)) = 0 := (hedge i b).self_of_nhds
        have e1 : f z (Sum.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (i, b)) :=
          hz.arc_endpoint i b
        show f z (Sum.inl i) ((b : ℕ) : ℝ) + ψ (γ (Sum.inl i) ((b : ℕ) : ℝ)) •
          (γ (Sum.inl i) ((b : ℕ) : ℝ) - f z (Sum.inl i) ((b : ℕ) : ℝ)) = tangleBoundaryPoint _
        rw [e0, zero_smul, add_zero, e1]
        rfl
      · obtain ⟨η, hη, hv⟩ := hz.vertical i b
        obtain ⟨η', hη', hv'⟩ := Metric.eventually_nhds_iff.1 (hedge i b)
        refine ⟨min η η', lt_min hη hη', fun t ht htb => ?_⟩
        obtain ⟨h1, h2⟩ := lt_min_iff.1 htb
        have e0 : ψ (γ (Sum.inl i) ((b : ℕ) : ℝ)) = 0 := (hedge i b).self_of_nhds
        have e1 : ψ (γ (Sum.inl i) t) = 0 := hv' (by rwa [Real.dist_eq])
        have e2 : mixCurves ψ γ (f z) (Sum.inl i) t = f z (Sum.inl i) t := by
          show f z (Sum.inl i) t + _ • _ = _
          rw [e1, zero_smul, add_zero]
        have e3 : mixCurves ψ γ (f z) (Sum.inl i) ((b : ℕ) : ℝ) =
            f z (Sum.inl i) ((b : ℕ) : ℝ) := by
          show f z (Sum.inl i) ((b : ℕ) : ℝ) + _ • _ = _
          rw [e0, zero_smul, add_zero]
        show mixCurves ψ γ (f z) (Sum.inl i) t 0 = mixCurves ψ γ (f z) (Sum.inl i) _ 0 ∧
          mixCurves ψ γ (f z) (Sum.inl i) t 1 = mixCurves ψ γ (f z) (Sum.inl i) _ 1
        rw [e2, e3]
        exact hv t ht h1
      · refine eventually_all.2 fun c =>
          eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht => ?_
        have hlim : Tendsto (fun x : Z × ℝ => ![deriv (mixCurves ψ γ (f x.1) c) x.2, W c x.2])
            (L' ×ˢ 𝓝[Icc 0 1] t) (𝓝 ![deriv (γ c) t, W c t]) := by
          refine ((hl.tendsto_val ht tendsto_id).snd_nhds).matrixVecCons
            ((((h.contDiff_field c).continuous.tendsto t).mono_left nhdsWithin_le_nhds).comp
              tendsto_snd |>.matrixVecCons tendsto_const_nhds)
        refine hlim.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
        have := h.independent c t (Icc_subset_slabTimes c ht)
        rwa [h.derivWithin_eq c (Icc_subset_slabTimes c ht)] at this
      · refine eventually_all.2 fun c =>
          eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht => ?_
        have hv := (hl.tendsto_val ht tendsto_id (c := c)).fst_nhds
        have hc := (h.contDiff c).continuous
        by_cases hin : |γ c t 0 - p 0| < r₁ ∧ |γ c t 2 - p 2| < r₁
        · have hnb : {s | |γ c s 0 - p 0| < r₁ ∧ |γ c s 2 - p 2| < r₁} ∈ 𝓝[Icc 0 1] t :=
            nhdsWithin_le_nhds (((isOpen_lt (f := fun s => |γ c s 0 - p 0|) (by fun_prop)
              continuous_const).inter (isOpen_lt (f := fun s => |γ c s 2 - p 2|) (by fun_prop)
              continuous_const)).mem_nhds hin)
          filter_upwards [tendsto_snd.eventually_mem hnb] with x hx
          exact .inl (by simp [mixCurves, hψone _ hx.1.le hx.2.le])
        · have habs : ∀ k : Fin 3, Tendsto (fun x : Z × ℝ => |mixCurves ψ γ (f x.1) c x.2 k - p k|)
              (L' ×ˢ 𝓝[Icc 0 1] t) (𝓝 |γ c t k - p k|) := fun k =>
            ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub
              continuous_const).abs).tendsto _).comp hv
          rcases not_and_or.1 hin with hin | hin
          · exact ((habs 0).eventually_const_lt (hεr₁.trans_le (not_lt.1 hin))).mono
              fun _ hx => .inr (.inl hx.le)
          · exact ((habs 2).eventually_const_lt (hεr₁.trans_le (not_lt.1 hin))).mono
              fun _ hx => .inr (.inr hx.le))
  obtain ⟨τ, hτ, hgenG⟩ := G.exists_isGeneric_member hev
  set σ : ℝ → ℝ := fun u => τ * Real.smoothTransition u with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_one₀ hτ.2 (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)⟩
  have hQ := fun u => hP (σ u) (hσI u) (G.admits _ (hσI u))
  -- the family
  set F : Fin a ⊕ Fin l → ℝ × ℝ → E :=
    fun c x => mixCurves ψ γ (fun c t => G.curve c (σ x.1, t)) c x.2 with hF
  have hFc : ∀ c, ContDiff ℝ ∞ (F c) := fun c => by
    have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => G.curve c (σ x.1, x.2) := (G.contDiff c).comp
      ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
    exact hg.add ((hψc.comp ((h.contDiff c).comp contDiff_snd)).smul
      (((h.contDiff c).comp contDiff_snd).sub hg))
  have hnear : ∀ u i t, t ≤ δ ∨ 1 - δ ≤ t → F (.inl i) (u, t) = γ (.inl i) t := fun u i t ht => by
    have e1 : G.curve (Sum.inl i) (σ u, t) = γ (Sum.inl i) t := hsame i (σ u) t ht
    exact (congrArg (fun v => v + ψ (γ (Sum.inl i) t) • (γ (Sum.inl i) t - v)) e1).trans (by simp)
  have hband : ∀ u, IsStraightBand e (fun c t => F c (u, t)) W := fun u =>
    h.of_admits (hQ u).1 (hQ u).2.2.1 hδ (hnear u)
  have hF0 : ∀ c t, F c (0, t) = γ c t := fun c t => by
    simp [hF, mixCurves, hσ, Real.smoothTransition.zero_of_nonpos, hends c 0 t (by simp), H]
  have hfam : IsSlabFamily e F fun c x => W c x.2 :=
    ⟨fun c => (hFc c).contDiffOn, fun c => ((h.contDiff_field c).comp contDiff_snd).contDiffOn,
      fun u => (hband u).toIsSlabBand⟩
  -- near the faces nothing moves
  obtain ⟨c₀, hc₀, hfar⟩ := hfam.exists_faceDistance hδ
  obtain ⟨harc, hcirc⟩ := hfar 0 ⟨le_rfl, zero_le_one⟩
  set O : Set E := {x | |x 0 - p 0| < r₁ ∧ |x 2 - p 2| < r₁} ∪ {x | x 2 < c₀ ∨ 1 - c₀ < x 2}
  have hO : IsOpen O :=
    ((isOpen_lt (f := fun x : E => |x 0 - p 0|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun x : E => |x 2 - p 2|) (by fun_prop) continuous_const)).union
      ((isOpen_lt (f := fun x : E => x 2) (by fun_prop) continuous_const).union
        (isOpen_lt (g := fun x : E => x 2) continuous_const (by fun_prop)))
  set C : Set E := {x | |x 0 - p 0| ≤ ε ∧ |x 2 - p 2| ≤ ε}
  have hC : IsClosed C :=
    (isClosed_le (f := fun x : E => |x 0 - p 0|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun x : E => |x 2 - p 2|) (by fun_prop) continuous_const)
  have hCO : C ⊆ O := fun x hx => .inl ⟨hx.1.trans_lt hεr₁, hx.2.trans_lt hεr₁⟩
  have hface : ∀ x : E, x 2 ∉ Ioo (0 : ℝ) 1 → x ∈ O := fun x hx => by
    rcases not_and_or.1 hx with hz | hz
    · exact .inr (.inl (by linarith [not_lt.1 hz]))
    · exact .inr (.inr (by linarith [not_lt.1 hz]))
  have hfix : ∀ u c, ∀ t ∈ slabTimes c, F c (0, t) ∈ O → F c (u, t) = F c (0, t) := by
    intro u c t ht ho
    have h0 := hF0 c t
    rcases ho with ⟨ho0, ho2⟩ | ho
    · rw [h0] at ho0 ho2 ⊢
      simp [hF, mixCurves, hψone _ ho0.le ho2.le]
    rcases c with i | i
    swap
    · rcases ho with ho | ho
      exacts [absurd (hcirc i t).1 (not_le.2 ho), absurd (hcirc i t).2 (not_le.2 ho)]
    by_cases hb : ∀ b, δ ≤ slabEndParam b t
    · rcases ho with ho | ho
      exacts [absurd (harc i t ht hb).1 (not_le.2 ho), absurd (harc i t ht hb).2 (not_le.2 ho)]
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    have hside : t ≤ δ ∨ 1 - δ ≤ t := by
      fin_cases b <;> simp [slabEndParam, endDir] at hb <;> [left; right] <;> linarith
    rw [hnear u i t hside, hnear 0 i t hside]
  have hout : ∀ u c, ∀ t ∈ slabTimes c, F c (u, t) = γ c t ∨
      ε ≤ |F c (u, t) 0 - p 0| ∨ ε ≤ |F c (u, t) 2 - p 2| := by
    intro u c t ht
    rcases c with i | i
    · exact (hQ u).2.2.2 (.inl i) t ht
    · have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have e1 := ((hband u).periodic i).sub_int_mul_eq ⌊t⌋ (x := t)
      have e2 := (h.periodic i).sub_int_mul_eq ⌊t⌋ (x := t)
      simp only [mul_one, Int.self_sub_floor] at e1 e2
      rw [← e1, ← e2]
      exact (hQ u).2.2.2 (.inr i) _ hfr
  set γ₁ : Fin a ⊕ Fin l → ℝ → E := fun c t => F c (1, t)
  set K' : Set (E × E) :=
    {y | ∃ c, ∃ t ∈ slabTimes c, (γ c t, W c t) ∈ K ∧ y = (γ₁ c t, W c t)}
  have hclear : IsClearBox p ε K' := by
    rintro _ ⟨c, t, ht, hk, rfl⟩
    rcases hout 1 c t ht with he | he
    · have := hK _ hk
      simp only [γ₁] at this ⊢
      rwa [he]
    · exact he
  have hsubK : K ⊆ slabFramedPoints (fun c t => F c (0, t)) W := fun x hx => by
    obtain ⟨c, t, ht, he⟩ := mem_iUnion.1 (hm.framedPoints_eq.superset (.inl hx))
    exact mem_slabFramedPoints.2 ⟨c, t, ht, by rw [hF0]; exact he⟩
  have hbox : ∀ {S' : Set E},
      ∀ x ∈ (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
        (S' ∩ Skein.modelBox), x.1 ∈ C := by
    rintro S' _ ⟨q, hq, rfl⟩
    constructor <;> simp [abs_mul, abs_of_pos hε]
    exacts [mul_le_of_le_one_right hε.le (hq.2 0).le, mul_le_of_le_one_right hε.le (hq.2 1).le]
  have hdisj : ∀ {S' : Set E}, ∀ u c, ∀ t ∈ slabTimes c, (F c (0, t), W c t) ∈ K →
      ∀ x ∈ (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
        (S' ∩ Skein.modelBox), F c (u, t) ≠ x.1 := by
    rintro S' u c t ht hk _ ⟨q, hq, rfl⟩ he
    dsimp only at he
    rw [hF0] at hk
    rcases hout u c t ht with he' | he'
    · exact disjoint_left.1 (hK.disjoint hε) (mem_image_of_mem Prod.fst hk)
        ⟨q, hq.2, by rw [← he, he']⟩
    · rw [he] at he'
      rcases he' with he' | he' <;> simp [abs_mul, abs_of_pos hε] at he' <;>
        [nlinarith [hq.2 0]; nlinarith [hq.2 1]]
  have hpts : slabFramedPoints γ₁ W = K' ∪
      (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
        (S ∩ Skein.modelBox) := by
    have hfixB : ∀ c, ∀ t ∈ slabTimes c,
        (γ c t, W c t) ∈ (fun q =>
          (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
            (S ∩ Skein.modelBox) → γ₁ c t = γ c t := fun c t ht hb =>
      (hfix 1 c t ht (hCO (by rw [hF0]; exact hbox _ hb))).trans (hF0 c t)
    ext y
    rw [mem_slabFramedPoints]
    constructor
    · rintro ⟨c, t, ht, rfl⟩
      rcases hm.framedPoints_eq.subset (mem_slabFramedPoints.2 ⟨c, t, ht, rfl⟩) with hk | hb
      · exact .inl ⟨c, t, ht, hk, rfl⟩
      · exact .inr (by rwa [hfixB c t ht hb])
    · rintro (⟨c, t, ht, -, rfl⟩ | hy)
      · exact ⟨c, t, ht, rfl⟩
      · obtain ⟨c, t, ht, rfl⟩ := mem_slabFramedPoints.1 (hm.framedPoints_eq.superset (.inr hy))
        exact ⟨c, t, ht, by rw [hfixB c t ht hy]⟩
  have h₁ : IsStraightBand e γ₁ W := hband 1
  refine ⟨γ₁, h₁, K', ?_, ⟨F, _, hfam, fun c t _ => ⟨⟨hF0 c t, rfl⟩, rfl, rfl⟩⟩,
    ⟨hpts, hclear.disjoint hε⟩, hclear, fun {a' l' e' κ V S'} hκ hmκ => ?_⟩
  · -- generic
    refine (Tangle.isGeneric_withCurves_iff (hQ 1).1).2 ?_
    refine (hQ 1).2.1.of_eqOn hUo ((G.isGeneric_member_iff hτ).1 hgenG) fun c t ht => ?_
    simp only [mixCurves, hψzero _ (ht.imp le_of_lt le_of_lt), zero_smul, add_zero, hσ,
      Real.smoothTransition.one_of_one_le le_rfl, mul_one]
  · obtain ⟨κ₁, hκ₁, hh₁, hpts₁⟩ := hκ.exists_followed hFc (fun u => (hband u).toIsSlabBand) hO hC
      hCO hface hfix hmκ.framedPoints_eq hsubK hbox hdisj
    have hall : slabFramedPoints κ₁ V = K' ∪
        (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
          (S' ∩ Skein.modelBox) := by
      simpa only [hF0] using hpts₁
    obtain ⟨η, hη, hlines⟩ := h₁.exists_lines
    obtain ⟨η', hη', hηlt⟩ := exists_between (lt_min hη (lt_min (show 0 < p 2 - ε by linarith)
      (show 0 < 1 - (p 2 + ε) by linarith)))
    obtain ⟨hη'η, hη'lo, hη'hi⟩ := lt_min_iff.1 hηlt |>.imp_right lt_min_iff.1
    have hlow : ∀ d, ∀ t ∈ slabTimes d, κ₁ d t 2 ≤ η' ∨ 1 - η' ≤ κ₁ d t 2 →
        ∃ c, ∃ s ∈ slabTimes c, γ₁ c s = κ₁ d t ∧ W c s = V d t := by
      intro d t ht hz
      rcases hall.subset (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) with ⟨c, s, hs, -, he⟩ | hb
      · exact ⟨c, s, hs, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
      · have hb2 := (hbox _ hb).2
        rw [abs_le] at hb2
        rcases hz with hz | hz <;> linarith [hb2.1, hb2.2]
    obtain ⟨κ', V', hs', hh', hpts'⟩ := hκ₁.exists_straight_of_lines hη'
      (fun d t ht hz => by
        obtain ⟨c, s, hs, e1, e2⟩ := hlow d t ht (.inl hz)
        rw [← e1, ← e2]
        exact (hlines c s hs).1 (by rw [e1]; linarith))
      (fun d t ht hz => by
        obtain ⟨c, s, hs, e1, e2⟩ := hlow d t ht (.inr hz)
        rw [← e1, ← e2]
        exact (hlines c s hs).2 (by rw [e1]; linarith))
    exact ⟨κ', V', hs', hh₁.trans hh', hpts'.trans hall, hclear.disjoint hε⟩

end Canon
