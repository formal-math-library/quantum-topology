import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.ModelFlow

/-!
# A collar of a surface bent over a plane of another

In a plane of a surface `F` let a bent plane replace the level zero of `F × ℝ`. Its flow,
continued outside the plane by the translation of the line, carries any parametrisation of the
changed level to a collar of it which is the product collar away from the bend.

## Main definitions

* `bentLevel π h`: the function with this level.

## Main results

* `IsBentPlane.exists_bentCollar`: the collar.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ}

open scoped Classical in
/-- The height of the line, replaced over the image of the plane by `h`. -/
def bentLevel (π : EuclideanSpace ℝ (Fin 2) → F) (h : PlaneLine → ℝ) (y : F × ℝ) : ℝ :=
  if y.1 ∈ range π then h (invFun π y.1, y.2) else y.2

/-- The part of a surface over which the level may be bent. -/
def bendDisc (π : EuclideanSpace ℝ (Fin 2) → F) (B : ℝ) : Set F := π '' {x | ‖x‖ ^ 2 < B + 2}

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Over the plane the level is the bent one. -/
theorem bentLevel_plane (hi : Injective π) (z : PlaneLine) :
    bentLevel π h (π z.1, z.2) = h z := by
  simp [bentLevel, leftInverse_invFun hi z.1]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Off the disc the new level and sides are those of the line. -/
theorem IsBentPlane.bentLevel_sign (H : IsBentPlane h B) (hi : Injective π) {y : F × ℝ}
    (hy : y.1 ∉ bendDisc π B) :
    (bentLevel π h y < 0 ↔ y.2 < 0) ∧ (bentLevel π h y = 0 ↔ y.2 = 0) := by
  by_cases hp : y.1 ∈ range π
  · obtain ⟨x, hx⟩ := hp
    have hxB : B < planeLineSq (x, y.2) := by
      have : B + 2 ≤ ‖x‖ ^ 2 := not_lt.1 fun hlt => hy ⟨x, hlt, hx⟩
      simp only [planeLineSq]
      nlinarith [sq_nonneg y.2]
    rw [show y = (π (x, y.2).1, (x, y.2).2) from Prod.ext hx.symm rfl, bentLevel_plane hi]
    exact ⟨H.neg_iff _ hxB.le, H.eq_zero_iff hxB⟩
  · simp [bentLevel, hp]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The bend misses the points outside it. -/
theorem bendDisc_subset_range (π : EuclideanSpace ℝ (Fin 2) → F) (B : ℝ) :
    bendDisc π B ⊆ range π := image_subset_range _ _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The image of a closed ball of the plane is closed. -/
theorem isClosed_image_bendBall [T2Space F] (hπ : Continuous π) (r : ℝ) :
    IsClosed (π '' {x | ‖x‖ ^ 2 ≤ r}) := by
  refine ((Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ?_).image hπ).isClosed
  refine Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 (|r| + 1)) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  simp only [mem_ofPred_eq] at hx
  nlinarith [norm_nonneg x, le_abs_self r, abs_nonneg r]

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The flow of the bent plane continued by translations of the line. -/
theorem IsBentPlane.exists_bentFlow (H : IsBentPlane h B)
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π) :
    ∃ Γ : ℝ → F × ℝ → F × ℝ,
      ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × (F × ℝ) => Γ q.1 q.2) ∧
      (∀ y, Γ 0 y = y) ∧ (∀ s t y, Γ (s + t) y = Γ s (Γ t y)) ∧
      (∀ y : F × ℝ, y.1 ∉ bendDisc π B → ∀ t, Γ t y = (y.1, y.2 + t)) ∧
      (∀ y, ∀ t > 0, 0 ≤ bentLevel π h y → 0 < bentLevel π h (Γ t y)) ∧
      ∀ z : PlaneLine, h z = 0 → ∃ v, 0 < fderiv ℝ h z v ∧
        HasDerivAt (fun t => ((invFun π (Γ t (π z.1, z.2)).1, (Γ t (π z.1, z.2)).2) : PlaneLine))
          v 0 := by
  classical
  obtain ⟨Φ, hΦ, h0, hadd, htr, hcross, hv⟩ := H.exists_flow
  let Γ : ℝ → F × ℝ → F × ℝ := fun t y => if y.1 ∈ range π then
    (π (Φ t (invFun π y.1, y.2)).1, (Φ t (invFun π y.1, y.2)).2) else (y.1, y.2 + t)
  have hinR : ∀ (t : ℝ) (y : F × ℝ), y.1 ∈ range π →
      Γ t y = (π (Φ t (invFun π y.1, y.2)).1, (Φ t (invFun π y.1, y.2)).2) :=
    fun t y hp => if_pos hp
  have hnot : ∀ (t : ℝ) (y : F × ℝ), y.1 ∉ range π → Γ t y = (y.1, y.2 + t) :=
    fun t y hp => if_neg hp
  clear_value Γ
  have hin : ∀ (t : ℝ) (z : PlaneLine), Γ t (π z.1, z.2) = (π (Φ t z).1, (Φ t z).2) := fun t z => by
    rw [hinR t (π z.1, z.2) (mem_range_self _), leftInverse_invFun hi z.1]
  have hout : ∀ y : F × ℝ, y.1 ∉ bendDisc π B → ∀ t, Γ t y = (y.1, y.2 + t) := by
    intro y hy t
    by_cases hp : y.1 ∈ range π
    · obtain ⟨x, hx⟩ := hp
      have hxB : B + 2 ≤ ‖x‖ ^ 2 := not_lt.1 fun hlt => hy ⟨x, hlt, hx⟩
      obtain ⟨p, s⟩ := y
      obtain rfl : π x = p := hx
      rw [hin t (x, s), htr (x, s) hxB]
    · exact hnot t y hp
  refine ⟨Γ, ?_, fun y => ?_, fun s t y => ?_, hout, fun y t ht hy => ?_, fun z hz => ?_⟩
  · intro q
    by_cases hp : q.2.1 ∈ range π
    · have hop : IsOpen {q : ℝ × (F × ℝ) | q.2.1 ∈ range π} :=
        hπ.isOpen_range.preimage (continuous_fst.comp continuous_snd)
      have hinv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFun π) q.2.1 :=
        (hπ.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.contMDiffAt
          (hπ.isOpen_range.mem_nhds hp)
      have hfs : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓡 2) ∞
          (fun r : ℝ × (F × ℝ) => r.2.1) q := (contMDiff_fst.comp contMDiff_snd).contMDiffAt
      have hg : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ, ℝ × PlaneLine) ∞
          (fun r : ℝ × (F × ℝ) => ((r.1, (invFun π r.2.1, r.2.2)) : ℝ × PlaneLine)) q :=
        contMDiffAt_fst.prodMk_space ((hinv.comp q hfs).prodMk_space
          (contMDiff_snd.comp contMDiff_snd).contMDiffAt)
      have h1 : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ, PlaneLine) ∞
          (fun r : ℝ × (F × ℝ) => Φ r.1 (invFun π r.2.1, r.2.2)) q :=
        ContMDiffAt.comp (g := fun u : ℝ × PlaneLine => Φ u.1 u.2) q hΦ.contMDiff.contMDiffAt hg
      have hX : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓡 2) ∞
          (fun r : ℝ × (F × ℝ) => (Φ r.1 (invFun π r.2.1, r.2.2)).1) q :=
        ContMDiffAt.comp (g := fun u : PlaneLine => u.1) q contDiff_fst.contMDiff.contMDiffAt h1
      have hY : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
          (fun r : ℝ × (F × ℝ) => (Φ r.1 (invFun π r.2.1, r.2.2)).2) q :=
        ContMDiffAt.comp (g := fun u : PlaneLine => u.2) q contDiff_snd.contMDiff.contMDiffAt h1
      refine (ContMDiffAt.prodMk (ContMDiffAt.comp (g := π) q hπ.contMDiff.contMDiffAt hX)
        hY).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hp] with r hr
      exact hinR r.1 r.2 hr
    · have hc := (isClosed_image_bendBall hπ.contMDiff.continuous (B + 2)).isOpen_compl.preimage
        ((continuous_fst.comp continuous_snd) : Continuous fun q : ℝ × (F × ℝ) => q.2.1)
      refine ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add contMDiff_fst)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hc.mem_nhds (fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩)] with r hr
      exact hout _ (fun ⟨x, hx, e⟩ => hr ⟨x, le_of_lt (show ‖x‖ ^ 2 < B + 2 from hx), e⟩) _
  · by_cases hp : y.1 ∈ range π
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨p, s⟩ := y
      obtain rfl : π x = p := hx
      rw [hin 0 (x, s), h0]
    · simp [hout y fun h => hp (bendDisc_subset_range _ _ h)]
  · by_cases hp : y.1 ∈ range π
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨p, r⟩ := y
      obtain rfl : π x = p := hx
      rw [hin (s + t) (x, r), hin t (x, r), hin s (Φ t (x, r)), hadd]
    · have hy : y.1 ∉ bendDisc π B := fun h => hp (bendDisc_subset_range _ _ h)
      rw [hout y hy, hout y hy, hout (y.1, y.2 + t) hy]
      exact Prod.ext rfl (by ring)
  · by_cases hp : y.1 ∈ range π
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨p, s⟩ := y
      obtain rfl : π x = p := hx
      rw [hin t (x, s), bentLevel_plane hi (Φ t (x, s))]
      exact hcross _ t ht (le_of_le_of_eq hy (bentLevel_plane (h := h) hi (x, s)))
    · rw [hnot t y hp]
      simp only [bentLevel, if_neg hp] at hy ⊢
      linarith
  · obtain ⟨v, hv, hpos⟩ := hv z hz
    refine ⟨v, hpos, hv.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
    simp only [hin, leftInverse_invFun hi (Φ t z).1]

variable {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] {k : F' → F × ℝ}

/-- A parametrisation of the bent level extends to a collar which is the product away from the
bend and crosses the level upwards. -/
theorem IsBentPlane.exists_bentCollar (H : IsBentPlane h B)
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π)
    (hk : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ k) (hki : Injective k)
    (hkd : ∀ q, Injective (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q))
    (hk0 : ∀ q, bentLevel π h (k q) = 0) :
    ∃ J : F' × ℝ → F × ℝ,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J ∧ Injective J ∧
      (∀ q, J (q, 0) = k q) ∧
      (∀ q, (k q).1 ∉ bendDisc π B → ∀ t, J (q, t) = ((k q).1, t)) ∧
      ∀ q, ∀ t > 0, 0 < bentLevel π h (J (q, t)) ∧ bentLevel π h (J (q, -t)) < 0 := by
  obtain ⟨Γ, hΓ, h0, hadd, hout, hcross, hv⟩ := H.exists_bentFlow hπ hi
  have hneg : ∀ y, ∀ t < 0, bentLevel π h y = 0 → bentLevel π h (Γ t y) < 0 := fun y t ht hy => by
    by_contra! hle
    have := hcross _ (-t) (neg_pos.2 ht) hle
    rw [← hadd, neg_add_cancel, h0, hy] at this
    exact lt_irrefl _ this
  let J : F' × ℝ → F × ℝ := fun q => Γ q.2 (k q.1)
  have hJ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J :=
    hΓ.comp (contMDiff_snd.prodMk (hk.comp contMDiff_fst))
  have hJ0 : ∀ q, J (q, 0) = k q := fun q => h0 _
  have hJi : Injective J := by
    rintro ⟨q, s⟩ ⟨q', t⟩ he
    have he' : k q = Γ (t - s) (k q') := by
      have := congrArg (Γ (-s)) he
      simpa [J, ← hadd, h0, sub_eq_neg_add] using this
    obtain rfl : t = s := by
      rcases lt_trichotomy (t - s) 0 with h1 | h1 | h1
      · exact absurd (hk0 q) (he' ▸ (hneg _ _ h1 (hk0 q')).ne)
      · exact sub_eq_zero.1 h1
      · exact absurd (hk0 q) (he' ▸ (hcross _ _ h1 (hk0 q').ge).ne')
    rw [sub_self, h0] at he'
    exact Prod.ext (hki he') rfl
  have hbij0 : ∀ q, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) J (q, 0)) := by
    intro q
    have hdJ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) J (q, 0) :=
      hJ.mdifferentiableAt (by simp)
    refine (injective_iff_map_eq_zero _).2 fun w' hw => ?_
    set w : EuclideanSpace ℝ (Fin 2) × ℝ := w'
    set a : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t : ℝ => J (q, t)) 0
    set dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q
    have e : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) = dk w.1 + a w.2 := by
      have e0 := mfderiv_prod_eq_add_apply hdJ (v := w')
      rw [hw] at e0
      refine e0.trans (congrArg₂ (· + ·) ?_ rfl)
      exact congrArg (fun f : F' → F × ℝ => mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) f q w'.1) (funext hJ0)
    suffices hs : w.2 = 0 by
      rw [hs, map_zero, add_zero] at e
      exact Prod.ext (hkd q ((e.symm).trans (map_zero dk).symm)) hs
    have hda : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t : ℝ => J (q, t)) 0 a :=
      ((hJ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hdk : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q dk :=
      (hk.mdifferentiableAt (by simp)).hasMFDerivAt
    by_cases hp : (k q).1 ∈ range π
    · obtain ⟨x, hx⟩ := hp
      set z : PlaneLine := (x, (k q).2)
      have hkz : k q = (π z.1, z.2) := Prod.ext hx.symm rfl
      have hhz : h z = 0 := by rw [← bentLevel_plane (h := h) hi z, ← hkz]; exact hk0 q
      let G : F × ℝ → PlaneLine := fun y => (invFun π y.1, y.2)
      have hG : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, PlaneLine) ∞ G (k q) :=
        (((hπ.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.contMDiffAt
          (hπ.isOpen_range.mem_nhds ⟨x, hx⟩)).comp (k q) contMDiffAt_fst).prodMk_space
            contMDiffAt_snd
      have hGd := (hG.mdifferentiableAt (by simp)).hasMFDerivAt
      set dG : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] PlaneLine :=
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, PlaneLine) G (k q)
      have hGz : G (k q) = z := by rw [hkz]; exact Prod.ext (leftInverse_invFun hi x) rfl
      have hh : HasMFDerivAt 𝓘(ℝ, PlaneLine) 𝓘(ℝ) h (G (k q)) (fderiv ℝ h z) := by
        rw [hGz]
        exact (H.contDiff.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt
      have hzero : ∀ u, fderiv ℝ h z (dG (dk u)) = 0 := fun u => by
        have h1 := hh.comp q (hGd.comp q hdk)
        have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (h ∘ G ∘ k) q 0 := by
          refine (hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq ?_
          filter_upwards [(hπ.isOpen_range.preimage
            (continuous_fst.comp hk.continuous)).mem_nhds ⟨x, hx⟩] with q' hq'
          obtain ⟨x', hx'⟩ := hq'
          have := hk0 q'
          rw [show k q' = (π (x', (k q').2).1, (k q').2) from Prod.ext hx'.symm rfl,
            bentLevel_plane hi] at this
          rw [comp_apply, comp_apply, show G (k q') = (x', (k q').2) from Prod.ext
            ((congrArg (invFun π) hx'.symm).trans (leftInverse_invFun hi x')) rfl]
          exact this
        exact LinearMap.congr_fun (congrArg ContinuousLinearMap.toLinearMap
          (hasMFDerivAt_unique h1 h2)) u
      obtain ⟨v, hvpos, hvd⟩ := hv z hhz
      have hGa : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, PlaneLine) (fun t : ℝ => G (J (q, t))) 0 (dG.comp a) :=
        (show HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, PlaneLine) G (J (q, 0)) dG from
          (hJ0 q).symm ▸ hGd).comp 0 hda
      have hav : dG (a 1) = v := by
        have hf : HasFDerivAt (fun t : ℝ => G (J (q, t))) (dG.comp a) 0 :=
          hasMFDerivAt_iff_hasFDerivAt.1 hGa
        have : HasDerivAt (fun t : ℝ => G (J (q, t))) (dG (a 1)) 0 := hf.hasDerivAt
        exact this.unique (hvd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp [G, J, hkz]))
      have e' := congrArg (fun u => fderiv ℝ h z (dG u)) e
      have ha : a w.2 = (w.2 : ℝ) • a 1 := by
        rw [← ContinuousLinearMap.map_smul]; simp
      simp only [map_zero, map_add] at e'
      rw [hzero, zero_add, show dG (a w.2) = (w.2 : ℝ) • dG (a 1) by rw [ha, map_smul], map_smul,
        hav, smul_eq_mul] at e'
      exact (mul_eq_zero.1 e'.symm).resolve_right hvpos.ne'
    · have hO : ∀ᶠ q' in 𝓝 q, (k q').2 = 0 := by
        filter_upwards
          [((isClosed_image_bendBall hπ.contMDiff.continuous (B + 2)).isOpen_compl.preimage
          (continuous_fst.comp hk.continuous)).mem_nhds (fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩)] with q' hq'
        exact ((H.bentLevel_sign hi fun ⟨x, hx, e⟩ =>
          hq' ⟨x, le_of_lt (show ‖x‖ ^ 2 < B + 2 from hx), e⟩).2).1 (hk0 q')
      have hy : (k q).1 ∉ bendDisc π B := fun h => hp (bendDisc_subset_range _ _ h)
      have hsnd := fun y : F × ℝ => (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ)) (n := ∞)
        |>.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
      have h1 : (a 1).2 = 1 := by
        have := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (J (q, 0))).comp 0 hda
        have hf : HasFDerivAt (fun t : ℝ => (J (q, t)).2)
            ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp a) 0 :=
          hasMFDerivAt_iff_hasFDerivAt.1 this
        have h2 : HasDerivAt (fun t : ℝ => (J (q, t)).2) ((a 1).2) 0 := hf.hasDerivAt
        exact h2.unique ((hasDerivAt_id' 0).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp [J, hout _ hy, hO.self_of_nhds]))
      have h2 : ∀ u, (dk u).2 = 0 := fun u => by
        have := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (k q)).comp q hdk
        exact LinearMap.congr_fun (congrArg ContinuousLinearMap.toLinearMap (hasMFDerivAt_unique
          this ((hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hO))) u
      have ha : a w.2 = (w.2 : ℝ) • a 1 := by
        rw [← ContinuousLinearMap.map_smul]; simp
      have e' := congrArg Prod.snd e
      rw [ha] at e'
      simpa [h1, h2] using e'.symm
  refine ⟨J, fun p => ?_, hJi, hJ0, fun q hq t => ?_, fun q t ht =>
    ⟨hcross _ _ ht (hk0 q).ge, hneg _ _ (neg_neg_of_pos ht) (hk0 q)⟩⟩
  · obtain ⟨q, s⟩ := p
    have hΓs : ∀ s, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (Γ s) := fun s =>
      hΓ.comp (contMDiff_const.prodMk contMDiff_id)
    let D : (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) :=
      { toFun := Γ s
        invFun := Γ (-s)
        left_inv := fun y => by simp [← hadd, h0]
        right_inv := fun y => by simp [← hadd, h0]
        contMDiff_toFun := hΓs s
        contMDiff_invFun := hΓs (-s) }
    let S : (F' × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F' × ℝ) :=
      { toFun := fun y => (y.1, y.2 - s)
        invFun := fun y => (y.1, y.2 + s)
        left_inv := fun y => by simp
        right_inv := fun y => by simp
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
    let dJ : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) J (q, 0)
    have hsurj : Surjective dJ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := dJ.toLinearMap) rfl).1
        (hbij0 q)
    have hloc : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J (q, 0) :=
      isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint univ_mem hJ.contMDiffOn
        ⟨hbij0 q, hsurj⟩
    have hS : S (q, s) = (q, 0) := Prod.ext rfl (sub_self s)
    have heq : J = D ∘ J ∘ S := funext fun y => by
      change Γ y.2 (k y.1) = Γ s (Γ (y.2 - s) (k y.1))
      rw [← hadd, add_sub_cancel]
    rw [heq]
    exact ((S.isLocalDiffeomorph (q, s)).comp _ _ (hS ▸ hloc)).comp _ _ (D.isLocalDiffeomorph _)
  · have h2 : (k q).2 = 0 := ((H.bentLevel_sign hi hq).2).1 (hk0 q)
    simp [J, hout _ hq, h2]

end Canon
