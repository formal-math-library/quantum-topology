/-
The symmetry up to smooth forms of the charge of a joined propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedRest

/-!
# The charge of a joined propagator is symmetric up to smooth forms

A form on pairs is symmetric up to smooth forms if near every diagonal point of the interior its
defect of symmetry is smooth.  This property passes along a local diffeomorphism.  So off the seam
the joined propagator of two propagators that are symmetric up to smooth forms has it, and there
the charge differs from it by a smooth form; at the seam the charge is the mean of the angular
form, which is symmetric.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_of_local`
* `QuantisationTheory.BVBFV.exists_smoothDefect_of_pullback`: along a local diffeomorphism.
* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_chargePart`: the charge.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P A : PolarisedManifold n}

omit A in
/-- **A form whose defect of symmetry is smooth near each diagonal point of the interior is
symmetric up to smooth forms.** -/
theorem isSymmetricUpToSmooth_of_local {η : P.PairForm n}
    (h : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → ∃ (O : Set (P.M × P.M)) (D : P.PairForm n),
      IsOpen O ∧ (x, x) ∈ O ∧
        Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D ∧
        ∀ q ∈ O, q.1 ≠ q.2 → ∀ w,
          D q w = η q w - (-1) ^ (n + 1) * η q.swap fun i => ((w i).2, (w i).1)) :
    IsSymmetricUpToSmooth η := by
  classical
  choose O D hO hxO hD hv using h
  set Δ : P.PairForm n := η - (-1 : ℝ) ^ (n + 1) • transposeForm η
  have hΔ : ∀ q w, Δ q w = η q w - (-1) ^ (n + 1) * η q.swap fun i => ((w i).2, (w i).1) :=
    fun q w => by
      simp only [Δ, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, transposeForm_apply, smul_eq_mul]
  refine ⟨fun q => if h : q.1 = q.2 ∧ (𝓡∂ (n + 1)).IsInteriorPoint q.1 then D q.1 h.2 q else Δ q,
    fun x hx => ?_, fun q hq w => ?_⟩
  · set U : Set (P.M × P.M) := O x hx ∩ (𝓡∂ (n + 1)).interior P.M ×ˢ (𝓡∂ (n + 1)).interior P.M
    have hI : IsOpen ((𝓡∂ (n + 1)).interior P.M) := ModelWithCorners.isOpen_interior (n := ∞)
      (by simp)
    have hU : IsOpen U := (hO x hx).inter (hI.prod hI)
    have hxU : (x, x) ∈ U := ⟨hxO x hx, hx, hx⟩
    refine (((hD x hx).mono inter_subset_left).congr hU fun q hq => ?_) _ hxU |>.contDiffAt ?_
    · obtain ⟨a, b⟩ := q
      by_cases hab : a = b
      · subst hab
        rw [dif_pos ⟨rfl, hq.2.1⟩]
        exact FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hO a hq.2.1).inter (hO x hx))
          ((hD a hq.2.1).mono inter_subset_left) ((hD x hx).mono inter_subset_right)
          (fun z hz hne => ContinuousAlternatingMap.ext fun w =>
            (hv a hq.2.1 z hz.1 hne w).trans (hv x hx z hz.2 hne w).symm)
          ⟨hxO a hq.2.1, hq.1⟩
      · rw [dif_neg fun h => hab h.1]
        exact ContinuousAlternatingMap.ext fun w =>
          (hΔ _ w).trans (hv x hx _ hq.1 hab w).symm
    · refine mem_of_superset (mem_interior_iff_mem_nhds.1 ?_)
        (extChartAt_target_subset_range (x, x))
      refine ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).isInteriorPoint_iff (x := (x, x)) |>.1 ?_
      show (x, x) ∈ ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).interior (P.M × P.M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨hx, hx⟩
  · refine (DFunLike.congr_fun (dif_neg fun h => hq h.1) w).trans (hΔ q w)

/-- **Along a local diffeomorphism the defect of symmetry of the image is smooth** near the images
of the diagonal points of the interior. -/
theorem exists_smoothDefect_of_pullback {f : A.M → P.M} {U : Set A.M} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f x) {η : P.PairForm n}
    {η₁ : A.PairForm n}
    (hpull : ∀ p ∈ U ×ˢ U, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f) η p = η₁ p)
    (hs : IsSmoothOnTwoPoints A η₁) (hsym : IsSymmetricUpToSmooth η₁) {x : A.M} (hx : x ∈ U)
    (hxi : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ (O : Set (P.M × P.M)) (D : P.PairForm n), IsOpen O ∧ (f x, f x) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D ∧
      ∀ q ∈ O, q.1 ≠ q.2 → ∀ w,
        D q w = η q w - (-1) ^ (n + 1) * η q.swap fun i => ((w i).2, (w i).1) := by
  obtain ⟨D₁, hD₁, hv⟩ := hsym
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hI : IsOpen ((𝓡∂ (n + 1)).interior A.M) := ModelWithCorners.isOpen_interior (n := ∞)
    (by simp)
  have hne : IsOpen {z : A.M × A.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hη₁ : Manifold.IsSmoothFormOn II {z : A.M × A.M | z.1 ≠ z.2} η₁ :=
    fun z hz => hs.contDiffWithinAt z hz
  have hΔ : Manifold.IsSmoothFormOn II {z : A.M × A.M | z.1 ≠ z.2}
      (η₁ - (-1 : ℝ) ^ (n + 1) • transposeForm η₁) :=
    hη₁.sub ((hη₁.pullback hne (fun q _ => FieldTheoryResults.BVBFV.contMDiff_swap q)
      fun q hq h => hq h.symm).smul _)
  have hDs : Manifold.IsSmoothFormOn II
      ((𝓡∂ (n + 1)).interior A.M ×ˢ (𝓡∂ (n + 1)).interior A.M) D₁ := fun z hz => by
    obtain ⟨a, b⟩ := z
    by_cases hab : a = b
    · subst hab
      exact (hD₁ a hz.1).contDiffWithinAt
    · refine (hΔ.congr hne fun q hq => ContinuousAlternatingMap.ext fun w => ?_) _
        (show (a, b) ∈ {z : A.M × A.M | z.1 ≠ z.2} from hab)
      simpa [transposeForm_apply, sub_eq_add_neg] using hv q hq w
  -- the local inverse
  have hl := hf x hx
  set g := hl.localInverse
  have hback : g (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  set V : Set P.M := g.source ∩ g ⁻¹' (U ∩ (𝓡∂ (n + 1)).interior A.M)
  have hV : IsOpen V :=
    hl.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage g.open_source (hU.inter hI)
  have hmem : f x ∈ V := by
    refine ⟨hl.localInverse_mem_source, ?_⟩
    show g (f x) ∈ U ∩ (𝓡∂ (n + 1)).interior A.M
    rw [hback]
    exact ⟨hx, hxi⟩
  have hg : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g y := fun y hy =>
    hl.localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy.1)
  have hfg : ∀ y ∈ V, f (g y) = y := fun y hy => hl.localInverse_right_inv hy.1
  have hd : ∀ y ∈ V, (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (g y)).comp
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g y) = ContinuousLinearMap.id ℝ _ := fun y hy => by
    have h3 := mfderiv_comp y ((hf _ hy.2.1).mdifferentiableAt (by simp))
      ((hg y hy).mdifferentiableAt (by simp))
    rw [(Filter.eventuallyEq_of_mem (g.open_source.mem_nhds hy.1)
      hl.localInverse_eqOn_right : f ∘ g =ᶠ[𝓝 y] id).mfderiv_eq, mfderiv_id] at h3
    exact h3.symm
  -- the forms read through the inverse
  have key : ∀ q : P.M × P.M, q.1 ∈ V → q.2 ∈ V →
      ∀ w : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      η₁ (g q.1, g q.2) (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g q.1 (w i).1,
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g q.2 (w i).2)) = η q w := fun q h1 h2 w => by
    rw [← hpull _ ⟨h1.2.1, h2.2.1⟩]
    refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_prodMap (p := (g q.1, g q.2)) ((hf _ h1.2.1).mdifferentiableAt (by simp))
        ((hf _ h2.2.1).mdifferentiableAt (by simp))]
    have hcast : ∀ y₁ y₂ : P.M × P.M, y₁ = y₂ →
        ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          η y₁ u = η y₂ u := by
      rintro y₁ _ rfl u
      rfl
    refine (hcast _ q (Prod.ext (hfg _ h1) (hfg _ h2)) _).trans
      (congrArg (η q) (funext fun i => ?_))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) => T (w i).1) (hd _ h1))
      (congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) => T (w i).2) (hd _ h2))
  refine ⟨V ×ˢ V, Manifold.pullback II II (Prod.map g g) D₁, hV.prod hV, ⟨hmem, hmem⟩,
    hDs.pullback (hV.prod hV) (fun q hq => (hg _ hq.1).prodMap' (hg _ hq.2))
      (fun q hq => ⟨hq.1.2.2, hq.2.2.2⟩), fun q hq hqd w => ?_⟩
  obtain ⟨a, b⟩ := q
  have hgne : g a ≠ g b := fun h => hqd (by rw [← hfg a hq.1, h, hfg b hq.2])
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap (p := (a, b))
    ((hg _ hq.1).mdifferentiableAt (by simp)) ((hg _ hq.2).mdifferentiableAt (by simp))]
  refine (hv (g a, g b) hgne _).trans ?_
  exact congrArg₂ (fun u v => u - (-1) ^ (n + 1) * v) (key (a, b) hq.1 hq.2 w)
    (key (b, a) hq.2 hq.1 fun i => ((w i).2, (w i).1))

section Charge

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta E R : P.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {V U : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ δ' : ℝ} {χ ψ : P.M × P.M → ℝ}
  {Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}

open SeamRegularisation

/-- **The charge of a joined propagator is symmetric up to smooth forms**, for the data of
`IsSeamGeometry.exists_joinedRest`, if the propagators of the pieces are. -/
theorem isSymmetricUpToSmooth_chargePart (hg₁ : IsSymmetricUpToSmooth g₁.propagator)
    (hg₂ : IsSymmetricUpToSmooth g₂.propagator) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (h : IsRegularisation A es t ν G.seam V B p δ δ' χ ψ eta U R Ψ C T)
    (hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x)
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam →
      R x = E x - chargePart A χ ψ eta x + absolutePullback t (imageHeightForm A es ν χ) x)
    (hseam : ∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0) :
    IsSymmetricUpToSmooth (chargePart A χ ψ eta) := by
  set II := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))
  have hZ := h.collar.isClosed_range
  refine isSymmetricUpToSmooth_of_local fun x hx => ?_
  by_cases hxs : x ∈ range G.seam
  · obtain ⟨s, rfl⟩ := hxs
    obtain ⟨O, hOs, hO, hxO⟩ := eventually_nhds_iff.1 (hseam s)
    refine ⟨O ∩ Prod.swap ⁻¹' O, 0, hO.inter (hO.preimage continuous_swap), ⟨hxO, hxO⟩,
      Manifold.isSmoothFormOn_zero, fun q hq hne w => ?_⟩
    have hmean : ∀ z ∈ O, z.1 ≠ z.2 → chargePart A χ ψ eta z = meanPullback A A.e A.e z :=
      fun z hz hzne => by
        rw [chargePart, if_neg hzne, (hOs z hz).1, (hOs z hz).2, one_smul, zero_smul]
        exact add_zero _
    rw [hmean q hq.1 hne, hmean q.swap hq.2 (Ne.symm hne)]
    have e := DFunLike.congr_fun (congrFun (smul_transposeForm_meanPullback A A.e A.e) q) w
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, transposeForm_apply,
      smul_eq_mul] at e
    rw [e]
    exact (sub_self _).symm
  · -- the joined propagator
    obtain ⟨O, D, hO, hxO, hD, hDv⟩ : ∃ (O : Set (P.M × P.M)) (D : P.PairForm (n + 1)),
        IsOpen O ∧ (x, x) ∈ O ∧ Manifold.IsSmoothFormOn II O D ∧
        ∀ q ∈ O, q.1 ≠ q.2 → ∀ w,
          D q w = eta q w - (-1) ^ (n + 1 + 1) * eta q.swap fun i => ((w i).2, (w i).1) := by
      rcases exists_fold_eq_of_notMem_seam G hxs with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact exists_smoothDefect_of_pullback (f := G.fold ∘ Sum.inl)
          (isClosed_range_seamPointFst G).isOpen_compl
          (fun z hz => isLocalDiffeomorphAt_fold_inl G hz)
          (fun p hp => hJ.pullback_eta_fst hp.1 hp.2) g₁.isPropagator.1 hg₁ hy
          (((isLocalDiffeomorphAt_fold_inl G hy).isInteriorPoint_iff (by simp)).2 hx)
      · exact exists_smoothDefect_of_pullback (f := G.fold ∘ Sum.inr)
          (isClosed_range_seamPointSnd G).isOpen_compl
          (fun z hz => isLocalDiffeomorphAt_fold_inr G hz)
          (fun p hp => hJ.pullback_eta_snd hp.1 hp.2) g₂.isPropagator.1 hg₂ hy
          (((isLocalDiffeomorphAt_fold_inr G hy).isInteriorPoint_iff (by simp)).2 hx)
    -- the charge differs from it by a smooth form
    set Ω : Set (P.M × P.M) := (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ
    have hΩ : IsOpen Ω := hZ.isOpen_compl.prod hZ.isOpen_compl
    set F : P.PairForm (n + 1) := absolutePullback t (imageHeightForm A es ν χ) - R
    have hF : Manifold.IsSmoothFormOn II Ω F :=
      (isSmoothFormOn_absolutePullback h.frame
        (fun y hy h0 => h.collar.mem_range_of_height_eq_zero hy h0) h.cutOff_support
        ((h.frame.isSmoothFormOn_imageHeightForm h.contMDiff_cutOff).2.1.mono subset_union_right)
        fun z hz => by rw [imageHeightForm, image_eq_zero_of_notMem_tsupport hz, zero_smul]).sub
          h.isSeamRegular.isSmoothFormOn
    have hsw : MapsTo Prod.swap Ω Ω := fun q hq => ⟨hq.2, hq.1⟩
    have hcharge : ∀ q ∈ Ω, q.1 ≠ q.2 → chargePart A χ ψ eta q = eta q + F q := fun q hq hne => by
      show _ = eta q + (absolutePullback t (imageHeightForm A es ν χ) q - R q)
      rw [hR q (Or.inl hne), hE q hq]
      abel
    refine ⟨O ∩ Ω, D + (F - (-1 : ℝ) ^ (n + 1 + 1) • transposeForm F), hO.inter hΩ,
      ⟨hxO, hxs, hxs⟩, (hD.mono inter_subset_left).add ((hF.sub ((hF.pullback hΩ
        (fun q _ => FieldTheoryResults.BVBFV.contMDiff_swap q) hsw).smul _)).mono inter_subset_right),
      fun q hq hne w => ?_⟩
    rw [hcharge q hq.2 hne, hcharge q.swap (hsw hq.2) (Ne.symm hne)]
    show D q w + (F q w - (-1 : ℝ) ^ (n + 1 + 1) * transposeForm F q w) =
      eta q w + F q w - (-1) ^ (n + 1 + 1) *
        ((eta q.swap fun i => ((w i).2, (w i).1)) + F q.swap fun i => ((w i).2, (w i).1))
    rw [hDv q hq.1 hne w, transposeForm_apply]
    ring

end Charge

end QuantisationTheory.BVBFV

end
