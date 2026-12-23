/-
The singularity of the joined propagator of two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedRest
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RegularWidths
import Canon.Lemmas.StatementNotions.BVBFV.SquashedRepresentatives
import Canon.StatementNotions.AngularForm

/-!
# The singularity of a joined propagator

Off the seam a propagator of the whole that joins those of two pieces has their singularities, and
at the seam that of a given form.  So up to smooth forms it is determined by the propagators of the
pieces up to smooth forms.

## Main definitions

* `StatementNotions.BVBFV.AgreeNear`: forms with the same singularity at a point.
* `StatementNotions.BVBFV.HasJoinedSingularity`: forms with the singularities of two pieces.

## Main results

* `StatementNotions.BVBFV.exists_isSmoothForm_of_agreeNear`: smooth differences are local.
* `StatementNotions.BVBFV.AgreeNear.of_pullback`: along a local diffeomorphism.
* `StatementNotions.BVBFV.HasJoinedSingularity.exists_isSmoothForm`: joined singularities are unique.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV Manifold.BoundaryKernel

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {A B P : PolarisedManifold n} {η η₁ η₂ η' : P.PairForm n} {x : P.M}

/-- Near a point the forms differ by a smooth form off the diagonal. -/
def AgreeNear (x : P.M) (η η₁ : P.PairForm n) : Prop :=
  ∃ (O : Set (P.M × P.M)) (γ : P.PairForm n), IsOpen O ∧ (x, x) ∈ O ∧
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O γ ∧
    ∀ q ∈ O, q.1 ≠ q.2 → η q = η₁ q + γ q

theorem AgreeNear.symm (h : AgreeNear x η η₁) : AgreeNear x η₁ η := by
  obtain ⟨O, γ, hO, hx, hγ, he⟩ := h
  refine ⟨O, (-1 : ℝ) • γ, hO, hx, hγ.smul _, fun q hq hne => ?_⟩
  rw [he q hq hne, Pi.smul_apply, neg_one_smul]
  abel

theorem AgreeNear.trans (h : AgreeNear x η η₁) (h' : AgreeNear x η₁ η₂) : AgreeNear x η η₂ := by
  obtain ⟨O, γ, hO, hx, hγ, he⟩ := h
  obtain ⟨O', γ', hO', hx', hγ', he'⟩ := h'
  refine ⟨O ∩ O', γ' + γ, hO.inter hO', ⟨hx, hx'⟩,
    (hγ'.mono inter_subset_right).add (hγ.mono inter_subset_left), fun q hq hne => ?_⟩
  rw [he q hq.1 hne, he' q hq.2 hne, Pi.add_apply, add_assoc]

/-- **Forms that agree near every point differ by one smooth form** off the diagonal. -/
theorem exists_isSmoothForm_of_agreeNear (hη : IsSmoothOnTwoPoints P η)
    (hη₁ : IsSmoothOnTwoPoints P η₁) (h : ∀ x, AgreeNear x η η₁) :
    ∃ γ : P.PairForm n, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = η₁ q + γ q := by
  classical
  choose O γ hO hxO hγ he using h
  refine ⟨fun q => if q.1 = q.2 then γ q.1 q else η q - η₁ q,
    Manifold.IsSmoothFormOn.isSmoothForm fun q _ => ?_, fun q hq => ?_⟩
  · by_cases hq : q.1 = q.2
    · obtain ⟨x, y⟩ := q
      obtain rfl : x = y := hq
      refine ((hγ x).congr (hO x) fun q hq => ?_) _ (hxO x)
      obtain ⟨a, b⟩ := q
      split_ifs with hab
      · obtain rfl : a = b := hab
        exact FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hO a).inter (hO x))
          ((hγ a).mono inter_subset_left) ((hγ x).mono inter_subset_right)
          (fun z hz hne => add_left_cancel ((he a z hz.1 hne).symm.trans (he x z hz.2 hne)))
          ⟨hxO a, hq⟩
      · rw [he x _ hq hab, add_sub_cancel_left]
    · refine (Manifold.IsSmoothFormOn.congr (η := η - η₁)
        (isOpen_ne_fun continuous_fst continuous_snd)
        (Manifold.IsSmoothFormOn.sub (fun z hz => hη.contDiffWithinAt z hz)
          fun z hz => hη₁.contDiffWithinAt z hz) fun z hz => ?_) q hq
      exact if_neg hz
  · exact (add_sub_cancel _ _).symm.trans (congrArg (η₁ q + ·) (if_neg hq).symm)

/-- Forms that agree near the image of a point have pull-backs that agree near it. -/
theorem AgreeNear.pullback {f : A.M → P.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hinj : Injective f) {x : A.M} (h : AgreeNear (f x) η η') :
    AgreeNear x (pairPullback f f η) (pairPullback f f η') := by
  obtain ⟨O, γ, hO, hx, hγ, he⟩ := h
  have hff := hf.prodMap hf
  refine ⟨Prod.map f f ⁻¹' O, pairPullback f f γ, hO.preimage hff.continuous, hx,
    hγ.pullback (hO.preimage hff.continuous) (fun q _ => hff q) fun q hq => hq, fun q hq hne => ?_⟩
  rw [← Pi.add_apply, pairPullback, pairPullback, pairPullback, ← Manifold.pullback_add]
  exact pullback_congr_apply (he _ hq fun h => hne (hinj h))

/-- **Agreement passes along a local diffeomorphism.** -/
theorem AgreeNear.of_pullback {f : A.M → P.M} {U : Set A.M} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f x) {x : A.M} (hx : x ∈ U)
    (h : AgreeNear x (pairPullback f f η) (pairPullback f f η')) : AgreeNear (f x) η η' := by
  obtain ⟨O, γ, hO, hxO, hγ, he⟩ := h
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hl := hf x hx
  set g := hl.localInverse
  have hback : g (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  set V : Set P.M := g.source ∩ g ⁻¹' U
  have hV : IsOpen V :=
    hl.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage g.open_source hU
  have hg : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g y := fun y hy =>
    hl.localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy.1)
  have hgg : ∀ q ∈ V ×ˢ V, ContMDiffAt II II ∞ (Prod.map g g) q := fun q hq =>
    (hg _ hq.1).prodMap' (hg _ hq.2)
  have hW : IsOpen (V ×ˢ V ∩ Prod.map g g ⁻¹' O) := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hgg q hq).continuousAt.continuousWithinAt) (hV.prod hV) hO
  -- the forms are read through the inverse
  have key : ∀ ζ : P.PairForm n, ∀ q ∈ V ×ˢ V, Manifold.pullback II II (Prod.map g g)
      (Manifold.pullback II II (Prod.map f f) ζ) q = ζ q := fun ζ q hq => by
    have hid : Prod.map f f ∘ Prod.map g g =ᶠ[𝓝 q] id := by
      filter_upwards [(hV.prod hV).mem_nhds hq] with z hz
      exact Prod.ext (hl.localInverse_right_inv hz.1.1) (hl.localInverse_right_inv hz.2.1)
    rw [← pullback_comp_apply (((hf _ hq.1.2).contMDiffAt.prodMap'
      (hf _ hq.2.2).contMDiffAt).mdifferentiableAt (by simp))
      ((hgg q hq).mdifferentiableAt (by simp)), pullback_congr_of_eventuallyEq hid,
      Manifold.pullback_id]
  refine ⟨_, Manifold.pullback II II (Prod.map g g) γ, hW, ⟨?_, ?_⟩,
    hγ.pullback hW (fun q hq => hgg q hq.1) fun q hq => hq.2, fun q hq hne => ?_⟩
  · have h1 : f x ∈ V := ⟨hl.localInverse_mem_source, by rw [mem_preimage, hback]; exact hx⟩
    exact ⟨h1, h1⟩
  · rw [mem_preimage, Prod.map_apply, hback]
    exact hxO
  · have hgne : g q.1 ≠ g q.2 := fun h => hne (by
      rw [← hl.localInverse_right_inv hq.1.1.1, h, hl.localInverse_right_inv hq.1.2.1])
    rw [← key η q hq.1, ← key η' q hq.1, ← Pi.add_apply, ← Manifold.pullback_add]
    exact pullback_congr_apply (he _ hq.2 hgne)

/-- **The singularity of a joined propagator**: off the seam those of the forms of the two pieces,
and at the seam that of a given form. -/
structure HasJoinedSingularity (G : BoundaryGluing A B P) (θ : P.PairForm n) (η₁ : A.PairForm n)
    (η₂ : B.PairForm n) (η : P.PairForm n) : Prop where
  /-- The singularity at the seam. -/
  seam : ∀ s, AgreeNear (G.seam s) η θ
  /-- The singularity on the first piece. -/
  fst : ∀ x ∉ range (seamPointFst G),
    AgreeNear x (pairPullback (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) η) η₁
  /-- The singularity on the second piece. -/
  snd : ∀ x ∉ range (seamPointSnd G),
    AgreeNear x (pairPullback (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) η) η₂

variable {G : BoundaryGluing A B P} {θ : P.PairForm n} {η₁ η₁' : A.PairForm n}
  {η₂ η₂' : B.PairForm n}

/-- It depends on the forms of the pieces up to smooth forms. -/
theorem HasJoinedSingularity.congr (h : HasJoinedSingularity G θ η₁ η₂ η)
    (h₁ : ∀ x, AgreeNear x η₁ η₁') (h₂ : ∀ x, AgreeNear x η₂ η₂') :
    HasJoinedSingularity G θ η₁' η₂' η :=
  ⟨h.seam, fun x hx => (h.fst x hx).trans (h₁ x), fun x hx => (h.snd x hx).trans (h₂ x)⟩

/-- Forms with the same singularity have it, too. -/
theorem HasJoinedSingularity.of_agreeNear (h : HasJoinedSingularity G θ η₁ η₂ η)
    (hη : ∀ x, AgreeNear x η' η) : HasJoinedSingularity G θ η₁ η₂ η' :=
  ⟨fun s => (hη _).trans (h.seam s),
    fun x hx => ((hη _).pullback G.contMDiff_fold_inl (injective_fold_inl G)).trans (h.fst x hx),
    fun x hx => ((hη _).pullback G.contMDiff_fold_inr (injective_fold_inr G)).trans (h.snd x hx)⟩

/-- **Propagators with joined singularities differ by a smooth form** off the diagonal. -/
theorem HasJoinedSingularity.exists_isSmoothForm (h : HasJoinedSingularity G θ η₁ η₂ η)
    (h' : HasJoinedSingularity G θ η₁ η₂ η') (hη : IsSmoothOnTwoPoints P η)
    (hη' : IsSmoothOnTwoPoints P η') :
    ∃ γ : P.PairForm n, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = η' q + γ q := by
  refine exists_isSmoothForm_of_agreeNear hη hη' fun x => ?_
  by_cases hx : x ∈ range G.seam
  · obtain ⟨s, rfl⟩ := hx
    exact (h.seam s).trans (h'.seam s).symm
  · rcases exists_fold_eq_of_notMem_seam G hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact AgreeNear.of_pullback (f := G.fold ∘ Sum.inl)
        (isClosed_range_seamPointFst G).isOpen_compl
        (fun z hz => isLocalDiffeomorphAt_fold_inl G hz) hy ((h.fst y hy).trans (h'.fst y hy).symm)
    · exact AgreeNear.of_pullback (f := G.fold ∘ Sum.inr)
        (isClosed_range_seamPointSnd G).isOpen_compl
        (fun z hz => isLocalDiffeomorphAt_fold_inr G hz) hy ((h.snd y hy).trans (h'.snd y hy).symm)

/-- Forms that differ by a smooth form agree near every point. -/
theorem agreeNear_of_isSmoothForm {γ : P.PairForm n}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (h : ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = η' q + γ q) (x : P.M) : AgreeNear x η η' :=
  ⟨univ, γ, isOpen_univ, mem_univ _, hγ.isSmoothFormOn _, fun q _ => h q⟩

section Joined

variable {G : BoundaryGluing A B P} {g₁ : GaugeFixing A} {g₂ : GaugeFixing B}
  {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta θ : P.PairForm n} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)

include hJ

/-- On the first piece joined propagators are the given one. -/
theorem agreeNear_pullback_fst {x : A.M} (hx : x ∉ range (seamPointFst G)) :
    AgreeNear x (pairPullback (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) eta) g₁.propagator :=
  have hO := (isClosed_range_seamPointFst G).isOpen_compl
  ⟨_, 0, hO.prod hO, ⟨hx, hx⟩, Manifold.isSmoothFormOn_zero,
    fun _ hq _ => (hJ.pullback_eta_fst hq.1 hq.2).trans (add_zero _).symm⟩

/-- On the second piece joined propagators are the given one. -/
theorem agreeNear_pullback_snd {x : B.M} (hx : x ∉ range (seamPointSnd G)) :
    AgreeNear x (pairPullback (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) eta) g₂.propagator :=
  have hO := (isClosed_range_seamPointSnd G).isOpen_compl
  ⟨_, 0, hO.prod hO, ⟨hx, hx⟩, Manifold.isSmoothFormOn_zero,
    fun _ hq _ => (hJ.pullback_eta_snd hq.1 hq.2).trans (add_zero _).symm⟩

/-- **Joined propagators have the joined singularity** for an empty seam. -/
theorem hasJoinedSingularity_of_isEmpty [IsEmpty G.S] :
    HasJoinedSingularity G θ g₁.propagator g₂.propagator eta :=
  ⟨fun s => isEmptyElim s, fun _ => agreeNear_pullback_fst hJ, fun _ => agreeNear_pullback_snd hJ⟩

end Joined

section Charge

open QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta E R : P.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {V U : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ δ' ε : ℝ} {χ ψ : P.M × P.M → ℝ}
  {Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}

/-- **The regularised propagators have the joined singularity**: at the seam that of the angular
form. -/
theorem hasJoinedSingularity_regularPropagator (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (h : IsRegularisation A es t ν G.seam V B p δ δ' χ ψ eta U R Ψ C T)
    (hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x)
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam →
      R x = E x - chargePart A χ ψ eta x + absolutePullback t (imageHeightForm A es ν χ) x)
    (hseam : ∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0)
    (hε : ε ∈ Ioo 0 (δ' / 32)) :
    HasJoinedSingularity G (meanPullback A A.e A.e) g₁.propagator g₂.propagator
      (regularPropagator A es t ν χ ψ eta V B p R Ψ T (imageDifferential A es ν χ) ε) := by
  refine HasJoinedSingularity.of_agreeNear (η := chargePart A χ ψ eta) ?_
    (agreeNear_of_isSmoothForm (h.isSmoothForm_sub_chargePart hε) fun q _ =>
      (add_sub_cancel _ _).symm)
  set II := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))
  have hZ := h.collar.isClosed_range
  -- off the seam the charge differs from the joined propagator by a smooth form
  have hcharge : ∀ x ∉ range G.seam, AgreeNear x (chargePart A χ ψ eta) eta := fun x hx => by
    refine ⟨(range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, absolutePullback t (imageHeightForm A es ν χ) - R,
      hZ.isOpen_compl.prod hZ.isOpen_compl, ⟨hx, hx⟩, ?_, fun q hq hne => ?_⟩
    · exact (isSmoothFormOn_absolutePullback h.frame
        (fun y hy h0 => h.collar.mem_range_of_height_eq_zero hy h0) h.cutOff_support
        ((h.frame.isSmoothFormOn_imageHeightForm h.contMDiff_cutOff).2.1.mono subset_union_right)
        fun z hz => by rw [imageHeightForm, image_eq_zero_of_notMem_tsupport hz, zero_smul]).sub
          h.isSeamRegular.isSmoothFormOn
    · rw [Pi.sub_apply, hR q (Or.inl hne), hE q hq]
      abel
  refine ⟨fun s => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨O, hOs, hO, hxO⟩ := eventually_nhds_iff.1 (hseam s)
    refine ⟨O, 0, hO, hxO, Manifold.isSmoothFormOn_zero, fun q hq hne => ?_⟩
    rw [chargePart, if_neg hne, (hOs q hq).1, (hOs q hq).2, one_smul, zero_smul]
    rfl
  · exact ((hcharge _ fun h => inl_notMem_preimage_seam G hx h).pullback G.contMDiff_fold_inl
      (injective_fold_inl G)).trans (agreeNear_pullback_fst hJ hx)
  · exact ((hcharge _ fun h => inr_notMem_preimage_seam G hx h).pullback G.contMDiff_fold_inr
      (injective_fold_inr G)).trans (agreeNear_pullback_snd hJ hx)

end Charge

end StatementNotions.BVBFV

end
