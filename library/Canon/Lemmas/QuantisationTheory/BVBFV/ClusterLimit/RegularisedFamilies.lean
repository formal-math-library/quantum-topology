/-
Seam families of regularised propagators and of their differences.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ImageFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.JoinedFamilies

/-!
# Regularised propagators at a seam

A regularised propagator is the singular summand less the regularised image of the same cut-off, up
to forms that have seam families for all ends.  Near the seam diagonal the singular summand is the
mean charge.  So the propagator has seam families.

For two such propagators the cut-offs agree near the seam diagonal.  So the difference has a seam
family for all ends, in coordinates where both propagators have one.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsRegularisedFamily`: regularised propagators.
* `QuantisationTheory.BVBFV.ClusterLimit.HaveCommonFamilies`: two propagators and their difference have
  seam families in the same coordinates.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsRegularisedFamily.hasSeamFamily`
* `QuantisationTheory.BVBFV.ClusterLimit.IsRegularisedFamily.haveCommonFamilies`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation QuantisationTheory.BVBFV.CrossPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)}

/-- Coordinates at a seam are coordinates for each larger neighbourhood. -/
def SeamCentring.enlarge {seam W W' : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
    {s : Set (ConfigurationVector (n + 1) k m)} (K : SeamCentring P seam W t c e s) (h : W ⊆ W') :
    SeamCentring P seam W' t c e s :=
  { K with
    seam_patch := fun p hp y hy =>
      ⟨(K.seam_patch p hp y hy).1, h (K.seam_patch p hp y hy).2.1, (K.seam_patch p hp y hy).2.2⟩ }

/-- **Common seam families**: near every configuration two families of forms on pairs have seam
families in the same coordinates, and their difference has one that sees no pair. -/
def HaveCommonFamilies (seam W : Set P.M) (t : P.M → ℝ) (es : P.M → Coord N) (ν : Coord N)
    (f g : ℝ → P.PairForm (n + 1)) : Prop :=
  ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N) u₀,
    (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
    (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
    ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
    s ∈ 𝓝[{u | ∀ v, u.1 v ∈ Set.range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
    ∀ v₀ p p', p ≠ p' → K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f)
        (seamEnds v₀ (SeamFactor.pair p p' (n + 1) f : SeamFactor P k m)) ∧
      K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) g)
        (seamEnds v₀ (SeamFactor.pair p p' (n + 1) g : SeamFactor P k m)) ∧
      K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) fun h => f h - g h) (v₀, v₀)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S]

/-- **Regularised propagators at a seam**: for small widths the singular summand less the regularised
image of the same cut-off, up to forms that have seam families for all ends. -/
def IsRegularisedFamily (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (es : P.M → Coord N)
    (t : P.M → ℝ) (ν : Coord N) (seam : S → P.M) (p : P.M → S) (V : Set P.M)
    (f : ℝ → P.PairForm (n + 1)) : Prop :=
  ∃ (χ ψ : P.M × P.M → ℝ) (η : P.PairForm (n + 1)) (g : ℝ → P.PairForm (n + 1)),
    ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ V ×ˢ V ∧
    (∀ x ∈ range seam, ∀ᶠ y in 𝓝 (x, x), χ y = 1 ∧ ψ y = 0) ∧
    (∀ y ∈ tsupport χ, y.1 ∈ range seam → y.2 ∈ range seam → y.1 ≠ y.2 →
      A.proj y.2 (es y.1 - es y.2) ≠ 0 ∧ A.proj y.1 (es y.2 - es y.1) ≠ 0) ∧
    IsSmoothOnTwoPoints P (fun y => χ y • meanPullback A A.e A.e y + ψ y • η y) ∧
    (∀ᶠ h in 𝓝[>] 0, f h = chargePart A χ ψ η - imagePart A es t ν χ h + g h) ∧
    ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N) (s : Set (ConfigurationVector (n + 1) k m))
      (K : SeamCentring P (range seam) V t c e s), IsCompact s → IsCollarCentring K p →
      ∀ q q', q ≠ q' → ∀ ends, K.HasSeamFamily es ν (SeamFactor.pair q q' (n + 1) g) ends

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ} {ν : Coord N}
  {seam : S → P.M} {p : P.M → S} {V W : Set P.M} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {q q' : Fin k ⊕ Fin m} {f g : ℝ → P.PairForm (n + 1)}

/-- **Regularised propagators have seam families** in all coordinates straight for the collar. -/
theorem IsRegularisedFamily.hasSeamFamily (hf : IsRegularisedFamily A es t ν seam p V f)
    (hV : IsSeamHeight P (range seam) V t) (hfr : IsSeamFrame A es t ν V)
    (heV : ∀ x ∈ V, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
    (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v) (K : SeamCentring P (range seam) V t c e s)
    (hs : IsCompact s) (hK : IsCollarCentring K p) (v₀ : Fin k) (hne : q ≠ q') :
    K.HasSeamFamily es ν (SeamFactor.pair q q' (n + 1) f)
      (seamEnds v₀ (SeamFactor.pair q q' (n + 1) f : SeamFactor P k m)) := by
  obtain ⟨χ, ψ, η, g, hχ, hsupp, ho, hn, hη, hf, hg⟩ := hf
  have hcharge := K.hasSeamFamily_cutOffCharge hV hfr heV hs₀ hgr hs hη (fun x hx => by
    filter_upwards [ho x hx] with y h
    rw [h.1, h.2, one_smul, zero_smul, add_zero]) hne
    (f := fun _ => chargePart A χ ψ η) (Eventually.of_forall fun _ _ => rfl) v₀
  have himage := K.hasSeamFamily_imagePart hV hfr heV hs₀ hgr hs hχ hsupp
    (fun x hx => (ho x hx).mono fun _ h => h.1) hn hne (f := fun h => imagePart A es t ν χ h)
    (Eventually.of_forall fun _ => rfl) v₀
  rw [seamEnds_pair v₀ q q' _ f] at hcharge himage
  refine SeamCentring.hasSeamFamily_pair_congr (SeamCentring.hasSeamFamily_pair_add
    (SeamCentring.hasSeamFamily_pair_add hcharge
      (SeamCentring.hasSeamFamily_pair_smul (-1 : ℝ) himage))
    (hg k m c e s K hs hK q q' hne _)) ?_
  filter_upwards [hf] with h hh
  rw [hh]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, neg_one_smul]
  abel

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] in
/-- **The difference of the singular summands has seam families for all ends**, if the cut-offs agree
near the seam diagonal. -/
theorem hasSeamFamily_chargePart_sub {χ ψ χ' ψ' : P.M × P.M → ℝ} {η η' : P.PairForm (n + 1)}
    (K : SeamCentring P (range seam) W t c e s) (hW : IsSeamHeight P (range seam) W t)
    (hs : IsCompact s) (ho : ∀ x ∈ range seam, ∀ᶠ y in 𝓝 (x, x), χ y = 1 ∧ ψ y = 0)
    (ho' : ∀ x ∈ range seam, ∀ᶠ y in 𝓝 (x, x), χ' y = 1 ∧ ψ' y = 0)
    (hη : IsSmoothOnTwoPoints P (fun y => χ y • meanPullback A A.e A.e y + ψ y • η y))
    (hη' : IsSmoothOnTwoPoints P (fun y => χ' y • meanPullback A A.e A.e y + ψ' y • η' y))
    (hne : q ≠ q') (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair q q' (n + 1) fun _ =>
      chargePart A χ ψ η - chargePart A χ' ψ' η') ends := by
  classical
  set F : P.PairForm (n + 1) := fun y => χ y • meanPullback A A.e A.e y + ψ y • η y
  set F' : P.PairForm (n + 1) := fun y => χ' y • meanPullback A A.e A.e y + ψ' y • η' y
  set σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    fun x => if x.1.1 = x.1.2 then 0 else
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (F - F') x
  refine K.hasSeamFamily_offDiagonal hW hs (η₀ := F - F') (hη.sub hη') (σ := σ)
    (fun x h => if_neg h) (fun x h => if_pos h) hne (Eventually.of_forall fun _ y => ?_) ends
    fun z hz a b ha hb hab => ?_
  · simp only [Pi.sub_apply, chargePart]
    split_ifs
    exacts [sub_self _, rfl]
  · subst ha hb
    refine SeamCentring.hasFlatParts_pairReading_of_eq_zero hW hs hz _ _ ?_
    rw [SeamCentring.pointAt_eq_of_mem_collapsedPairs hab]
    filter_upwards [ho _ (SeamCentring.pointAt_mem_seam hW hz hab),
      ho' _ (SeamCentring.pointAt_mem_seam hW hz hab)] with y h h' τ
    have h0 : (F - F') y = 0 := by
      simp only [F, F', Pi.sub_apply, h.1, h.2, h'.1, h'.2, zero_smul, sub_self]
    simp only [σ]
    split_ifs
    · rfl
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply, h0]
      rfl

/-- **Regularised propagators at one seam have common seam families.** -/
theorem IsRegularisedFamily.haveCommonFamilies [IsManifold (𝓡 (n + 1)) ∞ S] {V' : Set P.M}
    (hf : IsRegularisedFamily A es t ν seam p V f) (hg : IsRegularisedFamily A es t ν seam p V' g)
    (hV : IsSeamHeight P (range seam) V t) (hV' : IsSeamHeight P (range seam) V' t)
    (hW : IsSeamHeight P (range seam) W t) (hVW : V ⊆ W) (hVW' : V' ⊆ W)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
    (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v)
    (hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ seam)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W) (hes : ∀ x ∈ W, es x = es (seam (p x))) :
    HaveCommonFamilies (range seam) W t es ν f g := by
  intro k m c e u₀ hb he
  have hVV : IsSeamHeight P (range seam) (V ∩ V') t :=
    { hW with
      isOpen := hV.isOpen.inter hV'.isOpen
      subset := subset_inter hV.subset hV'.subset
      isInteriorPoint := fun x hx => hV.isInteriorPoint x hx.1
      eq_zero_iff := fun x hx => hV.eq_zero_iff x hx.1 }
  have hfrV : ∀ {V : Set P.M}, IsSeamHeight P (range seam) V t → V ⊆ W → IsSeamFrame A es t ν V :=
    fun h hVW => { hfr with
      isOpen := h.isOpen
      isInteriorPoint := h.isInteriorPoint
      inner_horizontal := fun x hx => hfr.inner_horizontal x (hVW hx)
      mem_range := fun x hx => hfr.mem_range x (hVW hx) }
  obtain ⟨s, hs, hu, hsn, K, -, hK⟩ := exists_collarCentring hVV
    (hp.mono (inter_subset_left.trans hVW)) (fun x hx v h1 h2 =>
      mfderiv_retraction_height_injective hfr heW hσ hp hes (hW.subset hx) h1 h2)
    (c := c) (e := e) hb he
  set K₁ : SeamCentring P (range seam) V t c e s := K.enlarge inter_subset_left
  set K₂ : SeamCentring P (range seam) V' t c e s := K.enlarge inter_subset_right
  set K' : SeamCentring P (range seam) W t c e s := K.enlarge (inter_subset_left.trans hVW)
  have hK₁ : IsCollarCentring K₁ p := ⟨hK.horizontal_mem, hK.horizontal_patch⟩
  have hK₂ : IsCollarCentring K₂ p := ⟨hK.horizontal_mem, hK.horizontal_patch⟩
  refine ⟨s, hs, hu, hsn, K', fun v₀ q q' hne =>
    ⟨hf.hasSeamFamily hV (hfrV hV hVW) (fun x hx => heW x (hVW hx)) hs₀ hgr K₁ hs hK₁ v₀ hne,
      hg.hasSeamFamily hV' (hfrV hV' hVW') (fun x hx => heW x (hVW' hx)) hs₀ hgr K₂ hs hK₂ v₀ hne,
      ?_⟩⟩
  obtain ⟨χ₁, ψ₁, η₁, g₁, hχ₁, hs₁, ho₁, hn₁, hη₁, hf₁, hg₁⟩ := hf
  obtain ⟨χ₂, ψ₂, η₂, g₂, hχ₂, hs₂, ho₂, hn₂, hη₂, hf₂, hg₂⟩ := hg
  have hsupp : tsupport (χ₁ - χ₂) ⊆ tsupport χ₁ ∪ tsupport χ₂ :=
    closure_minimal (fun y hy => by
      by_contra h
      rw [mem_union, not_or] at h
      exact hy (by rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport h.1,
        image_eq_zero_of_notMem_tsupport h.2, sub_zero]))
      ((isClosed_tsupport χ₁).union (isClosed_tsupport χ₂))
  have himage := K'.hasSeamFamily_imagePart_of_eq_zero (ν := ν) hW hfr hs (hχ₁.sub hχ₂)
    (hsupp.trans (union_subset (hs₁.trans (prod_mono hVW hVW)) (hs₂.trans (prod_mono hVW' hVW'))))
    (fun x hx => by
      filter_upwards [ho₁ x hx, ho₂ x hx] with y h h'
      exact sub_eq_zero.2 (h.1.trans h'.1.symm))
    (fun y hy => (hsupp hy).elim (hn₁ y) (hn₂ y)) hne
    (f := fun h => imagePart A es t ν (χ₁ - χ₂) h) (Eventually.of_forall fun _ => rfl) (v₀, v₀)
  refine SeamCentring.hasSeamFamily_pair_congr (SeamCentring.hasSeamFamily_pair_add
    (SeamCentring.hasSeamFamily_pair_add
      (hasSeamFamily_chargePart_sub K' hW hs ho₁ ho₂ hη₁ hη₂ hne (v₀, v₀))
      (SeamCentring.hasSeamFamily_pair_smul (-1 : ℝ) himage))
    (SeamCentring.hasSeamFamily_pair_add (hg₁ k m c e s K₁ hs hK₁ q q' hne (v₀, v₀))
      (SeamCentring.hasSeamFamily_pair_smul (-1 : ℝ) (hg₂ k m c e s K₂ hs hK₂ q q' hne (v₀, v₀)))))
    ?_
  filter_upwards [hf₁, hf₂] with h h₁ h₂
  rw [h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, neg_one_smul, imagePart, sub_smul]
  abel

end QuantisationTheory.BVBFV.ClusterLimit

end
