/-
Elliptisation from Ricci flow with surgery and the decay of widths.
-/
import Canon.Bridge.Proofs.Elliptisation.SweepClass.Existence
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Riemannian.Elliptisation.Extinction.Comparison
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Assembly
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Riemannian.Elliptisation.SurgeryEffect
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.HamiltonIvey.Normalisation
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Surgery.Width.FlowInequality

/-!
# Elliptisation from extinction

The width of a class of nonzero degree decreases along a Ricci flow at a rate that makes it
negative by a time fixed by its first value, and it does not increase at a surgery along the
collapse onto a new component.  So a flow with surgery up to that time has by then no component
left with such a class, and backwards over the surgeries every component with finite fundamental
group is a spherical space form.

The flow with surgery is a hypothesis.

## Main definitions

* `Riemannian.Extinct.HasNarrowClass`: a component with a class of bounded width.

## Main results

* `Riemannian.Extinct.isSphericalSpaceForm_of_canFlowTo`: the induction.
* `Riemannian.Extinct.poincare_and_elliptisation_of_surgery`: elliptisation and the Poincaré
  conjecture from the flow with surgery.
-/

open Bundle Canon Filter Set Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Extinct

open Coord (Space)
open Surgery (ClosedThree)

/-- A part of the manifold carries a class of nonzero degree of width at most `w`. -/
def HasNarrowClass {A : ClosedThree.{0}}
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : A.carrier => TangentSpace (𝓡 3) x))
    (U : Set A.carrier) (w : ℝ) : Prop :=
  ∃ (N : ℕ) (ι : A.carrier → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → A.carrier)
    (χ : EuclideanSpace ℝ (Fin N) → ℝ) (O : Set (EuclideanSpace ℝ (Fin N))),
    Width.IsTube (n := 3) ι r χ O ∧
    ∃ (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι))
      (f₀ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, A.carrier)),
      (∀ x, (f x : EuclideanSpace ℝ (Fin N)) = ι (f₀ x)) ∧
      (∃ y ∈ U, Elliptisation.CarriesClass f₀ y) ∧ Width.classWidth g ι r χ f ≤ w

/-- A class carried at a point is carried everywhere in its component. -/
theorem carriesClass_of_mem_connectedComponent {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} {y y' : X}
    (h : Elliptisation.CarriesClass g y) (hy' : y' ∈ connectedComponent y) :
    Elliptisation.CarriesClass g y' := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨w, hw, fun hn' => hn ?_⟩
  have hz : IsSingularCycle (pushChain g 3 w) :=
    isSingularCycle_succ.2 (by rw [← pushChain_singularBoundary, hw, map_zero])
  exact (isClopen_setOf_isNullAway (m := 2) hz).connectedComponent_subset hn'
    (connectedComponent_eq hy' ▸ mem_connectedComponent)

/-- Along a flow a class below the barrier stays below it. -/
theorem hasNarrowClass_of_flow {A : ClosedThree.{0}}
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : A.carrier => TangentSpace (𝓡 3) x)} {a b : ℝ} (hG : IsRicciFlowOn G (Icc a b))
    (ha : 0 ≤ a) (hR : ∀ x, -3 / (2 * a + 1) ≤ Global.scal (G a) x) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ≥ 0, HasDerivAt φ (φ' t) t ∧
      -4 * Real.pi + 3 / (4 * (t + 1 / 2)) * φ t < φ' t)
    {U : Set A.carrier} (h : HasNarrowClass (G a) U (φ a)) :
    a < b ∧ (∀ x, -3 / (2 * b + 1) ≤ Global.scal (G b) x) ∧ HasNarrowClass (G b) U (φ b) ∧
      0 < φ b := by
  obtain ⟨N, ι, r, χ, O, hT, f, f₀, hf, ⟨y, hy, hcl⟩, hW⟩ := h
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hst⟩ := hG.nontrivial
    rcases hst.lt_or_gt with h | h <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have he : ∀ t : ℝ, -((3 : ℕ) : ℝ) / (2 * (t + 1 / 2)) = -3 / (2 * t + 1) := fun t => by
    rw [Nat.cast_ofNat]; ring_nf
  have hscal : ∀ t ∈ Icc a b, ∀ x, -3 / (2 * t + 1) ≤ Global.scal (G t) x := fun t ht x =>
    he t ▸ hG.neg_div_le_scal (by norm_num) (d := 1 / 2) (by linarith)
      (fun x => (he a).symm ▸ hR x) ht x
  have hnull : ¬ f.Nullhomotopic := fun hn => hcl.not_nullhomotopic <| by
    let ρ : C(range ι, A.carrier) := ⟨fun p => r p,
      hT.contMDiffOn_retraction.continuousOn.comp_continuous continuous_subtype_val fun p => by
        obtain ⟨q, hq⟩ := p.2
        exact hq ▸ (hT.mem q).1⟩
    have : f₀ = ρ.comp f := ContinuousMap.ext fun x => by
      show f₀ x = r (f x)
      rw [hf, hT.left_inv]
    exact this ▸ hn.comp_right ρ
  have hle : Width.classWidth (G b) ι r χ f ≤ φ b :=
    Extinction.le_of_forward_bound (f := fun t => Width.classWidth (G t) ι r χ f) (φ := φ)
      (φ' := φ') (B := fun t w => -4 * Real.pi + 3 / (4 * (t + 1 / 2)) * w)
      (fun t ht ε hε => by
        have h1 := Width.eventually_classWidth_le_add hT hG ⟨ht.1.le, ht.2⟩ f hε
        have h2 : ∀ᶠ s in 𝓝[<] t, Width.classWidth (G t) ι r χ f ≤
            Width.classWidth (G s) ι r χ f + ε :=
          h1.filter_mono (nhdsWithin_le_of_mem (mem_of_superset
            (Icc_mem_nhdsLT_of_mem (show t ∈ Ioc a b from ht)) Subset.rfl))
        exact h2.frequently)
      (fun t ht s hs => Width.slope_classWidth_le hT hG hnull ht
          (hscal t (Ico_subset_Icc_self ht)) (s := s) <| by
        have h0 : 2 * t + 1 ≠ 0 := by linarith [ht.1]
        have hts : -(-3 / (2 * t + 1) / 2) = 3 / (4 * (t + 1 / 2)) := by
          field_simp
          ring
        show -4 * Real.pi - -3 / (2 * t + 1) / 2 * Width.classWidth (G t) ι r χ f < s
        rw [sub_eq_add_neg, ← neg_mul, hts]
        exact hs)
      (fun t ht => (hφ t (ha.trans ht.1)).1) (fun t ht => (hφ t (ha.trans ht.1)).2) hW b
      (right_mem_Icc.2 hab.le)
  exact ⟨hab, hscal b (right_mem_Icc.2 hab.le),
    ⟨N, ι, r, χ, O, hT, f, f₀, hf, ⟨y, hy, hcl⟩, hle⟩,
    (Width.classWidth_pos hT hnull).trans_le hle⟩

/-- **Backwards over the surgeries.** Where a flow with surgery runs up to a time at which the
barrier is not positive, a component with finite fundamental group and a class below the barrier
is a spherical space form. -/
theorem isSphericalSpaceForm_of_canFlowTo {T : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ≥ 0, HasDerivAt φ (φ' t) t ∧
      -4 * Real.pi + 3 / (4 * (t + 1 / 2)) * φ t < φ' t)
    (hT : φ T ≤ 0) {A : ClosedThree.{0}}
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : A.carrier => TangentSpace (𝓡 3) x)}
    {a : ℝ} (h : CanFlowTo T A g a) (ha : 0 ≤ a)
    (hR : ∀ x, -3 / (2 * a + 1) ≤ Global.scal g x) (U : TopologicalSpace.Opens A.carrier)
    (hUc : IsClosed (U : Set A.carrier)) (hU : IsConnected (U : Set A.carrier)) (q : U)
    (hq : Finite (FundamentalGroup U q)) (hn : HasNarrowClass g U (φ a)) :
    IsSphericalSpaceForm 3 U := by
  induction h with
  | horizon G hG =>
    obtain ⟨-, -, -, hpos⟩ := hasNarrowClass_of_flow hG ha hR hφ hn
    exact absurd hpos hT.not_gt
  | @surgery A B a b G gB hG heff next ih =>
    obtain ⟨hab, hRb, ⟨N, ι, r, χ, O, hTube, f, f₀, hf, ⟨y₀, hy₀, hcl⟩, hw⟩, -⟩ :=
      hasNarrowClass_of_flow hG ha hR hφ hn
    have hb : 0 ≤ b := ha.trans hab.le
    refine heff.isSphericalSpaceForm U hUc hU q hq ?_
    rintro V hVc hV ⟨c, y, hy, ⟨hc, hle, huniq, O', hO', hyO', hemb⟩, hyV⟩ p hp
    refine ih hb (heff.le_scal _ (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)) hRb)
      V hVc hV p hp ?_
    have : Nonempty B.carrier := ⟨c y⟩
    obtain ⟨N', ι', O₁, r', hι', hO₁, hr', hmem', hinv'⟩ :=
      Manifold.exists_smooth_retraction (n := 3) (M := B.carrier)
    obtain ⟨χ', hTube'⟩ := Width.exists_ambient_cutoff hO₁ hι' hr' hmem' hinv'
    obtain ⟨f', hf', hw'⟩ := Width.exists_classWidth_map_le hTube hTube' hc hle f
    refine ⟨N', ι', r', χ', O₁, hTube', f', (⟨c, hc.continuous⟩ : C(_, _)).comp f₀, fun x => ?_,
      ⟨c y, hyV, ?_⟩, hw'.trans hw⟩
    · rw [hf', hf, hTube.left_inv]
      rfl
    · exact (carriesClass_of_mem_connectedComponent hcl
        (hU.isPreconnected.subset_connectedComponent hy₀ hy)).comp hO' hyO' hemb huniq

/-- **Elliptisation and the Poincaré conjecture from flow with surgery.**
It is enough that from every normalised metric there are flows with surgery up to all horizons. -/
theorem poincare_and_elliptisation_of_surgery
    (hflow : ∀ (A : ClosedThree.{0}) (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : A.carrier => TangentSpace (𝓡 3) x)),
      HamiltonIvey.IsPinched g 0 → (∀ x, curvatureNorm g x ≤ 1) →
        ∀ T > 0, CanFlowTo T A g 0)
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) (x : M) (hx : Finite (FundamentalGroup M x)) :
    IsSphericalSpaceForm 3 M ∧ (SimplyConnectedSpace M →
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine poincare_and_elliptisation_of_isSphericalSpaceForm ?_
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, oN, Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  have : ConnectedSpace N := Φ.toHomeomorph.symm.surjective.connectedSpace
    Φ.toHomeomorph.symm.continuous
  let A : ClosedThree.{0} := { carrier := N, orientable := ⟨oN⟩ }
  -- a normalised metric
  obtain ⟨g₀⟩ := FloerAnalysis.exists_riemannianMetric (E := Space 3) (M := N)
  obtain ⟨C, hC, hpin⟩ := HamiltonIvey.exists_isPinched_scaleMetric g₀
  set g₁ := scaleMetric g₀ C
  have hpin₁ : HamiltonIvey.IsPinched g₁ 0 := hpin C le_rfl
  obtain ⟨S, hS⟩ := (isCompact_univ (X := N)).exists_bound_of_continuousOn
    (Global.contMDiff_scal (g := g₁)).continuous.continuousOn
  set D := max 1 (12 * S + 6 * Real.exp 4) with hD
  have hD0 : 0 < D := one_pos.trans_le (le_max_left _ _)
  set g := scaleMetric g₀ (C * D)
  have hpinned : HamiltonIvey.IsPinched g 0 := hpin _ (le_mul_of_one_le_right hC.le (le_max_left _ _))
  have hnorm : ∀ y, curvatureNorm g y ≤ 1 := fun y => by
    rw [curvatureNorm_scaleMetric (mul_pos hC hD0), mul_inv_rev, mul_assoc,
      ← curvatureNorm_scaleMetric hC, inv_mul_le_iff₀ hD0, mul_one]
    refine ((hpin₁.curvatureNorm_le le_rfl y).trans ?_).trans (le_max_right _ _)
    rw [add_zero, div_one]
    have := hS y trivial
    rw [Real.norm_eq_abs] at this
    linarith
  -- a class of nonzero degree and its width
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hfin : Finite (FundamentalGroup N (Φ.toHomeomorph.symm x)) :=
    Finite.of_surjective _
      (FundamentalGroup.map_homeomorph_bijective Φ.toHomeomorph.symm x).2
  obtain ⟨f₀, hcl⟩ := Elliptisation.exists_carriesClass (M := N) ⟨oN⟩ hfin y₀
  have : Nonempty N := ⟨y₀⟩
  obtain ⟨k, ι, O, r, hι, hO, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 3) (M := N)
  obtain ⟨χ, hTube⟩ := Width.exists_ambient_cutoff hO hι hr hmem hinv
  let f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι) :=
    ⟨fun p => ⟨ι (f₀ p), _, rfl⟩, (hι.continuous.comp f₀.continuous).subtype_mk _⟩
  obtain ⟨T, hT0, φ, φ', h0, hneg, hφ⟩ :=
    Extinction.exists_barrier (show (0 : ℝ) < 1 / 2 by norm_num) (Width.classWidth g ι r χ f)
  have hwpos : 0 < Width.classWidth g ι r χ f :=
    Width.classWidth_pos hTube fun hn => hcl.not_nullhomotopic <| by
      let ρ : C(range ι, N) := ⟨fun p => r p,
        hr.continuousOn.comp_continuous continuous_subtype_val fun p => by
          obtain ⟨q, hq⟩ := p.2
          exact hq ▸ hmem q⟩
      have : f₀ = ρ.comp f := ContinuousMap.ext fun p => (hinv _).symm
      exact this ▸ hn.comp_right ρ
  have hT : 0 < T := hT0.lt_of_ne fun h => by
    rw [← h] at hneg
    linarith
  let U : TopologicalSpace.Opens N := ⊤
  let d := (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U).diffeomorphOfBijective
    ⟨Subtype.val_injective, fun p => ⟨⟨p, trivial⟩, rfl⟩⟩
  have hUfin : Finite (FundamentalGroup U (d.toHomeomorph.symm (Φ.toHomeomorph.symm x))) :=
    Finite.of_surjective _
      (FundamentalGroup.map_homeomorph_bijective d.toHomeomorph.symm _).2
  have hUc : IsConnected (U : Set N) := by simpa [U] using isConnected_univ
  exact ((isSphericalSpaceForm_of_canFlowTo hφ hneg.le (hflow A g hpinned hnorm T hT) le_rfl
    (fun y => by simpa using (hpinned y).1) U (by simp [U]) hUc
    _ hUfin ⟨k, ι, r, χ, O, hTube, f, f₀, fun _ => rfl, ⟨y₀, trivial, hcl⟩, h0⟩).of_diffeomorph
      d).of_diffeomorph Φ

end Riemannian.Extinct

end
