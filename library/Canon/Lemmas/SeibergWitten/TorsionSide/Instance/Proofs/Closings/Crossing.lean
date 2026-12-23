/-
The crossings of closed braids with their meridional closings.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidCrossing
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistMeridional

/-!
# The crossings of closed braids

At a box of a link, and so at every crossing of a braid, the record of the crossing of three
closures, decorated by centres and closed along the meridians, is a crossing as the closed braids
ask: its band is matched with the pair of pants times the circle, so its centred value is
`± (T - T⁻¹)`, and the meridional closings of the two sides differ by a twist, so have one sign
when parities obey excision.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.exists_closedCrossing_of_box`: a crossing at a box.
* `SeibergWitten.TorsionSide.BraidClosure.exists_closures_crossings`: the crossings of all braids.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure

attribute [local instance] TorusSystem.addCommGroupH Manifold.fact_finrank_euclideanSpace_succ

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- A class on a piece matched with the pair of pants times the circle is `± 1` on the fibre. -/
def IsBandClass (B : TorusManifold) (c : B.H →+ ℤ) : Prop :=
  ∃ F : EndMatching B Pants.piece, (∃ R, F.IsLinear R) ∧
    IsUnit (c (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))))

/-- Such a class is admissible. -/
theorem IsBandClass.isAdmissible {B : TorusManifold} {c : B.H →+ ℤ} (h : IsBandClass B c) :
    B.IsAdmissible c := by
  obtain ⟨F, -, hF⟩ := h
  have hψ : (c.comp F.homologyEquiv.symm.toAddMonoidHom).comp (TorusManifold.mapH F.map) = c :=
    AddMonoidHom.ext fun x => congrArg c (F.homologyEquiv.symm_apply_apply x)
  rw [← hψ, F.isAdmissible_comp_iff]
  exact Pants.isAdmissible_of_fibre_ne_zero hF.ne_zero

/-- The centred value of a band. -/
private theorem exists_band_value
    {J : Valuation (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign))}
    (hinv : ∀ E M, IsEndMatchingInvariant J
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign) E M)
    (b₁ : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base
      Pants.piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong ⟨Pants.piece, b₁⟩ Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Pants.fibreClass b₁.1 + 2 * e = -1) {B : TorusManifold}
    (b : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base B)
    {c : B.H →+ ℤ} (h : IsBandClass B c) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong ⟨B, b⟩ c =
        ⇑(single e' (ε' : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      c b.1 + 2 * e' = -1 := by
  obtain ⟨F, hF, hu⟩ := h
  obtain ⟨e', ε', hv, hc⟩ := Pants.exists_band_of_endMatching F hF (hinv _ _) (hinv _ _) b₁ hbase
    hcentre (fun _ => rfl) b c hu.ne_zero
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [h1] at hv hc
  · refine ⟨e', ε', hv, ?_⟩
    change c b.1 + _ = _ at hc
    linarith
  · refine ⟨e' - 1, -ε', hv.trans ?_, ?_⟩
    · congr 2
      rw [mul_sub, mul_sub, single_mul_single, single_mul_single, mul_one, mul_one, mul_one,
        mul_one, sub_add_cancel, Units.val_neg, AddMonoidAlgebra.single_neg,
        AddMonoidAlgebra.single_neg, ← sub_eq_add_neg e' 1]
      abel
    · change c b.1 + _ = _ at hc
      linarith

section Crossing

variable
    (hcentre : ∀ E : TorusManifold, ConnectedSpace E.carrier → ∃ m : E.H, E.IsCentre m)
    (hK : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).IsComplete)
    {J : Valuation (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign))}
    (hinv : ∀ E M, IsEndMatchingInvariant J
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign) E M)
    (b₁ : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base
      Pants.piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong ⟨Pants.piece, b₁⟩ Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hbcentre : Pants.fibreClass b₁.1 + 2 * e = -1)
    (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
      ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
      (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
      ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
      (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
      (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
        mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
      Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')

include hK hinv hbase hbcentre hexc

/-- **A crossing of closures at a box with meridional closings.**  `hexc` is excision of
parities. -/
theorem exists_closedCrossing_of_box {m m₀ : ℕ} {L L₁ : Link (𝓡 3) R3 m}
    {L₀ : Link (𝓡 3) R3 m₀} {a b : Fin m} {Φ : ℝ × ℂ → R3} (hbox : IsBox L a b Φ)
    (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L j t)) (hsm : IsSmoothing L Φ L₀)
    {x x' x₀ : Σ n, BraidGroup n} (hcl : IsClosure (padStrand x).2 L)
    (hcl' : IsClosure (padStrand x').2 L₁) (hcl₀ : IsClosure (padStrand x₀).2 L₀) :
    ∃ (d : BraidClosure x) (d' : BraidClosure x') (d₀ : BraidClosure x₀),
      Nonempty (ClosedCrossing (Comparison.closingSigns glueSign)
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)
        J (piece := (meridionalDecoration glueSign hcentre).piece) meridianClass
        (meridionalDecoration glueSign hcentre).closing ⟨_, d⟩ ⟨_, d'⟩ ⟨_, d₀⟩) := by
  have : PathConnectedSpace S3 :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast Nat.one_lt_ofNat) _ zero_le_one)
  obtain ⟨fr⟩ := InstantonFloer.Closed.nonempty_orientedFrame o3
  obtain ⟨d, d', d₀, C, k, w, hk, hold, hnew, hsmooth, hq, hcore, hband, hclosing, hsign⟩ :=
    exists_crossing_of_box IsBandClass (fun _ _ h => h.isAdmissible)
      (fun {m L a b Φ} hbox LS T {q ε} _ hε hT hF κ₀ κ₁ hκ₀ hκ₁ hf₀ hf₁ => by
        obtain ⟨hφ, hinj, hd, hφ0⟩ := thinDisc_spec hε q
        exact hF.meridional_sign_eq hbox.toSphere fr.isFrame hφ hinj hd hφ0 hT
          hexc hκ₀ hκ₁ hf₀ hf₁)
      (fun hbox _ hsm _ _ _ _ _ _ _ _ _ _ _ τ s₁ s₂ hLS hc hinj hloc hor hGC hformula =>
        exists_crossingGluing hbox hsm τ s₁ s₂ hLS hc hinj hloc hor hGC hformula)
      hbox hL₁ hsm hcl hcl' hcl₀
  refine ⟨d, d', d₀, ⟨?_⟩⟩
  let C' := (meridionalDecoration glueSign hcentre).crossing hK C
  have hval := exists_band_value hinv b₁ hbase hbcentre C'.band.base
    (c := C'.summedCls.comp C'.gluing.gluing.inclH₂) hband
  exact
    { C' with
      k := k
      k_ne_zero := hk
      core_old := hold
      core_new := hnew
      core_smooth := hsmooth
      b := hval.choose
      ε := hval.choose_spec.choose
      band_value := hval.choose_spec.choose_spec.1
      band_centre := hval.choose_spec.choose_spec.2
      u := w
      q_eq := hq
      closingSummed := hclosing.some
      coreSign_twisted := hcore
      isTwist := hsign _ _ _ _ }

/-- A crossing at a crossing of a braid, with meridional closings. -/
theorem exists_closedCrossing {n : ℕ} (α γ : BraidGroup n) (i : Fin (n - 1)) :
    ∃ (d : BraidClosure ⟨n, α * σ i * γ⟩) (d' : BraidClosure ⟨n, α * (σ i)⁻¹ * γ⟩)
      (d₀ : BraidClosure ⟨n, α * γ⟩),
      Nonempty (ClosedCrossing (Comparison.closingSigns glueSign)
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)
        J (piece := (meridionalDecoration glueSign hcentre).piece) meridianClass
        (meridionalDecoration glueSign hcentre).closing ⟨_, d⟩ ⟨_, d'⟩ ⟨_, d₀⟩) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  obtain ⟨m, L, a, b, Φ, hbox, hcl, hcl', -, m₀, L₀, hcl₀, hsm⟩ :=
    exists_isBox_crossing_smoothing i α γ
  obtain ⟨L₁, hL₁⟩ := hbox.exists_twistedLink
  exact exists_closedCrossing_of_box hcentre hK hinv b₁ hbase hbcentre hexc hbox hL₁ hsm
    (x := ⟨n + 1, α * σ i * γ⟩) (x' := ⟨n + 1, α * (σ i)⁻¹ * γ⟩) (x₀ := ⟨n + 1, α * γ⟩)
    hcl (hcl' L₁ hL₁) hcl₀

/-- **The crossings of all braids with meridional closings.** -/
theorem exists_closures_crossings :
    ∃ closures : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
        BraidClosure ⟨n, α * σ i * γ⟩ × BraidClosure ⟨n, α * (σ i)⁻¹ * γ⟩ ×
          BraidClosure ⟨n, α * γ⟩,
      Nonempty (∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
        ClosedCrossing (Comparison.closingSigns glueSign)
          (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)
          J (piece := (meridionalDecoration glueSign hcentre).piece) meridianClass
          (meridionalDecoration glueSign hcentre).closing
          ⟨_, (closures n α γ i).1⟩ ⟨_, (closures n α γ i).2.1⟩ ⟨_, (closures n α γ i).2.2⟩) := by
  choose d d' d₀ C using fun n (α γ : BraidGroup n) i =>
    exists_closedCrossing hcentre hK hinv b₁ hbase hbcentre hexc α γ i
  exact ⟨fun n α γ i => (d n α γ i, d' n α γ i, d₀ n α γ i), ⟨fun n α γ i => (C n α γ i).some⟩⟩

end Crossing

end SeibergWitten.TorsionSide.BraidClosure

end
