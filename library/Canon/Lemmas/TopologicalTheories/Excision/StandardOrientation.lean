/-
The orientation of a connection over an almost complex cobordism by two homotopies.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevOperator
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.SingularSigns.SourceHomotopies

/-!
# One orientation over an almost complex cobordism

Let `D_c` be the linearised operator of a connection `c` over an almost complex cobordism.  A
homotopy from `D_c` to a complex linear operator orients its determinant line, once the limits of
`c` are oriented.  The homotopy `FarTopology.Excision.CobordismData.deformed` to the complex linear
part of `D_c` gives the same orientation as the standard homotopy to `∂̄_c + ∂̄_c*`.  So the two
homotopies give an instanton of index zero the same sign.

## Main definition

* `FarTopology.Excision.CobordismData.HasCarriedSign`: the sign of a framing by a homotopy.

## Main results

* `FarTopology.Excision.CobordismData.eventually_exists_isFraming_doubled`: framings of `D_c`.
* `FarTopology.Excision.CobordismData.eventually_exists_hasCarriedSign_iff`: **one orientation.**
* `FarTopology.Excision.CobordismData.isInstantonSign_iff_isStandardSign`: **one sign.**
-/

open scoped Manifold ContDiff Topology
open Filter Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.Excision

/-- Each critical point is one of the term of the perturbation on its own bundle. -/
private theorem TwistedFloerData.exists_ofCritical {X : TwistedLink} [Nonempty X.Y]
    {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (x : a.CriticalPoint) :
    ∃ (S : SliceTerm (a.bundleSlice hA x.1).quaternions) (hS : TwistedFloerData.IsTerm S)
      (B : {B // S.IsCritical B}), S.IsRegular ∧ x = ofCritical (a := a.webData) hS B := by
  obtain ⟨S, hS, -, -, hr, -⟩ := a.exists_isTerm hA x.1
  refine ⟨S, hS, ⟨_, (isCritical_toForm_iff _ _ _ _ hS x.1.isConnection).2 x.2⟩, hr, ?_⟩
  have h1 : x.1.form + ofForm a.metric hA x.1.bundle
      (BifoldSlice.read (N := a.bundleSlice hA x.1) x.1.form) = x.1.form := by
    refine (congrArg (x.1.form + ·) (ofForm_toForm _ _ (GaugeAnalysis.isOneForm_sub x.1.isConnection
      x.1.isConnection))).trans (add_sub_cancel _ _)
  have h2 {F : FrameOneForm a.atlas} (hF : x.1.bundle.IsConnection F) (h : F = x.1.form) :
      x.1 = ⟨x.1.bundle, F, hF, x.1.spin, x.1.isMarking⟩ := by
    subst h
    rfl
  exact Subtype.ext (h2 _ h1)

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄)

/-- The framing `g` has the sign `σ` by the homotopy `A`, for the framings `f₁` and `f₀` of the two
limits of the connection `c`.  Here `A s` is, for a function `s` of the points of the cobordism, the
linearised operator of `c` where `s` is `0` and a complex linear operator where `s` is `1`.  For all
large `T`, when the switch between the two runs from the time `-T` to the time `T`, the framing `g`
of the linearised operator, followed by `f₁` placed early, is carried to a complex framing of the
complex linear operator, followed by `f₀` placed late, with the sign `σ`. -/
def HasCarriedSign
    (A : (W → ℝ) → FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas)
    (c : MarkedConnection E.atlas univ w₄) (ε : ℝ)
    (g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas))
    (f₁ : Border (PairPaths a.atlas) (PairPaths a.atlas))
    (f₀ : Border (PairPaths b.atlas) (PairPaths b.atlas)) (σ : ℤ) : Prop :=
  ∃ f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
    f.IsComplexFraming (A fun _ => 1) E.complexField.oneFormI E.complexField.valueI
        (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas) ∧
      ∀ᶠ T in atTop,
        TransportSign (fun r => A (switch (left := left) (right := right) T r))
          (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas)
          (g.append (E.placeEarly c T f₁)) (f.append (E.placeLate c T f₀)) σ

variable {E} {c : MarkedConnection E.atlas univ w₄}

/-- A framing of the linearised operator gives one of the operator with its 2-forms doubled. -/
private theorem exists_isFraming_doubled
    {D : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas} {ε : ℝ}
    {f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
    (hf : f.IsFraming D (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas)) :
    ∃ g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.m = f.m ∧ g.n = f.n ∧ g.IsFraming (fun u => deformed.doubled (D u)) (E.variations c ε)
        (E.values c ε) (oneFormEvals E.atlas) := by
  let e : (FrameZeroForm E.atlas × FrameTwoForm E.atlas) ≃ₗ[ℝ]
      FrameZeroForm E.atlas × FrameTwoForm E.atlas :=
    (LinearEquiv.refl ℝ (FrameZeroForm E.atlas)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ (FrameTwoForm E.atlas) (2 : ℝ) two_ne_zero)
  have h : (fun u => e.symm (deformed.doubled (D u))) = D :=
    funext fun u => e.symm_apply_apply (D u)
  refine ⟨carryBorder e id f, ?_, ?_, isFraming_carryBorder e.symm
    (fun v hv => scaled_mem_weightedValues hv 2⁻¹) (fun v hv => scaled_mem_weightedValues hv 2)
      (h.symm ▸ hf :)⟩
  · obtain ⟨m, n, ψ, Q, M⟩ := f
    rfl
  · obtain ⟨m, n, ψ, Q, M⟩ := f
    rfl

variable [Nonempty X.Y] [Nonempty X'.Y] {p : a.OrientedPoint} {q : b.OrientedPoint}
  (h : Supplements.IsBetween E.leftEnd E.rightEnd p.connection q.connection c)
  {f₁ : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf₁ : a.Matches f₁ p)
  {f₀ : Border (PairPaths b.atlas) (PairPaths b.atlas)} (hf₀ : b.Matches f₀ q)
include h

/-- The linearised operator, with its 2-forms doubled, has framings. -/
theorem eventually_exists_isFraming_doubled : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.IsFraming (fun u => deformed.doubled (E.linearised p.connection q.connection c u))
        (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas) := by
  obtain ⟨_, _, _, _, _, _, _, _, D, hD⟩ := exists_isSobolevOperator p.point.2 q.point.2 h 0
  refine ((hasIndex_iff_sobolev p.point.2 q.point.2 h hD).2 rfl).mono fun ε hε => ?_
  obtain ⟨-, f, -, hf⟩ := hε
  exact (exists_isFraming_doubled hf).imp fun g hg => hg.2.2

include hf₁ hf₀

attribute [local instance] borel

local instance : BorelSpace W := ⟨rfl⟩

/-- **One orientation over an almost complex cobordism.**  The connection `c` leads from the oriented
critical point `p` to `q`.  For all small weights each framing of its linearised operator `D_c` has
exactly one sign by the homotopy to the complex linear part of `D_c`, and this is `1` or `-1`.  By
the standard homotopy to `∂̄_c + ∂̄_c*` it has the same sign and no other.

Here `f₁` and `f₀` are framings of the operators of `p` and `q` with the end `∂̄ + ∂̄*` that stand for
the same orientations as those of `p` and `q`; there are some by
`FarTopology.Excision.TwistedFloerData.exists_matches`.  The operator `D_c` has framings by
`FarTopology.Excision.CobordismData.eventually_exists_isFraming_doubled`. -/
theorem eventually_exists_hasCarriedSign_iff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.IsFraming (fun u => deformed.doubled (E.linearised p.connection q.connection c u))
        (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas) →
      ∃ s : ℤˣ, ∀ σ : ℤ,
        (E.HasCarriedSign (E.deformed p.connection q.connection c) c ε g p.framing q.framing σ ↔
          σ = s) ∧
        (E.HasCarriedSign (E.standardHomotopy p.connection q.connection c) c ε g f₁ f₀ σ ↔
          σ = s) := by
  obtain ⟨hα, hβ⟩ := id h
  have := (E.bifoldEnds hα hβ).sigmaCompactSpace
  obtain ⟨Q, hQ, B₁, hQr, hB₁⟩ := a.exists_ofCritical E.convex_left p.point
  obtain ⟨Q', hQ', B₀, hQr', hB₀⟩ := b.exists_ofCritical E.convex_right q.point
  let N := E.slices p.connection q.connection
  let S : ∀ e, SliceTerm (N e).quaternions
    | .inl _ => Q
    | .inr _ => Q'
  have hS (e) : (N e).IsTermOf (S e) (E.endGradient p.connection q.connection e) := match e with
    | .inl _ => hQ
    | .inr _ => hQ'
  have hSr (e) : (S e).IsRegular := match e with
    | .inl _ => hQr
    | .inr _ => hQr'
  obtain ⟨m₀⟩ := BifoldEnds.nonempty_model (D := E.bifoldEnds hα hβ) (ho := E.isOriented)
    (hA := E.isConvex) (S := S) c.isConnection one_half_pos
  obtain ⟨P, hP, -, -⟩ := exists_isEquation m₀ (by norm_num) (by norm_num) hS
  let m := m₀.late (r := 1 / 2) (by norm_num)
  have hm : IsEquation m P := ⟨hP.metric_eq, hP.isTermOf.late _ fun e t ht B =>
    E.endTerm_eq_zero (ht.trans_eq (by norm_num)) B, hP.isCylindrical.late _⟩
  obtain ⟨w, hw⟩ := m.exists_isFormOf hasFields
  let Y : ∀ e, {B // (S e).IsCritical B}
    | .inl _ => B₁
    | .inr _ => B₀
  refine (eventually_transportSign_iff_dolbeault (m := m) (B := ⟨_, c.isConnection⟩) (Y := Y)
    (by norm_num) (isClock_time m (by norm_num)) hm hw hSr hB₁ hB₀ hf₁ hf₀ h).mono
      fun ε hε g hg => ?_
  obtain ⟨s, hs, hsσ⟩ := hε g hg
  refine ⟨hs.unit, fun σ => ?_⟩
  rw [HasCarriedSign, HasCarriedSign, standardHomotopy_one]
  exact hsσ σ

/-- **One sign of an instanton.**  A regular connection of index zero between the framed critical
points `p` and `q` has the same signs by the homotopy to the complex linear part of its linearised
operator and by the standard homotopy to `∂̄_c + ∂̄_c*`. -/
theorem isInstantonSign_iff_isStandardSign (h0 : E.HasIndex p.connection q.connection c 0)
    (hreg : E.IsRegular p.connection q.connection c) {σ : ℤ} :
    E.IsInstantonSign c p q σ ↔ E.IsStandardSign p.connection q.connection c f₁ f₀ σ := by
  refine eventually_congr ?_
  filter_upwards [eventually_exists_hasCarriedSign_iff h hf₁ hf₀, h0, hreg] with ε h1 h2 h3
  obtain ⟨⟨⟨U, hU, hD⟩, V, hV⟩, f, hf, hfD⟩ := h3
  obtain ⟨-, f', hf', hfD'⟩ := h2
  have h4 : f.n = 0 := by
    rw [← hU, ← hV] at hfD hfD'
    have h5 := hfD.index_eq hD hfD'
    omega
  obtain ⟨g, hgm, hgn, hg⟩ := exists_isFraming_doubled hfD
  obtain ⟨s, hs⟩ := h1 g hg
  have h5 := (hs σ).1.trans (hs σ).2.symm
  simp only [HasCarriedSign, Border.append_of_level_zero_left ⟨hgm.trans hf, hgn.trans h4⟩,
    standardHomotopy_one] at h5
  exact h5

end CobordismData

end FarTopology.Excision

end
