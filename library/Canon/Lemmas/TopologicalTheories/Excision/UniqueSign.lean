/-
Instantons of index zero over a cobordism have exactly one sign.
-/
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Excision.FramedPoints
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExistsDivision
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LateModel
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerSymmetries
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismIndex
import Canon.Lemmas.FurtherProofs.SingularSigns.InstantonSigns

/-!
# The sign of an instanton over a cobordism

A regular instanton of index zero over a cobordism between framed critical points has one sign, `1`
or `-1`: neither the complex framing of the complex linear operator nor the stretch of the homotopy
nor the small weight matters.

## Main result

* `FarTopology.Excision.CobordismData.exists_isInstantonSign_iff`: **there is exactly one sign.**
-/

open scoped Manifold ContDiff Quaternion
open Filter Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision

section Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Family F Unit}

/-- The sign of a regular solution is `1` or `-1`. -/
private theorem isUnit_sgn {S : Set (M → FormSpace)} (o : P.Signs S) {z : Unit × (M → FormSpace)}
    (hz : z.2 ∈ S) (hA : F.theory.IsField z.2) (hr : (P.problem fun _ _ => ()).IsRegular z) :
    IsUnit (o.sgn z ((P.problem fun _ _ => ()).linearization z)) := by
  obtain ⟨L, hL, hi⟩ := hr
  have h1 : o.sgn z L =
      o.signOf (⟨z, hz⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S}) L := dif_pos hz
  rw [hL.linearization_eq, h1]
  exact Int.isUnit_iff.2 (o.sign_eq_one_or ((corner_bordered L).trans
    (hL.fieldOperator_eq hA).symm) (isInvertible_bordered hi))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [T2Space M] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Signs which belong to a two-form exist. -/
private theorem exists_isOrientedBy {D : ∀ k, (N k).NormalSigns} {w : F.TwoForm} {r : κ → ℕ}
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w) (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hP : P.IsCylindrical W) :
    ∃ o : ∀ x, P.Signs (W.withLimits x), W.IsOrientedBy D r w o := by
  obtain ⟨σ, h⟩ := hw.exists_areFormSigns hN hr
  have h1 := h.areLabelSigns.areGaugeSigns hN hw.hasComplexSigns
  refine ⟨P.signs W h1 hP.continuous_metricAt fun _ _ A hA => hP.operator_mem_labelClass A.2 hA,
    σ, h, fun l G hG B A hA hB p q R hR hi => ?_⟩
  obtain rfl : hP.metricAt l = G := (MetricFrame.Metric.mk.injEq ..).mpr hG
  exact ((P.isGivenBy_signs W h1 hP.continuous_metricAt
    (fun _ _ A hA => hP.operator_mem_labelClass A.2 hA) univ B).sign_eq
      (y := ⟨⟨(l, A), mem_univ l, hB⟩, hA⟩) hR hi).symm

end Orbifold

/-- The bundle of a critical point is a disjoint union of slices with its gauge transformations. -/
private theorem TwistedFloerData.exists_division_univ {X : TwistedLink} [Nonempty X.Y]
    {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (x : a.CriticalPoint) :
    ∃ (S : SliceTerm (a.bundleSlice hA x.1).quaternions) (hS : TwistedFloerData.IsTerm S) (ι : Type)
      (_ : BifoldSlice.Division a.field S univ ι) (B : {B // S.IsCritical B}),
        S.IsRegular ∧ x = ofCritical (a := a.webData) hS B ∧
          B.1 = BifoldSlice.read (N := a.bundleSlice hA x.1) x.1.form := by
  obtain ⟨S, hS, hs, hl, hr, h⟩ := a.exists_isTerm hA x.1
  let B : {B // S.IsCritical B} := ⟨_, (isCritical_toForm_iff _ _ _ _ hS x.1.isConnection).2 x.2⟩
  have hc : Nonempty ((a.bundleSlice hA x.1).datum S).CriticalClass := ⟨⟦B⟧⟩
  obtain ⟨D⟩ := BifoldSlice.exists_division a.field (O := univ) (isSlight_compl_regular a.atlas)
    (SliceDatum.areLocalParts_inclusion (N := (a.bundleSlice hA x.1).datum S) hl)
    (SliceDatum.isSmoothTerm_component hs) (SliceDatum.isRegular_component hl hr) (h hc)
    fun k => SliceDatum.isSymmetryGroup_innerOver fun {U b} hU hmem => by
      obtain ⟨-, v, hv⟩ := hmem
      have h1 : hU.IsInner := by
        refine ⟨v, ⟨MetricBundle.isSmooth_iff.2 fun x => (hv x trivial).1,
          fun x => (hv x trivial).2.1⟩, fun x q => ?_⟩
        · have h2 : v x ≠ 0 := norm_ne_zero_iff.1 ((hv x trivial).2.1.trans_ne one_ne_zero)
          rw [LinearIsometryEquiv.symm_apply_eq, (hv x trivial).2.2]
          simp [mul_assoc, h2]
      exact ⟨h1.keeps _, fun _ _ => h1⟩
  refine ⟨S, hS, _, D, B, hr, ?_⟩
  have h1 : x.1.form + ofForm a.metric hA x.1.bundle B.1 = x.1.form := by
    refine (congrArg (x.1.form + ·) (ofForm_toForm _ _ (GaugeAnalysis.isOneForm_sub x.1.isConnection
      x.1.isConnection))).trans (add_sub_cancel _ _)
  have h2 {F : FrameOneForm a.atlas} (hF : x.1.bundle.IsConnection F) (h : F = x.1.form) :
      x.1 = ⟨x.1.bundle, F, hF, x.1.spin, x.1.isMarking⟩ := by
    subst h
    rfl
  exact ⟨Subtype.ext (h2 _ h1), rfl⟩

namespace CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {c : MarkedConnection E.atlas univ w₄} {p : a.OrientedPoint} {q : b.OrientedPoint}

local instance (X : TwistedLink) : BorelSpace X.Y := ⟨rfl⟩

local instance : BorelSpace W := ⟨rfl⟩

/-- **The sign of an instanton exists and is unique.** A regular instanton of index zero over a
cobordism, between framed critical points, has exactly one sign, and it is `1` or `-1`. -/
theorem exists_isInstantonSign_iff (h : E.IsInstanton p.connection q.connection c)
    (h0 : E.HasIndex p.connection q.connection c 0)
    (hreg : E.IsRegular p.connection q.connection c) :
    ∃ σ : ℤˣ, ∀ τ : ℤ, E.IsInstantonSign c p q τ ↔ τ = σ := by
  have hα : E.leftEnd.IsAsymptotic c p.connection (Iic (-2)) := h.1
  have hβ : E.rightEnd.IsAsymptotic c q.connection (Ici 2) := h.2.1
  have := (E.bifoldEnds hα hβ).sigmaCompactSpace
  obtain ⟨Q, hQ, ι, D₁, B₁, hQr, hB₁, hY₁⟩ := a.exists_division_univ E.convex_left p.point
  obtain ⟨Q', hQ', ι', D₀, B₀, hQr', hB₀, hY₀⟩ := b.exists_division_univ E.convex_right q.point
  obtain ⟨s₁, hs₁, hp⟩ := TwistedFloerData.exists_isUnit_isFramed D₁ hB₁
  obtain ⟨s₀, hs₀, hq⟩ := TwistedFloerData.exists_isUnit_isFramed D₀ hB₀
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
  obtain ⟨P, hP, -⟩ := exists_isEquation m₀ (by norm_num) (by norm_num) hS
  let m := m₀.late (r := 1 / 2) (by norm_num)
  have hm : IsEquation m P := ⟨hP.metric_eq, hP.isTermOf.late _ fun e t ht B =>
    E.endTerm_eq_zero (ht.trans_eq (by norm_num)) B, hP.isCylindrical.late _⟩
  obtain ⟨w, hw⟩ := m.exists_isFormOf hasFields
  let D : ∀ e, ((N e).datum (S e)).NormalSigns
    | .inl _ => D₁.signs
    | .inr _ => D₀.signs
  have hwD : m.ends.IsAtEnds (fun e => (D e).unitForm) w := by
    obtain ⟨R, hR⟩ := hw.isAtEnds
    exact ⟨R, Sum.rec (fun i x hx => (hR (.inl i) x hx).trans
      (congrArg (fun v => v.toFun x.2) D₁.unitForm_eq.symm)) fun i x hx =>
        (hR (.inr i) x hx).trans (congrArg (fun v => v.toFun x.2) D₀.unitForm_eq.symm)⟩
  obtain ⟨o, ho⟩ := exists_isOrientedBy (r := fun _ => 0) hwD hSr (fun j k hjk _ => by
    rcases j with j | j <;> rcases k with k | k
    · exact congrArg _ (Subsingleton.elim j k)
    · exact absurd hjk (by norm_num)
    · exact absurd hjk (by norm_num)
    · exact congrArg _ (Subsingleton.elim j k)) hm.isCylindrical
  have hc (e) : (S e).IsCritical ((N e).read (E.endForm p.connection q.connection
      p.connection.form q.connection.form e)) := match e with
    | .inl _ => (isCritical_toForm_iff _ _ _ _ hQ p.connection.isConnection).2 p.point.2
    | .inr _ => (isCritical_toForm_iff _ _ _ _ hQ' q.connection.isConnection).2 q.point.2
  have hT : (E.bifoldEnds hα hβ).TendsTo c.form (E.endForm p.connection q.connection
      p.connection.form q.connection.form) 1 :=
    (E.isAsymptotic_withForm_iff hα hβ ⟨_, c.isConnection⟩ ⟨_, p.connection.isConnection⟩
      ⟨_, q.connection.isConnection⟩).1 ⟨hα, hβ⟩
  have hreg' : (P.problem fun _ _ => ()).IsRegular ((), m.read (c.form - m.form)) := by
    obtain ⟨L, hL, hF, hi⟩ := (hasIndex_withForm_iff (m := m)
      (α₁ := ⟨_, p.connection.isConnection⟩) (β₁ := ⟨_, q.connection.isConnection⟩)
      (B := ⟨_, c.isConnection⟩) (by norm_num) hm hSr hc hT).1 h0
    have h1 := (isRegular_withForm_iff (m := m)
      (α₁ := ⟨_, p.connection.isConnection⟩) (β₁ := ⟨_, q.connection.isConnection⟩)
      (B := ⟨_, c.isConnection⟩) (by norm_num) hm hSr hc hT hL).1 hreg
    have h2 : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) h1, Nat.cast_eq_zero,
      Submodule.finrank_eq_zero] at hi
    exact ⟨L, hL, .ofBijective L hi (LinearMap.range_eq_top.2 h1), rfl⟩
  let Y : ∀ e, {B // (S e).IsCritical B}
    | .inl _ => B₁
    | .inr _ => B₀
  have key (τ : ℤ) := isInstantonSign_withForm_iff (m := m) (B := ⟨_, c.isConnection⟩) (Y := Y)
    (by norm_num) hm hw ho rfl rfl hSr hp hq h hreg' (τ := τ)
  obtain ⟨hb, hx⟩ := m.read_mem_withLimits (X := Y) c.isConnection
    (Sum.rec (fun _ => p.connection.isConnection) fun _ => q.connection.isConnection)
    (Sum.rec (fun _ => hY₁) fun _ => hY₀) one_pos hT
  have hu := isUnit_sgn (o fun e => ⟦Y e⟧) (z := ((), m.read (c.form - m.form))) hx
    ⟨m.isConnection_read (GaugeAnalysis.isOneForm_sub c.isConnection m.isConnection), hb⟩ hreg'
  exact ⟨((hs₁.mul hu).mul hs₀).unit, key⟩

end CobordismData

end FarTopology.Excision

end
