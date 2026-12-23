/-
The linearised operator of an instanton over a cobordism between Sobolev completions.
-/
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolev
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LateModel
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismIndex

/-!
# Instantons over cobordisms and Sobolev completions

The index of an instanton over a cobordism with data of singular instanton homology is read off in
Sobolev spaces with one small exponential weight on both ends.  Its limits are non-degenerate, so
the weight does not matter: for each `k` the linearised operator with gauge fixing extends to a
Fredholm operator from the one-forms of class `L²_(k + 1)` to the pairs of a function and a
self-dual two-form of class `L²_k`, without a weight.  This operator has the same index, and it is
onto exactly if the instanton is regular.

## Main definition

* `FarTopology.Excision.CobordismData.IsNormSet`: the sets in the charts over which norms are taken.

## Main results

* `FarTopology.Excision.CobordismData.hasIndex_iff_sobolev`: **the index.**
* `FarTopology.Excision.CobordismData.isRegular_iff_onto_sobolev`: **regular instantons.**
* `FarTopology.Excision.CobordismData.exists_isSobolevOperator`: the operator exists.
* `FarTopology.Excision.CobordismData.isFredholm_of_isSobolevOperator`: it is Fredholm.
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

universe u v

noncomputable section

namespace InstantonWeb

variable {B H W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {g : BifoldMetric A} {P : BifoldBundle A}
  {𝒮 : A.Index → Set (Coord 4) → Prop} {w : W → ℝ} {k : ℕ}
  {S S' : FrameOneForm A → FrameZeroForm A × FrameTwoForm A → Prop} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sign of the first summand of an equation does not matter. -/
private theorem IsSobolevOperator.neg_fst {D : E →L[ℝ] F} (hD : IsSobolevOperator k g P 𝒮 w S D)
    (h : ∀ u ∈ oneForms P ⊓ compactForms A _,
      ∀ y ∈ selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _),
        S' u y → S u (-y.1, y.2)) : IsSobolevOperator k g P 𝒮 w S' D := by
  obtain ⟨J, J', hJ, ⟨h1, h2⟩, h3⟩ := hD
  let f : FrameZeroForm A × FrameTwoForm A →ₗ[ℝ] FrameZeroForm A × FrameTwoForm A :=
    (-LinearMap.id).prodMap LinearMap.id
  have hf (y : FrameZeroForm A × FrameTwoForm A)
      (hy : y ∈ selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _)) :
      f y ∈ selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _) :=
    ⟨⟨isZeroForm_neg hy.1.1, hy.1.2⟩, show -y.1 ∈ compactForms A _ from neg_mem hy.2.1, hy.2.2⟩
  let σ : End3 × (Fin 4 → Fin 4 → End3) ≃ₗᵢ[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
    ⟨(LinearEquiv.neg ℝ).prodCongr (.refl ℝ _), fun x => by simp [Prod.norm_def]⟩
  refine ⟨J, J' ∘ₗ f.restrict hf, hJ, ⟨?_, fun y => ?_⟩, fun u y huy => h3 u ⟨_, hf y y.2⟩
    (h u u.2 y y.2 huy)⟩
  · have h4 : Function.Surjective (f.restrict hf) := fun y =>
      ⟨⟨f y, hf y y.2⟩, Subtype.ext (Prod.ext (neg_neg y.1.1) rfl)⟩
    rw [LinearMap.coe_comp, DenseRange, h4.range_comp]
    exact h1
  · refine (h2 fun n => f.restrict hf (y n)).trans (forall₃_congr fun i C _ => forall₂_congr
      fun j _ => iff_of_eq (congrArg (Tendsto · atTop (𝓝 0)) (funext fun n => ?_)))
    refine eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
    rw [← σ.norm_iteratedFDeriv_comp_left _ z j]
    refine congrArg (fun f => ‖iteratedFDeriv ℝ j f z‖) (funext fun z => ?_)
    exact Prod.ext (by simp [σ, f]) rfl

end InstantonWeb

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄)

/-- The sets in the charts over which the norms of class `L²_k` are taken: compact sets, and half
cylinders over compact sets in the charts of the two ends. -/
inductive IsNormSet : E.atlas.Index → Set (Coord 4) → Prop
  | compact {i C} : IsCompact C → C ⊆ E.atlas.domain i → IsNormSet i C
  | left {i C} : IsCompact C → C ⊆ a.atlas.domain i →
      IsNormSet (E.leftEnd.index i) {z | z 0 ≤ -2 ∧ spacePart z ∈ C}
  | right {i C} : IsCompact C → C ⊆ b.atlas.domain i →
      IsNormSet (E.rightEnd.index i) {z | 2 ≤ z 0 ∧ spacePart z ∈ C}

variable {E} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}

/-- The sets in the charts of the cobordism with its ends. -/
private theorem isNormSet_iff (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) {i : E.atlas.Index} {C : Set (Coord 4)} :
    (E.bifoldEnds hα hβ).IsNormSet 1 i C ↔ E.IsNormSet i C := by
  have h1 (K : Set (Coord 3)) : {z : Coord 4 | (1 : ℝ) + 1 ≤ -1 * z 0 ∧ spacePart z ∈ K} =
      {z | z 0 ≤ -2 ∧ spacePart z ∈ K} := Set.ext fun z => and_congr_left' (by
    constructor <;> intro h <;> linarith)
  have h2 (K : Set (Coord 3)) : {z : Coord 4 | (1 : ℝ) + 1 ≤ 1 * z 0 ∧ spacePart z ∈ K} =
      {z | 2 ≤ z 0 ∧ spacePart z ∈ K} := Set.ext fun z => and_congr_left' (by
    constructor <;> intro h <;> linarith)
  constructor
  · rintro (⟨hC, hCi⟩ | ⟨e | e, j, K, hK, hKj, rfl, rfl⟩)
    · exact .compact hC hCi
    · exact (congrArg (E.IsNormSet _) (h1 K)).mpr (.left hK hKj)
    · exact (congrArg (E.IsNormSet _) (h2 K)).mpr (.right hK hKj)
  · rintro (⟨hC, hCi⟩ | ⟨hC, hCi⟩ | ⟨hC, hCi⟩)
    exacts [.inl ⟨hC, hCi⟩, .inr ⟨.inl 0, _, _, hC, hCi, rfl, h1 _⟩,
      .inr ⟨.inr 0, _, _, hC, hCi, rfl, h2 _⟩]

/-- A slice term has a derivative on the connections. -/
private theorem exists_isDerivOf (N : BifoldSlice) (S : SliceTerm N.quaternions) :
    ∃ v, N.IsDerivOf S v := by
  refine ⟨fun C b => ofForm N.metric N.convex_domain N.bundle (S.deriv
    (toForm N.metric N.convex_domain (C - N.form)) (toForm N.metric N.convex_domain b)),
    fun C b hC hb => ?_⟩
  have h1 := S.isConnection_deriv (isConnection_toForm N.metric N.isOriented N.convex_domain
    N.isConnection (GaugeAnalysis.isOneForm_sub hC N.isConnection))
      (isConnection_toForm N.metric N.isOriented N.convex_domain N.isConnection hb)
  exact ⟨isOneForm_ofForm N.metric N.isOriented N.convex_domain N.isConnection h1.1,
    (toForm_ofForm N.metric N.convex_domain N.bundle h1.2).symm⟩

section Operator

attribute [local instance] borel

local instance (X : TwistedLink) : BorelSpace X.Y := ⟨rfl⟩

local instance : BorelSpace W := ⟨rfl⟩

variable (hα₁ : α.form ∈ criticalForms a.metric a.perturbation α.spin)
  (hβ₁ : β.form ∈ criticalForms b.metric b.perturbation β.spin)
  (hc : Supplements.IsBetween E.leftEnd E.rightEnd α β c)
include hα₁ hβ₁ hc

/-- The operators over the orbifold of the cobordism. -/
private theorem exists_operator :
    (∀ u ∈ oneForms c.bundle ⊓ compactForms E.atlas _,
      E.linearised α β c u ∈ selfDualPairs E.metric c.bundle ⊓
        (compactForms E.atlas _).prod (compactForms E.atlas _)) ∧
    ∀ k, ∃ (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : CompleteSpace V') (L : V →L[ℝ] V'),
      IsSobolevOperator k E.metric c.bundle E.IsNormSet 1 (fun u y => E.linearised α β c u = y) L ∧
        L.IsFredholm ∧ (∀ d, E.HasIndex α β c d ↔ L.toLinearMap.index = d) ∧
          (E.IsRegular α β c ↔ Function.Surjective L) := by
  obtain ⟨hα, hβ⟩ := hc
  have := (E.bifoldEnds hα hβ).sigmaCompactSpace
  obtain ⟨Q, hQ, -, -, hQr, -⟩ := TwistedFloerData.exists_isTerm a E.convex_left α
  obtain ⟨Q', hQ', -, -, hQr', -⟩ := TwistedFloerData.exists_isTerm b E.convex_right β
  obtain ⟨R, -, hR⟩ := exists_isSmoothTerm a.metric a.bifold.isOriented E.convex_left
    E.leftTerm.auxiliary α.spin α.isConnection
  obtain ⟨R', -, hR'⟩ := exists_isSmoothTerm b.metric b.bifold.isOriented E.convex_right
    E.rightTerm.auxiliary β.spin β.isConnection
  let N := E.slices α β
  let S : ∀ e, SliceTerm (N e).quaternions
    | .inl _ => Q
    | .inr _ => Q'
  let S' : ∀ e, SliceTerm (N e).quaternions
    | .inl _ => R
    | .inr _ => R'
  let v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas
    | .inl _ => E.leftTerm.auxiliary.gradient a.metric α.spin
    | .inr _ => E.rightTerm.auxiliary.gradient b.metric β.spin
  let χ : Fin 1 ⊕ Fin 1 → ℝ → ℝ
    | .inl _ => fun t => E.leftTerm.cutoff (-t - 2)
    | .inr _ => fun t => E.rightTerm.cutoff (t - 2)
  let ψ : Fin 1 ⊕ Fin 1 → ℝ → ℝ
    | .inl _ => fun t => E.leftTerm.bump (-t - 2)
    | .inr _ => fun t => E.rightTerm.bump (t - 2)
  have hS (e) : (N e).IsTermOf (S e) (E.endGradient α β e) := match e with
    | .inl _ => hQ
    | .inr _ => hQ'
  have hS' (e) : (N e).IsTermOf (S' e) (v' e) := match e with
    | .inl _ => hR
    | .inr _ => hR'
  choose v₁ hv₁ using fun e => exists_isDerivOf (N e) (S e)
  choose v₁' hv₁' using fun e => exists_isDerivOf (N e) (S' e)
  obtain ⟨m₀⟩ := BifoldEnds.nonempty_model (D := E.bifoldEnds hα hβ) (ho := E.isOriented)
    (hA := E.isConvex) (S := S) c.isConnection one_half_pos
  obtain ⟨P, hP₀, -⟩ := exists_isEquation m₀ (by norm_num) (by norm_num) hS
  have hP := hP₀.metric_eq
  have h0 (e) (t : ℝ) (ht : Sum.elim (fun _ => -1) (fun _ => 1) e * t ≤ 1 + (1 / 2 + 1 / 2)) :
      χ e t = 0 ∧ ψ e t = 0 := by
    rcases e with e | e
    · obtain ⟨δ, hδ, h⟩ := E.leftTerm.cutoff_near
      have h1 : -t - 2 ≤ 0 := by linarith [show -1 * t ≤ 1 + (1 / 2 + 1 / 2) from ht]
      exact ⟨h _ (h1.trans hδ.le), E.leftTerm.bump_near _ h1⟩
    · obtain ⟨δ, hδ, h⟩ := E.rightTerm.cutoff_near
      have h1 : t - 2 ≤ 0 := by linarith [show 1 * t ≤ 1 + (1 / 2 + 1 / 2) from ht]
      exact ⟨h _ (h1.trans hδ.le), E.rightTerm.bump_near _ h1⟩
  have h1 (e) (t : ℝ) (ht : 1 + (1 / 2 + 1 / 2) + 1 ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * t) :
      χ e t = 1 ∧ ψ e t = 0 := by
    rcases e with e | e
    · exact E.leftTerm.far _ (by linarith [show 1 + (1 / 2 + 1 / 2) + 1 ≤ -1 * t from ht])
    · exact E.rightTerm.far _ (by linarith [show 1 + (1 / 2 + 1 / 2) + 1 ≤ 1 * t from ht])
  have hE : E.endTerm α β = fun e t C => χ e t • E.endGradient α β e C + ψ e t • v' e C :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  let m := m₀.late (r := 1 / 2) (by norm_num)
  have hm : m.IsTermOf (P.term ()) (E.endTerm α β) :=
    hP₀.isTermOf.late _ fun e t ht B => E.endTerm_eq_zero (ht.trans_eq (by norm_num)) B
  have h3 : IsEquation m P := ⟨hP, hm, hP₀.isCylindrical.late _⟩
  have h4 : (E.bifoldEnds hα hβ).TendsTo c.form (E.endForm α β α.form β.form) 1 :=
    (E.isAsymptotic_withForm_iff hα hβ ⟨_, c.isConnection⟩ ⟨_, α.isConnection⟩
      ⟨_, β.isConnection⟩).1 ⟨hα, hβ⟩
  have h5 (e) : (S e).IsRegular := match e with
    | .inl _ => hQr
    | .inr _ => hQr'
  have h6 (e) : (S e).IsCritical (toForm (N e).metric (N e).convex_domain
      (E.endForm α β α.form β.form e - (N e).form)) := match e with
    | .inl _ => (isCritical_toForm_iff _ _ _ _ hQ α.isConnection).2 hα₁
    | .inr _ => (isCritical_toForm_iff _ _ _ _ hQ' β.isConnection).2 hβ₁
  have h7 (e) : (N e).bundle.IsConnection (E.endForm α β α.form β.form e) := match e with
    | .inl _ => α.isConnection
    | .inr _ => β.isConnection
  have hχ (e) : ContDiff ℝ ∞ (χ e) := match e with
    | .inl _ => E.leftTerm.contDiff.1.comp (contDiff_id.neg.sub contDiff_const)
    | .inr _ => E.rightTerm.contDiff.1.comp (contDiff_id.sub contDiff_const)
  have hψ (e) : ContDiff ℝ ∞ (ψ e) := match e with
    | .inl _ => E.leftTerm.contDiff.2.comp (contDiff_id.neg.sub contDiff_const)
    | .inr _ => E.rightTerm.contDiff.2.comp (contDiff_id.sub contDiff_const)
  obtain ⟨T, -, hT, -⟩ := P.exists_perturbation ()
  have hm' := hm
  rw [← hT] at hm'
  rw [hE] at hm
  have h8 := m.isDerivOf_deriv (by norm_num) hS hS' hχ hψ (hE ▸ hm') h0 hv₁ hv₁'
  have h9 (v v' : SelfDualPair E.metric c.bundle)
      (h : ∀ x, m.readValue v.1 x = m.readValue v'.1 x) : v.1 = v'.1 := by
    have h (i z) : (v.1.1 i z, v.1.2 i z) = (v'.1.1 i z, v'.1.2 i z) := by
      by_cases hz : z ∈ E.atlas.domain i
      · obtain ⟨L, _, hL⟩ := (m.isReadAt_readValue hz).exists_apply
        exact (hL v).1.trans ((congrArg L (h _)).trans (hL v').1.symm)
      · exact Prod.ext ((v.2.1.2.1 i z hz).trans (v'.2.1.2.1 i z hz).symm)
          ((v.2.2.1.2.1 i z hz).trans (v'.2.2.1.2.1 i z hz).symm)
    exact Prod.ext (funext₂ fun i z => congrArg Prod.fst (h i z))
      (funext₂ fun i z => congrArg Prod.snd (h i z))
  have h10 (u) (hu : c.bundle.IsOneForm u) (y) (hy : y ∈ selfDualPairs E.metric c.bundle) :
      (E.bifoldEnds hα hβ).SolvesLinearized (fun e t C b => χ e t • v₁ e C b + ψ e t • v₁' e C b)
        c.form u y ↔ E.linearised α β c u = (-y.1, y.2) := by
    obtain ⟨h11, h12⟩ := operator_mem (m := m) (by norm_num) hm' c.isConnection hu
    have h13 := readValue_operator (m := m) (by norm_num) hm' c.isConnection hu
    rw [show E.linearised α β c u = linearised.operator E.metric c.form (E.perturb α β c) u from
      if_pos hu]
    refine (m.solvesLinearized_iff (by norm_num) h8 (fun e t C b ht => ?_) (fun e t C b hC hb => ?_)
      c.isConnection hu hy.1 hy.2.1 hy.2.2).trans ⟨fun h => ?_, fun h x => ?_⟩
    · obtain ⟨h14, h15⟩ := h0 e t ht
      funext i x μ
      show χ e t • v₁ e C b i x μ + ψ e t • v₁' e C b i x μ = 0
      rw [h14, h15, FlatModel.zero_smul_end, FlatModel.zero_smul_end, add_zero]
    · exact GaugeAnalysis.isOneForm_add (GaugeAnalysis.isOneForm_smul _ (hv₁ e C b hC hb).1)
        (GaugeAnalysis.isOneForm_smul _ (hv₁' e C b hC hb).1)
    · have h14 := h9 ⟨(-_, _), isZeroForm_neg h11, h12⟩ ⟨y, hy⟩ fun x => (h13 x).trans (h x)
      exact Prod.ext ((neg_neg _).symm.trans (congrArg (-·.1) h14)) (congrArg (·.2) h14)
    · rw [h, neg_neg] at h13
      exact (h13 x).symm
  obtain ⟨h11, r, hr₀, h12⟩ := m.exists_isSobolevOperator (by norm_num) hS hS' hv₁ hv₁' hχ hψ h0 h1
    hP hm h5 c.isConnection h7 h6 one_pos h4
  refine ⟨fun u hu => ?_, fun k => ?_⟩
  · obtain ⟨y, hy, h13⟩ := h11 u hu
    rw [(h10 u hu.1 y hy.1).1 h13]
    exact ⟨⟨isZeroForm_neg hy.1.1, hy.1.2⟩, neg_mem hy.2.1, hy.2.2⟩
  · obtain ⟨V, V', _, _, _, _, _, _, L, h13, hF, hi, hs⟩ := h12 (fun _ => 0)
      ⟨hr₀.le, ⟨1, one_pos, fun _ _ => rfl⟩, fun e => ⟨fun _ => 0, contDiff_const, fun t => by
        simp [hr₀.le], fun n => ⟨0, fun t => by simp⟩, fun _ _ _ => rfl⟩⟩ k
    obtain ⟨⟨L', hL', -, -, h14⟩, -⟩ := m.exists_isLinearization (by norm_num) hS hS' hv₁ hv₁' hχ hψ
      h0 h1 hP hm h5 c.isConnection h7 h6 one_pos h4
    refine ⟨V, V', _, _, ‹_›, _, _, ‹_›, L, ?_, hF, fun d => ?_, ?_⟩
    · rw [show (E.bifoldEnds hα hβ).IsNormSet 1 = E.IsNormSet from
        funext₂ fun i C => propext (isNormSet_iff hα hβ),
        show (fun _ : W => Real.exp 0) = 1 from funext fun _ => Real.exp_zero] at h13
      exact h13.neg_fst fun u hu y hy h => (h10 u hu.1 (-y.1, y.2) ⟨isZeroForm_neg hy.1.1,
        hy.1.2⟩).2 (h.trans (Prod.ext (neg_neg y.1).symm rfl))
    · rw [← hi d]
      exact (hasIndex_withForm_iff (m := m) (α₁ := ⟨_, α.isConnection⟩) (β₁ := ⟨_, β.isConnection⟩)
        (B := ⟨_, c.isConnection⟩) (by norm_num) h3 h5 h6 h4).trans
          (m.hasIndex_iff (by norm_num) hS hS' hv₁ hv₁' hχ hψ h0 h1 hP hm h5 c.isConnection h7 h6
            one_pos h4).symm
    · exact (isRegular_withForm_iff (m := m) (α₁ := ⟨_, α.isConnection⟩)
        (β₁ := ⟨_, β.isConnection⟩) (B := ⟨_, c.isConnection⟩) (by norm_num) h3 h5 h6 h4 hL').trans
          (h14.symm.trans hs)

/-- **The linearised operator** extends to an operator from the one-forms of class `L²_(k + 1)` to
the right sides of class `L²_k`. -/
theorem exists_isSobolevOperator (k : ℕ) :
    ∃ (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : CompleteSpace V') (D : V →L[ℝ] V'),
      IsSobolevOperator k E.metric c.bundle E.IsNormSet 1
        (fun u y => E.linearised α β c u = y) D := by
  obtain ⟨V, V', i₁, i₂, i₃, i₄, i₅, i₆, L, hL, -⟩ := (exists_operator hα₁ hβ₁ hc).2 k
  exact ⟨V, V', i₁, i₂, i₃, i₄, i₅, i₆, L, hL⟩

variable {V : Type u} {V' : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] {k : ℕ} {D : V →L[ℝ] V'}
  (hD : IsSobolevOperator k E.metric c.bundle E.IsNormSet 1 (fun u y => E.linearised α β c u = y) D)
include hD

/-- The properties of the operator. -/
private theorem isFredholm_and : D.IsFredholm ∧
    (∀ d, E.HasIndex α β c d ↔ D.toLinearMap.index = d) ∧
      (E.IsRegular α β c ↔ Function.Surjective D) := by
  obtain ⟨h1, h2⟩ := exists_operator hα₁ hβ₁ hc
  obtain ⟨_, _, _, _, _, _, _, _, L, hL, h4, h5, h6⟩ := h2 k
  obtain ⟨e, f, rfl⟩ := hD.exists_equiv hL fun u hu => ⟨_, h1 u hu, rfl⟩
  obtain ⟨h7, h8⟩ := FloerAnalysis.isFredholm_equiv_comp h4 e f
  exact ⟨h7, fun d => h8 ▸ h5 d, h6.trans ((EquivLike.comp_surjective _ f).trans
    (EquivLike.surjective_comp e _)).symm⟩

/-- The operator is Fredholm. -/
theorem isFredholm_of_isSobolevOperator : D.IsFredholm :=
  (isFredholm_and hα₁ hβ₁ hc hD).1

/-- **The index of an instanton** is that of the operator between the Sobolev completions. -/
theorem hasIndex_iff_sobolev {d : ℤ} : E.HasIndex α β c d ↔ D.toLinearMap.index = d :=
  (isFredholm_and hα₁ hβ₁ hc hD).2.1 d

/-- **An instanton is regular** exactly if the operator between the Sobolev completions is onto. -/
theorem isRegular_iff_onto_sobolev : E.IsRegular α β c ↔ Function.Surjective D :=
  (isFredholm_and hα₁ hβ₁ hc hD).2.2

end Operator

end FarTopology.Excision.CobordismData
