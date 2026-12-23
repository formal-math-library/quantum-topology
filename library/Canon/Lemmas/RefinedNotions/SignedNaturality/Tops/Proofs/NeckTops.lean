/-
Integral top generators near a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.ChainLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Tops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SignedExtensions
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts

/-!
# Integral top generators near a long neck

Near a long neck the signed numbers of discs between generators with the same crossing are those of
the triple, up to signs of the generators, and between different crossings they are zero unless the
index of the torus is negative.  So the hat top of the triple with the upper crossing is the hat top
of the model.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasCountsAbove`: the signed numbers near a long neck.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.HasCountsAbove.isHatTop`: the hat top.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

/-- **Hat tops go to hat tops** along bijections of generators that keep the relative degrees and,
up to signs, the numbers of discs. -/
theorem IsHatTop.signedChains {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k}
    {m' : Fin D'.k} {a b : Fin N} {a' b' : Fin N'} (hk : D.k = 1) (hk' : D'.k = 1) (hab : a ≠ b)
    (hab' : a' ≠ b') {ι : D.Generator a b → D'.Generator a' b'}
    (hdeg : ∀ x y d, (D'.pair a' b' hab').HasDegreeDifference (ι x) (ι y) d ↔
      (D.pair a b hab).HasDegreeDifference x y d) (hι : Bijective ι) {σ : SignRule D.Surface D.d}
    {σ' : SignRule D'.Surface D'.d} {P : D.PathOn} {P' : D'.PathOn}
    {ε : torsionGenerators D m a b → ℤˣ} (h : ∃ u : ℤˣ, ∀ x y : torsionGenerators D m a b,
      σ'.discs m' P' (ι x.1) (ι y.1) = u * (ε x * ε y * σ.discs m P x.1 y.1))
    {θ : torsionGenerators D m a b →₀ ℤ} (hθ : σ.IsHatTop m P θ) :
    σ'.IsHatTop m' P' (SignedNaturality.signedChains (fun x => ⟨ι x.1,
      (mem_torsionGenerators_iff_of_degree hk hk' hab hab' hdeg x.1).2 x.2⟩) ε θ) := by
  have := (D'.pair a' b' hab').finite_generator
  have htor := mem_torsionGenerators_iff_of_degree (m := m) (m' := m') hk hk' hab hab' hdeg
  obtain ⟨hspin, M, e, hM, ht⟩ := hθ
  obtain ⟨M, rfl⟩ : ∃ M' : D'.Generator a' b' → ℤ, M' ∘ ι = M :=
    ⟨M ∘ (Equiv.ofBijective ι hι).symm, funext fun x =>
      congrArg M ((Equiv.ofBijective ι hι).symm_apply_apply x)⟩
  exact ⟨hι.2.forall₂.2 fun x y hx hy => (areInOneSpinClass_iff_of_degree hk hk' hab hab' hdeg x
    y).2 (hspin x y ((htor x).1 hx) ((htor y).1 hy)), M, e,
    isTorsionDegree_of_degree hk hk' hab hab' hdeg hι.2 hM, .signedChains
      ⟨fun x y hxy => Subtype.ext (hι.1 (Subtype.mk_eq_mk.1 hxy)), fun x =>
        have ⟨y, hy⟩ := hι.2 x.1
        ⟨⟨y, (htor y).1 (hy ▸ x.2)⟩, Subtype.ext hy⟩⟩ h ht⟩

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}

/-- With the signs `ε p x` of the generators `x` with the crossing `p`, the path `P` of the model
has the signed numbers of discs of `J` between generators with one crossing, up to one sign, and
none between different crossings, unless the index of the torus is negative. -/
structure HasCountsAbove (T : MarkedCircles) (σ : SignRule D.Surface D.d)
    (σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d) (m : Fin D.k) (S : Set (D.Generator i j))
    (ε : AngleTorus → D.Generator i j → ℤˣ) (J : D.PathOn)
    (P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn) : Prop where
  /-- One crossing. -/
  exists_unit {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) :
    ∃ u : ℤˣ, ∀ x ∈ S, ∀ y ∈ S, σ'.discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp) =
        u * (ε p x * ε p y * σ.discs m J x y)
  /-- Different crossings. -/
  eq_zero {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) (hpq : p ≠ q)
    (h : 0 ≤ T.discIndex i j p q) {x y : D.Generator i j} (hx : x ∈ S) (hy : y ∈ S) :
    σ'.discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) = 0

variable {hc hdis} {T : MarkedCircles} {σ : SignRule D.Surface D.d}
  {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
    (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {m : Fin D.k} {b : ℕ → ℕ}
  (hold : T.HasOldDiscs b) (hk : D.k = 1) (hij : i < j) {τ : AngleTorus → ℤ}
  (hτ : T.IsCrossingDegree i j τ) {ε : AngleTorus → D.Generator i j → ℤˣ} {J : D.PathOn}
  {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (H : HasCountsAbove hc hdis T σ σ' m (torsionGenerators D m i j) ε J P) {p : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) {θ : torsionGenerators D m i j →₀ ℤ}
  (hθ : σ.IsHatTop m J θ)
include H hθ

/-- **The hat top near a long neck** when the circles of the torus cross once. -/
theorem HasCountsAbove.isHatTop_of_eq
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p) :
    σ'.IsHatTop m P (signedChains ((areAbove_torsionGenerators hold hk hij hτ).lift hp)
      (fun x => ε p x.1) θ) :=
  hθ.signedChains (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) hk hk hij.ne hij.ne
    (fun x y d => by
      rw [hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hp hp hτ, sub_self, sub_zero])
    (bijective_overGenerator hp hall) ((H.exists_unit hp).imp fun _ hu x y => hu x.1 x.2 y.1 y.2)

/-- **The hat top near a long neck**: that of the triple with the upper one of at most two
crossings. -/
theorem HasCountsAbove.isHatTop [Fact (1 ≤ (3 : ℝ≥0∞))] (hσ : σ'.IsLawful m)
    {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)} {f : Flavour}
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) f
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j))
    (hP : Δ'.IsRegularPath 3 i j hij.ne P)
    (hlow : ∀ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p → τ q = τ p - 1 ∧
      ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p ∨ r = q) :
    σ'.IsHatTop m P (signedChains ((areAbove_torsionGenerators hold hk hij hτ).lift hp)
      (fun x => ε p x.1) θ) := by
  by_cases hex : ∃ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p
  swap
  · push Not at hex
    exact H.isHatTop_of_eq hold hk hij hτ hp hθ hex
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hold hk hij hτ
  have := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).finite_generator
  obtain ⟨hspin, N, e, hN, ht⟩ := hθ
  obtain ⟨N', htor, hN'⟩ := exists_isTorsionDegree_overGenerator (hc := hc) (hdis := hdis) hold hk
    hij hτ hN p
  refine ⟨areInOneSpinClass_overGenerator hold hk hij hτ hspin, N', e, htor, ?_⟩
  have h0 : (fun x => N' (hS.lift hp x).1) = fun x => N x.1 := funext fun x =>
    (hN' x.1 p hp).trans (add_sub_cancel_right _ _)
  obtain ⟨q, hq, hne⟩ := hex
  obtain ⟨hq1, hall⟩ := hlow q hq hne
  have hE : IsSignedExtension (fun x y : torsionGenerators D m i j => σ.discs m J x.1 y.1)
      (fun x y : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j =>
        σ'.discs m P x.1 y.1) (fun x y => σ.discs m J x.1 y.1) (hS.lift hp) (hS.lift hq)
      (fun x => ε p x.1) fun x => ε q x.1 :=
    { bijective := hS.bijective_sumElim hp hq hne.symm hall
      sub := (H.exists_unit hp).imp fun _ hu x y => hu x.1 x.2 y.1 y.2
      quot := (H.exists_unit hq).imp fun _ hu x y => hu x.1 x.2 y.1 y.2
      eq_zero x y := H.eq_zero hp hq hne.symm (by rw [hτ.discIndex_eq]; omega) x.2 y.2 }
  refine hE.isGradedTop (shiftsDegree_differential (σ := σ') (P := P) htor hij.ne)
    (hσ.differential_differential hk hP hset) (h0 ▸ ht) fun k hk' z hz hz0 => ?_
  have h1 : (fun x => N' (hS.lift hq x).1) = fun x => N x.1 - 1 := funext fun x =>
    (hN' x.1 q hq).trans (by omega)
  rw [h1] at hz
  refine ht.mem_range (k := k + 1) (by omega) ((Finsupp.mem_supported' _ _).2 fun x hx => ?_) hz0
  exact (Finsupp.mem_supported' _ _).1 hz x fun h => hx (by
    have : N x.1 - 1 = k := h
    show N x.1 = k + 1
    omega)

end RefinedNotions.SignedNaturality.SignRule
