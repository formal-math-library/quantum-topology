/-
The signed complexes of a long neck are those of the surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopParities
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckTops

/-!
# The signed complexes of a long neck

When the signed numbers of discs near a long neck are those of the surface up to signs of the
generators, the boundaries of the surface with the upper crossing of two circles of the torus are
boundaries of the model, and the parity of a chain changes by that of the crossing.  If the circles
cross once, the complex of the surface is carried to that of the model.

## Main results

* `RefinedNotions.SignedNaturality.joinedPoints_overGenerator_iff`: joined generators.
* `RefinedNotions.SignedNaturality.SignRule.isCarriedBy_lift`: carried complexes.
* `RefinedNotions.SignedNaturality.SignRule.HasCountsAbove.hasParity`: the parity.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles
open FloerAnalysis.Degeneration (Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The entries of the differential of a path. -/
theorem SignRule.differential_single_one {N : ℕ} {D : MultiDiagram N} {i j : Fin N}
    (hij : i ≠ j) (σ : SignRule D.Surface D.d) (m : Fin D.k) (P : D.PathOn)
    {S : Set (D.Generator i j)} (x y : S) :
    σ.differential m P S (.single x 1) y = σ.discs m P x.1 y.1 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  rw [differential, matrixMap_single_apply, one_mul]

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3} {T : MarkedCircles}
  {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1) (hij : i < j) {τ : AngleTorus → ℤ}
  (hτ : T.IsCrossingDegree i j τ)
include hold hk hij hτ

/-- **Joined generators** of the model come from joined generators of the triple. -/
theorem joinedPoints_overGenerator_iff {x y : D.Generator i j} {p q : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) :
    joinedPoints ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) ↔
      joinedPoints (D.curve i) (D.curve j) x y := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨g, hg⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne) φ
    obtain ⟨ψ, -⟩ := hold hk hc hdis hij rfl rfl φ hg hμ
    exact ⟨ψ⟩
  · rintro ⟨φ⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨φ', -⟩ := exists_sumDisc hc hdis hk hij.ne
      (x' := overGenerator hc hdis T.isTorusSystem x hp)
      (y' := overGenerator hc hdis T.isTorusSystem y hq) rfl rfl φ hf
      (hτ.nonempty_class p hp q hq).some
    exact ⟨φ'⟩

/-- **Joined generators** for the two families in the other order. -/
theorem joinedPoints_overGenerator_iff_swap {x y : D.Generator j i} {p q : AngleTorus}
    (hp : p ∈ range (T.circle j) ∩ range (T.circle i))
    (hq : q ∈ range (T.circle j) ∩ range (T.circle i)) :
    joinedPoints ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) ↔
      joinedPoints (D.curve j) (D.curve i) x y :=
  (joinedPoints_swap (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm)
    (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm)).trans
      ((joinedPoints_overGenerator_iff hold hk hij hτ hp.symm hq.symm).trans
        (joinedPoints_swap (swapGenerator x) (swapGenerator y)).symm)

omit hold hk hij hτ

/-- **The complex of the surface** is carried to that of the model, when the circles of the torus
cross once and the signed numbers of discs are the same up to signs of the generators. -/
theorem SignRule.isCarriedBy_lift (hij : i ≠ j) {σ : SignRule D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {m : Fin D.k} {S : Set (D.Generator i j)}
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)}
    (hS : AreAbove hc hdis T.isTorusSystem S S') {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p) {ε : D.Generator i j → ℤˣ}
    {J : D.PathOn} {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (hj : ∀ x y : D.Generator i j, joinedPoints
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp) ↔
        joinedPoints (D.curve i) (D.curve j) x y)
    (h : ∀ x ∈ S, ∀ y ∈ S, σ'.discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp) =
        ε x * ε y * σ.discs m J x y) :
    (σ.pathComplex m J S).IsCarriedBy (σ'.pathComplex m P S') (hS.lift hp) fun x => ε x.1 where
  injective := (hS.bijective_lift hp hall).1
  classes_iff := hj _ _
  exists_eq _ := (hS.bijective_lift hp hall).2 _
  entry x y := by
    have e := SignRule.differential_single_one (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
      hij σ' m P (hS.lift hp x) (hS.lift hp y)
    exact e.trans ((h x.1 x.2 y.1 y.2).trans
      (congrArg (_ * ·) (SignRule.differential_single_one hij σ m J x y).symm))

/-- **Boundaries** of the surface with the upper crossing. -/
theorem SignRule.HasCountsAbove.signedChains_mem_range (hij : i ≠ j) {σ : SignRule D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {m : Fin D.k} {S : Set (D.Generator i j)}
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)}
    {ε : AngleTorus → D.Generator i j → ℤˣ} {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T σ σ' m S ε J P) (hS : AreAbove hc hdis T.isTorusSystem S S')
    {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hlow : ∀ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p → 0 ≤ T.discIndex i j p q)
    {s : S →₀ ℤ} (hs : s ∈ LinearMap.range (σ.differential m J S)) :
    signedChains (hS.lift hp) (fun x => ε p x.1) s ∈ LinearMap.range
      (σ'.differential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P S') := by
  obtain ⟨b, rfl⟩ := hs
  obtain ⟨u, hu⟩ := H.exists_unit hp
  have := ClassComplex.apply_signedChains (f := σ.differential m J S) (κ := hS.lift hp)
    (ι := hS.lift hp) (f' := σ'.differential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
      P S') (fun x y h => (hS.lift_inj hp hp h).1) (μ := fun _ => u) (ε := fun x => ε p x.1)
    (η := fun x => ε p x.1) (fun x y => ?_) (fun x v hv => ?_) (signChange (fun _ => u) b)
  · exact ⟨_, this.trans (by rw [signChange_signChange])⟩
  · have e := SignRule.differential_single_one (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
      hij σ' m P (hS.lift hp x) (hS.lift hp y)
    rw [SignRule.differential_single_one hij]
    exact e.trans ((hu x.1 x.2 y.1 y.2).trans (mul_assoc _ _ _).symm)
  · obtain ⟨y, q, hq, rfl⟩ := hS.exists_eq_lift v
    by_cases hqp : q = p
    · subst hqp
      exact ⟨y, rfl⟩
    · have e := SignRule.differential_single_one (D := modelMultiDiagram D c hc hdis
        T.isTorusSystem) hij σ' m P (hS.lift hp x) (hS.lift hq y)
      exact absurd (e.trans (H.eq_zero hp hq (Ne.symm hqp) (hlow q hq hqp) x.2 y.2)) hv

/-- **The parity** of a chain with an odd upper crossing. -/
theorem SignRule.HasCountsAbove.hasParity (hij : i ≠ j) {σ : SignRule D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {m : Fin D.k}
    {ε : AngleTorus → D.Generator i j → ℤˣ} {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T σ σ' m (torsionGenerators D m i j) ε J P)
    (hS : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hlow : ∀ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p → 0 ≤ T.discIndex i j p q)
    (he : ∀ x : D.Generator i j, σ'.parity _ _ (overGenerator hc hdis T.isTorusSystem x hp) =
      σ.parity _ _ x + 1) {θ : torsionGenerators D m i j →₀ ℤ} {n : ℕ}
    (h : σ.HasParity m J θ n) :
    σ'.HasParity (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
      (signedChains (hS.lift hp) (fun x => ε p x.1) θ) (n + 1) := by
  have key : ∀ s, σ'.involution (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)
      (signedChains (hS.lift hp) (fun x => ε p x.1) s) =
        -signedChains (hS.lift hp) (fun x => ε p x.1) (σ.involution _ s) := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
    | single x r =>
      have e : σ'.parity _ _ (hS.lift hp x).1 = σ.parity _ _ x.1 + 1 := he x.1
      rw [signedChains_single, involution_single, involution_single, signedChains_single, e,
        neg_one_pow_val_add, ← Finsupp.single_neg]
      congr 1
      simp only [show (1 : ZMod 2).val = 1 from rfl]
      ring
  have := neg_mem (H.signedChains_mem_range hij hS hp hlow h)
  refine (congrArg (· ∈ LinearMap.range _) ?_).mp this
  refine Eq.trans ?_ (congrArg (· - (-1 : ℤˣ) ^ (n + 1) • _) (key θ).symm)
  rw [map_sub, Units.smul_def, Units.smul_def, map_smul, pow_succ]
  push_cast
  module

end RefinedNotions.SignedNaturality
