/-
Complex trivialisations are the lifts to the homotopy fibre of the first Pontryagin class.
-/
import Canon.Lemmas.Manifold.P1Lift.Compression
import Canon.Lemmas.Manifold.P1Lift.Lifts
import Canon.Lemmas.Manifold.P1Lift.Over
import Canon.Lemmas.Manifold.P1Lift.PlaneFibration
import Canon.Lemmas.Topology.HomotopyFiberProjection
import Canon.Lemmas.Topology.SectionExtension.Lift

/-!
# Lifts to the homotopy fibre of the first Pontryagin class

Let `M` be an oriented manifold of dimension at most three, possibly with boundary, and let
`p : BSO(3) → K(ℤ, 4)` represent the first Pontryagin class.  The trivialisations
`Manifold.P1Lift` of the complexification of `ℝᵏ ⊕ TM` correspond, up to homotopy relative to the
boundary, to the lifts of a classifying map of `ℝᵏ ⊕ TM` to the homotopy fibre of `p`.  The
correspondence is natural: it is the composition with one map over `BSO(3)`, the same for all `M`.

A map `p` exists for every `K(ℤ, 4)` by `Manifold.P1Fibre.exists_representsPontryagin`, and every
manifold has a classifying map by `Manifold.P1Fibre.nonempty_tangentClassifier`.

## Main definitions

* `Manifold.P1Fibre.VerticallyHomotopic`: homotopy of lifts relative to a subset.
* `Manifold.P1Fibre.TangentClassifier.FramedClass`: the homotopy classes of the p₁-lifts with given
  values on the boundary.
* `Manifold.P1Fibre.TangentClassifier.FibreClass`: the homotopy classes of the lifts to the homotopy
  fibre with given values on the boundary.

## Main results

* `Manifold.P1Fibre.homotopic_iff`: two p₁-lifts are homotopic exactly when the lifts to the
  homotopy fibre are.
* `Manifold.P1Fibre.exists_p1Lift`: all lifts come from p₁-lifts, up to homotopy.
* `Manifold.P1Fibre.exists_natural_bijection`: the bijection, induced by one map over `BSO(3)`.
-/

open AlgebraicTopology TopCat DeltaGeneratedQuillen FibrewiseMap SectionExtension
open ContinuousMap.HomotopyFiberOver
open scoped Manifold

noncomputable section

namespace Manifold.P1Fibre

universe u v w

/-- Two maps to a space over `B` are **vertically homotopic** relative to `A`: there is a homotopy
between them that moves every point within its fibre and is constant on `A`. -/
def VerticallyHomotopic {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : Y → B)
    (A : Set X) (ℓ ℓ' : C(X, Y)) : Prop :=
  ContinuousMap.HomotopicWith ℓ ℓ' fun h => (∀ x, π (h x) = π (ℓ x)) ∧ ∀ x ∈ A, h x = ℓ x

/-- Vertical homotopy relative to a subset is an equivalence relation. -/
theorem verticallyHomotopic_equivalence {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (π : Y → B) (A : Set X) : Equivalence (VerticallyHomotopic π A) := by
  let P (ℓ h : C(X, Y)) : Prop := (∀ x, π (h x) = π (ℓ x)) ∧ ∀ x ∈ A, h x = ℓ x
  have h {ℓ ℓ' : C(X, Y)} : VerticallyHomotopic π A ℓ ℓ' → P ℓ = P ℓ' := by
    rintro ⟨G⟩
    have h : P ℓ ℓ' := by simpa using G.prop 1
    exact funext fun g => propext <| and_congr (forall_congr' fun x => by rw [h.1 x])
      (forall₂_congr fun x hx => by rw [h.2 x hx])
  exact ⟨fun ℓ => ContinuousMap.HomotopicWith.refl (P := P ℓ) ℓ ⟨fun _ => rfl, fun _ _ => rfl⟩,
    fun h' => (h h' ▸ ContinuousMap.HomotopicWith.symm h' : ContinuousMap.HomotopicWith _ _ (P _)),
    fun h₁ h₂ => ContinuousMap.HomotopicWith.trans h₁
      ((h h₁).symm ▸ h₂ : ContinuousMap.HomotopicWith _ _ (P _))⟩

/-- Vertical homotopies as maps on the product with the unit interval. -/
theorem verticallyHomotopic_iff {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : Y → B} {A : Set X} {ℓ ℓ' : C(X, Y)} : VerticallyHomotopic π A ℓ ℓ' ↔
      ∃ H : C(X × unitInterval, Y), (∀ x, H (x, 0) = ℓ x) ∧ (∀ x, H (x, 1) = ℓ' x) ∧
        (∀ z, π (H z) = π (ℓ z.1)) ∧ ∀ a ∈ A, ∀ t, H (a, t) = ℓ a := by
  constructor
  · rintro ⟨G⟩
    exact ⟨G.toContinuousMap.comp ContinuousMap.prodSwap, G.apply_zero, G.apply_one,
      fun z => (G.prop' z.2).1 z.1, fun a ha t => (G.prop' t).2 a ha⟩
  · rintro ⟨H, h0, h1, hπ, hA⟩
    exact ⟨⟨⟨H.comp ContinuousMap.prodSwap, h0, h1⟩, fun t => ⟨fun x => hπ (x, t),
      fun a ha => hA a ha t⟩⟩⟩

variable {K : Type} [TopologicalSpace K] {ι : singularCohomologyB ℤ K ℤ 4}
  {p : C(infiniteOrientedGrassmannian 3, K)} {k₀ : K}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {k : ℕ} (c : TangentClassifier o k)

/-- Two p₁-lifts are homotopic relative to the boundary exactly when they agree there and their
images in the homotopy fibre are. -/
theorem homotopic_iff (hK : EilenbergMacLane.IsFundamentalClass ι) (hp : RepresentsPontryagin ι p)
    {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)} (hΘ : (proj p k₀).comp Θ = plane) [T2Space M]
    [SigmaCompactSpace M] {φ ψ : P1Lift o k} : φ.Homotopic ψ ↔
      (∀ x ∈ I.boundary M, φ.toFun x = ψ.toFun x) ∧
        VerticallyHomotopic (proj p k₀) (I.boundary M) (Θ.comp (c.lift φ)) (Θ.comp (c.lift ψ)) := by
  have hq : ∀ y, proj p k₀ (Θ y) = plane y := DFunLike.congr_fun hΘ
  refine (c.homotopic_iff.trans (verticallyHomotopic_iff (π := plane))).trans ?_
  rw [verticallyHomotopic_iff]
  constructor
  · rintro ⟨G, h0, h1, hπ, hA⟩
    exact ⟨fun x hx => c.lift_apply_eq_iff.1 ((hA x hx 1).symm.trans (h1 x)), Θ.comp G,
      fun x => congrArg Θ (h0 x), fun x => congrArg Θ (h1 x),
      fun z => (hq _).trans ((hπ z).trans (hq _).symm), fun a ha t => congrArg Θ (hA a ha t)⟩
  · rintro ⟨hφψ, G, h0, h1, hπ, hA⟩
    obtain ⟨L, hL0, hL1, hL, hLA⟩ := exists_homotopy_of_comp (isLocallyCube_boundary I M)
      (hΘ ▸ isSerreFibration_plane) (isSerreFibration_proj p k₀)
      (fun n hn b => isCompressingAt_fibreMap hK hp hΘ
        (hn.trans (by have := c.add_finrank; omega)) b) (c.lift φ) (c.lift ψ) G h0 h1 hπ hA
      fun x hx => c.lift_apply_eq_iff.2 (hφψ x hx)
    exact ⟨L, hL0, hL1, fun z => (hq _).symm.trans ((hL z).trans (hq _)), hLA⟩

/-- Every lift of the classifying map to the homotopy fibre whose restriction to the boundary comes
from complex frames is homotopic to the image of a p₁-lift that extends them. -/
theorem exists_p1Lift (hK : EilenbergMacLane.IsFundamentalClass ι) (hp : RepresentsPontryagin ι p)
    {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)} (hΘ : (proj p k₀).comp Θ = plane)
    [T2Space M] [SigmaCompactSpace M] {ℓ : C(M, p.HomotopyFiberOver k₀)}
    (hℓ : ∀ x, proj p k₀ (ℓ x) = c.toMap x) {ξ : C(I.boundary M, FramedPlane)}
    (h : ∀ x : I.boundary M, ℓ x = Θ (ξ x)) :
    ∃ φ : P1Lift o k, (∀ x : I.boundary M, c.lift φ x = ξ x) ∧
      VerticallyHomotopic (proj p k₀) (I.boundary M) (Θ.comp (c.lift φ)) ℓ := by
  have hq : ∀ y, proj p k₀ (Θ y) = plane y := DFunLike.congr_fun hΘ
  obtain ⟨f, G, hf, h0, h1, hG, hA⟩ := exists_lift_homotopy (isLocallyCube_boundary I M)
    (hΘ ▸ isSerreFibration_plane) (isSerreFibration_proj p k₀)
    (fun n hn b => isCompressingAt_fibreMap hK hp hΘ
      (hn.trans (by have := c.add_finrank; omega)) b) ℓ ξ fun x => (h x).symm
  have hs : ∀ x, (f x).plane = c.toMap x := fun x =>
    (hq _).symm.trans ((congrArg _ (h0 x).symm).trans ((hG _).trans (hℓ x)))
  refine ⟨c.ofLift f hs, fun x => ?_, ?_⟩
  · rw [c.lift_ofLift]
    exact hf x
  · rw [c.lift_ofLift]
    refine verticallyHomotopic_iff.2 ⟨G, h0, h1, fun z => ?_, fun a ha t => ?_⟩
    · exact (hG z).trans ((hG (z.1, 0)).symm.trans (congrArg _ (h0 z.1)))
    · exact (hA ⟨a, ha⟩ t).trans ((h ⟨a, ha⟩).trans (congrArg Θ (hf ⟨a, ha⟩).symm))

namespace TangentClassifier

/-- The p₁-lifts on `M` with the complex frames `ξ` over the boundary. -/
abbrev Framed (ξ : C(I.boundary M, FramedPlane)) : Type _ :=
  {φ : P1Lift o k // ∀ x : I.boundary M, c.lift φ x = ξ x}

/-- The homotopy classes relative to the boundary of the p₁-lifts with the frames `ξ` over it. -/
def FramedClass (ξ : C(I.boundary M, FramedPlane)) : Type _ :=
  Quot fun φ ψ : c.Framed ξ => φ.1.Homotopic ψ.1

/-- The lifts of the classifying map `c` to the homotopy fibre of `p` with the restriction `η` to
the boundary. -/
abbrev FibreLift (η : C(I.boundary M, p.HomotopyFiberOver k₀)) : Type _ :=
  {ℓ : C(M, p.HomotopyFiberOver k₀) //
    (∀ x, proj p k₀ (ℓ x) = c.toMap x) ∧ ∀ x : I.boundary M, ℓ x = η x}

/-- The homotopy classes relative to the boundary of the lifts with the restriction `η` to it. -/
def FibreClass (η : C(I.boundary M, p.HomotopyFiberOver k₀)) : Type _ :=
  Quot fun ℓ ℓ' : c.FibreLift η => VerticallyHomotopic (proj p k₀) (I.boundary M) ℓ.1 ℓ'.1

end TangentClassifier

/-- Composition with `Θ` is a bijection of the homotopy classes relative to the boundary. -/
theorem exists_bijective (hK : EilenbergMacLane.IsFundamentalClass ι)
    (hp : RepresentsPontryagin ι p) {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)}
    (hΘ : (proj p k₀).comp Θ = plane) [T2Space M] [SigmaCompactSpace M]
    (ξ : C(I.boundary M, FramedPlane)) :
    ∃ F : c.FramedClass ξ → c.FibreClass (Θ.comp ξ), Function.Bijective F ∧
      ∀ (φ : c.Framed ξ) (ℓ : c.FibreLift (Θ.comp ξ)), ℓ.1 = Θ.comp (c.lift φ.1) →
        F (Quot.mk _ φ) = Quot.mk _ ℓ := by
  have hq : ∀ y, proj p k₀ (Θ y) = plane y := DFunLike.congr_fun hΘ
  have hE := (verticallyHomotopic_equivalence (proj p k₀) (I.boundary M)).comap
    (Subtype.val : c.FibreLift (Θ.comp ξ) → _)
  refine ⟨Quot.map (fun φ => ⟨Θ.comp (c.lift φ.1), fun x => hq _, fun x => congrArg Θ (φ.2 x)⟩)
    fun φ ψ h => ((homotopic_iff c hK hp hΘ).1 h).2, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨φ⟩ ⟨ψ⟩ h
    exact Quot.sound ((homotopic_iff c hK hp hΘ).2
      ⟨fun x hx => c.lift_apply_eq_iff.1 ((φ.2 ⟨x, hx⟩).trans (ψ.2 ⟨x, hx⟩).symm),
        (hE.quot_mk_eq_iff _ _).1 h⟩)
  · rintro ⟨ℓ⟩
    obtain ⟨φ, hφ, h⟩ := exists_p1Lift c hK hp hΘ ℓ.2.1 ℓ.2.2
    exact ⟨Quot.mk _ ⟨φ, hφ⟩, Quot.sound h⟩
  · rintro φ ⟨ℓ, hℓ⟩ rfl
    rfl

end

/-- **The trivialisations of the complexified bundle are the lifts to the homotopy fibre of `p₁`**.
Let `p : BSO(3) → K(ℤ, 4)` represent the first Pontryagin class.  There is a map `Θ` over `BSO(3)`
from the space of the oriented planes with a complex frame to the homotopy fibre of `p` such that,
for every oriented manifold `M` of dimension at most three and every classifying map `c` of
`ℝᵏ ⊕ TM`, composition with `Θ` is a bijection from the homotopy classes relative to the boundary of
the p₁-lifts on `M` to those of the lifts of `c` to the homotopy fibre.  On the boundary the
p₁-lifts have given values `ξ`, and the lifts to the homotopy fibre the values `Θ ∘ ξ`. -/
theorem exists_natural_bijection (hK : EilenbergMacLane.IsFundamentalClass ι)
    (hp : RepresentsPontryagin ι p) (k₀ : K) :
    ∃ Θ : C(FramedPlane, p.HomotopyFiberOver k₀), (proj p k₀).comp Θ = plane ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type v}
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
        {o : Orientation I M} {k : ℕ} (c : TangentClassifier o k)
        (ξ : C(I.boundary M, FramedPlane)),
        ∃ F : c.FramedClass ξ → c.FibreClass (Θ.comp ξ), Function.Bijective F ∧
          ∀ (φ : P1Lift o k) (hφ : ∀ x : I.boundary M, c.lift φ x = ξ x)
            (ℓ : c.FibreLift (Θ.comp ξ)), ℓ.1 = Θ.comp (c.lift φ) →
              F (Quot.mk _ ⟨φ, hφ⟩) = Quot.mk _ ℓ := by
  obtain ⟨Θ, hΘ⟩ := exists_over hK hp k₀
  refine ⟨Θ, hΘ, fun c ξ => ?_⟩
  obtain ⟨F, hF, h⟩ := exists_bijective c hK hp hΘ ξ
  exact ⟨F, hF, fun φ hφ => h ⟨φ, hφ⟩⟩

end Manifold.P1Fibre
