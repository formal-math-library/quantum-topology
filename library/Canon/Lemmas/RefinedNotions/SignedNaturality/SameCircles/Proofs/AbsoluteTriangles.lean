/-
The absolute signs of triangles for other parametrisations of the same circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.TriangleRatios

/-!
# Triangles of the same circles

On a sided triple of a diagram the absolute signs of triangles depend on the order, the directions
and the parameters of the circles only up to signs at the corners and one sign.

## Main definitions

* `RefinedNotions.SignedNaturality.HaveDiscSigns`: the absolute signs of discs for two parametrisations
  agree up to two characters and signs at the ends.
* `RefinedNotions.SignedNaturality.ClassCharacter.triple`: the character of three tori they give.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleDegree_triangleOrientation`: the degree of the absolute
  orientations.
* `RefinedNotions.SignedNaturality.exists_absoluteRule_triangle_eq`: the signs at the corners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Supplements.TriangleRatio
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

section Degree

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} (h : AreCrossing ![a, b, c])
  {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJab : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab)
  (Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- **The degree of the absolute orientations** is the parity of the angles at the first corner. -/
theorem isTriangleDegree_triangleOrientation : IsTriangleDegree
    (triangleOrientation h hJab Jbc Jac).toTriangleDeterminantOrientation
    (discOrientation (a := a) (b := b) (h.isSmoothFamily 0) (h.isSmoothFamily 1)
      (h.crosses 0 1 (by decide)))
    (discOrientation (a := b) (b := c) (h.isSmoothFamily 1) (h.isSmoothFamily 2)
      (h.crosses 1 2 (by decide)))
    (discOrientation (a := a) (b := c) (h.isSmoothFamily 0) (h.isSmoothFamily 2)
      (h.crosses 0 2 (by decide))) Jab Jbc Jac fun x => endParity (crossingFrame a b x.1).1 := by
  have key := isTriangleDegree_endParity
    (o := (triangleOrientation h hJab Jbc Jac).toTriangleDeterminantOrientation)
    (h.extendsLocally_triple (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (isSignSystem_stripSigns d) (isNormalised_stripSigns d)
    (exists_triangleOrientation h hJab Jbc Jac).choose_spec
    (hasTriangleGlueLaws (h.extendsLocally_triple (by decide) (by decide))
      (isSignSystem_stripSigns d) (isTriangleSignSystem_triangleSigns d))
    (P₁ := {J | IsTamedPath _ _ J}) (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J})
    (fun _ h => h) (fun _ h => h) (fun _ h => h) hJab Jbc Jac
  refine ⟨key.of_framing, fun x' x y v φ ψ K r' r b' b R hJ hK hr' hr hst' hst hfr hb' hb => ?_,
    fun x y v v' ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb' => ?_,
    fun x y' y v ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb' => ?_⟩
  · obtain ⟨T, hT⟩ := key.incoming φ ψ K r' r b' b R hJ hK hr' hr hst' hst hfr hb' hb
    exact ⟨T, fun t ht χ hχ => (hT t ht χ hχ).trans <| congrArg
      (fun z => StripRep.gluingSign b' b (z * _)) <| Eq.symm <| sign_discOrientation _ _ _
        (h.frame 0) (h.frame 1) ⟨1, by decide, rfl⟩ ⟨0, by decide, rfl⟩ hr' hJ b'⟩
  · obtain ⟨T, hT⟩ := key.outgoing ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
    exact ⟨T, fun t ht χ hχ => (hT t ht χ hχ).trans <| congrArg
      (fun z => StripRep.gluingSign b b' (_ * z)) <| Eq.symm <| sign_discOrientation _ _ _
        (h.frame 0) (h.frame 2) ⟨2, by decide, rfl⟩ ⟨0, by decide, rfl⟩ hr' hJ b'⟩
  · obtain ⟨T, hT⟩ := key.corner x ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
    exact ⟨T, fun t ht χ hχ => (hT t ht χ hχ).trans <| congrArg
      (fun z => StripRep.gluingSign b' b (_ * (z * _))) <| Eq.symm <| sign_discOrientation _ _ _
        (h.frame 1) (h.frame 2) ⟨2, by decide, rfl⟩ ⟨1, by decide, rfl⟩ hr' hJ b'⟩

end Degree

section Characters

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A character of the classes of families of circles is one of three tori. -/
def ClassCharacter.triple (χ : ClassCharacter S d) (a b c : Fin d → Circle → S) :
    TripleCharacter (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) where
  ab x' x φ := χ.disc (x := x') (x' := x) φ
  bc y' y φ := χ.disc (x := y') (x' := y) φ
  ac v v' φ := χ.disc (x := v) (x' := v') φ
  triangle x y v ψ := χ.triangle (x := x) (y := y) (v := v) ψ
  first x' x y v φ ψ := χ.triangle_first (x := x') (x' := x) (y := y) (v := v) φ ψ
  second x y' y v φ ψ := χ.triangle_second (x := x) (y := y') (y' := y) (v := v) φ ψ
  third x y v v' ψ φ := χ.triangle_third (x := x) (y := y) (v := v') (v' := v) ψ φ

/-- Over all classes of discs the absolute orientation for `a'` and `b'` times the character `χ'` is
that for `a` and `b` times `χ`, up to the signs `p` of the ends. -/
def HaveDiscSigns {a b a' b' : Fin d → Circle → S} (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
    (hab : Crosses a b) (ha' : IsSmoothFamily a') (hb' : IsSmoothFamily b') (hab' : Crosses a' b')
    (χ χ' : ClassCharacter S d) (p : SymmetricProductSpace S d → ℤˣ) : Prop :=
  ∀ ⦃x y : Gen a b⦄ (φ : Cls a b x y) ⦃x' y' : Gen a' b'⦄ (φ' : Cls a' b' x' y') J r β,
    IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J → r.IsOver φ → r.IsOver φ' →
    β.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      (discOrientation ha' hb' hab').sign φ' J r β =
        (p x * p y * (χ.disc φ * χ'.disc φ') : ℤˣ) * (discOrientation ha hb hab).sign φ J r β

end Characters

variable {n : ℕ} {D : MultiDiagram n} {Δ : MultiAnalyticData D} {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hk : D.k = 1)
  (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
    windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
  (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
  (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))

include hij hjl hil hab hbc hac hk hs hA hB hC in
/-- **The absolute signs of the triangles** of a sided triple for other parametrisations of the
circles: they differ by the signs at the corners, by the change of the parity of the first corner if
the middle one is odd, and by one sign. -/
theorem exists_absoluteRule_triangle_eq (h₀ : AreCrossing ![D.curve i, D.curve j, D.curve l])
    {a b c : Fin D.d → Circle → D.Surface} (h : AreCrossing ![a, b, c])
    (e₁ : torus (range ∘ a) = torus (range ∘ D.curve i))
    (e₂ : torus (range ∘ b) = torus (range ∘ D.curve j))
    (e₃ : torus (range ∘ c) = torus (range ∘ D.curve l)) {χ χ' : ClassCharacter D.Surface D.d}
    {p q r : SymmetricProductSpace D.Surface D.d → ℤˣ}
    (hp : HaveDiscSigns (a := D.curve i) (b := D.curve j) (a' := a) (b' := b)
      (h₀.isSmoothFamily 0) (h₀.isSmoothFamily 1) (h₀.crosses 0 1 (by decide))
      (h.isSmoothFamily 0) (h.isSmoothFamily 1) (h.crosses 0 1 (by decide)) χ χ' p)
    (hq : HaveDiscSigns (a := D.curve j) (b := D.curve l) (a' := b) (b' := c)
      (h₀.isSmoothFamily 1) (h₀.isSmoothFamily 2) (h₀.crosses 1 2 (by decide))
      (h.isSmoothFamily 1) (h.isSmoothFamily 2) (h.crosses 1 2 (by decide)) χ χ' q)
    (hr : HaveDiscSigns (a := D.curve i) (b := D.curve l) (a' := a) (b' := c)
      (h₀.isSmoothFamily 0) (h₀.isSmoothFamily 2) (h₀.crosses 0 2 (by decide))
      (h.isSmoothFamily 0) (h.isSmoothFamily 2) (h.crosses 0 2 (by decide)) χ χ' r) :
    ∃ κ : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ⦃x' : Gen a b⦄ ⦃y' : Gen b c⦄ ⦃v' : Gen a c⦄,
      x'.1 = x.1 → y'.1 = y.1 → v'.1 = v.1 → ∀ K ∈ families Δ i j l Jab Jbc Jac,
      ∀ (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v)
        (t' : Weighted.Triangle a b c K x' y' v'), t'.2.1 = t.2.1 →
        ((absoluteRule _ _).twist χ').triangle t' = (κ * (p x * q y * r v) *
          ((-1) ^ (endParity (crossingFrame (D.curve j) (D.curve l) y.1).1).val) ^
            (endParity (crossingFrame a b x'.1).1 -
              endParity (crossingFrame (D.curve i) (D.curve j) x.1).1).val : ℤˣ) *
          ((absoluteRule _ _).twist χ).triangle t := by
  have hJ := StatementNotions.isTamedPath_of_mem Δ hij hab
  have hJ' : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab := by rwa [e₁, e₂]
  obtain ⟨κ, h'⟩ := exists_sign_eq_of_eq hij hjl hil hab hbc hac hk hs hA hB hC
    (isTriangleDegree_triangleOrientation h₀ hJ Jbc Jac)
    (isTriangleDegree_triangleOrientation h hJ' Jbc Jac) e₁ e₂ e₃
    ((TripleCharacter.ofSigns (fun x => p x.1) (fun y => q y.1) fun v => r v.1).mul
      (χ.triple _ _ _))
    (χ'.triple a b c)
    (fun x y φ x' y' φ' J s β hJ hs hs' hβ => (hp φ φ' J s β hJ hs hs' hβ).trans
      (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_assoc _ _ _).symm))
    (fun x y φ x' y' φ' J s β hJ hs hs' hβ => (hq φ φ' J s β hJ hs hs' hβ).trans
      (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_assoc _ _ _).symm))
    (fun x y φ x' y' φ' J s β hJ hs hs' hβ => (hr φ φ' J s β hJ hs hs' hβ).trans
      (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_assoc _ _ _).symm))
    (FloerTheory.TriangleSystems.isIndexParity_endParity _
      (h₀.extendsLocally_tori (i := 1) (j := 2) (by decide))
      (StatementNotions.isTamedPath_of_mem Δ hjl hbc))
  refine ⟨κ, fun x hx y hy v hv x' y' v' ex ey ev K hK t t' ht => ?_⟩
  have hex : ∃ J, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J := ⟨_, hJ⟩
  have hex' : ∃ J, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J := ⟨_, hJ'⟩
  have hK₀ := isTamedTriangleFamily_of_mem Δ hK
  have hK' : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      K := by
    rwa [e₁, e₂, e₃]
  have hJ₀ := hex.choose_spec
  have hJ₀' := hex'.choose_spec
  have key := triangleSign_eq_mul_of_eq (triangleOrientation h₀ hJ₀ hex.choose hex.choose)
    (triangleOrientation h hJ₀' hex'.choose hex'.choose) e₁ e₂ e₃ ex ey ev hK₀ hK'
    t.2.2 (ht ▸ t'.2.2) fun s hs hs' β hβ =>
      ((exists_triangleOrientation h hJ₀' hex'.choose hex'.choose).choose_spec _ K s β).trans <|
        ((exists_triangleOrientation h hJ' Jbc Jac).choose_spec _ K s β).symm.trans <|
          (h' x hx y hy v hv _ x' y' v' _ ex ey ev K hK s hs hs' β hβ).trans <| congrArg _ <|
            ((exists_triangleOrientation h₀ hJ Jbc Jac).choose_spec _ K s β).trans
              ((exists_triangleOrientation h₀ hJ₀ hex.choose hex.choose).choose_spec _ K s β).symm
  have e₀ : (absoluteRule D.Surface D.d).triangle t = _ := dif_pos ⟨h₀, hex⟩
  have e' : (absoluteRule D.Surface D.d).triangle t' = _ := dif_pos ⟨h, hex'⟩
  have alg' : ∀ (k u v w g : ℤˣ) (z : ℤ), (w : ℤ) * ((k * (u * v * w) * g : ℤˣ) * z) =
      (k * u * g : ℤˣ) * (v * z) := fun k u v w g z => by
    push_cast
    linear_combination (k * u * v * g * z : ℤ) * Int.units_coe_mul_self w
  rw [SignRule.twist_triangle, SignRule.twist_triangle, e₀, e', ht]
  exact (congrArg _ key).trans (alg' _ _ _ _ _ _)

end RefinedNotions.SignedNaturality

end
