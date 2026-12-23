/-
One framed triple for three families of circles in their two orders.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedRep
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CrossingFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.CyclicFrames

/-!
# Three families in their cyclic order

Three families of circles that cross do so in their cyclic order.  There is one framed triple that
gives the orientations of triangles in the order `a`, `b`, `c` up to a sign of the last corner, and,
with the vertices turned, those in the order `c`, `a`, `b` likewise.

## Main results

* `RefinedNotions.SignedNaturality.AreCrossing.turn`: the families in their cyclic order.
* `RefinedNotions.SignedNaturality.AreCrossing.exists_cyclicTriple`: **the framed triple**.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis.Orientation
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (IsOverTriangle)
open FloerTheory.RectangleSigns (rotatedTriple reversedTori_reversedTori)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] in
/-- **Three families that cross** do so in their cyclic order. -/
theorem AreCrossing.turn (h : AreCrossing ![a, b, c]) : AreCrossing ![c, a, b] where
  isSmoothFamily k := by
    fin_cases k
    exacts [h.isSmoothFamily 2, h.isSmoothFamily 0, h.isSmoothFamily 1]
  crosses i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first | exact (lt_irrefl _ hij).elim | exact (hij.not_ge (by decide)).elim | skip
    exacts [Duality.crosses_symm (h.crosses 0 2 (by decide)),
      Duality.crosses_symm (h.crosses 1 2 (by decide)), h.crosses 0 1 (by decide)]
  disjoint i j l hij hjl := by
    obtain ⟨rfl, rfl, rfl⟩ := (by decide : ∀ i j l : Fin 3, i < j → j < l →
      i = 0 ∧ j = 1 ∧ l = 2) i j l hij hjl
    exact h.inter_eq_empty (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  {L L' L'' U U' U'' : Set (Fin d → Circle → S)}

/-- **The turned triple** of a cyclic one is the cyclic one of the turned families. -/
theorem rotatedTriple_cyclicTriple (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
    (hc : IsSmoothFamily c) (hab : Crosses a b) (hbc : Crosses b c) (A : CrossingField a L U)
    (B : CrossingField b L' U') (C : CrossingField c L'' U'') (hca : Crosses c a) (hUb : b ∈ U)
    (hLa : a ∈ L') (hUc : c ∈ U') (hLb : b ∈ L'') (hUa : a ∈ U'') (hLc : c ∈ L) :
    rotatedTriple (cyclicTriple ha hb hc hab hbc A B C hca hUb hLa hUc hLb hUa hLc) =
      cyclicTriple hc ha hb hca hab C A B hbc hUa hLc hUb hLa hUc hLb := by
  simp only [rotatedTriple, cyclicTriple, reversedTori_reversedTori]

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **One framed triple for both orders.** -/
theorem AreCrossing.exists_cyclicTriple (h : AreCrossing ![a, b, c]) (h' : AreCrossing ![c, a, b])
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn) :
    ∃ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)),
      F.ExtendsLocally ∧ ∃ ε ε' : SymmetricProductSpace S d → ℤˣ,
      (∀ (x y v : SymmetricProductSpace S d)
        (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
        (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (r : StripRep d (SymmetricProductSpace S d)) (β : StripBorder d), IsOverTriangle r J ψ →
        IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) J →
        triangleOrientationSign sgn F x y v J r β = ε v * triangleOrientationSign sgn
          (h.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x y v J r β) ∧
      ∀ (v x y : SymmetricProductSpace S d)
        (ψ : TriangleClass (torus (range ∘ c)) (torus (range ∘ a)) (torus (range ∘ b)) v x y)
        (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (r : StripRep d (SymmetricProductSpace S d)) (β : StripBorder d), IsOverTriangle r J ψ →
        IsTamedTriangleFamily (torus (range ∘ c)) (torus (range ∘ a)) (torus (range ∘ b)) J →
        triangleOrientationSign sgn (rotatedTriple F) v x y J r β = ε' y *
          triangleOrientationSign sgn (h'.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide))
            v x y J r β := by
  have ha : IsSmoothFamily a := h.isSmoothFamily 0
  have hb : IsSmoothFamily b := h.isSmoothFamily 1
  have hc : IsSmoothFamily c := h.isSmoothFamily 2
  have hab : Crosses a b := h.crosses 0 1 (by decide)
  have hac : Crosses a c := h.crosses 0 2 (by decide)
  have hbc : Crosses b c := h.crosses 1 2 (by decide)
  have hca : Crosses c a := h'.crosses 0 1 (by decide)
  have hcb : Crosses c b := h'.crosses 0 2 (by decide)
  -- the frames of `a`, `b`, `c` for the cyclic order
  let A : RigidFrame a _ _ := h'.frame 1
  let B : RigidFrame b _ _ := h.frame 1
  let C : RigidFrame c _ _ := h'.turn.frame 1
  have hUb : b ∈ ![c, a, b] '' {j | 1 < j} := ⟨2, by decide, rfl⟩
  have hLc : c ∈ ![c, a, b] '' {j | j < 1} := ⟨0, by decide, rfl⟩
  have hUc : c ∈ ![a, b, c] '' {j | 1 < j} := ⟨2, by decide, rfl⟩
  have hLa : a ∈ ![a, b, c] '' {j | j < 1} := ⟨0, by decide, rfl⟩
  have hUa : a ∈ ![b, c, a] '' {j | 1 < j} := ⟨2, by decide, rfl⟩
  have hLb : b ∈ ![b, c, a] '' {j | j < 1} := ⟨0, by decide, rfl⟩
  refine ⟨cyclicTriple ha hb hc hab hbc A.field B.field C.field hca hUb hLa hUc hLb hUa hLc,
    ⟨A.field.extendsLocally_tori B.field ha hb hab hUb hLa,
      B.field.extendsLocally_tori C.field hb hc hbc hUc hLb,
      (C.field.extendsLocally_tori A.field hc ha hca hUa hLc).symm⟩, ?_⟩
  rw [rotatedTriple_cyclicTriple]
  have h₁ : ∀ v, ∃ u : ℤˣ, ∀ (x y : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (r : StripRep d (SymmetricProductSpace S d)) (β : StripBorder d), IsOverTriangle r J ψ →
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) J →
      triangleOrientationSign sgn (cyclicTriple ha hb hc hab hbc A.field B.field C.field hca hUb hLa
        hUc hLb hUa hLc) x y v J r β = u * triangleOrientationSign sgn
          (h.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x y v J r β := fun v => by
    by_cases hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)
    · obtain ⟨η, hη, he⟩ := exists_sign_cyclicTriple ha hb hc hab hbc hs hsgn (h.frame 0) B
        (h.frame 2) hac ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩ hLa hUc ⟨0, by decide, rfl⟩
        ⟨1, by decide, rfl⟩ A C hca hUb hLc hLb hUa hv
      obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
      exact ⟨u, he⟩
    · exact ⟨1, fun x y ψ J r β hr => (hv (mem_inter_of_isOverTriangle hr).2.2).elim⟩
  have h₂ : ∀ y, ∃ u : ℤˣ, ∀ (v x : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ c)) (torus (range ∘ a)) (torus (range ∘ b)) v x y)
      (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (r : StripRep d (SymmetricProductSpace S d)) (β : StripBorder d), IsOverTriangle r J ψ →
      IsTamedTriangleFamily (torus (range ∘ c)) (torus (range ∘ a)) (torus (range ∘ b)) J →
      triangleOrientationSign sgn (cyclicTriple hc ha hb hca hab C.field A.field B.field hbc hUa hLc
        hUb hLa hUc hLb) v x y J r β = u * triangleOrientationSign sgn
          (h'.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) v x y J r β := fun y => by
    by_cases hy : y ∈ torus (range ∘ c) ∩ torus (range ∘ b)
    · obtain ⟨η, hη, he⟩ := exists_sign_cyclicTriple hc ha hb hca hab hs hsgn (h'.frame 0) A
        (h'.frame 2) hcb ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩ hLc hUb ⟨0, by decide, rfl⟩
        ⟨1, by decide, rfl⟩ C B hbc hUa hLb hLa hUc hy
      obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
      exact ⟨u, he⟩
    · exact ⟨1, fun v x ψ J r β hr => (hy (mem_inter_of_isOverTriangle hr).2.2).elim⟩
  choose ε hε using h₁
  choose ε' hε' using h₂
  exact ⟨ε, ε', fun x y v => hε v x y, fun v x y => hε' y v x⟩

end RefinedNotions.SignedNaturality

end
