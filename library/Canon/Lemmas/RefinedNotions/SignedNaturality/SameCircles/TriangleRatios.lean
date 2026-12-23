/-
Orientations of triangles on three tori for other names of the tori.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.SidedRatio

/-!
# Triangles of the same tori

The comparison of two orientations of the triangles of a sided triple, where the second one is given
for sets that are the three tori under other names, as those of other parametrisations of the same
circles.

## Main definitions

* `RefinedNotions.SignedNaturality.TamedOrientation`,
  `RefinedNotions.SignedNaturality.TamedTriangleOrientation`: orientations for all tamed structures.

## Main results

* `RefinedNotions.SignedNaturality.exists_sign_eq_of_eq`: the signs of the classes.
* `RefinedNotions.SignedNaturality.triangleSign_eq_mul_of_eq`: the signs of one triangle.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence Supplements.TriangleRatio
open FarFloer.Signs (IsTamedTriangleFamily)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The degree for fewer families. -/
theorem _root_.FarFloer.ContactIndependence.IsTriangleDegree.restrict {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
    {𝒦 𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    {o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦} {oab : CoherentOrientation 𝒥ab Tα Tβ}
    {obc : CoherentOrientation 𝒥bc Tβ Tγ} {oac : CoherentOrientation 𝒥ac Tα Tγ}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {g : ↥(Tα ∩ Tβ) → ZMod 2}
    (h : IsTriangleDegree o oab obc oac Jab Jbc Jac g) (h𝒦 : 𝒦' ⊆ 𝒦) :
    IsTriangleDegree (o.restrict h𝒦) oab obc oac Jab Jbc Jac g where
  of_framing := h.of_framing
  incoming _ _ _ _ φ ψ K r' r b' b R hJ hK := h.incoming φ ψ K r' r b' b R hJ (h𝒦 hK)
  outgoing _ _ _ _ ψ φ K r r' b b' R hJ hK := h.outgoing ψ φ K r r' b b' R hJ (h𝒦 hK)
  corner _ _ _ _ ψ φ K r r' b b' R hJ hK := h.corner _ ψ φ K r r' b b' R hJ (h𝒦 hK)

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

section Equal

variable {T₁ T₂ T₃ : Set (SymmetricProductSpace D.Surface D.d)}

variable (D) in
/-- The orientations of discs between two tori for all tamed paths. -/
abbrev TamedOrientation (T T' : Set (SymmetricProductSpace D.Surface D.d)) :=
  CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) | IsTamedPath T T' J} T T'

variable (D) in
/-- The orientations of the triangles of three tori for all tamed families. -/
abbrev TamedTriangleOrientation (T T' T'' : Set (SymmetricProductSpace D.Surface D.d)) :=
  TriangleDeterminantOrientation T T' T'' {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) | IsTamedTriangleFamily T T' T'' K}

variable {oab : TamedOrientation D (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : TamedOrientation D (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : TamedOrientation D (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {o : TamedTriangleOrientation D (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l))}
  {oab' : TamedOrientation D T₁ T₂} {obc' : TamedOrientation D T₂ T₃}
  {oac' : TamedOrientation D T₁ T₃} {o' : TamedTriangleOrientation D T₁ T₂ T₃}
  {a : D.Generator i j → ZMod 2} {a' : ↥(T₁ ∩ T₂) → ZMod 2}

include hij hjl hil hab hbc hac hk hs hA hB hC in
/-- **The signs of the classes** where the second orientation is given under other names of the
three tori. -/
theorem exists_sign_eq_of_eq (ho : IsTriangleDegree o oab obc oac Jab Jbc Jac a)
    (ho' : IsTriangleDegree o' oab' obc' oac' Jab Jbc Jac a')
    (e₁ : T₁ = torus (range ∘ D.curve i)) (e₂ : T₂ = torus (range ∘ D.curve j))
    (e₃ : T₃ = torus (range ∘ D.curve l))
    (χ : TripleCharacter (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l))) (χ' : TripleCharacter T₁ T₂ T₃)
    (h₁ : ∀ ⦃x y : D.Generator i j⦄ (φ : D.DiscClass x y) ⦃x' y' : ↥(T₁ ∩ T₂)⦄
      (φ' : WhitneyClass T₁ T₂ x'.1 y'.1) J r b, IsTamedPath T₁ T₂ J → r.IsOver φ → r.IsOver φ' →
      b.IsFraming (r.operator J) (stripSections D.d) (stripTargets D.d) (stripForms D.d) →
        oab'.sign φ' J r b = (χ.ab φ * χ'.ab φ' : ℤˣ) * oab.sign φ J r b)
    (h₂ : ∀ ⦃x y : D.Generator j l⦄ (φ : D.DiscClass x y) ⦃x' y' : ↥(T₂ ∩ T₃)⦄
      (φ' : WhitneyClass T₂ T₃ x'.1 y'.1) J r b, IsTamedPath T₂ T₃ J → r.IsOver φ → r.IsOver φ' →
      b.IsFraming (r.operator J) (stripSections D.d) (stripTargets D.d) (stripForms D.d) →
        obc'.sign φ' J r b = (χ.bc φ * χ'.bc φ' : ℤˣ) * obc.sign φ J r b)
    (h₃ : ∀ ⦃x y : D.Generator i l⦄ (φ : D.DiscClass x y) ⦃x' y' : ↥(T₁ ∩ T₃)⦄
      (φ' : WhitneyClass T₁ T₃ x'.1 y'.1) J r b, IsTamedPath T₁ T₃ J → r.IsOver φ → r.IsOver φ' →
      b.IsFraming (r.operator J) (stripSections D.d) (stripTargets D.d) (stripForms D.d) →
        oac'.sign φ' J r b = (χ.ac φ * χ'.ac φ' : ℤˣ) * oac.sign φ J r b)
    {g : D.Generator j l → ℤˣ} (hg : FloerTheory.TriangleSystems.IsIndexParity
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) Jbc g) :
    ∃ κ : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ (ψ : D.TriClass x y v) (x' : ↥(T₁ ∩ T₂))
      (y' : ↥(T₂ ∩ T₃)) (v' : ↥(T₁ ∩ T₃)) (ψ' : TriangleClass T₁ T₂ T₃ x'.1 y'.1 v'.1),
      x'.1 = x.1 → y'.1 = y.1 → v'.1 = v.1 → ∀ K ∈ families Δ i j l Jab Jbc Jac,
      ∀ r, IsOverTriangle r K ψ → IsOverTriangle r K ψ' → ∀ b : StripBorder D.d,
        b.IsFraming (triangleOperator r K) (triangleSections D.d) (triangleTargets D.d)
          (triangleForms D.d) →
        o'.sign ψ' K r b = (κ * (χ.triangle ψ * χ'.triangle ψ') * g y ^ (a' x' - a x).val : ℤˣ) *
          o.sign ψ K r b := by
  subst e₁ e₂ e₃
  have h𝒦 : families Δ i j l Jab Jbc Jac ⊆ {K | IsTamedTriangleFamily (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} :=
    fun K => isTamedTriangleFamily_of_mem Δ
  have hJab := StatementNotions.isTamedPath_of_mem Δ hij hab
  have hJbc := StatementNotions.isTamedPath_of_mem Δ hjl hbc
  have hJac := StatementNotions.isTamedPath_of_mem Δ hil hac
  obtain ⟨κ, h⟩ := exists_sign_eq_of_split hij hjl hil hab hbc hac hJab hJbc hJab hJbc hk hA hB hC
    (χ.mul χ') (fun x' _ x _ φ r b hr hb => h₁ φ φ _ r b hJab hr hr hb)
    (fun x' _ x _ φ r b hr hb => h₂ φ φ _ r b hJbc hr hr hb) hg (hs.trans le_sup_right)
    (ho.restrict h𝒦) (ho'.restrict h𝒦) hJac hJac
    fun x' _ x _ φ r b hr hb => h₃ φ φ _ r b hJac hr hr hb
  refine ⟨κ, fun x hx y hy v hv ψ x' y' v' ψ' ex ey ev K hK r hr hr' b hb => ?_⟩
  obtain rfl : x' = x := Subtype.ext ex
  obtain rfl : y' = y := Subtype.ext ey
  obtain rfl : v' = v := Subtype.ext ev
  obtain ⟨⟨u, hu, rfl, hmap⟩, -⟩ := id hr'
  obtain rfl := FarFloer.Signs.eq_mk_of_map_eq hr hu hmap
  refine (h x' hx y' hy v' hv _ K hK r hr b hb).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) ?_)
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

end Equal

/-- **The sign of a triangle** where the second orientation is given under other names of the three
tori. -/
theorem triangleSign_eq_mul_of_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {T₁ T₂ T₃ T₁' T₂' T₃' : Set X} {oab : CoherentOrientation 𝒥ab T₁ T₂}
    {obc : CoherentOrientation 𝒥bc T₂ T₃} {oac : CoherentOrientation 𝒥ac T₁ T₃}
    {oab' : CoherentOrientation 𝒥ab' T₁' T₂'} {obc' : CoherentOrientation 𝒥bc' T₂' T₃'}
    {oac' : CoherentOrientation 𝒥ac' T₁' T₃'}
    {J₁ J₂ J₃ J₁' J₂' J₃' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {𝒦 𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(T₁ ∩ T₂)} {G' : Set ↥(T₁' ∩ T₂')}
    (O : TriangleOrientation oab obc oac J₁ J₂ J₃ 𝒦 G)
    (O' : TriangleOrientation oab' obc' oac' J₁' J₂' J₃' 𝒦' G') (e₁ : T₁' = T₁) (e₂ : T₂' = T₂)
    (e₃ : T₃' = T₃) {x : ↥(T₁ ∩ T₂)} {y : ↥(T₂ ∩ T₃)} {v : ↥(T₁ ∩ T₃)} {x' : ↥(T₁' ∩ T₂')}
    {y' : ↥(T₂' ∩ T₃')} {v' : ↥(T₁' ∩ T₃')} (hx : x'.1 = x.1) (hy : y'.1 = y.1) (hv : v'.1 = v.1)
    {ψ : TriangleClass T₁ T₂ T₃ x.1 y.1 v.1} {ψ' : TriangleClass T₁' T₂' T₃' x'.1 y'.1 v'.1}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : K ∈ 𝒦) (hK' : K ∈ 𝒦')
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hu' : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ') {ε : ℤˣ}
    (h : ∀ r, IsOverTriangle r K ψ → IsOverTriangle r K ψ' → ∀ b : StripBorder d,
      b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) → O'.sign ψ' K r b = ε * O.sign ψ K r b) :
    O'.triangleSign K ψ' u = ε * O.triangleSign K ψ u := by
  subst e₁ e₂ e₃
  obtain rfl : x' = x := Subtype.ext hx
  obtain rfl : y' = y := Subtype.ext hy
  obtain rfl : v' = v := Subtype.ext hv
  obtain rfl : ψ' = ψ := by
    obtain ⟨_, rfl, -⟩ := hu
    obtain ⟨_, rfl, -⟩ := hu'
    rfl
  by_cases hs : ∃ c, O.HasTriangleSign K ψ' u c
  · obtain ⟨_, hs⟩ := hs
    obtain ⟨-, hu, r, b, hr, hm, hl, h0, h0', hb, rfl⟩ := id hs
    rw [O.triangleSign_eq hs,
      O'.triangleSign_eq ⟨hK', hu, r, b, hr, hm, hl, h0, h0', hb, h r hr hr b hb⟩]
  · rw [O.triangleSign_eq_zero (not_exists.1 hs), mul_zero, O'.triangleSign_eq_zero]
    rintro _ ⟨-, hu, r, b, hr, hm, hl, h0, h0', hb, -⟩
    exact hs ⟨_, hK, hu, r, b, hr, hm, hl, h0, h0', hb, rfl⟩

end RefinedNotions.SignedNaturality

end
