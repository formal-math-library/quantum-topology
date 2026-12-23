/-
The centred value of a geometric surgery.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSurgeryPath
import Canon.Lemmas.SeibergWitten.TorsionSide.SeriesMatch

/-!
# The value of a homology `S¹ × S²` given by a surgery

An integral surgery along a link is a chain of fillings from the complement of the link, with
classes minus the values on the meridians at the cores.  If centred bands lead from that
complement, in whatever coordinates of its tori, to a piece with the centred value of the exterior
of a closed braid, up to a sign, then with the torsions the values of the surgered manifold are
those of its Alexander polynomial, and for any first Betti number the series along a class is,
up to a signed power of `T`, the image of the torsion.

## Main results

* `SeibergWitten.TorsionSide.BraidExteriors.exists_centred_value_mul_eq_of_geometric_surgery`
* `SeibergWitten.TorsionSide.BraidExteriors.exists_mul_doubledSeries_eq_of_geometric_surgery`
* `SeibergWitten.TorsionSide.BraidExteriors.exists_coeff_value_eq_sum_of_geometric_surgery`
-/

open scoped Manifold ContDiff LaurentPolynomial
open GroupRing AddMonoidAlgebra Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [PathConnectedSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Link (𝓡 3) Y (n + 1)} {T : Tube L} {g : Y → M}

/-- **The centred value of a geometric surgery**: times the factors of the cores and of the cable
it is `±` the Conway polynomial times the value at the unknot. -/
theorem BraidExteriors.exists_centred_value_mul_eq_of_geometric_surgery {K : Comparison}
    (hK : K.Restricts) {J : Valuation (geometricSystem K)} (B : BraidExteriors J)
    {Z : Centring (geometricSystem K)} {m : ℕ} (β : Braid.BraidGroup (m + 1))
    (hc : B.centre ⟨m + 1, β⟩ = Z.centre (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩))
    (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) (b : K.Base (closedPiece oM))
    (μ : Fin (n + 1) → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ))))
    (c : (closedPiece oM).H →+ ℤ)
    (hcμ : ∀ i, c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0)
    {cable : List ℤ} (hcable₀ : ∀ l ∈ cable, l ≠ 0)
    (hband : ∀ (φ : Fin (n + 1) → TorusDiffeomorph), (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece T oY).reparam φ).carrier, M)), (∀ y, i₀ y = g y.1) →
      ∀ b₀ : K.Base ((linkPiece T oY).reparam φ),
        ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
          (q : CablePath J (K.piece ((linkPiece T oY).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN cable),
          q.IsCentred Z ∧ ∃ ν : ℤˣ, Z.value J (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩) =
            HahnSeries.single 0 (ν : ℤ) * Z.value J N cN) :
    (closedPiece oM).IsAdmissible c ∧
      (∀ a ∈ (List.ofFn fun i => -c ((closedPiece oM).classMap
        (integralH1.map (μ i) integralH1.circleGenerator))) ++ cable, a ≠ 0) ∧
      ∃ σ : ℤˣ, (((List.ofFn fun i => -c ((closedPiece oM).classMap
        (integralH1.map (μ i) integralH1.circleGenerator))) ++ cable).map Centring.factor).prod *
          Z.value J (K.piece (closedPiece oM) b) c =
        HahnSeries.single 0 (σ : ℤ) * (B.normalized ⟨1, 1⟩ * Polynomial.aeval
          (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
            (Burau.conwayPolynomial β)) := by
  obtain ⟨φ, hφ, i₀, hi₀, b₀, p, hincl, hcores, hadm⟩ := exists_fillPath_surgery K hK hg b μ hμ
  have hL : (geometricSystem K).IsAdmissible (K.piece _ b₀) (c.comp p.incl) := hadm c hcμ
  obtain ⟨N, cN, q, hq, ν, hν⟩ := hband φ hφ i₀ hi₀ b₀
  have hL' : (geometricSystem K).IsAdmissible (K.piece _ b₀)
      (c.comp (TorusManifold.mapH i₀)) := hincl ▸ hL
  obtain ⟨σ₁, h₁⟩ := Centring.exists_value_mul_eq (Z := Z) (J := J) p c hL
  obtain ⟨σ₂, h₂⟩ := q.exists_value_eq hL' hq
  have hlist : p.cores.map c = List.ofFn fun i => -c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) := by
    rw [hcores, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => map_neg c _)
  have hnorm : B.normalized ⟨m + 1, β⟩ = HahnSeries.single 0 (B.sign ⟨m + 1, β⟩ : ℤ) *
      Z.value J (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩) := by
    rw [normalized, Centring.value, hc, ← mul_assoc, HahnSeries.single_mul_single, zero_add,
      mul_one]
  have hX : ((p.cores.map c ++ cable).map Centring.factor).prod *
      Z.value J (K.piece (closedPiece oM) b) c =
      HahnSeries.single 0 ((B.sign ⟨m + 1, β⟩ * (ν * (σ₂ * σ₁)) : ℤˣ) : ℤ) *
        (B.normalized ⟨1, 1⟩ * Polynomial.aeval
          (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
            (Burau.conwayPolynomial β)) := by
    have h₁' : Z.value J (K.piece _ b₀) (c.comp (TorusManifold.mapH i₀)) =
        HahnSeries.single 0 (σ₁ : ℤ) * (((p.cores.map c).map Centring.factor).prod *
          Z.value J (K.piece (closedPiece oM) b) c) := by
      erw [List.map_map]
      exact hincl ▸ h₁
    rw [← B.normalized_eq_mul_conwayPolynomial, hnorm, hν, h₂, h₁', List.map_append,
      List.prod_append]
    have key : HahnSeries.single 0 ((B.sign ⟨m + 1, β⟩ * (ν * (σ₂ * σ₁)) : ℤˣ) : ℤ) *
        (HahnSeries.single 0 (B.sign ⟨m + 1, β⟩ : ℤ) * (HahnSeries.single 0 (ν : ℤ) *
          (HahnSeries.single 0 (σ₂ : ℤ) * HahnSeries.single 0 (σ₁ : ℤ)))) =
        (1 : LaurentSeries ℤ) := by
      simp only [HahnSeries.single_mul_single, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        add_zero]
      rfl
    linear_combination -((cable.map Centring.factor).prod *
      ((p.cores.map c).map Centring.factor).prod *
        Z.value J (K.piece (closedPiece oM) b) c) * key
  refine ⟨((p.isAdmissible_comp_iff c).1 hL).1, fun a ha => ?_, _, hlist ▸ hX⟩
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact fun h => hcμ i (neg_eq_zero.1 h)
  · exact hcable₀ a ha

/-- **The value of a homology `S¹ × S²` from a geometric surgery**: the term of degree `j` is
`± ∑ k a_{k-j}`, with `a` the coefficients of the Alexander polynomial. -/
theorem BraidExteriors.exists_coeff_value_eq_sum_of_geometric_surgery {K : Comparison}
    (hK : K.Restricts) {J : Valuation (geometricSystem K)} (B : BraidExteriors J)
    {Z : Centring (geometricSystem K)} {m : ℕ} (β : Braid.BraidGroup (m + 1))
    (hc : B.centre ⟨m + 1, β⟩ = Z.centre (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩))
    (hc₁ : B.centre ⟨1, 1⟩ = Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) {b₁ : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) (b : K.Base (closedPiece oM))
    (μ : Fin (n + 1) → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ))))
    (c : (closedPiece oM).H →+ ℤ)
    (hcμ : ∀ i, c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0)
    {cable : List ℤ} (hcable₀ : ∀ l ∈ cable, l ≠ 0)
    (hband : ∀ (φ : Fin (n + 1) → TorusDiffeomorph), (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece T oY).reparam φ).carrier, M)), (∀ y, i₀ y = g y.1) →
      ∀ b₀ : K.Base ((linkPiece T oY).reparam φ),
        ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
          (q : CablePath J (K.piece ((linkPiece T oY).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN cable),
          q.IsCentred Z ∧ ∃ ν : ℤˣ, Z.value J (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩) =
            HahnSeries.single 0 (ν : ℤ) * Z.value J N cN)
    {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ) (hΔ₀ : Δ ≠ 0)
    {F : Type*} [CommRing F] [IsDomain F] (θ : ℤ[T;T⁻¹] →+* F) (hθ : Function.Injective θ)
    {τA τL τM : F}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (LaurentPolynomial.T 1) - 1) =
      ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator (List.ofFn fun i => -c ((closedPiece oM).classMap
        (integralH1.map (μ i) integralH1.circleGenerator)))) =
        ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * τL)
    (hτM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (LaurentPolynomial.T 1) - 1) ^ 2 =
      ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * θ Δ) :
    ∃ σ : ℤˣ, ∀ j : ℤ, (Z.value J (K.piece (closedPiece oM) b) c).coeff (2 * j) =
      σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j) := by
  obtain ⟨hM, hne, σ₀, hX⟩ := B.exists_centred_value_mul_eq_of_geometric_surgery
    hK β hc hg b μ hμ c hcμ hcable₀ hband
  obtain ⟨ε₀, hN⟩ := B.exists_normalized_unknot_mul_factor_eq hc₁ hsolid hcentre
  exact Centring.exists_coeff_value_eq_sum_of_torsion hM θ hθ β hne hΔ hΔ₀ hA hcable hsurg hτM
    hN hX

/-- **The series of a geometric surgery against its torsion**: if `τM s = x`, the series along
the class times `s` is, in `T` and up to a signed power of it and a common factor, `x`. -/
theorem BraidExteriors.exists_mul_doubledSeries_eq_of_geometric_surgery {K : Comparison}
    (hK : K.Restricts) {J : Valuation (geometricSystem K)} (B : BraidExteriors J)
    {Z : Centring (geometricSystem K)} {m : ℕ} (β : Braid.BraidGroup (m + 1))
    (hc : B.centre ⟨m + 1, β⟩ = Z.centre (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩))
    (hc₁ : B.centre ⟨1, 1⟩ = Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) {b₁ : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) (b : K.Base (closedPiece oM))
    (μ : Fin (n + 1) → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ))))
    (c : (closedPiece oM).H →+ ℤ)
    (hcμ : ∀ i, c ((closedPiece oM).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0)
    {cable : List ℤ} (hcable₀ : ∀ l ∈ cable, l ≠ 0)
    (hband : ∀ (φ : Fin (n + 1) → TorusDiffeomorph), (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece T oY).reparam φ).carrier, M)), (∀ y, i₀ y = g y.1) →
      ∀ b₀ : K.Base ((linkPiece T oY).reparam φ),
        ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
          (q : CablePath J (K.piece ((linkPiece T oY).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN cable),
          q.IsCentred Z ∧ ∃ ν : ℤˣ, Z.value J (B.piece ⟨m + 1, β⟩) (B.cls ⟨m + 1, β⟩) =
            HahnSeries.single 0 (ν : ℤ) * Z.value J N cN)
    {F : Type*} [CommRing F] [IsDomain F] (θ : ℤ[T;T⁻¹] →+* F) (hθ : Function.Injective θ)
    {τA τL τM : F}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (LaurentPolynomial.T 1) - 1) =
      ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator (List.ofFn fun i => -c ((closedPiece oM).classMap
        (integralH1.map (μ i) integralH1.circleGenerator)))) =
        ((ε : ℤ) : F) * θ (LaurentPolynomial.T k) * τL)
    {s x : ℤ[T;T⁻¹]} (hτM : τM * θ s = θ x) :
    (closedPiece oM).IsAdmissible c ∧ ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      P * (doubleHom s * doubledSeries (J.valueAlong (K.piece (closedPiece oM) b) c)) =
        HahnSeries.single k (σ : ℤ) * (P * doubleHom x) := by
  obtain ⟨hM, hne, σ₀, hX⟩ := B.exists_centred_value_mul_eq_of_geometric_surgery
    hK β hc hg b μ hμ c hcμ hcable₀ hband
  obtain ⟨ε₀, hN⟩ := B.exists_normalized_unknot_mul_factor_eq hc₁ hsolid hcentre
  exact ⟨hM, exists_mul_doubledSeries_eq_of_torsion θ hθ β hne hA hcable hsurg hτM hN hX⟩

end SeibergWitten.TorsionSide

end
