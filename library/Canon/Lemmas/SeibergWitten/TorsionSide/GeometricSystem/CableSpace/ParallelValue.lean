/-
The polynomial of the parallels of a link along a class and the Conway polynomial of a cable.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.SurgeryBands

/-!
# The polynomial of the parallels along a class

Let `z` be the series of the complement of a link times the factors `λ i - 1` of the parallels and
let a class `c` be `a i ≥ 1` on the meridians and `l i ≠ 0` on the parallels, on a piece whose
centre is `c m`.  Centred bands lead to the exterior of a closed braid of the cable, so in
`T = t^{1/2}`, with no power of `T` left open, the image of `z` along `c` is the Conway polynomial
of the cable at `T - T⁻¹`, up to the factors `T ^ l - T ^ (-l)` and a sign.

## Main results

* `SeibergWitten.TorsionSide.BraidExteriors.exists_parallel_conway_eq`: the equation.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst)
open LaurentPolynomial (T)

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A Laurent polynomial is determined by its series. -/
theorem seriesHom_injective : Function.Injective seriesHom := by
  have h : ∀ (p : ℤ[T;T⁻¹]) (n : ℤ), (seriesHom p).coeff n = p.coeff n := fun p n => by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single a r =>
      rw [seriesHom_single, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hna : n = a <;> simp [hna, Ne.symm]
  exact fun p q hpq => AddMonoidAlgebra.ext (Finsupp.ext fun n => by rw [← h, ← h, hpq])

attribute [local instance] TorusSystem.addCommGroupH

universe u v w

variable {𝒯 : TorusSystem.{u, v, w}}

/-- The centred value times the factors `T ^ l - T ^ (-l)` of classes `g i` whose factors `g i - 1`
carry the series to a polynomial. -/
theorem Centring.prod_factor_mul_value_eq {Z : Centring 𝒯} {J : Valuation 𝒯} {E : 𝒯.Piece}
    {φ : 𝒯.H E →+ ℤ} {ι : Type*} [Fintype ι] (g : ι → 𝒯.H E) {z : AddMonoidAlgebra ℤ (𝒯.H E)}
    (hfin : IsFiniteBelow φ (J.series E φ))
    (hz : seriesAction (∏ i, (single (g i) 1 - 1)) (J.series E φ) = ⇑z.coeff) :
    (∏ i, factor (φ (g i))) * Z.value J E φ =
      HahnSeries.single (Z.centre E φ - ∑ i, φ (g i)) 1 * doubleHom (mapDomain φ z) := by
  have hfin' : IsFiniteBelow ((AddMonoidHom.id ℤ).comp φ) (J.series E φ) := by
    simpa using hfin
  have h := congrArg doubledSeries (congrArg (mapSeries φ) hz)
  rw [mapSeries_seriesAction hfin', mapSeries_coeff, doubledSeries_coeff,
    doubledSeries_seriesAction (f := mapSeries φ (J.series E φ))
      (IsFiniteBelow.mapSeries (π := φ) (ψ := AddMonoidHom.id ℤ) hfin'),
    ← mapDomainRingHom_apply ℤ φ, map_prod, map_prod] at h
  have hf : ∀ i, doubleHom (mapDomainRingHom ℤ φ (single (g i) 1 - 1)) =
      HahnSeries.single (φ (g i)) 1 * factor (φ (g i)) := fun i => by
    rw [map_sub, map_one, map_sub, map_one, mapDomainRingHom_apply, mapDomain_single,
      doubleHom_single, factor, mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      mul_one, two_mul, add_neg_cancel]
    rfl
  simp only [hf, Finset.prod_mul_distrib] at h
  have hprod : ∀ s : Finset ι, (∏ i ∈ s, HahnSeries.single (φ (g i)) (1 : ℤ)) =
      HahnSeries.single (∑ i ∈ s, φ (g i)) 1 := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, HahnSeries.single_mul_single, mul_one]
  rw [hprod] at h
  rw [Centring.value, show J.valueAlong E φ = mapSeries φ (J.series E φ) from rfl, ← h]
  have key : HahnSeries.single (Z.centre E φ - ∑ i, φ (g i)) (1 : ℤ) *
      HahnSeries.single (∑ i, φ (g i)) 1 = HahnSeries.single (Z.centre E φ) 1 := by
    rw [HahnSeries.single_mul_single, mul_one, sub_add_cancel]
  linear_combination -((∏ i, factor (φ (g i))) * doubledSeries (mapSeries φ (J.series E φ))) * key

/-- The signs and the value of the unknot are moved to the other side. -/
private theorem mul_eq_of_signs {R : Type*} [CommRing R] {A N f e V W P Q S s ν s₁ s₂ : R}
    (hval : N * A = s * (ν * (s₁ * (s₂ * (Q * V))))) (hN : N * f = e) (he : e * e = 1)
    (hP : P * V = W) (hS : S * (s * (ν * (s₁ * s₂))) = e) : Q * f * W = S * (P * A) := by
  subst hP
  linear_combination (S * P * A) * he + (S * e * P * A) * hN - (S * e * P * f) * hval -
    (e * P * f * Q * V) * hS - (P * f * Q * V) * he

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

/-- **The polynomial of the parallels along a class** is the Conway polynomial of the cable. -/
theorem BraidExteriors.exists_parallel_conway_eq (B : BraidExteriors J)
    (hB : ∀ x, B.centre x = Z.centre (B.piece x) (B.cls x)) {b₁ : ℤ} {ε₁ : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b₁ (ε₁ : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
      [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
          K.IsGlueComparison b b₂ bM f s σ)
    (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff ∧
          Z.centre (K.piece P b) φ +
            (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M)
    (hexterior : ∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
      ∃ (bC : K.Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
        Z.value J (B.piece x) (B.cls x) = HahnSeries.single 0 (ν : ℤ) *
          Z.value J (K.piece (BraidClosure.exterior ⟨x, C⟩) bC)
            (BraidClosure.meridianClass ⟨x, C⟩))
    {n : ℕ} [NeZero n] {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (R : Tube L)
    (hR : R.PreservesOrientation (Manifold.sphereOrientation 3))
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (b : K.Base ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ))
    (m : (linkPiece R (Manifold.sphereOrientation 3)).H)
    (z : AddMonoidAlgebra ℤ (linkPiece R (Manifold.sphereOrientation 3)).H)
    {a : Fin n → ℕ} (ha : ∀ i, 1 ≤ a i) {l : Fin n → ℤ} (hl : ∀ i, l i ≠ 0)
    (c : (linkPiece R (Manifold.sphereOrientation 3)).H →+ ℤ)
    (hm : Z.centre (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c = c m)
    (hcm : ∀ i, c (R.pieceMeridian i) = a i)
    (hcp : ∀ i, c ((linkPiece R (Manifold.sphereOrientation 3)).classMap
      (integralH1.map ((linkPiece R (Manifold.sphereOrientation 3)).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator))) = l i)
    (hfin : IsFiniteBelow c
      (J.series (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c))
    (hz : seriesAction (∏ i : Fin n, (single ((linkPiece R (Manifold.sphereOrientation 3)).classMap
        (integralH1.map ((linkPiece R (Manifold.sphereOrientation 3)).torus i)
          (integralH1.map torusAxisFst integralH1.circleGenerator))) 1 - 1))
      (J.series (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c) = ⇑z.coeff)
    {r : ℕ} (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β)
    (hsame : (R.cableTube a).SameExterior C.tube) :
    ∃ σ : ℤˣ, (∏ i, (T (l i) - T (-l i)) ^ (a i - 1)) * (T 1 - T (-1)) *
        (T (c m - ∑ i, l i) * mapDomain (fun k : ℤ => 2 * k) (mapDomain c z)) =
      ((σ : ℤ) : ℤ[T;T⁻¹]) * ((∏ i, (T (l i) - T (-l i))) *
        Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Burau.conwayPolynomial β)) := by
  obtain ⟨L', S, ψ, bS, cS, q, hq, hS, hcS, hψ⟩ := exists_cablePath (J := J) (Z := Z) hglue hpants
    (a := a) (l := l) hl hR ha φ hφ b c hcm hcp
  obtain ⟨bC, ν, hν⟩ := hexterior ⟨r + 1, β⟩ C
  obtain ⟨σ₁, h₁⟩ := exists_value_eq_closure (J := J) (Z := Z) S hinv ⟨⟨r + 1, β⟩, C⟩
    (hS.trans hsame) ψ hψ bS bC cS hcS
  have hadm : ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).IsAdmissible c :=
    (TorusManifold.isAdmissible_reparam_iff (linkPiece R (Manifold.sphereOrientation 3)) φ c).2
      (R.isAdmissible_of_pieceMeridian c fun i => by
        rw [hcm]
        exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i))
  obtain ⟨σ₂, h₂⟩ := q.exists_value_eq hadm hq
  obtain ⟨ε₀, hN⟩ := B.exists_normalized_unknot_mul_factor_eq (hB _) hsolid hcentre
  have hn : B.normalized ⟨r + 1, β⟩ = HahnSeries.single 0 (B.sign ⟨r + 1, β⟩ : ℤ) *
      Z.value J (B.piece ⟨r + 1, β⟩) (B.cls ⟨r + 1, β⟩) := by
    rw [BraidExteriors.normalized, Centring.value, hB, ← mul_assoc, HahnSeries.single_mul_single,
      zero_add, mul_one]
  have hval := (B.normalized_eq_mul_conwayPolynomial r β).symm.trans hn
  rw [hν, h₁, h₂] at hval
  have hlist : ((List.ofFn fun i => List.replicate (a i - 1) (l i)).flatten.map
      Centring.factor).prod = ∏ i, Centring.factor (l i) ^ (a i - 1) := by
    simp [List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  rw [hlist] at hval
  have hkey : (∏ i, Centring.factor (l i)) *
      Z.value J (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c =
      HahnSeries.single (c m - ∑ i, l i) 1 * doubleHom (mapDomain c z) :=
    hm ▸ (congrArg (fun f : Fin n → ℤ => (∏ i, Centring.factor (f i)) *
      Z.value J (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c =
      HahnSeries.single (Z.centre
        (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) c - ∑ i, f i) 1 *
          doubleHom (mapDomain c z)) (funext hcp)).mp
      (Centring.prod_factor_mul_value_eq (Z := Z) (J := J)
        (E := K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b) (φ := c)
        (fun i : Fin n => (linkPiece R (Manifold.sphereOrientation 3)).classMap
          (integralH1.map ((linkPiece R (Manifold.sphereOrientation 3)).torus i)
            (integralH1.map torusAxisFst integralH1.circleGenerator))) hfin hz)
  refine ⟨B.sign ⟨r + 1, β⟩ * ν * σ₁ * σ₂ * ε₀, seriesHom_injective ?_⟩
  have hcast : ∀ v : ℤˣ, seriesHom ((v : ℤ) : ℤ[T;T⁻¹]) = HahnSeries.single 0 (v : ℤ) :=
    fun v => by rw [map_intCast, ← HahnSeries.single_zero_intCast]; rfl
  have hC : seriesHom (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Burau.conwayPolynomial β)) =
      Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
        (Burau.conwayPolynomial β) := by
    rw [← Polynomial.aeval_algHom_apply, seriesHom_sub 1]
    rfl
  simp only [map_mul, map_prod, map_pow, seriesHom_sub, hcast, hC, seriesHom_mapDomain_two]
  rw [show seriesHom (T (c m - ∑ i, l i)) = HahnSeries.single (c m - ∑ i, l i) 1 from
    seriesHom_single _ _]
  refine mul_eq_of_signs hval hN ?_ hkey ?_
  · rw [HahnSeries.single_mul_single, ← Units.val_mul, Int.units_mul_self]
    rfl
  · simp only [HahnSeries.single_mul_single, ← Units.val_mul, add_zero]
    congr 2
    calc B.sign ⟨r + 1, β⟩ * ν * σ₁ * σ₂ * ε₀ * (B.sign ⟨r + 1, β⟩ * (ν * (σ₁ * σ₂)))
        = (B.sign ⟨r + 1, β⟩ * B.sign ⟨r + 1, β⟩) * (ν * ν) * (σ₁ * σ₁) * (σ₂ * σ₂) * ε₀ := by
          ac_rfl
      _ = ε₀ := by simp [Int.units_mul_self]

end SeibergWitten.TorsionSide

end
