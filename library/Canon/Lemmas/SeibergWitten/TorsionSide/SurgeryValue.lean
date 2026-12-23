import Canon.Lemmas.SeibergWitten.TorsionSide.BraidSkein
import Canon.Lemmas.SeibergWitten.TorsionSide.Expanded

/-!
# The value of a surgery through the cable of its link

A manifold obtained by surgery on a link is reached from the exterior of the link by fillings,
and the exterior of a cable of the link by gluing pieces whose values are signed translates of
products of factors `t ^ l - 1`.  So the value of the manifold along a class, times the product of the
`t ^ a - 1` over the classes `a` of the cores and the factors of the cable, is up to a unit the
value of the cable exterior, which for the closure of a braid is the Conway polynomial.

* `SeibergWitten.TorsionSide.FillPath`, `SeibergWitten.TorsionSide.CablePath`: the two chains.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_value_mul_eq_conwayPolynomial`: the formula.
-/

open GroupRing AddMonoidAlgebra

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- A chain of fillings from a piece to another. -/
inductive FillPath (𝒯 : TorusSystem.{u, v, w}) : 𝒯.Piece → 𝒯.Piece → Type (max u w)
  /-- No filling. -/
  | refl (M : 𝒯.Piece) : FillPath 𝒯 M M
  /-- A filling followed by a chain. -/
  | cons {E E' M : 𝒯.Piece} (f : 𝒯.Filling E E') (p : FillPath 𝒯 E' M) : FillPath 𝒯 E M

namespace FillPath

/-- The map on homology of a chain of fillings. -/
def incl : ∀ {E M : 𝒯.Piece}, FillPath 𝒯 E M → (𝒯.H E →+ 𝒯.H M)
  | _, _, refl M => AddMonoidHom.id (𝒯.H M)
  | _, _, cons f p => p.incl.comp (𝒯.fillIncl f)

/-- The classes of the cores of a chain of fillings in the last piece. -/
def cores : ∀ {E M : 𝒯.Piece}, FillPath 𝒯 E M → List (𝒯.H M)
  | _, _, refl _ => []
  | _, _, cons f p => p.incl (𝒯.core f) :: p.cores

/-- **Chains of fillings**: the value before filling is a unit times the product of the
`t ^ a - 1` times the value afterwards, none of the `a` being zero. -/
theorem exists_valueAlong_eq {J : Valuation 𝒯} {E M : 𝒯.Piece} (p : FillPath 𝒯 E M)
    (c : 𝒯.H M →+ ℤ) (h : 𝒯.IsAdmissible E (c.comp p.incl)) :
    𝒯.IsAdmissible M c ∧ (∀ g ∈ p.cores, c g ≠ 0) ∧ ∃ (s : ℤ) (σ : ℤˣ),
      J.valueAlong E (c.comp p.incl) =
        seriesAction (single s (σ : ℤ) * listDenominator (p.cores.map c))
          (J.valueAlong M c) := by
  induction p with
  | refl M =>
    exact ⟨by simpa [incl] using h, by simp [cores], 0, 1, by
      simp [incl, cores, listDenominator, AddMonoidAlgebra.one_def.symm]⟩
  | cons f p ih =>
    have h' : 𝒯.IsAdmissible _ ((c.comp p.incl).comp (𝒯.fillIncl f)) := h
    obtain ⟨hE', hcore⟩ := (𝒯.isAdmissible_fill f (c.comp p.incl)).1 h'
    obtain ⟨hM, hcores, s, σ, hv⟩ := ih c hE'
    refine ⟨hM, List.forall_mem_cons.2 ⟨hcore, hcores⟩,
      c (p.incl (𝒯.fillShift f)) + s, 𝒯.fillSign f * σ, ?_⟩
    have h1 := Valuation.valueAlong_of_fill (J := J) f (c := c.comp p.incl)
      (φ := (c.comp p.incl).comp (𝒯.fillIncl f)) rfl h'
    rw [hv, ← Module.End.mul_apply, ← map_mul] at h1
    refine h1.trans ?_
    rw [show (cons f p).cores = p.incl (𝒯.core f) :: p.cores from rfl, List.map_cons,
      listDenominator_cons, Units.val_mul, ← single_mul_single]
    simp only [AddMonoidHom.comp_apply]
    congr 2
    ring

end FillPath

/-- A chain of gluings, to a piece with a class, of pieces whose values are signed translates of
products of factors `t ^ l - 1`, with the exponents `l` of all of them. -/
inductive CablePath (J : Valuation 𝒯) :
    (E : 𝒯.Piece) → (𝒯.H E →+ ℤ) → (M : 𝒯.Piece) → (𝒯.H M →+ ℤ) → List ℤ → Type (max u v w)
  /-- No gluing. -/
  | refl (M : 𝒯.Piece) (c : 𝒯.H M →+ ℤ) : CablePath J M c M c []
  /-- One more gluing. -/
  | snoc {E M P N : 𝒯.Piece} {cE : 𝒯.H E →+ ℤ} {cN : 𝒯.H N →+ ℤ} {m k : List ℤ}
      (f : 𝒯.Gluing M P N) (p : CablePath J E cE M (cN.comp (𝒯.incl₁ f)) m)
      (hP : 𝒯.IsAdmissible P (cN.comp (𝒯.incl₂ f))) (b : ℤ) (ε : ℤˣ)
      (hb : J.valueAlong P (cN.comp (𝒯.incl₂ f)) =
        ⇑(single b (ε : ℤ) * listDenominator k : AddMonoidAlgebra ℤ ℤ).coeff) :
      CablePath J E cE N cN (m ++ k)

namespace CablePath

/-- **Chains of gluings**: the value of the last piece is a unit times the factors `t ^ l - 1`
times that of the first. -/
theorem exists_valueAlong_eq {J : Valuation 𝒯} {E M : 𝒯.Piece} {cE : 𝒯.H E →+ ℤ}
    {cM : 𝒯.H M →+ ℤ} {m : List ℤ} (p : CablePath J E cE M cM m) (h : 𝒯.IsAdmissible E cE) :
    𝒯.IsAdmissible M cM ∧ ∃ (s : ℤ) (σ : ℤˣ), J.valueAlong M cM =
      seriesAction (single s (σ : ℤ) * listDenominator m)
        (J.valueAlong E cE) := by
  induction p with
  | refl c => exact ⟨h, 0, 1, by simp [listDenominator, AddMonoidAlgebra.one_def.symm]⟩
  | @snoc M P N cE cN m k f p hP b ε hb ih =>
    obtain ⟨hM, s, σ, hv⟩ := ih h
    refine ⟨𝒯.isAdmissible_glue f cN hM hP,
      cN (𝒯.glueShift f) + b + s, 𝒯.glueSign f * ε * σ, ?_⟩
    rw [Valuation.valueAlong_of_glue f cN hM hP hb, hv, ← Module.End.mul_apply, ← map_mul,
      listDenominator_append, Units.val_mul, Units.val_mul,
      ← single_mul_single, ← single_mul_single]
    congr 2
    ring

end CablePath

namespace BraidExteriors

open Burau

/-- **The value of a surgery**: if the exterior `L` of a link is filled to `M`, with the class of
`M` positive on the cores, and glued to the exterior of the closure of a braid `β` by pieces worth
`± t ^ b ∏ (t ^ l - 1)`, the value of `M` times the product of the `t ^ a - 1` and the
`t ^ l - 1` is a unit times the Conway polynomial of `β` times the value on the unknot. -/
theorem exists_value_mul_eq_conwayPolynomial {J : Valuation 𝒯} (B : BraidExteriors J) {n : ℕ}
    (β : Braid.BraidGroup (n + 1)) {L M : 𝒯.Piece} {c : 𝒯.H M →+ ℤ} {m : List ℤ}
    (p : FillPath 𝒯 L M) (hL : 𝒯.IsAdmissible L (c.comp p.incl))
    (q : CablePath J L (c.comp p.incl) (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩) m) :
    (∀ g ∈ p.cores, c g ≠ 0) ∧ ∃ (s : ℤ) (σ : ℤˣ),
      doubleHom (listDenominator (p.cores.map c ++ m)) *
          doubledSeries (J.valueAlong M c) =
        HahnSeries.single s (σ : ℤ) * (B.normalized ⟨1, 1⟩ *
          Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
            (conwayPolynomial β)) := by
  obtain ⟨hM, hcores, s₁, σ₁, h₁⟩ := p.exists_valueAlong_eq (J := J) c hL
  obtain ⟨-, s₂, σ₂, h₂⟩ := q.exists_valueAlong_eq hL
  rw [h₁, ← Module.End.mul_apply, ← map_mul] at h₂
  refine ⟨hcores, -(B.centre ⟨n + 1, β⟩ + 2 * (s₂ + s₁)), B.sign ⟨n + 1, β⟩ * (σ₂ * σ₁), ?_⟩
  rw [← B.normalized_eq_mul_conwayPolynomial, normalized, h₂,
    doubledSeries_seriesAction (J.isFiniteBelow_valueAlong hM), listDenominator_append, map_mul,
    map_mul, map_mul, map_mul, doubleHom_single, doubleHom_single]
  have key : HahnSeries.single (-(B.centre ⟨n + 1, β⟩ + 2 * (s₂ + s₁)))
      ((B.sign ⟨n + 1, β⟩ * (σ₂ * σ₁) : ℤˣ) : ℤ) *
      (HahnSeries.single (B.centre ⟨n + 1, β⟩) (B.sign ⟨n + 1, β⟩ : ℤ) *
        (HahnSeries.single (2 * s₂) (σ₂ : ℤ) * HahnSeries.single (2 * s₁) (σ₁ : ℤ))) = 1 := by
    simp only [HahnSeries.single_mul_single, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [show -(B.centre ⟨n + 1, β⟩ + 2 * (s₂ + s₁)) +
      (B.centre ⟨n + 1, β⟩ + (2 * s₂ + 2 * s₁)) = 0 by ring]
    rfl
  linear_combination -(doubleHom (listDenominator (p.cores.map c)) *
    doubleHom (listDenominator m) * doubledSeries (J.valueAlong M c)) * key

end BraidExteriors

end SeibergWitten.TorsionSide
