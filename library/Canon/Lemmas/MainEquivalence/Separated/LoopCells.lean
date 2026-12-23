import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.MainEquivalence.Nilpotency.LeviReduction
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Cells of loops with values in a field extension

Let `G` be a connected reductive group over an algebraically closed field `k` with a Borel subgroup
and a maximal torus, and let `E` be a field over `k`. A loop `g ∈ G(E((t)))` is `a t^x b` for arcs
`a`, `b` and a cocharacter `x`, where the constant term of `a` lies in the Borel subgroup, so in the
attractor of every dominant cocharacter. For every cocharacter `x` it is also the product of an arc
and a loop in the attractor of `x`.

## Main definitions

* `MainEquivalence.attractorPoints`: the points of the attractor of a cocharacter.

## Main results

* `MainEquivalence.exists_iwahori_extension`: the cells of the Iwahori subgroup.
* `MainEquivalence.exists_arc_mul_attractor`: the Iwasawa decomposition for a parabolic subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsTheory
open Multiplicative (ofAdd)
open scoped TensorProduct PowerSeries LaurentSeries

namespace MainEquivalence

section Attractor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ)

/-- The points of the attractor of a cocharacter of a torus. -/
def attractorPoints (R : Type u) [CommRing R] [Algebra k R] : Subgroup (Points k H R) :=
  (subgroupPoints (attractorIdeal (innerAction φ) l)).range

variable {φ l} {R : Type u} [CommRing R] [Algebra k R]

/-- The functions of the attractor vanish at its points. -/
theorem mem_attractorPoints {g : Points k H R} :
    g ∈ attractorPoints φ l R ↔ ∀ f ∈ attractorIdeal (innerAction φ) l, pointHom g f = 0 :=
  ⟨by rintro ⟨g, rfl⟩ f hf; exact subgroupPoints_vanish _ g hf, exists_subgroupPoints_eq _⟩

/-- Attractors are natural. -/
theorem pointsMap_mem_attractorPoints {S : Type u} [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S)
    {g : Points k H R} (hg : g ∈ attractorPoints φ l R) :
    pointsMap k H ψ g ∈ attractorPoints φ l S :=
  mem_attractorPoints.2 fun f hf =>
    (congrArg ψ (mem_attractorPoints.1 hg f hf)).trans (map_zero ψ)

/-- Attractors are closed. -/
theorem mem_attractorPoints_of_pointsMap {S : Type u} [CommRing S] [Algebra k S] {ψ : R →ₐ[k] S}
    (hψ : Function.Injective ψ) {g : Points k H R}
    (hg : pointsMap k H ψ g ∈ attractorPoints φ l S) : g ∈ attractorPoints φ l R :=
  mem_attractorPoints.2 fun f hf =>
    hψ ((mem_attractorPoints.1 hg f hf).trans (map_zero ψ).symm)

variable (φ l) in
/-- The torus lies in every attractor. -/
theorem torusPoint_mem_attractorPoints (t : Multiplicative Λ →* R) :
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) t ∈ attractorPoints φ l R := by
  refine mem_attractorPoints.2 fun f hf => (forall_fixedIdeal_iff (innerAction φ) l _).2
    (fun a => ?_) f (attractorIdeal_le_fixedIdeal _ l hf)
  have h : orbit (innerAction φ) l (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) t) =
      pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R))
        (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) t) := by
    change _ * _ * _⁻¹ = _
    rw [pointsMap_torusPoint, ← torusPoint_mul, mul_comm, torusPoint_mul, mul_inv_cancel_right]
  rw [h]
  rfl

variable {E : Type u} [Field E] [Algebra k E] [Algebra E R] [IsScalarTower k E R]
  {ι Y : Type*} [AddCommGroup Y] {D : CellDatum E (E ⊗[k] H) ι Λ Y}
  (hD : D.torus = extensionTorus E φ)

include hD

variable (l) in
/-- The torus lies in every attractor, over an extension of the field. -/
theorem tor_mem_attractorPoints (t : Multiplicative Λ →* R) :
    extensionPoints H E R (D.tor t) ∈ attractorPoints φ l R := by
  rw [CellDatum.tor, hD, extensionPoints_torusPoint]
  exact torusPoint_mem_attractorPoints φ l t

/-- The root points on whose root a cocharacter is not negative lie in its attractor. -/
theorem x_mem_attractorPoints {i : ι} (hi : 0 ≤ l (D.P.root i)) (r : R) :
    extensionPoints H E R (D.x i r) ∈ attractorPoints φ l R := by
  refine mem_attractorPoints.2 ((forall_attractorIdeal_iff (innerAction φ) l _).2 fun a => ?_)
  have h : orbit (innerAction φ) l (extensionPoints H E R (D.x i r)) =
      extensionPoints H E (LaurentPolynomial R) (D.x i (LaurentPolynomial.T (l (D.P.root i)) *
        algebraMap R (LaurentPolynomial R) r)) := by
    have h1 : pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R))
        (extensionPoints H E R (D.x i r)) =
        extensionPoints H E (LaurentPolynomial R) (D.x i (algebraMap R (LaurentPolynomial R) r)) :=
      (pointsMap_extensionPoints E (IsScalarTower.toAlgHom E R (LaurentPolynomial R)) _).symm.trans
        (congrArg _ (D.map_x _ i r))
    have h2 : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ)
        (SatakeTheory.Parabolic.cocharacterPoint l R) =
        extensionPoints H E (LaurentPolynomial R)
          (D.tor (SatakeTheory.Parabolic.cocharacterPoint l R)) := by
      rw [CellDatum.tor, hD, extensionPoints_torusPoint]
    change torusPoint _ _ * pointsMap k H _ _ * (torusPoint _ _)⁻¹ = _
    rw [h1, h2, ← map_inv, ← map_mul, ← map_mul, D.tor_x]
    rfl
  let q : Polynomial R := Polynomial.X ^ (l (D.P.root i)).toNat * Polynomial.C r
  have h3 : Polynomial.toLaurent q = LaurentPolynomial.T (l (D.P.root i)) *
      algebraMap R (LaurentPolynomial R) r := by
    rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, Int.toNat_of_nonneg hi]
    rfl
  refine ⟨pointHom (extensionPoints H E (Polynomial R) (D.x i q)) a, ?_⟩
  rw [h, ← h3]
  exact (DFunLike.congr_fun (congrArg (fun g => pointHom (extensionPoints H E _ g))
    (D.map_x (Polynomial.toLaurentAlg.restrictScalars E) i q)) a)

end Attractor

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] (E : Type u) [Field E] [Algebra k E]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- The roots and the big cell of a reductive group over an extension of the field. -/
theorem exists_extension_cellDatum :
    ∃ (ι : Type u) (_ : Finite ι) (D : CellDatum E (E ⊗[k] H) ι Λ (Λ →+ ℤ)) (b : D.P.Base),
      D.P.IsReduced ∧ D.torus = extensionTorus E P.torus ∧
      (∀ y, extensionPoints H E E⸨X⸩ (D.tpow (ofAdd y)) = loopTranslation P y E) ∧
      ∀ l, P.IsDominant l → ∀ i, b.IsPos i → 0 ≤ l (D.P.root i) := by
  obtain ⟨ι, _, D, b, F, htor, -, -, hred, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨D', hP, htor'⟩ := D.exists_extension E
  obtain ⟨P', torus', root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩ := D'
  obtain rfl : P' = D.P := hP
  obtain rfl : torus' = extensionTorus E D.torus := htor'
  let D' : CellDatum E (E ⊗[k] H) ι Λ (Λ →+ ℤ) :=
    ⟨_, _, root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨ι, inferInstance, D', b, hred, congrArg (extensionTorus E) htor, fun y => ?_,
    fun l hl i hi => hl _ (hpos ▸ Set.mem_image_of_mem _ hi)⟩
  rw [loopTranslation, cocharacterUnitPoint_eq_torusPoint P D hev htor]
  exact extensionPoints_torusPoint E D.torus _

variable {E}

include hH in
/-- **The cells of the Iwahori subgroup in the loops over an extension of the field.** -/
theorem exists_iwahori_extension (g : LoopGroup k H E) :
    ∃ (x : Λ →+ ℤ) (a b : ArcGroup k H E),
      g = ArcGroup.toLoopGroup k H E a * loopTranslation P x E * ArcGroup.toLoopGroup k H E b ∧
        ∀ l, P.IsDominant l → ∀ f ∈ attractorIdeal (innerAction P.torus) l,
          PowerSeries.constantCoeff (pointHom a f) = 0 := by
  obtain ⟨ι, _, D, b, _, hD, ht, hb⟩ := exists_extension_cellDatum P E hH
  have : Infinite E := .of_injective _ (algebraMap k E).injective
  let S : Subgroup (ArcGroup k H E) := ⨅ l : {l // P.IsDominant l},
    (attractorPoints P.torus l.1 E).comap (pointsMap k H (constantAlgHom k E))
  have hS (g : LoopGroup E (E ⊗[k] H) E) (hg : g ∈ (ArcGroup.toLoopGroup E (E ⊗[k] H) E).range)
      (h : ∀ l, P.IsDominant l → extensionPoints H E E⸨X⸩ g ∈ attractorPoints P.torus l E⸨X⸩) :
      extensionPoints H E E⸨X⸩ g ∈ S.map (ArcGroup.toLoopGroup k H E) := by
    obtain ⟨a, rfl⟩ := hg
    exact ⟨extensionPoints H E E⟦X⟧ a, Subgroup.mem_iInf.2 fun l =>
      pointsMap_mem_attractorPoints _ (mem_attractorPoints_of_pointsMap
        (ψ := LaurentSeries.ofPowerSeriesAlgHom k E) HahnSeries.ofPowerSeries_injective
          (h l.1 l.2)), rfl⟩
  have hI : D.iwahori b ≤ (S.map (ArcGroup.toLoopGroup k H E)).comap
      (extensionPoints H E E⸨X⸩).toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro g (hg | ⟨i, n, hin, hg⟩)
    · refine hS g (D.torusArcs_le_range hg) fun l _ => ?_
      obtain ⟨t, -, rfl⟩ := hg
      exact tor_mem_attractorPoints l hD t
    rcases hin with hn | ⟨rfl, hi⟩
    · obtain ⟨r, hr, rfl⟩ := hg
      obtain ⟨f, rfl⟩ := LaurentSeries.mem_degreeGE_zero_iff.1
        (LaurentSeries.degreeGE_anti hn.le hr)
      have hf : PowerSeries.constantCoeff f = 0 := by
        have h : (HahnSeries.ofPowerSeries ℤ E f).coeff (0 : ℕ) = 0 := hr 0 hn
        rwa [HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      refine ⟨extensionPoints H E E⟦X⟧ (D.x i f), Subgroup.mem_iInf.2 fun l => ?_,
        congrArg (extensionPoints H E E⸨X⸩)
          (D.map_x (LaurentSeries.ofPowerSeriesAlgHom E E) i f)⟩
      have h : pointsMap k H (constantAlgHom k E) (extensionPoints H E E⟦X⟧ (D.x i f)) = 1 := by
        refine (congrArg (extensionPoints H E E) (D.map_x (constantAlgHom E E) i f)).trans ?_
        rw [show constantAlgHom E E f = 0 from hf, D.x_zero, map_one]
      exact (congrArg (· ∈ attractorPoints P.torus l.1 E) h).mpr (one_mem _)
    · refine hS g (D.loopRoot_le_range le_rfl hg) fun l hl => ?_
      obtain ⟨r, -, rfl⟩ := hg
      exact x_mem_attractorPoints hD (hb l hl i hi) r
  obtain ⟨g, rfl⟩ := (extensionPoints H E E⸨X⸩).surjective g
  obtain ⟨x, hx⟩ := (D.iwahoriDatum b).exists_cell g
  obtain ⟨a, ha, _, ⟨c, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  obtain ⟨a', ha', h⟩ := hI ha
  refine ⟨x, a', extensionPoints H E E⟦X⟧ c, ?_, fun l hl =>
    mem_attractorPoints.1 (Subgroup.mem_iInf.1 ha' ⟨l, hl⟩)⟩
  rw [map_mul, map_mul, h, ← ht]
  rfl

include hH in
/-- **The Iwasawa decomposition for a parabolic subgroup**, over an extension of the field. -/
theorem exists_arc_mul_attractor (x : Λ →+ ℤ) (g : LoopGroup k H E) :
    ∃ (a : ArcGroup k H E) (p : LoopGroup k H E), p ∈ attractorPoints P.torus x E⸨X⸩ ∧
      ArcGroup.toLoopGroup k H E a * p = g := by
  obtain ⟨ι, _, D, -, _, hD, -⟩ := exists_extension_cellDatum P E hH
  have : Infinite E := .of_injective _ (algebraMap k E).injective
  obtain ⟨b, hb⟩ := exists_base_nonneg (R := D.P) x
  have hN : D.loopUnipotent b ≤ (attractorPoints P.torus x E⸨X⸩).comap
      (extensionPoints H E E⸨X⸩).toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, r, rfl⟩
    exact x_mem_attractorPoints hD (hb i hi) r
  obtain ⟨g, rfl⟩ := (extensionPoints H E E⸨X⸩).surjective g
  obtain ⟨u, hu, y, a, h⟩ := D.exists_loopUnipotent_mul b g⁻¹
  have hp : extensionPoints H E E⸨X⸩ (u * D.tpow (ofAdd y)) ∈ attractorPoints P.torus x E⸨X⸩ := by
    rw [map_mul]
    exact mul_mem (hN hu) (tor_mem_attractorPoints x hD _)
  refine ⟨(extensionPoints H E E⟦X⟧ a)⁻¹, _, inv_mem hp, ?_⟩
  rw [← inv_inv g, h, map_inv (extensionPoints H E E⸨X⸩), map_mul _ (u * _), mul_inv_rev, map_inv]
  rfl

end MainEquivalence
