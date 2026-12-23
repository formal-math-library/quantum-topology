import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.PoleOrders
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SeparatingWeights

/-!
# Closed sets of the affine Grassmannian that separate Whittaker orbits

For finitely many dominant coweights `ν` there is a chain of closed sets, cut out by equations, in
which the orbits of the `t ^ ν` enter one after the other.

## Main results

* `HopfAlgebra.CellDatum.exists_tpow_mul_orbitLoop`: a translation carries the universal point of an
  orbit to an arc.
* `SatakeTheory.MainEquivalence.exists_orbitLevels_of_isDominantWeight`,
  `SatakeTheory.MainEquivalence.exists_orbitLevels`: the closed sets.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {m : ι → ℤ} {ν : Y}

/-- Root points of power series are arcs. -/
theorem x_single_mem_range {R : Type u} [CommRing R] [Algebra k R] (i : ι) {n : ℤ} (hn : 0 ≤ n)
    (c : R) : D.x i (HahnSeries.single n c) ∈ (ArcGroup.toLoopGroup k H R).range := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine ⟨D.x i (PowerSeries.monomial n c), (D.map_x _ i _).trans (congrArg _ ?_)⟩
  refine HahnSeries.ext (funext fun l => (PowerSeries.coeff_coe _ l).trans ?_)
  rw [PowerSeries.coeff_monomial, HahnSeries.coeff_single]
  split_ifs <;> first | rfl | lia

/-- **A translation carries the universal point of an orbit to an arc.** -/
theorem exists_tpow_mul_orbitLoop {y : Y} (hy : ∀ i, b.IsPos i → m i ≤ D.P.root' i y) :
    ∃ a, constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd y)) *
      D.orbitLoop b m ν k = ArcGroup.toLoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) k) a *
        constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd y)) := by
  let R := MvPolynomial (D.OrbitIndex b m ν) k
  let g := constantLoop k H (.of k R) (D.tpow (ofAdd y))
  let U : Subgroup (LoopGroup k H R) :=
    (ArcGroup.toLoopGroup k H R).range.comap (MulAut.conj g).toMonoidHom
  have key (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
      D.x i.1 (D.orbitParameter b m ν k s i) ∈ U := by
    refine Finset.sum_induction _ (fun r => D.x i.1 r ∈ U) (fun r r' h h' => ?_) ?_ fun j _ => ?_
    · rw [D.x_add]
      exact mul_mem h h'
    · rw [D.x_zero]
      exact one_mem _
    · split_ifs
      · have h := D.tpow_mul_x y i.1 ((j : ℤ) - m i) (MvPolynomial.X ⟨i, j⟩ : R)
        have h' := D.x_single_mem_range (k := k) (H := H) i.1 (n := (j : ℤ) - m i + D.P.root' i.1 y)
          (by have := hy i.1 i.2; lia) (MvPolynomial.X ⟨i, j⟩ : R)
        rw [eq_mul_inv_iff_mul_eq.2 h.symm] at h'
        exact h'
      · rw [D.x_zero]
        exact one_mem _
  obtain ⟨a, ha⟩ : D.orbitLoop b m ν k ∈ U :=
    mul_mem (D.rootProduct_mem b (key _)) (D.rootProduct_mem b (key _))
  exact ⟨a, (eq_mul_inv_iff_mul_eq.1 ha).symm⟩

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})

private theorem map_mul_aux {G G' : Type*} [Group G] [Group G'] (φ : G →* G') {y o a n : G} {q : G'}
    (h : y * o = a * y) : φ y * q = φ a * φ (y * n) * ((φ (o * n))⁻¹ * q) := by
  rw [← mul_inv_eq_iff_eq_mul.2 h]
  simp [mul_assoc]

include hH hev htor hpos

/-- **Closed sets that separate orbits**, for a dominant weight `w`: the orbit of a dominant `ν`
enters the sets `Z n` at the number `n = ν w`. -/
theorem exists_orbitLevels_of_isDominantWeight {w : X} (hw : P.IsDominantWeight w) :
    ∃ Z : ℤ → Set (framedChains k H 1).obj,
      (∀ n, Kashiwara.CutOut _ (Z n) (Kashiwara.avoiding _ (Z n))) ∧
      (∀ n {a b : (framedChains k H 1).obj}, (a ⟶ b) → a ∈ Z n → b ∈ Z n) ∧
      ∀ ν, P.IsDominant ν → ∀ (Q : FramedChain k H 1) [Nontrivial Q.base]
        (f : MvPolynomial (D.OrbitIndex b b.height ν) k →ₐ[k] Q.base),
        (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b b.height ν k * constantLoop k H
            (.of k (MvPolynomial (D.OrbitIndex b b.height ν) k)) (D.tpow (ofAdd ν))))⁻¹ *
          Q.loop 0 ∈ (ArcGroup.toLoopGroup k H Q.base).range → ∀ n, Q ∈ Z n ↔ ν w ≤ n := by
  obtain ⟨r, c, hc, F, hF⟩ := exists_highestWeightFrame hH P hw
  let y : X →+ ℤ := ∑ᶠ (l) (_ : b.IsPos l), D.P.coroot l
  have hy (i : ι) : D.P.root' i y = 2 * b.height i := b.toLinearMap_root_sum_posCoroot i
  refine ⟨fun n => orderLevel F (P.loopPoint y) (n + y w), fun n => cutOut_orderLevel hc _ _,
    fun n a b φ h => mem_orderLevel_of_hom hc _ _ φ h, fun ν hν Q _ f hf n => ?_⟩
  let R := MvPolynomial (D.OrbitIndex b b.height ν) k
  let φ := HopfAlgebra.pointsMap k H (mapCoeffAlgHom f)
  obtain ⟨a, ha⟩ := D.exists_tpow_mul_orbitLoop b (m := b.height) (ν := ν) (y := y) fun i hi => by
    have := b.isPos_iff.1 hi
    rw [hy]
    lia
  obtain ⟨a₁, ha₁⟩ : φ (ArcGroup.toLoopGroup k H R a) ∈ (ArcGroup.toLoopGroup k H Q.base).range :=
    ⟨_, congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom f)) a)⟩
  obtain ⟨a', ha'⟩ := hf
  have hφ (g : LoopGroup k H k) : φ (constantLoop k H (.of k R) g) = constantLoop k H Q.base g :=
    map_constantLoop k H (CommAlgCat.ofHom f) g
  have h₁ : constantLoop k H (.of k R) (P.loopPoint (ν + y)) =
      constantLoop k H (.of k R) (D.tpow (ofAdd y)) *
        constantLoop k H (.of k R) (D.tpow (ofAdd ν)) := by
    rw [P.loopPoint_eq_tpow hev htor, add_comm, ofAdd_add, map_mul]
    exact map_mul (HopfAlgebra.pointsMap k H (mapCoeffAlgHom (Algebra.ofId k R))) _ _
  have e : constantLoop k H Q.base (P.loopPoint y) * Q.loop 0 =
      ArcGroup.toLoopGroup k H Q.base a₁ * constantLoop k H Q.base (P.loopPoint (ν + y)) *
        ArcGroup.toLoopGroup k H Q.base a' := by
    rw [ha₁, ha', ← hφ, ← hφ, h₁, P.loopPoint_eq_tpow hev htor]
    exact map_mul_aux φ ha
  refine (mem_orderLevel_iff hc e _).trans ((hF (ν + y) (fun χ hχ => ?_) _).trans
    (add_le_add_iff_right (y w)))
  obtain ⟨i, hi, rfl⟩ := hpos ▸ hχ
  have h₁ := hν _ hχ
  have h₂ := b.isPos_iff.1 hi
  have h₃ : y (D.P.root i) = 2 * b.height i := (hev _ _).symm.trans (hy i)
  rw [AddMonoidHom.add_apply, h₃]
  lia

/-- **Closed sets that separate orbits**: those of the dominant `ν` enter the sets `Z n` at the
numbers `n = o ν`, which differ for the given `ν`. -/
theorem exists_orbitLevels (N : Finset (X →+ ℤ)) :
    ∃ (Z : ℤ → Set (framedChains k H 1).obj) (o : (X →+ ℤ) → ℤ), Set.InjOn o N ∧
      (∀ n, Kashiwara.CutOut _ (Z n) (Kashiwara.avoiding _ (Z n))) ∧
      (∀ n {a b : (framedChains k H 1).obj}, (a ⟶ b) → a ∈ Z n → b ∈ Z n) ∧
      ∀ ν, P.IsDominant ν → ∀ (Q : FramedChain k H 1) [Nontrivial Q.base]
        (f : MvPolynomial (D.OrbitIndex b b.height ν) k →ₐ[k] Q.base),
        (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b b.height ν k * constantLoop k H
            (.of k (MvPolynomial (D.OrbitIndex b b.height ν) k)) (D.tpow (ofAdd ν))))⁻¹ *
          Q.loop 0 ∈ (ArcGroup.toLoopGroup k H Q.base).range → ∀ n, Q ∈ Z n ↔ o ν ≤ n := by
  obtain ⟨w, hw, hN⟩ := exists_isDominantWeight_injOn hH P N
  obtain ⟨Z, hZ⟩ := exists_orbitLevels_of_isDominantWeight hH D hev htor hpos hw
  exact ⟨Z, fun ν => ν w, hN, hZ⟩

end SatakeTheory.MainEquivalence

end
