import Canon.Lemmas.MainEquivalence.CasselmanShalika.CellLoops
import Canon.MainEquivalence.OrbitLoop

/-!
# The values of the universal point of a Whittaker orbit

The universal point `orbitLoop` of the orbit of `t ^ ν` is a product of root points over a
polynomial ring.  Its values are products of the same form.  Constant points of the torus scale the
coordinates, on a coordinate axis the value is one root point, and the rational values are products
of monomial root points of the affine roots `(β, e)` with `-m β ≤ e < ⟨β, ν⟩`.

## Main definitions

* `HopfAlgebra.CellDatum.orbitRoots`: these affine roots.

## Main results

* `HopfAlgebra.CellDatum.tor_map_orbitLoop`, `HopfAlgebra.CellDatum.map_orbitLoop_single`,
  `HopfAlgebra.CellDatum.map_orbitLoop_mem_monomials`: these statements.
-/

universe u

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup constantLoop)
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The values of a product of root points. -/
theorem map_rootProduct (f : LaurentSeries R →ₐ[k] LaurentSeries S)
    (r : {i // b.IsPos i} → LaurentSeries R) :
    pointsMap k H f (D.rootProduct b r) = D.rootProduct b (f ∘ r) := by
  rw [rootProduct, rootProduct, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  by_cases hi : b.IsPos i
  · simp [hi, map_x]
  · simp [hi]

/-- Torus points scale the parameters. -/
theorem tor_rootProduct (t : Multiplicative X →* LaurentSeries R)
    (r : {i // b.IsPos i} → LaurentSeries R) :
    D.tor t * D.rootProduct b r * (D.tor t)⁻¹ =
      D.rootProduct b fun i => t (ofAdd (D.P.root i)) * r i := by
  rw [rootProduct, rootProduct, ← MulAut.conj_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  by_cases hi : b.IsPos i
  · simpa [hi] using D.tor_x t i _
  · simp [hi]

/-- A product of trivial root points. -/
theorem rootProduct_zero : D.rootProduct b (0 : {i // b.IsPos i} → LaurentSeries R) = 1 :=
  List.prod_eq_one fun _ h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    split_ifs
    · exact D.x_zero i
    · rfl

/-- A product with one factor. -/
theorem rootProduct_single [DecidableEq ι] (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (i : {i // b.IsPos i}) (x : LaurentSeries R) :
    D.rootProduct b (Pi.single i x) = D.x i.1 x := by
  classical
  obtain ⟨s, t, hst⟩ := List.append_of_mem ((hpos i.1).2 i.2)
  have hn := D.lpos_nodup
  rw [hst, List.nodup_append, List.nodup_cons] at hn
  have h {L : List ι} (hL : i.1 ∉ L) : (L.map fun j => if hj : b.IsPos j then
      D.x j ((Pi.single i x : {i // b.IsPos i} → LaurentSeries R) ⟨j, hj⟩) else 1).prod = 1 :=
    List.prod_eq_one fun _ h => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      split_ifs with hj'
      · rw [Pi.single_eq_of_ne, D.x_zero]
        rintro rfl
        exact hL hj
      · rfl
  rw [rootProduct, hst, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    h fun hi => hn.2.2 _ hi _ List.mem_cons_self rfl, h hn.2.1.1, one_mul, mul_one, dif_pos i.2]
  exact congrArg _ (Pi.single_eq_same _ _)

/-- A product of root points with parameters in a subgroup. -/
theorem rootProduct_mem {U : Subgroup (LoopGroup k H R)} {r : {i // b.IsPos i} → LaurentSeries R}
    (h : ∀ i, D.x i.1 (r i) ∈ U) : D.rootProduct b r ∈ U :=
  Subgroup.list_prod_mem _ fun _ h' => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h'
    split_ifs with hi
    · exact h ⟨i, hi⟩
    · exact one_mem _

variable (m : ι → ℤ) (ν : Y)

/-- The values of the parameters. -/
theorem mapCoeff_orbitParameter (f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] S) (s : ℕ → Prop)
    [DecidablePred s] (i : {i // b.IsPos i}) :
    mapCoeffAlgHom f (D.orbitParameter b m ν R s i) =
      ∑ j : Fin _, if s j then HahnSeries.single ((j : ℤ) - m i) (f (MvPolynomial.X ⟨i, j⟩))
        else 0 := by
  rw [orbitParameter, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact mapCoeff_single f _ _
  · exact map_zero _

/-- The affine roots of the coordinates of an orbit. -/
def orbitRoots : Set (ι × ℤ) := {p | b.IsPos p.1 ∧ -m p.1 ≤ p.2 ∧ p.2 < D.P.root' p.1 ν}

/-- The coordinates of an orbit and their affine roots. -/
def orbitIndexEquiv : D.OrbitIndex b m ν ≃ D.orbitRoots b m ν where
  toFun a := ⟨(a.1.1, a.2 - m a.1.1), a.1.2, by dsimp; omega, by have := a.2.2; dsimp; omega⟩
  invFun p := ⟨⟨p.1.1, p.2.1⟩, ⟨(p.1.2 + m p.1.1).toNat, by have := p.2.2; dsimp; omega⟩⟩
  left_inv a := by simp
  right_inv p := by
    have := p.2.2
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp
    omega

/-- The values of the universal point. -/
theorem map_orbitLoop (f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] S) :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν R) =
      D.rootProduct b (mapCoeffAlgHom f ∘ D.orbitParameter b m ν R (· = 0)) *
        D.rootProduct b (mapCoeffAlgHom f ∘ D.orbitParameter b m ν R (· ≠ 0)) := by
  rw [orbitLoop, map_mul, map_rootProduct, map_rootProduct]

variable {m ν}

/-- The factors of the rational values are products of monomial root points. -/
theorem x_orbitParameter_mem_monomials (f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] k)
    (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
    D.x i.1 (mapCoeffAlgHom f (D.orbitParameter b m ν R s i)) ∈
      D.monomials (D.orbitRoots b m ν) := by
  rw [mapCoeff_orbitParameter]
  refine Finset.sum_induction _ (fun r => D.x i.1 r ∈ D.monomials (D.orbitRoots b m ν))
    (fun r r' h h' => ?_) ?_ fun j _ => ?_
  · rw [D.x_add]
    exact mul_mem h h'
  · rw [D.x_zero]
    exact one_mem _
  · split_ifs
    · exact monomialRoot_le_monomials (D.orbitIndexEquiv b m ν ⟨i, j⟩).2 ⟨_, rfl⟩
    · rw [D.x_zero]
      exact one_mem _

/-- The rational values are products of monomial root points. -/
theorem map_orbitLoop_mem_monomials (f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] k) :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν R) ∈ D.monomials (D.orbitRoots b m ν) := by
  rw [map_orbitLoop]
  exact mul_mem (D.rootProduct_mem b (D.x_orbitParameter_mem_monomials b f _))
    (D.rootProduct_mem b (D.x_orbitParameter_mem_monomials b f _))

/-- The values on the coordinate axes. -/
theorem map_orbitLoop_single (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    {f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] S} {a : D.OrbitIndex b m ν}
    (h : ∀ a' ≠ a, f (MvPolynomial.X a') = 0) :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν R) =
      D.x a.1.1 (HahnSeries.single ((a.2 : ℤ) - m a.1.1) (f (MvPolynomial.X a))) := by
  classical
  have key (s : ℕ → Prop) [DecidablePred s] : mapCoeffAlgHom f ∘ D.orbitParameter b m ν R s =
      Pi.single a.1 (if s a.2 then
        HahnSeries.single ((a.2 : ℤ) - m a.1.1) (f (MvPolynomial.X a)) else 0) := by
    funext i
    rw [Function.comp_apply, mapCoeff_orbitParameter]
    obtain ⟨i₀, j₀⟩ := a
    by_cases hi : i = i₀
    · subst hi
      rw [Pi.single_eq_same]
      refine (Finset.sum_eq_single j₀ (fun j _ hj => ?_) (by simp)).trans rfl
      rw [h _ (by simpa using hj), HahnSeries.single_eq_zero, ite_self]
    · rw [Pi.single_eq_of_ne hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h _ (fun h' => hi (congrArg Sigma.fst h')), HahnSeries.single_eq_zero, ite_self]
  rw [map_orbitLoop, key, key, rootProduct_single D b hpos, rootProduct_single D b hpos]
  by_cases h0 : (a.2 : ℕ) = 0 <;> simp [h0, D.x_zero]

/-- Constant torus points scale the coordinates. -/
theorem tor_map_orbitLoop {f f' : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] S}
    (t : Multiplicative X →* S)
    (h : ∀ a, f' (MvPolynomial.X a) = t (ofAdd (D.P.root a.1.1)) * f (MvPolynomial.X a)) :
    D.tor (HahnSeries.C.toMonoidHom.comp t) * pointsMap k H (mapCoeffAlgHom f)
        (D.orbitLoop b m ν R) * (D.tor (HahnSeries.C.toMonoidHom.comp t))⁻¹ =
      pointsMap k H (mapCoeffAlgHom f') (D.orbitLoop b m ν R) := by
  have key (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
      HahnSeries.C (t (ofAdd (D.P.root i))) * mapCoeffAlgHom f (D.orbitParameter b m ν R s i) =
        mapCoeffAlgHom f' (D.orbitParameter b m ν R s i) := by
    rw [mapCoeff_orbitParameter, mapCoeff_orbitParameter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [h, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    · exact mul_zero _
  rw [map_orbitLoop, map_orbitLoop, ← MulAut.conj_apply, map_mul]
  simp only [MulAut.conj_apply, tor_rootProduct]
  exact congrArg₂ _ (congrArg _ (funext fun i => key _ i)) (congrArg _ (funext fun i => key _ i))

end HopfAlgebra.CellDatum
