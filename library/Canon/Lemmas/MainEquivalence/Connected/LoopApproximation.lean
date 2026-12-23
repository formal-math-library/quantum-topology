/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LoopAtlas.Approximation

/-!
# Approximation of products of root elements

Products of root elements over Laurent series are approximated by such products over a dense ring,
at finitely many discs at once and up to conjugates of arcs. Over a field the group is the product
of the subgroup that the root elements generate and the torus.

## Main results

* `HopfAlgebra.CellDatum.exists_approximation_conj`
* `HopfAlgebra.CellDatum.exists_eq_mul_tor`
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- **Approximation of products of root elements** at finitely many discs, up to conjugates of
arcs. -/
theorem exists_approximation_conj [Algebra.FiniteType k H] {A S : Type u} [CommRing A] [Algebra k A]
    [Finite S] (φ : S → (A →ₐ[k] LaurentSeries k))
    (hφ : ∀ (f : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ v, φ v a - f v ∈ degreeGE n)
    {h : S → LoopGroup k H k} (hh : ∀ v, h v ∈ D.elementary (LaurentSeries k))
    (u : S → LoopGroup k H k) :
    ∃ γ ∈ D.elementary A, ∀ v,
      (u v)⁻¹ * (h v)⁻¹ * pointsMap k H (φ v) γ * u v ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  let L : Subgroup (S → LoopGroup k H k) :=
    { carrier := {h | ∀ u : S → LoopGroup k H k, ∃ γ ∈ D.elementary A, ∀ v,
        (u v)⁻¹ * (h v)⁻¹ * pointsMap k H (φ v) γ * u v ∈ (ArcGroup.toLoopGroup k H k).range}
      one_mem' := fun u => ⟨1, one_mem _, fun v => by simp⟩
      mul_mem' := fun {h h'} hh hh' u => by
        obtain ⟨γ, hγ, h1⟩ := hh (h' * u)
        obtain ⟨γ', hγ', h2⟩ := hh' u
        refine ⟨γ * γ', mul_mem hγ hγ', fun v => ?_⟩
        convert mul_mem (h1 v) (h2 v) using 1
        simp [mul_assoc]
      inv_mem' := fun {h} hh u => by
        obtain ⟨γ, hγ, h1⟩ := hh (h⁻¹ * u)
        refine ⟨γ⁻¹, inv_mem hγ, fun v => ?_⟩
        convert inv_mem (h1 v) using 1
        simp [mul_assoc] }
  have hx : ∀ (i : ι) (f : S → LaurentSeries k), (fun v => D.x i (f v)) ∈ L := fun i f u => by
    choose n hn using fun v => D.exists_conj_x_mem_range (u v) i
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
    obtain ⟨a, ha⟩ := hφ f m
    refine ⟨D.x i a, D.x_mem_elementary i a, fun v => ?_⟩
    convert hn v _ (degreeGE_anti (hm ⟨v, rfl⟩) (ha v)) using 1
    rw [D.map_x, sub_eq_neg_add, x_add, ← x_inv]
    simp only [mul_assoc]
  have hs : ∀ v i r, (Pi.mulSingle v (D.x i r) : S → LoopGroup k H k) ∈ L := fun v i r => by
    convert hx i (Pi.single v r) using 1
    refine funext fun w => ?_
    obtain rfl | hw := eq_or_ne w v
    · rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hw, Pi.single_eq_of_ne hw]
      exact (D.x_zero i).symm
  refine (Subgroup.pi_mem_of_mulSingle_mem h fun v => ?_ : h ∈ L) u
  have : D.elementary (LaurentSeries k) ≤ L.comap (MonoidHom.mulSingle _ v) :=
    (Subgroup.closure_le _).2 (by rintro _ ⟨i, r, rfl⟩; exact hs v i r)
  exact this (hh v)

/-- Torus points normalise the subgroup of products of root elements. -/
theorem tor_mul_mul_inv_mem_elementary {R : Type*} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) {e : Points k H R} (he : e ∈ D.elementary R) :
    D.tor t * e * (D.tor t)⁻¹ ∈ D.elementary R := by
  induction he using Subgroup.closure_induction with
  | mem e he =>
    obtain ⟨i, r, rfl⟩ := he
    rw [D.tor_x]
    exact D.x_mem_elementary i _
  | one => simp
  | mul e e' _ _ h h' =>
    convert mul_mem h h' using 1
    group
  | inv e _ h =>
    convert inv_mem h using 1
    group

/-- The inverse of a torus point. -/
theorem inv_tor {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    (D.tor t)⁻¹ = D.tor (t.comp invMonoidHom) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h : t * t.comp invMonoidHom = 1 := MonoidHom.ext fun x => by
    show t x * t x⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [tor, tor, ← torusPoint_mul, h, torusPoint_one]

/-- **Over a field every point is the product of root elements and a torus point.** -/
theorem exists_eq_mul_tor [Infinite k] {K : Type u} [Field K] [Algebra k K] (g : Points k H K) :
    ∃ e ∈ D.elementary K, ∃ t : Multiplicative X →* K, g = e * D.tor t := by
  let M : Subgroup (Points k H K) :=
    { carrier := {g | ∃ e ∈ D.elementary K, ∃ t : Multiplicative X →* K, g = e * D.tor t}
      one_mem' := ⟨1, one_mem _, 1, by rw [tor, torusPoint_one, mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨e, he, t, rfl⟩ ⟨e', he', t', rfl⟩
        refine ⟨_, mul_mem he (D.tor_mul_mul_inv_mem_elementary t he'), t * t', ?_⟩
        rw [show D.tor (t * t') = D.tor t * D.tor t' from torusPoint_mul ..]
        group
      inv_mem' := by
        rintro _ ⟨e, he, t, rfl⟩
        refine ⟨_, D.tor_mul_mul_inv_mem_elementary (t.comp invMonoidHom) (inv_mem he),
          t.comp invMonoidHom, ?_⟩
        rw [mul_inv_rev, D.inv_tor, inv_mul_cancel_right] }
  have hx (i : ι) (r : K) : D.x i r ∈ M :=
    ⟨_, D.x_mem_elementary i r, 1, by rw [tor, torusPoint_one, mul_one]⟩
  have ht (t : Multiplicative X →* K) : D.tor t ∈ M := ⟨1, one_mem _, t, (one_mul _).symm⟩
  obtain ⟨t, a, t', a', h⟩ := D.exists_mul_constant_eq_cellPt g
  suffices g ∈ M from this
  rw [← mul_inv_eq_iff_eq_mul.2 h.symm, map_cellPt]
  exact mul_mem (D.cellPt_mem _ (ht t') fun i => hx i _)
    (inv_mem (D.cellPt_mem _ (ht _) fun i => hx i _))

end HopfAlgebra.CellDatum

end
