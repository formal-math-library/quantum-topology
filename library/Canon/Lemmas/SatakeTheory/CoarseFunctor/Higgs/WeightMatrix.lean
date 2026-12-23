import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightSymmetry

/-!
# Matrices of central coweights, of arcs and of the Weyl group

Central coweights are scalars on the blocks of a representation, loops without polar part are arcs,
and representatives of the Weyl group permute the weights.

## Main results

* `HopfAlgebra.WeightRep.c_eq_zero_of_exps_ne`
* `HopfAlgebra.WeightRep.mem_range_of_mat_eq`
* `HopfAlgebra.WeightRep.exists_forall_apply_eq`
-/

noncomputable section

universe u v w

open Multiplicative (ofAdd)
open Matrix
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped PowerSeries LaurentSeries

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- **Central coweights act by scalars on blocks.** -/
theorem c_eq_zero_of_exps_ne [CharZero k] {z : Y} (hz : ∀ i, D.P.root' i z = 0) {i j : Fin n}
    (hij : V.exps z i ≠ V.exps z j) : V.c i j = 0 := by
  obtain ⟨hinj, -⟩ := D.cell
  let A := MvPolynomial ι (AddMonoidAlgebra k X)
  let t : Multiplicative X →* A :=
    (MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)
  let p : Points k H A := D.cellPt t MvPolynomial.X
  let x : kˣ := Units.mk0 2 two_ne_zero
  let s : Multiplicative X →* A :=
    cocharacterPoint (D.P.toLinearMap.flip z) (Units.map (algebraMap k A).toMonoidHom x)
  have hs (y : X) : s (ofAdd y) = algebraMap k A (2 ^ D.P.toLinearMap y z) := by
    have h : s (ofAdd y) =
        ((Units.map (algebraMap k A).toMonoidHom (x ^ D.P.toLinearMap y z) : Aˣ) : A) := by
      rw [map_zpow]
      rfl
    rw [h, Units.coe_map, Units.val_zpow_eq_zpow_val]
    rfl
  have hpow : Function.Injective fun m : ℤ ↦ (2 : k) ^ m := fun a b h ↦ by
    refine zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      ((algebraMap ℚ k).injective ?_)
    simpa using h
  have hcomm : D.tor s * p = p * D.tor s := by
    rw [← mul_inv_eq_iff_eq_mul, D.tor_cellPt]
    refine congrArg (D.cellPt t) (funext fun i ↦ ?_)
    rw [hs, show D.P.toLinearMap (D.P.root i) z = 0 from hz i, zpow_zero, map_one, one_mul]
  have h := congrArg (fun g ↦ V.mat g i j) hcomm
  simp only [V.mat_mul, V.mat_tor, diagonal_mul, mul_diagonal, hs] at h
  refine hinj (Eq.trans ?_ (map_zero _).symm)
  change V.mat p i j = 0
  rw [mul_comm (V.mat p i j), ← sub_eq_zero, ← sub_mul, ← map_sub, ← Algebra.smul_def,
    smul_eq_zero] at h
  exact h.resolve_left fun h0 ↦ hij (hpow (sub_eq_zero.1 h0))

/-- A loop whose matrix has no polar part is an arc. -/
theorem mem_range_of_mat_eq {K : Type u} [CommRing K] [Algebra k K]
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {g : LoopGroup k H K} {A : Matrix (Fin n) (Fin n) K⟦X⟧}
    (h : V.mat g = A.map (HahnSeries.ofPowerSeries ℤ K)) :
    g ∈ (ArcGroup.toLoopGroup k H K).range := by
  let ψ := LaurentSeries.ofPowerSeriesAlgHom k K
  have hle : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ≤
      ψ.range.comap g.val.ofConv := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨A i j, (congrFun (congrFun h i) j).symm⟩
  rw [hV] at hle
  have hinj : Function.Injective ψ := HahnSeries.ofPowerSeries_injective
  refine ⟨Points.ofAlgHom k H ((AlgEquiv.ofInjective ψ hinj).symm.toAlgHom.comp
    (g.val.ofConv.codRestrict ψ.range fun a ↦ hle (Algebra.mem_top (x := a)))), ?_⟩
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ψ hinj).apply_symm_apply _)

/-- **Representatives of the Weyl group permute the weights.** -/
theorem exists_forall_apply_eq {b : D.P.Base} {w : Y ≃ₗ[ℤ] Y} (hw : w ∈ b.coweightWeyl) :
    ∃ (g : Points k H k) (w' : X ≃ₗ[ℤ] X), (∀ x y, D.P.toLinearMap (w' x) y =
      D.P.toLinearMap x (w y)) ∧ ∀ l m, V.mat g l m ≠ 0 → V.χ m = w' (V.χ l) := by
  suffices ∃ (g : Points k H k) (w' : X ≃ₗ[ℤ] X), (∀ x y, D.P.toLinearMap (w' x) y =
      D.P.toLinearMap x (w y)) ∧ ∀ t : Multiplicative X →* AddMonoidAlgebra k X,
        pointsMap k H (Algebra.ofId k _) g * D.tor t =
          D.tor (t.comp w'.toAddEquiv.toAddMonoidHom.toMultiplicative) *
            pointsMap k H (Algebra.ofId k _) g by
    obtain ⟨g, w', hw', hg⟩ := this
    refine ⟨g, w', hw', fun l m hlm ↦ ?_⟩
    have h := congrArg (fun g ↦ V.mat g l m) (hg (AddMonoidAlgebra.of k X))
    have hone (a : k) : Algebra.ofId k (AddMonoidAlgebra k X) a = AddMonoidAlgebra.single 0 a := rfl
    simp only [V.mat_mul, V.mat_tor, V.map_mat, mul_diagonal, diagonal_mul, Matrix.map_apply, hone,
      MonoidHom.comp_apply, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, zero_add,
      add_zero, mul_one, one_mul] at h
    have h1 := congrArg (fun f => f.coeff) h
    simp only [AddMonoidAlgebra.coeff_single] at h1
    exact ((Finsupp.single_eq_single_iff _ _ _ _).1 h1).resolve_right (fun h' => hlm h'.1) |>.1
  induction hw using Subgroup.closure_induction with
  | mem w h =>
    obtain ⟨i, -, rfl⟩ := h
    refine ⟨D.w i, D.P.reflection i, fun x y ↦ ?_, fun t ↦ ?_⟩
    · simp only [RootPairing.coreflection_apply, RootPairing.reflection_apply, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, RootPairing.root', RootPairing.coroot',
        LinearMap.flip_apply, smul_eq_mul]
      ring
    · rw [D.map_w]
      exact D.w_tor i t
  | one => exact ⟨1, 1, fun _ _ ↦ rfl, fun t ↦ by rw [map_one, one_mul, mul_one]; rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨g, u', hu', hg⟩ := hu
    obtain ⟨h, v', hv', hh⟩ := hv
    refine ⟨g * h, v' * u', fun x y ↦ (hv' _ _).trans (hu' _ _), fun t ↦ ?_⟩
    rw [map_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
    rfl
  | inv u _ hu =>
    obtain ⟨g, u', hu', hg⟩ := hu
    refine ⟨g⁻¹, u'⁻¹, fun x y ↦ ?_, fun t ↦ ?_⟩
    · simpa using (hu' (u'⁻¹ x) (u⁻¹ y)).symm
    · rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_assoc, mul_inv_cancel, mul_one]
      congr 1
      ext x
      simp

end HopfAlgebra.WeightRep
