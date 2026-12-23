import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.LanglandsTheory.Kashiwara.BoundedTorsion

/-!
# Bounds on homology where finitely many functions are decided

Let `f₁, …, f_r` be cycles of degree zero of a dg algebra `R` and let `M` be a module.  If after
every base change in which each `f_a` becomes a unit or nilpotent the homology of `M` starts in
degree `b`, then that of `M` itself starts in degree `b - r`: with `M[1/f]` and `M/f` starting in
degree `b`, multiplication by `f` is invertible on the homology of `M` below degree `b - 1`, which
is then part of that of `M[1/f]`.

## Main results

* `SatakeTheory.homologyVanishes_of_torsion_of_baseChange`: one function, one degree.
* `SatakeTheory.homologyVanishes_of_decidedFunctions`: finitely many functions.
-/

universe u v

open CategoryTheory DerivedGeometry CommDGAlgCat LanglandsTheory.Kashiwara

namespace SatakeTheory

open SemifreeModule IsOddCell

/-- If powers of `f` kill the homology of a module in degree `n`, and the base change along the cell
`e`, `d e = f`, has no homology in degree `n + 1`, the module has none in degree `n`. -/
theorem homologyVanishes_of_torsion_of_baseChange {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k}
    {φ : R ⟶ A} {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R} {n : ℤ}
    (ht : ∀ z ∈ M.toDGModule.cycles n, ∃ j : ℕ, f ^ j • z ∈ M.toDGModule.boundaries n)
    (ha : (M.baseChange φ).toDGModule.HomologyVanishes (n + 1)) :
    M.toDGModule.HomologyVanishes n := by
  rintro (z : M.basis →₀ R.carrier) ⟨hz : z ∈ M.degSubgroup n,
    hdz : extendD R M.differential z = 0⟩
  obtain ⟨j, hj⟩ := ht z ⟨hz, hdz⟩
  obtain ⟨u, hu, hdu⟩ : ∃ u ∈ M.degSubgroup (n + 1), extendD R M.differential u = f ^ j • z :=
    DGModule.mem_boundaries.1 hj
  refine DGModule.mem_boundaries.2 (show ∃ y ∈ M.degSubgroup (n + 1),
    extendD R M.differential y = z from ?_)
  clear hj
  induction j generalizing u with
  | zero => exact ⟨u, hu, hdu.trans (by rw [pow_zero, one_smul])⟩
  | succ j ih =>
    have hy : f ^ j • z ∈ M.degSubgroup n := smul_mem_zero (pow_mem_zero h.base_mem h.d_base j).1 hz
    have hdy : extendD R M.differential (f ^ j • z) = 0 := by
      rw [extendD_zero_smul _ (pow_mem_zero h.base_mem h.d_base j).1
        (pow_mem_zero h.base_mem h.d_base j).2, hdz, smul_zero]
    have hd : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) (-u) (f ^ j • z)) = 0 := by
      rw [h.extendD_baseChange_combine, map_neg, hdu, pow_succ', mul_smul, neg_add_cancel, hdy,
        neg_zero]
      exact h.finsupp_ext (by rw [fstMap_combine, map_zero]) (by rw [sndMap_combine, map_zero])
    obtain ⟨w', hw', hdw'⟩ := DGModule.mem_boundaries.1 (ha
      (show combine (φ := φ) (e := e) (-u) (f ^ j • z) ∈ (M.baseChange φ).toDGModule.cycles (n + 1)
        from ⟨fun i => h.combine_mem M.degree (fun i => neg_mem (hu i))
          (fun i => by rw [add_sub_cancel_right]; exact hy i) i, hd⟩))
    let w : M.basis →₀ A.carrier := w'
    refine ih (-h.sndMap w) (neg_mem fun i => ?_) ((map_neg _ _).trans
      ((h.sndMap_extendD M.differential w).symm.trans ((congrArg h.sndMap hdw').trans
        (h.sndMap_combine _ _))))
    have := h.snd_mem (show w i ∈ A.deg (n + 1 + 1 - M.degree i) from hw' i)
    rw [show n + 1 - M.degree i = n + 1 + 1 - M.degree i - 1 by ring]
    exact this

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Bounds where finitely many functions are decided**: if after every base change in which each
of `r` functions becomes a unit or nilpotent a module has no homology below degree `b`, it has none
below degree `b - r`. -/
theorem homologyVanishes_of_decidedFunctions {b : ℤ} : ∀ {r : ℕ} {R : CommDGAlgCat.{u} k}
    (_ : IsSemifree R) (f : Fin r → zeroCycles R) (M : SemifreeModule R.obj)
    (_ : ∀ (T : CommDGAlgCat.{u} k) (φ : R ⟶ T), IsSemifree T →
      (∀ a, IsUnit (T.toZeroHomology (zeroCyclesMap φ (f a))) ∨
        IsNilpotent (T.toZeroHomology (zeroCyclesMap φ (f a)))) →
      ∀ n < b, (M.baseChange φ.hom).toDGModule.HomologyVanishes n),
    ∀ n < b - r, M.toDGModule.HomologyVanishes n
  | 0, R, hR, f, M, H, n, hn => by
    have h := H R (𝟙 R) hR (fun a => a.elim0) n (by simpa using hn)
    change (M.baseChange (𝟙 R.obj)).toDGModule.HomologyVanishes n at h
    rwa [SemifreeModule.baseChange_id] at h
  | r + 1, R, hR, f, M, H, n, hn => by
    push_cast at hn
    have key : ∀ (S : CommDGAlgCat.{u} k) (ψ : R ⟶ S), IsSemifree S →
        (IsUnit (S.toZeroHomology (zeroCyclesMap ψ (f 0))) ∨
          IsNilpotent (S.toZeroHomology (zeroCyclesMap ψ (f 0)))) → ∀ m < b - r,
        (M.baseChange ψ.hom).toDGModule.HomologyVanishes m := fun S ψ hS hf => by
      refine homologyVanishes_of_decidedFunctions hS (fun a => zeroCyclesMap ψ (f a.succ))
        (M.baseChange ψ.hom) fun T φ hT hφ n hn => ?_
      rw [SemifreeModule.baseChange_baseChange]
      refine H T (ψ ≫ φ) hT (Fin.cases ?_ hφ) n hn
      change IsUnit (T.toZeroHomology (zeroCyclesMap φ (zeroCyclesMap ψ (f 0)))) ∨
        IsNilpotent (T.toZeroHomology (zeroCyclesMap φ (zeroCyclesMap ψ (f 0))))
      rw [← zeroHomologyMap_toZeroHomology]
      exact hf.imp (fun h => h.map _) fun h => h.map _
    exact homologyVanishes_of_torsion_of_baseChange (oneCell_isOddCell (f 0).2.1 (f 0).2.2)
      (torsionIn_of_baseChange_openPointIncl (f 0) M (key _ (openPointIncl (f 0))
        (isSemifree_openPoint hR (f 0)) (.inl (isUnit_toZeroHomology_openPointIncl (f 0))) n
          (by omega)))
      (key _ (oneCell (f 0).2.1 (f 0).2.2).incl (CellExtension.isSemifree_total _ hR)
        (.inr ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2
          ⟨_, oneCellGen_mem (f 0).2.1 (f 0).2.2, d_oneCellGen (f 0).2.1 (f 0).2.2⟩)⟩)
        (n + 1) (by omega))

end SatakeTheory
