/-
The torsion of a complex of based free modules whose homology is that of a twisted lens space.
-/
import Canon.Lemmas.Torsion.ModelComplex

/-!
# The torsion of a complex with homology `R / a` in the degrees `0` and `2`

Let `R` be a domain with a homomorphism `ι` to a field `K`, let `a` be an element with `ι a ≠ 0`
and let `D` be a complex of based free `R`-modules of finite rank that vanishes above some
degree.  If the homology of `D` is `R / a` in the degrees `0` and `2` and zero in the others, then
`K ⊗ D` is acyclic and its torsion is `1 / a²` up to a unit of `R`.  For a lens space and the
twist of the cellular complex of the sphere by a character, `a = ζ - 1`: this is the formula
`1 / ((ζ - 1) (ζ' - 1))` up to units.

The complex `D` is compared with the model complex `R → R → R → R` with the differentials `a`,
`0`, `a`.

## Main results

* `Torsion.lensMatrix`, `Torsion.acyclicTorsion_lensMatrix`: the model complex and its torsion.
* `Torsion.exists_unit_acyclicTorsion_extendScalars_eq_inv_sq`: the torsion of `D`.
-/

open CategoryTheory

namespace Torsion

/-- The ranks `1, 1, 1, 1, 0, 0, …` of the model complex. -/
def lensRank : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0

/-- The numbers `0, 1, 0, 1, 0, …` of vectors of the model complex that are not cycles. -/
def lensBoundaryRank : ℕ → ℕ
  | 1 => 1
  | 3 => 1
  | _ => 0

/-- The entries `a, 0, a, 0, …` of the model complex. -/
def lensEntry {S : Type} [Zero S] (a : S) : ℕ → S
  | 0 => a
  | 2 => a
  | _ => 0

/-- The matrices of the model complex `R → R → R → R`. -/
def lensMatrix {S : Type} [Zero S] (a : S) (i : ℕ) :
    Matrix (Fin (lensRank i)) (Fin (lensRank (i + 1))) S :=
  Matrix.of fun _ _ => lensEntry a i

section Model

variable {S : Type} [CommRing S] (a : S)

/-- The model complex is a complex. -/
theorem lensMatrix_mul (i : ℕ) : lensMatrix a i * lensMatrix a (i + 1) = 0 := by
  have h : lensEntry a i * lensEntry a (i + 1) = 0 := by
    match i with
    | 0 => exact mul_zero _
    | 1 => exact zero_mul _
    | 2 => exact mul_zero _
    | i + 3 => exact zero_mul _
  ext p q
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => h

/-- The model complex has at most one basis vector in every degree. -/
theorem subsingleton_lensRank (i : ℕ) : Subsingleton (Fin (lensRank i)) := by
  match i with
  | 0 | 1 | 2 | 3 => exact inferInstanceAs (Subsingleton (Fin 1))
  | i + 4 => exact inferInstanceAs (Subsingleton (Fin 0))

/-- A differential of the model complex multiplies the only coordinate by its entry. -/
theorem lensMatrix_mulVec (i : ℕ) (x : Fin (lensRank (i + 1)) → S) (p : Fin (lensRank i)) :
    (lensMatrix a i).mulVec x p = lensEntry a i * ∑ q, x q :=
  show ∑ q, lensEntry a i * x q = _ from (Finset.mul_sum _ _ _).symm

/-- A sum over the basis vectors of one degree of the model complex is any of its terms. -/
theorem sum_lensRank {V : Type} [AddCommMonoid V] (i : ℕ) (F : Fin (lensRank i) → V)
    (p : Fin (lensRank i)) : ∑ q, F q = F p :=
  have := subsingleton_lensRank i
  Fintype.sum_subsingleton F p

/-- The map of the coefficients carries the model complex to the model complex. -/
theorem lensMatrix_map {S' : Type} [CommRing S'] (φ : S →+* S') (i : ℕ) :
    (lensMatrix a i).map φ = lensMatrix (φ a) i := by
  ext p q
  show φ (lensEntry a i) = lensEntry (φ a) i
  unfold lensEntry
  split <;> simp

end Model

section Field

variable {K : Type} [Field K]

/-- The model complex is acyclic over a field when `a ≠ 0`. -/
theorem acyclic_lensMatrix (a : K) (ha : a ≠ 0) :
    (matrixComplex (lensMatrix a) (lensMatrix_mul a)).Acyclic := by
  set C := matrixComplex (lensMatrix a) (lensMatrix_mul a) with hC
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : C.homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
    rw [homologyπ_eq_zero_iff]
    obtain ⟨x, hx⟩ : ∃ x : Fin (lensRank i) → K, x = (C.iCycles i).hom y := ⟨_, rfl⟩
    have hd : ∀ j, i = j + 1 → ∀ p, (C.d i j).hom ((C.iCycles i).hom y) p = 0 := fun j _ p =>
      congrFun (d_iCycles_apply C i j y) p
    suffices h : ∃ w : Fin (lensRank (i + 1)) → K, (lensMatrix a i).mulVec w = x by
      obtain ⟨w, hw⟩ := h
      exact ⟨w, ((matrixComplex_d_apply _ (lensMatrix_mul a) i w).trans hw).trans hx⟩
    have hcyc : ∀ j (h : i = j + 1) (p : Fin (lensRank j)),
        lensEntry a j * ∑ q, x q = 0 := by
      rintro j rfl p
      have h := hd j rfl p
      rw [← hx] at h
      rw [← lensMatrix_mulVec]
      exact (congrFun (matrixComplex_d_apply _ (lensMatrix_mul a) j x) p).symm.trans h
    have hdiv : lensEntry a i = a → lensRank (i + 1) = 1 →
        ∃ w : Fin (lensRank (i + 1)) → K, (lensMatrix a i).mulVec w = x := fun he hr => by
      refine ⟨fun _ => (∑ q, x q) / a, funext fun p => ?_⟩
      rw [lensMatrix_mulVec, sum_lensRank _ _ (⟨0, by omega⟩ : Fin (lensRank (i + 1))), he,
        mul_div_cancel₀ _ ha, sum_lensRank i x p]
    have hzero : ∀ j, i = j + 1 → lensEntry a j = a → lensRank j = 1 →
        ∃ w : Fin (lensRank (i + 1)) → K, (lensMatrix a i).mulVec w = x := fun j hj he hr => by
      refine ⟨0, funext fun p => ?_⟩
      have h := hcyc j hj ⟨0, by omega⟩
      rw [he, sum_lensRank i x p] at h
      rw [Matrix.mulVec_zero]
      exact ((mul_eq_zero.1 h).resolve_left ha).symm
    match i with
    | 0 => exact hdiv rfl rfl
    | 2 => exact hdiv rfl rfl
    | 1 => exact hzero 0 rfl rfl rfl
    | 3 => exact hzero 2 rfl rfl rfl
    | i + 4 => exact ⟨0, funext fun p => p.elim0⟩
  exact ⟨fun ξ η => (hzero ξ).trans (hzero η).symm⟩

/-- The ranks of the model complex in terms of the numbers of vectors that are not cycles. -/
theorem lensRank_eq (i : ℕ) :
    lensRank i = lensBoundaryRank (i + 1) + 0 + lensBoundaryRank i := by
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i + 4 => rfl

/-- **The torsion of the model complex** over a field is `1 / a²`. -/
theorem acyclicTorsion_lensMatrix (a : K) (ha : a ≠ 0) :
    acyclicTorsion (matrixComplex (lensMatrix a) (lensMatrix_mul a))
      (matrixBasis _ _ fun _ => Equiv.refl _) = (a ^ 2)⁻¹ := by
  have hC := acyclic_lensMatrix a ha
  set C := matrixComplex (lensMatrix a) (lensMatrix_mul a) with hCdef
  set c₀ := matrixBasis (lensMatrix a) (lensMatrix_mul a) (fun _ => Equiv.refl _) with hc₀
  have hc : ∀ i (p : Fin (lensBoundaryRank (i + 1) + 0 + lensBoundaryRank i)),
      (c₀ i).reindex (finCongr (lensRank_eq i)) p =
        (Pi.single (Fin.cast (lensRank_eq i).symm p) 1 : Fin (lensRank i) → K) := by
    intro i p
    rw [Module.Basis.reindex_apply]
    exact matrixBasis_apply _ _ _ i _
  let lam : ∀ i, Fin (lensBoundaryRank (i + 1)) → K := fun _ _ => a
  rw [← acyclicTorsion_reindex c₀ lensRank_eq, acyclicTorsion_eq_torsion _ (emptyHomologyBasis C hC),
    torsion_eq_prod_of_adapted (r := lensBoundaryRank) (k := fun _ => 0) (lam := lam) rfl
      (fun _ _ => ha) ?_ (fun i j => j.elim0) 4 ?_]
  · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    change (∏ _j : Fin 1, a) ^ ((-1 : ℤ) ^ (0 + 1)) * (∏ _j : Fin 0, a) ^ ((-1 : ℤ) ^ (1 + 1)) *
      (∏ _j : Fin 1, a) ^ ((-1 : ℤ) ^ (2 + 1)) * (∏ _j : Fin 0, a) ^ ((-1 : ℤ) ^ (3 + 1)) = _
    simp [pow_two]
  · intro i j
    rw [hc (i + 1), hc i]
    refine (matrixComplex_d_apply _ (lensMatrix_mul a) i _).trans (funext fun p => ?_)
    rw [lensMatrix_mulVec, Fintype.sum_pi_single']
    refine Eq.trans ?_ (show a * (Pi.single (Fin.cast (lensRank_eq i).symm
      (Fin.castAdd (lensBoundaryRank i) (Fin.castAdd 0 j))) (1 : K) : Fin (lensRank i) → K) p = _
      from rfl)
    have := subsingleton_lensRank i
    rw [Subsingleton.elim p (Fin.cast (lensRank_eq i).symm
      (Fin.castAdd (lensBoundaryRank i) (Fin.castAdd 0 j))), Pi.single_eq_same]
    match i with
    | 0 | 2 => rfl
    | 1 | 3 => exact j.elim0
    | i + 4 => exact j.elim0
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    exact ⟨rfl, rfl⟩

end Field

section Comparison

variable {R : Type} [CommRing R] {K : Type} [Field K] (ι : R →+* K)

/-- The chains that are the images of the basis vectors of the model complex. -/
noncomputable def lensImage (D : ChainComplex (ModuleCat.{0} R) ℕ) (e₀ : D.X 0) (e₁ : D.X 1)
    (e₂ : D.X 2) (e₃ : D.X 3) : ∀ i, Fin (lensRank i) → D.X i
  | 0 => fun _ => e₀
  | 1 => fun _ => e₁
  | 2 => fun _ => e₂
  | 3 => fun _ => e₃
  | _ + 4 => fun _ => 0

/-- **The torsion of a complex with homology `R / a` in the degrees `0` and `2`.**  Let `D` be a
complex of based free modules over a domain `R` that vanishes above degree `m`, with chains
`∂e₁ = a e₀`, `∂e₂ = 0`, `∂e₃ = a e₂` such that `e₀` and `e₂` generate the homology in the
degrees `0` and `2`, with the multiples of `a` as the only relations, and with no homology in the
other degrees.  If `ι a ≠ 0`, then `K ⊗ D` is acyclic and its torsion is `1 / a²` up to a unit of
`R`. -/
theorem exists_unit_acyclicTorsion_extendScalars_eq_inv_sq [IsDomain R]
    (D : ChainComplex (ModuleCat.{0} R) ℕ) {N : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i)) (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (a : R) (ha : ι a ≠ 0) (e₀ : D.X 0) (e₁ : D.X 1) (e₂ : D.X 2) (e₃ : D.X 3)
    (he₁ : (D.d 1 0).hom e₁ = a • e₀) (he₂ : (D.d 2 1).hom e₂ = 0)
    (he₃ : (D.d 3 2).hom e₃ = a • e₂)
    (hgen₀ : ∀ x : D.X 0, ∃ (r : R) (y : D.X 1), x = r • e₀ + (D.d 1 0).hom y)
    (hrel₀ : ∀ (r : R) (y : D.X 1), r • e₀ = (D.d 1 0).hom y → a ∣ r)
    (hgen₂ : ∀ x : D.X 2, (D.d 2 1).hom x = 0 →
      ∃ (r : R) (y : D.X 3), x = r • e₂ + (D.d 3 2).hom y)
    (hrel₂ : ∀ (r : R) (y : D.X 3), r • e₂ = (D.d 3 2).hom y → a ∣ r)
    (hex : ∀ i, i ≠ 1 → ∀ x : D.X (i + 1), (D.d (i + 1) i).hom x = 0 →
      ∃ y, x = (D.d (i + 2) (i + 1)).hom y) :
    (ExtendScalars.complex ι D).Acyclic ∧
      ∃ u : Rˣ, acyclicTorsion (ExtendScalars.complex ι D)
        (fun i => ExtendScalars.basis ι (c i)) = ι u / ι a ^ 2 := by
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
  set g := lensImage D e₀ e₁ e₂ e₃ with hg
  have hone : ∀ {V : Type} [AddCommMonoid V] (F : Fin 1 → V), ∑ q, F q = F 0 :=
    fun F => Fin.sum_univ_one F
  have hcomm : ∀ i, basisMatrix D c i * columnMatrix (c (i + 1)) (g (i + 1)) =
      columnMatrix (c i) (g i) * lensMatrix a i := by
    intro i
    rw [basisMatrix_mul_columnMatrix, columnMatrix_mul]
    congr 1
    funext q
    match i with
    | 0 => exact he₁.trans (hone fun j => a • g 0 j).symm
    | 1 => exact (he₂.trans (zero_smul R e₁).symm).trans (hone fun j => (0 : R) • g 1 j).symm
    | 2 => exact he₃.trans (hone fun j => a • g 2 j).symm
    | i + 3 => exact q.elim0
  have hd : ∀ i (w' : Fin (N (i + 1)) → R), (basisMatrix D c i).mulVec w' =
      (c i).equivFun ((D.d (i + 1) i).hom ((c (i + 1)).equivFun.symm w')) := by
    intro i w'
    rw [← basisMatrix_mulVec_equivFun, LinearEquiv.apply_symm_apply]
  have hsurj₀ : ∀ x : Fin (N 0) → R, ∃ y w', x = (columnMatrix (c 0) (g 0)).mulVec y +
      (basisMatrix D c 0).mulVec w' := by
    intro x
    obtain ⟨r, y', hx⟩ := hgen₀ ((c 0).equivFun.symm x)
    refine ⟨fun _ => r, (c 1).equivFun y', ?_⟩
    rw [columnMatrix_mulVec, basisMatrix_mulVec_equivFun, ← map_add,
      show ∑ q, r • g 0 q = r • e₀ from hone fun q => r • g 0 q, ← hx,
      LinearEquiv.apply_symm_apply]
  have hinj₀ : ∀ y : Fin (lensRank 0) → R,
      (∃ w', (columnMatrix (c 0) (g 0)).mulVec y = (basisMatrix D c 0).mulVec w') →
        ∃ v, y = (lensMatrix a 0).mulVec v := by
    rintro y ⟨w', hw'⟩
    rw [columnMatrix_mulVec, hd, show ∑ q, y q • g 0 q = y (0 : Fin 1) • e₀ from
      hone fun q => y q • g 0 q] at hw'
    obtain ⟨s, hs⟩ := hrel₀ _ _ ((c 0).equivFun.injective hw')
    refine ⟨fun _ => s, funext fun p => ?_⟩
    rw [lensMatrix_mulVec, sum_lensRank (0 + 1) (fun _ => s) (⟨0, Nat.one_pos⟩ : Fin (lensRank 1))]
    have := subsingleton_lensRank 0
    exact (congrArg y (Subsingleton.elim p _)).trans hs
  have hsurj : ∀ i (x : Fin (N (i + 1)) → R), (basisMatrix D c i).mulVec x = 0 →
      ∃ y w', (lensMatrix a i).mulVec y = 0 ∧
        x = (columnMatrix (c (i + 1)) (g (i + 1))).mulVec y +
          (basisMatrix D c (i + 1)).mulVec w' := by
    intro i x hx
    rw [hd, LinearEquiv.map_eq_zero_iff] at hx
    by_cases hi : i = 1
    · subst hi
      obtain ⟨r, y', hX⟩ := hgen₂ _ hx
      refine ⟨fun _ => r, (c 3).equivFun y', funext fun p => ?_, ?_⟩
      · rw [lensMatrix_mulVec]
        exact zero_mul _
      · rw [columnMatrix_mulVec, basisMatrix_mulVec_equivFun, ← map_add,
          show ∑ q, r • g 2 q = r • e₂ from hone fun q => r • g 2 q, ← hX,
          LinearEquiv.apply_symm_apply]
    · obtain ⟨y', hX⟩ := hex i hi _ hx
      refine ⟨0, (c (i + 1 + 1)).equivFun y', Matrix.mulVec_zero _, ?_⟩
      rw [Matrix.mulVec_zero, zero_add, basisMatrix_mulVec_equivFun, ← hX,
        LinearEquiv.apply_symm_apply]
  have hinj : ∀ i (y : Fin (lensRank (i + 1)) → R), (lensMatrix a i).mulVec y = 0 →
      (∃ w', (columnMatrix (c (i + 1)) (g (i + 1))).mulVec y =
        (basisMatrix D c (i + 1)).mulVec w') → ∃ v, y = (lensMatrix a (i + 1)).mulVec v := by
    intro i y hy hw'
    have hkill : ∀ y₁ : Fin 1 → R, a * ∑ q : Fin 1, y₁ q = 0 → y₁ = 0 := fun y₁ h =>
      funext fun p => by
        rw [Fin.sum_univ_one] at h
        rw [Subsingleton.elim p 0]
        exact (mul_eq_zero.1 h).resolve_left ha0
    match i with
    | 0 =>
      refine ⟨0, ?_⟩
      rw [Matrix.mulVec_zero]
      exact hkill y ((lensMatrix_mulVec a 0 y (0 : Fin 1)).symm.trans (congrFun hy (0 : Fin 1)))
    | 2 =>
      refine ⟨0, ?_⟩
      rw [Matrix.mulVec_zero]
      exact hkill y ((lensMatrix_mulVec a 2 y (0 : Fin 1)).symm.trans (congrFun hy (0 : Fin 1)))
    | 1 =>
      obtain ⟨w', hw'⟩ := hw'
      rw [columnMatrix_mulVec, hd, show ∑ q, y q • g 2 q = y (0 : Fin 1) • e₂ from
        hone fun q => y q • g 2 q] at hw'
      obtain ⟨s, hs⟩ := hrel₂ _ _ ((c 2).equivFun.injective hw')
      refine ⟨fun _ => s, funext fun p => ?_⟩
      rw [lensMatrix_mulVec, sum_lensRank (2 + 1) (fun _ => s) (⟨0, Nat.one_pos⟩ : Fin (lensRank 3))]
      have := subsingleton_lensRank 2
      exact (congrArg y (Subsingleton.elim p _)).trans hs
    | i + 3 => exact ⟨0, funext fun q => q.elim0⟩
  have hmN : ∀ i, max m 3 < i → N i = 0 := fun i hi => hm i (lt_of_le_of_lt (le_max_left m 3) hi)
  have hmN' : ∀ i, max m 3 < i → lensRank i = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by have := le_max_right m 3; omega⟩
    rfl
  obtain ⟨hiff, u, hu⟩ := exists_unit_acyclicTorsion_eq_of_quasiIso ι (basisMatrix D c)
    (basisMatrix_mul D c) (lensMatrix a) (lensMatrix_mul a)
    (fun i => columnMatrix (c i) (g i)) hcomm hsurj₀ hinj₀ hsurj hinj (max m 3) hmN hmN'
  obtain ⟨hbr_iff, hbr⟩ := acyclicTorsion_extendScalars_eq_matrixComplex ι D c m hm
  obtain ⟨hcg_iff, hcg⟩ := acyclicTorsion_matrixComplex_congr
    (fun i => lensMatrix_map a ι i) (map_mul_map_eq_zero ι (lensMatrix_mul a))
    (lensMatrix_mul (ι a))
  refine ⟨hbr_iff.2 (hiff.2 (hcg_iff.2 (acyclic_lensMatrix (ι a) ha))), u, ?_⟩
  rw [hbr, hu, hcg, acyclicTorsion_lensMatrix (ι a) ha, div_eq_mul_inv]

end Comparison

end Torsion
