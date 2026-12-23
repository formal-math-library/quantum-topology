import Canon.Lemmas.OblomkovRozansky.RationalLie
import Canon.Lemmas.OblomkovRozansky.SliceModel
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Higher Chevalley–Eilenberg cohomology vanishes on the charts

On an intersection of chart opens the unipotent radical of `B` acts freely with a slice.  So the
forms of positive degree with values in the sections of any equivariant module are exact
(`PeriodicComplex.exists_ceMap_eq_localRep`): the normaliser `β` of the slice gives the operators
`β⁻¹ H β - H` of a contraction, and every section is killed by a polynomial with natural roots in
`∑ C a X a`, by induction on the length of the words in the infinitesimal action that kill it.
-/

noncomputable section

open MatrixFactorization Polynomial Matrix

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A] {W : Type*} [AddCommGroup W] [Module ℂ W]
  [Module A W] [IsScalarTower ℂ A W] {ρ : Representation ℂ (EquivGroup Unit n 1) W}
  {hρ : IsRationalRep unitFunctions ρ} {D : Root n 1 → Derivation ℂ A A}
  {β : Matrix (Fin n) (Fin n) A}

variable (β) in
/-- The matrix of the contraction of a normaliser. -/
def contractionMatrix : Matrix (Fin n) (Fin n) A :=
  β⁻¹ * diagonal (fun i : Fin n => ((n - (i : ℕ) : ℕ) : A)) * β -
    diagonal fun i : Fin n => ((n - (i : ℕ) : ℕ) : A)

variable (W β) in
/-- The operators of the contraction of a normaliser. -/
def contractionOperator (a : Root n 1) : Module.End ℂ W :=
  Algebra.lsmul ℂ ℂ W (contractionMatrix β a.row a.col)

omit [Algebra ℂ A] in
/-- The contraction of a normaliser is strictly upper triangular. -/
theorem contractionMatrix_eq_zero (hdet : IsUnit β.det) (hβ : β.BlockTriangular id) {i j : Fin n}
    (h : j ≤ i) : contractionMatrix β i j = 0 := by
  let _ := β.invertibleOfIsUnitDet hdet
  have hinv : β⁻¹.BlockTriangular id := blockTriangular_inv_of_blockTriangular hβ
  have hH := blockTriangular_diagonal (b := id) (fun i : Fin n => ((n - (i : ℕ) : ℕ) : A))
  rcases h.lt_or_eq with h | rfl
  · rw [contractionMatrix, Matrix.sub_apply, ((hinv.mul hH).mul hβ) h, hH h, sub_self]
  · have h1 : β⁻¹ j j * β j j = 1 := by
      rw [← mul_apply_self_of_blockTriangular hinv hβ, nonsing_inv_mul _ hdet, one_apply_eq]
    rw [contractionMatrix, Matrix.sub_apply, mul_apply_self_of_blockTriangular (hinv.mul hH) hβ,
      mul_diagonal, diagonal_apply_eq, mul_right_comm, h1, one_mul, sub_self]

/-- The contraction of a normaliser has the commutators of its entries. -/
theorem derivation_contractionMatrix (hdet : IsUnit β.det)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1) (b : Root n 1) :
    (contractionMatrix β).map (D b) = contractionMatrix β * Matrix.single b.row b.col 1 -
      Matrix.single b.row b.col 1 * contractionMatrix β +
      Matrix.single b.row b.col (((b.col : ℕ) - b.row : ℕ) : A) := by
  set H : Matrix (Fin n) (Fin n) A := diagonal fun i : Fin n => ((n - (i : ℕ) : ℕ) : A) with hH
  set E : Matrix (Fin n) (Fin n) A := Matrix.single b.row b.col 1 with hE
  have hmul : ∀ M N : Matrix (Fin n) (Fin n) A,
      (M * N).map (D b) = M.map (D b) * N + M * N.map (D b) := fun M N => by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
  have hH0 : H.map (D b) = 0 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [hH]
    · simp [hH, diagonal_apply_ne _ h]
  have h1 : (1 : Matrix (Fin n) (Fin n) A).map (D b) = 0 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [one_apply_ne h]
  have hinv : β⁻¹.map (D b) = -(E * β⁻¹) := by
    have h := hmul β⁻¹ β
    rw [nonsing_inv_mul _ hdet, h1, hD b, ← mul_assoc, nonsing_inv_mul _ hdet, one_mul] at h
    calc β⁻¹.map (D b) = β⁻¹.map (D b) * β * β⁻¹ := by
          rw [mul_assoc, mul_nonsing_inv _ hdet, mul_one]
      _ = -(E * β⁻¹) := by rw [eq_neg_of_add_eq_zero_left h.symm, neg_mul]
  have hsub : ((((b.col : ℕ) - b.row : ℕ) : A)) =
      ((n - (b.row : ℕ) : ℕ) : A) - ((n - (b.col : ℕ) : ℕ) : A) := by
    have := Fin.lt_def.1 b.row_lt_col
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    congr 1
    omega
  have hHE : H * E - E * H = Matrix.single b.row b.col (((b.col : ℕ) - b.row : ℕ) : A) := by
    ext i j
    rw [Matrix.sub_apply, hH, diagonal_mul, mul_diagonal, hE]
    by_cases h : b.row = i ∧ b.col = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsub]
    · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]
  rw [← hHE, contractionMatrix, ← hH, Matrix.map_sub _ (map_sub (D b)), hH0, sub_zero, hmul, hmul,
    hH0, hinv, hD b, mul_zero, add_zero, neg_mul, neg_mul, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- The infinitesimal action on the entries of the contraction of a normaliser. -/
theorem derivation_contractionMatrix_apply (hdet : IsUnit β.det) (hβ : β.BlockTriangular id)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1) (b c : Root n 1) :
    D b (contractionMatrix β c.row c.col) =
      (if c = b then (((b.col : ℕ) - b.row : ℕ) : A) else 0) +
        (if c.row < b.row ∧ c.col = b.col then contractionMatrix β c.row b.row else 0) -
        if c.row = b.row ∧ b.col < c.col then contractionMatrix β b.col c.col else 0 := by
  rw [← Matrix.map_apply (f := D b), derivation_contractionMatrix hdet hD, Matrix.add_apply,
    Matrix.sub_apply, sub_add_eq_add_sub,
    add_comm ((contractionMatrix β * Matrix.single b.row b.col (1 : A) :
      Matrix (Fin n) (Fin n) A) c.row c.col)]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases h : c = b
    · subst h
      simp
    · rw [if_neg h, Matrix.single_apply_of_ne]
      exact fun hh => h (Root.ext (Subsingleton.elim _ _) hh.1.symm hh.2.symm)
  · by_cases h : c.col = b.col
    · rw [h, Matrix.mul_single_apply_same, mul_one]
      split_ifs with h'
      · rfl
      · exact contractionMatrix_eq_zero hdet hβ (not_lt.1 fun hlt => h' ⟨hlt, rfl⟩)
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, if_neg fun hh => h hh.2]
  · by_cases h : c.row = b.row
    · rw [h, Matrix.single_mul_apply_same, one_mul]
      split_ifs with h'
      · rfl
      · exact contractionMatrix_eq_zero hdet hβ (not_lt.1 fun hlt => h' ⟨rfl, hlt⟩)
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, if_neg fun hh => h hh.1]

/-- The operators of the contraction have the commutators of a slice. -/
theorem hasSliceCommutators_contractionOperator (hdet : IsUnit β.det) (hβ : β.BlockTriangular id)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1)
    (hsemi : ∀ a f w, rootLie hρ a (f • w) = D a f • w + f • rootLie hρ a w) :
    HasSliceCommutators hρ (contractionOperator W β) fun a => (a.col : ℕ) - a.row := by
  intro b c
  refine LinearMap.ext fun w => ?_
  have hentry := derivation_contractionMatrix_apply hdet hβ hD b c
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, contractionOperator,
    Algebra.lsmul_coe, hsemi, add_sub_cancel_right, hentry, sub_smul, add_smul, ite_smul,
    zero_smul, apply_ite (fun L : Module.End ℂ W => L w),
    LinearMap.zero_apply, LinearMap.smul_apply, Module.End.one_apply, dite_eq_ite,
    Nat.cast_smul_eq_nsmul]

/-- The derivation of the slice multiplies the entries of the normaliser by natural numbers. -/
theorem slice_derivation_entry (hdet : IsUnit β.det) (hβ : β.BlockTriangular id)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1) (r s : Fin n) :
    (∑ a, LinearMap.mulLeft ℂ (contractionMatrix β a.row a.col) ∘ₗ (D a).toLinearMap) (β r s) =
      (((s : ℕ) - r : ℕ) : ℂ) • β r s := by
  set L := ∑ a, LinearMap.mulLeft ℂ (contractionMatrix β a.row a.col) ∘ₗ (D a).toLinearMap with hL
  have happ : ∀ f, L f = ∑ a, contractionMatrix β a.row a.col * D a f := fun f => by
    simp [hL, LinearMap.sum_apply]
  have hsum : L (β r s) = (β * contractionMatrix β) r s := by
    rw [happ, Matrix.mul_apply]
    have hterm : ∀ a : Root n 1,
        D a (β r s) = if a.col = s then β r a.row else 0 := fun a => by
      rw [← Matrix.map_apply (f := D a), hD a]
      split_ifs with h
      · rw [← h, Matrix.mul_single_apply_same, mul_one]
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h)]
    simp only [hterm]
    rw [← Fintype.sum_of_injective
      (fun p : {p : Fin n // p < s} => (Root.mk 0 p.1 s p.2 : Root n 1))
      (fun p q e => Subtype.ext (congrArg Root.row e))
      (fun p : {p : Fin n // p < s} => β r p.1 * contractionMatrix β p.1 s) _
      (fun a ha => by
        rw [if_neg fun h => ha ⟨⟨a.row, a.row_lt_col.trans_eq h⟩,
          Root.ext (Subsingleton.elim _ _) rfl h.symm⟩, mul_zero])
      fun p => by rw [if_pos rfl, mul_comm]]
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun p hp => by
        rw [contractionMatrix_eq_zero hdet hβ (not_lt.1 fun h => hp ⟨⟨p, h⟩, rfl⟩), mul_zero])
      fun p => rfl
  rw [hsum, contractionMatrix, mul_sub, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  rcases lt_or_ge s r with h | h
  · simp [hβ h]
  rw [Algebra.smul_def, map_natCast, mul_comm (β r s), ← sub_mul]
  congr 1
  have := Fin.le_def.1 h
  rw [sub_eq_iff_eq_add, ← Nat.cast_add]
  congr 1
  omega

/-- The derivation of the slice has natural eigenvalues. -/
theorem iSup_eigenspace_slice_derivation (hdet : IsUnit β.det) (hβ : β.BlockTriangular id)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1) {S : Set A}
    (hS : ∀ a, ∀ c ∈ S, D a c = 0)
    (hgen : Algebra.adjoin ℂ (S ∪ Set.range fun p : Fin n × Fin n => β p.1 p.2) = ⊤) :
    ⨆ k : ℕ, Module.End.eigenspace (∑ a, LinearMap.mulLeft ℂ (contractionMatrix β a.row a.col) ∘ₗ
      (D a).toLinearMap) (k : ℂ) = ⊤ := by
  set L := ∑ a, LinearMap.mulLeft ℂ (contractionMatrix β a.row a.col) ∘ₗ (D a).toLinearMap with hL
  have happ : ∀ f, L f = ∑ a, contractionMatrix β a.row a.col * D a f := fun f => by
    simp [hL, LinearMap.sum_apply]
  refine iSup_eigenspace_eq_top_of_generators (fun x y => ?_) hgen ?_
  · simp only [happ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Derivation.leibniz, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rintro g (hg | ⟨⟨r, s⟩, rfl⟩)
  · exact ⟨0, by simp [happ, hS _ g hg]⟩
  exact ⟨_, slice_derivation_entry hdet hβ hD r s⟩

/-- **The forms of positive degree on a semilinear module over a slice are exact.** -/
theorem exists_ceMap_eq_of_slice (hdet : IsUnit β.det) (hβ : β.BlockTriangular id)
    (hD : ∀ a, β.map (D a) = β * Matrix.single a.row a.col 1) {S : Set A}
    (hS : ∀ a, ∀ c ∈ S, D a c = 0)
    (hgen : Algebra.adjoin ℂ (S ∪ Set.range fun p : Fin n × Fin n => β p.1 p.2) = ⊤)
    (hsemi : ∀ a f w, rootLie hρ a (f • w) = D a f • w + f • rootLie hρ a w)
    {x : Finset (Root n 1) → W} (hx₀ : x ∅ = 0) (hx : ceMap hρ x = 0) :
    ∃ y, ceMap hρ y = x := by
  refine exists_ceMap_eq (C := contractionOperator W β) (fun a => (a.col : ℕ) - a.row)
    (fun a => Nat.sub_pos_of_lt (Fin.lt_def.1 a.row_lt_col))
    (hasSliceCommutators_contractionOperator hdet hβ hD hsemi) ?_ hx₀ hx
  set Λ := eulerLie hρ (contractionOperator W β) with hΛ
  let N : Submodule ℂ W :=
    { carrier := {w | ∃ p : ℂ[X], (∀ r : ℂ, (∀ k : ℕ, r ≠ k) → p.eval r ≠ 0) ∧ aeval Λ p w = 0}
      zero_mem' := ⟨1, fun r _ => by simp, map_zero _⟩
      add_mem' := fun {v w} ⟨p, hp, hv⟩ ⟨q, hq, hw⟩ =>
        ⟨p * q, fun r hr => by rw [eval_mul]; exact mul_ne_zero (hp r hr) (hq r hr), by
          rw [map_add]
          conv_lhs => arg 1; rw [mul_comm p q, map_mul, Module.End.mul_apply, hv, map_zero]
          rw [map_mul, Module.End.mul_apply, hw, map_zero, add_zero]⟩
      smul_mem' := fun c w ⟨p, hp, hw⟩ => ⟨p, hp, by rw [map_smul, hw, smul_zero]⟩ }
  suffices key : ∀ j, ∀ w ∈ annihilatedFiltration (rootLie hρ) Set.univ j, ∀ f : A, f • w ∈ N by
    intro w
    obtain ⟨j, hj⟩ := exists_mem_filtration_rootLie hρ w
    have := key j w hj 1
    rwa [one_smul] at this
  intro j
  induction j with
  | zero =>
    intro w hw f
    rw [(Submodule.mem_bot ℂ).1 hw, smul_zero]
    exact N.zero_mem
  | succ j ih =>
    intro w hw f
    have hf := (iSup_eigenspace_slice_derivation hdet hβ hD hS hgen).symm ▸
      (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ A))
    induction hf using Submodule.iSup_induction' with
    | zero => rw [zero_smul]; exact N.zero_mem
    | add f g _ _ hf hg => rw [add_smul]; exact N.add_mem hf hg
    | mem k f hf =>
      set rest := ∑ a, (contractionMatrix β a.row a.col * f) • rootLie hρ a w with hrest
      have heig : Λ (f • w) = (k : ℂ) • (f • w) + rest := by
        have h := congrArg (fun g => g • w) (Module.End.mem_eigenspace_iff.1 hf)
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Derivation.coeFn_coe, Finset.sum_smul, smul_assoc] at h
        rw [← h, hrest, ← Finset.sum_add_distrib, hΛ, eulerLie, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [contractionOperator, hsemi, smul_add, mul_smul]
      obtain ⟨p, hp, hpr⟩ : rest ∈ N := N.sum_mem fun a _ =>
        ih _ (mem_annihilatedFiltration_succ.1 hw a (Set.mem_univ a)) _
      refine ⟨p * (Polynomial.X - Polynomial.C (k : ℂ)), fun r hr => ?_, ?_⟩
      · rw [eval_mul, eval_sub, eval_X, eval_C]
        exact mul_ne_zero (hp r hr) (sub_ne_zero.2 (hr k))
      · rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
          Module.algebraMap_end_apply, heig, add_sub_cancel_left]
        exact hpr

/-- The functions on an intersection of chart opens with the extended infinitesimal action and a
normaliser of a slice. -/
theorem exists_normaliser_chartOpen {T : Finset (Fin n → List (Fin 2))}
    {w : Fin n → List (Fin 2)} (hw : w ∈ T) (L : Type*) [CommRing L] [Algebra ℂ L]
    [Algebra (functions n) L] [IsScalarTower ℂ (functions n) L]
    [IsLocalization.Away (∏ w ∈ T, chartMinor w : functions n) L] :
    ∃ (D : Root n 1 → Derivation ℂ L L) (γ : Matrix (Fin n) (Fin n) L) (S : Set L),
      (∀ a f, D a (algebraMap (functions n) L f) =
        algebraMap (functions n) L (rootDerivation a f)) ∧
      IsUnit γ.det ∧ γ.BlockTriangular id ∧
      (∀ a, γ.map (D a) = γ * Matrix.single a.row a.col 1) ∧ (∀ a, ∀ c ∈ S, D a c = 0) ∧
      Algebra.adjoin ℂ (S ∪ Set.range fun p : Fin n × Fin n => γ p.1 p.2) = ⊤ := by
  choose D hD using fun a : Unit × PosRoot n =>
    exists_derivation_localization (Submonoid.powers (∏ w' ∈ T, chartMinor w' : functions n))
      L (rootDerivation ⟨0, a.2.1.1, a.2.1.2, a.2.2⟩)
  have hgen' := adjoin_chartRing (L := L) (T := T) (w := w)
  have hT : ∀ w' ∈ (T : Set (Fin n → List (Fin 2))), _ :=
    fun w' hw' => isUnit_cornerMinors_chartRing (L := L) (Finset.mem_coe.1 hw')
  obtain ⟨hβD, hS, hgen⟩ := SliceModel.sliceFunctions_spec (D := D) (w := w)
    (T := (T : Set (Fin n → List (Fin 2))))
    (Z := fun b => (genericPair n b).map (algebraMap (functions n) L))
    (v := algebraMap (functions n) L ∘ vecEntry)
    (fun a b => map_rootDerivation_genericPair (hD a) b)
    (fun a => map_rootDerivation_vecEntry (hD a))
    (isUnit_cornerMinors_chartRing hw) hT hgen'
  refine ⟨fun a => D ((), ⟨(a.row, a.col), a.row_lt_col⟩), _, _, fun a f => ?_,
    isUnit_det_upperNormaliser (isUnit_cornerMinors_chartRing (L := L) hw),
    blockTriangular_upperNormaliser _, fun a => hβD _, fun a => hS _, hgen⟩
  rw [hD]
  obtain ⟨k, i, j, h⟩ := a
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rfl

namespace PeriodicComplex

variable (P : PeriodicComplex n)

/-- The infinitesimal action on the sections over an intersection of charts is semilinear over
the functions there. -/
theorem rootLie_smul_localRep {J : Finset (ChartIndex n)} {a : Root n 1}
    {E : Derivation ℂ (Localization (Submonoid.powers (coverFunction J)))
      (Localization (Submonoid.powers (coverFunction J)))}
    (hE : ∀ g, E (algebraMap (functions n) _ g) = algebraMap (functions n) _ (rootDerivation a g))
    (f : Localization (Submonoid.powers (coverFunction J))) (y : P.Local J) :
    rootLie (P.isRationalRep_localRep J) a (f • y) =
      E f • y + f • rootLie (P.isRationalRep_localRep J) a y := by
  obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj (Submonoid.powers (coverFunction J)) f
  set φ := algebraMap (functions n) (Localization (Submonoid.powers (coverFunction J)))
  dsimp only at hgs
  have hlin : ∀ (g : functions n) (z : P.Local J),
      rootLie (P.isRationalRep_localRep J) a (φ g • z) =
        E (φ g) • z + φ g • rootLie (P.isRationalRep_localRep J) a z := fun g z => by
    rw [hE, algebraMap_smul, algebraMap_smul, algebraMap_smul]
    exact rootLie_smul (P.isRationalRep_localRep J) (fun h g z => localRep_smul J h g z) a g z
  refine (IsLocalization.map_units (Localization (Submonoid.powers (coverFunction J))) s).smul_left_cancel.1 ?_
  have h1 := hlin s (f • y)
  rw [smul_smul, mul_comm (φ s), hgs, hlin, ← hgs, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    at h1
  rw [smul_add, smul_smul, smul_smul, eq_sub_of_add_eq' h1.symm, mul_comm (φ s) f,
    mul_comm (φ s) (E f)]
  simp only [add_smul, mul_smul, smul_comm (E (φ s)) f]
  abel

/-- **Higher Chevalley–Eilenberg cohomology vanishes on an intersection of charts.** -/
theorem exists_ceMap_eq_localRep {J : Finset (ChartIndex n)} (hJ : J.Nonempty)
    {x : Finset (Root n 1) → P.Local J} (hx₀ : x ∅ = 0)
    (hx : ceMap (P.isRationalRep_localRep J) x = 0) :
    ∃ y, ceMap (P.isRationalRep_localRep J) y = x := by
  classical
  obtain ⟨w₀, hw₀⟩ := hJ
  have hprod : ∏ w ∈ J.image (fun w => ofLex w.1), chartMinor w = coverFunction J :=
    Finset.prod_image fun u _ v _ h => Subtype.ext (ofLex.injective h)
  have : IsLocalization.Away (∏ w ∈ J.image (fun w => ofLex w.1), chartMinor w : functions n)
      (Localization (Submonoid.powers (coverFunction J))) := by
    rw [hprod]
    infer_instance
  obtain ⟨D, γ, S, hD, hdet, hγ, hγD, hS, hgen⟩ := exists_normaliser_chartOpen
    (T := J.image fun w => ofLex w.1)
    (Finset.mem_image_of_mem _ hw₀) (Localization (Submonoid.powers (coverFunction J)))
  exact exists_ceMap_eq_of_slice hdet hγ hγD hS hgen
    (fun a f y => P.rootLie_smul_localRep (hD a) f y) hx₀ hx

end PeriodicComplex

end OblomkovRozansky
