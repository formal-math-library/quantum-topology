import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Conjugation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork

/-!
# The change of basis carried along a braid

A matrix on two neighbouring sites that is conjugated by products of one-site matrices stays so on
every tensor power. Hence the matrix of a braid word in Kashaev's R-matrix, closed up by `μ`, is a
conjugate of its state sum in a variable colour at `A = exp (π i / 2N)`.

## Main results

* `Canon.Kashaev.openTrace_eq_of_colourTrace`
-/

noncomputable section

open Finset Matrix

namespace Canon.Kashaev

section Sites

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {n : ℕ}

/-- The tensor product of one matrix for each site. -/
def siteMatrix (V : Fin n → Matrix ι ι K) : Matrix (Fin n → ι) (Fin n → ι) K :=
  of fun g f => ∏ p, V p (g p) (f p)

omit [DecidableEq ι] in
/-- Tensor products multiply site by site. -/
theorem siteMatrix_mul (V W : Fin n → Matrix ι ι K) :
    siteMatrix V * siteMatrix W = siteMatrix fun p => V p * W p := by
  ext g f
  simp only [siteMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, prod_mul_distrib]

omit [Fintype ι] in
/-- The tensor product of identities is the identity. -/
theorem siteMatrix_one : siteMatrix (fun _ : Fin n => (1 : Matrix ι ι K)) = 1 := by
  ext g f
  by_cases h : g = f
  · simp [siteMatrix, h, Matrix.one_apply]
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h, siteMatrix, Matrix.of_apply]
    exact prod_eq_zero (mem_univ p) (Matrix.one_apply_ne hp)

omit [Fintype ι] in
/-- A tensor product of diagonal matrices is diagonal. -/
theorem siteMatrix_diagonal (d : Fin n → ι → K) :
    siteMatrix (fun p => diagonal (d p)) = diagonal fun g => ∏ p, d p (g p) := by
  ext g f
  by_cases h : g = f
  · simp [siteMatrix, h]
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, siteMatrix, Matrix.of_apply]
    exact prod_eq_zero (mem_univ p) (diagonal_apply_ne _ hp)

open QHolonomicity.WeightModule (localMatrix)

/-- A row of a two-site matrix only changes the two sites. -/
theorem sum_localMatrix_mul (B : Matrix (ι × ι) (ι × ι) K) (i : Fin n) (g : Fin (n + 1) → ι)
    (F : (Fin (n + 1) → ι) → K) :
    ∑ h, localMatrix B i g h * F h = ∑ x : ι × ι, B (g i.castSucc, g i.succ) x *
      F (Function.update (Function.update g i.castSucc x.1) i.succ x.2) := by
  classical
  simp only [localMatrix, Matrix.of_apply, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun h => (h i.castSucc, h i.succ))
    (fun x => Function.update (Function.update g i.castSucc x.1) i.succ x.2)
    (fun _ _ => mem_univ _) (fun x _ => ?_) (fun h hh => ?_) (fun x _ => ?_) fun h hh => ?_
  · exact mem_filter.2 ⟨mem_univ _, fun j hl hr => by
      rw [Function.update_of_ne hr, Function.update_of_ne hl]⟩
  · funext j
    rcases eq_or_ne j i.succ with rfl | hr
    · rw [Function.update_self]
    rw [Function.update_of_ne hr]
    rcases eq_or_ne j i.castSucc with rfl | hl
    · rw [Function.update_self]
    rw [Function.update_of_ne hl]
    exact (mem_filter.1 hh).2 j hl hr
  · simp [Function.update_of_ne (Fin.castSucc_lt_succ (i := i)).ne]
  · have : Function.update (Function.update g i.castSucc (h i.castSucc)) i.succ (h i.succ) = h := by
      funext j
      rcases eq_or_ne j i.succ with rfl | hr
      · rw [Function.update_self]
      rw [Function.update_of_ne hr]
      rcases eq_or_ne j i.castSucc with rfl | hl
      · rw [Function.update_self]
      rw [Function.update_of_ne hl]
      exact (mem_filter.1 hh).2 j hl hr
    rw [this]

/-- A column of a two-site matrix only changes the two sites. -/
theorem sum_mul_localMatrix (B : Matrix (ι × ι) (ι × ι) K) (i : Fin n) (f : Fin (n + 1) → ι)
    (F : (Fin (n + 1) → ι) → K) :
    ∑ h, F h * localMatrix B i h f = ∑ x : ι × ι,
      F (Function.update (Function.update f i.castSucc x.1) i.succ x.2) *
        B x (f i.castSucc, f i.succ) := by
  have hT : ∀ h, localMatrix B i h f = localMatrix B.transpose i f h := fun h => by
    simp only [localMatrix, Matrix.of_apply, Matrix.transpose_apply, eq_comm]
  simp only [hT, mul_comm (F _)]
  exact sum_localMatrix_mul _ i f F

omit [Fintype ι] [DecidableEq ι] in
/-- A product over the sites, the two neighbours apart. -/
theorem prod_update_pair (φ : Fin (n + 1) → ι → K) (i : Fin n) (g : Fin (n + 1) → ι) (x : ι × ι) :
    ∏ p, φ p (Function.update (Function.update g i.castSucc x.1) i.succ x.2 p) =
      φ i.castSucc x.1 * φ i.succ x.2 *
        ∏ p ∈ univ \ {i.castSucc, i.succ}, φ p (g p) := by
  classical
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  rw [← prod_sdiff (subset_univ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))),
    prod_pair hne, Function.update_self, Function.update_of_ne hne, Function.update_self, mul_comm]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hp
  rw [Function.update_of_ne hp.2.2, Function.update_of_ne hp.2.1]

/-- A two-site matrix conjugated on two sites stays conjugated on the tensor power. -/
theorem localMatrix_mul_siteMatrix {B C : Matrix (ι × ι) (ι × ι) K} {c : K}
    (V : Fin (n + 1) → Matrix ι ι K) (i : Fin n)
    (h : B * (of fun s t => V i.castSucc s.1 t.1 * V i.succ s.2 t.2) =
      c • ((of fun s t => V i.castSucc s.1 t.1 * V i.succ s.2 t.2) * C)) :
    localMatrix B i * siteMatrix V = c • (siteMatrix V * localMatrix C i) := by
  ext g f
  have h' := congrFun (congrFun h (g i.castSucc, g i.succ)) (f i.castSucc, f i.succ)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h'
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, sum_localMatrix_mul,
    sum_mul_localMatrix, smul_eq_mul]
  simp only [siteMatrix, Matrix.of_apply]
  simp only [prod_update_pair (fun p y => V p y (f p)),
    prod_update_pair (fun p y => V p (g p) y)]
  rw [mul_sum] at h' ⊢
  calc _ = (∑ x : ι × ι, B (g i.castSucc, g i.succ) x *
        (V i.castSucc x.1 (f i.castSucc) * V i.succ x.2 (f i.succ))) *
        ∏ p ∈ univ \ {i.castSucc, i.succ}, V p (g p) (f p) := by
        rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    _ = _ := by
        rw [h', sum_mul]; exact sum_congr rfl fun x _ => by ring

/-- The partial trace over all sites but the first only sees the conjugation at the first. -/
theorem sum_cons_conj {V W : Fin (n + 1) → Matrix ι ι K}
    (hWV : ∀ p : Fin n, W p.succ * V p.succ = 1) (Z : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K)
    (i j : ι) :
    ∑ h : Fin n → ι, (siteMatrix V * Z * siteMatrix W) (Fin.cons i h) (Fin.cons j h) =
      (V 0 * (of fun a b => ∑ h : Fin n → ι, Z (Fin.cons a h) (Fin.cons b h)) * W 0) i j := by
  have hone : siteMatrix (fun p : Fin n => W p.succ) * siteMatrix (fun p : Fin n => V p.succ) =
      1 := by
    simp only [siteMatrix_mul, hWV, siteMatrix_one]
  have hsplit : ∀ φ : (Fin (n + 1) → ι) → K,
      ∑ g, φ g = ∑ a, ∑ g' : Fin n → ι, φ (Fin.cons a g') := fun φ => by
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    rfl
  have hinner : ∀ g' f' : Fin n → ι,
      ∑ h : Fin n → ι, (∏ p, V p.succ (h p) (g' p)) * ∏ p, W p.succ (f' p) (h p) =
        if f' = g' then 1 else 0 := fun g' f' => by
    have := congrFun (congrFun hone f') g'
    rw [Matrix.one_apply, Matrix.mul_apply] at this
    rw [← this]
    exact sum_congr rfl fun h _ => mul_comm _ _
  simp only [Matrix.mul_apply, Matrix.of_apply, hsplit, siteMatrix, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  calc _ = ∑ f' : Fin n → ι, ∑ a, ∑ g' : Fin n → ι, V 0 i a * Z (Fin.cons a g') (Fin.cons b f') *
        W 0 b j * ∑ h : Fin n → ι, (∏ p, V p.succ (h p) (g' p)) * ∏ p, W p.succ (f' p) (h p) := by
        refine sum_congr rfl fun f' _ => ?_
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun g' _ => sum_congr rfl fun h _ => by ring
    _ = _ := by
        simp only [hinner, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
        rw [sum_comm]

end Sites

open MelvinMorton (wordMatrix letterMatrix colourWeight edgeWeight)

variable {N n : ℕ} [NeZero N]

/-- The crossing weights at the root of unity, as the weights of a word matrix. -/
def rootWeight (N : ℕ) (pos : Bool) (u l u' l' : Fin N) : ℂ :=
  colourWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) pos u l u' l'

/-- The weight of an edge round the axis at the root of unity. -/
def rootEdge (N : ℕ) (y : Fin N) : ℂ :=
  edgeWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) (-1) (y : ℕ)

/-- The change of basis on the site `p`. -/
def siteBase (N : ℕ) (p : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun t y => fourier N t y * twistFactor N y ^ p

/-- The inverse of the change of basis on the site `p`. -/
def siteBaseInv (N : ℕ) (p : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun y t => (twistFactor N y ^ p)⁻¹ * fourierInv N y t

/-- The change of basis on a site is invertible. -/
theorem siteBaseInv_mul (p : ℕ) : siteBaseInv N p * siteBase N p = 1 := by
  ext y y'
  have h := congrFun (congrFun (fourierInv_mul_fourier (N := N)) y) y'
  rw [Matrix.mul_apply] at h ⊢
  calc ∑ t, siteBaseInv N p y t * siteBase N p t y'
      = (twistFactor N y ^ p)⁻¹ * twistFactor N y' ^ p *
          ∑ t, fourierInv N y t * fourier N t y' := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by simp only [siteBase, siteBaseInv, Matrix.of_apply]; ring
    _ = _ := by
        rw [h]
        rcases eq_or_ne y y' with rfl | hy
        · have htw : twistFactor N y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
            (zpow_ne_zero _ (quarterRoot N).ne_zero)
          rw [inv_mul_cancel₀ (pow_ne_zero _ htw), one_mul]
        · rw [Matrix.one_apply_ne hy, mul_zero]

omit [NeZero N] in
/-- The matrix of a letter in the root weights is the two-site crossing matrix at its place. -/
theorem letterMatrix_rootWeight (a : Fin n × Bool) :
    letterMatrix (n := n + 1) (rootWeight N) a =
      QHolonomicity.WeightModule.localMatrix (colourMatrix N a.2) a.1 := by
  ext s t
  have hl : BraidGroup.left (n := n + 1) a.1 = a.1.castSucc := Fin.ext rfl
  have hr : BraidGroup.right (n := n + 1) a.1 = a.1.succ := Fin.ext rfl
  simp only [letterMatrix, QHolonomicity.WeightModule.localMatrix, colourMatrix, rootWeight,
    Matrix.of_apply, hl, hr, eq_comm]

omit [NeZero N] in
/-- A crossing keeps the sum of the two labels. -/
theorem colourMatrix_ne_zero {pos : Bool} {x t : Fin N × Fin N}
    (h : colourMatrix N pos x t ≠ 0) : (x.1 : ℕ) + x.2 = t.1 + t.2 := by
  cases pos <;> simp only [colourMatrix, colourWeight, Matrix.of_apply, Bool.false_eq_true,
    if_false, if_true, ne_eq] at h <;> split_ifs at h with hc <;>
    first | omega | exact absurd rfl h

/-- A crossing in Kashaev's matrix, on the changed bases of two neighbouring sites. -/
theorem ite_rMatrix_mul_siteBase (pos : Bool) (p : ℕ) :
    (if pos then rMatrix N else (rMatrix N)⁻¹) *
        (of fun s t => siteBase N p s.1 t.1 * siteBase N (p + 1) s.2 t.2) =
      ((-root N) ^ (if pos then 1 else -1 : ℤ)) •
        ((of fun s t => siteBase N p s.1 t.1 * siteBase N (p + 1) s.2 t.2) *
          colourMatrix N pos) := by
  set φ : Fin N × Fin N → ℂ := fun t => (twistFactor N t.1 * twistFactor N t.2) ^ p with hφ
  have hbase : (of fun s t => siteBase N p s.1 t.1 * siteBase N (p + 1) s.2 t.2) =
      pairBase N * diagonal φ := by
    ext s t
    rw [Matrix.mul_diagonal]
    simp only [siteBase, pairBase, hφ, Matrix.of_apply]
    ring
  have hcomm : diagonal φ * colourMatrix N pos = colourMatrix N pos * diagonal φ := by
    ext x t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : colourMatrix N pos x t = 0
    · rw [h, mul_zero, zero_mul]
    · have hA := (quarterRoot N).ne_zero
      have he : φ x = φ t := by
        simp only [hφ, twistFactor]
        rw [mul_mul_mul_comm, mul_mul_mul_comm ((-1 : ℂ) ^ (t.1 : ℕ)), ← pow_add, ← pow_add,
          colourMatrix_ne_zero h, ← zpow_add₀ hA, ← zpow_add₀ hA]
        congr 3
        have := colourMatrix_ne_zero h
        omega
      rw [he, mul_comm]
  rw [hbase, ← mul_assoc, ite_rMatrix_mul_pairBase, Matrix.smul_mul, mul_assoc, mul_assoc, hcomm]

/-- The change of basis on all sites. -/
def wordBase (N n : ℕ) : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) ℂ :=
  siteMatrix fun p => siteBase N p

/-- A braid word in Kashaev's matrices is conjugate to it in the root weights. -/
theorem braidMatrix_mul_wordBase (w : BraidWord (n + 1)) :
    braidMatrix N w * wordBase N n =
      ((-root N) ^ (BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd) •
        (wordBase N n * wordMatrix w (rootWeight N)) := by
  induction w with
  | nil => simp [braidMatrix, wordMatrix, BraidGroup.ofWord]
  | cons a w ih =>
    obtain ⟨(i : Fin n), pos⟩ := a
    have hroot : -root N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
    have hstep : QHolonomicity.WeightModule.localMatrix
        (if pos then rMatrix N else (rMatrix N)⁻¹) i * wordBase N n =
        ((-root N) ^ (if pos then 1 else -1 : ℤ)) •
          (wordBase N n * QHolonomicity.WeightModule.localMatrix (colourMatrix N pos) i) :=
      localMatrix_mul_siteMatrix _ i (by
        simpa only [Fin.val_castSucc, Fin.val_succ] using ite_rMatrix_mul_siteBase pos (i : ℕ))
    have hexp : (BraidGroup.exponentSum (BraidGroup.ofWord ((i,
        pos) :: w : BraidWord (n + 1)))).toAdd =
        (if pos then 1 else -1 : ℤ) + (BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd := by
      rw [BraidGroup.ofWord_cons, map_mul, toAdd_mul]
      cases pos <;> simp [BraidGroup.exponentSum_σ]
    have ih' : braidMatrix N w * wordBase N n = _ := ih
    rw [show braidMatrix N ((i, pos) :: w : BraidWord (n + 1)) =
        QHolonomicity.WeightModule.localMatrix
      (if pos then rMatrix N else (rMatrix N)⁻¹) i * braidMatrix N w from rfl, mul_assoc, ih',
      Matrix.mul_smul, ← mul_assoc, hstep, Matrix.smul_mul, smul_smul, hexp, zpow_add₀ hroot,
      mul_comm, mul_assoc]
    congr 1
    rw [show wordMatrix ((i, pos) :: w : BraidWord (n + 1)) (rootWeight N) =
      letterMatrix (n := n + 1) (rootWeight N) (i, pos) * wordMatrix w (rootWeight N) from rfl,
      letterMatrix_rootWeight]

/-- The closing matrix is diagonal on a changed basis. -/
theorem muMatrix_mul_siteBase (p : ℕ) :
    muMatrix N * siteBase N p = siteBase N p * diagonal (rootEdge N) := by
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hq0 := root_ne_zero hq
  have hA := (quarterRoot N).ne_zero
  ext t y
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hiff : ∀ j : Fin N, (t : ℕ) = ((j : ℕ) + 1) % N ↔ j = t - 1 := fun j => by
    rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod, eq_comm]
  rw [sum_eq_single (t - 1) (fun j _ hj => by
    rw [muMatrix, Matrix.of_apply, if_neg fun h => hj ((hiff j).1 h), zero_mul])
    (fun h => absurd (mem_univ _) h)]
  have hmod := (hiff (t - 1)).2 rfl
  rw [muMatrix, Matrix.of_apply, if_pos hmod]
  simp only [siteBase, fourier, Matrix.of_apply, rootEdge, edgeWeight, Units.val_mul,
    Units.val_zpow_eq_zpow_val]
  have hZ : ((quarterRoot N : ℂ) ^ (N : ℤ)) ^ (-(2 * (-1 : ℤ))) = -1 := by
    rw [← zpow_mul, show (N : ℤ) * -(2 * (-1 : ℤ)) = 2 * N by ring, quarterRoot_zpow_two_mul]
  have key : squareRoot N ^ ((((t - 1 : Fin N) : ℕ) : ℤ) * ((y : ℕ) + 1)) * root N =
      squareRoot N ^ ((t : ℤ) * ((y : ℕ) + 1)) *
        (quarterRoot N : ℂ) ^ (2 * (-1 : ℤ) * (2 * ((y : ℕ) : ℤ) + 1)) := by
    rw [zpow_eq_zpow hq (x := (t : ℤ) * ((y : ℕ) + 1))
      (y := ((((t - 1 : Fin N) : ℕ) : ℤ) + 1) * ((y : ℕ) + 1))
      (by
        rw [← sub_mul]
        refine Dvd.dvd.mul_right ?_ _
        rw [hmod, Int.natCast_emod, Nat.cast_add, Nat.cast_one, ← dvd_neg, neg_sub]
        exact Int.dvd_self_sub_emod),
      squareRoot_eq_zpow, ← quarterRoot_sq, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hA,
      ← zpow_add₀ hA]
    congr 1
    ring
  rw [hZ]
  linear_combination -(gaugeFactor N y * twistFactor N y ^ p) * key

omit [NeZero N] in
/-- A braid word in the root weights keeps the sum of the labels. -/
theorem preservesWeight_wordMatrix_rootWeight (w : BraidWord (n + 1)) :
    QHolonomicity.PreservesWeight (fun g : Fin (n + 1) → Fin N => ∑ p, ((g p : ℕ) : ℤ))
      (wordMatrix w (rootWeight N)) := by
  induction w with
  | nil => exact QHolonomicity.PreservesWeight.one _
  | cons a w ih =>
    obtain ⟨(i : Fin n), pos⟩ := a
    rw [show wordMatrix ((i, pos) :: w : BraidWord (n + 1)) (rootWeight N) =
      letterMatrix (n := n + 1) (rootWeight N) (i, pos) * wordMatrix w (rootWeight N) from rfl,
      letterMatrix_rootWeight]
    refine QHolonomicity.PreservesWeight.mul (fun g f hgf => ?_) ih
    simp only [QHolonomicity.WeightModule.localMatrix, Matrix.of_apply] at hgf
    split_ifs at hgf with hc
    · have h2 := colourMatrix_ne_zero hgf
      have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have hs := subset_univ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))
      rw [← sum_sdiff hs, ← sum_sdiff hs, sum_pair hne, sum_pair hne,
        sum_congr rfl fun p hp => show ((g p : ℕ) : ℤ) = (f p : ℕ) by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hp
          rw [hc p hp.2.1 hp.2.2]]
      simp only at h2
      omega
    · exact absurd rfl hgf

/-- If the state sum of a braid word in the root weights, cut at the first position, is the same
at every label, the word closed up except for its first strand is that number times `(-s) ^ e`. -/
theorem openTrace_eq_of_colourTrace (w : BraidWord (n + 1)) (J : ℂ)
    (hJ : ∀ a : Fin N, ∑ h : Fin n → Fin N,
      wordMatrix w (rootWeight N) (Fin.cons a h) (Fin.cons a h) * ∏ p, rootEdge N (h p) = J) :
    openTrace N w = ((-root N) ^ (BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd * J) •
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
  set e := (BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd
  set M := wordMatrix w (rootWeight N)
  set X := wordBase N n
  set Y : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) ℂ :=
    siteMatrix fun p => siteBaseInv N p
  have hXY : X * Y = 1 := by
    refine mul_eq_one_comm.1 ?_
    simp only [Y, X, wordBase, siteMatrix_mul, siteBaseInv_mul, siteMatrix_one]
  set d : Fin (n + 1) → Fin N → ℂ := fun p => if p = 0 then 1 else rootEdge N with hd
  set S : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) ℂ :=
    siteMatrix fun p => if p = 0 then 1 else muMatrix N with hS
  have hSX : S * X = X * diagonal fun g : Fin (n + 1) → Fin N => ∏ p, d p (g p) := by
    rw [← siteMatrix_diagonal]
    simp only [hS, X, wordBase, siteMatrix_mul]
    congr 1
    funext p
    by_cases hp : p = 0
    · simp [hd, hp]
    · simp [hd, hp, muMatrix_mul_siteBase]
  have hopen : ∀ i j, openTrace N w i j =
      ∑ h : Fin n → Fin N, (braidMatrix N w * S) (Fin.cons i h) (Fin.cons j h) := fun i j => by
    simp only [openTrace, Matrix.of_apply, Matrix.mul_apply]
    refine sum_congr rfl fun h _ => ?_
    have h0 : ∀ (x : Fin N) (u : Fin n → Fin N), Fin.consEquiv (fun _ => Fin N) (x, u) =
        (Fin.cons x u : Fin (n + 1) → Fin N) := fun _ _ => rfl
    have hc0 : ∀ (x : Fin N) (u : Fin n → Fin N),
        (Fin.cons x u : Fin (n + 1) → Fin N) 0 = x := fun _ _ => rfl
    conv_rhs => rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    simp only [h0]
    rw [sum_eq_single j]
    · refine sum_congr rfl fun k _ => ?_
      simp [hS, siteMatrix, Fin.prod_univ_succ, Fin.succ_ne_zero]
      rw [hc0, hc0]
      simp
    · intro b _ hb
      refine sum_eq_zero fun k _ => ?_
      simp [hS, siteMatrix, Fin.prod_univ_succ]
      rw [hc0, hc0]
      simp [Matrix.one_apply_ne hb]
    · exact fun h => absurd (mem_univ j) h
  have hMS : braidMatrix N w * S =
      (-root N) ^ e • (X * (M * diagonal fun g : Fin (n + 1) → Fin N => ∏ p, d p (g p)) * Y) := by
    calc braidMatrix N w * S = braidMatrix N w * (S * X) * Y := by
          rw [mul_assoc (braidMatrix N w), mul_assoc S, hXY, mul_one]
      _ = _ := by
          rw [hSX, ← mul_assoc (braidMatrix N w), braidMatrix_mul_wordBase, Matrix.smul_mul,
            Matrix.smul_mul, mul_assoc X]
  obtain ⟨hdiag, hoff⟩ : (∀ a b : Fin N, a = b → ∑ h : Fin n → Fin N,
        (M * diagonal fun g : Fin (n + 1) → Fin N => ∏ p, d p (g p)) (Fin.cons a h) (Fin.cons b h) =
            J) ∧
      ∀ a b : Fin N, a ≠ b → ∑ h : Fin n → Fin N,
        (M * diagonal fun g : Fin (n + 1) → Fin N => ∏ p, d p (g p)) (Fin.cons a h) (Fin.cons b h) =
            0 := by
    refine ⟨?_, fun a b hab => sum_eq_zero fun h _ => ?_⟩
    · rintro a b rfl
      rw [← hJ a]
      refine sum_congr rfl fun h _ => ?_
      rw [Matrix.mul_diagonal, Fin.prod_univ_succ]
      simp [hd, Fin.succ_ne_zero, M]
    · rw [Matrix.mul_diagonal]
      by_contra hne
      have hwt := preservesWeight_wordMatrix_rootWeight w (left_ne_zero_of_mul hne)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hwt
      exact hab (Fin.ext (by omega))
  have hO : (of fun a b => ∑ h : Fin n → Fin N,
      (M * diagonal fun g : Fin (n + 1) → Fin N => ∏ p, d p (g p)) (Fin.cons a h) (Fin.cons b h)) =
      J • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext a b
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_ne a b with rfl | hab
    · rw [hdiag a a rfl, Matrix.one_apply_eq, mul_one]
    · rw [hoff a b hab, Matrix.one_apply_ne hab, mul_zero]
  ext i j
  rw [hopen]
  simp only [hMS, Matrix.smul_apply, ← smul_sum]
  rw [show Y = siteMatrix fun p : Fin (n + 1) => siteBaseInv N p from rfl,
    show X = siteMatrix fun p : Fin (n + 1) => siteBase N p from rfl,
    sum_cons_conj (fun p => siteBaseInv_mul _), hO, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, mul_eq_one_comm.1 (siteBaseInv_mul _)]
  simp [mul_assoc]

end Canon.Kashaev

end
