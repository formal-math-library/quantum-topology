/-
Nested Hilbert schemes by the number of generators.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular
import Canon.PlaneCurve.HilbertSeries

/-!
# Nested Hilbert schemes by the number of generators

A nested pair `(I, J)` amounts to `I` and the orthogonal complement of `J` in `I`, an
`m`-dimensional subspace of `I` orthogonal to `𝔪 I`.  Those orthogonal to `I`'s complement and to
`𝔪 I` are the kernel of a matrix which is polynomial in the coordinates of `I` and has corank the
number of generators of `I`.  So the Euler characteristic of the nested scheme is the sum of those
of the pieces with `k` generators, weighted by `k.choose m`.

## Main definitions

* `SkeinStructure.Constructible.generatorPiece`: the coordinates of the ideals of given colength
  with a given number of generators.

## Main results

* `SkeinStructure.Constructible.generatorCount_add_finrank_truncate`
* `SkeinStructure.Constructible.eulerCharacteristic_nestedHilbertSpaceAt_eq_sum`
-/

open Set Topology AlgebraicTopology Module Matrix MvPolynomial
open scoped ComplexOrder
open _root_.PlaneCurve

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] Module.Grassmannian.classicalTopology

noncomputable section

namespace SkeinStructure.Constructible

section Count

variable {f : convergentSeries} {N : ℕ} {I : Ideal (LocalRing f)}

/-- The number of generators of an ideal is the codimension of the image of `𝔪 I` in that of `I`
in a truncation by a power of `𝔪` inside `𝔪 I`. -/
theorem generatorCount_add_finrank_truncate (hI : maximalIdeal f ^ N ≤ maximalIdeal f * I) :
    generatorCount f I + finrank ℂ (truncate f N (maximalIdeal f * I)) =
      finrank ℂ (truncate f N I) := by
  have := finite_truncation f N
  have hI' : maximalIdeal f ^ N ≤ I := hI.trans Ideal.mul_le_right
  have hle : truncate f N (maximalIdeal f * I) ≤ truncate f N I :=
    (truncate_le_truncate_iff hI').2 Ideal.mul_le_right
  set W := truncate f N I
  set T := (truncate f N (maximalIdeal f * I)).comap W.subtype
  let φ : I →ₗ[ℂ] W ⧸ T := T.mkQ.comp
    (LinearMap.codRestrict W ((toTruncation f N).toLinearMap.comp
      (I.subtype.restrictScalars ℂ)) fun a => (toTruncation_mem_truncate_iff hI').2 a.2)
  have hφ : Function.Surjective φ := by
    refine (Submodule.mkQ_surjective T).comp fun w => ?_
    obtain ⟨a, ha⟩ := toTruncation_surjective f N w.1
    exact ⟨⟨a, (toTruncation_mem_truncate_iff hI').1 (ha ▸ w.2)⟩, Subtype.ext ha⟩
  have hker : LinearMap.ker φ =
      (maximalIdeal f • ⊤ : Submodule (LocalRing f) I).restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.mem_smul_top_iff,
      smul_eq_mul]
    exact toTruncation_mem_truncate_iff hI
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  rw [generatorCount,
    ← (Submodule.Quotient.restrictScalarsEquiv ℂ
      (maximalIdeal f • ⊤ : Submodule (LocalRing f) I)).finrank_eq, e.finrank_eq,
    ← T.finrank_quotient_add_finrank, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]

/-- The image of `𝔪 I` in a truncation is spanned by the products of that of `I` with `x` and
`y`. -/
theorem truncate_maximalIdeal_mul :
    truncate f N (maximalIdeal f * I) =
      ⨆ i, (truncate f N I).map (LinearMap.mulLeft ℂ (truncationX f N i)) := by
  set W := truncate f N I
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · obtain ⟨J, hJ, hJT⟩ := exists_ideal_of_mul_mem f N
      (⨆ i, W.map (LinearMap.mulLeft ℂ (truncationX f N i))) fun k w hw => by
      refine Submodule.iSup_induction _ (motive := fun w => truncationX f N k * w ∈ _) hw
        (fun i w hw => ?_) (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
      exact Submodule.mem_iSup_of_mem i ⟨truncationX f N k * v,
        mul_mem_truncate Ideal.mul_le_right k hv, by simp [mul_left_comm]⟩
    rw [← hJT]
    refine (truncate_le_truncate_iff hJ).2 (maximalIdeal_mul_le hJ fun i w hw => ?_)
    rw [hJT]
    exact Submodule.mem_iSup_of_mem i ⟨w, hw, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact mul_mem_truncate le_rfl i hw

end Count

variable {f : convergentSeries} {l m N D : ℕ} (B : Basis (Fin D) ℂ (Truncation f N))

/-- The matrices whose columns span, over a projector `p`, the range of `p` and the images of the
kernel of `p` under multiplication by `x` and `y`. -/
def spanBlock (p : Matrix (Fin D) (Fin D) ℂ) : Fin 3 → Matrix (Fin D) (Fin D) ℂ :=
  ![p, LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N 0)) * (1 - p),
    LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N 1)) * (1 - p)]

/-- The matrix whose kernel is the part of a subspace orthogonal to its products with `x` and
`y`, in the coordinates of the subspace. -/
def residualMatrix (x : Fin D × Fin D × Bool → ℝ) : Matrix (Fin (3 * D)) (Fin D) ℂ :=
  fun a => (spanBlock B (toMatrix x) (finProdFinEquiv.symm a).1)ᴴ (finProdFinEquiv.symm a).2

/-- The coordinates of the ideals of colength `l`. -/
def idealPiece (l : ℕ) : Set (Fin D × Fin D × Bool → ℝ) :=
  grassmannianCoord B '' {W : Grassmannian ℂ (Truncation f N) l |
    ∃ I, (I, I) ∈ nestedPairs f l 0 ∧ truncate f N I = W.toSubmodule}

/-- The coordinates of the ideals of colength `l` with `k` generators. -/
def generatorPiece (l k : ℕ) : Set (Fin D × Fin D × Bool → ℝ) :=
  grassmannianCoord B '' {W : Grassmannian ℂ (Truncation f N) l |
    ∃ I, (I, I) ∈ nestedPairs f l 0 ∧ truncate f N I = W.toSubmodule ∧ generatorCount f I = k}

variable {B}

/-- A subspace in coordinates is an ideal of colength `l` exactly when it is stable under
multiplication by `x` and `y`. -/
theorem mem_idealPiece_iff {x : Fin D × Fin D × Bool → ℝ} :
    x ∈ idealPiece B l ↔ x ∈ grassmannianSet D l ∧ ∀ i, toMatrix x *
      LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N i)) * (1 - toMatrix x) = 0 := by
  rw [← range_grassmannianCoord B]
  constructor
  · rintro ⟨W, ⟨I, hI, hIW⟩, rfl⟩
    refine ⟨⟨W, rfl⟩, fun i => (map_le_iff_toMatrix B _ W W).1 fun w hw => ?_⟩
    rw [← hIW] at hw ⊢
    exact mul_mem_truncate hI.2.1 i hw
  · rintro ⟨⟨W, rfl⟩, h⟩
    have hW := fun i => (map_le_iff_toMatrix B
      (LinearMap.mulLeft ℂ (truncationX f N i)) W W).2 (h i)
    obtain ⟨I, hI, hIW⟩ := exists_ideal_of_mul_mem f N W.toSubmodule hW
    have hr : Module.rank ℂ (LocalRing f ⧸ I) = l := by
      rw [← rank_quotient_truncate hI, hIW]
      exact Grassmannian.rank_quotient W
    exact ⟨W, ⟨I, ⟨le_rfl, Ideal.mul_le_right, hr, by simpa using hr⟩, hIW⟩, rfl⟩

/-- The ideals of colength `l` are algebraic in coordinates. -/
theorem isAlgebraic_idealPiece : IsAlgebraic (idealPiece B l) := by
  have h := (isAlgebraic_grassmannianSet D l).inter (IsAlgebraic.iInter_finset Finset.univ
    fun i _ => isAlgebraic_setOf_mul_mul_eq_zero (σ := Fin D × Fin D × Bool) id id
      (LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N i))))
  convert h using 1
  ext x
  simp [mem_idealPiece_iff]

/-- The entries of the residual matrix are rational in the coordinates. -/
theorem isRationalOn_residualMatrix (X : Set (Fin D × Fin D × Bool → ℝ)) (a : Fin (3 * D))
    (j : Fin D) : IsRationalOn (fun x => residualMatrix B x a j) X := by
  have hp : ∀ r c, IsRationalOn (fun x => toMatrix x r c) X := fun r c =>
    IsRationalOn.coord X (r, c, false) (r, c, true)
  have hC : ∀ i r c, IsRationalOn (fun x => spanBlock B (toMatrix x) i r c) X := by
    intro i r c
    fin_cases i
    · exact hp r c
    all_goals
      simp only [spanBlock, Matrix.cons_val, Fin.reduceFinMk, Matrix.mul_apply, Matrix.sub_apply]
      exact IsRationalOn.sum _ fun k _ =>
        (IsRationalOn.const _ X).mul ((IsRationalOn.const _ X).sub (hp k c))
  exact (hC _ j _).conj

/-- The residual matrix kills a Hermitian matrix exactly when that matrix kills the three
blocks. -/
theorem residualMatrix_mul_eq_zero_iff {x : Fin D × Fin D × Bool → ℝ}
    {u : Matrix (Fin D) (Fin D) ℂ} (hu : uᴴ = u) :
    residualMatrix B x * u = 0 ↔ ∀ i, u * spanBlock B (toMatrix x) i = 0 := by
  have h : ∀ i, u * spanBlock B (toMatrix x) i = 0 ↔ (spanBlock B (toMatrix x) i)ᴴ * u = 0 :=
    fun i => by rw [← conjTranspose_eq_zero, conjTranspose_mul, hu]
  simp only [h, ← Matrix.ext_iff]
  constructor
  · intro h' i r c
    simpa [residualMatrix, Matrix.mul_apply] using h' (finProdFinEquiv (i, r)) c
  · intro h' a c
    simpa [residualMatrix, Matrix.mul_apply] using
      h' (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 c

/-- The rank of the residual matrix of an ideal and its number of generators sum to the dimension
of the truncation. -/
theorem rank_residualMatrix_add (hlN : l < N) {I : Ideal (LocalRing f)}
    (hI : (I, I) ∈ nestedPairs f l 0) {W : Grassmannian ℂ (Truncation f N) l}
    (hIW : truncate f N I = W.toSubmodule) :
    (residualMatrix B (grassmannianCoord B W)).rank + generatorCount f I = D := by
  have := finite_truncation f N
  set p := toMatrix (grassmannianCoord B W)
  have hp : Grassmannian.IsProjector B W p := isProjector_toMatrix_grassmannianCoord B W
  set φ := B.equivFun
  have hker : LinearMap.ker p.mulVecLin = W.toSubmodule.map φ.toLinearMap := by
    ext y
    rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map_equiv, hp.2.2,
      LinearEquiv.apply_symm_apply]
  have h1p : LinearMap.range (1 - p).mulVecLin = LinearMap.ker p.mulVecLin := by
    refine le_antisymm ?_ fun y hy => ⟨y, ?_⟩
    · rintro _ ⟨y, rfl⟩
      simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hp.1]
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hy
      simp [hy]
  have hA : ∀ i, LinearMap.range (LinearMap.toMatrix B B
      (LinearMap.mulLeft ℂ (truncationX f N i)) * (1 - p)).mulVecLin =
        (W.toSubmodule.map (LinearMap.mulLeft ℂ (truncationX f N i))).map φ.toLinearMap := by
    intro i
    rw [mulVecLin_mul, LinearMap.range_comp, h1p, hker, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, mulVecLin_apply, LinearEquiv.coe_coe, φ,
      Basis.equivFun_apply]
    exact LinearMap.toMatrix_mulVec_repr B B _ v
  set T := truncate f N (maximalIdeal f * I) with hTdef
  have hspan : LinearMap.range (residualMatrix B (grassmannianCoord B W))ᴴ.mulVecLin =
      LinearMap.range p.mulVecLin ⊔ T.map φ.toLinearMap := by
    have hcols : LinearMap.range (residualMatrix B (grassmannianCoord B W))ᴴ.mulVecLin =
        ⨆ i, LinearMap.range (spanBlock B p i).mulVecLin := by
      simp only [range_mulVecLin, ← Submodule.span_iUnion]
      congr 1
      ext v
      simp only [mem_range, mem_iUnion]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2, by
          ext r; simp [residualMatrix, p]⟩
      · rintro ⟨i, r, rfl⟩
        exact ⟨finProdFinEquiv (i, r), by ext s; simp [residualMatrix, p]⟩
    rw [hcols, hTdef, truncate_maximalIdeal_mul, hIW, Submodule.map_iSup]
    refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (iSup_le fun i => ?_))
    · fin_cases i
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup_of_le 0 (hA 0).le)
      · exact le_sup_of_le_right (le_iSup_of_le 1 (hA 1).le)
    · fin_cases i
      · exact le_iSup_of_le 1 (hA 0).ge
      · exact le_iSup_of_le 2 (hA 1).ge
  have hN : maximalIdeal f ^ N ≤ maximalIdeal f * I := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl ((Ideal.pow_le_pow_right (by omega : l ≤ N')).trans
      (maximalIdeal_pow_le_of_rank_eq hI.2.2.1))
  have hTW : T ≤ W.toSubmodule :=
    hIW ▸ (truncate_le_truncate_iff (hN.trans Ideal.mul_le_right)).2 Ideal.mul_le_right
  have hdis : LinearMap.range p.mulVecLin ⊓ T.map φ.toLinearMap = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    have h := hker.ge (Submodule.map_mono hTW hy)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hp.1] at h
    rw [Submodule.mem_bot, mulVecLin_apply, h]
  rw [← rank_conjTranspose, Matrix.rank, hspan]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p.mulVecLin)
    (T.map φ.toLinearMap)
  rw [hdis, finrank_bot, add_zero, LinearEquiv.finrank_map_eq φ T] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker p.mulVecLin
  rw [hker, LinearEquiv.finrank_map_eq φ, Module.finrank_fin_fun, ← hIW,
    ← generatorCount_add_finrank_truncate hN, ← hTdef] at h2
  omega

/-- The piece with `k` generators is cut out by the rank of the residual matrix. -/
theorem generatorPiece_eq (hlN : l < N) (k : ℕ) :
    generatorPiece B l k = {x ∈ idealPiece B l | (residualMatrix B x).rank + k = D} := by
  ext x
  constructor
  · rintro ⟨W, ⟨I, hI, hIW, rfl⟩, rfl⟩
    exact ⟨⟨W, ⟨I, hI, hIW⟩, rfl⟩, rank_residualMatrix_add hlN hI hIW⟩
  · rintro ⟨⟨W, ⟨I, hI, hIW⟩, rfl⟩, hk⟩
    exact ⟨W, ⟨I, hI, hIW, by have := rank_residualMatrix_add (B := B) hlN hI hIW; omega⟩, rfl⟩

/-- The ideals with `k` generators are constructible in coordinates. -/
theorem isConstructible_generatorPiece (hlN : l < N) (k : ℕ) :
    IsConstructible (generatorPiece B l k) := by
  rw [generatorPiece_eq hlN]
  exact isConstructible_setOf_rank_add_eq isAlgebraic_idealPiece.isConstructible
    (isRationalOn_residualMatrix _) k

/-- The matrix of a sum of coordinates is the sum of the matrices. -/
theorem toMatrix_add {ι κ : Type} (x y : ι × κ × Bool → ℝ) :
    toMatrix (x + y) = toMatrix x + toMatrix y :=
  rfl

/-- The nested scheme is, in coordinates, the bundle of the `m`-dimensional subspaces of the
kernels of the residual matrices. -/
theorem chi_image_nestedHilbertImage_eq_kernelBundle (hN : l + m ≤ N) :
    chi (grassmannianPairCoord B '' nestedHilbertImage f l m N) =
      chi (kernelBundle (idealPiece B l) (residualMatrix B) m) := by
  let A : Fin 2 → Matrix (Fin D) (Fin D) ℂ :=
    fun i => LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N i))
  have hl : l ≤ N := le_of_add_le_left hN
  refine chi_eq_of_bijOn (isAlgebraic_image_nestedHilbertImage hN B).1.isConstructible
    (isConstructible_kernelBundle isAlgebraic_idealPiece.isConstructible
      (isRationalOn_residualMatrix _) m)
    (fun z => Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr - z ∘ Sum.inl))
    (fun z => Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inl + z ∘ Sum.inr))
    (isRegularOn_of_polynomial (Sum.elim (fun t => X (Sum.inl t))
      fun t => X (Sum.inr t) - X (Sum.inl t)) fun z _ t => by rcases t with t | t <;> simp)
    (isRegularOn_of_polynomial (Sum.elim (fun t => X (Sum.inl t))
      fun t => X (Sum.inl t) + X (Sum.inr t)) fun z _ t => by rcases t with t | t <;> simp)
    ⟨fun z _ => funext fun t => by rcases t with t | t <;> simp,
      fun z _ => funext fun t => by rcases t with t | t <;> simp⟩ ?_ ?_
  · rintro _ ⟨⟨W, W'⟩, hW, rfl⟩
    obtain ⟨h₁, h₂⟩ := (mem_nestedHilbertImage_iff hN (W, W')).1 hW
    have hp := isProjector_toMatrix_grassmannianCoord B W
    have hq := isProjector_toMatrix_grassmannianCoord B W'
    have hI : grassmannianCoord B W ∈ idealPiece B l := mem_idealPiece_iff.2
      ⟨range_grassmannianCoord B ▸ ⟨W, rfl⟩, fun i => (map_le_iff_toMatrix B _ W W).1
        fun w hw => h₁ (h₂ i w hw)⟩
    refine ⟨by simpa [grassmannianPairCoord] using hI, ?_⟩
    simp only [grassmannianPairCoord, Sum.elim_comp_inl, Sum.elim_comp_inr]
    set p := toMatrix (grassmannianCoord B W)
    set q := toMatrix (grassmannianCoord B W')
    have hpq : p * q = p := by
      have h := (map_le_iff_toMatrix B LinearMap.id W' W).1 fun w hw => h₁ hw
      rw [LinearMap.toMatrix_id, mul_one, mul_sub, mul_one, sub_eq_zero] at h
      exact h.symm
    have hqp : q * p = p := by
      have := congrArg conjTranspose hpq
      rwa [conjTranspose_mul, hp.2.1, hq.2.1] at this
    refine ⟨⟨?_, ?_, ?_⟩, (residualMatrix_mul_eq_zero_iff ?_).2 fun i => ?_⟩
    · show (q - p) * (q - p) = q - p
      rw [sub_mul, mul_sub, mul_sub, hq.1, hqp, hpq, hp.1, sub_self, sub_zero]
    · show (q - p)ᴴ = q - p
      rw [conjTranspose_sub, hp.2.1, hq.2.1]
    · show (q - p).trace = m
      have h1 : q.trace = (l + m : ℕ) :=
        ((range_grassmannianCoord B (c := l + m)).le ⟨W', rfl⟩).2.2
      have h2 : p.trace = l := ((range_grassmannianCoord B (c := l)).le ⟨W, rfl⟩).2.2
      rw [trace_sub, h1, h2]
      push_cast
      ring
    · show (q - p)ᴴ = q - p
      rw [conjTranspose_sub, hp.2.1, hq.2.1]
    · show (q - p) * spanBlock B p i = 0
      have hA : ∀ k, (q - p) * (A k * (1 - p)) = 0 := fun k => by
        rw [sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          (map_le_iff_toMatrix B _ W W').1 (h₂ k), (mem_idealPiece_iff.1 hI).2 k, sub_zero]
      fin_cases i
      · show (q - p) * p = 0
        rw [sub_mul, hqp, hp.1, sub_self]
      exacts [hA 0, hA 1]
  · rintro z ⟨hz, hu, hker⟩
    obtain ⟨hpG, hstab⟩ := mem_idealPiece_iff.1 hz
    set p := toMatrix (z ∘ Sum.inl) with hpdef
    set u := toMatrix (z ∘ Sum.inr) with hudef
    have hblock := (residualMatrix_mul_eq_zero_iff hu.2.1).1 hker
    have hup : u * p = 0 := hblock 0
    have hpu : p * u = 0 := by
      have := congrArg conjTranspose hup
      rwa [conjTranspose_mul, conjTranspose_zero, hpG.2.1, hu.2.1] at this
    have hsum : z ∘ Sum.inl + z ∘ Sum.inr ∈ grassmannianSet D (l + m) := by
      show toMatrix (z ∘ Sum.inl + z ∘ Sum.inr) ∈ Grassmannian.projectorSet D (l + m)
      rw [toMatrix_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [add_mul, mul_add, mul_add, hpG.1, hu.1, hup, hpu, add_zero, zero_add]
      · rw [conjTranspose_add, hpG.2.1, hu.2.1]
      · rw [trace_add, hpG.2.2, hu.2.2]
        push_cast
        rfl
    obtain ⟨W, hW⟩ := (range_grassmannianCoord B (c := l)).ge hpG
    obtain ⟨W', hW'⟩ := (range_grassmannianCoord B (c := l + m)).ge hsum
    refine ⟨(W, W'), (mem_nestedHilbertImage_iff hN (W, W')).2 ⟨fun w hw => ?_, fun i => ?_⟩, ?_⟩
    · refine (map_le_iff_toMatrix B LinearMap.id W' W).2 ?_ w hw
      rw [hW, hW', toMatrix_add, LinearMap.toMatrix_id, mul_one, mul_sub, mul_one, mul_add,
        hpG.1, hpu, add_zero, sub_self]
    · refine (map_le_iff_toMatrix B (LinearMap.mulLeft ℂ (truncationX f N i)) W W').2 ?_
      have hA : u * (A i * (1 - p)) = 0 := by
        fin_cases i
        exacts [hblock 1, hblock 2]
      rw [hW, hW', toMatrix_add, ← hpdef, ← hudef, add_mul, add_mul, hstab i, zero_add,
        Matrix.mul_assoc]
      exact hA
    · show Sum.elim (grassmannianCoord B W) (grassmannianCoord B W') = _
      rw [hW, hW']

/-- **Nested schemes by generators.** The Euler characteristic of `C^{[l ≤ l+m]}` is the sum over
`k` of that of the ideals of colength `l` with `k` generators times `k.choose m`. -/
theorem eulerCharacteristic_nestedHilbertSpaceAt_eq_sum (hN : l + m ≤ N) (hlN : l < N)
    (B : Basis (Fin D) ℂ (Truncation f N)) :
    eulerCharacteristic (nestedHilbertSpaceAt f l m N) =
      ∑ k ∈ Finset.range (D + 1), chi (generatorPiece B l k) * (k.choose m : ℤ) := by
  have hP := isAlgebraic_image_nestedHilbertImage hN B
  rw [← eulerCharacteristic_image_nestedHilbertImage hN B, ← chi_eq_eulerCharacteristic hP.1 hP.2,
    chi_image_nestedHilbertImage_eq_kernelBundle hN,
    chi_kernelBundle isAlgebraic_idealPiece.isConstructible (isRationalOn_residualMatrix _)]
  simp only [generatorPiece_eq hlN]

end SkeinStructure.Constructible

end
