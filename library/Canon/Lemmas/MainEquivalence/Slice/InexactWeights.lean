import Canon.Lemmas.MainEquivalence.Slice.CentralTwist
import Canon.Lemmas.MainEquivalence.Slice.CentralTwists
import Canon.Lemmas.MainEquivalence.Slice.HomogeneousMatrices

/-!
# Forms of one weight that are not exact

Let a torsor under the centraliser of a cocharacter `l` have a connection, and let the Lie algebra
of the group have vectors of a weight `w` under `l`.  If no matrix of this weight is horizontal, a
form of weight `w` with values in the Lie algebra is not the derivative of a matrix.  It changes the
connection of the induced torsor.

## Main result

* `MainEquivalence.exists_familyConnection_weight`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral Matrix Module PositiveGradedBialgebra
open SatakeTheory.Parabolic TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsFunctionField)

universe u

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {r m : ℕ} {s : Fin m → Fin r}

section Block

variable {c : Fin r → Fin r → H}

/-- A diagonal block of a matrix of coefficients. -/
theorem FDComod.IsComatrix.block (hc : FDComod.IsComatrix (k := k) c) (hs : Function.Injective s)
    (h : ∀ i ∉ Set.range s, ∀ j, c i (s j) = 0) :
    FDComod.IsComatrix (k := k) fun i j ↦ c (s i) (s j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hc.1]
    exact (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ by rw [h a ha, tmul_zero])
      fun a ↦ rfl).symm
  · rw [hc.2]
    simp [hs.eq_iff]

/-- The rows of a diagonal block of a matrix are rows of the matrix. -/
theorem HopfAlgebra.AffineTorsor.exists_rows_block {B : Type u} [CommRing B] [Algebra k B]
    {P : AffineTorsor k H B} (hs : Function.Injective s) (h : ∀ j ∉ Set.range s, ∀ i, c (s i) j = 0)
    (v : P.rows fun i j ↦ c (s i) (s j)) : ∃ u : P.rows c,
      (∀ i, (u : Fin r → P) (s i) = (v : Fin m → P) i) ∧
        ∀ i ∉ Set.range s, (u : Fin r → P) i = 0 := by
  let u : Fin r → P := Function.extend s (v : Fin m → P) 0
  have hu (i) : u (s i) = (v : Fin m → P) i := hs.extend_apply _ _ _
  have hu' (i) (hi : i ∉ Set.range s) : u i = 0 := Function.extend_apply' _ _ _ hi
  refine ⟨⟨u, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_⟩, hu, hu'⟩
  have h1 : ∑ i, u i ⊗ₜ[k] c i j = ∑ i, (v : Fin m → P) i ⊗ₜ[k] c (s i) j :=
    (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ by rw [hu' a ha, zero_tmul]) fun a ↦ by
      rw [hu]).symm
  rw [h1]
  by_cases hj : j ∈ Set.range s
  · obtain ⟨j, rfl⟩ := hj
    rw [hu]
    exact (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j
  · rw [hu' j hj, map_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ by rw [h j hj, tmul_zero]).symm

end Block

section Matrix

variable {X F : Type u} [AddCommGroup X] [Field F] [Algebra k F] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {l : X →+ ℤ} [Algebra.FiniteType k H] {b : Basis (Fin r) k (PointDerivation k H)} {x : Fin r → X}
  (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j))

include hb in
/-- The adjoint representation of the centraliser of `l` keeps the weights under `l`. -/
theorem MainEquivalence.mk_adjointCoeff_eq_zero {i j : Fin r} (hij : l (x i) ≠ l (x j)) :
    Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (adjointCoeff b i j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, by
    rw [map_sub]
    exact sub_ne_zero.2 hij.symm, antipode_mem_grading _ (mem_grading_sub hb
      (FDComod.coact_basis (adjointComodule k H) b) j i)⟩)

/-- The derivative of a multiple of a matrix of the Lie algebra. -/
theorem MainEquivalence.matrixDerivative_smul_lieMatrix {n : ℕ} (V : WeightRep φ n)
    (d : Derivation k F F) {c : Points k H (DualNumber F)}
    (hc : pointsMap k H (fstHom k F F) c = 1) (u : F) (j : Fin r) :
    matrixDerivative d ((V.mat c).map snd) (u • V.lieMatrix F (b j)) = d u • V.lieMatrix F (b j) +
      u • ∑ i, (pointHom c (adjointCoeff b j i)).snd • V.lieMatrix F (b i) := by
  have h1 : (u • V.lieMatrix F (b j)).map d = d u • V.lieMatrix F (b j) := by
    ext
    simp [HopfAlgebra.WeightRep.lieMatrix_apply, mul_comm]
  have h2 := V.commutator_lieMatrix hc (b := b) j
  simp only [snd_pointHom_antipode hc, neg_smul, Finset.sum_neg_distrib]
  rw [← h2, smul_neg, ← sub_eq_add_neg, smul_sub, ← h1]
  simp [matrixDerivative]

variable {w : ℤ} (hs : Function.Injective s) (hr : ∀ i, i ∈ Set.range s ↔ l (x i) = w)

include hb hs hr in
/-- **The derivative of matrices of one weight** in terms of the adjoint representation of the
centraliser of `l`. -/
theorem MainEquivalence.matrixDerivative_sum_lieMatrix {n : ℕ} (V : WeightRep φ n)
    (d : Derivation k F F) {c : Points k (H ⧸ fixedIdeal (innerAction φ) l) (DualNumber F)}
    (hc : pointsMap k _ (fstHom k F F) c = 1) (u : Fin m → F) :
    matrixDerivative d ((V.mat (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction φ) l)) c)).map snd) (∑ i, u i • V.lieMatrix F (b (s i))) =
        ∑ j, (d (u j) + ∑ i, u i * (pointHom c (Ideal.Quotient.mk _
          (adjointCoeff b (s i) (s j)))).snd) • V.lieMatrix F (b (s j)) := by
  set π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l)
  have hc' : pointsMap k H (fstHom k F F) (Points.comap π c) = 1 :=
    (show _ = Points.comap π (pointsMap k _ (fstHom k F F) c) from rfl).trans (by rw [hc, map_one])
  have h (i : Fin m) : ∑ j, (pointHom (Points.comap π c) (adjointCoeff b (s i) j)).snd •
      V.lieMatrix F (b j) = ∑ j, (pointHom c (Ideal.Quotient.mk _
        (adjointCoeff b (s i) (s j)))).snd • V.lieMatrix F (b (s j)) := by
    refine (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ ?_) fun a ↦ rfl).symm
    have h0 : (pointHom (Points.comap π c) (adjointCoeff b (s i) a)).snd = 0 :=
      (congrArg (fun y ↦ (pointHom c y).snd) (mk_adjointCoeff_eq_zero hb fun h ↦ ha ((hr a).2
        (h.symm.trans ((hr _).1 ⟨i, rfl⟩))))).trans (by simp)
    rw [h0, zero_smul]
  rw [map_sum]
  simp only [matrixDerivative_smul_lieMatrix V d hc', h, Finset.smul_sum, Finset.sum_add_distrib,
    add_smul, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

end Matrix

namespace MainEquivalence

variable {X F : Type u} [AddCommGroup X] [Field F] [Algebra k F] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {l : X →+ ℤ} [Algebra.FiniteType k H] {b : Basis (Fin r) k (PointDerivation k H)} {x : Fin r → X}
  {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F} {d : Derivation k F F}
  {U : TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) l) C k} {T : TwoChartTorsor H C k}
  {w : ℤ}

/-- Pairs of rows of one weight give pairs of rows of the adjoint bundle of the induced torsor. -/
theorem exists_adjointRows_block (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j))
    (hs : Function.Injective s) (hr : ∀ i, i ∈ Set.range s ↔ l (x i) = w)
    (q : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l)) T U)
    {v : (U.P₀.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j))) ×
      U.P₁.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j))} {g : C.Aˣ}
    (hv : U.scaledCech _ g v = 0) :
    ∃ t : T.P₀.rows (adjointCoeff b) × T.P₁.rows (adjointCoeff b),
      T.scaledCech (adjointCoeff b) g t = 0 ∧
      (∀ i, q.hom₁.toAlgHom ((t.2 : Fin r → T.P₁) (s i)) = (v.2 : Fin m → U.P₁) i) ∧
      ∀ i ∉ Set.range s, q.hom₁.toAlgHom ((t.2 : Fin r → T.P₁) i) = 0 := by
  have h (j) (hj : j ∉ Set.range s) (i) :
      Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (adjointCoeff b (s i) j) = 0 :=
    mk_adjointCoeff_eq_zero hb fun h ↦ hj ((hr j).2 (h.symm.trans ((hr _).1 ⟨i, rfl⟩)))
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  obtain ⟨u₀, hu₀, hu₀'⟩ := AffineTorsor.exists_rows_block
    (c := fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b i j)) hs h v.1
  obtain ⟨u₁, hu₁, hu₁'⟩ := AffineTorsor.exists_rows_block
    (c := fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b i j)) hs h v.2
  obtain ⟨t₀, ht₀⟩ := (q.hom₀.bijective_mapRows hc).2 u₀
  obtain ⟨t₁, ht₁⟩ := (q.hom₁.bijective_mapRows hc).2 u₁
  have ht₀' (i) : q.hom₀.toAlgHom ((t₀ : Fin r → T.P₀) i) = (u₀ : Fin r → U.P₀) i :=
    congrFun (congrArg Subtype.val ht₀) i
  have ht₁' (i) : q.hom₁.toAlgHom ((t₁ : Fin r → T.P₁) i) = (u₁ : Fin r → U.P₁) i :=
    congrFun (congrArg Subtype.val ht₁) i
  have e₀ (a) : q.hom.toAlgHom (T.ι₀.toAlgHom a) = U.ι₀.toAlgHom (q.hom₀.toAlgHom a) :=
    DFunLike.congr_fun q.comm₀ a
  have e₁ (a) : q.hom.toAlgHom (T.ι₁.toAlgHom a) = U.ι₁.toAlgHom (q.hom₁.toAlgHom a) :=
    DFunLike.congr_fun q.comm₁ a
  refine ⟨(t₀, t₁), (q.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun i ↦ ?_)),
    fun i ↦ (ht₁' _).trans (hu₁ i), fun i hi ↦ (ht₁' i).trans (hu₁' i hi)⟩
  rw [TwoChartTorsor.scaledCech_apply] at hv ⊢
  change q.hom.toAlgHom ((1 ⊗ₜ g : k ⊗[k] C.A) • T.ι₀.toAlgHom ((t₀ : Fin r → T.P₀) i) -
    T.ι₁.toAlgHom ((t₁ : Fin r → T.P₁) i)) = q.hom.toAlgHom 0
  rw [map_sub, Algebra.smul_def, map_mul, q.hom.map_algebraMap, e₀, e₁, ht₀', ht₁', map_zero,
    ← Algebra.smul_def]
  by_cases hi : i ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hi
    rw [hu₀, hu₁]
    exact congrFun (congrArg Subtype.val hv) i
  · rw [hu₀' i hi, hu₁' i hi, map_zero, map_zero, smul_zero, sub_zero]

variable {n : ℕ} (V : WeightRep φ n) (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j))
  (hs : Function.Injective s) (hr : ∀ i, i ∈ Set.range s ↔ l (x i) = w) {K : FamilyConnection E T}
  {K' : FamilyConnection E U} (p : U.RationalPoint ψ)
  {c : Points k (H ⧸ fixedIdeal (innerAction φ) l) (DualNumber F)}
  (hc : IsConnectionAt U.P.isAlgebraCoaction K'.conn d p.eval c)
include hb hs hr hc

/-- Rows of one weight change the connection of the induced torsor. -/
theorem exists_familyConnection_block
    {q : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l)) T U}
    (hK : ∀ a, q.hom.toAlgHom (K.conn a) = K'.conn (q.hom.toAlgHom a))
    {v : (U.P₀.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j))) ×
      U.P₁.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j))}
    (hv : U.scaledCech _ E.g v = 0) :
    ∃ (K₁ : FamilyConnection E T) (c₁ : Points k H (DualNumber F)),
      IsConnectionAt T.P.isAlgebraCoaction K₁.conn d (p.eval.comp q.hom.toAlgHom) c₁ ∧
      (V.mat c₁).map snd - (V.mat (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k)
        (fixedIdeal (innerAction φ) l)) c)).map snd =
          ∑ i, p.eval (U.ι₁.toAlgHom ((v.2 : Fin m → U.P₁) i)) • V.lieMatrix F (b (s i)) := by
  obtain ⟨t, ht, ht', ht₀⟩ := exists_adjointRows_block hb hs hr q hv
  obtain ⟨K₁, c₁, hK₁, h⟩ := K.exists_add_at ht (hc.comp_along q.hom hK)
  have e₁ (a) : q.hom.toAlgHom (T.ι₁.toAlgHom a) = U.ι₁.toAlgHom (q.hom₁.toAlgHom a) :=
    DFunLike.congr_fun q.comm₁ a
  refine ⟨K₁, c₁, hK₁, Matrix.ext fun i j ↦ ?_⟩
  refine (sub_eq_iff_eq_add'.2 (h (V.c i j))).trans ?_
  rw [Matrix.sum_apply]
  refine (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ ?_) fun a ↦ ?_).symm
  · rw [AlgHom.comp_apply, e₁, ht₀ a ha, map_zero, map_zero, zero_mul]
  · rw [AlgHom.comp_apply, e₁, ht']
    rfl

variable [CharZero k] [IsAlgClosed k] [IsCurveField k F]

/-- **Forms of one weight that are not exact**, as rows of a torsor under the centraliser. -/
theorem exists_rows_forall_matrixDerivative_ne (hψ : IsFunctionField ψ)
    (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a)) (hE : E.IsDual) (hg : 2 ≤ genus k F) [NeZero m]
    {C' : Matrix (Fin n) (Fin n) F} (hC' : C' = (V.mat (Points.comap (Bialgebra.Quotient.mkBialgHom
      (R := k) (fixedIdeal (innerAction φ) l)) c)).map snd)
    (h0 : ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d C' Y = 0 → Y = 0)
    (h1 : ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d C' Y ∈ V.lieMatrices F →
      Y ∈ V.lieMatrices F) :
    ∃ v : (U.P₀.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j))) ×
      U.P₁.rows fun i j ↦ Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j)),
      U.scaledCech _ E.g v = 0 ∧ ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d C' Y ≠
        ∑ i, p.eval (U.ι₁.toAlgHom ((v.2 : Fin m → U.P₁) i)) • V.lieMatrix F (b (s i)) := by
  obtain ⟨⟨φ₀, -, hy₀⟩, ⟨φ₁, -, hy₁⟩⟩ := hE
  let M (u : Fin m → F) : Matrix (Fin n) (Fin n) F := ∑ i, u i • V.lieMatrix F (b (s i))
  have hM (u) : matrixDerivative d C' (M u) = M fun j ↦ d (u j) +
      ∑ i, u i * (pointHom c (Ideal.Quotient.mk _ (adjointCoeff b (s i) (s j)))).snd :=
    hC' ▸ matrixDerivative_sum_lieMatrix hb hs hr V d (hc.map_fst_eq_one U.P.isTorsor) u
  have hMw (u) : M u ∈ V.weightMatrices l F w := sum_mem fun i _ ↦ Submodule.smul_mem _ _
    ((hr _).1 ⟨i, rfl⟩ ▸ V.lieMatrix_mem_weightMatrices (hb (s i)) l)
  have hM0 : Function.Injective M := V.injective_sum_lieMatrix hs
  have he : FDComod.IsComatrix (k := k) fun i j ↦
      Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (adjointCoeff b (s i) (s j)) :=
    (isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l))
      (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode).block hs
        fun i hi j ↦ mk_adjointCoeff_eq_zero hb fun h ↦ hi ((hr i).2 (h.trans ((hr _).1 ⟨j, rfl⟩)))
  obtain ⟨v, hv, hv'⟩ := TwoChartTorsor.exists_rows_forall_ne hψ hy₀ hy₁ hd hg K' p hc he
    fun u hu ↦ hM0 ((h0 _ (hMw u) ((hM u).trans (by simp [hu, M]))).trans (by simp [M]))
  refine ⟨v, hv, fun Y hY hYA ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := V.exists_eq_sum_lieMatrix hb (h1 Y hY (hYA ▸ sum_mem fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b (s i), rfl⟩))) hY
  have hu' : ∑ i, u i • V.lieMatrix F (b i) = M (u ∘ s) :=
    (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ by
      rw [hu a fun h ↦ ha ((hr a).2 h), zero_smul]) fun a ↦ rfl).symm
  rw [hu', hM] at hYA
  obtain ⟨j, hj⟩ := hv' (u ∘ s)
  exact hj (congrFun (hM0 hYA) j)

end MainEquivalence

/-- **A form of weight `w` that is not exact** changes the connection of an induced torsor, if `w`
is the value of `l` on a root and no matrix of weight `w` is horizontal. -/
theorem MainEquivalence.exists_familyConnection_weight [CharZero k] [IsAlgClosed k]
    [Algebra.FiniteType k H] {F : Type u} [Field F] [Algebra k F] [IsCurveField k F]
    {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : IsFunctionField ψ)
    {d : Derivation k F F} (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a)) (hE : E.IsDual)
    (hg : 2 ≤ genus k F) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : BorelTorus k H Λ} {l : Λ →+ ℤ} {n : ℕ} (V : WeightRep P.torus n)
    {U : TwoChartTorsor (H ⧸ fixedIdeal (innerAction P.torus) l) C k} {T : TwoChartTorsor H C k}
    {r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l))
      T U} {K' : FamilyConnection E U} {K : FamilyConnection E T}
    (hK : ∀ a, r.hom.toAlgHom (K.conn a) = K'.conn (r.hom.toAlgHom a)) (p : U.RationalPoint ψ)
    {c : Points k H (DualNumber F)}
    (hc : IsConnectionAt T.P.isAlgebraCoaction K.conn d (p.eval.comp r.hom.toAlgHom) c) {w : ℤ}
    (hw : ∃ β ∈ P.roots, l β = w) (h0 : ∀ Y ∈ V.weightMatrices l F w,
      matrixDerivative d ((V.mat c).map snd) Y = 0 → Y = 0)
    (h1 : ∀ Y ∈ V.weightMatrices l F w,
      matrixDerivative d ((V.mat c).map snd) Y ∈ V.lieMatrices F → Y ∈ V.lieMatrices F) :
    ∃ (K₁ : FamilyConnection E T) (c₁ : Points k H (DualNumber F)),
      IsConnectionAt T.P.isAlgebraCoaction K₁.conn d (p.eval.comp r.hom.toAlgHom) c₁ ∧
      (V.mat c₁).map snd - (V.mat c).map snd ∈ V.weightMatrices l F w ∧
      ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d ((V.mat c).map snd) Y ≠
        (V.mat c₁).map snd - (V.mat c).map snd := by
  obtain ⟨β, ⟨-, hβ⟩, rfl⟩ := hw
  obtain ⟨N, b, x, hb⟩ := exists_homogeneous_basis (innerAction P.torus)
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  obtain ⟨i, hi⟩ := exists_weight_eq hb (β := β) (fun y hy a ha ↦
    toForm_eq_zero_of_weight (P.mem_weightSpace_iff_forall_lie.1 hξ) hy ha) hξ0 l
  let S := {i // l (x i) = l β}
  let s : Fin (Fintype.card S) → Fin N := fun i ↦ ((Fintype.equivFin S).symm i).1
  have hs : Function.Injective s := Subtype.val_injective.comp (Equiv.injective _)
  have hr (i) : i ∈ Set.range s ↔ l (x i) = l β := by
    refine ⟨?_, fun h ↦ ⟨Fintype.equivFin S ⟨i, h⟩, by simp [s]⟩⟩
    rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin S).symm j).2
  have : NeZero (Fintype.card S) := ⟨(Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩).ne'⟩
  have hd' := TwoChartCurve.CoordinateFields.derivation_apply hd
  obtain ⟨c', hc', -⟩ := existsUnique_isConnectionAt U.P.isTorsor (D := d) (δ := K'.conn)
    (x := p.eval) fun a ↦ by
      rw [K'.isConnection.apply_algebraMap, p.eval_algebraMap, p.eval_algebraMap, hd']
  obtain rfl := (existsUnique_isConnectionAt T.P.isTorsor fun a ↦ by
    rw [K.isConnection.apply_algebraMap, AlgHom.comp_apply, AlgHom.comp_apply,
      r.hom.map_algebraMap, r.hom.map_algebraMap, p.eval_algebraMap, p.eval_algebraMap]
    exact hd' a).unique hc (hc'.comp_along r.hom hK)
  obtain ⟨v, hv, hv'⟩ :=
    exists_rows_forall_matrixDerivative_ne V hb hs hr p hc' hψ hd hE hg rfl h0 h1
  obtain ⟨K₁, c₁, hc₁, hA⟩ := exists_familyConnection_block V hb hs hr p hc' hK hv
  refine ⟨K₁, c₁, hc₁, hA ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_,
    fun Y hY h ↦ hv' Y hY (h.trans hA)⟩
  exact (hr _).1 ⟨i, rfl⟩ ▸ V.lieMatrix_mem_weightMatrices (hb (s i)) l
