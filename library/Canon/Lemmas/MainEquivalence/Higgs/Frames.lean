import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointAction

/-!
# The trace form of the adjoint bundle over a field

Let `Q` be a torsor over a field `F` and let `V` be a representation of the group. In a frame, that
is at a point of `Q` over a larger field, the sections of the adjoint bundle are tangent vectors of
the group, and their action on the bundle of `V` is that of the matrices of the tangent vectors. So
the trace form of a faithful representation of a reductive group is nondegenerate on the sections.

## Main definitions and results

* `HopfAlgebra.rowTangent`: tangent vectors in a basis of the Lie algebra.
* `HopfAlgebra.AffineTorsor.comp_adjointAction`: the action in a frame.
* `HopfAlgebra.AffineTorsor.nondegenerate_traceForm`: the trace form is nondegenerate.
-/

noncomputable section

open HopfAlgebra Module RightComodule

universe u

section LinearAlgebra

variable {F Ω U : Type*} [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup U] [Module F U] {n : ℕ}
  {f : U →ₗ[F] Fin n → Ω} {φ : End F U} {M : Matrix (Fin n) (Fin n) Ω}

/-- Vectors that span after an extension of the field give a basis there. -/
theorem LinearMap.exists_basis_apply_eq [FiniteDimensional F U]
    (hf : Submodule.span Ω (Set.range f) = ⊤) (hn : finrank F U = n) :
    ∃ (b : Basis (Fin n) F U) (c : Basis (Fin n) Ω (Fin n → Ω)), ∀ i, c i = f (b i) := by
  let b := Module.finBasisOfFinrankEq F U hn
  have h : ⊤ ≤ Submodule.span Ω (Set.range (f ∘ b)) := by
    rw [← hf, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [← b.sum_repr u, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul, ← algebraMap_smul Ω]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨b, basisOfTopLeSpanOfCardEqFinrank _ h (by simp),
    fun i ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ h _) i⟩

/-- Vectors are determined by their images after an extension of the field. -/
theorem LinearMap.injective_of_span_eq_top [FiniteDimensional F U]
    (hf : Submodule.span Ω (Set.range f) = ⊤) (hn : finrank F U = n) : Function.Injective f := by
  obtain ⟨b, c, hbc⟩ := LinearMap.exists_basis_apply_eq hf hn
  refine (injective_iff_map_eq_zero f).2 fun u hu ↦ b.ext_elem fun i ↦ ?_
  have h : ∑ l, algebraMap F Ω (b.repr u l) • c l = 0 := by
    rw [← hu]
    conv_rhs => rw [← b.sum_repr u, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, hbc, algebraMap_smul]
  have h' := c.repr_sum_self fun l ↦ algebraMap F Ω (b.repr u l)
  rw [h, map_zero] at h'
  simpa using (congrFun h' i).symm

/-- The matrix of an endomorphism after an extension of the field. -/
theorem LinearMap.exists_toMatrix_map_eq [FiniteDimensional F U]
    (hf : Submodule.span Ω (Set.range f) = ⊤) (hn : finrank F U = n)
    (h : ∀ u, f (φ u) = M.mulVec (f u)) :
    ∃ (b : Basis (Fin n) F U) (c : Basis (Fin n) Ω (Fin n → Ω)),
      LinearMap.toMatrix c c M.mulVecLin = (LinearMap.toMatrix b b φ).map (algebraMap F Ω) := by
  obtain ⟨b, c, hbc⟩ := LinearMap.exists_basis_apply_eq hf hn
  refine ⟨b, c, Matrix.ext fun i j ↦ ?_⟩
  have h₁ : M.mulVecLin (c j) = ∑ l, algebraMap F Ω (b.repr (φ (b j)) l) • c l := by
    rw [Matrix.mulVecLin_apply, hbc, ← h]
    conv_lhs => rw [← b.sum_repr (φ (b j)), map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, hbc, algebraMap_smul]
  rw [LinearMap.toMatrix_apply, h₁, c.repr_sum_self, Matrix.map_apply, LinearMap.toMatrix_apply]

/-- The trace may be computed after an extension of the field. -/
theorem LinearMap.algebraMap_trace_eq [FiniteDimensional F U]
    (hf : Submodule.span Ω (Set.range f) = ⊤) (hn : finrank F U = n)
    (h : ∀ u, f (φ u) = M.mulVec (f u)) : algebraMap F Ω (LinearMap.trace F U φ) = M.trace := by
  obtain ⟨b, c, hbc⟩ := LinearMap.exists_toMatrix_map_eq hf hn h
  rw [LinearMap.trace_eq_matrix_trace F b]
  refine (AddMonoidHom.map_trace (algebraMap F Ω : F →+ Ω) _).trans
    ((congrArg Matrix.trace hbc).symm.trans ?_)
  rw [← LinearMap.trace_eq_matrix_trace Ω c, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]

/-- The characteristic polynomial may be computed after an extension of the field. -/
theorem LinearMap.map_charpoly_eq [FiniteDimensional F U]
    (hf : Submodule.span Ω (Set.range f) = ⊤) (hn : finrank F U = n)
    (h : ∀ u, f (φ u) = M.mulVec (f u)) : φ.charpoly.map (algebraMap F Ω) = M.charpoly := by
  obtain ⟨b, c, hbc⟩ := LinearMap.exists_toMatrix_map_eq hf hn h
  rw [← LinearMap.charpoly_toMatrix φ b, ← Matrix.charpoly_map, ← hbc,
    LinearMap.charpoly_toMatrix, ← Matrix.toLin'_apply', Matrix.charpoly_toLin']

end LinearAlgebra

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {d n : ℕ}
  (e : Basis (Fin d) k (adjointComodule k H)) {R : Type u} [CommRing R] [Algebra k R]

/-- Tangent vectors in a basis of the Lie algebra. -/
def rowTangent : (Fin d → R) →ₗ[R] tangentSpace k H R where
  toFun v := ⟨formOfRow e v, fun a b ↦ by
    rw [isPointedDerivation_formOfRow e v a b, Algebra.smul_def, Algebra.smul_def,
      mul_comm (formOfRow e v a)]⟩
  map_add' v w := Subtype.ext (map_add (formOfRow e) v w)
  map_smul' r v := Subtype.ext (LinearMap.ext fun f ↦ by
    refine (formOfRow_apply e _ f).trans
      (Eq.trans ?_ (congrArg (r * ·) (formOfRow_apply e v f)).symm)
    simp [Finset.mul_sum])

/-- Tangent vectors are rows. -/
theorem bijective_rowTangent : Function.Bijective (rowTangent (R := R) e) := by
  refine ⟨fun v w h ↦ formOfRow_injective e (congrArg Subtype.val h), fun v ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := exists_formOfRow_eq e (δ := (v : H →ₗ[k] R)) fun a b ↦ by
    rw [v.2 a b, Algebra.smul_def, Algebra.smul_def, mul_comm (v.1 a)]
  exact ⟨w, Subtype.ext hw⟩

namespace AffineTorsor

variable {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {V : WeightRep T n}
  {B : Type u} [CommRing B] [Algebra k B] {Q : AffineTorsor k H B}

/-- **The action of the adjoint bundle in a frame.** -/
theorem comp_adjointAction (p : Q →ₐ[k] R) (a : Q.rows (adjointCoeff e)) (v : Q.rows V.c) :
    p ∘ (Q.adjointAction e V.isComatrix a v : Fin n → Q) =
      (V.tangentMat (rowTangent e (p ∘ (a : Fin d → Q)))).transpose.mulVec
        (p ∘ (v : Fin n → Q)) := by
  funext j
  have h (i : Fin n) : formOfRow e (p ∘ (a : Fin d → Q)) (V.c i j) * p ((v : Fin n → Q) i) =
      p (∑ l, PointDerivation.toForm k H (e l) (V.c i j) •
        ((a : Fin d → Q) l * (v : Fin n → Q) i)) := by
    refine (congrArg (· * _) (formOfRow_apply e _ _)).trans ?_
    simp only [Finset.sum_mul, map_sum, map_smul, map_mul, smul_mul_assoc]
    rfl
  refine (congrArg p (Q.adjointAction_apply e V.isComatrix a v j)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).symm

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {V : WeightRep D.torus n} [Finite ι]
  [Module.Finite ℤ X] {F : Type u} [Field F] [Algebra k F] {Q : AffineTorsor k H F}

include D in
/-- **The trace form of a faithful representation is nondegenerate** on the adjoint bundle. -/
theorem eq_zero_of_forall_trace (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {a : Q.rows (adjointCoeff e)} (ha : ∀ b, LinearMap.trace F _ (Q.adjointAction e V.isComatrix a *
      Q.adjointAction e V.isComatrix b) = 0) : a = 0 := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨Ω, _, _, _, p, hp⟩ := Q.exists_point
  let q : Q →ₐ[k] Ω := { p.toRingHom with
    commutes' := fun r ↦ by
      show p (algebraMap k Q r) = _
      rw [Algebra.algebraMap_eq_smul_one, hp, map_one, mul_one] }
  -- the sections in the frame
  let f {m : ℕ} (c : Fin m → Fin m → H) : Q.rows c →ₗ[F] Fin m → Ω :=
    { toFun := fun v ↦ p ∘ (v : Fin m → Q)
      map_add' := fun v w ↦ funext fun i ↦ map_add p _ _
      map_smul' := fun r v ↦ funext fun i ↦ map_smul p r _ }
  have hf {m : ℕ} {c : Fin m → Fin m → H} (hc : FDComod.IsComatrix (k := k) c) :
      Submodule.span Ω (Set.range (f c)) = ⊤ := Q.span_range_comp hc p.toRingHom
  have hfin {m : ℕ} {c : Fin m → Fin m → H} (hc : FDComod.IsComatrix (k := k) c) :
      FiniteDimensional F (Q.rows c) := Q.isTorsor.finite_equivariantRows hc
  have := hfin hc
  have := hfin V.isComatrix
  let M (w : Fin d → Ω) := V.tangentMat (rowTangent e w)
  have hM (w : Fin d → Ω) : (M w * M (f _ a)).trace = 0 := by
    have hw : w ∈ Submodule.span Ω (Set.range (f (adjointCoeff e))) := hf hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | zero => simp [M]
    | add x y _ _ hx hy => simp [M, add_mul, hx, hy]
    | smul r x _ hx => simp [M, hx]
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      rw [← Matrix.trace_transpose, Matrix.transpose_mul]
      refine (LinearMap.algebraMap_trace_eq (f := f V.c) (hf V.isComatrix)
        (Q.finrank_rows V.isComatrix) fun u ↦ ?_).symm.trans
          ((congrArg _ (ha b)).trans (map_zero _))
      rw [← Matrix.mulVec_mulVec]
      exact (comp_adjointAction e q a _).trans (congrArg _ (comp_adjointAction e q b u))
  obtain ⟨m, e', f', h⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV Ω
  have h₀ : rowTangent e (f _ a) = 0 := by
    rw [← h (rowTangent e (f _ a))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨w, hw⟩ := (bijective_rowTangent e).2 (tangentBaseChange (Algebra.ofId k Ω) (f' i))
    rw [← hw, hM, zero_smul]
  exact LinearMap.injective_of_span_eq_top (hf hc) (Q.finrank_rows hc)
    (((bijective_rowTangent e).1 (h₀.trans (map_zero _).symm)).trans (map_zero _).symm)

end AffineTorsor

end HopfAlgebra
