/-
Bundles of the special linear group are determined by the lattices of their vector bundles.
-/
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Coordinates
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Family
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Splitting

/-!
# Bundles of the special linear group from the lattices of their vector bundles

Bundles of the special linear group on a curve are isomorphic if their vector bundles are: the
determinant of an isomorphism of the vector bundles is a constant, so a multiple of it has
determinant one.

## Main result

* `StatementNotions.nonempty_hom_of_lattice_equiv`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

universe u

namespace StatementNotions

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- Matrices of functions whose determinant is constant are multiples of points of the special
linear group. -/
theorem exists_pointMatrix_eq_smul {B : Type u} [CommRing B] [Algebra k B] {f : B →ₐ[k] F}
    (hf : Function.Injective f) {M : Matrix (Fin n) (Fin n) F} (hM : ∀ i j, M i j ∈ Set.range f)
    {μ : k} (hμ : algebraMap k F μ ^ n * M.det = 1) :
    ∃ u : Points k (SpecialLinearFunctions k n) B,
      (CellDatum.pointMatrix (dualEntry k n) u).map f = algebraMap k F μ • M := by
  choose N hN using hM
  have h : (algebraMap k B μ • Matrix.of N).map f = algebraMap k F μ • M := Matrix.ext fun i j ↦
    (map_mul f _ _).trans (congrArg₂ (· * ·) (f.commutes μ) (hN i j))
  obtain ⟨u, hu⟩ := exists_pointMatrix_dualEntry (k := k) (M := algebraMap k B μ • Matrix.of N) <|
    hf <| (f.map_det _).trans <| by
      rw [map_one, ← hμ]
      exact (congrArg Matrix.det h).trans (by rw [Matrix.det_smul, Fintype.card_fin])
  exact ⟨u, hu ▸ h⟩

variable [IsAlgClosed k] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T T' : TwoChartTorsor (SpecialLinearFunctions k n) C k}
  {g g' : Points k (SpecialLinearFunctions k n) (k ⊗[k] C.A)}

/-- **Bundles of the special linear group with isomorphic vector bundles** are isomorphic. -/
theorem nonempty_hom_of_lattice_equiv (hn : n ≠ 0) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hT : T.IsGluedBy g) (hT' : T'.IsGluedBy g')
    (Φ : T.Fibre ψ (dualEntry k n) ≃ₗ[F] T'.Fibre ψ (dualEntry k n))
    (hΦ : ∀ x, ∀ v ∈ T.lattice ψ (dualEntry k n) x, Φ v ∈ T'.lattice ψ (dualEntry k n) x) :
    Nonempty (TwoChartTorsor.Hom (AlgHom.id k k) T T') := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := hψ.isCurveField
  have hc := isComatrix_dualEntry k n
  obtain ⟨e, he⟩ := exists_fibre_equiv hψ hc hT
  obtain ⟨e', he'⟩ := exists_fibre_equiv hψ hc hT'
  let A : (Fin n → F) ≃ₗ[F] Fin n → F := e.symm ≪≫ₗ Φ ≪≫ₗ e'
  let M : Matrix (Fin n) (Fin n) F := (LinearMap.toMatrix' A.toLinearMap)ᵀ
  have hM (v) : e' (Φ v) = e v ᵥ* M := by
    rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    simp [A]
  let G (a : Points k (SpecialLinearFunctions k n) (k ⊗[k] C.A)) : Matrix (Fin n) (Fin n) F :=
    (CellDatum.pointMatrix (dualEntry k n) a).map ψ
  have hG (a) : (G a).det = 1 := by
    have h := RingHom.map_det ψ.toRingHom (CellDatum.pointMatrix (dualEntry k n) a)
    rw [det_pointMatrix_dualEntry, map_one] at h
    exact h.symm
  have hG' : G g⁻¹ * G g = 1 := by
    rw [← Matrix.map_mul, ← CellDatum.pointMatrix_mul hc, inv_mul_cancel,
      CellDatum.pointMatrix_one hc]
    exact Matrix.map_one ψ (map_zero ψ) (map_one ψ)
  let N : Matrix (Fin n) (Fin n) F := G g⁻¹ * M * G g'
  have hN : N.det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hG, hG, one_mul, mul_one]
  -- the matrices are regular on the charts
  have h₀ {x : Place k F} (hx : ψ (C.coord k) ∈ x.ring) (i j) : M i j ∈ x.ring := by
    have h := ((he' x _).1 (hΦ x (e.symm (Pi.single i 1)) ((he x _).2
      ⟨fun _ j ↦ ?_, fun h ↦ absurd hx h⟩))).1 hx j
    · rwa [hM, e.apply_symm_apply, Matrix.single_one_vecMul] at h
    · rw [e.apply_symm_apply, Pi.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
  have h₁ {x : Place k F} (hx : (ψ (C.coord k))⁻¹ ∈ x.ring) (i j) : N i j ∈ x.ring := by
    by_cases hx' : ψ (C.coord k) ∈ x.ring
    · have h (a i j) : G a i j ∈ x.ring := (hψ.mem_range_iff _).1 ⟨_, rfl⟩ x hx' hx
      exact vecMul_mem (vecMul_mem (h _ i) (h₀ hx')) (h _) j
    · have h := ((he' x _).1 (hΦ x (e.symm (Pi.single i 1 ᵥ* G g⁻¹)) ((he x _).2
        ⟨fun h ↦ absurd h hx', fun _ j ↦ ?_⟩))).2 hx' j
      · rwa [hM, e.apply_symm_apply, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.single_one_vecMul, ← mul_assoc] at h
      · rw [e.apply_symm_apply, Matrix.vecMul_vecMul, hG', Matrix.vecMul_one, Pi.single_apply]
        split_ifs
        exacts [one_mem _, zero_mem _]
  obtain ⟨d, hd⟩ : ∃ d : k, M.det = algebraMap k F d := by
    refine exists_eq_algebraMap_of_forall_mem fun x ↦ ?_
    have h {Q : Matrix (Fin n) (Fin n) F} (hQ : ∀ i j, Q i j ∈ x.ring) : Q.det ∈ x.ring :=
      (x.ring.subtype.map_det (Matrix.of fun i j ↦ (⟨_, hQ i j⟩ : x.ring))) ▸ SetLike.coe_mem _
    rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
    exacts [h (h₀ hx), hN ▸ h (h₁ hx)]
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Matrix.det_transpose, LinearMap.det_toMatrix', map_zero] at hd
    exact A.isUnit_det'.ne_zero hd
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ (Nat.pos_of_ne_zero hn)
  have hμM : algebraMap k F μ ^ n * M.det = 1 := by
    rw [hd, ← map_pow, ← map_mul, hμ, inv_mul_cancel₀ hd0, map_one]
  obtain ⟨ε, hε⟩ := exists_pointMatrix_eq_smul (f := ψ.comp ((C.res₀ k).restrictScalars k))
    (hψ.injective.comp (C.res₀_injective k))
    (fun i j ↦ (hψ.mem_range_iff₀ (M i j)).2 fun x hx ↦ h₀ hx i j) hμM
  obtain ⟨δ, hδ⟩ := exists_pointMatrix_eq_smul (f := ψ.comp ((C.res₁ k).restrictScalars k))
    (hψ.injective.comp (C.res₁_injective k))
    (fun i j ↦ (hψ.mem_range_iff₁ (N i j)).2 fun x hx ↦ h₁ hx i j) (hN ▸ hμM)
  refine (hT.nonempty_hom_iff hT').2 ⟨ε, δ⁻¹, ?_⟩
  rw [paramMap_id, map_inv, eq_mul_inv_iff_mul_eq]
  refine pointMatrix_dualEntry_injective (Matrix.map_injective hψ.injective ?_)
  dsimp only
  rw [CellDatum.pointMatrix_mul hc, CellDatum.pointMatrix_mul hc, Matrix.map_mul, Matrix.map_mul]
  refine (congrArg (G g * ·) hδ).trans (Eq.trans ?_ (congrArg (· * G g') hε).symm)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 hG', one_mul]

end StatementNotions
