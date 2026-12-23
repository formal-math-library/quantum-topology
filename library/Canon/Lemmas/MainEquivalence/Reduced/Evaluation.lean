import Canon.Lemmas.MainEquivalence.Higgs.Derivations
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.MainEquivalence.Regular.BorelForm
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.MainEquivalence.RationalPoint

/-!
# Associated bundles in terms of a rational point

A rational point of a torsor on a curve identifies the generic fibre of the bundle that a comatrix
associates with the torsor with a space of row vectors. If a translate of the point is regular at a
place, then its matrix carries the lattice at the place to the vectors with regular entries.

## Main results

* `HopfAlgebra.AffineTorsor.span_range_comp_rows`: the values of the rows at a point.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_fibre_equiv`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing S] [Algebra k S] {n : ℕ} {c : Fin n → Fin n → H} (P : AffineTorsor k H B)
  (y : P.A →ₐ[k] S)

/-- The values of the rows at a point of the torsor generate all vectors. -/
theorem span_range_comp_rows (hc : FDComod.IsComatrix (k := k) c) :
    Submodule.span S (Set.range fun r : P.rows c ↦ y ∘ (r : Fin n → P.A)) = ⊤ := by
  let M := Submodule.span S (Set.range fun r : P.rows c ↦ y ∘ (r : Fin n → P.A))
  have h (z : P.A ⊗[B] P.rows c) : (y.compLeft (Fin n)) (P.isTorsor.rowsMap c z) ∈ M := by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero (P.isTorsor.rowsMap c)).symm ▸
        (map_zero (y.compLeft (Fin n))).symm ▸ zero_mem M
    | add z w hz hw =>
      exact (map_add (P.isTorsor.rowsMap c) z w).symm ▸
        (map_add (y.compLeft (Fin n)) _ _).symm ▸ add_mem hz hw
    | tmul a r =>
      have h1 : y.compLeft (Fin n) (a • (r : Fin n → P.A)) = y a • (y ∘ (r : Fin n → P.A)) :=
        funext fun j ↦ map_mul y _ _
      exact (P.isTorsor.rowsMap_tmul a r).symm ▸ h1 ▸ M.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun S (Fin n))).2 fun j ↦ ?_
  obtain ⟨z, hz⟩ := (P.isTorsor.bijective_rowsMap hc).2 (Pi.single j 1)
  have h1 := h z
  rw [hz] at h1
  convert h1
  ext i
  simp [Pi.single_apply, apply_ite y]

/-- The values of a row at a translate of a point. -/
theorem act_comp_row (g : Points k H S) (r : P.rows c) :
    P.act y g ∘ (r : Fin n → P.A) = (y ∘ (r : Fin n → P.A)) ᵥ* CellDatum.pointMatrix c g := by
  ext j
  change P.isAlgebraCoaction.act y g.val _ = _
  rw [RightComodule.IsAlgebraCoaction.act_apply,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 r.2 j, map_sum]
  simp [Matrix.vecMul, dotProduct, CellDatum.pointMatrix]

variable {F : Type u} [Field F] [Algebra k F]

/-- The values of the rows at a point over a field are coordinates. -/
theorem exists_rows_equiv {Q : AffineTorsor k H F} {v : Q.A →ₐ[k] F}
    (hv : ∀ a, v (algebraMap F Q.A a) = a) (hc : FDComod.IsComatrix (k := k) c) :
    ∃ e : Q.rows c ≃ₗ[F] (Fin n → F), ∀ r, e r = v ∘ (r : Fin n → Q.A) := by
  let e : Q.rows c →ₗ[F] Fin n → F :=
    { toFun r := v ∘ (r : Fin n → Q.A)
      map_add' r r' := funext fun j ↦ map_add v _ _
      map_smul' a r := funext fun j ↦ by
        simp [Algebra.smul_def, hv] }
  have h : Function.Surjective e := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Q.span_range_comp_rows v hc, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  have : FiniteDimensional F (Q.rows c) := Q.isTorsor.finite_equivariantRows hc
  have h' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e)
    (by rw [Q.finrank_rows hc, finrank_fin_fun])).2 h
  exact ⟨.ofBijective e ⟨h', h⟩, fun r ↦ rfl⟩

/-- The lattice that the rows generate at a place, in terms of a point that is regular there. -/
theorem mem_generatedLattice_iff {V : Type*} [AddCommGroup V] [Module k V] [Module F V]
    [IsScalarTower k F V] {y : P.A →ₐ[k] F} (hc : FDComod.IsComatrix (k := k) c)
    {e : V ≃ₗ[F] Fin n → F} {w : P.rows c → V} (hw : ∀ r, e (w r) = y ∘ (r : Fin n → P.A))
    {x : Place k F} {g : Points k H F} (hg : ∀ a, P.act y g a ∈ x.ring) (v : V) :
    v ∈ generatedLattice w x ↔ ∀ j, (e v ᵥ* CellDatum.pointMatrix c g) j ∈ x.ring := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add v v' _ _ hv hv' =>
      intro j
      rw [map_add, Matrix.add_vecMul]
      exact add_mem (hv j) (hv' j)
    | smul a v _ hv =>
      intro j
      rw [← algebraMap_smul F a v, map_smul, Matrix.smul_vecMul]
      exact mul_mem (x.algebraMap_mem a) (hv j)
    | mem v hv =>
      obtain ⟨a, ha, r, rfl⟩ := hv
      intro j
      rw [map_smul, Matrix.smul_vecMul, hw, ← act_comp_row]
      exact mul_mem ha (hg _)
  · intro hv
    let A : Subalgebra k F := { x.ring.toSubring with algebraMap_mem' := x.algebraMap_mem }
    have h (z : Fin n → A) : ∃ u ∈ generatedLattice w x,
        e u ᵥ* CellDatum.pointMatrix c g = fun j ↦ (z j : F) := by
      have hz := P.span_range_comp_rows ((P.act y g).codRestrict A hg) hc ▸
        Submodule.mem_top (x := z)
      induction hz using Submodule.span_induction with
      | zero => exact ⟨0, zero_mem _, by simp; rfl⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨u, hu, h⟩ := hz
        obtain ⟨u', hu', h'⟩ := hz'
        exact ⟨u + u', add_mem hu hu', by rw [map_add, Matrix.add_vecMul, h, h']; rfl⟩
      | smul a z _ hz =>
        obtain ⟨u, hu, h⟩ := hz
        exact ⟨(a : F) • u, smul_mem_generatedLattice_of_mem a.2 hu, by
          rw [map_smul, Matrix.smul_vecMul, h]; rfl⟩
      | mem z hz =>
        obtain ⟨r, rfl⟩ := hz
        refine ⟨w r, one_smul F (w r) ▸ smul_mem_generatedLattice w (one_mem _) r, ?_⟩
        rw [hw, ← act_comp_row]
        rfl
    obtain ⟨u, hu, h1⟩ := h fun j ↦ ⟨_, hv j⟩
    have h2 := congrArg (· ᵥ* CellDatum.pointMatrix c g⁻¹) h1
    simp only [Matrix.vecMul_vecMul, ← CellDatum.pointMatrix_mul hc, mul_inv_cancel,
      CellDatum.pointMatrix_one hc, Matrix.vecMul_one] at h2
    exact e.injective h2 ▸ hu

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k} {n : ℕ}
  {c : Fin n → Fin n → H}

/-- **A rational point gives coordinates on the generic fibre.** The matrix of a point of the group
carries the lattice at a place to the vectors with regular entries if the translate of the rational
point is regular there. -/
theorem exists_fibre_equiv (s : T.RationalPoint ψ) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) : ∃ e : T.Fibre ψ c ≃ₗ[F] Fin n → F,
      ∀ (x : Place k F) (g : Points k H F), (s.act g).IsRegularAt x → ∀ v, v ∈ T.lattice ψ c x ↔
        ∀ j, (e v ᵥ* CellDatum.pointMatrix c g) j ∈ x.ring := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := (T.genericHom ψ).existsUnique_algHom s.eval (AlgHom.id k F)
    s.eval_algebraMap
  obtain ⟨e, he⟩ : ∃ e : T.Fibre ψ c ≃ₗ[F] Fin n → F,
      ∀ r : (T.generic ψ).rows c, e r = v ∘ (r : Fin n → (T.generic ψ).A) :=
    AffineTorsor.exists_rows_equiv (DFunLike.congr_fun hv') hc
  refine ⟨e, fun x g hg w ↦ ?_⟩
  by_cases hx : ψ (C.coord k) ∈ x.ring
  · rw [T.lattice_eq₀ hx]
    refine T.P₀.mem_generatedLattice_iff (V := T.Fibre ψ c) (y := s.eval.comp T.ι₀.toAlgHom) hc
      (fun r ↦ (he _).trans ?_) (fun a ↦ ?_) w
    · rw [← hv]
      rfl
    · rw [← T.ι₀.act_comp]
      exact hg.1 hx a
  · have hx' := (x.ring.mem_or_inv_mem _).resolve_left hx
    rw [T.lattice_eq₁ hψ hc hx']
    refine T.P₁.mem_generatedLattice_iff (V := T.Fibre ψ c) (y := s.eval.comp T.ι₁.toAlgHom) hc
      (fun r ↦ (he _).trans ?_) (fun a ↦ ?_) w
    · rw [← hv]
      rfl
    · rw [← T.ι₁.act_comp]
      exact hg.2 hx' a

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

end
