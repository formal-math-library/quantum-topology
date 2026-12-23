import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.Connected.PoleClass
import Canon.Lemmas.MainEquivalence.Covectors.AdjointForms
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology

/-!
# Linear forms on the overlap of two charts are sums of residues

A linear form on the sections of a bundle over the overlap of two charts of a curve that kills those
which extend to a chart is a class dual to the first cohomology. By Serre duality it is the sum of
the residues of a section of the dual bundle with values in the differentials.

## Main results

* `CurveField.IsLatticeFamily.exists_dualForms_eq`
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_dualForms_eq`: Higgs fields.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential Module TensorProduct

universe u

namespace CurveField

variable {k K V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {t : K}

/-- **Linear forms on the overlap of two charts** are sums of residues. -/
theorem IsLatticeFamily.exists_dualForms_eq (hL : IsLatticeFamily L)
    {S : Submodule k V} (hS : ∀ v, v ∈ S ↔ ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ L x)
    (g : S →ₗ[k] k) (h₀ : ∀ v : S, (∀ x : Place k K, t ∈ x.ring → (v : V) ∈ L x) → g v = 0)
    (h₁ : ∀ v : S, (∀ x : Place k K, t⁻¹ ∈ x.ring → (v : V) ∈ L x) → g v = 0) :
    ∃ φ ∈ dualForms L, ∀ v : S, g v = formPairing hL φ (poleAdele L t v) := by
  let f : S →ₗ[k] H1 L := poleClass L t ∘ₗ S.subtype
  have hf : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨b, hb, _, ⟨u, rfl⟩, hbu⟩ := Submodule.mem_sup.1
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 hv))
    have hx (x : Place k K) : (poleAdele L t v : Place k K → V) x - u ∈ L x := by
      have h := mem_boundedAdeles.1 hb x
      rwa [eq_sub_of_add_eq (congrFun hbu x), diag_apply] at h
    have hu (x : Place k K) (h : t ∈ x.ring) : u ∈ L x := by
      have h' := hx x
      rwa [poleAdele_of_mem L t _ h, zero_sub, neg_mem_iff] at h'
    have huS : u ∈ S := (hS u).2 fun x h _ ↦ hu x h
    have hv' : v = ⟨u, huS⟩ + (v - ⟨u, huS⟩) := by abel
    rw [hv', map_add, h₀ _ hu, h₁ _ fun x h ↦ ?_, add_zero]
    by_cases h' : t ∈ x.ring
    · exact sub_mem ((hS v).1 v.2 x h' h) (hu x h')
    · have h'' := hx x
      rwa [poleAdele_of_notMem L t _ h'] at h''
  obtain ⟨μ, rfl⟩ := hf
  obtain ⟨φ, rfl⟩ := (bijective_dualityPairing hL).2 μ
  exact ⟨φ, φ.2, fun v ↦ dualityPairing_mk hL φ _⟩

end CurveField

namespace ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm

open CurveField HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra k K] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F] {d : ℕ}
  (e : Basis (Fin d) k (adjointComodule k H)) {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F}
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **Covectors of the stack of bundles are Higgs fields**: a linear form on the vertical
derivations over the overlap is the sum of the residues of a form. -/
theorem exists_dualForms_eq (l : T.AdjointForm) (hψ : TwoChartCurve.IsFunctionField ψ)
    [IsCurveField K F] (hL : IsLatticeFamily (T.lattice ψ (adjointCoeff e))) :
    ∃ φ ∈ dualForms (T.lattice ψ (adjointCoeff e)), ∀ v : T.P.rows (adjointCoeff e),
      l.toFun (AffineTorsor.rowsEquivVertical e T.P v) =
        formPairing hL φ (poleAdele _ (ψ (C.coord K)) (T.toFibre ψ _ v)) := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  let S : Submodule K (T.Fibre ψ (adjointCoeff e)) :=
    { carrier := {v | ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → (ψ (C.coord K))⁻¹ ∈ x.ring →
        v ∈ T.lattice ψ (adjointCoeff e) x}
      zero_mem' := fun x _ _ ↦ zero_mem _
      add_mem' := fun hv hw x h h' ↦ add_mem (hv x h h') (hw x h h')
      smul_mem' := fun r v hv x h h' ↦ Submodule.smul_mem _ r (hv x h h') }
  choose w hw using fun v : S ↦ (T.mem_range_toFibre_iff hψ hc v.1).2 v.2
  have hinj := T.toFibre_injective hψ hc
  have hw' (u) (v : S) (h : T.toFibre ψ _ u = v) : w v = u := hinj ((hw v).trans h.symm)
  let g : S →ₗ[K] K :=
    { toFun := fun v ↦ l.toFun (AffineTorsor.rowsEquivVertical e T.P (w v))
      map_add' := fun v v' ↦ by
        rw [hw' (w v + w v') (v + v') (by rw [map_add, hw, hw]; rfl), map_add, map_add]
      map_smul' := fun r v ↦ by
        have h : T.toFibre ψ _ ((r ⊗ₜ[k] (1 : C.A)) • w v) = r • v.1 := by
          rw [T.toFibre_smul, hw, ← algebraMap_smul F r]
          exact congrArg (· • v.1) (ψ.commutes r)
        rw [hw' _ (r • v) h, _root_.map_smul]
        exact l.map_smul r _ }
  obtain ⟨φ, hφ, h⟩ := hL.exists_dualForms_eq (t := ψ (C.coord K)) (S := S) (fun v ↦ Iff.rfl) g
    (fun v hv ↦ by
      obtain ⟨u, hu⟩ := (T.mem_range_toFibre₀_iff hψ hc v.1).2 hv
      refine l.eq_zero₀ (κ₀ := AffineTorsor.rowsEquivVertical e T.P₀ u) fun a ↦ ?_
      rw [hw' (T.ι₀.mapRows u) v hu]
      exact AffineTorsor.Hom.rowsEquivVertical_mapRows e T.ι₀ u a) fun v hv ↦ by
      obtain ⟨u, hu⟩ := (T.mem_range_toFibre₁_iff hψ hc v.1).2 hv
      refine l.eq_zero₁ (κ₁ := AffineTorsor.rowsEquivVertical e T.P₁ u) fun a ↦ ?_
      rw [hw' (T.ι₁.mapRows u) v hu]
      exact AffineTorsor.Hom.rowsEquivVertical_mapRows e T.ι₁ u a
  refine ⟨φ, hφ, fun v ↦ ?_⟩
  have hv := (T.mem_range_toFibre_iff hψ hc (T.toFibre ψ _ v)).1 ⟨v, rfl⟩
  rw [← h ⟨_, hv⟩]
  exact congrArg (fun u ↦ l.toFun (AffineTorsor.rowsEquivVertical e T.P u)) (hw' v ⟨_, hv⟩ rfl).symm

end ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm
