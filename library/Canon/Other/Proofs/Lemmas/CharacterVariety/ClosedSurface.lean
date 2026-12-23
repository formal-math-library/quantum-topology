import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.TreeAction
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Labelling a torus boundary when the peripheral traces are regular

Two commuting matrices of integral trace span, with the identity and their product, a finite
algebra over the valuation ring, so they fix the vertex of a lattice. So when all peripheral
traces are regular the torus boundary is labelled by a vertex, and a surface of the action can be
chosen away from it.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F}

/-- Two commuting matrices of integral trace fix a common vertex. -/
theorem exists_fixed_of_commute {A B : SL(2, F)} (hAB : Commute A B)
    (hA : A.1.trace ∈ O) (hB : B.1.trace ∈ O) :
    ∃ v : Vertex O, A • v = v ∧ B • v = v := by
  let t : O := ⟨_, hA⟩
  let s : O := ⟨_, hB⟩
  have hAB' : A.1 * B.1 = B.1 * A.1 := congrArg (fun g : SL(2, F) => g.1) hAB.eq
  have hsq : ∀ (g : SL(2, F)) (r : O), (r : F) = g.1.trace → g.1 * g.1 = r • g.1 - 1 ∧
      (g⁻¹).1 = r • (1 : Matrix (Fin 2) (Fin 2) F) - g.1 := by
    intro g r hr
    have hinv : (g⁻¹).1 = r • (1 : Matrix (Fin 2) (Fin 2) F) - g.1 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Algebra.smul_def, Matrix.algebraMap_matrix_apply, ValuationSubring.algebraMap_apply,
          hr, Matrix.trace_fin_two]
    refine ⟨?_, hinv⟩
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hinv, sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  obtain ⟨hAA, hAi⟩ := hsq A t rfl
  obtain ⟨hBB, hBi⟩ := hsq B s rfl
  let R : Submodule O (Matrix (Fin 2) (Fin 2) F) :=
    Submodule.span O {1, A.1, B.1, A.1 * B.1}
  have hmem : ∀ M ∈ ({1, A.1, B.1, A.1 * B.1} : Set (Matrix (Fin 2) (Fin 2) F)), M ∈ R :=
    fun M hM => Submodule.subset_span hM
  have h1R : (1 : Matrix (Fin 2) (Fin 2) F) ∈ R := hmem _ (by simp)
  have hAR : A.1 ∈ R := hmem _ (by simp)
  have hBR : B.1 ∈ R := hmem _ (by simp)
  have hABR : A.1 * B.1 ∈ R := hmem _ (by simp)
  have hclosed : ∀ g : SL(2, F), g = A ∨ g = B ∨ g = A⁻¹ ∨ g = B⁻¹ → ∀ M ∈ R, g.1 * M ∈ R := by
    have key : (∀ M ∈ R, A.1 * M ∈ R) ∧ ∀ M ∈ R, B.1 * M ∈ R := by
      refine ⟨fun M hM => ?_, fun M hM => ?_⟩ <;> induction hM using Submodule.span_induction with
      | mem M hM =>
        rcases hM with rfl | rfl | rfl | rfl
        all_goals
          first
          | (rw [mul_one]; assumption)
          | (rw [hAA]; exact sub_mem (R.smul_mem _ hAR) h1R)
          | (rw [hBB]; exact sub_mem (R.smul_mem _ hBR) h1R)
          | assumption
          | (rw [← hAB']; exact hABR)
          | (rw [← mul_assoc, hAA, sub_mul, smul_mul_assoc, one_mul]
             exact sub_mem (R.smul_mem _ hABR) hBR)
          | (rw [← mul_assoc, ← hAB', mul_assoc, hBB, mul_sub, mul_smul_comm, mul_one]
             exact sub_mem (R.smul_mem _ hABR) hAR)
      | zero => simp
      | add M N _ _ ihM ihN => rw [mul_add]; exact add_mem ihM ihN
      | smul r M _ ih => rw [mul_smul_comm]; exact R.smul_mem r ih
    rintro g (rfl | rfl | rfl | rfl) M hM
    · exact key.1 M hM
    · exact key.2 M hM
    · rw [hAi, sub_mul, smul_mul_assoc, one_mul]
      exact sub_mem (R.smul_mem _ hM) (key.1 M hM)
    · rw [hBi, sub_mul, smul_mul_assoc, one_mul]
      exact sub_mem (R.smul_mem _ hM) (key.2 M hM)
  -- the lattice
  let ev : (Fin 2 → F) → Matrix (Fin 2) (Fin 2) F →ₗ[O] (Fin 2 → F) := fun e =>
    { toFun := fun M => M.mulVec e
      map_add' := fun M N => Matrix.add_mulVec M N e
      map_smul' := fun r M => Matrix.smul_mulVec r M e }
  let L : Submodule O (Fin 2 → F) := R.map (ev ![1, 0]) ⊔ R.map (ev ![0, 1])
  have hlat : Submodule.IsLattice F L := by
    refine ⟨((Submodule.fg_span (Set.toFinite _)).map _).sup ((Submodule.fg_span
      (Set.toFinite _)).map _), ?_⟩
    refine eq_top_iff.2 fun z _ => ?_
    have h0 : (![1, 0] : Fin 2 → F) ∈ L :=
      Submodule.mem_sup_left ⟨1, h1R, Matrix.one_mulVec _⟩
    have h1 : (![0, 1] : Fin 2 → F) ∈ L :=
      Submodule.mem_sup_right ⟨1, h1R, Matrix.one_mulVec _⟩
    have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hz]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))
  have hstable : ∀ g : SL(2, F), g = A ∨ g = B ∨ g = A⁻¹ ∨ g = B⁻¹ →
      ∀ z ∈ L, g.1.mulVec z ∈ L := by
    intro g hg z hz
    obtain ⟨_, ⟨M, hM, rfl⟩, _, ⟨N, hN, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
    rw [Matrix.mulVec_add]
    refine add_mem (Submodule.mem_sup_left ⟨_, hclosed g hg M hM, ?_⟩)
      (Submodule.mem_sup_right ⟨_, hclosed g hg N hN, ?_⟩)
    · show (g.1 * M).mulVec _ = g.1.mulVec (M.mulVec _)
      exact (Matrix.mulVec_mulVec _ _ _).symm
    · show (g.1 * N).mulVec _ = g.1.mulVec (N.mulVec _)
      exact (Matrix.mulVec_mulVec _ _ _).symm
  have hfix : ∀ g : SL(2, F), g = A ∨ g = B → g • Vertex.of ⟨L, hlat⟩ = Vertex.of ⟨L, hlat⟩ := by
    intro g hg
    rw [smul_of]
    congr 2
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [matrixMap_apply]
      exact hstable g (hg.imp id Or.inl) z hz
    · refine ⟨(g⁻¹).1.mulVec z, hstable g⁻¹ (Or.inr (Or.inr (hg.imp (congrArg _) (congrArg _))))
        z hz, ?_⟩
      rw [matrixMap_apply, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  exact ⟨_, hfix A (Or.inl rfl), hfix B (Or.inr rfl)⟩

end Canon.BassSerreTree

namespace Canon.CharacterVariety

variable {N : Type*} [TopologicalSpace N] {x₀ : manifoldBoundary 3 N}
  {P : Ideal (coordinateRing (FundamentalGroup N (x₀ : N)))} [P.IsPrime]
  {x : ValuationSubring P.ResidueField}
  {Q : Ideal (representationRing (FundamentalGroup N (x₀ : N)))} [Q.IsPrime]
  {y : ValuationSubring Q.ResidueField}

/-- When all traces of a torus are regular at the ideal point, its fundamental group fixes a
vertex of the tree of a lift. -/
theorem IsLift.exists_fixed_of_regular {G : Type*} [Group G] {T : Type*} [TopologicalSpace T]
    {t₀ : T} (hT : Nonempty (T ≃ₜ Torus)) (ι : FundamentalGroup T t₀ →* G)
    {P : Ideal (coordinateRing G)} [P.IsPrime] {x : ValuationSubring P.ResidueField}
    {Q : Ideal (representationRing G)} [Q.IsPrime] {y : ValuationSubring Q.ResidueField}
    (h : IsLift P x Q y) (hreg : ∀ a, IsRegularAt P x (regularTraceFunction G (ι a))) :
    ∃ v : BassSerreTree.Vertex y, ∀ a, tautologicalRepresentation Q (ι a) • v = v := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_torus hT.some t₀
  set ρ := (tautologicalRepresentation Q).comp ι
  set a := e.symm (Multiplicative.ofAdd (1, 0))
  set b := e.symm (Multiplicative.ofAdd (0, 1))
  have hab : Commute (ρ a) (ρ b) := ((Commute.all _ _).map e.symm).map ρ
  obtain ⟨v, hav, hbv⟩ := BassSerreTree.exists_fixed_of_commute hab
    ((h.isRegularAt_iff_trace_mem _).1 (hreg a)) ((h.isRegularAt_iff_trace_mem _).1 (hreg b))
  refine ⟨v, fun c => ?_⟩
  show ρ c ∈ MulAction.stabilizer SL(2, Q.ResidueField) v
  have hc : c = a ^ (Multiplicative.toAdd (e c)).1 * b ^ (Multiplicative.toAdd (e c)).2 := by
    apply e.injective
    rw [map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact Multiplicative.toAdd.injective (by simp)
  rw [hc, map_mul, map_zpow, map_zpow]
  exact mul_mem (zpow_mem hav _) (zpow_mem hbv _)

/-- When all peripheral traces are regular at the ideal point, the torus boundary is labelled by
vertices of the tree of a lift. -/
theorem IsLift.nonempty_boundaryLabelling (hT : Nonempty (manifoldBoundary 3 N ≃ₜ Torus))
    (h : IsLift P x Q y)
    (hreg : ∀ a, IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀ a))) :
    Nonempty (Labelling
      (fun g (v : BassSerreTree.Vertex y) => tautologicalRepresentation Q g • v)
      (manifoldBoundary 3 N)) := by
  obtain ⟨v, hv⟩ := h.exists_fixed_of_regular hT _ hreg
  obtain ⟨φ⟩ := hT
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace (manifoldBoundary 3 N) :=
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let back : ∀ z, z ∈ manifoldBoundary 3 N → Path.Homotopic.Quotient z (x₀ : N) := fun z hz =>
    .mk (((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).map continuous_subtype_val).symm)
  refine ⟨⟨fun z hz p => tautologicalRepresentation Q
      (FundamentalGroup.fromPath (p.trans (back z hz)))⁻¹ • v, ?_, ?_⟩⟩
  · intro z hz g p
    show tautologicalRepresentation Q _ • v = tautologicalRepresentation Q g⁻¹ •
      (tautologicalRepresentation Q _ • v)
    rw [← mul_smul, ← map_mul, ← mul_inv_rev]
    congr 3
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  · intro z w hz hw p η hη
    let η' : Path (⟨z, hz⟩ : manifoldBoundary 3 N) ⟨w, hw⟩ :=
      { toFun := fun t => ⟨η t, hη t⟩, source' := by simp, target' := by simp }
    let u := FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀
      (FundamentalGroup.fromPath (.mk ((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).trans
        (η'.trans (PathConnectedSpace.somePath x₀ ⟨w, hw⟩).symm))))
    have key : FundamentalGroup.fromPath ((p.trans (.mk η)).trans (back w hw)) =
        u * FundamentalGroup.fromPath (p.trans (back z hz)) := by
      rw [FundamentalGroup.mul_def]
      have hmap : u = FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk
            ((PathConnectedSpace.somePath x₀ ⟨z, hz⟩).map continuous_subtype_val)).trans
            ((Path.Homotopic.Quotient.mk η).trans (back w hw))) := by
        show FundamentalGroup.fromPath (.mk (Path.map _ continuous_subtype_val)) = _
        rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans]
        rfl
      rw [hmap]
      congr 1
      simp only [Path.Homotopic.Quotient.trans_assoc]
      congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc (back z hz),
        show (back z hz).trans (Path.Homotopic.Quotient.mk _) = Path.Homotopic.Quotient.refl z from
          Path.Homotopic.Quotient.symm_trans (.mk _),
        Path.Homotopic.Quotient.refl_trans]
    show tautologicalRepresentation Q _ • v = tautologicalRepresentation Q _ • v
    rw [key, mul_inv_rev, map_mul, mul_smul]
    congr 1
    rw [map_inv, inv_smul_eq_iff]
    exact (hv _).symm

end Canon.CharacterVariety
