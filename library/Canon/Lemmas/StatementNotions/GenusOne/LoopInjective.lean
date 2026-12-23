/-
The algebra of a loop embeds in the quantum group at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRelations
import Canon.Lemmas.QuantumGroup.LusztigRep.NaturalEndomorphism
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily

/-!
# The algebra of a loop embeds in the quantum group

Every element of the algebra of a loop is an entry of one matrix.  If its image in the quantum group
`U`, an entry of the matrix of `R₂₁ R`, vanishes, its functional vanishes on the products of divided
powers of the `E_i`, projections and divided powers of the `F_i`, as the products of the dual bases
and the `K_x` are linearly independent.  So it vanishes on all families of endomorphisms that
commute with the morphisms, and these are the functionals on the algebra of the loop.

## Main results

* `StatementNotions.GenusOne.exists_mem_entrySpan`: an element is an entry of one matrix.
* `StatementNotions.GenusOne.HalfRMatrix.injective`: the embedding.
-/

open CategoryTheory TensorProduct
open QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Vacuum FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ} {P : HalfRMatrix G q}

/-- The entries of a loop on a direct summand are entries on the object. -/
theorem entrySpan_loopMatrix_le {V W : FreeLusztigRep G ℂ q} (l : SurfaceLoop g) {f : V ⟶ W}
    {r : W ⟶ V} (h : r.hom.1 ∘ₗ f.hom.1 = LinearMap.id) :
    entrySpan (loopMatrix D g l V) ≤ entrySpan (loopMatrix D g l W) := by
  have e := congrArg (TensorProduct.map (LinearMap.compRight ℂ r.hom.1) LinearMap.id)
    (intertwines_loopMatrix (D := D) l f)
  simp only [afterMap, beforeMap, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at e
  have hr : LinearMap.compRight ℂ r.hom.1 ∘ₗ LinearMap.compRight ℂ f.hom.1 (M := V.obj.V) =
      LinearMap.id := LinearMap.ext fun u => by
    change r.hom.1 ∘ₗ f.hom.1 ∘ₗ u = u
    rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  rw [hr, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply] at e
  rw [e]
  exact entrySpan_map_le _ _

/-- **Every element of the algebra of a loop is an entry of one matrix.** -/
theorem exists_mem_entrySpan {l : SurfaceLoop g} {a : moduliAlgebra D g}
    (ha : a ∈ loopEntries D g l) :
    ∃ V : FreeLusztigRep G ℂ q, a ∈ entrySpan (loopMatrix D g l V) := by
  have : Nonempty (FreeLusztigRep G ℂ q) := ⟨trivialFree G q⟩
  refine (Submodule.mem_iSup_of_directed _ fun V W => ?_).1 ha
  refine ⟨SmallImage.prodFree V W, ?_, ?_⟩
  · exact entrySpan_loopMatrix_le l (r := ObjectProperty.homMk
        ⟨LinearMap.fst ℂ V.obj.V W.obj.V, Hopf.isRepHom_fst _ _, fun x v hv => hv.1⟩)
      (f := ObjectProperty.homMk ⟨LinearMap.inl ℂ V.obj.V W.obj.V, Hopf.isRepHom_inl _ _,
        fun x v hv => ⟨hv, zero_mem _⟩⟩) (LinearMap.fst_comp_inl _ _ _)
  · exact entrySpan_loopMatrix_le l (r := ObjectProperty.homMk
        ⟨LinearMap.snd ℂ V.obj.V W.obj.V, Hopf.isRepHom_snd _ _, fun x v hv => hv.2⟩)
      (f := ObjectProperty.homMk ⟨LinearMap.inr ℂ V.obj.V W.obj.V, Hopf.isRepHom_inr _ _,
        fun x v hv => ⟨zero_mem _, hv⟩⟩) (LinearMap.snd_comp_inr _ _ _)

namespace HalfRMatrix

/-- The elements in the divided powers of the `F_i` lower the weights by their degree. -/
theorem proj_mul_rho_lower (P : HalfRMatrix G q) (V : LusztigRep G ℂ q) (n : P.ι) (x : Λ) :
    V.proj x * V.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) =
      V.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) *
        V.proj (x + Finsupp.linearCombination ℕ G.root (P.deg n)) := by
  refine V.linearMap_ext fun y v hv => ?_
  have h := rho_mem_weight P.span_lower (V := V) (ε := -1) (fun i r x v hv => by
    rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
    exact V.F_mem i r x v hv) n hv
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [Module.End.mul_apply, Module.End.mul_apply]
  obtain rfl | hy := eq_or_ne y (x + Finsupp.linearCombination ℕ G.root (P.deg n))
  · rw [add_sub_cancel_right] at h
    rw [V.proj_of_mem hv, V.proj_of_mem h]
  · rw [V.proj_of_mem_of_ne hv hy, map_zero,
      V.proj_of_mem_of_ne h fun h => hy (sub_eq_iff_eq_add.1 h)]

/-- The functionals on `U` have every product of elements of the three parts of Lusztig's form as
value on the entries of the matrix of `R₂₁ R`. -/
theorem exists_dual_apply_entriesOf_matrix (P : HalfRMatrix G q) (V : FreeLusztigRep G ℂ q)
    (m n : P.ι) (x : Λ) :
    ∃ δ : Module.Dual ℂ (Uq.latticeSpecialization ℂ G.weightDatum q), ∀ ξ,
      δ (entriesOf (P.matrix V) ξ) = ξ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) *
        V.obj.proj x * V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n))) := by
  classical
  let y := x + Finsupp.linearCombination ℕ G.root (P.deg n)
  let K := Uq.latticeSpecialization.K ℂ G.weightDatum q
  obtain ⟨δ, hδ⟩ := LinearMap.exists_extend
    (Finsupp.lapply (m, -x - y, n) ∘ₗ P.linearIndependent.repr)
  have hδ (i : P.ι × Λ × P.ι) : δ (P.f i.1 * K i.2.1 * P.e i.2.2) =
      Finsupp.single i 1 (m, -x - y, n) :=
    (LinearMap.congr_fun hδ ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩).trans
      (congrArg (· (m, -x - y, n)) (P.linearIndependent.repr_eq_single i _ rfl))
  obtain ⟨c, hc⟩ : ∃ c : P.ι → Λ → ℂˣ, ∀ n y, P.e n * K (-y) = (c n y : ℂ) • (K (-y) * P.e n) := by
    refine ⟨fun n y => (q ^ (P.deg n).sum fun i r => r • G.weightDatum.pairing i (-y))⁻¹,
      fun n y => ?_⟩
    have h := (P.span_e (P.deg n)).le (Submodule.subset_span ⟨n, rfl, rfl⟩)
    rw [Uq.latticeSpecialization.K_mul_of_mem_span_E _ h, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  let A (p : P.ι × Λ) : Module.End ℂ V.obj.V :=
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) * V.obj.proj p.2
  let B (p : P.ι × Λ) : Module.End ℂ V.obj.V :=
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower p.1)) * V.obj.proj p.2
  have hA : {p | A p ≠ 0}.Finite := finite_setOf_rho_mul_proj_ne_zero P.span_raise (V := V.obj)
    (ε := 1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_E, one_smul]
      exact V.obj.E_mem i r x v hv) one_ne_zero P.finite_deg
  have hB : {p | B p ≠ 0}.Finite := finite_setOf_rho_mul_proj_ne_zero P.span_lower (V := V.obj)
    (ε := -1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
      exact V.obj.F_mem i r x v hv) (neg_ne_zero.2 one_ne_zero) P.finite_deg
  have hU : P.upperMatrix V = ∑ p ∈ insert (m, x) hA.toFinset, A p ⊗ₜ (P.f p.1 * K (-p.2)) :=
    finsum_eq_sum_of_support_subset _ fun p hp => Finset.mem_insert_of_mem <| hA.mem_toFinset.2
      fun h => hp (by rw [← zero_tmul _ (P.f p.1 * K (-p.2)), ← h])
  have hL : P.lowerMatrix V = ∑ p ∈ insert (n, y) hB.toFinset, B p ⊗ₜ (P.e p.1 * K (-p.2)) :=
    finsum_eq_sum_of_support_subset _ fun p hp => Finset.mem_insert_of_mem <| hB.mem_toFinset.2
      fun h => hp (by rw [← zero_tmul _ (P.e p.1 * K (-p.2)), ← h])
  have hAB (p p' : P.ι × Λ) (h : p'.2 ≠ p.2 + Finsupp.linearCombination ℕ G.root (P.deg p'.1)) :
      A p * B p' = 0 := by
    have h1 := congrArg (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) * · *
      V.obj.proj p'.2) (P.proj_mul_rho_lower V.obj p'.1 p.2)
    have h2 : V.obj.proj (p.2 + Finsupp.linearCombination ℕ G.root (P.deg p'.1)) *
        V.obj.proj p'.2 = 0 :=
      LinearMap.ext fun v => V.obj.proj_of_mem_of_ne (V.obj.proj_mem _ v) h
    simpa only [A, B, mul_assoc, h2, mul_zero] using h1
  have hδ' (p p' : P.ι × Λ) : δ (P.f p.1 * K (-p.2) * (P.e p'.1 * K (-p'.2))) =
      c p'.1 p'.2 * Finsupp.single (p.1, -p.2 - p'.2, p'.1) 1 (m, -x - y, n) := by
    rw [hc, mul_smul_comm, ← mul_assoc, mul_assoc (P.f _), Uq.latticeSpecialization.K_mul_K,
      ← sub_eq_add_neg, map_smul, smul_eq_mul, ← hδ]
  have h0 (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (p p' : P.ι × Λ)
      (h : ¬(p = (m, x) ∧ p' = (n, y))) : ξ (A p * B p') •
        δ (P.f p.1 * K (-p.2) * (P.e p'.1 * K (-p'.2))) = 0 := by
    by_contra! h0
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 h0
    rw [hδ'] at h2
    obtain ⟨h3, h4, h5⟩ : m = p.1 ∧ -x - y = -p.2 - p'.2 ∧ n = p'.1 := by
      simpa using (Finsupp.single_apply_ne_zero.1 (right_ne_zero_of_mul h2)).1
    have h6 : p'.2 = p.2 + Finsupp.linearCombination ℕ G.root (P.deg p'.1) := by
      by_contra h6
      exact h1 (by rw [hAB p p' h6, map_zero])
    rw [h6, ← h5] at h4
    have h7 : x = p.2 := smul_right_injective Λ (two_ne_zero' ℤ) (by
      linear_combination (norm := module) (-1 : ℤ) • h4)
    exact h ⟨Prod.ext h3.symm h7.symm, Prod.ext h5.symm (by rw [h6, ← h5, ← h7])⟩
  refine ⟨(((c n y)⁻¹ : ℂˣ) : ℂ) • δ, fun ξ => ?_⟩
  rw [LinearMap.smul_apply, matrix, hU, hL, Finset.sum_mul_sum]
  simp only [map_sum, LinearMap.sum_apply, Algebra.TensorProduct.tmul_mul_tmul, entriesOf_tmul,
    map_smul]
  rw [Finset.sum_eq_single_of_mem (m, x) (Finset.mem_insert_self _ _) fun p _ hp =>
      Finset.sum_eq_zero fun p' _ => h0 ξ p p' fun h => hp h.1,
    Finset.sum_eq_single_of_mem (n, y) (Finset.mem_insert_self _ _) fun p' _ hp' =>
      h0 ξ _ p' fun h => hp' h.2, hδ', Finsupp.single_eq_same, mul_one,
    smul_eq_mul, smul_eq_mul, mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    mul_one]
  have h1 := congrArg (A (m, x) * ·) (P.proj_mul_rho_lower V.obj n x)
  refine congrArg ξ (h1.symm.trans ?_)
  have h2 : V.obj.proj x * V.obj.proj x = V.obj.proj x := V.obj.proj_comp_proj x
  simp only [A, ← mul_assoc]
  rw [mul_assoc (V.obj.ρ _), h2]

/-- **The algebra of a loop embeds in `U`.** -/
theorem injective {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    {φ : loopSubalgebra D g l →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hφ : IsLoopMap P.matrix φ) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
  obtain ⟨V, ξ, hξ⟩ := exists_mem_entrySpan ((toSubmodule_loopSubalgebra hl).le a.2)
  obtain rfl : a = ⟨entriesOf (loopMatrix D g l V) ξ, Algebra.subset_adjoin ⟨V, ξ, rfl⟩⟩ :=
    Subtype.ext hξ.symm
  have ha : entriesOf (P.matrix V) ξ = 0 := (hφ V ξ).symm.trans ha
  refine Subtype.ext ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun χ => ?_)
  obtain ⟨z, hz, hχ⟩ := exists_endomorphisms_of_functional
    (fun f => intertwines_loopMatrix (D := D) l f) χ
  refine (hχ V ξ).symm.trans (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_
    (FreeLusztigRep.mem_triangularSpan_of_natural hz V)))
  rintro _ ⟨v, w, x, rfl⟩
  let σ := V.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)
  let ψ := ((LinearMap.mul ℂ _).compl₁₂ (LinearMap.mulRight ℂ (V.obj.proj x) ∘ₗ σ.toLinearMap)
    σ.toLinearMap).compr₂ ξ
  have hE : V.obj.ρ (v.map fun p => RestrictedUq.E _ ℂ q p.1 p.2).prod =
      σ (v.map fun p => RestrictedUq.E _ ℂ q p.1 p.2).prod := by
    simp [σ, map_list_prod, Function.comp_def, RestrictedUq.ofRootLattice_E]
  have hF : V.obj.ρ (w.map fun p => RestrictedUq.F _ ℂ q p.1 p.2).prod =
      σ (w.map fun p => RestrictedUq.F _ ℂ q p.1 p.2).prod := by
    simp [σ, map_list_prod, Function.comp_def, RestrictedUq.ofRootLattice_F]
  rw [hE, hF]
  have h1 (m n) : ψ (P.raise m) (P.lower n) = 0 := by
    obtain ⟨δ, hδ⟩ := P.exists_dual_apply_entriesOf_matrix V m n x
    exact (hδ ξ).symm.trans (by rw [ha, map_zero])
  refine (Submodule.span_le (p := LinearMap.ker (ψ _))).2 ?_
    ((P.span_lower _).ge (Submodule.subset_span ⟨w, rfl, rfl⟩))
  rintro _ ⟨n, -, rfl⟩
  refine (Submodule.span_le (p := LinearMap.ker (ψ.flip (P.lower n)))).2 ?_
    ((P.span_raise _).ge (Submodule.subset_span ⟨v, rfl, rfl⟩))
  rintro _ ⟨m, -, rfl⟩
  exact h1 m n

end HalfRMatrix

end StatementNotions.GenusOne
