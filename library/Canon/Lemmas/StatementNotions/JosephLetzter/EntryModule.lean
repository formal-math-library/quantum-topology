/-
The entries of the monodromy of a module as a module over the adjoint action.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.QuantumDeterminant
import Canon.Lemmas.StatementNotions.JosephLetzter.DominantModules
import Canon.Lemmas.StatementNotions.JosephLetzter.ExtremeEntries

/-!
# The entries of the monodromy as a module

The map `W* ⊗ W → U`, `φ ⊗ v ↦ (φ ⊗ id)(R₂₁ R (v ⊗ 1))`, is a homomorphism to the adjoint action
(`StatementNotions.adjoint_vectorEntry`). So for a module of a quantum group with an extreme pair
`(v, φ)` a subspace stable under the `E_i` and the `F_i` contains every entry as soon as it contains
the entry at `(v, φ)` (`StatementNotions.entry_mem_of_isExtremePair`), and a right ideal of the image
of Rosso's map containing these entries is the whole image (`StatementNotions.one_mem_of_entry_mem`).
-/

universe u v

open TensorProduct Hopf Hopf.RibbonCompletion Coalgebra

noncomputable section

namespace StatementNotions

section General

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

/-- The linear form `f ↦ φ(f v)` on endomorphisms, as a linear map in `φ ⊗ v`. -/
def vectorForm (k W : Type*) [Field k] [AddCommGroup W] [Module k W] :
    Module.Dual k W ⊗[k] W →ₗ[k] Module.Dual k (Module.End k W) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun φ v => φ ∘ₗ LinearMap.applyₗ v)
    (fun _ _ _ => LinearMap.add_comp _ _ _) (fun _ _ _ => LinearMap.smul_comp _ _ _)
    (fun _ _ _ => by rw [map_add, LinearMap.comp_add])
    (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul]))

/-- Every linear form on the endomorphisms of a finite-dimensional space is a sum of forms
`f ↦ φ(f v)`. -/
theorem range_vectorForm (k W : Type*) [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] : LinearMap.range (vectorForm k W) = ⊤ := by
  have h : (LinearMap.range (vectorForm k W)).dualCoannihilator = ⊥ :=
    eq_bot_iff.mpr fun f hf => (Submodule.mem_bot k).mpr <| LinearMap.ext fun v =>
      (Module.forall_dual_apply_eq_zero_iff k (f v)).mp fun φ =>
        (Submodule.mem_dualCoannihilator _).mp hf _ (LinearMap.mem_range_self _ (φ ⊗ₜ[k] v))
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (vectorForm k W)), h,
    Submodule.dualAnnihilator_bot]

/-- **The entries are a homomorphism** from `W* ⊗ W` to the adjoint action. -/
theorem adjoint_vectorEntry (W : Hopf.FDRep k U) (hW : 𝓡.category W) (a : U)
    (z : Module.Dual k W.V ⊗[k] W.V) :
    Hopf.adjoint k a (entry U (vectorForm k W.V z) (𝓡.monodromy W hW)) =
      entry U (vectorForm k W.V (tensorRep (dualRep W.ρ) W.ρ a z)) (𝓡.monodromy W hW) := by
  rw [adjoint_entry_monodromy]
  refine congrArg (fun ω => entry U ω (𝓡.monodromy W hW)) ?_
  rw [tensorRep_apply, ← (ℛ k a).eq]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_comp, hp, hq]
  | tmul φ v => rfl

/-- A matrix is the sum of its entries at the coordinates of a basis. -/
theorem sum_tmul_entry {E X ι : Type*} [AddCommGroup E] [Module k E] [AddCommGroup X] [Module k X]
    [Fintype ι] (b : Module.Basis ι k E) (t : E ⊗[k] X) :
    ∑ i, b i ⊗ₜ[k] TensorProduct.lid k X ((b.coord i).rTensor X t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hp, hq]
  | tmul f x =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply, b.sum_repr]

/-- **Right ideals.** A subspace closed under products with the image of Rosso's map on the right
that contains all entries of the monodromy of a non-zero module contains `1`. -/
theorem one_mem_of_entry_mem (W : Hopf.FDRep k U) [Nontrivial W.V] (hW : 𝓡.category W)
    {P : Submodule k U} (hP : ∀ a ∈ P, ∀ b ∈ rossoImage 𝓡, a * b ∈ P)
    (h : ∀ ω, entry U ω (𝓡.monodromy W hW) ∈ P) : 1 ∈ P := by
  have hW' := 𝓡.dual_mem W hW
  have hg : coevaluation k W.V 1 ≠ 0 := fun h0 => by
    have h1 := LinearMap.tensorDualToEnd_coevaluation (k := k) (V := W.V)
    rw [h0, map_zero] at h1
    obtain ⟨v, hv⟩ := exists_ne (0 : W.V)
    exact hv (LinearMap.congr_fun h1 v).symm
  have hR : (𝓡.rMatrix W W.dual hW hW').val (coevaluation k W.V 1) ≠ 0 := fun h0 => hg <| by
    have h1 := congrArg (𝓡.rMatrix W W.dual hW hW')⁻¹.val h0
    rwa [← Module.End.mul_apply, Units.inv_mul, map_zero] at h1
  obtain ⟨F, hF⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k _).mp hR)
  have hc : LinearMap.toSpanSingleton k (W.V ⊗[k] Module.Dual k W.V) (coevaluation k W.V 1) =
      coevaluation k W.V := LinearMap.ext_ring (one_smul k (coevaluation k W.V 1))
  have key := FurtherTheory.entry_of_invariant (isFusionFamily_monodromy 𝓡) hW hW'
    (g := coevaluation k W.V 1) (fun a => by
      have := isRepHom_coevaluation W.ρ a
      rwa [← hc] at this) F
  have hmem : entry U (F ∘ₗ LinearMap.applyₗ (coevaluation k W.V 1))
      (firstLeg k W.V W.dual.V U (𝓡.monodromy W hW) * (𝓡.rMatrix W W.dual hW hW').val ⊗ₜ[k] 1 *
        secondLeg k W.V W.dual.V U (𝓡.monodromy W.dual hW')) ∈ P := by
    rw [← sum_tmul_entry (Module.finBasis k (Module.End k W.V)) (𝓡.monodromy W hW),
      ← sum_tmul_entry (Module.finBasis k (Module.End k W.dual.V)) (𝓡.monodromy W.dual hW')]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
    have := hP _ (h ((Module.finBasis k (Module.End k W.V)).coord j)) _
      (entry_mem_rossoImage W.dual hW' ((Module.finBasis k (Module.End k W.dual.V)).coord i))
    simp only [firstLeg, secondLeg, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact P.smul_mem _ this
  rw [key, Algebra.algebraMap_eq_smul_one] at hmem
  exact (P.smul_mem_iff hF).mp hmem

end General

section Quantum

open QuantumGroup
open QuantumGroup.LatticeDatum (weightLattice)

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
  {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))} [𝓡.LOperators] {χ : (I → ℤ) → (I → ℤ) → kˣ}

/-- **The entries are generated by the extreme entry.** -/
theorem entry_mem_of_isExtremePair {W : Hopf.FDRep k (Uq k t (weightLattice C))}
    (hW : 𝓡.category W) {x : I → ℤ} {v : W.V} {φ : Module.Dual k W.V}
    (h : IsExtremePair χ W.ρ x v φ) {P : Submodule k (Uq k t (weightLattice C))}
    (hE : ∀ i, ∀ a ∈ P, Hopf.adjoint k (Uq.E k t _ i) a ∈ P)
    (hF : ∀ i, ∀ a ∈ P, Hopf.adjoint k (Uq.F k t _ i) a ∈ P)
    (h0 : entry _ (φ ∘ₗ LinearMap.applyₗ v) (𝓡.monodromy W hW) ∈ P)
    (ω : Module.Dual k (Module.End k W.V)) : entry _ ω (𝓡.monodromy W hW) ∈ P := by
  let Q : Submodule k (Module.Dual k W.V ⊗[k] W.V) :=
    P.comap (entryMap (𝓡.monodromy W hW) ∘ₗ vectorForm k W.V)
  have hQ (a) (ha : ∀ b ∈ P, Hopf.adjoint k a b ∈ P) (z) (hz : z ∈ Q) :
      (W.dual.tensor W).ρ a z ∈ Q := by
    change entry _ (vectorForm k W.V (tensorRep (dualRep W.ρ) W.ρ a z)) _ ∈ P
    rw [← adjoint_vectorEntry]
    exact ha _ hz
  have hF' (i : I) (w : W.V) (hw : φ ⊗ₜ[k] w ∈ Q) : φ ⊗ₜ[k] W.ρ (Uq.F k t _ i) w ∈ Q := by
    have h1 := hQ _ (hF i) _ hw
    rw [FurtherTheory.tensor_apply_of_comul W.dual W (Uq.comul_F i)] at h1
    change dualRep W.ρ _ φ ⊗ₜ[k] _ + dualRep W.ρ _ φ ⊗ₜ[k] _ ∈ Q at h1
    rwa [h.F_apply, TensorProduct.zero_tmul, zero_add, Uq.K_apply_of_mem h.mem_lowest,
      ← TensorProduct.smul_tmul', Q.smul_mem_iff (Units.ne_zero _)] at h1
  have hE' (i : I) (ψ : Module.Dual k W.V) (hψ : ∀ w : W.V, ψ ⊗ₜ[k] w ∈ Q) (w : W.V) :
      dualRep W.ρ (Uq.E k t _ i) ψ ⊗ₜ[k] w ∈ Q := by
    have h1 := hQ _ (hE i) _ (hψ (W.ρ (Uq.K k t _ (-(weightLattice C).root i)) w))
    rw [FurtherTheory.tensor_apply_of_comul W.dual W (Uq.comul_E i)] at h1
    change dualRep W.ρ _ ψ ⊗ₜ[k] _ + dualRep W.ρ _ ψ ⊗ₜ[k] _ ∈ Q at h1
    rw [map_one, Module.End.one_apply, ← Module.End.mul_apply (W.ρ (Uq.K k t _ _)), ← map_mul,
      Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one, Module.End.one_apply] at h1
    have h2 := Submodule.mem_comap.mp h1
    rw [map_add] at h2
    exact (Submodule.add_mem_iff_left P (hψ _)).mp h2
  have h1 : ∀ w : W.V, φ ⊗ₜ[k] w ∈ Q := by
    suffices (⊤ : Submodule k W.V) ≤ Q.comap (TensorProduct.mk k _ W.V φ) from fun w => this trivial
    rw [← h.wordSpan_F]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, _, rfl, rfl⟩
    induction l with
    | nil => simpa using! h0
    | cons i l ih => simpa using! hF' i _ ih
  have h2 : ∀ ψ (w : W.V), ψ ⊗ₜ[k] w ∈ Q := by
    suffices (⊤ : Submodule k (Module.Dual k W.V)) ≤
      ⨅ w, Q.comap ((TensorProduct.mk k _ W.V).flip w) from fun ψ w =>
        (Submodule.mem_iInf _).mp (this trivial) w
    rw [← h.wordSpan_E]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, _, rfl, rfl⟩
    refine (Submodule.mem_iInf _).mpr ?_
    induction l with
    | nil => simpa using! h1
    | cons i l ih => simpa using! hE' i _ ih
  have hω : ω ∈ LinearMap.range (vectorForm k W.V) := range_vectorForm k W.V ▸ trivial
  obtain ⟨z, rfl⟩ := hω
  have : (⊤ : Submodule k _) ≤ Q := by
    rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨ψ, w, rfl⟩
    exact h2 ψ w
  exact this trivial

end Quantum

end StatementNotions
