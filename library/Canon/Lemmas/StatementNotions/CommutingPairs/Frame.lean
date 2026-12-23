/-
The torus of the weights of a classical group and its root vectors.
-/
import Canon.Lemmas.Hopf.DualSubalgebraPullback
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Frame
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# The torus of a classical group

The functions on the connected reductive group of a root datum are the matrix coefficients of
representations of the enveloping algebra with weights in the lattice.  Every weighted
finite-dimensional representation of the operators `e_i`, `f_i`, `h_y` satisfies the Serre
relations, so these are all coefficients of representations of the operators.  The functions
therefore have a torus with root vectors, a triangular frame.

## Main results

* `StatementNotions.CommutingPairs.bijective_toFunctionRing`: the two algebras of functions.
* `StatementNotions.CommutingPairs.transferFrame`: a triangular frame along an isomorphism.
* `StatementNotions.CommutingPairs.exists_triangularFrame`: the torus of the weights.
-/

noncomputable section

open QuantumGroup ReductiveDatum envelopingAlgebra ChainFactorization ShortProofs.GoodLocus
  FurtherNotions.QuantumGroup.ReductiveDatum WithConv

attribute [local instance 1100] HopfAlgebraStruct.toBialgebra
attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.CommutingPairs

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The index of a simple root. -/
def simpleEquiv : I ≃ (base G).support :=
  FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.supportEquiv (Module.Dual.eval ℤ Λ)
    (α := G.root) (γ := fun i ↦ (G.coroot i).toIntLinearMap) G.coroot_root G.isFiniteType

/-- The simple root of an index. -/
theorem root_simpleEquiv (i : I) : (rootDatum G).root (simpleEquiv G i) = G.root i :=
  rootDatum_root_simpleIndex G i

/-- The simple coroot of an index. -/
theorem coroot_simpleEquiv (i : I) :
    (rootDatum G).coroot (simpleEquiv G i) = (G.coroot i).toIntLinearMap :=
  rootDatum_coroot_simpleIndex G i

/-- The operators of the root datum in the Lie algebra. -/
def generator : (base G).support ⊕ (base G).support ⊕ Module.Dual ℤ Λ → G.lieAlgebra ℂ :=
  Sum.elim (fun i ↦ lieAlgebra.e G ℂ ((simpleEquiv G).symm i))
    (Sum.elim (fun i ↦ lieAlgebra.f G ℂ ((simpleEquiv G).symm i)) fun y ↦
      lieAlgebra.h G ℂ y.toAddMonoidHom)

/-- The map of the algebra of the operators to the enveloping algebra. -/
def presentationAlg : (base G).genAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (FreeLieAlgebra.lift ℂ (generator G)))

/-- Its values on the Lie algebra. -/
theorem presentationAlg_ι (x) : presentationAlg G (UniversalEnvelopingAlgebra.ι ℂ x) =
    ι G ℂ (FreeLieAlgebra.lift ℂ (generator G) x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ..

/-- The enveloping algebra as a quotient of the algebra of the operators. -/
def presentation : (base G).genAlgebra ℂ →ₐc[ℂ] G.envelopingAlgebra ℂ :=
  BialgHom.ofAlgHom (presentationAlg G)
    (UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext ℂ _ fun x ↦ by
      rw [AlgHom.comp_apply, presentationAlg_ι]
      exact (UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι ℂ _ _).trans
        (UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι ℂ _ _).symm)
    (UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext ℂ _ fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, presentationAlg_ι, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, comul_ι]
      refine Eq.trans (congrArg _ (UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι ℂ _ x)) ?_
      rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        presentationAlg_ι, map_one])

/-- The image of a raising operator. -/
theorem presentation_genE (i : (base G).support) : presentation G ((base G).genE ℂ i) =
    ι G ℂ (lieAlgebra.e G ℂ ((simpleEquiv G).symm i)) :=
  (presentationAlg_ι G _).trans (congrArg _ (FreeLieAlgebra.lift_of_apply ..))

/-- The image of a lowering operator. -/
theorem presentation_genF (i : (base G).support) : presentation G ((base G).genF ℂ i) =
    ι G ℂ (lieAlgebra.f G ℂ ((simpleEquiv G).symm i)) :=
  (presentationAlg_ι G _).trans (congrArg _ (FreeLieAlgebra.lift_of_apply ..))

/-- The image of a coweight. -/
theorem presentation_genY (y : Module.Dual ℤ Λ) : presentation G ((base G).genY ℂ y) =
    ι G ℂ (lieAlgebra.h G ℂ y.toAddMonoidHom) :=
  (presentationAlg_ι G _).trans (congrArg _ (FreeLieAlgebra.lift_of_apply ..))

variable {G}

/-- A representation of the enveloping algebra as one of the algebra of the operators. -/
abbrev pullbackRep (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) :
    Hopf.FDRep ℂ ((base G).genAlgebra ℂ) where
  V := M.V
  ρ := M.ρ.comp (presentation G : (base G).genAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ)

/-- The weight vectors of the two algebras are the same. -/
theorem mem_weightVectors_iff {N : Hopf.FDRep ℂ ((base G).genAlgebra ℂ)}
    {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ N.V}
    (hρ : ρ.comp (presentation G : (base G).genAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ) = N.ρ) {x : Λ}
    {v : N.V} : v ∈ RootPairing.Base.weightVectors N x ↔ v ∈ weightSpace G ℂ ρ x := by
  rw [RootPairing.Base.mem_weightVectors, mem_weightSpace]
  have h : ∀ y, N.ρ ((base G).genY ℂ y) = ρ (ι G ℂ (lieAlgebra.h G ℂ y.toAddMonoidHom)) := fun y ↦
    (AlgHom.congr_fun hρ _).symm.trans (congrArg ρ (presentation_genY G y))
  refine ⟨fun hv μ ↦ ?_, fun hv y ↦ ?_⟩
  · exact (LinearMap.congr_fun (h μ.toIntLinearMap) v).symm.trans (hv μ.toIntLinearMap)
  · exact (LinearMap.congr_fun (h y) v).trans (hv y.toAddMonoidHom)

omit [DecidableEq I] in
/-- The relation of two elements in a representation. -/
theorem ρ_ι_comm (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) (a b : G.lieAlgebra ℂ) (v : M.V) :
    M.ρ (ι G ℂ a) (M.ρ (ι G ℂ b) v) =
      M.ρ (ι G ℂ b) (M.ρ (ι G ℂ a) v) + M.ρ (ι G ℂ ⁅a, b⁆) v := by
  rw [ι_lie, map_sub, LinearMap.sub_apply, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, add_sub_cancel]

/-- A representation of the group is a weighted representation of the operators. -/
theorem isWeighted_pullbackRep {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)}
    (hM : isGroupRep G M) : (base G).IsWeighted (pullbackRep M) := by
  have hE : ∀ i, (pullbackRep M).ρ ((base G).genE ℂ i) = _ := fun i ↦
    congrArg M.ρ (presentation_genE G i)
  have hF : ∀ i, (pullbackRep M).ρ ((base G).genF ℂ i) = _ := fun i ↦
    congrArg M.ρ (presentation_genF G i)
  have hY : ∀ y, (pullbackRep M).ρ ((base G).genY ℂ y) = _ := fun y ↦
    congrArg M.ρ (presentation_genY G y)
  have hι : ∀ (c : ℂ) (a : G.lieAlgebra ℂ), ι G ℂ (c • a) = c • ι G ℂ a := fun c a ↦
    (ιLinear G ℂ).map_smul c a
  have hroot : ∀ (i : (base G).support) y, (rootDatum G).toLinearMap ((rootDatum G).root i) y =
      y (G.root ((simpleEquiv G).symm i)) := fun i y ↦ by
    rw [← root_simpleEquiv, Equiv.apply_symm_apply]
    rfl
  refine ⟨fun y i v ↦ ?_, fun y i v ↦ ?_, fun i j v ↦ ?_, ?_⟩
  · rw [hE, hY, ρ_ι_comm, lieAlgebra.lie_h_e, hι, map_smul, hroot]
    rfl
  · rw [hF, hY, ρ_ι_comm, lieAlgebra.lie_h_f, ← neg_smul, hι, map_smul, hroot, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  · rw [hE, hF, ρ_ι_comm]
    congr 1
    split_ifs with h
    · subst h
      rw [lieAlgebra.lie_e_f, hY]
      obtain ⟨i, rfl⟩ := (simpleEquiv G).surjective i
      rw [coroot_simpleEquiv, Equiv.symm_apply_apply]
      rfl
    · rw [lieAlgebra.lie_e_f_of_ne G ℂ fun h' ↦ h ((simpleEquiv G).symm.injective h')]
      rw [show ι G ℂ (0 : G.lieAlgebra ℂ) = 0 from (ιLinear G ℂ).map_zero, map_zero,
        LinearMap.zero_apply]
  · refine Eq.trans (iSup_congr fun x ↦ ?_) hM
    exact Submodule.ext fun v ↦ mem_weightVectors_iff (N := pullbackRep M) rfl

/-- The Serre relation in a finite-dimensional representation. -/
theorem ad_pow_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {h e f x : Module.End ℂ V} (he : ⁅h, e⁆ = 2 • e) (hf : ⁅h, f⁆ = -(2 • f)) (hef : ⁅e, f⁆ = h)
    {n : ℕ} (hx : ⁅h, x⁆ = (n : ℂ) • x) (hex : ⁅e, x⁆ = 0) :
    (LieAlgebra.ad ℂ (Module.End ℂ V) f ^ (n + 1)) x = 0 := by
  by_cases h0 : h = 0
  · have hf0 : f = 0 := by
      rw [h0, zero_lie, zero_eq_neg, two_smul, ← two_smul ℂ] at hf
      exact (smul_eq_zero.1 hf).resolve_left two_ne_zero
    rw [hf0, map_zero, zero_pow n.succ_ne_zero, LinearMap.zero_apply]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have t : IsSl2Triple h e f := ⟨h0, hef, he, hf⟩
  exact (⟨hx0, hx, hex⟩ : t.HasPrimitiveVectorWith x (n : ℂ)).pow_toEnd_f_eq_zero_of_eq_nat rfl

omit [DecidableEq I] in
/-- The Serre relations in a finite-dimensional representation. -/
theorem serre_of_relations {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {h : (Λ →+ ℤ) → Module.End ℂ V} {e f : I → Module.End ℂ V}
    (he : ∀ μ i, ⁅h μ, e i⁆ = (μ (G.root i) : ℂ) • e i)
    (hf : ∀ μ i, ⁅h μ, f i⁆ = -((μ (G.root i) : ℂ) • f i))
    (hef : ∀ i, ⁅e i, f i⁆ = h (G.coroot i)) (hef' : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (i j : I)
    (hij : i ≠ j) :
    (LieAlgebra.ad ℂ (Module.End ℂ V) (e i) ^ G.cartan.serreExp i j) (e j) = 0 ∧
      (LieAlgebra.ad ℂ (Module.End ℂ V) (f i) ^ G.cartan.serreExp i j) (f j) = 0 := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, G.cartan.serreExp i j = n + 1 ∧
      G.coroot i (G.root j) = -(n : ℤ) := by
    have := G.cartan.cartan_nonpos i j hij
    refine ⟨(-G.cartan.cartan i j).toNat, ?_, ?_⟩
    · rw [CartanDatum.serreExp]
      omega
    · rw [G.coroot_root]
      omega
  have h2 : G.coroot i (G.root i) = 2 := by rw [G.coroot_root, G.cartan.cartan_diag]
  have he2 := he (G.coroot i) i
  have hf2 := hf (G.coroot i) i
  have hen := he (G.coroot i) j
  have hfn := hf (G.coroot i) j
  rw [h2, Int.cast_ofNat, ofNat_smul_eq_nsmul] at he2 hf2
  rw [hn', Int.cast_neg, Int.cast_natCast] at hen hfn
  rw [hn]
  constructor
  · refine ad_pow_apply_eq_zero (h := -h (G.coroot i)) (e := f i) ?_ ?_ ?_ ?_ ?_
    · rw [neg_lie, hf2, neg_neg]
    · rw [neg_lie, he2]
    · rw [← lie_skew, hef]
    · rw [neg_lie, hen, neg_smul, neg_neg]
    · rw [← lie_skew, hef' j i hij.symm, neg_zero]
  · exact ad_pow_apply_eq_zero he2 hf2 (hef i) (by rw [hfn, neg_smul, neg_neg]) (hef' i j hij)

omit [DecidableEq I] in
/-- A representation of the Lie algebra is one of the enveloping algebra. -/
theorem exists_ρ_ι_eq {A : Type*} [Ring A] [Algebra ℂ A] (φ : G.lieAlgebra ℂ →ₗ⁅ℂ⁆ A) :
    ∃ ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] A, ∀ x, ρ (ι G ℂ x) = φ x :=
  ⟨UniversalEnvelopingAlgebra.lift ℂ φ, UniversalEnvelopingAlgebra.lift_ι_apply ℂ φ⟩

/-- A weighted representation is one of the Lie algebra. -/
theorem exists_lieHom {N : Hopf.FDRep ℂ ((base G).genAlgebra ℂ)} (hN : (base G).IsWeighted N) :
    ∃ φ : G.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ N.V,
      (∀ i, φ (lieAlgebra.e G ℂ i) = N.ρ ((base G).genE ℂ (simpleEquiv G i))) ∧
      (∀ i, φ (lieAlgebra.f G ℂ i) = N.ρ ((base G).genF ℂ (simpleEquiv G i))) ∧
      ∀ μ, φ (lieAlgebra.h G ℂ μ) = N.ρ ((base G).genY ℂ μ.toIntLinearMap) := by
  set R := hN.toWeightRep
  have hroot : ∀ i (y : Module.Dual ℤ Λ), (rootDatum G).toLinearMap
      ((rootDatum G).root (simpleEquiv G i)) y = y (G.root i) := fun i y ↦ by
    rw [root_simpleEquiv]
    rfl
  let h' : (Λ →+ ℤ) →+ Module.End ℂ N.V := AddMonoidHom.mk'
    (fun μ ↦ N.ρ ((base G).genY ℂ μ.toIntLinearMap)) fun μ ν ↦ R.hom_ext fun x v hv ↦ by
      have hv' := RootPairing.Base.mem_weightVectors.1 hv
      rw [LinearMap.add_apply, hv', hv', hv', ← add_smul]
      congr 1
      exact Int.cast_add ..
  let e' : I → Module.End ℂ N.V := fun i ↦ N.ρ ((base G).genE ℂ (simpleEquiv G i))
  let f' : I → Module.End ℂ N.V := fun i ↦ N.ρ ((base G).genF ℂ (simpleEquiv G i))
  have hh : ∀ μ ν, ⁅h' μ, h' ν⁆ = 0 := fun μ ν ↦ R.hom_ext fun x v hv ↦ by
    have hv' := RootPairing.Base.mem_weightVectors.1 hv
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    change N.ρ _ (N.ρ _ v) - N.ρ _ (N.ρ _ v) = _
    rw [hv', hv', map_smul, map_smul, hv', hv', smul_comm, sub_self, LinearMap.zero_apply]
  have he : ∀ μ i, ⁅h' μ, e' i⁆ = (μ (G.root i) : ℂ) • e' i := fun μ i ↦ LinearMap.ext fun v ↦ by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    change N.ρ _ (N.ρ _ v) - N.ρ _ (N.ρ _ v) = _
    rw [hN.comm_y_e, add_sub_cancel_left, hroot]
    rfl
  have hf : ∀ μ i, ⁅h' μ, f' i⁆ = -((μ (G.root i) : ℂ) • f' i) := fun μ i ↦
    LinearMap.ext fun v ↦ by
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
      change N.ρ _ (N.ρ _ v) - N.ρ _ (N.ρ _ v) = _
      rw [hN.comm_y_f, sub_sub_cancel_left, hroot]
      rfl
  have hef : ∀ i, ⁅e' i, f' i⁆ = h' (G.coroot i) := fun i ↦ LinearMap.ext fun v ↦ by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    change N.ρ _ (N.ρ _ v) - N.ρ _ (N.ρ _ v) = _
    rw [hN.comm_e_f, add_sub_cancel_left, if_pos rfl, coroot_simpleEquiv]
    rfl
  have hef' : ∀ i j, i ≠ j → ⁅e' i, f' j⁆ = 0 := fun i j hij ↦ LinearMap.ext fun v ↦ by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    change N.ρ _ (N.ρ _ v) - N.ρ _ (N.ρ _ v) = _
    rw [hN.comm_e_f, add_sub_cancel_left, if_neg fun h ↦ hij ((simpleEquiv G).injective h)]
    rfl
  have hs := serre_of_relations (h := h') he hf hef hef'
  exact ⟨lieAlgebra.lift G h' e' f' hh he hf hef hef' (fun i j hij ↦ (hs i j hij).1)
      fun i j hij ↦ (hs i j hij).2, fun i ↦ lieAlgebra.lift_e .., fun i ↦ lieAlgebra.lift_f ..,
      fun μ ↦ lieAlgebra.lift_h ..⟩

/-- Weighted representations factor through the enveloping algebra. -/
theorem exists_comp_presentation_eq {N : Hopf.FDRep ℂ ((base G).genAlgebra ℂ)}
    (hN : (base G).IsWeighted N) : ∃ ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ N.V,
      ρ.comp (presentation G : (base G).genAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ) = N.ρ := by
  obtain ⟨φ, he, hf, hh⟩ := exists_lieHom hN
  obtain ⟨ρ, hρ⟩ := exists_ρ_ι_eq φ
  have key : φ.comp (FreeLieAlgebra.lift ℂ (generator G)) =
        (N.ρ : (base G).genAlgebra ℂ →ₗ⁅ℂ⁆ _).comp (UniversalEnvelopingAlgebra.ι ℂ) := by
    refine FreeLieAlgebra.hom_ext fun x ↦ ?_
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
    rcases x with i | i | y
    · exact (he _).trans
        (congrArg (fun i ↦ N.ρ ((base G).genE ℂ i)) ((simpleEquiv G).apply_symm_apply i))
    · exact (hf _).trans
        (congrArg (fun i ↦ N.ρ ((base G).genF ℂ i)) ((simpleEquiv G).apply_symm_apply i))
    · exact hh _
  refine ⟨ρ, UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext ℂ _ fun x ↦ ?_⟩
  exact (congrArg ρ (presentationAlg_ι G x)).trans ((hρ _).trans (LieHom.congr_fun key x))

variable (G) in
/-- A function on the classical group is a function of the root datum. -/
theorem comp_presentation_mem (f : ClassicalFunctions G) : toConv (functional G f ∘ₗ
    (presentation G : (base G).genAlgebra ℂ →ₗ[ℂ] G.envelopingAlgebra ℂ)) ∈
      (base G).representativeSubalgebra ℂ := by
  let S : Submodule ℂ (ClassicalFunctions G) :=
    ((base G).representativeSubalgebra ℂ).toSubmodule.comap
      ((WithConv.linearEquiv ℂ _).symm.toLinearMap ∘ₗ LinearMap.lcomp ℂ ℂ
        (presentation G : (base G).genAlgebra ℂ →ₗ[ℂ] G.envelopingAlgebra ℂ) ∘ₗ functional G)
  exact span_coeffAt S (fun M hM φ v ↦
    Hopf.FDRep.toConv_coeff_mem_coeffSpan (isWeighted_pullbackRep hM) v φ) f

variable (G) in
/-- The functions on the classical group as functions of the root datum. -/
def toFunctionRing : ClassicalFunctions G →ₐc[ℂ] (base G).FunctionRing ℂ :=
  BialgHom.ofAlgHom (Hopf.DualSubalgebra.pullback (presentation G) (comp_presentation_mem G))
    (AlgHom.ext fun f ↦ congrArg (functional G f) (map_one (presentation G)))
    (AlgHom.ext fun f ↦ Hopf.DualSubalgebra.map_pullback_comul _ _
      ((base G).isClosed_representativeSubalgebra ℂ)
      (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f)

variable (G) in
/-- The enveloping algebra is a quotient of the algebra of the operators. -/
theorem presentation_surjective : Function.Surjective (presentation G) := by
  let A : Subalgebra ℂ (G.envelopingAlgebra ℂ) :=
    (presentation G : (base G).genAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ).range
  have hA : ∀ a, presentation G a ∈ A := fun a ↦ ⟨a, rfl⟩
  let S : LieSubalgebra ℂ (G.lieAlgebra ℂ) :=
    { (Subalgebra.toSubmodule A).comap (ιLinear G ℂ) with
      lie_mem' := fun {x y} hx hy ↦ by
        change ι G ℂ ⁅x, y⁆ ∈ A
        rw [ι_lie]
        exact sub_mem (mul_mem hx hy) (mul_mem hy hx) }
  have key : ∀ x, ι G ℂ x ∈ A := lieAlgebra.mem_of_generators G ℂ S
    (fun μ ↦ show ι G ℂ _ ∈ A from presentation_genY G μ.toIntLinearMap ▸ hA _)
    (fun i ↦ by
      have h := hA ((base G).genE ℂ (simpleEquiv G i))
      rwa [presentation_genE, Equiv.symm_apply_apply] at h)
    fun i ↦ by
      have h := hA ((base G).genF ℂ (simpleEquiv G i))
      rwa [presentation_genF, Equiv.symm_apply_apply] at h
  have h : A = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_ιLinear, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact key x
  intro a
  exact h.ge (Algebra.mem_top (x := a))

variable (G) in
/-- The functions on the classical group are the functions of the root datum. -/
theorem bijective_toFunctionRing : Function.Bijective (toFunctionRing G) := by
  constructor
  · refine fun f g hfg ↦ functional_injective G (LinearMap.ext fun a ↦ ?_)
    obtain ⟨a, rfl⟩ := presentation_surjective G a
    exact congrArg (fun f ↦ RootPairing.Base.FunctionRing.toForm ℂ (base G) f a) hfg
  · intro f
    induction f using RootPairing.Base.FunctionRing.induction with
    | coeff N hN v φ =>
      obtain ⟨ρ, hρ⟩ := exists_comp_presentation_eq hN
      have hM : isGroupRep G { V := N.V, ρ := ρ } := (iSup_congr fun x ↦
        (Submodule.ext fun v ↦ mem_weightVectors_iff hρ).symm).trans hN.iSup_weightVectors
      exact ⟨coeffAt hM φ v, RootPairing.Base.FunctionRing.ext fun u ↦
        congrArg (fun A : Module.End ℂ N.V ↦ φ (A v)) (AlgHom.congr_fun hρ u)⟩
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, map_add _ _ _⟩
    | smul c f hf =>
      obtain ⟨a, rfl⟩ := hf
      exact ⟨c • a, map_smul _ _ _⟩

section Transfer

open HopfAlgebra

variable {H H' X ι Y : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing H'] [HopfAlgebra ℂ H']
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : TriangularFrame φ b) {j : H' →ₐc[ℂ] H}
  (hj : Function.Bijective j)

/-- The Lie algebra of the torus along a homomorphism. -/
theorem map_torusLie (l : X →+ ℂ) :
    PointDerivation.map j (torusLie φ l) = torusLie (φ.comp j) l :=
  PointDerivation.ext fun _ ↦ rfl

include hj in
/-- An isomorphism gives all tangent vectors. -/
theorem surjective_pointDerivation_map : Function.Surjective (PointDerivation.map j) := by
  let e := BialgEquiv.ofBijective j hj
  exact fun δ ↦ ⟨PointDerivation.map (e.symm : H →ₐc[ℂ] H') δ, PointDerivation.ext fun f ↦
    congrArg (PointDerivation.toForm ℂ H' δ) (e.symm_apply_apply f)⟩

/-- A triangular frame along an isomorphism. -/
def transferFrame : TriangularFrame (φ.comp j) b where
  e i := PointDerivation.map j (F.e i)
  f i := PointDerivation.map j (F.f i)
  surjective := F.surjective.comp hj.2
  lie_torus_e l i := by rw [← map_torusLie, ← LieHom.map_lie, F.lie_torus_e, map_smul]
  lie_torus_f l i := by rw [← map_torusLie, ← LieHom.map_lie, F.lie_torus_f, map_smul]
  lie_e_f i j' := by
    rw [← LieHom.map_lie, F.lie_e_f]
    split_ifs
    · exact map_torusLie _
    · exact map_zero _
  lieSpan_eq_top := by
    have h := congrArg (LieSubalgebra.map (PointDerivation.map j)) F.lieSpan_eq_top
    rw [LieSubalgebra.map_lieSpan, ← LieHom.range_eq_map,
      (LieHom.range_eq_top _).2 (surjective_pointDerivation_map hj), Set.image_union,
      Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp] at h
    rw [← h]
    congr 3

end Transfer

variable (G) in
/-- The torus of the weights, with root vectors. -/
theorem exists_triangularFrame :
    ∃ φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ,
      (∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
        φ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)) ∧
      Nonempty (HopfAlgebra.TriangularFrame φ (base G)) := by
  have : Fintype G.cartan.roots := G.isFiniteType.finite_roots.fintype
  refine ⟨(RootPairing.Base.FunctionRing.torus ℂ (base G)).comp (toFunctionRing G),
    fun M hM ψ x v hv ↦ ?_, ⟨transferFrame (RootPairing.Base.FunctionRing.triangularFrame ℂ _)
      (bijective_toFunctionRing G)⟩⟩
  exact RootPairing.Base.FunctionRing.torus_coefficient (isWeighted_pullbackRep hM)
    ((mem_weightVectors_iff (N := pullbackRep M) rfl).2 hv) ψ

end StatementNotions.CommutingPairs
