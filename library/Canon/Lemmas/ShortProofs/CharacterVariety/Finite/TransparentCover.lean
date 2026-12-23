/-
Every object of finite rank is the image of a transparent object times one fixed object.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.ChainFactorization.ModuliAlgebra
import Canon.QuantumGroup.FrobeniusAdjunction
import Canon.QuantumGroup.LusztigRepDual
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.QuantumGroup.SmallFrobenius.Normal
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.HopfImage
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.SmallImage

/-!
# Covers by transparent objects times a fixed object

There is an object `P` of finite rank of `Rep_q(G)` such that every object `V` of finite rank is
the image of a morphism `W ⊗ P → V` with `W` fixed by the small quantum group `u_q`: the maps
`P → V` that commute with `u_q` generate `V`, since the image of `u_q` in `End P` is a Frobenius
algebra, and they are the invariants of `u_q` in `V ⊗ P*`.

* `ChainFactorization.SmallImage.exists_hom_of_commute`: the maps that commute with `u_q`.
* `ChainFactorization.SmallImage.exists_transparent_cover`: the cover.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization.SmallImage

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- An object of finite dimension is locally finite-dimensional. -/
theorem isLocallyFiniteDim_free (V : FreeLusztigRep G ℂ q) :
    LusztigRep.isLocallyFiniteDim G ℂ q V.obj := fun v =>
  ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top,
    by simp only [top_inf_eq, V.obj.iSup_weight, le_refl]⟩

/-- A map that commutes with a Hopf subalgebra, tensored with the identity, commutes with its
action on the tensor products. -/
theorem tensorRep_map_apply {U : Type*} [Ring U] [HopfAlgebra ℂ U] {K : Subalgebra ℂ U}
    (hK : HopfAlgebra.IsHopfSubalgebra K) {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (ρ : U →ₐ[ℂ] Module.End ℂ A) (σ : U →ₐ[ℂ] Module.End ℂ B) (τ : U →ₐ[ℂ] Module.End ℂ C)
    (f : A →ₗ[ℂ] B) (hf : ∀ a ∈ K, f ∘ₗ ρ a = σ a ∘ₗ f) {a : U} (ha : a ∈ K) (t : A ⊗[ℂ] C) :
    TensorProduct.map f LinearMap.id (Hopf.tensorRep ρ τ a t) =
      Hopf.tensorRep σ τ a (TensorProduct.map f LinearMap.id t) := by
  obtain ⟨y, hy⟩ := hK.comul_mem a ha
  have key : ∀ y : K ⊗[ℂ] K,
      TensorProduct.map f LinearMap.id ∘ₗ
          Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
            (Algebra.TensorProduct.map ρ τ (Algebra.TensorProduct.map K.val K.val y)) =
        Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
            (Algebra.TensorProduct.map σ τ (Algebra.TensorProduct.map K.val K.val y)) ∘ₗ
          TensorProduct.map f LinearMap.id := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine TensorProduct.ext' fun u w => ?_
      have hb := LinearMap.congr_fun (hf b b.2) u
      simp only [LinearMap.comp_apply] at hb
      simp [Module.endTensorEndAlgHom, hb]
    | add y z hy hz => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hz]
  have h := LinearMap.congr_fun (key y) t
  simp only [LinearMap.comp_apply] at h
  change TensorProduct.map f LinearMap.id (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map ρ τ (Coalgebra.comul a)) t) =
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map σ τ (Coalgebra.comul a)) (TensorProduct.map f LinearMap.id t)
  rw [← hy]
  exact h

/-- On the trivial object the small quantum group acts by the counit. -/
theorem trivial_rho_eq {a : RestrictedUq G.latticeDatum ℂ q} (ha : a ∈ G.smallSubalgebra q)
    (c : ℂ) : (LusztigRep.trivial G ℂ q).ρ a c = Coalgebra.counit (R := ℂ) a • c := by
  refine ((LusztigRep.mem_smallInvariants (LusztigRep.trivial G ℂ q)).2
    ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩ : c ∈ (LusztigRep.trivial G ℂ q).smallInvariants) a ha
  · change RestrictedUq.trivialRep G.latticeDatum ℂ q _ c = 0
    rw [RestrictedUq.trivialRep_E, if_neg one_ne_zero]
    rfl
  · change RestrictedUq.trivialRep G.latticeDatum ℂ q _ c = 0
    rw [RestrictedUq.trivialRep_F, if_neg one_ne_zero]
    rfl
  · change RestrictedUq.trivialRep G.latticeDatum ℂ q _ c = c
    rw [RestrictedUq.trivialRep_K]
    rfl

/-- The small quantum group fixes the coevaluation of an object of finite rank. -/
theorem tensorRep_coevaluation (P : FreeLusztigRep G ℂ q)
    {a : RestrictedUq G.latticeDatum ℂ q} (ha : a ∈ G.smallSubalgebra q) :
    Hopf.tensorRep P.obj.ρ P.obj.dual.ρ a (Module.projectiveCoevaluation ℂ P.obj.V 1) =
      Coalgebra.counit (R := ℂ) a • Module.projectiveCoevaluation ℂ P.obj.V 1 := by
  have h := LinearMap.congr_fun
    ((LusztigRep.coevaluation P.obj).2.1 a) (1 : ℂ)
  change Module.projectiveCoevaluation ℂ P.obj.V ((LusztigRep.trivial G ℂ q).ρ a (1 : ℂ)) =
    RestrictedUq.tensorRep G.isFiniteType P.obj.ρ P.obj.dual.ρ a
      (Module.projectiveCoevaluation ℂ P.obj.V 1) at h
  rw [restrictedTensorRep_eq, trivial_rho_eq ha, map_smul] at h
  exact h.symm

/-- Contracting the tensor of a map `f : P → V` against `p` gives `f p`. -/
theorem rid_contract_map {P V : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup V]
    [Module ℂ V] (f : P →ₗ[ℂ] V) (s : P ⊗[ℂ] Module.Dual ℂ P) (p : P) :
    TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id (contractLeft ℂ P)
        (TensorProduct.assoc ℂ V (Module.Dual ℂ P) P
          (TensorProduct.map f LinearMap.id s ⊗ₜ[ℂ] p))) =
      f (dualTensorHom ℂ P P (TensorProduct.comm ℂ P (Module.Dual ℂ P) s) p) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ => simp
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hs, ht]

/-- The maps `P → V` that commute with the small quantum group are the values, at the vectors of a
classical representation, of one morphism from its pull-back times `P`. -/
theorem exists_evaluation (hq : G.IsFrobeniusOrder q) (P V : FreeLusztigRep G ℂ q) :
    ∃ (F : ClassicalRep G ℂ) (_ : Module.Finite ℂ F.V)
      (m : ModuliGenerators.tensorObj (IsFrobeniusMap.pullFree hq F) P ⟶ V),
      ∀ f : P.obj.V →ₗ[ℂ] V.obj.V, (∀ a ∈ G.smallSubalgebra q, f ∘ₗ P.obj.ρ a = V.obj.ρ a ∘ₗ f) →
        ∃ u : F.V, ∀ p, m.hom.1 (u ⊗ₜ[ℂ] p) = f p := by
  let U : FreeLusztigRep G ℂ q :=
    ModuliGenerators.tensorObj V ⟨P.obj.dual, Module.dual_finite, Module.dual_free⟩
  let U' : LocallyFiniteLusztigRep G ℂ q := ⟨U.obj, isLocallyFiniteDim_free U⟩
  have : Module.Finite ℂ U.obj.V := U.property.1
  have hF : Module.Finite ℂ (ReductiveDatum.frobeniusPushforwardRep hq U').V :=
    Module.Finite.of_injective U.obj.smallInvariants.subtype Subtype.val_injective
  let W := IsFrobeniusMap.pullFree hq (ReductiveDatum.frobeniusPushforwardRep hq U')
  let ι : W.obj ⟶ V.obj ⊗ P.obj.dual := ⟨_, ReductiveDatum.subtype_mem_hom hq U'⟩
  refine ⟨_, hF, ObjectProperty.homMk ((ι ▷ P.obj) ≫ (α_ V.obj P.obj.dual P.obj).hom ≫
    (V.obj ◁ LusztigRep.evaluation P.obj) ≫ (ρ_ V.obj).hom), fun f hf => ?_⟩
  have ht : TensorProduct.map f LinearMap.id (Module.projectiveCoevaluation ℂ P.obj.V 1) ∈
      U.obj.smallInvariants := fun a ha => by
    change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ P.obj.dual.ρ a _ = _
    rw [restrictedTensorRep_eq]
    exact ((tensorRep_map_apply (RestrictedUq.isHopfSubalgebra_firstPowers G.latticeDatum ℂ q)
      P.obj.ρ V.obj.ρ P.obj.dual.ρ f hf ha _).symm.trans
        (congrArg _ (tensorRep_coevaluation P ha))).trans (map_smul _ _ _)
  refine ⟨⟨_, ht⟩, fun p => ?_⟩
  change TensorProduct.rid ℂ V.obj.V (TensorProduct.map LinearMap.id (contractLeft ℂ P.obj.V)
      (TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ P.obj.V) P.obj.V
        (TensorProduct.map f LinearMap.id
          (Module.projectiveCoevaluation ℂ P.obj.V 1) ⊗ₜ[ℂ] p))) = f p
  rw [rid_contract_map, Module.projectiveCoevaluation_apply_one,
    Module.dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply]

/-- The maps `P → V` that commute with the small quantum group are those that a morphism
`Fr^* F ⊗ P → V` gives at the vectors of a classical representation `F`. -/
theorem exists_hom_of_commute (hq : G.IsFrobeniusOrder q) (P V : FreeLusztigRep G ℂ q) :
    ∃ (F : ClassicalRep G ℂ) (_ : Module.Finite ℂ F.V)
      (m : ModuliGenerators.tensorObj (IsFrobeniusMap.pullFree hq F) P ⟶ V),
      ∀ f : P.obj.V →ₗ[ℂ] V.obj.V,
        (∀ a ∈ G.smallSubalgebra q, f ∘ₗ P.obj.ρ a = V.obj.ρ a ∘ₗ f) →
          ∃ w : F.V, ∀ p, m.hom.1 (w ⊗ₜ[ℂ] p) = f p := by
  let Pd : FreeLusztigRep G ℂ q := ⟨P.obj.dual, Module.dual_finite, Module.dual_free⟩
  let U : FreeLusztigRep G ℂ q := ModuliGenerators.tensorObj V Pd
  let U' : LocallyFiniteLusztigRep G ℂ q := ⟨U.obj, isLocallyFiniteDim_free U⟩
  let F : ClassicalRep G ℂ := ReductiveDatum.frobeniusPushforwardRep hq U'
  have : Module.Finite ℂ U.obj.V := U.property.1
  have hF : Module.Finite ℂ F.V :=
    Module.Finite.of_injective U.obj.smallInvariants.subtype Subtype.val_injective
  let W : FreeLusztigRep G ℂ q := IsFrobeniusMap.pullFree hq F
  let ι : W.obj ⟶ V.obj ⊗ P.obj.dual := ⟨_, ReductiveDatum.subtype_mem_hom hq U'⟩
  let m₀ : W.obj ⊗ P.obj ⟶ V.obj :=
    (ι ▷ P.obj) ≫ (α_ V.obj P.obj.dual P.obj).hom ≫ (V.obj ◁ LusztigRep.evaluation P.obj) ≫
      (ρ_ V.obj).hom
  refine ⟨F, hF, ObjectProperty.homMk m₀, fun f hf => ?_⟩
  have ht : TensorProduct.map f LinearMap.id (Module.projectiveCoevaluation ℂ P.obj.V 1) ∈
      U.obj.smallInvariants := fun a ha => by
    have hK : HopfAlgebra.IsHopfSubalgebra (G.smallSubalgebra q) :=
      RestrictedUq.isHopfSubalgebra_firstPowers G.latticeDatum ℂ q
    change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ P.obj.dual.ρ a _ = _
    rw [restrictedTensorRep_eq]
    exact ((tensorRep_map_apply hK P.obj.ρ V.obj.ρ P.obj.dual.ρ f hf ha _).symm.trans
      (congrArg _ (tensorRep_coevaluation P ha))).trans (map_smul _ _ _)
  refine ⟨(⟨_, ht⟩ : U.obj.smallInvariants), fun p => ?_⟩
  change TensorProduct.rid ℂ V.obj.V (TensorProduct.map LinearMap.id (contractLeft ℂ P.obj.V)
      (TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ P.obj.V) P.obj.V
        (TensorProduct.map f LinearMap.id
          (Module.projectiveCoevaluation ℂ P.obj.V 1) ⊗ₜ[ℂ] p))) = f p
  rw [rid_contract_map, Module.projectiveCoevaluation_apply_one,
    Module.dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply]

/-- An object of finite rank that sees the whole of the action of the small quantum group
generates every representation of the small quantum group that factors through it. -/
theorem exists_sum_apply_eq_of_faithful {P : FreeLusztigRep G ℂ q}
    (hP : ∀ V : FreeLusztigRep G ℂ q, ∀ a ∈ G.smallSubalgebra q, P.obj.ρ a = 0 → V.obj.ρ a = 0)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : G.smallSubalgebra q →ₐ[ℂ] Module.End ℂ W)
    (hσ : ∀ a : G.smallSubalgebra q, P.obj.ρ a = 0 → σ a = 0) (v : W) :
    ∃ (n : ℕ) (f : Fin n → P.obj.V →ₗ[ℂ] W) (p : Fin n → P.obj.V),
      (∀ i, ∀ a : G.smallSubalgebra q, f i ∘ₗ P.obj.ρ a = σ a ∘ₗ f i) ∧ ∑ i, f i (p i) = v := by
  let Pd : FreeLusztigRep G ℂ q := ⟨P.obj.dual, Module.dual_finite, Module.dual_free⟩
  have : Module.Finite ℂ P.obj.V := P.property.1
  refine exists_sum_apply_eq_of_isHopfSubalgebra
    (RestrictedUq.isHopfSubalgebra_firstPowers G.latticeDatum ℂ q) P.obj.ρ (fun a ha hx => ?_)
    (fun a ha hx => ?_) (fun a ha hx => ?_) σ hσ v
  · have h := LinearMap.congr_fun (hP ⟨LusztigRep.trivial G ℂ q,
      inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩ a ha hx) (1 : ℂ)
    rw [trivial_rho_eq ha] at h
    exact (mul_one _).symm.trans h
  · have h := hP (ModuliGenerators.tensorObj P P) a ha hx
    change RestrictedUq.tensorRep G.isFiniteType P.obj.ρ P.obj.ρ a = 0 at h
    rwa [restrictedTensorRep_eq] at h
  · have h := hP Pd a ha hx
    change RestrictedUq.contragredient P.obj.ρ a = 0 at h
    rwa [RestrictedUq.contragredient_eq_dualRep] at h

/-- **The cover**: for one fixed object `P` of finite rank every object of finite rank is the
image of a morphism from `W ⊗ P`, for some `W` fixed by the small quantum group. -/
theorem exists_transparent_cover (hq : G.IsFrobeniusOrder q) :
    ∃ P : FreeLusztigRep G ℂ q, ∀ V : FreeLusztigRep G ℂ q,
      ∃ W : FreeLusztigRep G ℂ q, W.obj.smallInvariants = ⊤ ∧
        ∃ m : ModuliGenerators.tensorObj W P ⟶ V, Function.Surjective m.hom.1 := by
  obtain ⟨P, hP⟩ := exists_faithful_object hq
  refine ⟨P, fun V => ?_⟩
  obtain ⟨F, _, m, hm⟩ := exists_hom_of_commute hq P V
  refine ⟨_, IsFrobeniusMap.smallInvariants_pullFree hq F, m, fun v => ?_⟩
  obtain ⟨n, f, p, hf, hsum⟩ := exists_sum_apply_eq_of_faithful hP
    (V.obj.ρ.comp (G.smallSubalgebra q).val) (fun a hx => hP V a a.2 hx) v
  choose w hw using fun j => hm (f j) fun a ha => hf j ⟨a, ha⟩
  exact ⟨∑ j, w j ⊗ₜ[ℂ] p j, (map_sum (m.hom.1) _ Finset.univ).trans
    ((Finset.sum_congr rfl fun j _ => hw j (p j)).trans hsum)⟩

end ChainFactorization.SmallImage

end
