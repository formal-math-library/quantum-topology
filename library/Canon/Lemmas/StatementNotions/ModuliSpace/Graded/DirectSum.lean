/-
Vector bundles on a curve with the lattices of a sum.
-/
import Canon.Lemmas.FurtherNotions.Semistable.Subbundle

/-!
# Sums of vector bundles and their lattices

A vector bundle on a curve is the sum of the ends of an exact sequence if its lattices are those of
a subbundle and the quotient.

## Main result

* `StatementNotions.nonempty_iso_biprod_of_shortExact`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicSet CurveField FurtherNotions.Semistable
open ClassicalLanglands.CurveBridge

/-- The quotients of isomorphic bundles. -/
theorem CurveField.quotientEquiv_mem_iff {k K V V' : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [AddCommGroup V'] [Module k V']
    [Module K V'] [IsScalarTower k K V'] {L : Place k K → Submodule k V}
    {L' : Place k K → Submodule k V'} {e : V ≃ₗ[K] V'} (he : ∀ x v, e v ∈ L' x ↔ v ∈ L x)
    (W : Submodule K V) {x : Place k K} {v : V ⧸ W} :
    Submodule.Quotient.equiv W _ e rfl v ∈ quotient L' (W.map e.toLinearMap) x ↔
      v ∈ quotient L W x := by
  obtain ⟨v, rfl⟩ := W.mkQ_surjective v
  constructor
  · rintro ⟨w, hw, hwv⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    refine ⟨w, (he x w).1 hw, (Submodule.Quotient.equiv W _ e rfl).injective hwv⟩
  · rintro ⟨w, hw, hwv⟩
    exact ⟨e w, (he x w).2 hw, congrArg (Submodule.Quotient.equiv W _ e rfl) hwv⟩

namespace StatementNotions

/-- Sums of maps on generic fibres. -/
theorem fibreMap_add {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {M N : X.Modules}
    (g h : M ⟶ N) : fibreMap (g + h) = fibreMap g + fibreMap h :=
  LinearMap.ext fun v ↦ fibreMap_eq (g + h)
    (g := (fibreMap g + fibreMap h : GenericFibre M →ₗ[X.functionField] _).toAddMonoidHom)
    (fun U _ s ↦ (congrArg₂ (· + ·) (fibreMap_toFibre g U s) (fibreMap_toFibre h U s)).trans
      (map_add (toFibre N U) (g.app U s) (h.app U s)).symm) v

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- A vector bundle with the lattices of two bundles is their sum. -/
theorem nonempty_iso_biprod {M M₁ M₂ : X.Modules} (hM : HasFrames M) (h₁ : HasFrames M₁)
    (h₂ : HasFrames M₂)
    (B : GenericFibre M ≃ₗ[X.functionField] GenericFibre M₁ × GenericFibre M₂) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := fibreModule f M₁
    letI := fibreModule f M₂
    (∀ P v, v ∈ lattice f M P ↔ (B v).1 ∈ lattice f M₁ P ∧ (B v).2 ∈ lattice f M₂ P) →
      Nonempty (M ≅ M₁ ⊞ M₂) := by
  intro hB
  obtain ⟨p₁, hp₁⟩ := exists_hom_of_stalks h₁ (LinearMap.fst X.functionField _ _ ∘ₗ B.toLinearMap)
    ((forall_mem_stalkSubgroup f).2 fun P v hv ↦ ((hB P v).1 hv).1)
  obtain ⟨p₂, hp₂⟩ := exists_hom_of_stalks h₂ (LinearMap.snd X.functionField _ _ ∘ₗ B.toLinearMap)
    ((forall_mem_stalkSubgroup f).2 fun P v hv ↦ ((hB P v).1 hv).2)
  obtain ⟨i₁, hi₁⟩ := exists_hom_of_stalks hM
    (B.symm.toLinearMap ∘ₗ LinearMap.inl X.functionField _ _)
    ((forall_mem_stalkSubgroup f).2 fun P v hv ↦ (hB P _).2 (by simpa using hv))
  obtain ⟨i₂, hi₂⟩ := exists_hom_of_stalks hM
    (B.symm.toLinearMap ∘ₗ LinearMap.inr X.functionField _ _)
    ((forall_mem_stalkSubgroup f).2 fun P v hv ↦ (hB P _).2 (by simpa using hv))
  refine ⟨⟨biprod.lift p₁ p₂, biprod.desc i₁ i₂, ?_, ?_⟩⟩
  · rw [biprod.lift_desc]
    refine hom_ext_fibreMap hM ?_
    rw [fibreMap_add, fibreMap_comp, fibreMap_comp, fibreMap_id, hp₁, hp₂, hi₁, hi₂]
    ext v
    simp [← map_add]
  · have h₁₁ : i₁ ≫ p₁ = 𝟙 M₁ := hom_ext_fibreMap h₁ (by
      rw [fibreMap_comp, hi₁, hp₁, fibreMap_id]; ext v; simp)
    have h₁₂ : i₁ ≫ p₂ = 0 := hom_ext_fibreMap h₂ (by
      rw [fibreMap_comp, hi₁, hp₂, fibreMap_zero]; ext v; simp)
    have h₂₁ : i₂ ≫ p₁ = 0 := hom_ext_fibreMap h₁ (by
      rw [fibreMap_comp, hi₂, hp₁, fibreMap_zero]; ext v; simp)
    have h₂₂ : i₂ ≫ p₂ = 𝟙 M₂ := hom_ext_fibreMap h₂ (by
      rw [fibreMap_comp, hi₂, hp₂, fibreMap_id]; ext v; simp)
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
      simp [h₁₁, h₁₂, h₂₁, h₂₂]

/-- **A vector bundle with the lattices of a subbundle and the quotient** is the sum of these
bundles. -/
theorem nonempty_iso_biprod_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : HasFrames S.X₁) (h₂ : HasFrames S.X₂) (h₃ : HasFrames S.X₃) {M : X.Modules}
    (hM : HasFrames M) {V : Type*} [AddCommGroup V] [Module X.functionField V]
    (A : GenericFibre S.X₂ ≃ₗ[X.functionField] V) {W : Submodule X.functionField V}
    (hW : (LinearMap.ker (fibreMap S.g)).map A.toLinearMap = W)
    (B : GenericFibre M ≃ₗ[X.functionField] W × (V ⧸ W)) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := fibreModule f S.X₂
    ∀ [Module k V] [IsScalarTower k X.functionField V]
      {L : Place k X.functionField → Submodule k V} (_ : ∀ P v, A v ∈ L P ↔ v ∈ lattice f S.X₂ P)
      (_ : ∀ P v, v ∈ lattice f M P ↔ (B v).1 ∈ restrict L W P ∧ (B v).2 ∈ quotient L W P),
      Nonempty (M ≅ S.X₁ ⊞ S.X₃) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := fibreModule f S.X₁
  let _ := fibreModule f S.X₂
  let _ := fibreModule f S.X₃
  have := fibreModule_isScalarTower f S.X₂
  intro _ _ L hA hB
  subst hW
  have := hS.mono_f
  have := hS.epi_g
  let W := LinearMap.ker (fibreMap S.g)
  have hi := fibreMap_injective_of_hasFrames h₂ S.f
  let e₁ := (LinearEquiv.ofInjective _ hi ≪≫ₗ .ofEq _ _ (range_fibreMap hS h₃)) ≪≫ₗ A.submoduleMap W
  have he₁ (P) (v : GenericFibre S.X₁) :
      e₁ v ∈ restrict L (W.map A.toLinearMap) P ↔ v ∈ lattice f S.X₁ P :=
    (hA P (fibreMap S.f v)).trans (ofInjective_mem_restrict_iff f hi
      (fun x v ↦ fibreMap_mem_stalkSubgroup_iff hS h₂ h₃) P v)
  let e₃ := (Submodule.Quotient.equiv W _ A rfl).symm ≪≫ₗ
    (fibreMap S.g).quotKerEquivOfSurjective (fibreMap_surjective S.g)
  have he₃ (P) (v) : e₃ v ∈ lattice f S.X₃ P ↔ v ∈ quotient L (W.map A.toLinearMap) P := by
    obtain ⟨v, rfl⟩ := (Submodule.Quotient.equiv W _ A rfl).surjective v
    rw [quotientEquiv_mem_iff hA, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact quotKerEquiv_mem_lattice_iff f S.g P v
  refine nonempty_iso_biprod f hM h₁ h₃ (B ≪≫ₗ e₁.symm.prodCongr e₃) fun P v ↦ (hB P v).trans ?_
  refine and_congr ?_ (he₃ P _).symm
  rw [← he₁]
  simp

end StatementNotions
