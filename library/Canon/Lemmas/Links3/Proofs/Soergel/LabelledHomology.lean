import Canon.Lemmas.Soergel.Yified.Strict
import Canon.Soergel.YifiedHomology

/-!
# The y-ified homology and the homology for labelled strands

The proofs about y-ified homology label the strands of a braid and adjoin one variable for every
label; the official y-ified complex `Soergel.TwistedAction.YifiedComplex` has one variable for every
cycle of the permutation.  The official differential, homology, tridegrees and actions are those of
the labelling of the strands by the cycles.  If the labels are in bijection with the cycles, the two
complexes and the two homologies are isomorphic, compatibly with the tridegrees and with all the
actions.
-/

open TensorProduct

noncomputable section

namespace Published3.Links.YifiedHomology

open Soergel BimoduleComplex

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k]

section Relabel

variable {ι κ : Type} (g : ι ≃ κ) {V : Type} [AddCommGroup V] [Module k V]

variable (k V) in
/-- The isomorphism of extended modules that renames the variables. -/
def relabel : MvPolynomial ι k ⊗[k] V ≃ₗ[k] MvPolynomial κ k ⊗[k] V :=
  TensorProduct.congr (MvPolynomial.renameEquiv k g).toLinearEquiv (LinearEquiv.refl k V)

theorem relabel_tmul (p : MvPolynomial ι k) (v : V) :
    relabel k g V (p ⊗ₜ[k] v) = MvPolynomial.rename g p ⊗ₜ[k] v :=
  rfl

/-- Renaming commutes with the operators on the coefficients. -/
theorem relabel_comp_scalarEnd (f : Module.End k V) :
    (relabel k g V).toLinearMap ∘ₗ scalarEnd ι f = scalarEnd κ f ∘ₗ (relabel k g V).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- Renaming turns the multiplication by a variable into that by the renamed variable. -/
theorem relabel_comp_coeffMulX (c : ι) :
    (relabel k g V).toLinearMap ∘ₗ coeffMulX V c =
      coeffMulX V (g c) ∘ₗ (relabel k g V).toLinearMap :=
  TensorProduct.ext' fun p v => by
    change MvPolynomial.rename g (MvPolynomial.X c * p) ⊗ₜ[k] v =
      (MvPolynomial.X (g c) * MvPolynomial.rename g p) ⊗ₜ[k] v
    rw [map_mul, MvPolynomial.rename_X]

/-- Renaming turns the differential of a labelling into that of the renamed labelling. -/
theorem relabel_comp_extensionDifferential {ν : Type} [Fintype ν] (c : ν → ι)
    (d : Module.End k V) (ξ : ν → Module.End k V) :
    (relabel k g V).toLinearMap ∘ₗ extensionDifferential c d ξ =
      extensionDifferential (fun i => g (c i)) d ξ ∘ₗ (relabel k g V).toLinearMap := by
  refine LinearMap.ext fun t => ?_
  have h (f : Module.End k V) (t) := LinearMap.congr_fun (relabel_comp_scalarEnd g f) t
  have h' (a : ι) (t) := LinearMap.congr_fun (relabel_comp_coeffMulX (k := k) (V := V) g a) t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h h'
  simp only [extensionDifferential, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearEquiv.coe_coe, map_add, map_sum, Module.End.mul_apply, h, h']

/-- Renaming preserves the degrees. -/
theorem relabel_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    relabel k g V t ∈ extensionPiece P a b := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [relabel_tmul, MvPolynomial.rename_monomial]
    refine monomial_tmul_mem_extensionPiece _ ?_
    rwa [Finsupp.degree_mapDomain]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Renaming maps the classes of a tridegree to classes of this tridegree. -/
theorem map_relabel_yHomologyPiece_le {n : ℕ} {M : BimoduleComplex k n} {S : Finset (Fin n)}
    {D : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal S)}
    {E : Module.End k (MvPolynomial κ k ⊗[k] M.HochschildTotal S)}
    (h : E ∘ₗ (relabel k g (M.HochschildTotal S)).toLinearMap =
      (relabel k g (M.HochschildTotal S)).toLinearMap ∘ₗ D) (a j b : ℤ) :
    (yHomologyPiece D a j b).map (OperatorHomology.map _ h) ≤ yHomologyPiece E a j b := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨⟨(relabel k g (M.HochschildTotal S)).toLinearMap v.1, ?_⟩, ?_, rfl⟩
  · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.comp_apply,
      LinearMap.mem_ker.mp v.2, map_zero]
  · change relabel k g (M.HochschildTotal S) v.1 ∈
      extensionPiece (fun a b => M.hochschildPiece S a j b) a b
    exact relabel_mem_extensionPiece g hv

end Relabel

variable {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)

/-- The labelling of the strands by the cycles of the permutation. -/
abbrev cycleLabel (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) :=
  Quotient.mk _ i

/-- **The differential.** The official differential of the y-ified Hochschild complex is the one for
the labelling of the strands by the cycles of the permutation. -/
theorem yifiedDifferential_eq_labelledD :
    T.yifiedDifferential = T.labelledD (cycleLabel σ) :=
  rfl

/-- **The tridegrees.** The parts of the official y-ified homology are those of the homology for the
labelling of the strands by the cycles of the permutation. -/
theorem homologyPiece_eq_labelledPiece (a j b : ℤ) :
    T.homologyPiece a j b = T.labelledPiece (cycleLabel σ) a j b :=
  rfl

/-- The official actions of the variables `y`, `x` and `θ` are those for the labelling of the
strands by the cycles. -/
theorem actions_eq_labelled :
    (∀ c, T.yAct c = T.labelledY (cycleLabel σ) c) ∧
      ∀ i, T.xAct i = T.labelledX (cycleLabel σ) i ∧
        T.thetaAct i = T.labelledTheta (cycleLabel σ) i :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **Other labels.** If the labels are in bijection with the cycles of the permutation, renaming
the variables is an isomorphism of the official y-ified complex with the complex for the labelling:
it carries the official differential to the one of the labelling. -/
theorem relabel_comp_yifiedDifferential {ι : Type}
    (g : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ ι) :
    (relabel k g (M.HochschildTotal Finset.univ)).toLinearMap ∘ₗ T.yifiedDifferential =
      T.labelledD (fun i => g (cycleLabel σ i)) ∘ₗ
        (relabel k g (M.HochschildTotal Finset.univ)).toLinearMap :=
  relabel_comp_extensionDifferential g _ _ _

/-- **Other labels, homology.** If the labels are in bijection with the cycles of the permutation,
the official y-ified homology is isomorphic to the homology for the labelling, compatibly with the
tridegrees and with the actions of all the variables. -/
theorem exists_yifiedHomology_equiv_labelled {ι : Type}
    (g : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ ι) (lab : Fin n → ι)
    (hlab : ∀ i, lab i = g (cycleLabel σ i)) :
    ∃ e : T.YifiedHomology ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap = T.labelledPiece lab a j b) ∧
      (∀ c, e.toLinearMap ∘ₗ T.yAct c = T.labelledY lab (g c) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.xAct i = T.labelledX lab i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.thetaAct i = T.labelledTheta lab i ∘ₗ e.toLinearMap := by
  obtain rfl : lab = fun i => g (cycleLabel σ i) := funext hlab
  set V := M.HochschildTotal Finset.univ
  let F : MvPolynomial _ k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] V := (relabel k g V).toLinearMap
  let F' : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial _ k ⊗[k] V :=
    (relabel k g V).symm.toLinearMap
  have hFF' : F ∘ₗ F' = LinearMap.id := LinearMap.ext (relabel k g V).apply_symm_apply
  have hF'F : F' ∘ₗ F = LinearMap.id := LinearMap.ext (relabel k g V).symm_apply_apply
  have h : T.labelledD (fun i => g (cycleLabel σ i)) ∘ₗ F = F ∘ₗ T.labelledD (cycleLabel σ) :=
    (relabel_comp_yifiedDifferential T g).symm
  have h' : T.labelledD (cycleLabel σ) ∘ₗ F' = F' ∘ₗ T.labelledD (fun i => g (cycleLabel σ i)) := by
    calc _ = (F' ∘ₗ F) ∘ₗ T.labelledD (cycleLabel σ) ∘ₗ F' := by rw [hF'F, LinearMap.id_comp]
      _ = F' ∘ₗ (F ∘ₗ T.labelledD (cycleLabel σ)) ∘ₗ F' := rfl
      _ = F' ∘ₗ T.labelledD (fun i => g (cycleLabel σ i)) ∘ₗ F ∘ₗ F' := by rw [← h]; rfl
      _ = _ := by rw [hFF', LinearMap.comp_id]
  let e : T.LabelledHomology (cycleLabel σ) ≃ₗ[k]
      T.LabelledHomology (fun i => g (cycleLabel σ i)) :=
    OperatorHomology.mapEquiv F F' h h' 0 0 (by simp [hF'F]) 0 0 (by simp [hFF'])
  refine ⟨e, fun a j b => le_antisymm (map_relabel_yHomologyPiece_le g h a j b) fun z hz =>
    ⟨OperatorHomology.map F' h' z, map_relabel_yHomologyPiece_le g.symm h' a j b ⟨z, hz, rfl⟩,
      e.apply_symm_apply z⟩, fun c => ?_, fun i => ⟨?_, ?_⟩⟩
  · exact (OperatorHomology.map_comp_act F h
      (commute_coeffMulX_extensionDifferential c _ _ _).symm
      (commute_coeffMulX_extensionDifferential (g c) _ _ _).symm
      (relabel_comp_coeffMulX g c).symm).symm
  · exact (OperatorHomology.map_comp_act F h (T.commute_labelledD_x _ i)
      (T.commute_labelledD_x _ i) (relabel_comp_scalarEnd g _).symm).symm
  · exact (OperatorHomology.map_comp_act F h (T.commute_labelledD_wedge _ i)
      (T.commute_labelledD_wedge _ i) (relabel_comp_scalarEnd g _).symm).symm

end Published3.Links.YifiedHomology
