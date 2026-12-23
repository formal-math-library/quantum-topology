import Canon.Lemmas.Links3.Proofs.Soergel.LabelledHomology
import Canon.Lemmas.Links3.Soergel.LinkCorrection
import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness
import Canon.Lemmas.Soergel.Yified.Lefschetz.RenameVariables
import Canon.Lemmas.Soergel.Yified.LinkDegree
import Canon.Published3.Soergel.Lefschetz

/-!
# The second tautological operator and the Lefschetz property, twice

The proofs about the symmetry of link homology write the second tautological operator of a twisted
action with a class datum: a linear form in the variables `x` for every label of the strands and a
matrix that corrects the homotopy `u 2`. The operator is the official one with these coefficients.
On y-ified homology all class data give the same operator, the official
`Soergel.TwistedAction.tautologicalHomology`, over a field of characteristic zero.

The hard Lefschetz property of the proofs is the official one without its two conditions on the
degrees: the weights have one parity, and the operator has a fixed tridegree. The second condition
always holds for the tautological operator.

## Main results

* `Published3.Links.SecondTautological.classOperator_eq` and
  `Published3.Links.SecondTautological.labelledClass_eq`: the operators on complexes.
* `Published3.Links.SecondTautological.exists_equiv_labelledClassAct`: the operators on homology.
* `Published3.Links.SecondTautological.isLefschetz_iff` and
  `Published3.Links.SecondTautological.isLefschetzAction_iff`: the Lefschetz properties of an
  operator and of a twisted action.
-/

open TensorProduct

noncomputable section

namespace Published3.Links.SecondTautological

open _root_.Soergel BimoduleComplex YifiedHomology

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k]

section Operator

variable {κ ι V : Type} [Fintype κ] [Fintype ι] [AddCommGroup V] [Module k V]

/-- **The operator.** The second tautological operator of the proofs is the official one. -/
theorem classOperator_eq (x ξ : κ → Module.End k V) (u : Module.End k V) (G : ι → κ → k)
    (A : κ → κ → k) :
    classOperator x ξ u G A = Published3.Soergel.secondTautological x ξ u G A := by
  rw [classOperator, extensionClass, Published3.Soergel.secondTautological]
  simp only [Fintype.linearCombination_apply]
  rfl

/-- **The Lefschetz property of an operator.** The official property is that of the proofs together
with two conditions: the weights of the parts that are not zero have the parity of the centre, and
the operator has tridegree `(4, 0, -2)`. -/
theorem isLefschetz_iff {P : ℤ → ℤ → ℤ → Submodule k V} {γ : ℤ} {F : Module.End k V} :
    Published3.Soergel.IsLefschetz P γ F ↔ _root_.Soergel.IsLefschetz F P γ ∧
      (∀ a j b, P a j b ≠ ⊥ → Even (a + 2 * j - γ)) ∧
      ∀ a j b, ∀ v ∈ P a j b, F v ∈ P (a + 4) j (b - 2) :=
  ⟨fun h => ⟨fun a j b m => h.bijOn m a j b, h.even, h.mem⟩,
    fun h => ⟨h.2.1, h.2.2, fun m a j b => h.1 a j b m⟩⟩

end Operator

section Homology

variable {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {ι : Type} [Fintype ι]

/-- **The operator on the complex.** The second tautological operator on the y-ified Hochschild
complex for labelled strands is the official one. -/
theorem labelledClass_eq (T : TwistedAction M σ) (G : ι → Fin n → k) (A : Fin n → Fin n → k) :
    T.labelledClass G A = Published3.Soergel.secondTautological
      (TwistedAction.hochschildX M Finset.univ) (T.hochschildXi Finset.univ)
      (T.hochschildU Finset.univ 2) G A :=
  classOperator_eq _ _ _ _ _

end Homology

section Field

variable {k : Type} [Field k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  {ι : Type} (T : TwistedAction M σ) {R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n}
  (hR : ∀ c, Quotient.mk _ (R c) = c)

open scoped Classical in
/-- The official operator on the y-ified complex is that of a class datum. -/
theorem exists_linkClass_eq : ∃ G A, IsClassDatum σ (cycleLabel σ) G A ∧
    T.linkClass R hR 2 = T.labelledClass G A := by
  obtain ⟨p, hp⟩ := exists_cyclePosition (lab := cycleLabel σ) (fun _ _ => Quotient.eq) R
    fun _ => hR _
  refine ⟨_, _, isClassDatum_cycleOrder (fun i => Quotient.sound
    (σ.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i))) R (fun _ => hR _) hp, ?_⟩
  rw [TwistedAction.linkClass, linkCorrection_two _ _ hR hp]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ =>
    congrArg (fun f => coeffDeriv _ c * scalarEnd _ f) ?_) (congrArg (scalarEnd _)
      (congrArg (T.hochschildU Finset.univ 2 + ·) (Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_)))
  · simp [two_smul, two_mul]
  · have h : σ.SameCycle a b ↔ cycleLabel σ a = cycleLabel σ b :=
      ⟨fun h => Quotient.sound h, Quotient.exact⟩
    simp only [h, ite_smul, one_smul, zero_smul]

/-- Labels of the strands that tell the cycles of the permutation apart are in bijection with the
cycles. -/
def cycleEquiv {lab : Fin n → ι} (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ ι :=
  .ofBijective (Quotient.lift lab fun i j h => (hlab i j).2 h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun i j h => Quotient.sound ((hlab i j).1 h),
      fun c => let ⟨i, hi⟩ := hsur c; ⟨cycleLabel σ i, hi⟩⟩

variable [CharZero k] [Fintype ι] {lab : Fin n → ι} (hsur : Function.Surjective lab)
  (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j) {G : ι → Fin n → k} {A : Fin n → Fin n → k}
  (h : IsClassDatum σ lab G A)

include hsur hlab

/-- **The operator on the homology.** Let the labels of the strands tell the cycles of the
permutation apart. The official y-ified homology is then the homology for labelled strands,
compatibly with the tridegrees and with the second tautological operators, whatever class datum and
whatever strands on the cycles are chosen to write these. -/
theorem exists_equiv_labelledClassAct :
    ∃ e : T.YifiedHomology ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap = T.labelledPiece lab a j b) ∧
      e.toLinearMap ∘ₗ T.tautologicalHomology R hR 2 =
        T.labelledClassAct h ∘ₗ e.toLinearMap := by
  classical
  let g := cycleEquiv hsur hlab
  set V := M.HochschildTotal Finset.univ
  let F : MvPolynomial _ k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] V := (relabel k g V).toLinearMap
  let F' : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial _ k ⊗[k] V :=
    (relabel k g V).symm.toLinearMap
  have hF : T.labelledD lab ∘ₗ F = F ∘ₗ T.labelledD (cycleLabel σ) :=
    (relabel_comp_yifiedDifferential T g).symm
  have hF' : T.labelledD (cycleLabel σ) ∘ₗ F' = F' ∘ₗ T.labelledD lab :=
    LinearMap.ext fun t => (relabel k g V).injective <| by
      have := LinearMap.congr_fun hF (F' t)
      simpa [F, F'] using this.symm
  have hFF' : F ∘ₗ F' = LinearMap.id := LinearMap.ext (relabel k g V).apply_symm_apply
  have hF'F : F' ∘ₗ F = LinearMap.id := LinearMap.ext (relabel k g V).symm_apply_apply
  let e : T.LabelledHomology (cycleLabel σ) ≃ₗ[k] T.LabelledHomology lab :=
    OperatorHomology.mapEquiv F F' hF hF' 0 0 (by simp [hF'F]) 0 0 (by simp [hFF'])
  refine ⟨e, fun a j b => le_antisymm (map_relabel_yHomologyPiece_le g hF a j b) fun z hz =>
    ⟨OperatorHomology.map F' hF' z, map_relabel_yHomologyPiece_le g.symm hF' a j b ⟨z, hz, rfl⟩,
      e.apply_symm_apply z⟩, ?_⟩
  obtain ⟨G₀, A₀, h₀, hL⟩ := exists_linkClass_eq T hR
  have hG : IsClassDatum σ (cycleLabel σ) (G ∘ g) A := h
  have hT (i : Fin n) := T.isTwistedAction_hochschild Finset.univ (r := i) (Finset.erase_subset _ _)
  obtain ⟨H, hH⟩ := exists_classOperator_homotopy (lab := cycleLabel σ) Quotient.mk_surjective
    (fun _ _ => Quotient.eq) (fun i => (hT i).ξ_ξ i) (fun i => (hT i).d_ξ i)
    (T.hochschildU Finset.univ 2) hG h₀
  have hact : T.tautologicalHomology R hR 2 = T.labelledClassAct hG :=
    OperatorHomology.act_eq_of_homotopy (T.commute_linkClass_yifiedD R hR 2).symm
      (T.commute_labelledD_labelledClass hG) H H (by rw [hL]; exact hH)
  rw [hact]
  exact (OperatorHomology.map_comp_act F hF (T.commute_labelledD_labelledClass hG)
    (T.commute_labelledD_labelledClass h) (rename_comp_classOperator g _ _ _ G A).symm).symm

/-- The Lefschetz property of the official operator and of the one of a class datum. -/
theorem isLefschetz_labelledClassAct_iff (γ : ℤ) :
    _root_.Soergel.IsLefschetz (T.labelledClassAct h) (T.labelledPiece lab) γ ↔
      _root_.Soergel.IsLefschetz (T.tautologicalHomology R hR 2) T.homologyPiece γ := by
  obtain ⟨e, hp, he⟩ := exists_equiv_labelledClassAct T hR hsur hlab h
  refine ⟨fun H => H.congr e.symm (LinearMap.ext fun z => e.injective ?_) fun a j b => ?_,
    fun H => H.congr e he hp⟩
  · have := LinearMap.congr_fun he (e.symm z)
    simpa using this.symm
  · rw [← hp]
    ext z
    simp

omit hsur hlab [Fintype ι]

/-- **The Lefschetz property of a twisted action.** Over a field of characteristic zero the official
property is that of the proofs together with the condition that the weights of the parts of the
homology that are not zero have the parity of the centre. -/
theorem isLefschetzAction_iff : Published3.Soergel.IsLefschetzAction T ↔ T.IsLefschetz ∧
    ∀ a j b : ℤ, T.homologyPiece a j b ≠ ⊥ →
      Even (a + 2 * j - (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) - n)) := by
  classical
  have hcard {ι : Type} [Fintype ι] {lab : Fin n → ι} (hsur : Function.Surjective lab)
      (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j) :
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = Fintype.card ι :=
    (Nat.card_congr (cycleEquiv hsur hlab)).trans Nat.card_eq_fintype_card
  constructor
  · refine fun H => ⟨fun ι _ lab hsur hlab G A h => ?_, (H Quotient.out Quotient.out_eq).even⟩
    rw [isLefschetz_labelledClassAct_iff T Quotient.out_eq hsur hlab h, ← hcard hsur hlab]
    exact fun a j b m => (H Quotient.out Quotient.out_eq).bijOn m a j b
  · intro ⟨H, hev⟩ R hR
    obtain ⟨G, A, h, -⟩ := exists_linkClass_eq T hR
    have hs : Function.Surjective (cycleLabel σ) := Quotient.mk_surjective
    have hl (i j) : cycleLabel σ i = cycleLabel σ j ↔ σ.SameCycle i j := Quotient.eq
    refine ⟨hev, fun a j b v hv => T.tautologicalHomology_link_mem_homologyPiece R hR 2 hv,
      fun m a j b => ?_⟩
    have h₁ := H _ (cycleLabel σ) hs hl G A h
    rw [isLefschetz_labelledClassAct_iff T hR hs hl h, ← hcard hs hl] at h₁
    exact h₁ a j b m

end Field

end Published3.Links.SecondTautological
