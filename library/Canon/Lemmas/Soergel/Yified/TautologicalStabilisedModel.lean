import Canon.Lemmas.Soergel.Yified.CochainMap
import Canon.Lemmas.Soergel.Yified.StabilisedClass
import Canon.Lemmas.Soergel.Yified.TautologicalConjugation

/-!
# Removing a strand from a model compatibly with the tautological operators

A twisted action on a model of a stabilised word whose cycle class is carried by a map of
Hochschild cohomology to that of the old word has, after the variables `y` are identified, y-ified
homology isomorphic to that of the old word, compatibly with the variables and the tautological
operators.

## Main results

* `Soergel.TwistedAction.exists_tautologicalEquiv_of_model`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

/-- The image under a surjection of two commuting operators commutes. -/
theorem commute_of_intertwine {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {F : V →ₗ[R] W} (hF : Function.Surjective F)
    {D P : Module.End R V} {E Q : Module.End R W} (hD : E ∘ₗ F = F ∘ₗ D) (hP : Q ∘ₗ F = F ∘ₗ P)
    (h : Commute D P) : Commute E Q := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := hF w
  simp only [Module.End.mul_apply]
  have hP' := fun u => LinearMap.congr_fun hP u
  have hD' := fun u => LinearMap.congr_fun hD u
  simp only [LinearMap.comp_apply] at hP' hD'
  rw [hP', hD', hD', hP']
  exact congrArg F (LinearMap.congr_fun h.eq v)

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {m : ℕ} {M : BimoduleComplex k (m + 1)}
  {τ : Equiv.Perm (Fin (m + 1))} {Z : BimoduleComplex k (m + 1 + 1)}
  {σ : Equiv.Perm (Fin (m + 1 + 1))}

/-- An isomorphism induced by a map `A` of Hochschild cohomology, from the homology of the
componentwise homotopies of a model to the y-ified homology, gives one that is compatible with
the tautological operators when `A` carries the class of the model to that of the old word. -/
theorem exists_tautologicalEquiv_of_model (T : TwistedAction M τ) (T' : TwistedAction Z σ)
    {r : Fin (m + 1)} (hτ : ∀ i, τ.SameCycle r i) (hσ : ∀ i, σ.SameCycle r.castSucc i)
    {ξ₀ : Fin (m + 1) → Z.biCentralizer} {β : Z.biCentralizer}
    (h0 : ∀ i, i ≠ Fin.last m → T'.ξ i.castSucc = (ξ₀ i).1)
    (ha : T'.ξ (Fin.last m).castSucc = β.1)
    (hb : T'.ξ (Fin.last (m + 1)) = -β.1 + (ξ₀ (Fin.last m)).1)
    (A : Z.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ) {Δa Δj Δb : ℤ}
    (e : OperatorHomology (Z.familyD (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) i) ξ₀)
      ≃ₗ[k] OperatorHomology T.yifiedD)
    (hp : ∀ a j b : ℤ, (yHomologyPiece (Z.familyD (fun i => Quotient.mk _ i) ξ₀) a j b).map
      e.toLinearMap = yHomologyPiece T.yifiedD (a + Δa) (j + Δj) (b + Δb))
    (hn : ∀ (P : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid τ)) k ⊗[k]
          Z.HochschildTotal Finset.univ))
        (P' : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid τ)) k ⊗[k]
          M.HochschildTotal Finset.univ)),
      LinearMap.lTensor _ A ∘ₗ P = P' ∘ₗ LinearMap.lTensor _ A →
      ∀ (h : Commute (Z.familyD (fun i => Quotient.mk _ i) ξ₀) P) (h' : Commute T.yifiedD P'),
        e.toLinearMap ∘ₗ OperatorHomology.act P h =
          OperatorHomology.act P' h' ∘ₗ e.toLinearMap)
    (hAx : A ∘ₗ hochschildX Z Finset.univ r.castSucc = hochschildX M Finset.univ r ∘ₗ A)
    (hAθ : A ∘ₗ Z.hochschildWedge Finset.univ r.castSucc = M.hochschildWedge Finset.univ r ∘ₗ A)
    (hAc : ∀ l, A ∘ₗ T'.hochschildClass Finset.univ r.castSucc l =
      T.hochschildClass Finset.univ r l ∘ₗ A) :
    ∃ e' : T'.YifiedHomology ≃ₗ[k] T.YifiedHomology,
      (∀ a j b : ℤ, (T'.homologyPiece a j b).map e'.toLinearMap =
        T.homologyPiece (a + Δa) (j + Δj) (b + Δb)) ∧
      e'.toLinearMap ∘ₗ T'.xAct r.castSucc = T.xAct r ∘ₗ e'.toLinearMap ∧
      e'.toLinearMap ∘ₗ T'.yAct (Quotient.mk _ r.castSucc) =
        T.yAct (Quotient.mk _ r) ∘ₗ e'.toLinearMap ∧
      e'.toLinearMap ∘ₗ T'.thetaAct r.castSucc = T.thetaAct r ∘ₗ e'.toLinearMap ∧
      ∀ l : ℕ, e'.toLinearMap ∘ₗ
          T'.tautologicalHomology (fun _ => r.castSucc) (mk_eq_of_forall_sameCycle hσ) l =
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hτ) l ∘ₗ e'.toLinearMap := by
  let qA := Quotient.mk (Equiv.Perm.SameCycle.setoid τ)
  let qB := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
  have hAs : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid τ)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun i i' => Quotient.sound ((hτ i).symm.trans (hτ i'))⟩
  have hBs : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun i i' => Quotient.sound ((hσ i).symm.trans (hσ i'))⟩
  let g := equivOfSubsingletonOfSubsingleton (fun _ => qA r)
    (fun _ : Quotient (Equiv.Perm.SameCycle.setoid τ) => qB r.castSucc)
  let V := Z.HochschildTotal Finset.univ
  let R := LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap
  let R' := LinearMap.rTensor V (MvPolynomial.rename (R := k) g.symm).toLinearMap
  let E := Z.familyD qA ξ₀
  have hR : E ∘ₗ R = R ∘ₗ T'.yifiedD := rename_comp_yifiedD_stabilised T' (c := qA r)
    (fun i => hAs.elim _ _) (fun q => hAs.elim _ _) h0 ha hb
  have hRR' : R ∘ₗ R' = LinearMap.id := TensorProduct.ext' fun p v => by
    simp [R, R', MvPolynomial.rename_rename]
  have hR'R : R' ∘ₗ R = LinearMap.id := TensorProduct.ext' fun p v => by
    simp [R, R', MvPolynomial.rename_rename]
  have hR' : T'.yifiedD ∘ₗ R' = R' ∘ₗ E := by
    conv_rhs => rw [← LinearMap.comp_id E, ← hRR', ← LinearMap.comp_assoc R' R E, hR,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc _ R R', hR'R, LinearMap.id_comp]
  have hsurj : Function.Surjective R := fun w => ⟨R' w, LinearMap.congr_fun hRR' w⟩
  let e₀ : OperatorHomology T'.yifiedD ≃ₗ[k] OperatorHomology E :=
    OperatorHomology.mapEquiv R R' hR hR' 0 0 (by rw [hR'R, sub_self]; simp) 0 0
      (by rw [hRR', sub_self]; simp)
  let e' : T'.YifiedHomology ≃ₗ[k] T.YifiedHomology := e₀.trans e
  have key : ∀ (P : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k] V))
      (Q : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid τ)) k ⊗[k] V))
      (P' : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid τ)) k ⊗[k]
        M.HochschildTotal Finset.univ)),
      R ∘ₗ P = Q ∘ₗ R → LinearMap.lTensor _ A ∘ₗ Q = P' ∘ₗ LinearMap.lTensor _ A →
      ∀ (h : Commute T'.yifiedD P) (h' : Commute T.yifiedD P'),
        (e₀.trans e).toLinearMap ∘ₗ OperatorHomology.act P h =
          OperatorHomology.act P' h' ∘ₗ (e₀.trans e).toLinearMap := fun P Q P' hPQ hQ h h' =>
    intertwine_trans k _ _
      (OperatorHomology.map_comp_act R hR h (commute_of_intertwine hsurj hR hPQ.symm h)
        hPQ.symm).symm
      (hn Q P' hQ _ h')
  refine ⟨e', fun a j b => ?_, ?_, ?_, ?_, fun l => ?_⟩
  · refine (Submodule.map_comp _ _ _).trans ((congrArg (Submodule.map e.toLinearMap)
      (le_antisymm ?_ fun z hz => ?_)).trans (hp a j b))
    · rintro _ ⟨z, hz, rfl⟩
      exact OperatorHomology.map_mem_map_mkQ hR (fun _ hv => rename_mem_extensionPiece g hv) hz
    · exact ⟨OperatorHomology.map R' hR' z, OperatorHomology.map_mem_map_mkQ hR'
        (fun _ hv => rename_mem_extensionPiece g.symm hv) hz, e₀.apply_symm_apply z⟩
  · exact key _ _ _ (rename_comp_scalarEnd g _) (lTensor_comp_scalarEnd hAx)
      (commute_scalarEnd_extensionDifferential (commute_X_hochschildD Z Finset.univ _)
        (fun j => (T'.isTwistedAction_hochschild Finset.univ (r := r.castSucc)
          (Finset.erase_subset _ _)).x_ξ _ j) _).symm
      (commute_scalarEnd_extensionDifferential (commute_X_hochschildD M Finset.univ _)
        (fun j => (T.isTwistedAction_hochschild Finset.univ (r := r)
          (Finset.erase_subset _ _)).x_ξ _ j) _).symm
  · exact key (coeffMulX V (qB r.castSucc)) (coeffMulX V (qA r))
      (coeffMulX (M.HochschildTotal Finset.univ) (qA r))
      ((rename_comp_coeffMulX g _).trans (by rw [show g (qB r.castSucc) = qA r from hAs.elim _ _]))
      (TensorProduct.ext' fun p v => by simp [coeffMulX, coeffEnd_tmul])
      (commute_coeffMulX_extensionDifferential _ _ _ _).symm
      (commute_coeffMulX_extensionDifferential _ _ _ _).symm
  · exact key _ _ _ (rename_comp_scalarEnd g _) (lTensor_comp_scalarEnd hAθ)
      (commute_scalarEnd_extensionDifferential
        (Z.commute_hochschildEnd_hochschildWedge Finset.univ _ _).symm
        (fun _ => (Z.commute_hochschildEnd_hochschildWedge Finset.univ _ _).symm) _).symm
      (commute_scalarEnd_extensionDifferential
        (M.commute_hochschildEnd_hochschildWedge Finset.univ _ _).symm
        (fun _ => (M.commute_hochschildEnd_hochschildWedge Finset.univ _ _).symm) _).symm
  · rw [T'.tautologicalHomology_eq_homologyEnd hσ l, T.tautologicalHomology_eq_homologyEnd hτ l]
    refine key _ _ _ ((rename_comp_class g _ _ _).trans ?_)
      (lTensor_comp_class (qA r) hAx (hAc l) l)
      (T'.commute_yifiedClass_yifiedD hσ l).symm (T.commute_yifiedClass_yifiedD hτ l).symm
    · rw [show g (qB r.castSucc) = qA r from hAs.elim _ _]

end TwistedAction

end Soergel
