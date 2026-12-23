import Canon.Lemmas.Soergel.Yified.Strict
import Canon.Soergel.YifiedHomology

/-!
# The structure of the y-ified homology

Hochschild cohomology, the y-ified Hochschild complex and its homology are the direct sums of
their tridegrees, the differential has tridegree `(0, 0, 1)`, and the variables `x`, `y` and `θ`
satisfy the relations of `k[x, y, θ]` with tridegrees `(2, 0, 0)`, `(-2, 0, 2)` and `(-2, 1, 0)`.

## Main results

* `Soergel.BimoduleComplex.isInternal_hochschildPiece`.
* `Soergel.TwistedAction.isInternal_labelledPiece`, `isInternal_homologyPiece`.
* `Soergel.TwistedAction.homology_relations`, `yifiedDifferential_mem`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Extension

variable {k : Type} [CommRing k] {ι : Type} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A map on the coefficients carries the pieces of the extensions into each other. -/
theorem lTensor_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → Submodule k W}
    {f : V →ₗ[k] W} {p q : ℤ} (hf : ∀ a b v, v ∈ P a b → f v ∈ Q (a + p) (b + q)) {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    LinearMap.lTensor (MvPolynomial ι k) f t ∈ extensionPiece Q (a + p) (b + q) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    refine monomial_tmul_mem_extensionPiece m ?_
    have h := hf _ _ v hv
    rwa [add_right_comm, add_sub_right_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end Extension

namespace BimoduleComplex

open TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- Hochschild cohomology is the direct sum of its tridegrees. -/
theorem isInternal_hochschildPiece :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.hochschildPiece S d.1 d.2.1 d.2.2 :=
  Internal.isInternal_operatorHomology _ (M.isInternal_koszulPiece S) (M.koszulOn S)
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)))
    fun _ _ hv => M.koszulOn_mem_koszulPiece S hv

/-- The differential on Hochschild cohomology has tridegree `(0, 0, 1)`. -/
theorem hochschildDifferential_mem_hochschildPiece {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    M.hochschildDifferential S z ∈ M.hochschildPiece S a j (b + 1) := by
  have h := hochschildHom_mem_hochschildPiece S (IsBimodHom.d M) hz
  rw [hochschildDifferential, ← hochschildHom_eq_hochschildEnd]
  simpa using h

/-- The action of a variable on Hochschild cohomology has tridegree `(2, 0, 0)`. -/
theorem hochschildX_mem_hochschildPiece (i : Fin n) {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    hochschildX M S i z ∈ M.hochschildPiece S (a + 2) j b := by
  have hx : IsBimodHom M M 2 0 (M.xl i) :=
    ⟨(mem_biHom_of_mem_biCentralizer (xl_mem_biCentralizer M i)).1,
      (mem_biHom_of_mem_biCentralizer (xl_mem_biCentralizer M i)).2,
      fun p q m hm => by rw [add_zero]; exact M.xl_mem i p q m hm⟩
  have h := hochschildHom_mem_hochschildPiece S hx hz
  rw [hochschildX, ← hochschildHom_eq_hochschildEnd]
  rwa [add_zero] at h

/-- An exterior generator acts on Hochschild cohomology with tridegree `(-2, 1, 0)`. -/
theorem hochschildWedge_mem_hochschildPiece (i : Fin n) {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    M.hochschildWedge S i z ∈ M.hochschildPiece S (a - 2) (j + 1) b := by
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨⟨_, (M.wedge_mem_stabilizer S i).1 v.1 v.2⟩, M.exteriorMul_mem_koszulPiece S i hv, rfl⟩

/-- The exterior generators anticommute on Hochschild cohomology. -/
theorem hochschildWedge_mul_hochschildWedge (i i' : Fin n) :
    M.hochschildWedge S i * M.hochschildWedge S i' =
      -(M.hochschildWedge S i' * M.hochschildWedge S i) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (LinearMap.congr_fun (M.wedge_mul_wedge S i i') v.1)))

/-- The square of an exterior generator vanishes on Hochschild cohomology. -/
theorem hochschildWedge_mul_self (i : Fin n) :
    M.hochschildWedge S i * M.hochschildWedge S i = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (LinearMap.congr_fun (M.wedge_mul_self S i) v.1)))

end BimoduleComplex

namespace OperatorHomology

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {D : Module.End R V}

/-- An operator that maps one submodule into another maps the classes of the cycles in the first
to those in the second. -/
theorem act_mem_map_mkQ {P : Module.End R V} (hP : Commute D P) {A B : Submodule R V}
    (h : ∀ v ∈ A, P v ∈ B) {z : OperatorHomology D}
    (hz : z ∈ (A.submoduleOf (LinearMap.ker D)).map
      ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ) :
    act P hP z ∈ (B.submoduleOf (LinearMap.ker D)).map
      ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ := by
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨_, h v.1 hv, (map_mk P hP.eq v).symm⟩

/-- Commuting operators act by commuting operators. -/
theorem commute_act {P Q : Module.End R V} (hP : Commute D P) (hQ : Commute D Q)
    (h : Commute P Q) : Commute (act P hP) (act Q hQ) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h.eq v.1)))

/-- Anticommuting operators act by anticommuting operators. -/
theorem act_mul_act_eq_neg {P Q : Module.End R V} (hP : Commute D P) (hQ : Commute D Q)
    (h : P * Q = -(Q * P)) : act P hP * act Q hQ = -(act Q hQ * act P hP) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    (congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h v.1))).trans
      (Submodule.Quotient.mk_neg _))

/-- An operator of square zero acts by an operator of square zero. -/
theorem act_mul_self_eq_zero {P : Module.End R V} (hP : Commute D P) (h : P * P = 0) :
    act P hP * act P hP = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    (congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h v.1))).trans
      (Submodule.Quotient.mk_zero _))

end OperatorHomology

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) (lab : Fin n → ι)

/-- The differential `HH(d) + ∑ i, y (lab i) HH(ξ i)` has tridegree `(0, 0, 1)`. -/
theorem labelledD_mem {a j b : ℤ} {z : MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ}
    (hz : z ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    T.labelledD lab z ∈
      extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a (b + 1) := by
  have hξ : ∀ i, IsBimodHom M M 2 (-1) (T.ξ i) := fun i =>
    ⟨(mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i)).1,
      (mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i)).2, T.hasBidegree_ξ i⟩
  rw [labelledD, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem ?_ (sum_mem fun i _ => ?_)
  · have h := scalarEnd_mem_extensionPiece
      (P := fun a b => M.hochschildPiece Finset.univ a j b) (p := 0) (q := 1)
      (fun p q v hv => by
        rw [add_zero]; exact M.hochschildDifferential_mem_hochschildPiece _ hv) hz
    rwa [add_zero] at h
  · have h := coeffMulX_mem_extensionPiece (lab i) (scalarEnd_mem_extensionPiece
      (P := fun a b => M.hochschildPiece Finset.univ a j b) (f := T.hochschildXi Finset.univ i)
      (fun p q v hv => by
        rw [hochschildXi, ← hochschildHom_eq_hochschildEnd]
        exact hochschildHom_mem_hochschildPiece _ (hξ i) hv) hz)
    rw [show a + 2 - 2 = a by ring, show b + -1 + 2 = b + 1 by ring] at h
    exact h

/-- The homology for labelled strands is the direct sum of its tridegrees. -/
theorem isInternal_labelledPiece :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => T.labelledPiece lab d.1 d.2.1 d.2.2 :=
  Internal.isInternal_operatorHomology _
    (isInternal_extensionPiece _ (M.isInternal_hochschildPiece Finset.univ)) (T.labelledD lab)
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
    fun _ _ hv => T.labelledD_mem lab hv

/-- The variables `x` raise the internal degree of the homology by two. -/
theorem labelledX_mem (i : Fin n) {a j b : ℤ} {z : T.LabelledHomology lab}
    (hz : z ∈ T.labelledPiece lab a j b) :
    T.labelledX lab i z ∈ T.labelledPiece lab (a + 2) j b := by
  refine OperatorHomology.act_mem_map_mkQ _ (fun v hv => ?_) hz
  have h := scalarEnd_mem_extensionPiece
    (P := fun a b => M.hochschildPiece Finset.univ a j b) (p := 2) (q := 0)
    (f := hochschildX M Finset.univ i)
    (fun p q w hw => by rw [add_zero]; exact M.hochschildX_mem_hochschildPiece _ i hw) hv
  rwa [add_zero] at h

/-- The variables `y` have tridegree `(-2, 0, 2)` on the homology. -/
theorem labelledY_mem (c : ι) {a j b : ℤ} {z : T.LabelledHomology lab}
    (hz : z ∈ T.labelledPiece lab a j b) :
    T.labelledY lab c z ∈ T.labelledPiece lab (a - 2) j (b + 2) :=
  OperatorHomology.act_mem_map_mkQ _ (fun _ hv => coeffMulX_mem_extensionPiece c hv) hz

/-- The variables `θ` have tridegree `(-2, 1, 0)` on the homology. -/
theorem labelledTheta_mem (i : Fin n) {a j b : ℤ} {z : T.LabelledHomology lab}
    (hz : z ∈ T.labelledPiece lab a j b) :
    T.labelledTheta lab i z ∈ T.labelledPiece lab (a - 2) (j + 1) b := by
  refine OperatorHomology.act_mem_map_mkQ _ (fun v hv => ?_) hz
  have h := lTensor_mem_extensionPiece (Q := fun a b => M.hochschildPiece Finset.univ a (j + 1) b)
    (p := -2) (q := 0) (f := M.hochschildWedge Finset.univ i)
    (fun p q w hw => by
      rw [add_zero, ← sub_eq_add_neg]
      exact M.hochschildWedge_mem_hochschildPiece _ i hw) hv
  rw [add_zero, ← sub_eq_add_neg] at h
  exact h

/-- The variables `x` commute with each other. -/
theorem commute_labelledX (i i' : Fin n) : Commute (T.labelledX lab i) (T.labelledX lab i') :=
  OperatorHomology.commute_act _ _ (((show Commute
    (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer)
    ⟨M.xl i', xl_mem_biCentralizer M i'⟩ from Subtype.ext (M.xl_comm i i')).map
      (M.hochschildEnd Finset.univ)).map (scalarEnd ι))

/-- The variables `x` and `y` commute. -/
theorem commute_labelledX_labelledY (i : Fin n) (c : ι) :
    Commute (T.labelledX lab i) (T.labelledY lab c) :=
  OperatorHomology.commute_act _ _ (commute_coeffEnd_scalarEnd _ _).symm

/-- The variables `x` and `θ` commute. -/
theorem commute_labelledX_labelledTheta (i i' : Fin n) :
    Commute (T.labelledX lab i) (T.labelledTheta lab i') :=
  OperatorHomology.commute_act _ _
    ((M.commute_hochschildEnd_hochschildWedge Finset.univ _ i').map (scalarEnd ι))

/-- The variables `y` commute with each other. -/
theorem commute_labelledY (c c' : ι) : Commute (T.labelledY lab c) (T.labelledY lab c') :=
  OperatorHomology.commute_act _ _ (commute_coeffMulX c c')

/-- The variables `y` and `θ` commute. -/
theorem commute_labelledY_labelledTheta (c : ι) (i : Fin n) :
    Commute (T.labelledY lab c) (T.labelledTheta lab i) :=
  OperatorHomology.commute_act _ _ (commute_coeffEnd_scalarEnd _ _)

/-- The variables `θ` anticommute. -/
theorem labelledTheta_mul_labelledTheta (i i' : Fin n) :
    T.labelledTheta lab i * T.labelledTheta lab i' =
      -(T.labelledTheta lab i' * T.labelledTheta lab i) :=
  OperatorHomology.act_mul_act_eq_neg _ _ (by
    rw [← map_mul, ← map_mul, ← map_neg, M.hochschildWedge_mul_hochschildWedge])

/-- The square of a variable `θ` vanishes. -/
theorem labelledTheta_mul_self (i : Fin n) :
    T.labelledTheta lab i * T.labelledTheta lab i = 0 :=
  OperatorHomology.act_mul_self_eq_zero _
    (by rw [← map_mul, M.hochschildWedge_mul_self, map_zero])

/-- The differential of the y-ified Hochschild complex squares to zero. -/
theorem yifiedDifferential_comp_self : T.yifiedDifferential ∘ₗ T.yifiedDifferential = 0 :=
  T.yifiedD_mul_self

/-- The differential of the y-ified Hochschild complex has tridegree `(0, 0, 1)`. -/
theorem yifiedDifferential_mem {a j b : ℤ} {z : T.YifiedComplex}
    (hz : z ∈ T.yifiedComplexPiece a j b) :
    T.yifiedDifferential z ∈ T.yifiedComplexPiece a j (b + 1) :=
  T.labelledD_mem _ hz

/-- The y-ified homology is the direct sum of its tridegrees. -/
theorem isInternal_homologyPiece :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => T.homologyPiece d.1 d.2.1 d.2.2 :=
  T.isInternal_labelledPiece _

/-- The relations and tridegrees of the variables `x`, `y` and `θ` on the y-ified homology. -/
theorem homology_relations (i i' : Fin n) (c c' : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    Commute (T.xAct i) (T.xAct i') ∧ Commute (T.xAct i) (T.yAct c) ∧
      Commute (T.xAct i) (T.thetaAct i') ∧ Commute (T.yAct c) (T.yAct c') ∧
      Commute (T.yAct c) (T.thetaAct i) ∧
      T.thetaAct i * T.thetaAct i' = -(T.thetaAct i' * T.thetaAct i) ∧
      T.thetaAct i * T.thetaAct i = 0 ∧
      ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b,
        T.xAct i z ∈ T.homologyPiece (a + 2) j b ∧
        T.yAct c z ∈ T.homologyPiece (a - 2) j (b + 2) ∧
        T.thetaAct i z ∈ T.homologyPiece (a - 2) (j + 1) b :=
  ⟨T.commute_labelledX _ i i', T.commute_labelledX_labelledY _ i c,
    T.commute_labelledX_labelledTheta _ i i', T.commute_labelledY _ c c',
    T.commute_labelledY_labelledTheta _ c i, T.labelledTheta_mul_labelledTheta _ i i',
    T.labelledTheta_mul_self _ i, fun _ _ _ _ hz =>
      ⟨T.labelledX_mem _ i hz, T.labelledY_mem _ c hz, T.labelledTheta_mem _ i hz⟩⟩

end TwistedAction

end Soergel
