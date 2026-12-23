/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CasimirFiniteness
import Canon.Lemmas.OblomkovRozansky.FrameEigenvectors

/-!
# Finiteness over a product with a frame

A finite-dimensional subspace of the functions on `GL n` that is stable under the torus and the
roots makes coefficients over a space, whose free module is a part of the free module over the
product.  If the right copy moves no point of the space, in each weight of the forms the Casimir
operator of that copy brings everything into such a part, so finiteness passes to the product.

## Main results

* `MatrixFactorization.RootModule.exists_coefficients_of_stable`: coefficients of a stable
  subspace.
* `OblomkovRozansky.finiteDimensional_homology_frame`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization

open OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- A finite-dimensional stable subspace is the image of coefficients. -/
theorem RootModule.exists_coefficients_of_stable (M : RootModule S) (V : Submodule ℂ M.carrier)
    (hV : FiniteDimensional ℂ V) (hact : ∀ x, ∀ v ∈ V, M.action x v ∈ V)
    (hop : ∀ a, ∀ v ∈ V, M.operator a v ∈ V) :
    ∃ (C : RootCoefficients n ℓ) (j : C.carrier →ₗ[ℂ] M.carrier), Function.Injective j ∧
      LinearMap.range j = V ∧ (∀ x v, M.action x (j v) = j (C.action x v)) ∧
      ∀ a v, M.operator a (j v) = j (C.operator a v) :=
  ⟨{ carrier := V
     finiteDimensional := hV
     action := restrictAction M.action V hact
     iSup_weightVectors := iSup_weightVectors_restrictAction _ _ fun v _ =>
       orbit_mem_span_characters M.iSup_weightVectors v
     operator := fun a => (M.operator a).restrict (hop a)
     operator_action := fun a x v => Subtype.ext (M.operator_action a x v)
     relations := M.relations.restrict V hop
     nilpotent := fun a => exists_restrict_pow_apply_eq_zero V (hop a) (M.nilpotent a) },
    V.subtype, V.injective_subtype, V.range_subtype, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A cover has trivial character at a symmetry that fixes its weight. -/
theorem BorelSpace.CoverFamily.formsCharacter_eq_one {ι : Type} (φ : S.CoverFamily ι) (i : ι)
    {x : FormsTorus n ℓ} (h : φ.weight i x.1.1 = 1) :
    φ.formsCharacter i x = 1 := by
  simpa [CoverFamily.formsCharacter, CoverFamily.signedWeight] using h

/-- The values of forms in a weight, at a symmetry that fixes the cover and the degree. -/
theorem RootOperators.formsAction_apply_eq_of_mem_weightSpace {ι : Type} {M : RootOperators S}
    (φ : S.CoverFamily ι) {c : FormsTorus n ℓ →* ℂˣ} {J : Finset ι} {k : ℕ}
    {m : Finset (Root n ℓ) → M.carrier}
    (hm : m ∈ (M.formsModule φ).weightSpace
      (c * formsDegree n ℓ ^ J.card * WeightedModule.weightProd φ.formsCharacter J ^ k))
    (x : FormsTorus n ℓ) (h₁ : formsDegree n ℓ x = 1) (h₂ : ∀ i, φ.formsCharacter i x = 1)
    (T : Finset (Root n ℓ)) :
    (MatrixFactorization.formWeight T x : ℂ) • M.action x.1 (m T) = (c x : ℂ) • m T := by
  have hc : (c * formsDegree n ℓ ^ J.card * WeightedModule.weightProd φ.formsCharacter J ^ k :
      FormsTorus n ℓ →* ℂˣ) x = c x := by
    simp [h₁, h₂, WeightedModule.weightProd]
  exact (congrFun (hm x) T).trans (congrArg (fun u : ℂˣ => (u : ℂ) • m T) hc)

end MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {ι : Type} {S T : BorelSpace Unit unitFunctions n ℓ} (φ : S.CoverFamily ι)
  (C : RootCoefficients n ℓ)

set_option synthInstance.maxHeartbeats 100000

/-- A polynomial in the indices on a product is that on the first factor. -/
theorem evalRing_pull_fstMap (p : MvPolynomial ι ℂ) (z : (S.prod T).Point) :
    ((CoverFamily.pull (fstMap S T) φ).evalRing p : (S.prod T).Point → ℂ) z =
      (φ.evalRing p : S.Point → ℂ) z.1 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [CoverFamily.evalRing, CoverFamily.eval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Pi.mul_apply, Pi.mul_apply, hp]
    simp [CoverFamily.evalRing, CoverFamily.eval, CoverFamily.pull]
    exact Or.inl rfl

/-- Roots of a copy that moves no point act by zero. -/
theorem rootDerivation_eq_zero_of_fixed {b : Fin ℓ}
    (hb : ∀ h : EquivGroup Unit n ℓ, (∀ k, k ≠ b → h.2.1 k = 1) → h.2.2 = 1 →
      ∀ z : S.Point, h • z = z) {r : Root n ℓ} (hr : r.copy = b) : S.rootDerivation r = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [rootDerivation_eq_curveDeriv, LinearMap.zero_apply,
    ← curveDeriv_const f]
  refine congrArg curveDeriv (funext fun t => Subtype.ext (funext fun z => ?_))
  rw [coe_ringRep]
  refine congrArg (f : S.Point → ℂ) (hb _ (fun k hk => ?_) ?_ z) <;>
    simp [rootSubgroup, Function.update_of_ne, *]

/-- A finite-dimensional subspace of functions stable under all translations is stable under the
roots. -/
theorem rootDerivation_mem {U : Submodule ℂ T.ring} (hU : ∀ h, ∀ f ∈ U, T.ringRep h f ∈ U)
    (r : Root n ℓ) {f : T.ring} (hf : f ∈ U) : T.rootDerivation r f ∈ U := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, rootDerivation_eq_curveDeriv,
    ← curveDeriv_linearMap U.mkQ (rootCurve_mem T.isRationalRep_ringRep r f)]
  refine (congrArg curveDeriv (funext fun t => ?_)).trans (curveDeriv_const (0 : T.ring ⧸ U))
  exact (Submodule.Quotient.mk_eq_zero U).2 (hU _ f hf)

variable (T) in
/-- The free module on coefficients in a stable subspace over the first factor lies in the free
module over the product, with weights and operators. -/
theorem exists_frameInclusion (hop : ∀ r, C.operator r = 0) {U : Submodule ℂ T.ring}
    [FiniteDimensional ℂ U] (hU : ∀ h, ∀ f ∈ U, T.ringRep h f ∈ U) :
    ∃ (C' : RootCoefficients n ℓ)
      (Ψ : ((C'.baseChange S).formsModule φ).carrier →ₗ[MvPolynomial ι ℂ]
        ((C.baseChange (S.prod T)).formsModule (CoverFamily.pull (fstMap S T) φ)).carrier),
      Function.Injective Ψ ∧
      (∀ x m, ((C.baseChange (S.prod T)).formsModule (CoverFamily.pull (fstMap S T) φ)).action x
          (Ψ m) = Ψ (((C'.baseChange S).formsModule φ).action x m)) ∧
      (∀ m, Ψ (((C'.baseChange S).formsModule φ).differential m) =
        ((C.baseChange (S.prod T)).formsModule (CoverFamily.pull (fstMap S T) φ)).differential
          (Ψ m)) ∧
      ∀ m : Finset (Root n ℓ) → (S.prod T).ring ⊗[ℂ] C.carrier,
        (∀ R, m R ∈ ((frameEquiv S T C.carrier).toLinearMap ∘ₗ
          LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier U.subtype)).range) →
        m ∈ Set.range Ψ := by
  let W : Submodule ℂ (T.ring ⊗[ℂ] C.carrier) := (LinearMap.rTensor C.carrier U.subtype).range
  have hgen : ∀ (F : Module.End ℂ (T.ring ⊗[ℂ] C.carrier)),
      (∀ g ∈ U, ∀ v, F (g ⊗ₜ v) ∈ W) → ∀ w ∈ W, F w ∈ W := by
    rintro F hF _ ⟨y, rfl⟩
    induction y with
    | zero => simp
    | tmul g v => exact hF g g.2 v
    | add y y' hy hy' => rw [map_add, map_add]; exact add_mem hy hy'
  have hWa : ∀ x, ∀ w ∈ W, C.freeAction T x w ∈ W := fun x => hgen _ fun g hg v => by
    rw [C.freeAction_tmul]
    exact ⟨⟨_, hU _ g hg⟩ ⊗ₜ C.action x v, rfl⟩
  have hWo : ∀ r, ∀ w ∈ W, C.freeOperator T r w ∈ W := fun r => hgen _ fun g hg v => by
    rw [C.freeOperator_tmul, hop, LinearMap.zero_apply, tmul_zero, add_zero]
    exact ⟨⟨_, rootDerivation_mem hU r hg⟩ ⊗ₜ v, rfl⟩
  obtain ⟨C', j, hj, hjr, hja, hjo⟩ := (C.baseChange T).exists_coefficients_of_stable W
    (by exact Module.Finite.range (LinearMap.rTensor C.carrier U.subtype)) hWa hWo
  let j' : C'.carrier →ₗ[ℂ] T.ring ⊗[ℂ] C.carrier := j
  let F : S.ring ⊗[ℂ] C'.carrier →ₗ[ℂ] (S.prod T).ring ⊗[ℂ] C.carrier :=
    (frameEquiv S T C.carrier).toLinearMap ∘ₗ LinearMap.lTensor S.ring j'
  have hFs : ∀ (p : MvPolynomial ι ℂ) (y : S.ring ⊗[ℂ] C'.carrier),
      F (φ.evalRing p • y) = (CoverFamily.pull (fstMap S T) φ).evalRing p • F y := fun p y => by
    show frameEquiv S T C.carrier _ = _ • frameEquiv S T C.carrier _
    rw [smul_frameEquiv (evalRing_pull_fstMap φ p)]
    refine congrArg _ ?_
    induction y with
    | zero => simp
    | tmul f w => rfl
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  have hFa : ∀ x (y : S.ring ⊗[ℂ] C'.carrier),
      C.freeAction (S.prod T) x (F y) = F (C'.freeAction S x y) := fun x y => by
    induction y with
    | zero => simp
    | tmul f w =>
      rw [C'.freeAction_tmul]
      exact (freeAction_frameEquiv C x f (j' w)).trans
        (congrArg (fun u => frameEquiv S T C.carrier (_ ⊗ₜ u)) (hja x w))
    | add y y' hy hy' => simp only [map_add, hy, hy']
  have hFo : ∀ r (y : S.ring ⊗[ℂ] C'.carrier),
      F (C'.freeOperator S r y) = C.freeOperator (S.prod T) r (F y) := fun r y => by
    induction y with
    | zero => simp
    | tmul f w =>
      rw [C'.freeOperator_tmul, map_add]
      exact ((congrArg (fun u => frameEquiv S T C.carrier (S.rootDerivation r f ⊗ₜ j' w) +
        frameEquiv S T C.carrier (f ⊗ₜ u)) (hjo r w)).symm.trans (map_add _ _ _).symm).trans
        (freeOperator_frameEquiv C r f (j' w)).symm
    | add y y' hy hy' => simp only [map_add, hy, hy']
  let Ψ : ((C'.baseChange S).formsModule φ).carrier →ₗ[MvPolynomial ι ℂ]
      ((C.baseChange (S.prod T)).formsModule (CoverFamily.pull (fstMap S T) φ)).carrier :=
    { toFun := fun m R => F (m R)
      map_add' := fun m m' => funext fun R => map_add F _ _
      map_smul' := fun p m => funext fun R => hFs p (m R) }
  have hd : ∀ (m : Finset (Root n ℓ) → S.ring ⊗[ℂ] C'.carrier) R,
      F (rootDifferential (C'.freeOperator S) m R) =
        rootDifferential (C.freeOperator (S.prod T)) (fun V => F (m V)) R :=
    fun m R => (rootDifferential_map (W := S.ring ⊗[ℂ] C'.carrier)
      (W' := (S.prod T).ring ⊗[ℂ] C.carrier) (L := C'.freeOperator S)
      (L' := C.freeOperator (S.prod T)) F hFo m R :)
  refine ⟨C', Ψ, fun m m' h => funext fun R => ?_, fun x m => funext fun R => ?_,
    fun m => funext (hd m), fun m hm => ?_⟩
  · exact (Module.Flat.lTensor_preserves_injective_linearMap (M := S.ring) j' hj)
      ((frameEquiv S T C.carrier).injective (congrFun h R))
  · show (MatrixFactorization.formWeight R x : ℂ) • C.freeAction (S.prod T) x.1 (F (m R)) = _
    exact (congrArg _ (hFa x.1 (show S.ring ⊗[ℂ] C'.carrier from m R))).trans
      (map_smul F _ _).symm
  · choose y hy using hm
    have key : ∀ y : S.ring ⊗[ℂ] (U ⊗[ℂ] C.carrier),
        LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier U.subtype) y ∈
          (LinearMap.lTensor S.ring j').range := fun y => by
      induction y with
      | zero => simp
      | tmul f w =>
        obtain ⟨v, hv⟩ := (hjr.ge ⟨w, rfl⟩ : LinearMap.rTensor C.carrier U.subtype w ∈ j.range)
        exact ⟨f ⊗ₜ v, congrArg (f ⊗ₜ[ℂ] ·) hv⟩
      | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    choose z hz using fun R => key (y R)
    refine ⟨fun R => z R, funext fun R => ?_⟩
    show F _ = _
    rw [← hy R]
    exact congrArg (frameEquiv S T C.carrier) (hz R)

variable {C} {a b : Fin ℓ}

/-- A polynomial in an operator of the second factor carries one part of the free module into
another when it does so on the second factor. -/
theorem aeval_mem_frameImage (F : Module.End ℂ T.ring) {U U' : Submodule ℂ T.ring}
    (Q : Polynomial ℂ) (h : ∀ f ∈ U, Polynomial.aeval F Q f ∈ U')
    {z : (S.prod T).ring ⊗[ℂ] C.carrier}
    (hz : z ∈ ((frameEquiv S T C.carrier).toLinearMap ∘ₗ
      LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier U.subtype)).range) :
    Polynomial.aeval (frameFactorHom S T C.carrier (Module.End.rTensorAlgHom ℂ _ C.carrier F)) Q z ∈
      ((frameEquiv S T C.carrier).toLinearMap ∘ₗ
        LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier U'.subtype)).range := by
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
  obtain ⟨y, rfl⟩ := hz
  let G : U →ₗ[ℂ] U' := ((Polynomial.aeval F Q).domRestrict U).codRestrict U' fun f => h f f.2
  refine ⟨LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier G) y, ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [frameFactorHom_apply, ← LinearMap.comp_apply (LinearMap.lTensor S.ring _),
    ← LinearMap.lTensor_comp, ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (LinearMap.lTensor S.ring _), ← LinearMap.lTensor_comp,
    show Module.End.rTensorAlgHom ℂ T.ring C.carrier (Polynomial.aeval F Q) =
      LinearMap.rTensor C.carrier (Polynomial.aeval F Q) from rfl, ← LinearMap.rTensor_comp]
  rfl

/-- **Finiteness over one more frame.** If a copy moves no point of a space and its torus fixes
the weights of a cover, finiteness for the free modules over the space passes to those of rank one
over the product with the frame of that copy. -/
theorem finiteDimensional_homology_frame [LinearOrder ι] (hab : a ≠ b)
    (hb : ∀ h : EquivGroup Unit n ℓ, (∀ k, k ≠ b → h.2.1 k = 1) → h.2.2 = 1 →
      ∀ z : S.Point, h • z = z)
    (hw : ∀ i x, φ.weight i (copyFormsTorus b x).1.1 = 1) (I : Finset ι)
    (hS : ∀ (C' : RootCoefficients n ℓ) c,
      FiniteDimensional ℂ (((C'.baseChange S).formsModule φ).Homology I c))
    (hC : Module.finrank ℂ C.carrier = 1) (hop : ∀ r, C.operator r = 0)
    (c : FormsTorus n ℓ →* ℂˣ) :
    FiniteDimensional ℂ (((C.baseChange (S.prod (translationSpace n a b))).formsModule
      (CoverFamily.pull (fstMap S (translationSpace n a b)) φ)).Homology I c) := by
  classical
  let P := S.prod (translationSpace n a b)
  let ψ := CoverFamily.pull (fstMap S (translationSpace n a b)) φ
  obtain ⟨ν, hν⟩ := exists_weight_and_level (S := S) (C := C) hab hb hC
    fun x => (c (copyFormsTorus b x) : ℂ)
  let μ : Fin n → ℂ := fun j => (ν j : ℂ)
  obtain ⟨k₀, hk₀⟩ := exists_flag_representatives (n := n) (∑ i, ν i)
    (casimirPolynomial_ne_zero b μ)
  obtain ⟨C', Ψ, hΨ, hΨa, hΨd, hΨr⟩ := exists_frameInclusion (translationSpace n a b) φ C hop
    (U := levelPart (∑ i, ν i) k₀) fun h f hf => ringRep_mem_levelPart a b h hf
  have hψ : ∀ i x, ψ.formsCharacter i (copyFormsTorus b x) = 1 := fun i x =>
    CoverFamily.formsCharacter_eq_one ψ i (hw i x)
  have hval : ∀ (J : Finset ι) (k : ℕ) (m : Finset (Root n ℓ) → P.ring ⊗[ℂ] C.carrier),
      m ∈ ((C.baseChange P).formsModule ψ).weightSpace
        (c * formsDegree n ℓ ^ J.card * WeightedModule.weightProd ψ.formsCharacter J ^ k) →
      ∀ x T, (MatrixFactorization.formWeight T (copyFormsTorus b x) : ℂ) •
        C.freeAction P (copyFormsTorus b x).1 (m T) = (c (copyFormsTorus b x) : ℂ) • m T :=
    fun J k m hm x T => RootOperators.formsAction_apply_eq_of_mem_weightSpace ψ hm _
      (by simp [formsDegree, degreeCharacter, copyFormsTorus]) (fun i => hψ i x) T
  have hE : (C.baseChange P).toRootOperators.IsTorusMatrixUnit ψ b (frameUnit S C a b) :=
    ⟨isMatrixUnitAction_frameUnit hab (fun r hr => rootDerivation_eq_zero_of_fixed hb hr) hop,
      fun i j p m => frameFactorHom_smul _ (evalRing_pull_fstMap φ p) m,
      fun i j x m => frameUnit_freeAction i j x m⟩
  refine RootModule.finiteDimensional_homology_of_casimir (M := C.baseChange P) hE I c μ
    (fun J _ k m hm => (hν m (hval J k m hm)).1) Ψ hΨ hΨa hΨd (hS C' c) fun s hs => ?_
  have hev : ∀ m ∈ s, ∀ T, ∀ᶠ K in Filter.atTop,
      m T ∈ levelImage C S a b (levelPart (∑ i, ν i) K) := fun m hm T => by
    obtain ⟨J, _, k, hk⟩ := hs m hm
    exact Filter.eventually_atTop.2 ((hν m (hval J k m hk)).2 T)
  obtain ⟨K, hK₀, hK⟩ := ((Filter.eventually_ge_atTop k₀).and
    (s.eventually_all.2 fun m hm => Filter.eventually_all.2 (hev m hm))).exists
  obtain ⟨Q, hQ, hQU⟩ := hk₀ K hK₀
  exact ⟨Q, hQ, fun m hm => hΨr _ fun T => by
    have h := aeval_mem_frameImage (casimirOperator flagUnit) Q hQU (hK m hm T)
    rw [← casimirOperator_frameUnit] at h
    exact h⟩

end OblomkovRozansky
