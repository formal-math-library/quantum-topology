import Canon.Lemmas.LanglandsSatake.ExternalProduct.Universal

/-!
# Pairings of D-modules are maps out of a tensor product

A pairing followed by a map of D-modules is a pairing, and a pairing is universal when every other
is its composite with exactly one map.  For maps `p : Z ⟶ X` and `q : Z ⟶ Y` of smooth schemes the
products `(1 ⊗ m) ⊗ (1 ⊗ n)` in `p^*M ⊗ q^*N` are the universal pairing, so pairings are the maps
of D-modules out of `p^*M ⊗ q^*N`.  Every pairing obeys the Leibniz rule for every vector field that
extends vector fields of the two factors.

## Main definitions

* `SatakeTheory.postPairing`: a pairing followed by a map.

## Main results

* `SatakeTheory.isExternalProduct_iff_bijective`
* `SatakeTheory.isExternalProduct_pairingOfMaps`: the tensor product of the inverse images.
* `SatakeTheory.operatorSMul_pairing`, `SatakeTheory.operatorSMul_pairing_id`: the Leibniz rule.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule

section Post

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- A pairing followed by a map of D-modules. -/
def postPairing (φ : DModulePairing p q M N E) (g : E ⟶ E') : DModulePairing p q M N E' where
  app U V := (AddMonoidHom.compHom ((DModuleMap.ofHom g).app (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))).comp
    (φ.app U V)
  app_restrict h h' m n := (congrArg ((DModuleMap.ofHom g).app _) (φ.app_restrict h h' m n)).trans
    ((DModuleMap.ofHom g).app_restrict _ _)
  app_smul_left U V a m n := (congrArg ((DModuleMap.ofHom g).app _)
    (φ.app_smul_left U V a m n)).trans ((DModuleMap.ofHom g).app_smul _ _ _)
  app_smul_right U V b m n := (congrArg ((DModuleMap.ofHom g).app _)
    (φ.app_smul_right U V b m n)).trans ((DModuleMap.ofHom g).app_smul _ _ _)
  app_derivative U V m n r s a m' b n' hm hn := fun T hT v hv => by
    refine ((DModuleMap.ofHom g).app_derivative _ _ _ _
      (φ.app_derivative U V m n a m' b n' hm hn) T hT v hv).trans
      (Finset.sum_congr rfl fun i _ => congrArg₂ (functionSMul E') ?_ (congrArg _ ?_))
    · induction i using Fin.addCases <;> rfl
    · induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; rfl
      | right i => simp only [Fin.append_right]; rfl

/-- **A pairing is universal when every pairing is its composite with exactly one map**: the maps of
D-modules out of its target are the pairings. -/
theorem isExternalProduct_iff_bijective (φ : DModulePairing p q M N E) :
    φ.IsExternalProduct ↔ ∀ E' : SheafOfModules.{u} (differentialOperatorSheaf Z),
      Function.Bijective fun g : E ⟶ E' => postPairing φ g := by
  refine forall_congr' fun E' => Iff.trans (forall_congr' fun ψ => existsUnique_congr fun g => ?_)
    (Function.bijective_iff_existsUnique _).symm
  refine ⟨fun h => DModulePairing.ext (funext fun U => funext fun V => AddMonoidHom.ext fun m =>
    AddMonoidHom.ext fun n => h U V m n), fun h U V m n => ?_⟩
  rw [← h]
  rfl

end Post

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))
  (N : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The products `(1 ⊗ m) ⊗ (1 ⊗ n)` generate the tensor product of the inverse images. -/
theorem isGeneratedBy_pairingOfMaps :
    IsGeneratedBy (tensorOverFunctions (transferPullback p M) (transferPullback q N))
      (pairingSections (pairingOfMaps (transferUnit p M) (transferUnit q N)) Set.univ
        Set.univ) := by
  have h := IsGeneratedBy.pairing (tensorPairing (transferPullback p M) (transferPullback q N))
    ((isGeneratedBy_univ M).transferPullback p) ((isGeneratedBy_univ N).transferPullback q)
    (isGeneratedBy_tensorPairing _ _)
  intro z
  rw [eq_top_iff, ← h z]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, hz, ⟨_, ⟨⟨U, m⟩, -, rfl⟩, _, ⟨⟨V, n⟩, -, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, hz, ⟨⟨U, m⟩, trivial, ⟨V, n⟩, trivial, rfl⟩, rfl⟩

/-- **The tensor product of the inverse images along any two maps is universal for pairings.** -/
theorem isExternalProduct_pairingOfMaps :
    (pairingOfMaps (transferUnit p M) (transferUnit q N)).IsExternalProduct :=
  isExternalProduct_of_isGeneratedBy rfl HEq.rfl (isGeneratedBy_pairingOfMaps p q M N)

omit [CharZero k] [Smooth X.hom] in
/-- An expression of the covariant derivative, along a vector field on the whole open. -/
theorem operatorSMul_of_representsDerivative {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} {m : DSections M U} {r : ℕ} {a : Fin r → Γ(X.left, U)}
    {m' : Fin r → DSections M U} (h : RepresentsDerivative M U m a m')
    {v : differentialOperatorsOn X U} (hv : IsVectorField v) :
    operatorSMul M v m = ∑ i, functionSMul M (v.1 ⟨U, le_rfl⟩ (a i)) (m' i) := by
  have hr (x : DSections M U) : restrictDSection M le_rfl x = x :=
    ConcreteCategory.congr_hom (M.val.presheaf.map_id (op U)) x
  have e := h U le_rfl v hv
  simp only [hr, restrictSections_self] at e
  exact e

variable {p q M N} {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
/-- The restricted values of a pairing at a combination in the first argument. -/
theorem restrict_pairing_sum_left (φ : DModulePairing p q M N E) {A : X.left.Opens}
    {B : Y.left.Opens} {T : Z.left.Opens} (hT : T ≤ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) {r : ℕ}
    (c : Fin r → Γ(X.left, A)) (m : Fin r → DSections M A) (n : DSections N B) :
    restrictDSection E hT (φ.app A B (∑ i, functionSMul M (c i) (m i)) n) =
      ∑ i, functionSMul E (restrictSections Z (hT.trans inf_le_left) ((p.left.app A).hom (c i)))
        (restrictDSection E hT (φ.app A B (m i) n)) := by
  rw [map_sum, AddMonoidHom.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [φ.app_smul_left, restrictDSection_mulOn, restrictSections_restrictSections]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
/-- The restricted values of a pairing at a combination in the second argument. -/
theorem restrict_pairing_sum_right (φ : DModulePairing p q M N E) {A : X.left.Opens}
    {B : Y.left.Opens} {T : Z.left.Opens} (hT : T ≤ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) {s : ℕ}
    (c : Fin s → Γ(Y.left, B)) (m : DSections M A) (n : Fin s → DSections N B) :
    restrictDSection E hT (φ.app A B m (∑ i, functionSMul N (c i) (n i))) =
      ∑ i, functionSMul E (restrictSections Z (hT.trans inf_le_right) ((q.left.app B).hom (c i)))
        (restrictDSection E hT (φ.app A B m (n i))) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [φ.app_smul_right, restrictDSection_mulOn, restrictSections_restrictSections]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
/-- The Leibniz rule for sections with expressions of their covariant derivatives. -/
theorem operatorSMul_pairing_of_representsDerivative (φ : DModulePairing p q M N E)
    {A : X.left.Opens} {B : Y.left.Opens} {T : Z.left.Opens}
    (hT : T ≤ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) {v : differentialOperatorsOn Z T}
    (hv : IsVectorField v) {v₁ : differentialOperatorsOn X A} (hv₁ : IsVectorField v₁)
    {v₂ : differentialOperatorsOn Y B} (hv₂ : IsVectorField v₂)
    (h₁ : ∀ a, v.1 ⟨T, le_rfl⟩ (restrictSections Z (hT.trans inf_le_left) ((p.left.app A).hom a)) =
      restrictSections Z (hT.trans inf_le_left) ((p.left.app A).hom (v₁.1 ⟨A, le_rfl⟩ a)))
    (h₂ : ∀ b, v.1 ⟨T, le_rfl⟩ (restrictSections Z (hT.trans inf_le_right) ((q.left.app B).hom b)) =
      restrictSections Z (hT.trans inf_le_right) ((q.left.app B).hom (v₂.1 ⟨B, le_rfl⟩ b)))
    {m : DSections M A} {r : ℕ} {a : Fin r → Γ(X.left, A)} {m' : Fin r → DSections M A}
    (hm : RepresentsDerivative M A m a m') {n : DSections N B} {s : ℕ} {b : Fin s → Γ(Y.left, B)}
    {n' : Fin s → DSections N B} (hn : RepresentsDerivative N B n b n') :
    operatorSMul E v (restrictDSection E hT (φ.app A B m n)) =
      restrictDSection E hT (φ.app A B (operatorSMul M v₁ m) n) +
        restrictDSection E hT (φ.app A B m (operatorSMul N v₂ n)) := by
  rw [operatorSMul_of_representsDerivative hm hv₁, operatorSMul_of_representsDerivative hn hv₂,
    restrict_pairing_sum_left, restrict_pairing_sum_right,
    φ.app_derivative A B m n a m' b n' hm hn T hT v hv]
  refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [Fin.append_left, Fin.append_left, restrictSections_restrictSections, h₁]
  · rw [Fin.append_right, Fin.append_right, restrictSections_restrictSections, h₂]

omit [Smooth Z.hom] in
/-- **The Leibniz rule for every vector field**: if the vector field `v` extends `v₁` along `p` and
`v₂` along `q`, then `v (m ⊠ n) = v₁ m ⊠ n + m ⊠ v₂ n`. -/
theorem operatorSMul_pairing (φ : DModulePairing p q M N E) {U : X.left.Opens} {V : Y.left.Opens}
    {T : Z.left.Opens} (hT : T ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) {v : differentialOperatorsOn Z T}
    (hv : IsVectorField v) {v₁ : differentialOperatorsOn X U} (hv₁ : IsVectorField v₁)
    {v₂ : differentialOperatorsOn Y V} (hv₂ : IsVectorField v₂)
    (h₁ : ∀ (A : X.left.Opens) (hA : A ≤ U) (T' : Z.left.Opens) (hT' : T' ≤ T)
      (h : T' ≤ p.left ⁻¹ᵁ A) (a : Γ(X.left, A)),
      v.1 ⟨T', hT'⟩ (restrictSections Z h ((p.left.app A).hom a)) =
        restrictSections Z h ((p.left.app A).hom (v₁.1 ⟨A, hA⟩ a)))
    (h₂ : ∀ (B : Y.left.Opens) (hB : B ≤ V) (T' : Z.left.Opens) (hT' : T' ≤ T)
      (h : T' ≤ q.left ⁻¹ᵁ B) (b : Γ(Y.left, B)),
      v.1 ⟨T', hT'⟩ (restrictSections Z h ((q.left.app B).hom b)) =
        restrictSections Z h ((q.left.app B).hom (v₂.1 ⟨B, hB⟩ b)))
    (m : DSections M U) (n : DSections N V) :
    operatorSMul E v (restrictDSection E hT (φ.app U V m n)) =
      restrictDSection E hT (φ.app U V (operatorSMul M v₁ m) n) +
        restrictDSection E hT (φ.app U V m (operatorSMul N v₂ n)) := by
  refine SheafOfModules.eq_of_moduleGerm_eq fun z hz => ?_
  obtain ⟨A, hzA, hAU, hA, r, ⟨a⟩⟩ :=
    exists_coordinateSystem_le (Y := X) (V := U) (y := p.left z) (hT hz).1
  obtain ⟨B, hzB, hBV, hB, s, ⟨b⟩⟩ :=
    exists_coordinateSystem_le (Y := Y) (V := V) (y := q.left z) (hT hz).2
  let T' : Z.left.Opens := p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ⊓ T
  have hT' : T' ≤ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B := inf_le_left
  have hTT : T' ≤ T := inf_le_right
  have hres (m : DSections M U) (n : DSections N V) :
      restrictDSection E hTT (restrictDSection E hT (φ.app U V m n)) =
        restrictDSection E hT'
          (φ.app A B (restrictDSection M hAU m) (restrictDSection N hBV n)) := by
    rw [φ.app_restrict hAU hBV, restrictDSection_restrictDSection,
      restrictDSection_restrictDSection]
  have key := operatorSMul_pairing_of_representsDerivative φ hT' (hv.restrict hTT)
    (hv₁.restrict hAU) (hv₂.restrict hBV) (fun a => h₁ A hAU T' hTT (hT'.trans inf_le_left) a)
    (fun b => h₂ B hBV T' hTT (hT'.trans inf_le_right) b)
    (representsDerivative_restrict_coord M hA a le_rfl (restrictDSection M hAU m))
    (representsDerivative_restrict_coord N hB b le_rfl (restrictDSection N hBV n))
  rw [← restrictDSection_operatorSMul, ← restrictDSection_operatorSMul, ← hres, ← hres, ← hres,
    ← restrictDSection_operatorSMul, ← map_add] at key
  have hz' : z ∈ T' := ⟨⟨hzA, hzB⟩, hz⟩
  exact (DerivedTensor.moduleGerm_res hTT hz' _).symm.trans
    ((congrArg _ key).trans (DerivedTensor.moduleGerm_res hTT hz' _))

omit [Smooth Z.hom] in
/-- **The Leibniz rule on one scheme**: `v (m ⊠ n) = v m ⊠ n + m ⊠ v n` for every pairing over the
identities and every vector field. -/
theorem operatorSMul_pairing_id {M N E : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : DModulePairing (𝟙 X) (𝟙 X) M N E) {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (m : DSections M U) (n : DSections N U) :
    operatorSMul E v (restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U m n)) =
      restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U (operatorSMul M v m) n) +
        restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U m (operatorSMul N v n)) :=
  operatorSMul_pairing φ (T := U) (le_inf le_rfl le_rfl) hv hv hv
    (fun A hA T' hT' h a => (v.2.1 ⟨A, hA⟩ ⟨T', hT'⟩ h a).symm)
    (fun A hA T' hT' h a => (v.2.1 ⟨A, hA⟩ ⟨T', hT'⟩ h a).symm) m n

end SatakeTheory

end
