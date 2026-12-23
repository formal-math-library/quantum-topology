import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.RelativeAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.SumFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.TotalForms

/-!
# Forms with values in inverse images

Let a Lie–Rinehart algebra `L` over `S` act by derivations on an algebra `C` over `S`.  The forms
with values in the tensor product of `C` with a complex of modules over the operators of `S` are
those with values in its inverse image.  If `L` kills the functions of an algebra `B` in `C`, the
cocycles of a complex of modules over the operators of `B` are horizontal in the inverse image.  So
the complex is acyclic if forms are exact there and modules over `B` embed in their base change.

## Main results

* `SatakeTheory.CoarseFunctor.Detect.isFormExact_inverseImage`
* `SatakeTheory.CoarseFunctor.Detect.eq_zero_of_one_tmul_eq_zero`: local retractions.
* `SatakeTheory.CoarseFunctor.Detect.acyclic_of_isFormExact`
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Point
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detect

variable (k S : Type u) {C L : Type u} [CommRing k] [CommRing S] [CommRing C] [Algebra k S]
  [Algebra k C] [Algebra S C] [IsScalarTower k S C] [LieRing L] [LieAlgebra k L] [Module S L]
  [LieRingModule L S] [LieRinehartRing S L] [LieRinehartAlgebra k S L] [LieRingModule L C]
  [IsFlatConnection S L C] (hC : ∀ (x : L) (c c' : C), ⁅x, c * c'⁆ = ⁅x, c⁆ * c' + c * ⁅x, c'⁆)

section Horizontal

variable {A L D : Type u} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Ring D] {ρ : FieldAction A L D} {K : CochainComplex (ModuleCat.{u} D) ℤ}

/-- If forms with values in a complex are exact, its horizontal cocycles are boundaries. -/
theorem IsFormExact.exists_d_eq (h : IsFormExact L (ρ.map (sumDiff K).hom)) {i j l : ℤ}
    (hij : i + 1 = j) (hjl : j + 1 = l) {y : K.X j} (hd : (K.d j l).hom y = 0)
    (hy : ∀ a : L, ρ.field a • y = 0) : ∃ v, (K.d i j).hom v = y := by
  let z : sumObj K := (sumι K j).hom y
  have hdz : (sumDiff K).hom z = 0 := by
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumι_sumDiff K hjl)) y).trans ?_
    rw [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, hd, map_zero, smul_zero]
  have hz (a : L) : ⁅a, ρ.toConnection z⁆ = 0 :=
    ((sumι K j).hom.map_smul _ y).symm.trans ((congrArg _ (hy a)).trans (map_zero _))
  let θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] ρ.Connection (sumObj K)
    | 0 => DeRhamForm.ofElem (ρ.toConnection z)
    | _ + 1 => 0
  obtain ⟨η, hη⟩ := h θ (funext fun p => by
    match p with
    | 0 => exact DeRhamForm.ext_zero (congrArg ρ.toConnection hdz)
    | 1 =>
      refine AlternatingMap.ext_curryLeft fun a => DeRhamForm.ext_zero ?_
      rw [totalDiff_succ, show θ 1 = 0 from rfl, LinearMap.compAlternatingMap_zero, smul_zero,
        add_zero, DeRhamForm.curryLeft_diff_zero, DeRhamForm.lieDeriv_zero_apply]
      exact hz a
    | p + 2 =>
      rw [totalDiff_succ, show θ (p + 1) = 0 from rfl, show θ (p + 2) = 0 from rfl, map_zero,
        LinearMap.compAlternatingMap_zero, smul_zero, add_zero]
      rfl)
  let w : sumObj K := ρ.toConnection.symm (η 0 ![])
  have hw : (sumDiff K).hom w = z := DFunLike.congr_fun (congrFun hη 0) ![]
  refine ⟨(j.negOnePow : ℤ) • (sumπ K i).hom w, ?_⟩
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumDiff_sumπ K hij)) w
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumι_sumπ K j)) y
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hw] at h₁
  rw [map_zsmul]
  exact h₁.symm.trans h₂

end Horizontal

section Tensor

variable [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)] {S}

attribute [local instance] functionsModule

variable (L) in
/-- A module over the operators and its flat connection are the same module over functions. -/
def functionsConnection (M : ModuleCat.{u} (differentialOperators k S)) :
    M ≃ₗ[S] (operatorAction k S L).Connection M :=
  { (operatorAction k S L).toConnection with map_smul' := fun _ _ => rfl }

/-- The flat connection of an inverse image is the tensor product. -/
def inverseImageConnection (M : ModuleCat.{u} (differentialOperators k S)) :
    (relativeAction k S hC).Connection ((inverseImage k S C).obj M) ≃ₗ[S]
      C ⊗[S] (operatorAction k S L).Connection M :=
  { ((relativeAction k S hC).toConnection.symm.trans (inverseImageFunctions M).toAddEquiv).trans
        (LinearEquiv.lTensor C (functionsConnection k L M)).toAddEquiv with
    map_smul' := fun a _ => (congrArg (LinearEquiv.lTensor C (functionsConnection k L M))
      (((inverseImageFunctions M).map_smul (algebraMap S C a) _).trans
        (algebraMap_smul C a _))).trans (map_smul _ a _) }

/-- The identification of the flat connection of an inverse image is horizontal. -/
theorem inverseImageConnection_lie (M : ModuleCat.{u} (differentialOperators k S)) (x : L)
    (t : (relativeAction k S hC).Connection ((inverseImage k S C).obj M)) :
    inverseImageConnection k hC M ⁅x, t⁆ = ⁅x, inverseImageConnection k hC M t⁆ := by
  obtain ⟨t, rfl⟩ := (relativeAction k S hC).toConnection.surjective t
  change LinearMap.lTensor C (functionsConnection k L M).toLinearMap
    (inducedAction M (mulOperator_smul M) ((relativeAction k S hC).field x) (toTensor M t)) =
      ⁅x, LinearMap.lTensor C (functionsConnection k L M).toLinearMap (toTensor M t)⁆
  have h (r : S) : ⁅x, algebraMap S C r⁆ =
      algebraMap S C ((fieldOperator k S x : Module.End k S) r) := by
    have h₁ : ⁅x, (1 : C)⁆ = 0 := (relativeField k S hC x).map_one_eq_zero
    rw [Algebra.algebraMap_eq_smul_one, IsFlatConnection.lie_smul, h₁, smul_zero, add_zero,
      fieldOperator_apply, Algebra.algebraMap_eq_smul_one]
  induction (toTensor M t) using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    rw [relativeAction_field_tmul k S hC h]
    exact map_add _ _ _
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]

/-- The identification is natural. -/
theorem inverseImageConnection_map {M M' : ModuleCat.{u} (differentialOperators k S)} (g : M ⟶ M')
    (t : (relativeAction k S hC).Connection ((inverseImage k S C).obj M)) :
    inverseImageConnection k hC M'
        ((relativeAction k S hC).map ((inverseImage k S C).map g).hom t) =
      ((operatorAction k S L).map g.hom).lTensor C (inverseImageConnection k hC M t) := by
  obtain ⟨t, rfl⟩ := (relativeAction k S hC).toConnection.surjective t
  change LinearMap.lTensor C (functionsConnection k L M').toLinearMap
    (LinearMap.lTensor C (functionsMap g) (toTensor M t)) =
      ((operatorAction k S L).map g.hom).lTensor C
        (LinearMap.lTensor C (functionsConnection k L M).toLinearMap (toTensor M t))
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

variable (K : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ)

variable (C) in
/-- The inverse image of the direct sum of a complex is the direct sum of the inverse images. -/
theorem bijective_sumMap_inverseImage :
    Function.Bijective (sumMap (inverseImage k S C) K).hom := by
  refine ⟨injective_sumMap _ K, fun t => ?_⟩
  let f : sumObj (((inverseImage k S C).mapHomologicalComplex _).obj K) →+ C ⊗[S] sumObj K :=
    (toTensor (sumObj K)).comp (sumMap (inverseImage k S C) K).hom.toAddMonoidHom
  suffices h : f.range = ⊤ from AddMonoidHom.range_eq_top.1 h (toTensor _ t)
  refine (AddSubgroup.eq_top_iff' _).2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul c x =>
    induction x using DirectSum.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact zero_mem _
    | of i x =>
      let y : (inverseImage k S C).obj (K.X i) := c ⊗ₜ[S] x
      exact ⟨(sumι _ i).hom y,
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumι_sumMap (inverseImage k S C) K i)) y⟩
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      exact add_mem hx hy
  | add s t hs ht => exact add_mem hs ht

/-- **Forms with values in a tensor product and in the inverse image.** -/
theorem isFormExact_inverseImage
    (h : IsFormExact L (((operatorAction k S L).map (sumDiff K).hom).lTensor C)) :
    IsFormExact L ((relativeAction k S hC).map
      (sumDiff (((inverseImage k S C).mapHomologicalComplex _).obj K)).hom) := by
  let f := (relativeAction k S hC).map (sumMap (inverseImage k S C) K).hom
  let e := (LinearEquiv.ofBijective f (bijective_sumMap_inverseImage k C K)).trans
    (inverseImageConnection k hC (sumObj K))
  have he : IsHorizontalMap L ((relativeAction k S hC).map
      (sumDiff (((inverseImage k S C).mapHomologicalComplex _).obj K)).hom)
      (((operatorAction k S L).map (sumDiff K).hom).lTensor C) e.toLinearMap := by
    refine ⟨fun x t => ?_, fun t => ?_⟩
    · exact (congrArg (inverseImageConnection k hC (sumObj K))
        ((relativeAction k S hC).map_lie (sumMap (inverseImage k S C) K).hom x t)).trans
          (inverseImageConnection_lie k hC (sumObj K) x _)
    · refine Eq.trans ?_ (inverseImageConnection_map k hC (sumDiff K) _)
      exact congrArg (inverseImageConnection k hC (sumObj K)) (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (sumDiff_sumMap (inverseImage k S C) K)) t)
  exact h.of_retract he he.symm e.symm_apply_apply

end Tensor

section Pure

/-- If an algebra over `B` has linear retractions Zariski locally on `B`, modules over `B` embed
in their base change. -/
theorem eq_zero_of_one_tmul_eq_zero {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    (h : ∀ m : Ideal B, m.IsMaximal → ∃ g ∉ m, ∃ σ : C →ₗ[B] Localization.Away g, σ 1 = 1)
    {M : Type*} [AddCommGroup M] [Module B M] {x : M} (hx : (1 : C) ⊗ₜ[B] x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton B M x))
    fun htop => hne (by simpa using (Ideal.eq_top_iff_one _).1 htop)
  obtain ⟨g, hg, σ, hσ⟩ := h m hm
  have h₀ : TensorProduct.mk B (Localization.Away g) M 1 x = TensorProduct.mk B _ M 1 0 := by
    rw [map_zero, TensorProduct.mk_apply, ← hσ, ← LinearMap.rTensor_tmul, hx, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g) h₀
  exact hg (hm.isPrime.mem_of_pow_mem n (hle (hn.trans (smul_zero _))))

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B C] [IsScalarTower k B C]
  [∀ n, Module.Finite B (PrincipalParts k B n)] [∀ n, Module.Projective B (PrincipalParts k B n)]
  (hB : ∀ (x : L) (b : B), ⁅x, algebraMap B C b⁆ = 0)
  (hpure : ∀ (M : Type u) [AddCommGroup M] [Module B M] (m : M), (1 : C) ⊗ₜ[B] m = 0 → m = 0)

attribute [local instance] functionsModule

include hB in
/-- If the forms with values in the inverse image of a complex are exact, its cocycles become
boundaries in the inverse image. -/
theorem exists_map_d_eq (P : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ)
    (h : IsFormExact L ((relativeAction k S hC).map
      (sumDiff (((inverseImage k B C).mapHomologicalComplex _).obj P)).hom)) {i j l : ℤ}
    (hij : i + 1 = j) (hjl : j + 1 = l) {x : P.X j} (hx : P.d j l x = 0) :
    ∃ t, LinearMap.lTensor C (functionsMap (P.d i j)) t = (1 : C) ⊗ₜ[B] x := by
  let y : (inverseImage k B C).obj (P.X j) := (1 : C) ⊗ₜ[B] x
  refine h.exists_d_eq (y := y) hij hjl ?_ fun a => ?_
  · exact (LinearMap.lTensor_tmul C (functionsMap (P.d j l)) 1 x).trans
      ((congrArg _ hx).trans (TensorProduct.tmul_zero _ _))
  · refine (relativeAction_field_tmul k S hC (P := 0) (fun r => (hB a r).trans (map_zero _).symm)
      (P.X j) 1 x).trans ?_
    have h₁ : ⁅a, (1 : C)⁆ = 0 := (relativeField k S hC a).map_one_eq_zero
    rw [h₁, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    rfl

include hB hpure in
/-- **A complex is acyclic if the forms with values in its inverse image are exact.** -/
theorem acyclic_of_isFormExact (P : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ)
    (h : IsFormExact L ((relativeAction k S hC).map
      (sumDiff (((inverseImage k B C).mapHomologicalComplex _).obj P)).hom)) : P.Acyclic := by
  intro i
  rw [P.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro (x : P.X i) hx
  obtain ⟨t, ht⟩ := exists_map_d_eq k S hC hB P h (sub_add_cancel i 1) rfl hx
  let f := functionsMap (P.d (i - 1) i)
  have h₀ := hpure _ ((LinearMap.range f).mkQ x) (by
    rw [← LinearMap.lTensor_tmul, ← ht, ← LinearMap.lTensor_comp_apply, LinearMap.range_mkQ_comp,
      LinearMap.lTensor_zero, LinearMap.zero_apply])
  exact (Submodule.Quotient.mk_eq_zero _).1 h₀

end Pure

end SatakeTheory.CoarseFunctor.Detect

end
