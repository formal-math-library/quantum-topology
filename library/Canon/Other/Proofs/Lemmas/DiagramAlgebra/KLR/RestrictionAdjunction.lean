import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorK0
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorRank
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap

/-!
# Induction is adjoint to restriction for the form of KLR algebras

Maps from `Z` to the restriction of `M` are maps from the induced module of `Z` to `M`, and
induction commutes with duality on `K₀(R)`. Hence the form of `x * y` with `[M]` is the form of
`x ⊗ y` with any class whose component is that of the restriction of `M`.

## Main statements

* `Canon.KLR.homRank_induceObj`: the adjunction on graded dimensions.
* `Canon.KLR.bar_indProduct`: bar respects induction products.
* `Canon.KLR.tensorPairing_eq_formRat`: the adjunction on classes.
-/

noncomputable section

namespace Canon.KLR

open CategoryTheory Matrix TensorProduct

open scoped RatFunc

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section adjunction

variable [Field k] {P : KLRParameters D k} {ν ν' : I →₀ ℕ}

variable (P) in
/-- The projective `R(ν + ν')`-module induced from a projective `R(ν) ⊗ R(ν')`-module. -/
abbrev induceObj (Z : GradedProjective (tensorDegreePiece P ν ν')) : Proj P (ν + ν') :=
  GradedProjective.mapObj (juxtapose P ν ν')
    (GradedProjective.map_mem_of_mem_tensorPiece (juxtapose P ν ν')
      (juxtapose_mem_degreePiece P ν ν')) Z

/-- The induced module of an outer tensor product is the induction product. -/
def induceBoxIso (X : Proj P ν) (Y : Proj P ν') :
    induceObj P (GradedProjective.boxObj (𝒜 := degreePiece P ν) (ℬ := degreePiece P ν') X Y) ≅
      indObj P X Y :=
  GradedProjective.isoOfEquiv
    (X := induceObj P (GradedProjective.boxObj (𝒜 := degreePiece P ν) (ℬ := degreePiece P ν') X Y))
    (Y := indObj P X Y) (Equiv.refl (X.index × Y.index)) (fun _ => rfl)
    (Matrix.ext fun _ _ => rfl)

variable {M : Proj P (ν + ν')} {N : GradedProjective (tensorDegreePiece P ν ν')}

lemma mem_restrictionModule {v : M.index → KLRAlgebra P (ν + ν')} :
    v ∈ restrictionModule M ↔ v ∈ M.rowModule ∧ ∀ i, concatUnit P ν ν' * v i = v i := by
  simp [restrictionModule, funext_iff]

variable (f : restrictionModule M ≃ₗ[k] N.rowModule.restrictScalars k)
  (hdeg : ∀ (v : restrictionModule M) (n : ℤ), v.1 ∈ M.rowPiece n ↔ (f v).1 ∈ N.rowPiece n)
  (hsmul : ∀ (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (v w : restrictionModule M),
    w.1 = juxtapose P ν ν' c • v.1 → (f w).1 = c • (f v).1)

include hsmul in
lemma map_sum_smul_eq {ι : Type*} [Fintype ι] (c : ι → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν')
    (v : ι → restrictionModule M) (w : restrictionModule M)
    (hw : w.1 = ∑ l, juxtapose P ν ν' (c l) • (v l).1) :
    (f w).1 = ∑ l, c l • (f (v l)).1 := by
  have : w = ∑ l,
      ⟨juxtapose P ν ν' (c l) • (v l).1, juxtapose_smul_mem_restrictionModule (c l) (v l)⟩ :=
    Subtype.ext (by rw [hw, AddSubmonoidClass.coe_finsetSum])
  rw [this, map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun l _ => hsmul _ _ _ rfl

variable {Z : GradedProjective (tensorDegreePiece P ν ν')}

/-- The rows of a map into the restriction. -/
def restrictionRow (g : Z ⟶ N) (i : Z.index) : N.rowModule.restrictScalars k :=
  ⟨GradedProjective.matrix g i, by
    show GradedProjective.matrix g i ᵥ* N.idem = GradedProjective.matrix g i
    exact congrFun (GradedProjective.matrix_mul_idem g) i⟩

lemma matrix_eq_sum (g : induceObj P Z ⟶ M) (i : Z.index) :
    GradedProjective.matrix g i =
      ∑ l, juxtapose P ν ν' (Z.idem i l) • GradedProjective.matrix g l := funext fun j => by
  have h := congrFun (congrFun (GradedProjective.idem_mul_matrix g) i) j
  rw [Finset.sum_apply]
  exact h.symm.trans (Matrix.mul_apply ..)

/-- The rows of a map out of an induced module. -/
def inductionRow (g : induceObj P Z ⟶ M) (i : Z.index) : restrictionModule M :=
  ⟨GradedProjective.matrix g i, mem_restrictionModule.2
    ⟨congrFun (GradedProjective.matrix_mul_idem g) i, fun j => by
      rw [matrix_eq_sum g i, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, concatUnit_mul_juxtapose]⟩⟩

include hsmul in
lemma sum_smul_symm_restrictionRow (g : Z ⟶ N) (i : Z.index) :
    (f.symm (restrictionRow g i)).1 =
      ∑ l, juxtapose P ν ν' (Z.idem i l) • (f.symm (restrictionRow g l)).1 := by
  let w : restrictionModule M :=
    ∑ l, ⟨_, juxtapose_smul_mem_restrictionModule (Z.idem i l) (f.symm (restrictionRow g l))⟩
  have hw : w.1 = ∑ l, juxtapose P ν ν' (Z.idem i l) • (f.symm (restrictionRow g l)).1 := by
    simp [w]
  have e : f w = restrictionRow g i := Subtype.ext <| by
    rw [map_sum_smul_eq f hsmul _ _ w hw]
    refine funext fun j => ?_
    simp only [f.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Matrix.mul_apply ..).symm.trans
      (congrFun (congrFun (GradedProjective.idem_mul_matrix g) i) j)
  rw [← e, f.symm_apply_apply, hw]

include hsmul in
lemma sum_smul_inductionRow (g : induceObj P Z ⟶ M) (i : Z.index) :
    (f (inductionRow g i)).1 = ∑ l, Z.idem i l • (f (inductionRow g l)).1 :=
  map_sum_smul_eq f hsmul _ _ _ (matrix_eq_sum g i)

include hdeg hsmul in
lemma symm_restrictionRow_mem_homSpace (g : Z ⟶ N) :
    (Matrix.of fun i => (f.symm (restrictionRow g i)).1) ∈
      GradedProjective.homSpace (induceObj P Z) M := by
  refine ⟨fun i j => ?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j =>
    congrFun (mem_restrictionModule.1 (f.symm (restrictionRow g i)).2).1 j⟩
  · have h : (f (f.symm (restrictionRow g i))).1 ∈ N.rowPiece (Z.deg i) := by
      rw [f.apply_symm_apply]
      exact fun l _ => GradedProjective.matrix_mem g i l
    exact (hdeg _ _).2 h j trivial
  · refine (Matrix.mul_apply ..).trans ?_
    exact ((congrFun (sum_smul_symm_restrictionRow f hsmul g i) j).trans
      (Finset.sum_apply ..)).symm

include hdeg hsmul in
lemma inductionRow_mem_homSpace (g : induceObj P Z ⟶ M) :
    (Matrix.of fun i => (f (inductionRow g i)).1) ∈ GradedProjective.homSpace Z N := by
  refine ⟨fun i j => (hdeg (inductionRow g i) (Z.deg i)).1
    (fun l _ => GradedProjective.matrix_mem g i l) j trivial, Matrix.ext fun i j => ?_,
    Matrix.ext fun i j => congrFun (f (inductionRow g i)).2 j⟩
  refine (Matrix.mul_apply ..).trans ?_
  exact ((congrFun (sum_smul_inductionRow f hsmul g i) j).trans (Finset.sum_apply ..)).symm

/-- Maps into the restriction of `M` are maps from the induced module into `M`. -/
def restrictionHomEquiv : (Z ⟶ N) ≃ₗ[k] (induceObj P Z ⟶ M) where
  toFun g := ⟨_, symm_restrictionRow_mem_homSpace f hdeg hsmul g⟩
  map_add' g g' := GradedProjective.hom_ext <| funext fun i =>
    congrArg Subtype.val (f.symm.map_add (restrictionRow g i) (restrictionRow g' i))
  map_smul' c g := GradedProjective.hom_ext <| funext fun i =>
    congrArg Subtype.val (f.symm.map_smul c (restrictionRow g i))
  invFun g := ⟨_, inductionRow_mem_homSpace f hdeg hsmul g⟩
  left_inv g := GradedProjective.hom_ext <| funext fun i =>
    congrArg Subtype.val (f.apply_symm_apply (restrictionRow g i))
  right_inv g := GradedProjective.hom_ext <| funext fun i =>
    congrArg Subtype.val (f.symm_apply_apply (inductionRow g i))

end adjunction

variable [Field k] {P : KLRParameters D k} {ν ν' : I →₀ ℕ}

/-- Induction is left adjoint to restriction, on graded dimensions. -/
theorem homRank_induceObj {M : Proj P (ν + ν')} {N : GradedProjective (tensorDegreePiece P ν ν')}
    (h : IsRestriction M N) (hb : ∃ b, ∀ n < b, tensorDegreePiece P ν ν' n = ⊥)
    (Z : GradedProjective (tensorDegreePiece P ν ν')) :
    GradedProjective.homRank hb Z N =
      GradedProjective.homRank (degreePiece_bddBelow P) (induceObj P Z) M := by
  obtain ⟨f, hdeg, hsmul⟩ := h
  ext n
  simp only [GradedProjective.coeff_homRank]
  exact congrArg Nat.cast (restrictionHomEquiv f hdeg hsmul
    (Z := (GradedProjective.shift n).obj Z)).finrank_eq

variable (P) in
/-- The bar involution respects induction products. -/
theorem bar_indProduct (x y : K0 P) :
    bar P (indProduct P x y) = indProduct P (bar P x) (bar P y) := by
  obtain ⟨c, rfl⟩ := wordsToK0_surjective (P := P) x
  obtain ⟨c', rfl⟩ := wordsToK0_surjective (P := P) y
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single v a =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single w b =>
      simp only [wordsToK0, Finsupp.linearCombination_single, bar_smul, map_smul,
        LinearMap.smul_apply, bar_of_seqModule, ← of_seqModule_append]

variable (P) in
/-- The form of `a ⊗ b` with elements of the tensor square. -/
def tensorPairing (a b : K0 P) :
    K0 P ⊗[LaurentPolynomial ℤ] K0 P →+ LaurentSeries ℚ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c => (AddMonoidHom.mulLeft (formRat P a c)).comp (formRat P b))
      fun c c' => AddMonoidHom.ext fun d => by simp [add_mul])
    fun p c d => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
        formRat_smul_right]
      ring

@[simp] lemma tensorPairing_tmul (a b c d : K0 P) :
    tensorPairing P a b (c ⊗ₜ d) = formRat P a c * formRat P b d := rfl

lemma tensorPairing_add_left (a a' b : K0 P) (t : K0 P ⊗[LaurentPolynomial ℤ] K0 P) :
    tensorPairing P (a + a') b t = tensorPairing P a b t + tensorPairing P a' b t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [add_mul]
  | add s t hs ht => simp only [map_add, hs, ht]; abel

lemma tensorPairing_add_right (a b b' : K0 P) (t : K0 P ⊗[LaurentPolynomial ℤ] K0 P) :
    tensorPairing P a (b + b') t = tensorPairing P a b t + tensorPairing P a b' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [mul_add]
  | add s t hs ht => simp only [map_add, hs, ht]; abel

variable (P ν ν') in
/-- The graded dimension of the maps from a class over `R(ν) ⊗ R(ν')`, with values in `ℚ((q))`. -/
def tensorHomRank : GradedProjective.K0 (tensorDegreePiece P ν ν') →+
    GradedProjective.K0 (tensorDegreePiece P ν ν') →+ LaurentSeries ℚ :=
  (AddMonoidHom.compHom ratCoefficients).comp (GradedProjective.K0.homRankHom
    (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P) (degreePiece_fg P)
      (degreePiece_bddBelow P))
    (tensorPiece_bddBelow (degreePiece_bddBelow P) (degreePiece_bddBelow P)))

open scoped Classical in
/-- The pairing with a product of classes of weights `ν` and `ν'` only sees that component. -/
theorem tensorPairing_of (X : Proj P ν) (Y : Proj P ν')
    (t : K0 P ⊗[LaurentPolynomial ℤ] K0 P) :
    tensorPairing P (K0.of P X) (K0.of P Y) t =
      tensorHomRank P ν ν' (GradedProjective.K0.of (GradedProjective.boxObj
        (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) X)
        (GradedProjective.dualObj (reflection P ν') (reflection_mem_degreePiece P) Y)))
        (tensorComponent P ν ν' t) := by
  set R := tensorHomRank P ν ν' (GradedProjective.K0.of (GradedProjective.boxObj
        (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) X)
        (GradedProjective.dualObj (reflection P ν') (reflection_mem_degreePiece P) Y))) with hR
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c d =>
    let mk := TensorProduct.mk (LaurentPolynomial ℤ) (K0 P) (K0 P)
    refine DFunLike.congr_fun (K0.addHom_ext P
      (f := (tensorPairing P (K0.of P X) (K0.of P Y)).comp (mk.flip d).toAddMonoidHom)
      (g := (R.comp (tensorComponent P ν ν').toAddMonoidHom).comp (mk.flip d).toAddMonoidHom)
      fun μ M₁ => ?_) c
    refine DFunLike.congr_fun (K0.addHom_ext P
      (f := (tensorPairing P (K0.of P X) (K0.of P Y)).comp (mk (K0.of P M₁)).toAddMonoidHom)
      (g := (R.comp (tensorComponent P ν ν').toAddMonoidHom).comp (mk (K0.of P M₁)).toAddMonoidHom)
      fun μ' M₂ => ?_) d
    show tensorPairing P (K0.of P X) (K0.of P Y) (K0.of P M₁ ⊗ₜ K0.of P M₂) =
      R (tensorComponent P ν ν' (K0.of P M₁ ⊗ₜ K0.of P M₂))
    rw [tensorPairing_tmul, tensorComponent, LinearMap.comp_apply, TensorProduct.map_tmul,
      formRat_apply, formRat_apply]
    rcases eq_or_ne ν μ with rfl | h
    · rcases eq_or_ne ν' μ' with rfl | h'
      · rw [form_of, form_of, K0.of, K0.of, DirectSum.component.lof_self,
          DirectSum.component.lof_self, GradedProjective.K0.tensorHom_tmul, hR]
        show _ = ratCoefficients (GradedProjective.K0.homRankHom _ _ (GradedProjective.K0.of _)
          (GradedProjective.K0.of _))
        rw [GradedProjective.K0.homRankHom_of, GradedProjective.homRank_boxObj
          (isInternal_degreePiece P _).submodule_iSupIndep
          (isInternal_degreePiece P _).submodule_iSupIndep (degreePiece_fg P)
          (degreePiece_bddBelow P) (degreePiece_fg P) (degreePiece_bddBelow P)]
        exact (HahnSeries.map_mul (Int.castRingHom ℚ).toNonUnitalRingHom).symm
      · rw [form_of_ne P h', show DirectSum.component (LaurentPolynomial ℤ) _ _ ν' (K0.of P M₂) = 0
          by simp [K0.of, DirectSum.component.of, h'.symm]]
        simp [show (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ) = 0 from map_zero ratCoefficients]
    · rw [form_of_ne P h, show DirectSum.component (LaurentPolynomial ℤ) _ _ ν (K0.of P M₁) = 0
        by simp [K0.of, DirectSum.component.of, h.symm]]
      simp [show (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ) = 0 from map_zero ratCoefficients]

open scoped Classical in
/-- The adjunction on classes: `(x * y, [M]) = (x ⊗ y, [Res M])`. -/
theorem tensorPairing_eq_formRat {M : Proj P (ν + ν')}
    {N : GradedProjective (tensorDegreePiece P ν ν')} (h : IsRestriction M N)
    {t : K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (ht : tensorComponent P ν ν' t = GradedProjective.K0.of N) (X : Proj P ν) (Y : Proj P ν') :
    tensorPairing P (K0.of P X) (K0.of P Y) t =
      formRat P (indProduct P (K0.of P X) (K0.of P Y)) (K0.of P M) := by
  rw [tensorPairing_of, ht, formRat_apply, indProduct_of]
  have e := bar_indProduct P (K0.of P X) (K0.of P Y)
  rw [bar_of, bar_of, indProduct_of, indProduct_of, bar_of] at e
  replace e := congrArg (fun z => GradedProjective.K0.homRankHom (degreePiece_fg P)
    (degreePiece_bddBelow P) (DirectSum.component (LaurentPolynomial ℤ) _ _ (ν + ν') z)
    (GradedProjective.K0.of M)) e
  simp only [K0.of, DirectSum.component.lof_self, GradedProjective.K0.homRankHom_of] at e
  show ratCoefficients (GradedProjective.K0.homRankHom _ _ (GradedProjective.K0.of _)
    (GradedProjective.K0.of _)) = _
  rw [GradedProjective.K0.homRankHom_of, homRank_induceObj h, form_of, e,
    GradedProjective.homRank_congr _ (induceBoxIso _ _) (Iso.refl M)]
  rfl

end Canon.KLR

end
