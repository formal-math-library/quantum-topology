import Canon.AlgebraicGeometry.Brauer.Azumaya
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf AlgebraicGeometry

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Brauer.Azumaya

variable (X : Scheme.{u}) (n : Type) [Fintype n] [DecidableEq n]

/-- Families of functions indexed by a type `κ` glue uniquely, coordinatewise. -/
theorem existsUnique_gluing_pi {κ : Type} {ι : Type u} (U : ι → X.Opens)
    (sf : ∀ i, κ → Γ(X, U i))
    (h : ∀ i j k, X.presheaf.map (Opens.infLELeft (U i) (U j)).op (sf i k) =
      X.presheaf.map (Opens.infLERight (U i) (U j)).op (sf j k)) :
    ∃! s : κ → Γ(X, iSup U), ∀ i k, X.presheaf.map (Opens.leSupr U i).op (s k) = sf i k := by
  have hk := fun k => X.sheaf.existsUnique_gluing U (fun i => sf i k) fun i j => h i j k
  choose s hs hu using hk
  exact ⟨s, fun i k => hs k i, fun t ht => funext fun k => hu k (t k) fun i => ht i k⟩

/-- The presheaf of matrix rings `U ↦ M_n(Γ(U, 𝒪_X))`. -/
def matrixPresheaf : TopCat.Presheaf RingCat.{u} X.toTopCat where
  obj U := RingCat.of (Matrix n n (X.presheaf.obj U))
  map f := RingCat.ofHom (X.presheaf.map f).hom.mapMatrix
  map_id U := by
    ext1
    ext M i j
    simp
  map_comp f g := by
    ext1
    ext M i j
    simp

/-- `U ↦ M_n(Γ(U, 𝒪_X))` is a sheaf: matrices glue entrywise. -/
theorem matrixPresheaf_isSheaf : (matrixPresheaf X n).IsSheaf := by
  rw [isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨s, hs, hu⟩ := existsUnique_gluing_pi X U (κ := n × n) (fun i k => sf i k.1 k.2)
    fun i j k => congrFun (congrFun (hsf i j) k.1) k.2
  refine ⟨Matrix.of fun a b => s (a, b), fun i => ?_, fun t ht => ?_⟩
  · exact Matrix.ext fun a b => hs i (a, b)
  · exact Matrix.ext fun a b => congrFun (hu (fun k => t k.1 k.2) fun i k =>
      congrFun (congrFun (ht i) k.1) k.2) (a, b)

/-- A ring map commutes with scalar matrices. -/
theorem map_algebraMap_matrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    (algebraMap R (Matrix n n R) c).map φ = algebraMap S (Matrix n n S) (φ c) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

/-- The matrix algebra `M_n(𝒪_X)` as an `𝒪_X`-algebra: scalar matrices are central. -/
def matrixAlgebra : X.OAlgebra where
  sheaf := ⟨matrixPresheaf X n, matrixPresheaf_isSheaf X n⟩
  structureMap := ⟨{
    app := fun U => RingCat.ofHom (algebraMap (X.presheaf.obj U) (Matrix n n (X.presheaf.obj U)))
    naturality := fun U V f => by
      ext1
      ext c
      exact (map_algebraMap_matrix n (X.presheaf.map f).hom c).symm }⟩
  central U c a := Algebra.commutes (R := Γ(X, U)) (A := Matrix n n Γ(X, U)) c a

/-- The free presheaf of `𝒪_X`-modules `U ↦ Γ(U, 𝒪_X)^n`. -/
def freePresheaf : PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (n → X.ringCatSheaf.obj.obj U)
  map {U V} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (X.ringCatSheaf.obj.obj V) (n → X.ringCatSheaf.obj.obj V)))
    { toFun := fun x k => X.presheaf.map f (x k)
      map_add' := fun x y => funext fun k => map_add _ _ _
      map_smul' := fun c x => funext fun k => map_mul _ _ _ }

/-- The free `𝒪_X`-module `𝒪_X^n`: sections glue coordinatewise. -/
def freeModule : X.Modules where
  val := freePresheaf X n
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (X := X.toTopCat) (freePresheaf X n).presheaf
    rw [isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    obtain ⟨s, hs, hu⟩ := existsUnique_gluing_pi X U (κ := n) sf fun i j k => congrFun (hsf i j) k
    have hmap : ∀ {V W : X.Opens} (f : W ⟶ V) (x : n → Γ(X, V)),
        (freePresheaf X n).presheaf.map f.op x = fun k => X.presheaf.map f.op (x k) :=
      fun _ _ => rfl
    exact ⟨s, fun i => funext fun k => hs i k, fun t ht => hu t fun i k => congrFun (ht i) k⟩

/-- `M_n(𝒪_X) = End_{𝒪_X}(𝒪_X^n)`: a matrix acts on column vectors of functions, and on every open
this is Mathlib's `Matrix.toLinAlgEquiv'`. -/
def matrixEndomorphismAction : (matrixAlgebra X n).EndomorphismAction (freeModule X n) where
  act U :=
    { toRingHom := (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).toRingHom
      commutes' := fun c => (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).commutes c }
  act_res _ a x := funext fun k => RingHom.map_mulVec _ a x k
  bijective U := (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).bijective

/-- `𝒪_X ⊗_{𝒪_X} M_n(𝒪_X) = M_n(𝒪_X)`, by `c ⊗ M ↦ c • M`. -/
def unitMatrixTensorStructure :
    (Scheme.OAlgebra.unit X).TensorStructure (matrixAlgebra X n) (matrixAlgebra X n) where
  inl U :=
    { toRingHom := ((matrixAlgebra X n).structureMap.hom.app (op U)).hom
      commutes' := fun _ => rfl }
  inr U := AlgHom.id _ _
  commute U a b := (matrixAlgebra X n).central U a b
  inl_res {U V} h a := map_algebraMap_matrix n (X.presheaf.map (homOfLE h).op).hom (R := Γ(X, U)) a
  inr_res _ _ := rfl
  bijective U := by
    change Function.Bijective (Algebra.TensorProduct.lift
      (Algebra.ofId Γ(X, U) ((matrixAlgebra X n).sections U))
      (AlgHom.id Γ(X, U) ((matrixAlgebra X n).sections U)) fun a b => Algebra.commutes a b)
    have h : Algebra.TensorProduct.lift (Algebra.ofId Γ(X, U) ((matrixAlgebra X n).sections U))
        (AlgHom.id Γ(X, U) ((matrixAlgebra X n).sections U)) (fun a b => Algebra.commutes a b) =
        (Algebra.TensorProduct.lid Γ(X, U) ((matrixAlgebra X n).sections U)).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b =>
        (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans (Algebra.smul_def a b).symm
    rw [h]
    exact (Algebra.TensorProduct.lid Γ(X, U) ((matrixAlgebra X n).sections U)).bijective

/-- On every affine open `U`, `M_n(Γ(U, 𝒪_X))` is an Azumaya `Γ(U, 𝒪_X)`-algebra (`n` nonempty). -/
theorem isAzumaya_matrixAlgebra_sections [Nonempty n] (U : X.affineOpens) :
    IsAzumaya Γ(X, U) ((matrixAlgebra X n).sections U) :=
  have : IsAzumaya Γ(X, U) (Matrix n n Γ(X, U)) := IsAzumaya.matrix _ _
  IsAzumaya.of_AlgEquiv Γ(X, U) (Matrix n n Γ(X, U)) ((matrixAlgebra X n).sections U)
    (AlgEquiv.ofRingEquiv (f := (RingEquiv.refl (Matrix n n Γ(X, U)) :
      Matrix n n Γ(X, U) ≃+* (matrixAlgebra X n).sections U)) fun _ => rfl)

/-- The `2 × 2` matrix algebra `M_2(𝒪_{Spec ℤ})` as an `𝒪_{Spec ℤ}`-algebra. -/
def m2Alg : (Spec (CommRingCat.of ℤ)).OAlgebra := matrixAlgebra _ (Fin 2)

/-- `M_2(𝒪_{Spec ℤ}) = End_{𝒪}(𝒪_{Spec ℤ}^2)`, the endomorphism algebra of the free module of
rank `2`. -/
def m2End : m2Alg.EndomorphismAction (freeModule (Spec (CommRingCat.of ℤ)) (Fin 2)) :=
  matrixEndomorphismAction _ _

/-- `𝒪_{Spec ℤ} ⊗ M_2(𝒪_{Spec ℤ}) = M_2(𝒪_{Spec ℤ})`, which makes `M_2(𝒪)` similar to `𝒪`. -/
def m2Tensor : (Scheme.OAlgebra.unit (Spec (CommRingCat.of ℤ))).TensorStructure m2Alg m2Alg :=
  unitMatrixTensorStructure _ _

/-- The global sections of `M_2(𝒪_{Spec ℤ})` do not commute: the model is not a sheaf of commutative
rings. -/
theorem m2Alg_not_commutative :
    ∃ a b : m2Alg.sections ⊤, a * b ≠ b * a := by
  have : Nontrivial Γ(Spec (CommRingCat.of ℤ), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  let R := Γ(Spec (CommRingCat.of ℤ), ⊤)
  refine ⟨(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) R), (Matrix.single 1 0 1 : Matrix _ _ R),
    fun h => ?_⟩
  have h00 : (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (Matrix.single 1 0 1 * Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) R) 0 0 :=
    congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- The base `Spec ℝ`. -/
abbrev specR : Scheme.{0} := Spec (CommRingCat.of ℝ)

/-- The `ℤ/2ℤ`-torsor `Spec ℂ` over `Spec ℝ`. -/
abbrev specC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The structure morphism `Spec ℂ ⟶ Spec ℝ`. -/
def specCToR : specC ⟶ specR := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- Complex conjugation as a morphism of commutative rings. -/
def conjHom : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (starRingEnd ℂ)

theorem conjHom_comp_conjHom : conjHom ≫ conjHom = 𝟙 _ := by
  ext z
  simp [conjHom]

/-- Complex conjugation as an automorphism of `Spec ℂ`, the generator of `Gal(ℂ/ℝ)`. -/
def conjAut : Aut specC where
  hom := Spec.map conjHom
  inv := Spec.map conjHom
  hom_inv_id := by rw [← Spec.map_comp, conjHom_comp_conjHom, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, conjHom_comp_conjHom, Spec.map_id]

/-- Conjugation is an automorphism over `Spec ℝ`. -/
theorem conjAut_comp : conjAut.hom ≫ specCToR = specCToR := by
  change Spec.map conjHom ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext r
  simp [conjHom]

/-- Conjugation has order dividing `2`. -/
theorem conjAut_sq : conjAut ^ 2 = 1 :=
  Iso.ext (by
    rw [pow_two, Aut.Aut_mul_def]
    change Spec.map conjHom ≫ Spec.map conjHom = 𝟙 _
    rw [← Spec.map_comp, conjHom_comp_conjHom, Spec.map_id])

/-- `Spec ℝ` has one point, so its only opens are `⊥` and `⊤`. -/
theorem specR_opens_eq_bot_or_top (U : specR.Opens) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (U : Set specR).Nonempty
  · right
    obtain ⟨p, hp⟩ := h
    ext q
    have : p = q := Subsingleton.elim (α := PrimeSpectrum ℝ) p q
    simp [← this, hp]
  · left
    ext q
    simp only [Set.not_nonempty_iff_eq_empty] at h
    simp [h]

/-- `Γ(Spec ℝ, ⊤) ≅ ℝ`. -/
def eR : Γ(specR, ⊤) ≃+* ℝ := (Scheme.ΓSpecIso (CommRingCat.of ℝ)).commRingCatIsoToRingEquiv

/-- `Γ(Spec ℂ, ⊤) ≅ ℂ`. -/
def eC : Γ(specC, ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv

theorem eC_specCToR (c : Γ(specR, ⊤)) : eC (specCToR.appTop c) = algebraMap ℝ ℂ (eR c) := by
  change ((Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom c = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

theorem eC_conjAut (ℓ : Γ(specC, ⊤)) : eC ((Spec.map conjHom).appTop ℓ) = starRingEnd ℂ (eC ℓ) := by
  change ((Spec.map conjHom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom ℓ = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- `ℂ → M_2(ℝ)`, `z ↦ [[re z, -im z], [im z, re z]]`, multiplication by `z` in the basis `1, i`. -/
def cMat : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (Algebra.leftMulMatrix Complex.basisOneI).toRingHom

theorem cMat_apply (z : ℂ) : cMat z = !![z.re, -z.im; z.im, z.re] :=
  Algebra.leftMulMatrix_complex z

/-- The reflection `x = diag(1, -1)`. -/
def xR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem xR_mul_cMat (z : ℂ) : xR * cMat z = cMat (starRingEnd ℂ z) * xR := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xR, cMat_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem xR_sq : xR ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xR, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(z₀, z₁) ↦ z₀ + z₁ x` in `M_2(ℝ)`. -/
def cycSum (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ := ∑ i, cMat (z i) * xR ^ (i : ℕ)

/-- `ℂ ⊕ ℂ x = M_2(ℝ)`: `1, x` is a basis of `M_2(ℝ)` over `ℂ`. -/
theorem cycSum_bijective : Function.Bijective cycSum := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun M =>
    ![⟨(M 0 0 + M 1 1) / 2, (M 1 0 - M 0 1) / 2⟩, ⟨(M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2⟩],
    fun z => ?_, fun M => ?_⟩
  · funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [cycSum, cMat_apply, xR, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycSum, cMat_apply, xR, Fin.sum_univ_two] <;> ring

/-- The algebra `M_2(𝒪_{Spec ℝ})`. -/
abbrev m2RealAlg : specR.OAlgebra := matrixAlgebra specR (Fin 2)

instance subsingleton_m2RealAlg_sections_bot : Subsingleton (m2RealAlg.sections ⊥) :=
  inferInstanceAs (Subsingleton (Fin 2 → Fin 2 → Γ(specR, ⊥)))

/-- The zero ring map into a subsingleton ring. -/
def toSubsingletonHom (S T : Type*) [Semiring S] [Semiring T] [Subsingleton T] : S →+* T where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

/-- The embedding `ℂ → M_2(ℝ)` on global sections. -/
def embTop : Γ(specC, ⊤) →+* m2RealAlg.sections ⊤ :=
  eR.symm.toRingHom.mapMatrix.comp (cMat.comp eC.toRingHom)

/-- The embedding `Γ(Spec ℂ, f⁻¹U) → M_2(Γ(Spec ℝ, U))`: `embTop` on `⊤`, zero on `⊥`. -/
def emb (U : specR.Opens) : Γ(specC, specCToR ⁻¹ᵁ U) →+* m2RealAlg.sections U := by
  classical
  exact if h : U = ⊤ then by subst h; exact embTop else
    haveI : Subsingleton (m2RealAlg.sections U) := by
      rcases specR_opens_eq_bot_or_top U with rfl | rfl
      · infer_instance
      · exact absurd rfl h
    toSubsingletonHom _ _

theorem emb_top : emb ⊤ = embTop := by
  unfold emb
  exact dif_pos rfl

/-- The global section `x = diag(1, -1)`. -/
def xTop : m2RealAlg.sections ⊤ := eR.symm.toRingHom.mapMatrix xR

theorem appLE_top_top (g : specC ⟶ specC) (e : (⊤ : specC.Opens) ≤ g ⁻¹ᵁ ⊤)
    (ℓ : Γ(specC, ⊤)) : g.appLE ⊤ ⊤ e ℓ = g.appTop ℓ := by
  change ((g.app ⊤ ≫ specC.presheaf.map (𝟙 (op (g ⁻¹ᵁ ⊤)))).hom ℓ : Γ(specC, g ⁻¹ᵁ ⊤)) =
    (g.app ⊤ ≫ 𝟙 _).hom ℓ
  rw [CategoryTheory.Functor.map_id]

theorem xTop_mul (ℓ : Γ(specC, ⊤)) (e : (⊤ : specC.Opens) ≤ Spec.map conjHom ⁻¹ᵁ ⊤) :
    eR.symm.toRingHom.mapMatrix xR * eR.symm.toRingHom.mapMatrix (cMat (eC ℓ)) =
      eR.symm.toRingHom.mapMatrix (cMat (eC ((Spec.map conjHom).appLE ⊤ ⊤ e ℓ))) *
        eR.symm.toRingHom.mapMatrix xR := by
  rw [appLE_top_top, eC_conjAut, ← map_mul, ← map_mul, xR_mul_cMat]

theorem xTop_sq : (eR.symm.toRingHom.mapMatrix xR) ^ 2 = 1 := by
  rw [← map_pow, xR_sq, map_one]

theorem m2RealAlg_res_top (h : (⊤ : specR.Opens) ≤ ⊤) (a : m2RealAlg.sections ⊤) :
    m2RealAlg.res h a = a := by
  change a.map (specR.presheaf.map (homOfLE h).op).hom = a
  rw [show homOfLE h = 𝟙 _ from rfl]
  ext i j
  rfl

/-- The split cyclic algebra `(ℂ/ℝ, conj, 1) = ℂ ⊕ ℂ x` with `x z = z̄ x`, `x² = 1`, identified with
`M_2(𝒪_{Spec ℝ})` over the Galois `ℤ/2ℤ`-torsor `Spec ℂ → Spec ℝ`:
`z ↦ [[re z, -im z], [im z, re z]]`, `x = diag(1, -1)`. See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group
(cyclic algebra over a scheme, `n = 2`, `a = 1`). Catalogue: nt-con-cyclic-algebra-3. -/
def cyclicM2 :
    m2RealAlg.CyclicStructure specCToR conjAut conjAut_comp 2 conjAut_sq 1 where
  emb := emb
  emb_app U c := by
    rcases specR_opens_eq_bot_or_top U with rfl | rfl
    · exact Subsingleton.elim _ _
    · rw [emb_top]
      change eR.symm.toRingHom.mapMatrix (cMat (eC (specCToR.appTop c))) =
        algebraMap Γ(specR, ⊤) (Matrix (Fin 2) (Fin 2) Γ(specR, ⊤)) c
      rw [eC_specCToR]
      change eR.symm.toRingHom.mapMatrix (Algebra.leftMulMatrix Complex.basisOneI
        (algebraMap ℝ ℂ (eR c))) = _
      rw [AlgHom.commutes, RingHom.mapMatrix_apply, map_algebraMap_matrix]
      simp
  emb_res {U V} h ℓ := by
    rcases specR_opens_eq_bot_or_top V with rfl | rfl
    · exact Subsingleton.elim _ _
    · obtain rfl : U = ⊤ := top_le_iff.1 h
      rw [m2RealAlg_res_top, emb_top]
      congr 1
  x := xTop
  x_mul U ℓ := by
    rcases specR_opens_eq_bot_or_top U with rfl | rfl
    · exact Subsingleton.elim _ _
    · rw [m2RealAlg_res_top, emb_top]
      exact xTop_mul ℓ _
  x_pow := by
    rw [Units.val_one, map_one]
    exact xTop_sq
  bijective U := by
    obtain ⟨U, hU⟩ := U
    rcases specR_opens_eq_bot_or_top U with rfl | rfl
    · have : Subsingleton Γ(specC, specCToR ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(specC, ⊥))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · change Function.Bijective fun ℓ : Fin 2 → Γ(specC, ⊤) =>
        ∑ i : Fin 2, emb ⊤ (ℓ i) * m2RealAlg.res le_top xTop ^ (i : ℕ)
      have e : (fun ℓ : Fin 2 → Γ(specC, ⊤) =>
          ∑ i : Fin 2, emb ⊤ (ℓ i) * m2RealAlg.res le_top xTop ^ (i : ℕ)) =
          fun ℓ => eR.symm.toRingHom.mapMatrix (cycSum fun i => eC (ℓ i)) := by
        funext ℓ
        rw [m2RealAlg_res_top, emb_top]
        simp only [cycSum, map_sum, map_mul, map_pow]
        rfl
      refine (congrArg Function.Bijective e).mpr ?_
      exact (RingEquiv.mapMatrix (m := Fin 2) eR.symm).bijective.comp
        (cycSum_bijective.comp eC.bijective.comp_left)

end NT.Witnesses.AlgebraicGeometry.Brauer.Azumaya
