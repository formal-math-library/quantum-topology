import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages

/-!
# The invariant form of adjoint sections on a punctured disc

An invariant form on the Lie algebra gives a bilinear form on the adjoint sections of a torsor on a
punctured disc, with values in the functions: on the torsor it is the form of the coordinates.
Restriction of sections respects it, and in a trivialisation the sections of a basis have the
matrix of the form on the Lie algebra.

## Main definitions

* `SatakeTheory.discForm`: the form.

## Main results

* `SatakeTheory.discForm_comm`
* `SatakeTheory.discForm_pullback`
* `SatakeTheory.discForm_frameSection`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral WithConv
open AlgebraicGeometry.SchemeTorsor
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj Matrix TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Matrix

variable {V : FDComod.{u, u} k H} {n : ℕ} {b : Module.Basis (Fin n) k V}

/-- The points with values in an algebra keep an invariant form. -/
theorem toBilin'_coeff_mulVec {β : Matrix (Fin n) (Fin n) k}
    (hβ : (Matrix.of (FDComod.coeff V b)).transpose * β.map (algebraMap k H) *
      Matrix.of (FDComod.coeff V b) = β.map (algebraMap k H))
    {A : Type*} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (x y : Fin n → A) :
    Matrix.toBilin' (β.map (algebraMap k A)) ((Matrix.of (FDComod.coeff V b)).map g *ᵥ x)
        ((Matrix.of (FDComod.coeff V b)).map g *ᵥ y) =
      Matrix.toBilin' (β.map (algebraMap k A)) x y := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) H => M.map g) hβ
  simp only [Matrix.map_mul, Matrix.map_map,
    show g ∘ algebraMap k H = algebraMap k A from funext g.commutes] at h
  exact (LinearMap.congr_fun₂ (Matrix.toBilin'_comp (β.map (algebraMap k A))
    ((Matrix.of (FDComod.coeff V b)).map g) ((Matrix.of (FDComod.coeff V b)).map g)) x y).trans
      (congrArg (fun M => Matrix.toBilin' M x y) h)

/-- Maps of algebras commute with the form of a matrix over the field. -/
theorem map_toBilin' {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (φ : A →ₐ[k] A') (β : Matrix (Fin n) (Fin n) k) (x y : Fin n → A) :
    φ (Matrix.toBilin' (β.map (algebraMap k A)) x y) =
      Matrix.toBilin' (β.map (algebraMap k A')) (φ ∘ x) (φ ∘ y) := by
  simp [Matrix.toBilin'_apply]

/-- The coordinates of a vector of the basis moved by a point with values in an algebra. -/
theorem coords_coefficientTwist {A : Type u} [CommRing A] [Algebra k A]
    (φ : WithConv (H →ₐ[k] A)) (i j : Fin n) :
    TensorProduct.equivFinsuppOfBasisRight b
        (LanglandsTheory.coefficientTwist V φ ((1 : A) ⊗ₜ[k] b j)) i =
      φ.ofConv (FDComod.coeff V b i j) := by
  rw [LanglandsTheory.coefficientTwist_tmul, FDComod.coact_basis]
  simp [Finsupp.single_apply]

end Matrix

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  (P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D)))
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}

/-- The functions on the disc as functions on the torsor. -/
def discToTotal : functionsFunctor.obj D →ₐ[k]
    totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ :=
  (baseMap (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤).comp
    (toSpecSections (functionsFunctor.obj D))

/-- They are the global functions on the disc, pulled back. -/
theorem discToTotal_apply (c : functionsFunctor.obj D) :
    discToTotal P c = (P.proj.left.app ⊤).hom (DiscSections.globalHom D c) :=
  baseMap_apply (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ _

/-- Functions on the disc embed in those on the torsor. -/
theorem discToTotal_injective : Function.Injective (discToTotal P) := fun c c' h => by
  rw [discToTotal_apply, discToTotal_apply] at h
  rw [← globalInv_globalHom c, ← globalInv_globalHom c', toTotal_injective P h]

/-- Invariant functions on the torsor come from functions on the disc. -/
theorem exists_discToTotal
    {a : totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤}
    (ha : projMap (H := H) (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ a =
      actMap (testScheme (functionsFunctor.obj D)).hom P.proj.left P.schemeAct
        P.schemeAct_proj ⊤ a) :
    ∃ r, discToTotal P r = a := by
  obtain ⟨r, hr, -⟩ := LanglandsTheory.DiscSections.existsUnique_toTotal_of_invariant P a ha
  exact ⟨globalInv D r, (discToTotal_apply P _).trans
    ((congrArg (P.proj.left.app ⊤).hom (globalHom_globalInv r)).trans hr)⟩

/-- Restriction of functions on the disc and on the torsor. -/
theorem totalMap_discToTotal {f : D ⟶ D'} (e : MapOver (testHom (functionsFunctor.map f)) P' P)
    (c : functionsFunctor.obj D) :
    DiscSections.totalMap e (discToTotal P c) =
      discToTotal P' ((functionsFunctor.map f).hom c) := by
  rw [discToTotal_apply, discToTotal_apply]
  refine (totalPullback_app _ _ _ _ _ _ _ _ ⊤ _).trans (congrArg (P'.proj.left.app ⊤).hom ?_)
  exact (congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (functionsFunctor.map f).hom.toRingHom))).symm

variable [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (adjointComodule k H))

/-- The coordinates of an adjoint section as functions on the torsor. -/
def discCoord (s : DiscSections D P) :
    Fin n → totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ :=
  fun i => sectionCoord P b i (toGlobal s)

/-- The coordinates of a sum. -/
theorem discCoord_add (s t : DiscSections D P) :
    discCoord P b (s + t) = discCoord P b s + discCoord P b t :=
  funext fun i => map_add (sectionCoord P b i) (toGlobal s) (toGlobal t)

/-- The coordinates of a multiple. -/
theorem discCoord_smul (c : functionsFunctor.obj D) (s : DiscSections D P) :
    discCoord P b (c • s) = discToTotal P c • discCoord P b s :=
  funext fun i => (sectionCoord_smul P b i (DiscSections.globalHom D c) (toGlobal s)).trans
    (congrArg (· * _) (discToTotal_apply P c).symm)

/-- The coordinates of a restricted section. -/
theorem discCoord_pullback {f : D ⟶ D'} (e : MapOver (testHom (functionsFunctor.map f)) P' P)
    (s : DiscSections D P) :
    discCoord P' b (DiscSections.pullback f e s) = DiscSections.totalMap e ∘ discCoord P b s :=
  funext fun i => coords_rTensor _ b (DiscSections.totalMap e).toLinearMap s.val i

variable {β : Matrix (Fin n) (Fin n) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

include hβ in
/-- The form of the coordinates of two sections is a function on the disc. -/
theorem exists_toBilin'_discCoord (s t : DiscSections D P) :
    ∃ r, discToTotal P r =
      Matrix.toBilin' (β.map (algebraMap k _)) (discCoord P b s) (discCoord P b t) := by
  have h : ∀ s : DiscSections D P, projMap (H := H) _ P.proj.left ⊤ ∘ discCoord P b s =
      (Matrix.of (FDComod.coeff (adjointComodule k H) b)).map (groupMap _ P.proj.left ⊤) *ᵥ
        (actMap _ P.proj.left P.schemeAct P.schemeAct_proj ⊤ ∘ discCoord P b s) := fun s =>
    funext fun i => (projMap_sectionCoord P b i (toGlobal s)).trans
      (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine exists_discToTotal P ?_
  rw [map_toBilin', map_toBilin', h, h, toBilin'_coeff_mulVec hβ]

/-- The function on the disc under the form of the coordinates. -/
def discFormValue (s t : DiscSections D P) : functionsFunctor.obj D :=
  (exists_toBilin'_discCoord P b hβ s t).choose

/-- The defining property of that function. -/
theorem discToTotal_discFormValue (s t : DiscSections D P) :
    discToTotal P (discFormValue P b hβ s t) =
      Matrix.toBilin' (β.map (algebraMap k _)) (discCoord P b s) (discCoord P b t) :=
  (exists_toBilin'_discCoord P b hβ s t).choose_spec

/-- **The invariant form of adjoint sections**: on the torsor it is the form of the coordinates. -/
def discForm : LinearMap.BilinForm (functionsFunctor.obj D : Type u) (DiscSections D P) :=
  LinearMap.mk₂ _ (discFormValue P b hβ)
    (fun s s' t => discToTotal_injective P <| by
      simp only [discToTotal_discFormValue, map_add, discCoord_add, LinearMap.add_apply])
    (fun c s t => discToTotal_injective P <| by
      simp only [discToTotal_discFormValue, map_smul, discCoord_smul, LinearMap.smul_apply,
        smul_eq_mul, map_mul])
    (fun s t t' => discToTotal_injective P <| by
      simp only [discToTotal_discFormValue, map_add, discCoord_add])
    (fun c s t => discToTotal_injective P <| by
      simp only [discToTotal_discFormValue, map_smul, discCoord_smul, smul_eq_mul, map_mul])

/-- On the torsor the form is the form of the coordinates. -/
theorem discToTotal_discForm (s t : DiscSections D P) :
    discToTotal P (discForm P b hβ s t) =
      Matrix.toBilin' (β.map (algebraMap k _)) (discCoord P b s) (discCoord P b t) :=
  discToTotal_discFormValue P b hβ s t

/-- The form of a symmetric matrix is symmetric. -/
theorem discForm_comm (hsymm : β.IsSymm) (s t : DiscSections D P) :
    discForm P b hβ s t = discForm P b hβ t s := by
  refine discToTotal_injective P ?_
  rw [discToTotal_discForm, discToTotal_discForm, Matrix.toBilin'_apply', Matrix.toBilin'_apply',
    Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, (hsymm.map _).eq]

/-- **Restriction of sections respects the form.** -/
theorem discForm_pullback {f : D ⟶ D'} (e : MapOver (testHom (functionsFunctor.map f)) P' P)
    (s t : DiscSections D P) :
    discForm P' b hβ (DiscSections.pullback f e s) (DiscSections.pullback f e t) =
      (functionsFunctor.map f).hom (discForm P b hβ s t) := by
  refine discToTotal_injective P' ?_
  rw [← totalMap_discToTotal P e, discToTotal_discForm, discToTotal_discForm, map_toBilin',
    discCoord_pullback, discCoord_pullback]

variable (γ : P.tot ⟶ hopfGroup k H)
  (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H))

/-- The coordinates of the section of a vector of the basis in a trivialisation. -/
theorem discCoord_frameSection (j : Fin n) :
    discCoord P b (LanglandsTheory.DiscSections.frameSection γ hγ (b j)) =
      (Matrix.of (FDComod.coeff (adjointComodule k H) b)).map
        (LanglandsTheory.DiscSections.coordinateInv γ).ofConv *ᵥ Pi.single j 1 := by
  funext i
  rw [Matrix.mulVec_single_one]
  exact coords_coefficientTwist (LanglandsTheory.DiscSections.coordinateInv γ) i j

/-- **The form of the sections of a basis in a trivialisation** is the form of the basis. -/
theorem discForm_frameSection (i j : Fin n) :
    discForm P b hβ (LanglandsTheory.DiscSections.frameSection γ hγ (b i))
        (LanglandsTheory.DiscSections.frameSection γ hγ (b j)) = algebraMap k _ (β i j) := by
  refine discToTotal_injective P ?_
  rw [discToTotal_discForm, discCoord_frameSection, discCoord_frameSection,
    toBilin'_coeff_mulVec hβ, Matrix.toBilin'_single, Matrix.map_apply, AlgHom.commutes]

end SatakeTheory
