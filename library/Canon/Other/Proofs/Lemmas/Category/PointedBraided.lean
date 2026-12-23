import Canon.Other.Proofs.Category.Pointed.Braided
import Canon.Other.Proofs.Lemmas.Category.GradedVect
import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace

/-!
# The invariants of a pointed braided category

In `PointedBraided β` the simple objects are the lines `single β g`. Their dimensions are `1`,
their twists `β g g`, and the double braiding of two of them is `β g h * β h g`.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.PointedBraided

open GradedVect (matrix)

section Line

variable {k : Type v} [CommRing k] {A : Type u}

/-- The entry of a composite through an object with a single basis vector. -/
theorem matrix_comp_line {X Y Z : GradedVect k A} (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y.Index)
    (hy : ∀ y', y' = y) (s : X.Index) (t : Z.Index) :
    matrix (f ≫ g) s t = matrix f s y * matrix g y t := by
  rw [GradedVect.matrix_comp, Matrix.mul_apply]
  exact Finset.sum_eq_single y (fun b _ hb => absurd (hy b) hb) (by simp)

end Line

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- The lines split the category. -/
theorem isSplittingFamily_single :
    IsSplittingFamily k (single β : A → PointedBraided β) :=
  GradedVect.isSplittingFamily_single (k := k) (ι := A)

instance simple_single (g : A) : Simple (single β g) :=
  (isSplittingFamily_single β).simple g

instance hasScalarEnd_single (g : A) : HasScalarEnd_o k (single β g) :=
  HasScalarEnd_o.of_finrank k ((isSplittingFamily_single β).finrank_end_eq_one g)

instance hasScalarEnd_simple (X : PointedBraided β) [Simple X] : HasScalarEnd_o k X := by
  obtain ⟨g, ⟨e⟩⟩ := (isSplittingFamily_single β).exists_iso_of_simple X
  refine HasScalarEnd_o.of_finrank k ?_
  rw [(Linear.homCongr k e e).finrank_eq]
  exact (isSplittingFamily_single β).finrank_end_eq_one g

/-- The simple class of the line in degree `g`. -/
noncomputable def simpleClass (g : A) : SimpleClass (PointedBraided β) :=
  SimpleClass.mk (single β g)

/-- The simple classes of a pointed braided category are the elements of the group. -/
theorem bijective_simpleClass : Function.Bijective (simpleClass β) :=
  GradedVect.bijective_simpleClassSingle (k := k) (ι := A)

instance finite_simpleClass [Finite A] : Finite (SimpleClass (PointedBraided β)) :=
  Finite.of_surjective _ (bijective_simpleClass β).2

/-- A representative of the class of a line is isomorphic to it. -/
noncomputable def repIso (g : A) : (simpleClass β g).rep ≅ single β g :=
  (SimpleClass.rep_mk (single β g)).some

/-- The product of two lines is the line in the product degree. -/
noncomputable def tensorSingleIso (g h : A) :
    single β g ⊗ single β h ≅ single β (g * h) :=
  VecG.tensorδIso (1 : ThreeCocycle A kˣ) g h

/-- The double braiding of two lines is a scalar. -/
theorem monodromy_single (g h : A) :
    (β_ (single β g) (single β h)).hom ≫ (β_ (single β h) (single β g)).hom =
      ((β g h * β h g : kˣ) : k) • 𝟙 (single β g ⊗ single β h) := by
  classical
  let X : GradedVect k A := GradedVect.single g
  let Y : GradedVect k A := GradedVect.single h
  show (braiding β X Y).hom ≫ (braiding β Y X).hom =
    ((β g h * β h g : kˣ) : k) • 𝟙 (VecG.tensorObj X Y)
  ext s t
  obtain ⟨⟨⟩, ⟨⟩⟩ := s
  obtain ⟨⟨⟩, ⟨⟩⟩ := t
  refine (VecG.monomialIso_comp_apply _ _ _).trans ?_
  simp only [braiding, VecG.monomialIso, VecG.matrix_monomial, GradedVect.matrix_smul,
    GradedVect.matrix_id]
  simp [X, Y]

/-- The twist of a line is the value of the quadratic form. -/
theorem twist_single (g : A) :
    (RibbonCategory.twist (single β g)).hom = ((β g g : kˣ) : k) • 𝟙 (single β g) := by
  classical
  let X : GradedVect k A := GradedVect.single g
  show (twist β X).hom = ((β g g : kˣ) : k) • 𝟙 X
  ext ⟨⟩ ⟨⟩
  simp only [twist, VecG.monomialIso, VecG.matrix_monomial, GradedVect.matrix_smul,
    GradedVect.matrix_id]
  simp [X]

theorem matrix_coev_line {X Y : GradedVect k A} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) (u : (VecG.unitObj : GradedVect k A).Index)
    (p : X.Index) : matrix (VecG.coev e he) u (p, e p) = 1 := by
  classical
  simp [VecG.coev]

theorem matrix_ev_line {X Y : GradedVect k A} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = (X.degree s)⁻¹) (u : (VecG.unitObj : GradedVect k A).Index)
    (p : X.Index) :
    matrix (VecG.ev (1 : ThreeCocycle A kˣ) e he) (e p, p) u = 1 := by
  classical
  simp [VecG.ev]

/-- The Drinfeld morphism of a line of degree `g` is the scalar `β g g⁻¹`. -/
theorem matrix_drinfeldMorphism_single (g : A) :
    matrix (drinfeldMorphism (single β g)) PUnit.unit PUnit.unit = ((β g g⁻¹ : kˣ) : k) := by
  classical
  let X : PointedBraided β := single β g
  refine (matrix_comp_line (k := k) _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl) _ _).trans ?_
  refine (congrArg (_ * ·) (matrix_comp_line (k := k) _ _
    (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl) _ _)).trans ?_
  refine (congrArg (fun x => _ * (_ * x)) (matrix_comp_line (k := k) _ _
    ((PUnit.unit, PUnit.unit), PUnit.unit) (fun _ => rfl) _ _)).trans ?_
  refine (congrArg (fun x => _ * (_ * (_ * x))) (matrix_comp_line (k := k) _ _
    ((PUnit.unit, PUnit.unit), PUnit.unit) (fun _ => rfl) _ _)).trans ?_
  refine (congrArg (fun x => _ * (_ * (_ * (_ * x)))) (matrix_comp_line (k := k) _ _
    (PUnit.unit, PUnit.unit) (fun _ => rfl) _ _)).trans ?_
  have hinv : ∀ {P Q : GradedVect k A} (e : P.Index ≃ Q.Index) (he) (t : Q.Index) (s : P.Index),
      e.symm t = s → matrix (VecG.monomialIso e he fun _ => 1).inv t s = 1 := by
    intro P Q e he t s hs
    simp [VecG.monomialIso, VecG.matrix_monomial, hs]
  let D : GradedVect k A := GradedVect.single g⁻¹
  let DD : GradedVect k A := GradedVect.single (g⁻¹)⁻¹
  let G₀ : GradedVect k A := GradedVect.single g
  show matrix (VecG.rightUnitor 1 G₀).inv PUnit.unit (PUnit.unit, PUnit.unit) *
    (matrix (VecG.tensorHom (𝟙 G₀) (VecG.coev (X := D) (Y := DD) (Equiv.refl _) fun _ => rfl))
        (PUnit.unit, PUnit.unit) (PUnit.unit, (PUnit.unit, PUnit.unit)) *
      (matrix (VecG.associator 1 G₀ D DD).inv (PUnit.unit, (PUnit.unit, PUnit.unit))
          ((PUnit.unit, PUnit.unit), PUnit.unit) *
        (matrix (VecG.tensorHom (braiding β G₀ D).hom (𝟙 DD))
            ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit) *
          (matrix (VecG.tensorHom (VecG.ev (X := G₀) (Y := D) (1 : ThreeCocycle A kˣ)
              (Equiv.refl _) fun _ => rfl) (𝟙 DD))
              ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit) *
            matrix (VecG.leftUnitor 1 DD).hom (PUnit.unit, PUnit.unit) PUnit.unit)))) =
    ((β g g⁻¹ : kˣ) : k)
  have h₁ : matrix (𝟙 G₀) PUnit.unit PUnit.unit = 1 := VecG.matrix_id_apply_self G₀ _
  have h₂ : matrix (𝟙 DD) PUnit.unit PUnit.unit = 1 := VecG.matrix_id_apply_self DD _
  simp [VecG.matrix_tensorHom, Matrix.kroneckerMap_apply, VecG.rightUnitor, VecG.associator,
    VecG.leftUnitor, braiding, VecG.monomialIso, VecG.matrix_monomial, VecG.coev, VecG.ev,
    h₁, h₂, G₀, D]

/-- The dimension of a line is the identity, whether or not the group is finite. -/
theorem catDim_single (g : A) : catDim (single β g) = 𝟙 _ := by
  classical
  show η_ (single β g) (single β g)ᘁ ≫
    ((RibbonCategory.twist (single β g)).hom ≫ drinfeldMorphism (single β g)) ▷ (single β g)ᘁ ≫
      ε_ (single β g)ᘁ ((single β g)ᘁ)ᘁ = 𝟙 _
  refine GradedVect.hom_ext fun s t => ?_
  obtain ⟨⟩ := s
  obtain ⟨⟩ := t
  refine (matrix_comp_line (k := k) _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl) _ _).trans ?_
  refine (congrArg (_ * ·)
    (matrix_comp_line (k := k) _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl) _ _)).trans ?_
  let D : GradedVect k A := GradedVect.single g⁻¹
  let DD : GradedVect k A := GradedVect.single (g⁻¹)⁻¹
  let G₀ : GradedVect k A := GradedVect.single g
  have hc := matrix_coev_line (X := G₀) (Y := D) (Equiv.refl _) (fun _ => rfl) PUnit.unit
    PUnit.unit
  have he := matrix_ev_line (X := D) (Y := DD) (Equiv.refl _) (fun _ => rfl) PUnit.unit
    PUnit.unit
  have hu : matrix ((twist β G₀).hom ≫ drinfeldMorphism (single β g)) PUnit.unit PUnit.unit =
    1 := by
    refine (matrix_comp_line (k := k) _ _ PUnit.unit (fun _ => rfl) _ _).trans ?_
    refine (congrArg (_ * ·) (matrix_drinfeldMorphism_single β g)).trans ?_
    simp [twist, VecG.monomialIso, VecG.matrix_monomial, G₀, map_inv]
  refine Eq.trans ?_ (VecG.matrix_id_apply_self _ _).symm
  refine (congrArg₂ (· * ·) hc (congrArg₂ (· * ·) ?_ he)).trans (by rw [one_mul, one_mul])
  show matrix ((twist β G₀).hom ≫ drinfeldMorphism (single β g)) PUnit.unit PUnit.unit *
    matrix (𝟙 D) PUnit.unit PUnit.unit = 1
  rw [hu, VecG.matrix_id_apply_self, one_mul]

/-- The dimension of a line is `1`. -/
theorem qdim_single [Finite A] (g : A) : qdim k (single β g) = 1 :=
  endScalar_eq_iff.2 ((catDim_single β g).trans (one_smul k _).symm)

/-- The trace of the double braiding of two lines. -/
theorem catTrace_monodromy_single [Finite A] (g h : A) :
    endScalar k (catTrace ((β_ (single β g) (single β h)).hom ≫
      (β_ (single β h) (single β g)).hom)) = β g h * β h g := by
  rw [monodromy_single, catTrace_smul, endScalar_smul, catTrace_id,
    catDim_congr (tensorSingleIso β g h)]
  show _ * qdim k (single β (g * h)) = _
  rw [qdim_single, mul_one, Units.val_mul]

/-- The double braiding of two objects isomorphic to lines is the same scalar. -/
theorem monodromy_of_iso {g h : A} {X Y : PointedBraided β} (e : X ≅ single β g)
    (f : Y ≅ single β h) :
    (β_ X Y).hom ≫ (β_ Y X).hom = ((β g h * β h g : kˣ) : k) • 𝟙 (X ⊗ Y) := by
  have h' : (e.hom ⊗ₘ f.hom) ≫ (β_ (single β g) (single β h)).hom ≫
      (β_ (single β h) (single β g)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (e.hom ⊗ₘ f.hom) := by
    simp
  rw [← cancel_mono (e ⊗ᵢ f).hom, tensorIso_hom, Category.assoc, ← h', monodromy_single,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The trace of the double braiding of two objects isomorphic to lines. -/
theorem catTrace_monodromy_of_iso [Finite A] {g h : A} {X Y : PointedBraided β}
    (e : X ≅ single β g) (f : Y ≅ single β h) :
    endScalar k (catTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) = β g h * β h g := by
  rw [monodromy_of_iso β e f, catTrace_smul, endScalar_smul, catTrace_id,
    catDim_congr ((e ⊗ᵢ f) ≪≫ tensorSingleIso β g h)]
  show _ * qdim k (single β (g * h)) = _
  rw [qdim_single, mul_one, Units.val_mul]

/-- The twist of an object isomorphic to a line is the value of the quadratic form. -/
theorem twist_of_iso {g : A} {X : PointedBraided β} (e : X ≅ single β g) :
    (RibbonCategory.twist X).hom = ((β g g : kˣ) : k) • 𝟙 X := by
  rw [← cancel_mono e.hom, ← RibbonCategory.twist_naturality e.hom, twist_single,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The representatives of the simple classes have dimension `1`. -/
theorem qdim_rep [Finite A] (s : SimpleClass (PointedBraided β)) : qdim k s.rep = 1 := by
  obtain ⟨g, rfl⟩ := (bijective_simpleClass β).2 s
  rw [qdim, catDim_congr (repIso β g)]
  exact qdim_single β g

end Canon.PointedBraided
