import Canon.Lemmas.CategoryTheory.Abelian.ExtEquiv
import Canon.Lemmas.CategoryTheory.Abelian.FiniteExtFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.IsoAlgebra
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Extensions of objects with an isomorphism with their image

Let `P` be an equivalence of an abelian category with itself. An object with an isomorphism with its
image under `P` is the quotient of a free one by another free one. So the extensions of these
objects form finite groups, if those without the isomorphism do.

## Main result

* `WebsterWilliamson.finite_ext_isoAlgebra`
-/

open CategoryTheory Limits

noncomputable section

universe w w' v u

namespace WebsterWilliamson

section Sequence

variable {A : Type u} [Category.{v} A] [Preadditive A] (B : A) [HasCoproduct fun _ : ℤ ↦ B]

/-- The differences of neighbouring summands. -/
def sumShift : (∐ fun _ : ℤ ↦ B) ⟶ ∐ fun _ : ℤ ↦ B :=
  Sigma.desc fun n ↦ Sigma.ι (fun _ ↦ B) n - Sigma.ι (fun _ ↦ B) (n + 1)

theorem ι_comp_sumShift (n : ℤ) : Sigma.ι (fun _ ↦ B) n ≫ sumShift B =
    Sigma.ι (fun _ ↦ B) n - Sigma.ι (fun _ ↦ B) (n + 1) :=
  Sigma.ι_desc _ _

theorem sumShift_comp : sumShift B ≫ Sigma.desc (fun _ ↦ 𝟙 B) = 0 :=
  Sigma.hom_ext _ _ fun n ↦ by
    rw [← Category.assoc, ι_comp_sumShift, Preadditive.sub_comp, Sigma.ι_desc, Sigma.ι_desc,
      sub_self, comp_zero]

/-- The sum of copies of an object, with the map to the object, is a split exact sequence. -/
theorem nonempty_splitting_sumShift :
    Nonempty (ShortComplex.mk _ _ (sumShift_comp B)).Splitting := by
  let j (n : ℤ) : B ⟶ ∐ fun _ : ℤ ↦ B := Sigma.ι (fun _ ↦ B) n
  have hj (n : ℤ) : j n ≫ sumShift B = j n - j (n + 1) := ι_comp_sumShift B n
  obtain ⟨ρ, ⟨h₀, hρ⟩, -⟩ := existsUnique_family (M := fun _ ↦ B ⟶ ∐ fun _ : ℤ ↦ B)
    (fun {m _} _ g ↦ g + j m) (fun {m _} _ ↦ (Equiv.addRight (j m)).bijective) 0
  have h₁ (n : ℤ) : ρ n ≫ sumShift B + j 0 = j n := by
    have h₂ (n : ℤ) : ρ n ≫ sumShift B = ρ (n + 1) ≫ sumShift B + j n - j (n + 1) := by
      rw [← hρ (m := n) rfl, Preadditive.add_comp, hj, add_sub_assoc]
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [h₂, ← sub_eq_zero] at ih
      rw [← sub_eq_zero, ← ih]
      abel
    | pred n ih =>
      rw [← sub_eq_zero] at ih
      rw [h₂, sub_add_cancel, ← sub_eq_zero, ← ih]
      abel
  exact ⟨{
    r := Sigma.desc ρ
    s := j 0
    f_r := Sigma.hom_ext _ _ fun n ↦ by
      change j n ≫ sumShift B ≫ Sigma.desc ρ = j n ≫ 𝟙 _
      have h₂ (n : ℤ) : j n ≫ Sigma.desc ρ = ρ n := Sigma.ι_desc _ _
      rw [← Category.assoc, hj, Preadditive.sub_comp, h₂, h₂, ← hρ (m := n) rfl,
        add_sub_cancel_left, Category.comp_id]
    s_g := Sigma.ι_desc _ _
    id := Sigma.hom_ext _ _ fun n ↦ by
      change j n ≫ (Sigma.desc ρ ≫ sumShift B + Sigma.desc (fun _ ↦ 𝟙 B) ≫ j 0) = j n ≫ 𝟙 _
      have h₂ : j n ≫ Sigma.desc ρ = ρ n := Sigma.ι_desc _ _
      have h₃ : j n ≫ Sigma.desc (fun _ ↦ 𝟙 B) = 𝟙 B := Sigma.ι_desc _ _
      rw [Preadditive.comp_add, ← Category.assoc, h₂, ← Category.assoc, h₃, Category.id_comp, h₁,
        Category.comp_id] }⟩

end Sequence

namespace IsoAlgebra

variable {A : Type u} [Category.{v} A] {P : A ⥤ A} [P.IsEquivalence] [HasCoproductsOfShape ℤ A]
  (K : IsoAlgebra P)

/-- The isomorphism of an object with its image. -/
def strIso : P.obj K.obj.a ≅ K.obj.a :=
  have := K.property
  asIso K.obj.str

/-- The isomorphism of a sum of copies of an object with its image. It moves the summands. -/
def copiesStr : P.obj (∐ fun _ : ℤ ↦ K.obj.a) ⟶ ∐ fun _ : ℤ ↦ K.obj.a :=
  sumStr (X := fun _ ↦ K.obj.a) fun _ ↦ strIso K

theorem map_ι_comp_copiesStr {m n : ℤ} (h : m + 1 = n) :
    P.map (Sigma.ι (fun _ ↦ K.obj.a) n) ≫ copiesStr K =
      K.obj.str ≫ Sigma.ι (fun _ ↦ K.obj.a) m :=
  map_ι_comp_sumStr (X := fun _ ↦ K.obj.a) (fun _ ↦ strIso K) h

/-- The sum of copies of an object. -/
def copies : IsoAlgebra P :=
  sum (X := fun _ ↦ K.obj.a) fun _ ↦ strIso K

/-- The map from the copies to the object. -/
def fromCopies : copies K ⟶ K :=
  ObjectProperty.homMk ⟨Sigma.desc fun _ ↦ 𝟙 _, map_hom_ext fun n ↦ by
    change P.map (Sigma.ι (fun _ ↦ K.obj.a) n) ≫ P.map (Sigma.desc fun _ ↦ 𝟙 _) ≫ K.obj.str =
      P.map (Sigma.ι (fun _ ↦ K.obj.a) n) ≫ copiesStr K ≫ Sigma.desc fun _ ↦ 𝟙 _
    rw [← Category.assoc, ← P.map_comp, Sigma.ι_desc, P.map_id, Category.id_comp, ← Category.assoc,
      map_ι_comp_copiesStr K (sub_add_cancel n 1), Category.assoc, Sigma.ι_desc, Category.comp_id]⟩

/-- The differences of neighbouring copies. -/
def copiesShift [Preadditive A] (hP : P.Additive) : copies K ⟶ copies K :=
  ObjectProperty.homMk ⟨sumShift K.obj.a, map_hom_ext fun n ↦ by
    change P.map (Sigma.ι (fun _ ↦ K.obj.a) n) ≫ P.map (sumShift K.obj.a) ≫ copiesStr K =
      P.map (Sigma.ι (fun _ ↦ K.obj.a) n) ≫ copiesStr K ≫ sumShift K.obj.a
    rw [← Category.assoc, ← P.map_comp, ι_comp_sumShift, P.map_sub, Preadditive.sub_comp,
      ← Category.assoc, map_ι_comp_copiesStr K (sub_add_cancel n 1), map_ι_comp_copiesStr K rfl,
      Category.assoc, ι_comp_sumShift, Preadditive.comp_sub, sub_add_cancel]⟩

/-- The sum of copies of an object is the free object on it. -/
theorem nonempty_copies_iso {T : ℤ → A ⥤ A} (z : T 0 ≅ 𝟭 A)
    (s : ∀ {m n : ℤ}, m + 1 = n → (T n ⋙ P ≅ T m)) :
    Nonempty (copies K ≅ (free z s).obj K.obj.a) := by
  obtain ⟨a, ha⟩ := (bijective_ι_comp (X := fun _ ↦ K.obj.a) (fun _ ↦ strIso K)
    ((free z s).obj K.obj.a)).2 (freeEquiv z s _ _ (𝟙 _))
  let b : (free z s).obj K.obj.a ⟶ copies K :=
    (freeEquiv z s _ _).symm (Sigma.ι (fun _ ↦ K.obj.a) 0)
  have hb : freeEquiv z s _ _ b = Sigma.ι (fun _ ↦ K.obj.a) 0 := Equiv.apply_symm_apply _ _
  refine ⟨⟨a, b, (bijective_ι_comp (X := fun _ ↦ K.obj.a) (fun _ ↦ strIso K) _).1 ?_,
    (freeEquiv z s _ _).injective ?_⟩⟩
  · refine (Category.assoc _ a.hom.f b.hom.f).symm.trans ((congrArg (· ≫ b.hom.f) ha).trans ?_)
    refine (freeEquiv_comp z s _ _ _ b (𝟙 _)).symm.trans ?_
    exact (congrArg _ (Category.id_comp b)).trans (hb.trans (Category.comp_id _).symm)
  · exact (freeEquiv_comp z s _ _ _ a b).trans ((congrArg (· ≫ a.hom.f) hb).trans ha)

end IsoAlgebra

section Extensions

open Abelian IsoAlgebra

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{0} A] [HasExt.{w} A]
  {P : A ⥤ A} [P.IsEquivalence] [Abelian (IsoAlgebra P)] [HasExt.{w'} (IsoAlgebra P)]
  [(IsoAlgebra.forget P).Additive] [PreservesFiniteLimits (IsoAlgebra.forget P)]
  [PreservesFiniteColimits (IsoAlgebra.forget P)]

/-- If the extensions of two objects form finite groups, then so do the extensions that carry an
isomorphism with their image. -/
theorem finite_ext_isoAlgebra (hP : P.Additive) {T : ℤ → A ⥤ A} (z : T 0 ≅ 𝟭 A)
    (s : ∀ {m n : ℤ}, m + 1 = n → (T n ⋙ P ≅ T m)) [∀ n, (T n).PreservesMonomorphisms]
    {K L : IsoAlgebra P}
    (h : ∀ n, Finite (Ext ((IsoAlgebra.forget P).obj K) ((IsoAlgebra.forget P).obj L) n)) (n : ℕ) :
    Finite (Ext K L n) := by
  have := Abelian.hasFiniteBiproducts (C := A)
  have : AB4OfSize.{0} A := AB4.of_AB5 A
  let F := IsoAlgebra.free z s
  have hF : F.PreservesMonomorphisms := ⟨fun i _ ↦ mono_free_map z s i⟩
  have : PreservesColimitsOfSize.{0, 0} F := (freeAdjunction z s).leftAdjoint_preservesColimits
  have : F.Additive := (freeAdjunction z s).left_adjoint_additive
  have : F.PreservesHomology := F.preservesHomology_of_preservesMonos_and_cokernels
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have h₁ (n : ℕ) : Finite (Ext (copies K) L n) := by
    obtain ⟨e⟩ := nonempty_copies_iso K z s
    obtain ⟨e'⟩ := (freeAdjunction z s).nonempty_extEquiv K.obj.a L n
    have : Finite (Ext K.obj.a ((IsoAlgebra.forget P).obj L) n) := h n
    exact finite_ext_of_iso e.symm (.of_equiv _ e'.symm)
  let S : ShortComplex (IsoAlgebra P) := ⟨copiesShift K hP, fromCopies K,
    (IsoAlgebra.forget P).map_injective ((sumShift_comp K.obj.a).trans
      ((IsoAlgebra.forget P).map_zero (copies K) K).symm)⟩
  obtain ⟨t⟩ := nonempty_splitting_sumShift K.obj.a
  have hS' : (S.map (IsoAlgebra.forget P)).ShortExact := t.shortExact
  have hS : S.ShortExact := by
    have := hS'.mono_f
    have := hS'.epi_g
    exact .mk' ((ShortComplex.exact_map_iff_of_faithful S _).1 hS'.exact)
      ((IsoAlgebra.forget P).mono_of_mono_map ‹_›) ((IsoAlgebra.forget P).epi_of_epi_map ‹_›)
  exact hS.finite_ext_X₃ (h₁ n) fun m _ ↦ h₁ m

end Extensions

end WebsterWilliamson
