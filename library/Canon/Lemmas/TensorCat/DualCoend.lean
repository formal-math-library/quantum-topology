import Canon.TensorCat.DualCoend
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# General properties of the coend of `X ⊗ X∨`

Let `ι : C ⥤ D` be a functor from a monoidal category with left duals.

* The morphisms `i_L` of a coend are jointly epimorphic (`IsDualCoend.hom_ext`), a coend is
  unique up to a unique isomorphism (`IsDualCoend.existsUnique_iso`), and an object
  isomorphic to a coend is one (`IsDualCoend.of_iso`).
* `TensorCat.isDualCoend_iff_isColimit`: the coends are the universal cowedges, in Mathlib's
  sense, of the bifunctor `(B, A) ↦ ι (A ⊗ B∨)`.
* `TensorCat.isDualCoend_iff_isColimit_cokernelCofork`: when `D` is preadditive and has the two
  direct sums, the coends are the cokernels of the morphism
  `⊕_{f : A ⟶ B} A ⊗ B∨ ⟶ ⊕_L L ⊗ L∨` that is `f ⊗ B∨ - A ⊗ f^t` on the summand of `f`
  (`TensorCat.dualCoendDiff`).
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Opposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D}

section Universal

variable {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A dinatural family followed by a morphism is dinatural. -/
theorem IsDinaturalDual.comp (hi : IsDinaturalDual ι i) {Z : D} (a : F ⟶ Z) :
    IsDinaturalDual ι fun L => i L ≫ a := fun A B f => by
  rw [← Category.assoc, hi f, Category.assoc]

/-- The morphisms `i_L` of a coend are jointly epimorphic. -/
theorem IsDualCoend.hom_ext (h : IsDualCoend ι F i) {Z : D} {a b : F ⟶ Z}
    (hab : ∀ L : C, i L ≫ a = i L ≫ b) : a = b := by
  exact (h.2 _ (h.1.comp a)).unique (fun _ => rfl) fun L => (hab L).symm

/-- Two coends are isomorphic by exactly one isomorphism that carries the morphisms `i_L` of
the first to those of the second. -/
theorem IsDualCoend.existsUnique_iso (h : IsDualCoend ι F i) {F' : D}
    {i' : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F'} (h' : IsDualCoend ι F' i') :
    ∃! e : F ≅ F', ∀ L : C, i L ≫ e.hom = i' L := by
  obtain ⟨a, ha, -⟩ := h.2 _ h'.1
  obtain ⟨b, hb, -⟩ := h'.2 _ h.1
  refine ⟨⟨a, b, h.hom_ext fun L => ?_, h'.hom_ext fun L => ?_⟩, ha, fun e he => ?_⟩
  · rw [← Category.assoc, ha, hb, Category.comp_id]
  · rw [← Category.assoc, hb, ha, Category.comp_id]
  · exact Iso.ext (h.hom_ext fun L => (he L).trans (ha L).symm)

/-- An object isomorphic to a coend is a coend, with the morphisms carried along. -/
theorem IsDualCoend.of_iso (h : IsDualCoend ι F i) {F' : D} (e : F ≅ F') :
    IsDualCoend ι F' fun L => i L ≫ e.hom := by
  refine ⟨h.1.comp e.hom, fun Z g hg => ?_⟩
  obtain ⟨a, ha, hu⟩ := h.2 g hg
  refine ⟨e.inv ≫ a, fun L => ?_, fun b hb => ?_⟩
  · rw [Category.assoc, e.hom_inv_id_assoc, ha]
  · rw [← hu (e.hom ≫ b) fun L => by rw [← Category.assoc, hb], e.inv_hom_id_assoc]

end Universal

/-- The coends `∫^{X ∈ C} X ⊗ X∨` in `D` are the universal cowedges of the bifunctor
`(B, A) ↦ ι (A ⊗ B∨)`: the coend of this bifunctor in Mathlib's sense. -/
theorem isDualCoend_iff_isColimit
    (c : Cowedge (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι)) :
    IsDualCoend ι c.pt (fun L => c.π L) ↔ Nonempty (IsColimit c) := by
  constructor
  · intro h
    have hd : ∀ s : Cowedge (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι),
        IsDinaturalDual ι fun L => s.π L := fun s A B f => (s.condition f).symm
    exact ⟨Multicofork.IsColimit.mk _ (fun s => (h.2 _ (hd s)).exists.choose)
      (fun s L => (h.2 _ (hd s)).exists.choose_spec L)
      (fun s m hm => (h.2 _ (hd s)).unique hm (h.2 _ (hd s)).exists.choose_spec)⟩
  · rintro ⟨hc⟩
    refine ⟨fun A B f => (c.condition f).symm, fun Z g hg => ?_⟩
    refine ⟨Cowedge.IsColimit.desc hc g fun A B f => (hg f).symm,
      fun L => Cowedge.IsColimit.π_desc hc g _ L, fun b hb => ?_⟩
    exact Cowedge.IsColimit.hom_ext hc fun L =>
      (hb L).trans (Cowedge.IsColimit.π_desc hc g _ L).symm

/-- A cowedge of the bifunctor `(B, A) ↦ A ⊗ B∨` of `C` is the coend of `X ⊗ X∨` in `C`
itself exactly when it is universal. -/
theorem isDualCoend_id_iff_isColimit (c : Cowedge (leftDualBifunctor C)) :
    IsDualCoend (𝟭 C) c.pt (fun L => c.π L) ↔ Nonempty (IsColimit c) := by
  constructor
  · intro h
    have hd : ∀ s : Cowedge (leftDualBifunctor C), IsDinaturalDual (𝟭 C) fun L => s.π L :=
      fun s A B f => (s.condition f).symm
    exact ⟨Multicofork.IsColimit.mk _ (fun s => (h.2 _ (hd s)).exists.choose)
      (fun s L => (h.2 _ (hd s)).exists.choose_spec L)
      (fun s m hm => (h.2 _ (hd s)).unique hm (h.2 _ (hd s)).exists.choose_spec)⟩
  · rintro ⟨hc⟩
    refine ⟨fun A B f => (c.condition f).symm, fun Z g hg => ?_⟩
    refine ⟨Cowedge.IsColimit.desc hc g fun A B f => (hg f).symm,
      fun L => Cowedge.IsColimit.π_desc hc g _ L, fun b hb => ?_⟩
    exact Cowedge.IsColimit.hom_ext hc fun L =>
      (hb L).trans (Cowedge.IsColimit.π_desc hc g _ L).symm

section Cokernel

variable [Preadditive D] (ι)
  [HasCoproduct fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))]
  [HasCoproduct fun L : C => ι.obj (L ⊗ (ᘁL : C))]

/-- The morphism `⊕_{f : A ⟶ B} A ⊗ B∨ ⟶ ⊕_L L ⊗ L∨` of the exact sequence that presents
the coend: on the summand of `f : A ⟶ B` it is `f ⊗ B∨`, into the summand of `B`, minus
`A ⊗ f^t`, into the summand of `A`. -/
noncomputable def dualCoendDiff :
    (∐ fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))) ⟶
      ∐ fun L : C => ι.obj (L ⊗ (ᘁL : C)) :=
  Sigma.desc fun f : Arrow C =>
    ι.map (f.hom ▷ (ᘁf.right : C)) ≫ Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) f.right -
      ι.map (f.left ◁ (ᘁf.hom)) ≫ Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) f.left

variable {ι}

/-- A family `g_L : L ⊗ L∨ ⟶ Z` is dinatural exactly when the morphism `⊕_L L ⊗ L∨ ⟶ Z`
with these components vanishes on the image of `dualCoendDiff`. -/
theorem isDinaturalDual_iff_dualCoendDiff_comp {Z : D}
    (g : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z) :
    IsDinaturalDual ι g ↔ dualCoendDiff ι ≫ Sigma.desc g = 0 := by
  have key : ∀ f : Arrow C,
      Sigma.ι (fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))) f ≫
          dualCoendDiff ι ≫ Sigma.desc g =
        ι.map (f.hom ▷ (ᘁf.right : C)) ≫ g f.right - ι.map (f.left ◁ (ᘁf.hom)) ≫ g f.left := by
    intro f
    rw [dualCoendDiff, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.assoc,
      Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
  constructor
  · intro hg
    refine Sigma.hom_ext _ _ fun f => ?_
    rw [key, comp_zero, sub_eq_zero]
    exact hg f.hom
  · intro h0 A B f
    have := key (Arrow.mk f)
    rw [h0, comp_zero] at this
    exact sub_eq_zero.mp this.symm

/-- In a preadditive category with the two direct sums, `F` with the morphisms `i_L` is the
coend `∫^{X ∈ C} X ⊗ X∨` exactly when the sequence
`⊕_{f : A ⟶ B} A ⊗ B∨ ⟶ ⊕_L L ⊗ L∨ ⟶ F ⟶ 0` is exact: the morphism with components `i_L`
is a cokernel of `dualCoendDiff`. -/
theorem isDualCoend_iff_isColimit_cokernelCofork {F : D}
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) :
    IsDualCoend ι F i ↔ ∃ w : dualCoendDiff ι ≫ Sigma.desc i = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Sigma.desc i) w)) := by
  constructor
  · intro h
    refine ⟨(isDinaturalDual_iff_dualCoendDiff_comp i).mp h.1, ⟨?_⟩⟩
    have hg : ∀ {Z : D} (p : (∐ fun L : C => ι.obj (L ⊗ (ᘁL : C))) ⟶ Z),
        dualCoendDiff ι ≫ p = 0 →
          IsDinaturalDual ι fun L => Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) L ≫ p := by
      intro Z p hp
      refine (isDinaturalDual_iff_dualCoendDiff_comp _).mpr ?_
      have : Sigma.desc (fun L => Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) L ≫ p) = p :=
        Sigma.hom_ext _ _ fun L => Sigma.ι_desc _ L
      rw [this, hp]
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun p hp => (h.2 _ (hg p hp)).exists.choose) (fun p hp => ?_) (fun p hp m hm => ?_)
    · refine Sigma.hom_ext _ _ fun L => ?_
      rw [Sigma.ι_desc_assoc]
      exact (h.2 _ (hg p hp)).exists.choose_spec L
    · refine (h.2 _ (hg p hp)).unique (fun L => ?_) (h.2 _ (hg p hp)).exists.choose_spec
      rw [← hm, Sigma.ι_desc_assoc]
  · rintro ⟨w, ⟨hc⟩⟩
    refine ⟨(isDinaturalDual_iff_dualCoendDiff_comp i).mpr w, fun Z g hg => ?_⟩
    have hg0 := (isDinaturalDual_iff_dualCoendDiff_comp g).mp hg
    refine ⟨(CokernelCofork.IsColimit.desc' hc _ hg0).1, fun L => ?_, fun b hb => ?_⟩
    · have := (CokernelCofork.IsColimit.desc' hc _ hg0).2
      have h2 := congrArg (fun p => Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) L ≫ p) this
      simpa using h2
    · refine Cofork.IsColimit.hom_ext hc ?_
      rw [(CokernelCofork.IsColimit.desc' hc _ hg0).2]
      refine Sigma.hom_ext _ _ fun L => ?_
      simpa using hb L

end Cokernel

end TensorCat
