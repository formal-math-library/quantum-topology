import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.UnitCone
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Euler classes

Let `η : F ⟶ G` be a morphism in a triangulated category whose cone is `F⟦-1⟧`.  The boundary map
`F⟦-1⟧ ⟶ F⟦1⟧` is given by an endomorphism of `F` of degree two, the Euler class, and the long exact
sequence of the triangle is the Gysin sequence: multiplication by the Euler class followed by `η`.
-/

open CategoryTheory Limits Pretriangulated Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Shift

variable {T : Type*} [Category* T] [HasShift T ℤ] {A F : T}

/-- The tautological morphism of degree `-1`. -/
abbrev desuspension (F : T) : ShiftedHom (F⟦(-1 : ℤ)⟧) F (-1 : ℤ) := 𝟙 (F⟦(-1 : ℤ)⟧)

/-- Composition with the tautological morphism is bijective. -/
theorem bijective_comp_desuspension {l m : ℤ} (h : -1 + l = m) :
    Function.Bijective fun x : ShiftedHom A (F⟦(-1 : ℤ)⟧) l ↦ x.comp (desuspension F) h := by
  have e (x : ShiftedHom A (F⟦(-1 : ℤ)⟧) l) :
      x.comp (desuspension F) h = x ≫ ((shiftFunctorAdd' T (-1) l m h).app F).inv := by
    simp [ShiftedHom.comp]
  simp only [e]
  exact ((Iso.homToEquiv ((shiftFunctorAdd' T (-1) l m h).app F).symm)).bijective

/-- The morphism `F⟦-1⟧ ⟶ F⟦1⟧` given by an endomorphism of degree two. -/
def twist (c : ShiftedHom F F (2 : ℤ)) : F⟦(-1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧ :=
  (desuspension F).comp c (by lia)

/-- The boundary map of the long exact sequence is the multiplication by the Euler class. -/
theorem homologySequenceδ_twist [Preadditive T] {G : T} {η : F ⟶ G} {c : ShiftedHom F F (2 : ℤ)}
    (a : G ⟶ F⟦(-1 : ℤ)⟧) {l m n : ℤ} (hl : -1 + l = m) (hn : l + 1 = n) (hm : 2 + m = n)
    (x : ShiftedHom A (F⟦(-1 : ℤ)⟧) l) :
    (preadditiveCoyoneda.obj (op A)).homologySequenceδ (Triangle.mk η a (twist c)) l n hn x =
      (x.comp (desuspension F) hl).comp c hm := by
  rw [ShiftedHom.comp_assoc x (desuspension F) c hl (show 2 + -1 = (1 : ℤ) by lia) (by lia)]
  exact preadditiveCoyoneda_homologySequenceδ_apply ..

end Shift

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {A F G : T}

/-- The endomorphism `c` of degree two is the boundary map of a triangle on `η` whose third object
is `F⟦-1⟧`. -/
def IsEulerClass (η : F ⟶ G) (c : ShiftedHom F F (2 : ℤ)) : Prop :=
  ∃ a : G ⟶ F⟦(-1 : ℤ)⟧, Triangle.mk η a (twist c) ∈ distTriang T

/-- A morphism whose cone is `F⟦-1⟧` has an Euler class. -/
theorem exists_isEulerClass {η : F ⟶ G} (h : IsConeOf η (F⟦(-1 : ℤ)⟧)) :
    ∃ c, IsEulerClass η c := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, hc⟩ := (shiftFunctor T (-1 : ℤ)).map_surjective
    (b ≫ (shiftFunctorAdd' T 2 (-1 : ℤ) 1 (by lia)).hom.app F)
  refine ⟨c, a, ?_⟩
  have : twist c = b := by
    simp [twist, ShiftedHom.comp, hc]
  rwa [this]

variable {η : F ⟶ G} {c : ShiftedHom F F (2 : ℤ)}

variable (h : IsEulerClass η c)
include h

/-- A morphism that vanishes after `η` is a multiple of the Euler class. -/
theorem IsEulerClass.exists_comp {m n : ℤ} (hmn : 2 + m = n) (x : ShiftedHom A F n)
    (hx : x ≫ η⟦n⟧' = 0) : ∃ y : ShiftedHom A F m, x = y.comp c hmn := by
  obtain ⟨a, h⟩ := h
  have := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₁ _ h (m + 1) n (by lia)
  rw [ShortComplex.ab_exact_iff] at this
  obtain ⟨y, hy⟩ := this x hx
  exact ⟨_, hy.symm.trans (homologySequenceδ_twist a (by lia) (by lia) hmn y)⟩

/-- A morphism annihilated by the Euler class comes from `G`. -/
theorem IsEulerClass.eq_zero {l m n : ℤ} (hl : 1 + m = l) (hn : 2 + m = n)
    (hG : ∀ x : ShiftedHom A G l, x = 0) (y : ShiftedHom A F m) (hy : y.comp c hn = 0) :
    y = 0 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨x, rfl⟩ := (bijective_comp_desuspension (A := A) (F := F) (show -1 + l = m by lia)).2 y
  have := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₃ _ h l n (by lia)
  rw [ShortComplex.ab_exact_iff] at this
  obtain ⟨z, hz⟩ := this x ((homologySequenceδ_twist a (by lia) (by lia) hn x).trans hy)
  have : x = 0 := hz.symm.trans (by rw [hG z]; exact map_zero _)
  simp [this]

/-- The Euler class vanishes after `η`. -/
theorem IsEulerClass.comp_eq_zero : c ≫ η⟦(2 : ℤ)⟧' = 0 := by
  obtain ⟨a, h⟩ := h
  have h₁ : twist c ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ h
  have h₂ := (shiftFunctorAdd' T 2 (-1) 1 (by lia)).inv.naturality η
  dsimp at h₂
  apply (shiftFunctor T (-1 : ℤ)).map_injective
  rw [← cancel_mono ((shiftFunctorAdd' T 2 (-1) 1 (by lia)).inv.app G), Functor.map_comp,
    Category.assoc, h₂, Functor.map_zero, zero_comp, ← h₁]
  simp [twist, ShiftedHom.comp]

omit h

/-- Triangulated functors preserve Euler classes. -/
theorem IsEulerClass.map (h : IsEulerClass η c) {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (Φ : T ⥤ D)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] {F' G' : D} (e : Φ.obj F ≅ F') (eG : Φ.obj G ≅ G')
    {η' : F' ⟶ G'} (w : Φ.map η ≫ eG.hom = e.hom ≫ η') :
    IsEulerClass η' (transport Φ e c) := by
  obtain ⟨a, h⟩ := h
  let e₃ : Φ.obj (F⟦(-1 : ℤ)⟧) ≅ F'⟦(-1 : ℤ)⟧ :=
    (Φ.commShiftIso (-1 : ℤ)).app F ≪≫ (shiftFunctor D (-1 : ℤ)).mapIso e
  have h₁ : η' ≫ eG.inv = e.inv ≫ Φ.map η := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, w]
  have h₂ : (eG.inv ≫ Φ.map a ≫ e₃.hom) ≫ e₃.inv = eG.inv ≫ Φ.map a := by simp
  have h₃ : Φ.map (twist c) ≫ (Φ.commShiftIso (1 : ℤ)).hom.app F ≫ e.hom⟦(1 : ℤ)⟧' =
      e₃.hom ≫ twist (transport Φ e c) := by
    have h₄ : Φ.map (twist c) ≫ (Φ.commShiftIso (1 : ℤ)).hom.app F =
        (Φ.commShiftIso (-1 : ℤ)).hom.app F ≫ (c.map Φ)⟦(-1 : ℤ)⟧' ≫
          (shiftFunctorAdd' D 2 (-1) 1 (by lia)).inv.app (Φ.obj F) := by
      refine (ShiftedHom.map_comp (desuspension F) c (by lia) Φ).trans ?_
      rw [show (desuspension F).map Φ = (Φ.commShiftIso (-1 : ℤ)).hom.app F by
        simp [ShiftedHom.map]]
      rfl
    have h₅ := (shiftFunctorAdd' D 2 (-1) 1 (by lia)).inv.naturality e.hom
    have h₆ : e.hom⟦(-1 : ℤ)⟧' ≫ e.inv⟦(-1 : ℤ)⟧' = 𝟙 _ := by simp [← Functor.map_comp]
    dsimp at h₅
    rw [reassoc_of% h₄]
    simp [e₃, transport, ShiftedHom.comp, twist, h₅, reassoc_of% h₆]
  refine ⟨eG.inv ≫ Φ.map a ≫ e₃.hom, isomorphic_distinguished _ (Φ.map_distinguished _ h) _
    (Triangle.isoMk _ _ e.symm eG.symm e₃.symm h₁ h₂ ?_)⟩
  have h₇ : e.hom⟦(1 : ℤ)⟧' ≫ e.inv⟦(1 : ℤ)⟧' = 𝟙 _ := by simp [← Functor.map_comp]
  have h₈ : twist (transport Φ e c) ≫ e.inv⟦(1 : ℤ)⟧' =
      e₃.inv ≫ Φ.map (twist c) ≫ (Φ.commShiftIso (1 : ℤ)).hom.app F := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₃, h₇, Category.comp_id]
  exact h₈

end StatementNotions.WebsterWilliamson
