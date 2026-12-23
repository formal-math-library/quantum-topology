/-
Triangles over an object with 2-cells between their ends.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.UnitTriangles

/-!
# Triangles over an object with 2-cells between their ends

A triangle over an object `z` consists of 1-cells `x`, `y` to `z`, its ends, and a 1-cell `u` with
`u ≫ y ≅ x`. Here the ends vary along 2-cells.

* `CategoryTheory.Bicategory.EndComm`: 2-cells between the ends of two triangles.
-/

universe w v u u₀ w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c z : B}

/-- Composition with an equivalence is an equivalence. -/
theorem IsEquivalence.isEquivalence_precomp {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) (c : B) :
    (precomp c f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact (e.precompEquivalence c).isEquivalence_functor

/-- The 2-cells `β` and `α` between the ends of two triangles commute with them. -/
def EndComm {x x' : a ⟶ z} {y y' : b ⟶ z} {u : a ⟶ b} (n : u ≫ y ≅ x) (n' : u ≫ y' ≅ x')
    (β : y ⟶ y') (α : x ⟶ x') : Prop :=
  u ◁ β ≫ n'.hom = n.hom ≫ α

namespace EndComm

variable {x x' : a ⟶ z} {y y' : b ⟶ z} {w w' : c ⟶ z} {u u' : a ⟶ b} {v : b ⟶ c}
  {n : u ≫ y ≅ x} {n' : u ≫ y' ≅ x'} {m : v ≫ w ≅ y} {m' : v ≫ w' ≅ y'} {α : x ⟶ x'} {β : y ⟶ y'}
  {γ : w ⟶ w'}

/-- The 2-cells of composites of triangles. -/
theorem comp (h : EndComm n n' β α) (h' : EndComm m m' γ β) :
    EndComm (compTri n m) (compTri n' m') γ α := by
  unfold EndComm compTri at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← h, ← whiskerLeft_comp_assoc u m.hom β, ← h']
  simp

/-- The 2-cells of the second of two triangles. -/
theorem of_comp (hu : Bicategory.IsEquivalence u) (h : EndComm n n' β α)
    (h' : EndComm (compTri n m) (compTri n' m') γ α) : EndComm m m' γ β := by
  unfold EndComm compTri at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at h'
  rw [← h] at h'
  have := hu.isEquivalence_precomp z
  refine (precomp z u).map_injective ?_
  change u ◁ (v ◁ γ ≫ m'.hom) = u ◁ (m.hom ≫ β)
  rw [← cancel_mono n'.hom, ← cancel_epi (α_ u v w).hom]
  simpa using h'

/-- If the 1-cell of the triangles is an equivalence, one 2-cell determines the other. -/
theorem existsUnique (hu : Bicategory.IsEquivalence u) (n : u ≫ y ≅ x) (n' : u ≫ y' ≅ x')
    (α : x ⟶ x') : ∃! β : y ⟶ y', EndComm n n' β α := by
  have := hu.isEquivalence_precomp z
  obtain ⟨β, hβ⟩ := (precomp z u).map_surjective (n.hom ≫ α ≫ n'.inv)
  replace hβ : u ◁ β = n.hom ≫ α ≫ n'.inv := hβ
  refine ⟨β, by simp [EndComm, hβ], fun β' h => (precomp z u).map_injective (Eq.trans ?_ hβ.symm)⟩
  change u ◁ β' = _
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- The 2-cells of triangles that a 2-cell takes to others. -/
theorem of_triangleComm {k : u' ≫ y ≅ x} {k' : u' ≫ y' ≅ x'} {t : u ⟶ u'} (h : TriangleComm n k t)
    (h' : TriangleComm n' k' t) (hk : EndComm k k' β α) : EndComm n n' β α := by
  unfold EndComm TriangleComm at *
  rw [← h, ← h', whisker_exchange_assoc, hk, Category.assoc]

/-- The ends can be replaced along isomorphisms. -/
theorem conjTri {x₁ x₁' : a ⟶ z} {y₁ y₁' : b ⟶ z} (h : EndComm n n' β α) {i : x ≅ x₁}
    {i' : x' ≅ x₁'} {j : y ≅ y₁} {j' : y' ≅ y₁'} {α₁ : x₁ ⟶ x₁'} {β₁ : y₁ ⟶ y₁'}
    (hα : α ≫ i'.hom = i.hom ≫ α₁) (hβ : β ≫ j'.hom = j.hom ≫ β₁) :
    EndComm (conjTri n i j) (conjTri n' i' j') β₁ α₁ := by
  have hβ' : β₁ ≫ j'.inv = j.inv ≫ β := by
    rw [Iso.comp_inv_eq, Category.assoc, hβ, Iso.inv_hom_id_assoc]
  unfold EndComm Bicategory.conjTri at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← hα, ← whiskerLeft_comp_assoc, hβ', whiskerLeft_comp_assoc, reassoc_of% h]

end EndComm

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (T : A ⥤ᵖ C)
  {a b o : A} {x x' : a ⟶ o} {y y' : b ⟶ o} {u : a ⟶ b} {z : C} (p : T.obj o ⟶ z)

/-- The image of the 2-cells between the ends of two triangles. -/
theorem mapTri_endComm {n : u ≫ y ≅ x} {n' : u ≫ y' ≅ x'} {β : y ⟶ y'} {α : x ⟶ x'}
    (h : EndComm n n' β α) :
    EndComm (T.mapTri n p) (T.mapTri n' p) (T.map₂ β ▷ p) (T.map₂ α ▷ p) := by
  unfold EndComm at *
  simp only [mapTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [← comp_whiskerRight, Category.assoc, ← T.map₂_comp, ← h, T.map₂_comp, T.map₂_whisker_left]
  simp

/-- The image of a triangle is natural in its 1-cell and in one end. -/
theorem mapTri_naturality {u' : a ⟶ b} {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x'} {t : u ⟶ u'} {α : x ⟶ x'}
    (h : t ▷ y ≫ n'.hom = n.hom ≫ α) :
    T.map₂ t ▷ (T.map y ≫ p) ≫ (T.mapTri n' p).hom = (T.mapTri n p).hom ≫ T.map₂ α ▷ p := by
  simp only [mapTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [← comp_whiskerRight, Category.assoc, ← T.map₂_comp, ← h, T.map₂_comp, T.map₂_whisker_right]
  simp

variable {T} {T' : A ⥤ᵖ C}

/-- The triangles of a transformation are natural in the end. -/
theorem StrongTrans.appTri_endComm (θ : StrongTrans T T') {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z}
    (ω : θ.app o ≫ q ≅ p) (α : x ⟶ x') :
    EndComm (θ.appTri ω x) (θ.appTri ω x') (T'.map₂ α ▷ q) (T.map₂ α ▷ p) := by
  have h : θ.app a ◁ T'.map₂ α ≫ (θ.naturality x').inv =
      (θ.naturality x).inv ≫ T.map₂ α ▷ θ.app o := by
    rw [Iso.comp_inv_eq, Category.assoc, θ.naturality_naturality, Iso.inv_hom_id_assoc]
  unfold EndComm appTri
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h]
  simp

end CategoryTheory.Pseudofunctor

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The 2-cells of composites. -/
theorem tensorTri_endComm {a b c : Obj} {f : Hom a b} {g : Hom b c} {h : Hom a c}
    (χ : compObj comp f g ⟶ h) {A A' : Hom a b} {B B' : Hom b c} {x₁ x₂ : A ⟶ f} {x₁' x₂' : A' ⟶ f}
    {y₁ y₂ : B ⟶ g} {y₁' y₂' : B' ⟶ g} {u : A ⟶ A'} {v : B ⟶ B'} {n : u ≫ x₁' ≅ x₁}
    {n' : u ≫ x₂' ≅ x₂} {m : v ≫ y₁' ≅ y₁} {m' : v ≫ y₂' ≅ y₂} {α : x₁ ⟶ x₂} {α' : x₁' ⟶ x₂'}
    {β : y₁ ⟶ y₂} {β' : y₁' ⟶ y₂'} (hn : EndComm n n' α' α) (hm : EndComm m m' β' β) :
    EndComm (tensorTri χ n m) (tensorTri χ n' m') ((comp a b c).map₂ (α' ×ₘ β') ▷ χ)
      ((comp a b c).map₂ (α ×ₘ β) ▷ χ) :=
  (comp a b c).mapTri_endComm (o := (f, g)) χ (x := x₁ ×ₘ y₁) (x' := x₂ ×ₘ y₂) (y := x₁' ×ₘ y₁')
    (y' := x₂' ×ₘ y₂') (u := u ×ₘ v) (n := Iso.prod n m) (n' := Iso.prod n' m') (β := α' ×ₘ β')
    (α := α ×ₘ β) (Prod.ext hn hm)

/-- The 2-cells of left unitors. -/
theorem leftUnitor_endComm {B : Type u} [Bicategory.{w, v} B] {a z : B} {x x' : a ⟶ z}
    (α : x ⟶ x') : EndComm (λ_ x) (λ_ x') α α := by
  simp [EndComm]

/-- The 2-cells of the left unitor. -/
theorem leftTri_endComm (leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
    {a b : Obj} {i : Hom a a} {f : Hom a b} {ι : idObj id a ⟶ i} {χ : compObj comp i f ⟶ f}
    (γ : compHom comp ι (𝟙 f) ≫ χ ≅ lApp leftUnitor f) {A : Hom a b} {x x' : A ⟶ f} (α : x ⟶ x') :
    EndComm (leftTri leftUnitor γ x) (leftTri leftUnitor γ x') α
      ((comp a a b).map₂ (𝟙 ι ×ₘ α) ▷ χ) := by
  refine ((leftUnitor a b).hom.appTri_endComm (o := f) (z := f) (p := compHom comp ι (𝟙 f) ≫ χ)
    (q := 𝟙 f) (ρ_ _ ≪≫ γ.symm) α).conjTri ?_ (rightUnitor_naturality α)
  refine (comp a a b).mapTri_naturality (o := (i, f)) χ (t := ((id a).map₂ (𝟙 (𝟙 pt)) ×ₘ α))
    (u := idHom id a ×ₘ x) (u' := idHom id a ×ₘ x') (y := ι ×ₘ 𝟙 f)
    (n := Iso.prod (unitTri ι) (ρ_ x)) (n' := Iso.prod (unitTri ι) (ρ_ x')) (α := (𝟙 ι ×ₘ α))
    (Prod.ext ?_ (rightUnitor_naturality α))
  change (id a).map₂ (𝟙 (𝟙 pt)) ▷ ι ≫ (unitTri ι).hom = (unitTri ι).hom ≫ 𝟙 ι
  simp

/-- The 2-cells of the right unitor. -/
theorem rightTri_endComm (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))
    {a b : Obj} {i : Hom b b} {f : Hom a b} {ι : idObj id b ⟶ i} {χ : compObj comp f i ⟶ f}
    (δ : compHom comp (𝟙 f) ι ≫ χ ≅ rApp rightUnitor f) {A : Hom a b} {x x' : A ⟶ f} (α : x ⟶ x') :
    EndComm (rightTri rightUnitor δ x) (rightTri rightUnitor δ x') α
      ((comp a b b).map₂ (α ×ₘ 𝟙 ι) ▷ χ) := by
  refine ((rightUnitor a b).hom.appTri_endComm (o := f) (z := f) (p := compHom comp (𝟙 f) ι ≫ χ)
    (q := 𝟙 f) (ρ_ _ ≪≫ δ.symm) α).conjTri ?_ (rightUnitor_naturality α)
  refine (comp a b b).mapTri_naturality (o := (f, i)) χ (t := (α ×ₘ (id b).map₂ (𝟙 (𝟙 pt))))
    (u := x ×ₘ idHom id b) (u' := x' ×ₘ idHom id b) (y := 𝟙 f ×ₘ ι)
    (n := Iso.prod (ρ_ x) (unitTri ι)) (n' := Iso.prod (ρ_ x') (unitTri ι)) (α := (α ×ₘ 𝟙 ι))
    (Prod.ext (rightUnitor_naturality α) ?_)
  change (id b).map₂ (𝟙 (𝟙 pt)) ▷ ι ≫ (unitTri ι).hom = (unitTri ι).hom ≫ 𝟙 ι
  simp

/-- The 2-cells of the associator. -/
theorem assocTri_endComm (associator : ∀ a b c d : Obj,
      Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
    {a b c d : Obj} {f₀₁ : Hom a b} {f₁₂ : Hom b c} {f₂₃ : Hom c d} {f₀₂ : Hom a c} {f₁₃ : Hom b d}
    {f₀₃ : Hom a d} {χ₀₁₂ : compObj comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₂₃ : compObj comp f₀₂ f₂₃ ⟶ f₀₃}
    {χ₁₂₃ : compObj comp f₁₂ f₂₃ ⟶ f₁₃} {χ₀₁₃ : compObj comp f₀₁ f₁₃ ⟶ f₀₃}
    (ω : assocApp associator f₀₁ f₁₂ f₂₃ ≫ compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
      compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃) {A : Hom a b} {B : Hom b c} {C : Hom c d} {x x' : A ⟶ f₀₁}
    {y y' : B ⟶ f₁₂} {z z' : C ⟶ f₂₃} (α : x ⟶ x') (β : y ⟶ y') (γ : z ⟶ z') :
    EndComm (assocTri associator ω x y z) (assocTri associator ω x' y' z')
      ((comp a b d).map₂ (α ×ₘ ((comp b c d).map₂ (β ×ₘ γ) ▷ χ₁₂₃)) ▷ χ₀₁₃)
      ((comp a c d).map₂ (((comp a b c).map₂ (α ×ₘ β) ▷ χ₀₁₂) ×ₘ γ) ▷ χ₀₂₃) := by
  refine ((associator a b c d).hom.appTri_endComm (o := ((f₀₁, f₁₂), f₂₃)) ω (a := ((A, B), C))
    (x := (x ×ₘ y) ×ₘ z) (x' := (x' ×ₘ y') ×ₘ z') ((α ×ₘ β) ×ₘ γ)).conjTri ?_ ?_
  · refine (comp a c d).mapTri_naturality (a := (compObj comp A B, C)) (o := (f₀₂, f₂₃)) χ₀₂₃
      (t := ((comp a b c).map₂ (α ×ₘ β) ×ₘ γ)) (u := compHom comp x y ×ₘ z)
      (u' := compHom comp x' y' ×ₘ z') (y := χ₀₁₂ ×ₘ 𝟙 f₂₃)
      (n := Iso.prod (Iso.refl (compHom comp x y ≫ χ₀₁₂)) (ρ_ z))
      (n' := Iso.prod (Iso.refl (compHom comp x' y' ≫ χ₀₁₂)) (ρ_ z'))
      (α := ((comp a b c).map₂ (α ×ₘ β) ▷ χ₀₁₂) ×ₘ γ)
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (rightUnitor_naturality γ))
  · refine (comp a b d).mapTri_naturality (a := (A, compObj comp B C)) (o := (f₀₁, f₁₃)) χ₀₁₃
      (t := (α ×ₘ (comp b c d).map₂ (β ×ₘ γ))) (u := x ×ₘ compHom comp y z)
      (u' := x' ×ₘ compHom comp y' z') (y := 𝟙 f₀₁ ×ₘ χ₁₂₃)
      (n := Iso.prod (ρ_ x) (Iso.refl (compHom comp y z ≫ χ₁₂₃)))
      (n' := Iso.prod (ρ_ x') (Iso.refl (compHom comp y' z' ≫ χ₁₂₃)))
      (α := α ×ₘ ((comp b c d).map₂ (β ×ₘ γ) ▷ χ₁₂₃))
      (Prod.ext (rightUnitor_naturality α) ((Category.comp_id _).trans (Category.id_comp _).symm))

end StatementNotions.SegalTricategory
