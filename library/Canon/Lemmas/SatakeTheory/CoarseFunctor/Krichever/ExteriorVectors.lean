import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UnitCoordinates
import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda

/-!
# Products of vectors in exterior products

Let `G` be a monoidal functor, for example the fibre of sheaves at a point.  The maps from the unit
to the values of `G` are vectors in fibres.  Vectors in the fibres of the factors of an exterior
product have a product.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.exteriorVector`: the product of vectors.
* `SatakeTheory.CoarseFunctor.isSpanning_exteriorVector`: products of spanning vectors are spanning.
* `SatakeTheory.CoarseFunctor.exists_exteriorProduct_comp_iso`,
  `SatakeTheory.CoarseFunctor.exists_exteriorProduct_tensor_iso`: monoidal functors and tensor
  products.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace SatakeTheory.CoarseFunctor

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D D' E : Type*} [Category* D]
  [MonoidalCategory D] [Category* D'] [MonoidalCategory D'] [Category* E] [MonoidalCategory E]

/-- Coordinates along a product of maps from the unit. -/
theorem coordAt_coordAt {A B Y N : E} (a : 𝟙_ E ⟶ A) (b : 𝟙_ E ⟶ B) (g : A ⊗ B ⊗ Y ⟶ N) :
    coordAt b (coordAt a g) = coordAt ((λ_ (𝟙_ E)).inv ≫ (a ⊗ₘ b)) ((α_ A B Y).hom ≫ g) := by
  have h : ((λ_ (𝟙_ E)).inv ≫ (a ⊗ₘ b)) ▷ Y ≫ (α_ _ _ _).hom =
      (λ_ _).inv ≫ _ ◁ (b ▷ _) ≫ a ▷ _ := by
    rw [tensorHom_def']
    simp
  rw [coordAt, coordAt, coordAt, reassoc_of% h, leftUnitor_inv_naturality_assoc (b ▷ Y)]

section Product

variable (G : D ⥤ E) [G.LaxMonoidal] {A B C A' B' C' : D}

/-- The product of two vectors in the values of a monoidal functor. -/
def vectorMul (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) : 𝟙_ E ⟶ G.obj (A ⊗ B) :=
  (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ G A B

variable {G} (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) (c : 𝟙_ E ⟶ G.obj C)

theorem vectorMul_map (f : A ⟶ A') (g : B ⟶ B') :
    vectorMul G a b ≫ G.map (f ⊗ₘ g) = vectorMul G (a ≫ G.map f) (b ≫ G.map g) := by
  simp [vectorMul, ← tensorHom_comp_tensorHom]

theorem vectorMul_whiskerLeft (g : B ⟶ B') :
    vectorMul G a b ≫ G.map (A ◁ g) = vectorMul G a (b ≫ G.map g) := by
  rw [← id_tensorHom, vectorMul_map, G.map_id, Category.comp_id]

theorem vectorMul_whiskerRight (f : A ⟶ A') :
    vectorMul G a b ≫ G.map (f ▷ B) = vectorMul G (a ≫ G.map f) b := by
  rw [← tensorHom_id, vectorMul_map, G.map_id, Category.comp_id]

theorem vectorMul_assoc :
    vectorMul G (vectorMul G a b) c ≫ G.map (α_ A B C).hom =
      vectorMul G a (vectorMul G b c) := by
  let V := G ⋙ coyoneda.obj (Opposite.op (𝟙_ E))
  let t : (V.obj A ⊗ V.obj B) ⊗ V.obj C := ((a, b), c)
  have e {X Y : D} (x : 𝟙_ E ⟶ G.obj X) (y : 𝟙_ E ⟶ G.obj Y) :
      ((λ_ (𝟙_ E)).inv ≫ (x ⊗ₘ y)) ≫ μ G X Y = vectorMul G x y := Category.assoc _ _ _
  rw [← e, ← e, ← e, ← e]
  exact ConcreteCategory.congr_hom (associativity V A B C) t

theorem vectorMul_assoc_inv :
    vectorMul G a (vectorMul G b c) ≫ G.map (α_ A B C).inv =
      vectorMul G (vectorMul G a b) c := by
  rw [← vectorMul_assoc, Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]

variable [BraidedCategory D] [BraidedCategory E]

theorem vectorMul_braiding {G : D ⥤ E} [G.LaxBraided] (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) :
    vectorMul G a b ≫ G.map (β_ A B).hom = vectorMul G b a := by
  rw [vectorMul, Category.assoc, Category.assoc, Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]
  simp [vectorMul, unitors_inv_equal]

/-- Products of vectors in four factors. -/
theorem vectorMul_tensorμ {G : D ⥤ E} [G.LaxBraided] (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B)
    (a' : 𝟙_ E ⟶ G.obj A') (b' : 𝟙_ E ⟶ G.obj B') :
    vectorMul G (vectorMul G a b) (vectorMul G a' b') ≫ G.map (tensorμ A B A' B') =
      vectorMul G (vectorMul G a a') (vectorMul G b b') := by
  rw [tensorμ]
  simp only [Functor.map_comp]
  rw [← Category.assoc, vectorMul_assoc, ← Category.assoc, vectorMul_whiskerLeft,
    vectorMul_assoc_inv, ← Category.assoc, vectorMul_whiskerLeft, vectorMul_whiskerRight,
    vectorMul_braiding, ← Category.assoc, vectorMul_whiskerLeft, vectorMul_assoc,
    vectorMul_assoc_inv]

end Product

section Vectors

variable {F : ∀ i, 𝒜 i ⥤ D} (G : D ⥤ E) {C : ∀ i, 𝒜 i}

/-- The product of vectors along a list. -/
def exteriorVector [G.LaxMonoidal] (u : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) :
    (l : List I) → (𝟙_ E ⟶ G.obj ((exteriorProduct F l).obj C))
  | [] => ε G
  | i :: l => vectorMul G (u i) (exteriorVector u l)

/-- Maps from a fibre are determined by their values on vectors, also with a parameter. -/
def IsSpanning {κ : Type*} {A : E} (c : κ → (𝟙_ E ⟶ A)) : Prop :=
  ∀ (Y Q : E) (g g' : A ⊗ Y ⟶ Q), (∀ i, coordAt (c i) g = coordAt (c i) g') → g = g'

/-- The product of vectors depends on the factors in the list. -/
theorem exteriorVector_congr [G.LaxMonoidal] {u u' : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))}
    {l : List I} (h : ∀ i ∈ l, u i = u' i) : exteriorVector G u l = exteriorVector G u' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (vectorMul G) (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- Monoidal transformations keep products of vectors. -/
theorem exteriorVector_app {G G' : D ⥤ E} [G.LaxMonoidal] [G'.LaxMonoidal] (τ : G ⟶ G')
    [NatTrans.IsMonoidal τ] (u : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) (l : List I) :
    exteriorVector G u l ≫ τ.app _ = exteriorVector G' (fun i => u i ≫ τ.app _) l := by
  induction l with
  | nil => exact NatTrans.IsMonoidal.unit
  | cons i l ih =>
    have h {A B : D} (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) :
        vectorMul G a b ≫ τ.app (A ⊗ B) = vectorMul G' (a ≫ τ.app A) (b ≫ τ.app B) := by
      rw [vectorMul, Category.assoc, Category.assoc, NatTrans.IsMonoidal.tensor,
        tensorHom_comp_tensorHom_assoc, vectorMul]
    exact (h _ _).trans (congrArg (vectorMul G' _) ih)

/-- **Products of spanning vectors are spanning.** -/
theorem isSpanning_exteriorVector [G.Monoidal] {κ : Type*} [Nonempty κ]
    {u : ∀ i, κ → (𝟙_ E ⟶ G.obj ((F i).obj (C i)))} (hu : ∀ i, IsSpanning (u i)) {l : List I}
    (hl : l.Nodup) : IsSpanning fun p : I → κ => exteriorVector G (fun i => u i (p i)) l := by
  classical
  induction l with
  | nil =>
    intro Y Q g g' h
    have h := h fun _ => Classical.arbitrary κ
    exact (cancel_epi (ε G ▷ Y)).1 ((cancel_epi (λ_ Y).inv).1 h)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    intro Y Q g g' h
    let e : G.obj ((F i).obj (C i)) ⊗ G.obj ((exteriorProduct F l).obj C) ⊗ Y ≅
      G.obj ((exteriorProduct F (i :: l)).obj C) ⊗ Y :=
        (α_ _ _ _).symm ≪≫ whiskerRightIso (μIso G _ _) Y
    refine (cancel_epi e.hom).1 (hu i _ _ _ _ fun j => ih hl _ _ _ _ fun p => ?_)
    let q := Function.update p i j
    have hq : exteriorVector G (fun a => u a (q a)) (i :: l) =
        vectorMul G (u i j) (exteriorVector G (fun a => u a (p a)) l) :=
      congrArg₂ (vectorMul G) (congrArg (u i) (Function.update_self i j p))
        (exteriorVector_congr G fun a ha => congrArg (u a)
          (Function.update_of_ne (fun h : a = i => hi (h ▸ ha)) j p))
    have key (g : G.obj ((exteriorProduct F (i :: l)).obj C) ⊗ Y ⟶ Q) :
        coordAt (exteriorVector G (fun a => u a (p a)) l) (coordAt (u i j) (e.hom ≫ g)) =
          coordAt (exteriorVector G (fun a => u a (q a)) (i :: l)) g := by
      have h' : (α_ _ _ _).hom ≫ e.hom ≫ g = μ G _ _ ▷ Y ≫ g :=
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Iso.hom_inv_id_assoc _ _)
      rw [coordAt_coordAt, hq]
      exact (congrArg (coordAt _) h').trans ((coordAt_comp _ _ _).symm.trans
        (congrArg (coordAt · g) (Category.assoc _ _ _)))
    exact (key g).trans ((h q).trans (key g').symm)

end Vectors

/-- **Monoidal functors** carry exterior products to exterior products, with their vectors. -/
theorem exists_exteriorProduct_comp_iso {F : ∀ i, 𝒜 i ⥤ D'} (p : D' ⥤ D) [p.Monoidal] (G : D ⥤ E)
    [G.Monoidal] (C : ∀ i, 𝒜 i) (l : List I) :
    ∃ θ : p.obj ((exteriorProduct F l).obj C) ≅ (exteriorProduct (fun i => F i ⋙ p) l).obj C,
      ∀ u : ∀ i, 𝟙_ E ⟶ (p ⋙ G).obj ((F i).obj (C i)),
        exteriorVector (p ⋙ G) u l ≫ G.map θ.hom =
          exteriorVector (F := fun i => F i ⋙ p) G u l := by
  induction l with
  | nil =>
    refine ⟨(εIso p).symm, fun u => (Category.assoc _ _ _).trans ?_⟩
    exact (congrArg (ε G ≫ ·) ((G.map_comp _ _).symm.trans ((congrArg G.map (ε_η p)).trans
      (G.map_id _)))).trans (Category.comp_id _)
  | cons i l ih =>
    obtain ⟨θ, hθ⟩ := ih
    refine ⟨(μIso p _ _).symm ≪≫ (Iso.refl _ ⊗ᵢ θ), fun u => ?_⟩
    have h {A B : D'} (a : 𝟙_ E ⟶ G.obj (p.obj A)) (b : 𝟙_ E ⟶ G.obj (p.obj B)) :
        vectorMul (p ⋙ G) a b ≫ G.map (δ p A B) = vectorMul G a b := by
      simp [vectorMul, ← Functor.map_comp]
    refine (congrArg (_ ≫ ·) (G.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h _ _)).trans ((vectorMul_map _ _ _ _).trans
        (congrArg₂ (vectorMul G) ?_ (hθ u)))))
    exact (congrArg (u i ≫ ·) (G.map_id _)).trans (Category.comp_id _)

variable {ℬ 𝒬 : I → Type*} [∀ i, Category* (ℬ i)] [∀ i, Category* (𝒬 i)]

/-- **Exterior products of tensor products**, with their vectors. -/
theorem exists_exteriorProduct_tensor_iso [BraidedCategory D] [BraidedCategory E]
    {F : ∀ i, 𝒜 i ⥤ D} {F' : ∀ i, ℬ i ⥤ D} {K : ∀ i, 𝒬 i ⥤ D} (G : D ⥤ E) [G.LaxBraided]
    {A : ∀ i, 𝒜 i} {B : ∀ i, ℬ i} {Q : ∀ i, 𝒬 i}
    (k : ∀ i, (F i).obj (A i) ⊗ (F' i).obj (B i) ≅ (K i).obj (Q i)) (l : List I) :
    ∃ θ : (exteriorProduct F l).obj A ⊗ (exteriorProduct F' l).obj B ≅ (exteriorProduct K l).obj Q,
      ∀ (a : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (A i))) (b : ∀ i, 𝟙_ E ⟶ G.obj ((F' i).obj (B i))),
        vectorMul G (exteriorVector G a l) (exteriorVector G b l) ≫ G.map θ.hom =
          exteriorVector G (fun i => vectorMul G (a i) (b i) ≫ G.map (k i).hom) l := by
  induction l with
  | nil =>
    refine ⟨λ_ _, fun a b => ?_⟩
    change vectorMul G (ε G) (ε G) ≫ G.map (λ_ (𝟙_ D)).hom = ε G
    simp [vectorMul, tensorHom_def']
  | cons i l ih =>
    obtain ⟨θ, hθ⟩ := ih
    refine ⟨⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
      (k i ⊗ᵢ θ), fun a b => ?_⟩
    exact (congrArg (_ ≫ ·) (G.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (vectorMul_tensorμ _ _ _ _)).trans ((vectorMul_map _ _ _ _).trans
        (congrArg (vectorMul G _) (hθ a b)))))

end SatakeTheory.CoarseFunctor
