import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Balance

/-!
# The projection of triples to an iterated composite

For composites `P` of `C` and `D` and `T` of `P` and `G`, triples are projected to `T` by a
monoidal functor, and the two middle isomorphisms become isomorphisms between values of this
projection which cross every triple by the half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
  (G : Type u₃) [Category.{v₃} G] [MonoidalCategory G]

/-- A triple, bracketed to the left. -/
@[simps]
def prodLeftBracket : C × (D × G) ⥤ (C × D) × G where
  obj x := ((x.1, x.2.1), x.2.2)
  map f := (f.1 ×ₘ f.2.1) ×ₘ f.2.2

/-- Bracketing to the left is strictly monoidal. -/
instance prodLeftBracket.monoidal : (prodLeftBracket C D G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        all_goals change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        all_goals simp
      left_unitality := fun x ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        all_goals change (λ_ _).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
        all_goals simp
      right_unitality := fun x ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        all_goals change (ρ_ _).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
        all_goals simp }

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] (Ψ : X × Y ⥤ T) [Ψ.Monoidal]

/-- The tensor product of images of pairs of morphisms is the image of their tensor product. -/
theorem whiskerLeft_prodMap (z : X × Y) {a a' : X} {b b' : Y} (f : a ⟶ a') (g : b ⟶ b') :
    δ Ψ z (a, b) ≫ Ψ.obj z ◁ Ψ.map (f ×ₘ g) ≫ μ Ψ z (a', b') =
      Ψ.map ((z.1 ◁ f) ×ₘ (z.2 ◁ g)) := by
  rw [μ_natural_right, Functor.Monoidal.δ_μ_assoc]
  rfl

/-- The tensor product of images of pairs of morphisms is the image of their tensor product. -/
theorem whiskerRight_prodMap (z : X × Y) {a a' : X} {b b' : Y} (f : a ⟶ a') (g : b ⟶ b') :
    δ Ψ (a, b) z ≫ Ψ.map (f ×ₘ g) ▷ Ψ.obj z ≫ μ Ψ (a', b') z =
      Ψ.map ((f ▷ z.1) ×ₘ (g ▷ z.2)) := by
  rw [μ_natural_left, Functor.Monoidal.δ_μ_assoc]
  rfl

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal]

/-- Regrouping a morphism whiskered on the left between the tensor comparisons. -/
theorem conj_whiskerLeft {x u a b y : X} (f : x ⟶ u ⊗ a) (m : Φ.obj a ⟶ Φ.obj b)
    (g : u ⊗ b ⟶ y) :
    (Φ.map f ≫ δ Φ u a) ≫ Φ.obj u ◁ m ≫ μ Φ u b ≫ Φ.map g =
      Φ.map f ≫ (δ Φ u a ≫ Φ.obj u ◁ m ≫ μ Φ u b) ≫ Φ.map g := by
  simp

/-- Regrouping a morphism whiskered on the right between the tensor comparisons. -/
theorem conj_whiskerRight {x u a b y : X} (f : x ⟶ a ⊗ u) (m : Φ.obj a ⟶ Φ.obj b)
    (g : b ⊗ u ⟶ y) :
    (Φ.map f ≫ δ Φ a u) ≫ m ▷ Φ.obj u ≫ μ Φ b u ≫ Φ.map g =
      Φ.map f ≫ (δ Φ a u ≫ m ▷ Φ.obj u ≫ μ Φ b u) ≫ Φ.map g := by
  simp

omit [MonoidalCategory X] [MonoidalCategory T] [Φ.Monoidal] in
/-- Nested conjugates by images, composed. -/
theorem map_conj_assoc {x x' y y' a b : X} {m : Φ.obj a ⟶ Φ.obj b}
    {f₁ : x ⟶ x'} {f₂ : x' ⟶ a} {g₂ : b ⟶ y'} {g₁ : y' ⟶ y} {f : x ⟶ a} {g : b ⟶ y}
    (hf : f₁ ≫ f₂ = f) (hg : g₂ ≫ g₁ = g) :
    Φ.map f₁ ≫ (Φ.map f₂ ≫ m ≫ Φ.map g₂) ≫ Φ.map g₁ = Φ.map f ≫ m ≫ Φ.map g := by
  subst hf hg
  simp

/-- An isomorphism commuting with crossings commutes with them inversely. -/
theorem crossing_inv {p a b : T} (θ : a ≅ b) (c : a ⊗ p ⟶ p ⊗ a) (c' : b ⊗ p ⟶ p ⊗ b)
    (h : c ≫ p ◁ θ.hom = θ.hom ▷ p ≫ c') : θ.inv ▷ p ≫ c = c' ≫ p ◁ θ.inv := by
  rw [← cancel_mono (p ◁ θ.hom), Category.assoc, h, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
  simp

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] (Ψ : X × Y ⥤ T) [Ψ.Monoidal]

/-- A crossing of pairs after the inverse tensor comparison is the image of the crossing. -/
theorem δ_pairCrossing (Z : DrinfeldCenter X) (W : DrinfeldCenter Y) (p : X × Y) {t : T}
    (f : Ψ.obj p ⊗ Ψ.obj (Z.1, W.1) ⟶ t) :
    δ Ψ (Z.1, W.1) p ≫ pairCrossing Ψ Z W p ≫ f =
      Ψ.map ((Z.2.β p.1).hom ×ₘ (W.2.β p.2).hom) ≫ δ Ψ p (Z.1, W.1) ≫ f := by
  simp [pairCrossing]

end

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)

/-- The projection of triples to an iterated composite. -/
abbrev tripleProj : C.carrier × (D.carrier × G.carrier) ⥤ T.carrier :=
  prodLeftBracket C.carrier D.carrier G.carrier ⋙ γP.proj.prod (𝟭 G.carrier) ⋙ γT.proj

/-- The tensor comparison of the projection of triples. -/
theorem tripleProj_μ (x y : C.carrier × (D.carrier × G.carrier)) :
    μ (tripleProj γP γT) x y = μ γT.proj _ _ ≫
      γT.proj.map (μ γP.proj (x.1, x.2.1) (y.1, y.2.1) ×ₘ 𝟙 (x.2.2 ⊗ y.2.2)) := by
  refine (Functor.LaxMonoidal.comp_μ _ _ x y).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_μ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (γT.proj.map_comp _ _).symm.trans (congrArg γT.proj.map (Prod.ext ?_ ?_))
  · change μ γP.proj (x.1, x.2.1) (y.1, y.2.1) ≫ γP.proj.map (𝟙 _) = μ γP.proj _ _
    simp
  · exact (Category.comp_id _)

/-- The inverse of the tensor comparison of the projection of triples. -/
theorem tripleProj_δ (x y : C.carrier × (D.carrier × G.carrier)) :
    δ (tripleProj γP γT) x y =
      γT.proj.map (δ γP.proj (x.1, x.2.1) (y.1, y.2.1) ×ₘ 𝟙 (x.2.2 ⊗ y.2.2)) ≫
        δ γT.proj (γP.proj.obj (x.1, x.2.1), x.2.2) (γP.proj.obj (y.1, y.2.1), y.2.2) := by
  refine (Functor.OplaxMonoidal.comp_δ _ _ x y).trans ?_
  refine (congrArg (_ ≫ ·) (Functor.OplaxMonoidal.comp_δ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (γT.proj.map_comp _ _).symm.trans (congrArg γT.proj.map (Prod.ext ?_ ?_))
  · change γP.proj.map (𝟙 _) ≫ δ γP.proj (x.1, x.2.1) (y.1, y.2.1) = δ γP.proj _ _
    simp
  · exact (Category.comp_id _)

/-- The unit comparison of the projection of triples. -/
theorem tripleProj_ε :
    ε (tripleProj γP γT) = ε γT.proj ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (𝟙_ G.carrier)) := by
  refine (Functor.LaxMonoidal.comp_ε _ _).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (γT.proj.map_comp _ _).symm.trans (congrArg γT.proj.map (Prod.ext ?_ ?_))
  · change ε γP.proj ≫ γP.proj.map (𝟙 _) = ε γP.proj
    simp
  · exact (Category.comp_id _)

/-- The image of a middle object of `B` in `C`, as a triple. -/
noncomputable abbrev leftB (b : B.carrier) : C.carrier × (D.carrier × G.carrier) :=
  (C.rightFunctor.obj b, (𝟙_ D.carrier, 𝟙_ G.carrier))

/-- The image of a middle object of `B` in `D`, as a triple. -/
noncomputable abbrev rightB (b : B.carrier) : C.carrier × (D.carrier × G.carrier) :=
  (𝟙_ C.carrier, (D.leftFunctor.obj b, 𝟙_ G.carrier))

/-- The image of a middle object of `E` in `D`, as a triple. -/
noncomputable abbrev leftE (e : E.carrier) : C.carrier × (D.carrier × G.carrier) :=
  (𝟙_ C.carrier, (D.rightFunctor.obj e, 𝟙_ G.carrier))

/-- The image of a middle object of `E` in `G`, as a triple. -/
noncomputable abbrev rightE (e : E.carrier) : C.carrier × (D.carrier × G.carrier) :=
  (𝟙_ C.carrier, (𝟙_ D.carrier, G.leftFunctor.obj e))

/-- The middle isomorphism over `B` between values of the projection of triples. -/
noncomputable def tripleMiddleB (b : B.carrier) :
    (tripleProj γP γT).obj (leftB b) ⟶ (tripleProj γP γT).obj (rightB b) :=
  γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ G.carrier))

/-- The middle isomorphism over `E` between values of the projection of triples. -/
noncomputable def tripleMiddleE (e : E.carrier) :
    (tripleProj γP γT).obj (leftE e) ⟶ (tripleProj γP γT).obj (rightE e) :=
  γT.proj.map (γP.rightIso.inv.app e ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ γT.middle.hom.app e ≫
    γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.leftFunctor.obj e))

/-- Tensoring the middle isomorphism over `B` with a triple is tensoring it in `P`. -/
theorem whiskeredMiddle_tripleMiddleB (z : C.carrier × (D.carrier × G.carrier)) (b : B.carrier) :
    whiskeredMiddle (tripleProj γP γT) (tripleMiddleB γP γT) z b =
      γT.proj.map (whiskeredMiddle
        (l := fun b ↦ (C.rightFunctor.obj b, 𝟙_ D.carrier))
        (r := fun b ↦ (𝟙_ C.carrier, D.leftFunctor.obj b)) γP.proj
        (fun b ↦ γP.middle.hom.app b) (z.1, z.2.1) b ×ₘ 𝟙 (z.2.2 ⊗ 𝟙_ G.carrier)) := by
  have h := whiskerLeft_prodMap γT.proj (γP.proj.obj (z.1, z.2.1), z.2.2)
    (γP.middle.hom.app b) (𝟙 (𝟙_ G.carrier))
  rw [whiskeredMiddle, tripleProj_δ, tripleProj_μ]
  refine (Category.assoc _ _ _).trans ?_
  erw [reassoc_of% h]
  erw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg γT.proj.map (Prod.ext rfl ?_)
  change 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- The middle isomorphisms over `B` cross triples by the half-braidings. -/
theorem tripleMiddleB_crosses (b : B.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    δ (tripleProj γP γT) (leftB b) y ≫ tripleMiddleB γP γT b ▷ (tripleProj γP γT).obj y ≫
        μ (tripleProj γP γT) (rightB b) y =
      (tripleProj γP γT).map (((C.central.right.obj b).2.β y.1).hom ×ₘ
          (((𝟙_ (DrinfeldCenter D.carrier)).2.β y.2.1).hom ×ₘ
            ((𝟙_ (DrinfeldCenter G.carrier)).2.β y.2.2).hom)) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleB γP γT) y b ≫
          (tripleProj γP γT).map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).inv ×ₘ
            (((D.central.left.obj b).2.β y.2.1).inv ×ₘ
              ((𝟙_ (DrinfeldCenter G.carrier)).2.β y.2.2).inv)) := by
  have h := whiskerRight_prodMap γT.proj (γP.proj.obj (y.1, y.2.1), y.2.2)
    (γP.middle.hom.app b) (𝟙 (𝟙_ G.carrier))
  rw [whiskeredMiddle_tripleMiddleB, tripleProj_δ, tripleProj_μ]
  refine (Category.assoc _ _ _).trans ?_
  erw [reassoc_of% h]
  dsimp only [Functor.comp_map, Functor.prod_map, prodLeftBracket_map, Functor.id_map]
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg γT.proj.map (Prod.ext (γP.middle_whiskerRight b (y.1, y.2.1)) ?_)
  change 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ 𝟙 _ =
    ((λ_ y.2.2).hom ≫ (ρ_ y.2.2).inv) ≫ 𝟙 _ ≫ (ρ_ y.2.2).hom ≫ (λ_ y.2.2).inv
  simp

/-- Tensoring the middle isomorphism over `E` with a triple is tensoring it in `T`, up to the
identifications in `P`. -/
theorem whiskeredMiddle_tripleMiddleE (z : C.carrier × (D.carrier × G.carrier)) (e : E.carrier) :
    whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e =
      γT.proj.map ((δ γP.proj (z.1, z.2.1) (𝟙_ C.carrier, D.rightFunctor.obj e) ≫
          γP.proj.obj (z.1, z.2.1) ◁ γP.rightIso.inv.app e) ×ₘ 𝟙 (z.2.2 ⊗ 𝟙_ G.carrier)) ≫
        whiskeredMiddle (l := fun e ↦ (P.rightFunctor.obj e, 𝟙_ G.carrier))
          (r := fun e ↦ (𝟙_ P.carrier, G.leftFunctor.obj e)) γT.proj
          (fun e ↦ γT.middle.hom.app e) (γP.proj.obj (z.1, z.2.1), z.2.2) e ≫
        γT.proj.map ((γP.proj.obj (z.1, z.2.1) ◁ ε γP.proj ≫
          μ γP.proj (z.1, z.2.1) (𝟙_ C.carrier, 𝟙_ D.carrier)) ×ₘ
            𝟙 (z.2.2 ⊗ G.leftFunctor.obj e)) := by
  let w : P.carrier × G.carrier := (γP.proj.obj (z.1, z.2.1), z.2.2)
  have h := whiskerLeft_conj γT.proj w
    (x₂ := (P.rightFunctor.obj e, 𝟙_ G.carrier)) (x₃ := (𝟙_ P.carrier, G.leftFunctor.obj e))
    (γP.rightIso.inv.app e ×ₘ 𝟙 (𝟙_ G.carrier)) (γT.middle.hom.app e)
    (ε γP.proj ×ₘ 𝟙 (G.leftFunctor.obj e))
  rw [whiskeredMiddle, tripleProj_δ, tripleProj_μ]
  refine (conj_whiskerLeft γT.proj (u := w)
    (a := (γP.proj.obj (𝟙_ C.carrier, D.rightFunctor.obj e), 𝟙_ G.carrier))
    (b := (γP.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier), G.leftFunctor.obj e)) _
    (tripleMiddleE γP γT e) _).trans ?_
  refine (congrArg (fun t ↦ γT.proj.map _ ≫ t ≫ γT.proj.map _) h).trans ?_
  refine map_conj_assoc γT.proj (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · change 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _
    simp
  · change _ ◁ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- The crossing of the central functor of `E` into `P` past pairs, through the crossing in
`D`. -/
theorem rightIso_inv_crossing (e : E.carrier) (y : C.carrier × D.carrier) :
    δ γP.proj (𝟙_ C.carrier, D.rightFunctor.obj e) y ≫
        γP.rightIso.inv.app e ▷ γP.proj.obj y ≫
          ((P.central.right.obj e).2.β (γP.proj.obj y)).hom =
      γP.proj.map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom ×ₘ
          ((D.central.right.obj e).2.β y.2).hom) ≫
        δ γP.proj y (𝟙_ C.carrier, D.rightFunctor.obj e) ≫
          γP.proj.obj y ◁ γP.rightIso.inv.app e :=
  (congrArg (_ ≫ ·) (crossing_inv (γP.rightIso.app e) _ _ (γP.rightIso_crossing e y))).trans
    (δ_pairCrossing γP.proj (𝟙_ (DrinfeldCenter C.carrier)) (D.central.right.obj e) y _)

/-- The middle isomorphisms over `E` cross triples by the half-braidings. -/
theorem tripleMiddleE_crosses (e : E.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    δ (tripleProj γP γT) (leftE e) y ≫ tripleMiddleE γP γT e ▷ (tripleProj γP γT).obj y ≫
        μ (tripleProj γP γT) (rightE e) y =
      (tripleProj γP γT).map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom ×ₘ
          (((D.central.right.obj e).2.β y.2.1).hom ×ₘ
            ((𝟙_ (DrinfeldCenter G.carrier)).2.β y.2.2).hom)) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) y e ≫
          (tripleProj γP γT).map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).inv ×ₘ
            (((𝟙_ (DrinfeldCenter D.carrier)).2.β y.2.1).inv ×ₘ
              ((G.central.left.obj e).2.β y.2.2).inv)) := by
  let w : P.carrier × G.carrier := (γP.proj.obj (y.1, y.2.1), y.2.2)
  have h := whiskerRight_conj γT.proj w
    (x₂ := (P.rightFunctor.obj e, 𝟙_ G.carrier)) (x₃ := (𝟙_ P.carrier, G.leftFunctor.obj e))
    (γP.rightIso.inv.app e ×ₘ 𝟙 (𝟙_ G.carrier)) (γT.middle.hom.app e)
    (ε γP.proj ×ₘ 𝟙 (G.leftFunctor.obj e))
  rw [whiskeredMiddle_tripleMiddleE, tripleProj_δ, tripleProj_μ]
  refine (conj_whiskerRight γT.proj (u := w)
    (a := (γP.proj.obj (𝟙_ C.carrier, D.rightFunctor.obj e), 𝟙_ G.carrier))
    (b := (γP.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier), G.leftFunctor.obj e)) _
    (tripleMiddleE γP γT e) _).trans ?_
  refine (congrArg (fun t ↦ γT.proj.map _ ≫ t ≫ γT.proj.map _)
    (h.trans (congrArg (fun t ↦ γT.proj.map _ ≫ t ≫ γT.proj.map _)
      (γT.middle_whiskerRight e w)))).trans ?_
  refine map_conj_congr γT.proj (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact rightIso_inv_crossing γP e (y.1, y.2.1)
  · change 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ ((λ_ y.2.2).hom ≫ (ρ_ y.2.2).inv) =
      ((λ_ y.2.2).hom ≫ (ρ_ y.2.2).inv) ≫ 𝟙 _
    simp
  · change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ ε γP.proj ▷ _ ≫ μ γP.proj (𝟙_ _) (y.1, y.2.1) =
      (_ ◁ ε γP.proj ≫ μ γP.proj (y.1, y.2.1) (𝟙_ _)) ≫
        γP.proj.map (((ρ_ y.1).hom ≫ (λ_ y.1).inv) ×ₘ ((ρ_ y.2.1).hom ≫ (λ_ y.2.1).inv))
    have e₁ := Functor.LaxMonoidal.right_unitality γP.proj (y.1, y.2.1)
    have e₂ : (λ_ (γP.proj.obj (y.1, y.2.1))).inv ≫ ε γP.proj ▷ _ ≫
        μ γP.proj (𝟙_ _) (y.1, y.2.1) = γP.proj.map (λ_ (y.1, y.2.1)).inv := by simp
    rw [Category.assoc, e₂, e₁, Category.assoc, Category.assoc]
    erw [← Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  · change ((G.central.left.obj e).2.β y.2.2).inv ≫ 𝟙 _ ▷ _ ≫ 𝟙 _ =
      𝟙 _ ≫ ((G.central.left.obj e).2.β y.2.2).inv
    simp

end CentralAlgebraComposition

end Canon
