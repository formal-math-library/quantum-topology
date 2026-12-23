/-
Composition with an identity in a tricategory.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.StatementNotions.SegalNerve.Pentagon
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic

/-!
# Composition with an identity in a tricategory

Composition with an identity is equivalent to the identity pseudofunctor. So it is an equivalence on
3-morphisms, and it can be cancelled from the cells over a string.

* `StatementNotions.SegalTricategory.isEquivalence_unit_left`,
  `StatementNotions.SegalTricategory.isEquivalence_unit_right`: composition with an identity.
* `StatementNotions.SegalTricategory.of_tensorTri`,
  `StatementNotions.SegalTricategory.exists_tensorTri`: cells and triangles over a string.
-/

universe w v u u₀ w₁ v₁ u₁

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

/-- A pseudofunctor that is equivalent to the identity is an equivalence on 2-morphisms. -/
theorem isEquivalence_mapFunctor {A : Type*} [Bicategory A] {F : A ⥤ᵖ A}
    (e : Bicategory.Equivalence F (Pseudofunctor.id A)) (f g : A) :
    (F.mapFunctor f g).IsEquivalence := by
  refine Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
    (θ := e.hom) (fun x => ?_) f g
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_hom_app e x
  exact ⟨.mkOfAdjointifyCounit η ε, rfl⟩

section Unitors

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a} {a b : Obj}

/-- Composition with an identity on the left is an equivalence on 3-morphisms. -/
theorem isEquivalence_unit_left
    (leftUnitor : Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
    {p : idObj id a ⟶ idObj id a} (j : idHom id a ≅ p) (f g : Hom a b) :
    (Prod.sectR p (f ⟶ g) ⋙
      (comp a a b).mapFunctor (idObj id a, f) (idObj id a, g)).IsEquivalence := by
  have := isEquivalence_mapFunctor leftUnitor f g
  refine Functor.isEquivalence_of_iso (F := (idComp comp id a b).mapFunctor f g)
    (NatIso.ofComponents (fun r => (comp a a b).map₂Iso (Iso.prod j (Iso.refl r))) fun t => ?_)
  have h : (id a).map₂ (𝟙 (𝟙 pt)) ≫ j.hom = j.hom ≫ 𝟙 p := by simp
  exact ((comp a a b).map₂_comp _ _).symm.trans ((congrArg (comp a a b).map₂ (Prod.ext h
    ((Category.comp_id t).trans (Category.id_comp t).symm))).trans ((comp a a b).map₂_comp _ _))

/-- Composition with an identity on the right is an equivalence on 3-morphisms. -/
theorem isEquivalence_unit_right
    (rightUnitor : Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))
    {p : idObj id b ⟶ idObj id b} (j : idHom id b ≅ p) (f g : Hom a b) :
    (Prod.sectL (f ⟶ g) p ⋙
      (comp a b b).mapFunctor (f, idObj id b) (g, idObj id b)).IsEquivalence := by
  have := isEquivalence_mapFunctor rightUnitor f g
  refine Functor.isEquivalence_of_iso (F := (compId comp id a b).mapFunctor f g)
    (NatIso.ofComponents (fun r => (comp a b b).map₂Iso (Iso.prod (Iso.refl r) j)) fun t => ?_)
  have h : (id b).map₂ (𝟙 (𝟙 pt)) ≫ j.hom = j.hom ≫ 𝟙 p := by simp
  exact ((comp a b b).map₂_comp _ _).symm.trans ((congrArg (comp a b b).map₂ (Prod.ext
    ((Category.comp_id t).trans (Category.id_comp t).symm) h)).trans ((comp a b b).map₂_comp _ _))

end Unitors

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d : 𝒯.Obj}

/-- The associators of a tricategory are equivalences. -/
theorem isEquivalence_assocApp (f : 𝒯.Hom a b) (g : 𝒯.Hom b c) (h : 𝒯.Hom c d) :
    Bicategory.IsEquivalence (assocApp 𝒯.associator f g h) :=
  isEquivalence_hom_app _ _

/-- The left unitors of a tricategory are equivalences. -/
theorem isEquivalence_lApp (f : 𝒯.Hom a b) : Bicategory.IsEquivalence (lApp 𝒯.leftUnitor f) :=
  isEquivalence_hom_app _ _

/-- The right unitors of a tricategory are equivalences. -/
theorem isEquivalence_rApp (f : 𝒯.Hom a b) : Bicategory.IsEquivalence (rApp 𝒯.rightUnitor f) :=
  isEquivalence_hom_app _ _

/-- A cell whose composite with an identity on the left lies over an end. -/
theorem of_tensorTri {e : 𝒯.Hom a a} {f h : 𝒯.Hom a b} {χ : compObj 𝒯.comp e f ⟶ h}
    {x : idObj 𝒯.id a ⟶ e} {p p' : idObj 𝒯.id a ⟶ idObj 𝒯.id a} {s : p ≅ p'}
    (j : idHom 𝒯.id a ≅ p) {m : p ≫ x ≅ x} {m' : p' ≫ x ≅ x} (hs : TriangleComm m m' s.hom)
    {A B : 𝒯.Hom a b} {y : A ⟶ f} {y' : B ⟶ f} {r r' : A ⟶ B} {n : r ≫ y' ≅ y} {n' : r' ≫ y' ≅ y}
    {t : r ⟶ r'} (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y')
    (hχ : Bicategory.IsEquivalence χ)
    (H : TriangleComm (tensorTri χ m n) (tensorTri χ m' n') ((𝒯.comp a a b).map₂ (s.hom ×ₘ t))) :
    TriangleComm n n' t := by
  obtain ⟨t₀, ht₀, -⟩ := TriangleComm.existsUnique hy n n'
  have := isEquivalence_unit_left (𝒯.leftUnitor a b) j A B
  let G := Prod.sectR p (A ⟶ B) ⋙ (𝒯.comp a a b).mapFunctor (idObj 𝒯.id a, A) (idObj 𝒯.id a, B)
  let i : G.obj r' ≅ compHom 𝒯.comp p' r' := (𝒯.comp a a b).map₂Iso (Iso.prod s (Iso.refl r'))
  have c (t : r ⟶ r') : (𝒯.comp a a b).map₂ (s.hom ×ₘ t) = G.map t ≫ i.hom :=
    (congrArg (𝒯.comp a a b).map₂ (Prod.ext (Category.id_comp _).symm
      (Category.comp_id _).symm)).trans ((𝒯.comp a a b).map₂_comp _ _)
  have h := TriangleComm.unique (isEquivalence_fold hx hy hχ) H (map₂_triangleComm χ hs ht₀)
  rwa [G.map_injective ((cancel_mono i.hom).1 ((c t).symm.trans (h.trans (c t₀))))]

/-- Every triangle of a composite with an identity on the right comes from a triangle. -/
theorem exists_tensorTri {f h : 𝒯.Hom a b} {g : 𝒯.Hom b b} {χ : compObj 𝒯.comp f g ⟶ h}
    (hχ : Bicategory.IsEquivalence χ) {A A' : 𝒯.Hom a b} {x : A ⟶ f} {x' : A' ⟶ f}
    (hx' : Bicategory.IsEquivalence x') {y : idObj 𝒯.id b ⟶ g} (hy : Bicategory.IsEquivalence y)
    {u : A ⟶ A'}
    (M : compHom 𝒯.comp u (𝟙 _) ≫ compHom 𝒯.comp x' y ≫ χ ≅ compHom 𝒯.comp x y ≫ χ) :
    ∃ N : u ≫ x' ≅ x, tensorTri χ N (λ_ y) = M := by
  obtain ⟨w, ⟨N₀⟩⟩ := exists_comp_iso_of_target hx' x
  obtain ⟨T, hT⟩ := TriangleComm.exists_iso (isEquivalence_fold hx' hy hχ) M
    (tensorTri χ N₀ (λ_ y))
  have := isEquivalence_unit_right (𝒯.rightUnitor a b) ((𝒯.id b).mapId pt) A A'
  let G := Prod.sectL (A ⟶ A') (𝟙 _) ⋙
    (𝒯.comp a b b).mapFunctor (A, idObj 𝒯.id b) (A', idObj 𝒯.id b)
  let s : u ≅ w := G.preimageIso T
  have hs : (𝒯.comp a b b).map₂ (s.hom ×ₘ 𝟙 (𝟙 (idObj 𝒯.id b))) = T.hom := G.map_preimage T.hom
  refine ⟨whiskerRightIso s x' ≪≫ N₀, Iso.ext ?_⟩
  have h : TriangleComm (tensorTri χ (whiskerRightIso s x' ≪≫ N₀) (λ_ y)) (tensorTri χ N₀ (λ_ y))
      T.hom := hs ▸ map₂_triangleComm χ (t := s.hom) rfl (TriangleComm.refl _)
  exact h.symm.trans hT

end StatementNotions.SegalTricategory
