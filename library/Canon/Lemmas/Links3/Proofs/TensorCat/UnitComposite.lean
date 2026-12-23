import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.RegularUnits

/-!
# Composites with the identity central algebra

Composites of central algebras are only determined up to equivalence, so that a presentation of a
central algebra `F` as its composite with an identity may or may not be the unit constraint.  The
relation `Canon.CentralAlgebraComposition.IsLeftUnitor` on compositions of central algebras agrees
with the official relation `BraidedDualizability.IsLeftUnitComposite` on presented composites.

## Main results

* `Published3.Links.UnitComposite.isLeftUnitor_iff`: a composition with the identity is the left
  unit constraint in one sense exactly when the composite that it presents is in the other.
* `Published3.Links.UnitComposite.isLeftUnitComposite_iff`: the same for any presented composite.
-/

open CategoryTheory MonoidalCategory BraidedDualizability PrTensor Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.UnitComposite

universe u v₁ v₂ u₁ u₂

/-- An equation between morphisms out of an image, moved along an isomorphism: for `w = u ≫ v`
with inverse `w'`, the composite of `m` and `i` is `l` exactly when the moved ones agree. -/
theorem moved_iff {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] (P : X ⥤ Y)
    {x y z : X} {w : x ⟶ y} {w' : y ⟶ x} (hw : w' ≫ w = 𝟙 y) {u : x ⟶ z} {v : z ⟶ y}
    (hk : u ≫ v = w) {S R : Y} {m : P.obj y ⟶ S} {i : S ⟶ R} {l : P.obj y ⟶ R} :
    m ≫ i = l ↔ (P.map w ≫ m) ≫ i = P.map u ≫ P.map v ≫ l := by
  refine ⟨CentralStructureIso.moved_eq P hk, fun h => ?_⟩
  rw [Category.assoc, ← P.map_comp_assoc, hk] at h
  simpa [← P.map_comp_assoc, hw] using congrArg (P.map w' ≫ ·) h

/-- Four squares and a triangle in a chain of five morphisms. -/
theorem chain_eq {K : Type u₁} [Category.{v₁} K] {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ : K} {s : x₀ ⟶ x₁}
    {t : x₁ ⟶ x₂} {β' : x₂ ⟶ x₃} {ψ' : x₃ ⟶ x₄} {m : x₄ ⟶ x₅} {g : x₀ ⟶ y₁} {e : y₁ ⟶ x₂}
    {β : y₁ ⟶ y₂} {q : y₂ ⟶ x₃} {ψ₁ : y₂ ⟶ y₃} {n : y₃ ⟶ x₄} {ρ : y₃ ⟶ x₅} {r : y₂ ⟶ y₄}
    {ψ₂ : y₄ ⟶ x₅} (h₁ : s ≫ t = g ≫ e) (h₂ : e ≫ β' = β ≫ q) (h₃ : q ≫ ψ' = ψ₁ ≫ n)
    (h₄ : n ≫ m = ρ) (h₅ : r ≫ ψ₂ = ψ₁ ≫ ρ) :
    s ≫ t ≫ β' ≫ ψ' ≫ m = g ≫ β ≫ r ≫ ψ₂ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, h₅]

/-- A square and two cancellations in a chain of five morphisms. -/
theorem chain_cancel {K : Type u₁} [Category.{v₁} K] {x₀ x₁ x₂ x₃ x₄ x₅ : K} {s : x₀ ⟶ x₁}
    {t : x₁ ⟶ x₂} {β : x₂ ⟶ x₃} {ψ' : x₃ ⟶ x₄} {m : x₄ ⟶ x₅} {t' : x₁ ⟶ x₀} {q : x₀ ⟶ x₃}
    {ψ₁ : x₀ ⟶ x₅} {n : x₅ ⟶ x₄} (h₁ : t ≫ β = t' ≫ q) (h₂ : s ≫ t' = 𝟙 x₀)
    (h₃ : q ≫ ψ' = ψ₁ ≫ n) (h₄ : n ≫ m = 𝟙 x₅) : s ≫ t ≫ β ≫ ψ' ≫ m = ψ₁ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, Category.comp_id]

/-- A split unit constraint passes through the unitors. -/
theorem unit_chain {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] {e : 𝟙_ K ⟶ 𝟙_ K ⊗ 𝟙_ K}
    {h : 𝟙_ K ⊗ 𝟙_ K ⟶ 𝟙_ K} (he : e ≫ h = 𝟙 _) :
    e ≫ ((ρ_ (𝟙_ K)).hom ≫ (λ_ (𝟙_ K)).inv ≫ 𝟙_ K ◁ (λ_ (𝟙_ K)).inv) ≫ 𝟙_ K ◁ h ≫
      (ρ_ (𝟙_ K)).hom = 𝟙 _ := by
  simp only [← unitors_equal, leftUnitor_naturality, leftUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc, he]

variable {k : Type u} [Field k]

section Moved

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C : Canon.CentralAlgebra A B}

/-- Being the left unit composite, moved along an isomorphism of central structures out of the
identity. -/
theorem isLeftUnitor_iff_restriction
    (γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.id A) C C)
    {t : Canon.CentralStructure k A.carrier A.carrier A.carrier}
    (e : CentralStructureIso (T := A.toTensorCat) (Canon.CentralAlgebra.id A).central t) :
    γ.IsLeftUnitor ↔
      ∃ (ι : Canon.inclRight A.carrier C.carrier ⋙ (e.compositionFst γ).proj ≅ 𝟭 C.carrier)
        (_ : NatTrans.IsMonoidal ι.hom),
        (∀ a : A.carrier,
          (e.compositionFst γ).middle.hom.app a ≫ ι.hom.app ((C.central.left.obj a).1) =
            (e.compositionFst γ).proj.map
                ((((e.rightIso.inv.app a).f ≫ (e.leftIso.hom.app a).f) :
                  (t.right.obj a).1 ⟶ (t.left.obj a).1) ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
              (e.compositionFst γ).leftIso.inv.app a) ∧
        ∀ b : B.carrier,
          (e.compositionFst γ).rightIso.hom.app b ≫ ι.hom.app ((C.central.right.obj b).1) =
            𝟙 _ := by
  refine exists_congr fun ι => exists_congr fun _ => and_congr_left fun _ => forall_congr' fun a =>
    ?_
  have key : ∀ (x y z : A.carrier) (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ y),
      g ≫ h = 𝟙 y → (((f ≫ g) ×ₘ 𝟙 (𝟙_ C.carrier)) : (x, 𝟙_ C.carrier) ⟶ (z, 𝟙_ C.carrier)) ≫
        (h ×ₘ 𝟙 (𝟙_ C.carrier)) = (f ×ₘ 𝟙 (𝟙_ C.carrier)) := fun x y z f g h hgh =>
    Prod.ext (by simp [hgh]) (by simp)
  have key' : ∀ (x y : A.carrier) (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y →
      ((g ×ₘ 𝟙 (𝟙_ C.carrier)) : (y, 𝟙_ C.carrier) ⟶ (x, 𝟙_ C.carrier)) ≫
        (f ×ₘ 𝟙 (𝟙_ C.carrier)) = 𝟙 _ := fun x y f g h => Prod.ext h (Category.comp_id _)
  exact moved_iff γ.proj
    (key' _ _ _ _ (congrArg Center.Hom.f (e.rightIso.hom_inv_id_app a)))
    (key _ _ _ _ _ _ (congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)))

end Moved

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction CentralAlg.Composite.monoidal
  brBraided

variable {A B : BrTensCat k} {F : CentralAlg A B}

section Values

variable (l : CentralAlg.Composite (CentralAlg.regular A) F F)
  (ψ : ∀ f : F.carrier, (l.balanced.functor.obj (𝟙_ A.carrier)).obj f ≅ f)
  (hn : ∀ {f f' : F.carrier} (u : f ⟶ f'),
    (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ f').hom = (ψ f).hom ≫ u)
  (hc : ∀ (a : A.carrier) (b : B.carrier), l.centralIso.hom.app (a, b) =
    (l.balanced.functor.map ((ρ_ a).hom ≫ (λ_ a).inv ≫
          (𝟙_ A.carrier ◁ (λ_ a).inv))).app (F.right.obj b).1 ≫
      (l.balanced.balancing (𝟙_ A.carrier) a (F.right.obj b).1).hom ≫
        (ψ (a ⊙ₗ (F.right.obj b).1)).hom ≫
          (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
            (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f)

/-- The tensor constraint of the central functor at a first restriction and the unit. -/
theorem right_unitality_f (a : A.carrier) :
    (F.left.obj a).1 ◁ (ε F.functor).f ≫
      (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, 𝟙_ B.bop.carrier)).f ≫
        (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (𝟙_ B.bop.carrier)).hom)).f =
      (ρ_ (F.left.obj a).1).hom := by
  have h := congrArg Center.Hom.f
    (Functor.LaxMonoidal.right_unitality F.functor (a, 𝟙_ B.bop.carrier))
  rw [unitors_equal]
  exact h.symm

/-- The tensor constraint of the central functor at the unit and a second restriction. -/
theorem left_unitality_f (b : B.carrier) :
    (ε F.functor).f ▷ (F.right.obj b).1 ≫
      (μ F.functor (𝟙_ A.carrier, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
        (F.functor.map (Prod.mkHom (ρ_ (𝟙_ A.carrier)).hom (λ_ (b : B.bop.carrier)).hom)).f =
      (λ_ (F.right.obj b).1).hom := by
  have h := congrArg Center.Hom.f
    (Functor.LaxMonoidal.left_unitality F.functor (𝟙_ A.carrier, (b : B.bop.carrier)))
  rw [← unitors_equal]
  exact h.symm

/-- The unit constraint of the first restriction of a central functor. -/
theorem ε_left_f (C : CentralAlg A B) : (ε C.left).f = (ε C.functor).f := by
  change ((ε C.functor).f ≫ (C.functor.map (𝟙 _)).f) = _
  rw [CategoryTheory.Functor.map_id, Center.id_f]
  exact Category.comp_id _

/-- The unit constraint of the second restriction of a central functor. -/
theorem ε_right_f (C : CentralAlg A B) : (ε C.right).f = (ε C.functor).f := by
  change ((ε C.functor).f ≫ (C.functor.map (𝟙 _)).f) = _
  rw [CategoryTheory.Functor.map_id, Center.id_f]
  exact Category.comp_id _

include hn in
/-- Naturality of the restriction to the second factor, for morphisms of pairs. -/
theorem map_snd_comp {f f' : F.carrier} (u : f ⟶ f') :
    (compositeProj l).map (𝟙 (𝟙_ A.carrier) ×ₘ u) ≫ (ψ f').hom = (ψ f).hom ≫ u := by
  refine Eq.trans (congrArg (· ≫ _) ?_) (hn u)
  exact CentralAlg.uncurry_map_snd l.balanced _ _

include hn hc in
/-- In the left unit constraint the central structure on the first category is the balancing. -/
theorem leftIso_inv_eq (a : A.carrier) :
    (algComposition l).leftIso.inv.app a =
      (compositeProj l).map (((ρ_ a).hom ≫ (λ_ a).inv ≫ 𝟙_ A.carrier ◁ (λ_ a).inv) ×ₘ
          𝟙 (𝟙_ F.carrier)) ≫
        (l.balanced.balancing (𝟙_ A.carrier) a (𝟙_ F.carrier)).hom ≫
          (compositeProj l).map (𝟙 (𝟙_ A.carrier) ×ₘ (ρ_ (F.left.obj a).1).hom) ≫
            (ψ (F.left.obj a).1).hom := by
  refine (algComposition_leftIso_inv_app l a).trans ?_
  refine (congrArg (_ ≫ ·) (hc a (𝟙_ B.carrier))).trans ?_
  refine chain_eq ?_ (balancing_naturality_pair l (𝟙 (𝟙_ A.carrier)) a (ε F.functor).f)
    (map_snd_comp l ψ hn ((F.left.obj a).1 ◁ (ε F.functor).f)) (right_unitality_f a)
    (map_snd_comp l ψ hn (ρ_ (F.left.obj a).1).hom)
  refine (congrArg (_ ≫ ·) (CentralAlg.uncurry_map_fst l.balanced _ _).symm).trans ?_
  refine ((compositeProj l).map_comp _ _).symm.trans (Eq.trans ?_ ((compositeProj l).map_comp _ _))
  refine congrArg (compositeProj l).map (Prod.ext ?_ ((Category.comp_id _).trans
    (Category.id_comp _).symm))
  exact (Category.id_comp _).trans ((congrArg (_ ≫ ·)
    (id_whiskerRight (𝟙_ A.carrier) (𝟙_ A.carrier ⊗ a))).trans (Category.comp_id _)).symm

include hn hc in
/-- In the left unit constraint the central structure on the second category is the restriction. -/
theorem rightIso_inv_eq (b : B.carrier) :
    (algComposition l).rightIso.inv.app b = (ψ (F.right.obj b).1).hom := by
  refine (algComposition_rightIso_inv_app l b).trans ?_
  refine (congrArg (_ ≫ ·) (hc (𝟙_ A.carrier) b)).trans ?_
  let d := (F.right.obj b).1
  let g : 𝟙_ A.carrier ⊗ 𝟙_ A.carrier ⟶ 𝟙_ A.carrier ⊗ 𝟙_ A.carrier ⊗ 𝟙_ A.carrier :=
    (ρ_ (𝟙_ A.carrier)).hom ≫ (λ_ (𝟙_ A.carrier)).inv ≫ 𝟙_ A.carrier ◁ (λ_ (𝟙_ A.carrier)).inv
  have h₁ : (l.balanced.functor.map g).app d ≫
      (l.balanced.balancing (𝟙_ A.carrier) (𝟙_ A.carrier) d).hom =
      (l.balanced.functor.map (g ≫ 𝟙_ A.carrier ◁ (η (CentralAlg.regular A).right).f ≫
        (ρ_ (𝟙_ A.carrier)).hom)).app d ≫
      (l.balanced.functor.obj (𝟙_ A.carrier)).map ((λ_ d).inv ≫ (ε F.left).f ▷ d) := by
    have h := balancingWord_unit l (z := 𝟙_ A.carrier) (d := d) g (𝟙 _)
    refine Eq.trans ?_ (h.trans (congrArg (fun t => (l.balanced.functor.map _).app d ≫
      (l.balanced.functor.obj (𝟙_ A.carrier)).map ((λ_ d).inv ≫ t)) (Category.comp_id _)))
    refine Eq.trans ?_ (CentralAlg.word_balancingHom _ _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact ((congrArg (_ ≫ ·) ((l.balanced.functor.obj _).map_id _)).trans (Category.comp_id _)).symm
  have h₂ : (ε (CentralAlg.regular A).functor).f ≫ g ≫
      𝟙_ A.carrier ◁ (η (CentralAlg.regular A).right).f ≫ (ρ_ (𝟙_ A.carrier)).hom = 𝟙 _ := by
    have h := congrArg Center.Hom.f (Functor.Monoidal.ε_η (CentralAlg.regular A).right)
    have h' : (ε (CentralAlg.regular A).functor).f ≫ (η (CentralAlg.regular A).right).f = 𝟙 _ := by
      rw [← ε_right_f]
      exact h
    exact unit_chain h'
  refine chain_cancel h₁ ?_ (hn _) ?_
  · refine (congrArg (_ ≫ ·) (CentralAlg.uncurry_map_fst l.balanced _ _).symm).trans ?_
    refine ((compositeProj l).map_comp _ _).symm.trans (Eq.trans ?_ ((compositeProj l).map_id _))
    exact congrArg (compositeProj l).map (Prod.ext h₂ (Category.id_comp _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (λ_ d).inv_hom_id)
    exact (congrArg (fun t => t ▷ d ≫ _) (ε_left_f F)).trans (left_unitality_f b)

end Values

/-- A presentation of a composite with the regular central algebra is the left unit constraint
exactly when its restriction to the second factor is the identity, compatibly with the central
structures. -/
theorem isLeftUnitComposite_iff_restriction
    (l : CentralAlg.Composite (CentralAlg.regular A) F F) :
    IsLeftUnitComposite l ↔
      ∃ (ι : Canon.inclRight (CentralAlg.regular A).carrier F.carrier ⋙ compositeProj l ≅
          𝟭 F.carrier)
        (_ : NatTrans.IsMonoidal ι.hom),
        (∀ a : A.carrier,
          (algComposition l).middle.hom.app a ≫ ι.hom.app (F.left.obj a).1 =
            (compositeProj l).map ((((regularIso A).rightIso.inv.app a).f ≫
                ((regularIso A).leftIso.hom.app a).f) ×ₘ 𝟙 (𝟙_ F.carrier)) ≫
              (algComposition l).leftIso.inv.app a) ∧
        ∀ b : B.carrier,
          (algComposition l).rightIso.hom.app b ≫ ι.hom.app (F.right.obj b).1 = 𝟙 _ := by
  constructor
  · rintro ⟨ψ, hn, ht, hu, hc⟩
    refine ⟨NatIso.ofComponents ψ fun u => map_snd_comp l ψ hn u, ⟨?_, fun f f' => ?_⟩,
      fun a => ?_, fun b => ?_⟩
    · refine Eq.trans (congrArg (· ≫ (ψ (𝟙_ F.carrier)).hom) ?_) hu
      rw [Functor.LaxMonoidal.comp_ε, ε_inclRight]
      exact (congrArg (_ ≫ ·) ((compositeProj l).map_id _)).trans (Category.comp_id _)
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((ht f f').trans (Category.comp_id _).symm))
      exact congrArg (fun t => μ (compositeProj l) (𝟙_ A.carrier, f) (𝟙_ A.carrier, f') ≫
        (compositeProj l).map t ≫ (ψ (f ⊗ f')).hom)
          (Componentwise.inclRight_μ (C := A.carrier) f f')
    · refine Eq.trans ?_ (congrArg₂ (fun s t => (compositeProj l).map (s ×ₘ 𝟙 (𝟙_ F.carrier)) ≫ t)
        (regularIso_rightIso_inv_leftIso_hom A a) (leftIso_inv_eq l ψ hn hc a)).symm
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
      refine Eq.trans ?_ ((compositeProj l).map_comp_assoc _ _ _)
      refine congrArg (fun t => (compositeProj l).map t ≫ _) (Prod.ext ?_ (Category.comp_id _).symm)
      exact show (λ_ (𝟙_ A.carrier ⊗ a)).inv = ((λ_ a).hom ≫ (ρ_ a).inv) ≫
        (ρ_ a).hom ≫ (λ_ a).inv ≫ 𝟙_ A.carrier ◁ (λ_ a).inv by simp
    · exact (congrArg (_ ≫ ·) (rightIso_inv_eq l ψ hn hc b).symm).trans (Iso.hom_inv_id_app _ _)
  · rintro ⟨ι, hι, h₁, h₂⟩
    refine @isLeftUnitComposite_of_restriction _ _ _ _ _ l ι hι (fun a => ?_) (fun b => ?_)
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
        ((h₁ a).trans ?_)
      refine (congrArg₂ (fun s t => s ≫ t) (congrArg (fun t => (algComposition l).proj.map
        (t ×ₘ 𝟙 (𝟙_ F.carrier))) (regularIso_rightIso_inv_leftIso_hom A a))
        (algComposition_leftIso_inv_app l a)).trans ?_
      refine ((Functor.uncurry.obj l.balanced.functor).map_comp_assoc _ _ _).symm.trans ?_
      exact congrArg (fun t => (Functor.uncurry.obj l.balanced.functor).map t ≫ _)
        (Prod.ext (Category.comp_id _) (Category.id_comp _))
    · have key := congrArg (· ≫ ι.hom.app (F.right.obj b).1) (compositeRightIso_hom_app l b)
      refine (Eq.trans ?_ (key.symm.trans (h₂ b)))
      refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
      exact congrArg (fun t => (compositeProj l).map (t ×ₘ 𝟙 _) ≫ ι.hom.app _)
        (η_left_forget (CentralAlg.regular A)).symm

/-- A presented composite with the regular central algebra is the left unit constraint exactly when
the composition with the identity that corresponds to it is. -/
theorem isLeftUnitComposite_iff {l : CentralAlg.Composite (CentralAlg.regular A) F F}
    {γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.id (br A)) (alg F) (alg F)}
    (h : algComposition l = (regularIso A).compositionFst γ) :
    IsLeftUnitComposite l ↔ γ.IsLeftUnitor := by
  rw [isLeftUnitComposite_iff_restriction, isLeftUnitor_iff_restriction γ (regularIso A)]
  generalize (regularIso A).compositionFst γ = g at h
  subst h
  exact Iff.rfl

/-- **Composites with the identity.**  A composition of the identity with a central algebra is the
left unit constraint exactly when the composite that it presents is. -/
theorem isLeftUnitor_iff
    (γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.id (br A)) (alg F) (alg F)) :
    γ.IsLeftUnitor ↔ IsLeftUnitComposite (compositeBack ((regularIso A).compositionFst γ)) :=
  (isLeftUnitComposite_iff (algComposition_compositeBack _)).symm

end Published3.Links.UnitComposite
