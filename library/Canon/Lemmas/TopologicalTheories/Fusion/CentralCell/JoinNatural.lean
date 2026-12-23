/-
Naturality of the pentagonator between inverse associativities.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ConjOver
import Canon.Lemmas.Bicategory.UMateNaturality

/-!
# Joining three is natural

Conjugates of natural cells under adjunctions with natural units and counits are natural. So the
pentagonator between inverse associativities is natural in the three objects and the point, and so
is the comparison of joining three acting objects in the two orders.

* `FarTopology.Fusion.squareComm_conjugateEquiv`: the law for conjugates.
* `FarTopology.Fusion.actConj_squareComm`: the pentagonator between inverse associativities.
* `FarTopology.Fusion.joinCell_squareComm`: joining three.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Squares

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B} {p : a ⟶ a'} {q : b ⟶ b'}
  {r : c ⟶ c'}

/-- The unit of a composite adjunction is natural when the units of the factors are. -/
theorem squareComm_compUnit {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b}
    {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'} {l₂' : b' ⟶ c'} {r₂' : c' ⟶ b'}
    {adj₁ : Bicategory.Adjunction l₁ r₁} {adj₂ : Bicategory.Adjunction l₂ r₂}
    {adj₁' : Bicategory.Adjunction l₁' r₁'} {adj₂' : Bicategory.Adjunction l₂' r₂'}
    {nl₁ : p ≫ l₁' ≅ l₁ ≫ q} {nr₁ : q ≫ r₁' ≅ r₁ ≫ p} {nl₂ : q ≫ l₂' ≅ l₂ ≫ r}
    {nr₂ : r ≫ r₂' ≅ r₂ ≫ q}
    (h₁ : SquareComm (idNat p) (pasteNat nl₁ nr₁) adj₁.unit adj₁'.unit)
    (h₂ : SquareComm (idNat q) (pasteNat nl₂ nr₂) adj₂.unit adj₂'.unit) :
    SquareComm (idNat p) (pasteNat (pasteNat nl₁ nl₂) (pasteNat nr₂ nr₁))
      (adj₁.comp adj₂).unit (adj₁'.comp adj₂').unit := by
  have e : ∀ {x y z : B} {f₁ : x ⟶ y} {g₁ : y ⟶ x} {f₂ : y ⟶ z} {g₂ : z ⟶ y}
      (k₁ : Bicategory.Adjunction f₁ g₁) (k₂ : Bicategory.Adjunction f₂ g₂),
      (k₁.comp k₂).unit = k₁.unit ≫ f₁ ◁ (λ_ g₁).inv ≫ f₁ ◁ k₂.unit ▷ g₁ ≫
        f₁ ◁ (α_ f₂ g₂ g₁).hom ≫ (α_ f₁ f₂ (g₂ ≫ g₁)).inv := by
    intros
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    bicategory
  rw [e, e]
  exact h₁.comp <| ((SquareComm.leftUnitor_inv nr₁).whiskerLeft nl₁).comp <|
    ((h₂.whiskerRight nr₁).whiskerLeft nl₁).comp <|
    ((SquareComm.associator_hom nl₂ nr₂ nr₁).whiskerLeft nl₁).comp
      (SquareComm.associator_inv nl₁ nl₂ (pasteNat nr₂ nr₁))

/-- The counit of a composite adjunction is natural when the counits of the factors are. -/
theorem squareComm_compCounit {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b}
    {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'} {l₂' : b' ⟶ c'} {r₂' : c' ⟶ b'}
    {adj₁ : Bicategory.Adjunction l₁ r₁} {adj₂ : Bicategory.Adjunction l₂ r₂}
    {adj₁' : Bicategory.Adjunction l₁' r₁'} {adj₂' : Bicategory.Adjunction l₂' r₂'}
    {nl₁ : p ≫ l₁' ≅ l₁ ≫ q} {nr₁ : q ≫ r₁' ≅ r₁ ≫ p} {nl₂ : q ≫ l₂' ≅ l₂ ≫ r}
    {nr₂ : r ≫ r₂' ≅ r₂ ≫ q}
    (h₁ : SquareComm (pasteNat nr₁ nl₁) (idNat q) adj₁.counit adj₁'.counit)
    (h₂ : SquareComm (pasteNat nr₂ nl₂) (idNat r) adj₂.counit adj₂'.counit) :
    SquareComm (pasteNat (pasteNat nr₂ nr₁) (pasteNat nl₁ nl₂)) (idNat r)
      (adj₁.comp adj₂).counit (adj₁'.comp adj₂').counit := by
  have e : ∀ {x y z : B} {f₁ : x ⟶ y} {g₁ : y ⟶ x} {f₂ : y ⟶ z} {g₂ : z ⟶ y}
      (k₁ : Bicategory.Adjunction f₁ g₁) (k₂ : Bicategory.Adjunction f₂ g₂),
      (k₁.comp k₂).counit = (α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ (α_ g₁ f₁ f₂).inv ≫
        g₂ ◁ k₁.counit ▷ f₂ ≫ g₂ ◁ (λ_ f₂).hom ≫ k₂.counit := by
    intros
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
    bicategory
  rw [e, e]
  exact (SquareComm.associator_hom nr₂ nr₁ (pasteNat nl₁ nl₂)).comp <|
    ((SquareComm.associator_inv nr₁ nl₁ nl₂).whiskerLeft nr₂).comp <|
    ((h₁.whiskerRight nl₂).whiskerLeft nr₂).comp <|
    ((SquareComm.leftUnitor_hom nl₂).whiskerLeft nr₂).comp h₂

/-- Conjugates of natural cells are natural. -/
theorem squareComm_conjugateEquiv {la lb : a ⟶ b} {ra rb : b ⟶ a} {la' lb' : a' ⟶ b'}
    {ra' rb' : b' ⟶ a'} {adja : Bicategory.Adjunction la ra} {adjb : Bicategory.Adjunction lb rb}
    {adja' : Bicategory.Adjunction la' ra'} {adjb' : Bicategory.Adjunction lb' rb'}
    {nla : p ≫ la' ≅ la ≫ q} {nra : q ≫ ra' ≅ ra ≫ p} {nlb : p ≫ lb' ≅ lb ≫ q}
    {nrb : q ≫ rb' ≅ rb ≫ p}
    (hc : SquareComm (pasteNat nra nla) (idNat q) adja.counit adja'.counit)
    (hu : SquareComm (idNat p) (pasteNat nlb nrb) adjb.unit adjb'.unit)
    {t : lb ⟶ la} {t' : lb' ⟶ la'} (ht : SquareComm nlb nla t t') :
    SquareComm nra nrb (Bicategory.conjugateEquiv adja adjb t)
      (Bicategory.conjugateEquiv adja' adjb' t') := by
  rw [Bicategory.conjugateEquiv_apply', Bicategory.conjugateEquiv_apply']
  exact (SquareComm.rightUnitor_inv nra).comp <| (hu.whiskerLeft nra).comp <|
    ((ht.whiskerRight nrb).whiskerLeft nra).comp <| (SquareComm.associator_inv nra nla nrb).comp <|
      (hc.whiskerRight nrb).comp (SquareComm.leftUnitor_hom nrb)

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : B ⥤ᵖ D)

/-- The image of a natural unit is natural. -/
theorem squareComm_mapAdjunction_unit {l : a ⟶ b} {r : b ⟶ a} {l' : a' ⟶ b'} {r' : b' ⟶ a'}
    {adj : Bicategory.Adjunction l r} {adj' : Bicategory.Adjunction l' r'}
    {nl : p ≫ l' ≅ l ≫ q} {nr : q ≫ r' ≅ r ≫ p}
    (h : SquareComm (idNat p) (pasteNat nl nr) adj.unit adj'.unit) :
    SquareComm (idNat (T.map p)) (pasteNat (T.mapSquare nl) (T.mapSquare nr))
      (T.mapAdjunction adj).unit (T.mapAdjunction adj').unit :=
  (SquareComm.inv (T.mapId a) (T.mapId a') (SquareComm.mapId_hom T p)).comp
    ((h.map T).comp (SquareComm.mapComp_hom T nl nr))

/-- The image of a natural counit is natural. -/
theorem squareComm_mapAdjunction_counit {l : a ⟶ b} {r : b ⟶ a} {l' : a' ⟶ b'} {r' : b' ⟶ a'}
    {adj : Bicategory.Adjunction l r} {adj' : Bicategory.Adjunction l' r'}
    {nl : p ≫ l' ≅ l ≫ q} {nr : q ≫ r' ≅ r ≫ p}
    (h : SquareComm (pasteNat nr nl) (idNat q) adj.counit adj'.counit) :
    SquareComm (pasteNat (T.mapSquare nr) (T.mapSquare nl)) (idNat (T.map q))
      (T.mapAdjunction adj).counit (T.mapAdjunction adj').counit :=
  (SquareComm.inv (T.mapComp r l) (T.mapComp r' l') (SquareComm.mapComp_hom T nr nl)).comp
    ((h.map T).comp (SquareComm.mapId_hom T q))

end Squares

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {a b c a' b' c' : C} {y y' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (x : y ⟶ y')

/-- The action on two squares is the image of their product. -/
theorem actNat_eq_mapSquare {p q p' q' : C} {u v u' v' : M} {s : p ⟶ p'} {t : q ⟶ q'}
    {z : u ⟶ u'} {w : v ⟶ v'} {l : p ⟶ q} {l' : p' ⟶ q'} {k : u ⟶ v} {k' : u' ⟶ v'}
    (σ : s ≫ l' ≅ l ≫ t) (τ : z ≫ k' ≅ k ≫ w) :
    A.actNat σ τ = A.act.mapSquare (Iso.prod σ τ :
      ((s ×ₘ z : (p, u) ⟶ (p', u')) ≫ (l' ×ₘ k')) ≅ (l ×ₘ k) ≫ (t ×ₘ w)) := by
  ext
  simp [ActionData.actNat, Pseudofunctor.mapSquare, ActionData.actComp, ActionData.actHomIso]

/-- The image of a pair of adjunctions with natural units has natural units. -/
theorem squareComm_actAdjunction_unit {p q p' q' : C} {u v u' v' : M} {s : p ⟶ p'} {t : q ⟶ q'}
    {z : u ⟶ u'} {w : v ⟶ v'} {l : p ⟶ q} {r : q ⟶ p} {l' : p' ⟶ q'} {r' : q' ⟶ p'}
    {k : u ⟶ v} {j : v ⟶ u} {k' : u' ⟶ v'} {j' : v' ⟶ u'}
    {adj : Bicategory.Adjunction l r} {adj' : Bicategory.Adjunction l' r'}
    {Adj : Bicategory.Adjunction k j} {Adj' : Bicategory.Adjunction k' j'}
    {nl : s ≫ l' ≅ l ≫ t} {nr : t ≫ r' ≅ r ≫ s} {nk : z ≫ k' ≅ k ≫ w} {nj : w ≫ j' ≅ j ≫ z}
    (h₁ : SquareComm (idNat s) (pasteNat nl nr) adj.unit adj'.unit)
    (h₂ : SquareComm (idNat z) (pasteNat nk nj) Adj.unit Adj'.unit) :
    SquareComm (idNat (A.actHom s z)) (pasteNat (A.actNat nl nk) (A.actNat nr nj))
      (A.act.mapAdjunction (adj.prod Adj)).unit (A.act.mapAdjunction (adj'.prod Adj')).unit :=
  by
  let Q : (s ×ₘ z : (p, u) ⟶ (p', u')) ≫ (l' ×ₘ k') ≅ (l ×ₘ k) ≫ (t ×ₘ w) := Iso.prod nl nk
  let Q' : (t ×ₘ w : (q, v) ⟶ (q', v')) ≫ (r' ×ₘ j') ≅ (r ×ₘ j) ≫ (s ×ₘ z) := Iso.prod nr nj
  have h : SquareComm (idNat (s ×ₘ z : (p, u) ⟶ (p', u'))) (pasteNat Q Q')
      (adj.prod Adj).unit (adj'.prod Adj').unit := Prod.ext h₁ h₂
  rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact squareComm_mapAdjunction_unit A.act h

/-- The image of a pair of adjunctions with natural counits has natural counits. -/
theorem squareComm_actAdjunction_counit {p q p' q' : C} {u v u' v' : M} {s : p ⟶ p'}
    {t : q ⟶ q'} {z : u ⟶ u'} {w : v ⟶ v'} {l : p ⟶ q} {r : q ⟶ p} {l' : p' ⟶ q'}
    {r' : q' ⟶ p'} {k : u ⟶ v} {j : v ⟶ u} {k' : u' ⟶ v'} {j' : v' ⟶ u'}
    {adj : Bicategory.Adjunction l r} {adj' : Bicategory.Adjunction l' r'}
    {Adj : Bicategory.Adjunction k j} {Adj' : Bicategory.Adjunction k' j'}
    {nl : s ≫ l' ≅ l ≫ t} {nr : t ≫ r' ≅ r ≫ s} {nk : z ≫ k' ≅ k ≫ w} {nj : w ≫ j' ≅ j ≫ z}
    (h₁ : SquareComm (pasteNat nr nl) (idNat t) adj.counit adj'.counit)
    (h₂ : SquareComm (pasteNat nj nk) (idNat w) Adj.counit Adj'.counit) :
    SquareComm (pasteNat (A.actNat nr nj) (A.actNat nl nk)) (idNat (A.actHom t w))
      (A.act.mapAdjunction (adj.prod Adj)).counit (A.act.mapAdjunction (adj'.prod Adj')).counit :=
  by
  let Q : (s ×ₘ z : (p, u) ⟶ (p', u')) ≫ (l' ×ₘ k') ≅ (l ×ₘ k) ≫ (t ×ₘ w) := Iso.prod nl nk
  let Q' : (t ×ₘ w : (q, v) ⟶ (q', v')) ≫ (r' ×ₘ j') ≅ (r ×ₘ j) ≫ (s ×ₘ z) := Iso.prod nr nj
  have h : SquareComm (pasteNat Q' Q) (idNat (t ×ₘ w : (q, v) ⟶ (q', v')))
      (adj.prod Adj).counit (adj'.prod Adj').counit := Prod.ext h₁ h₂
  rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact squareComm_mapAdjunction_counit A.act h

/-- The square of two nested inverse associativities. -/
abbrev nestedInvNat :=
  pasteNat (A.actNat (idNat f) (actInvNat A g h x)) (actInvNat A f (MC.tensorHom g h) x)

/-- **The pentagonator between inverse associativities is natural.** -/
theorem actConj_squareComm :
    SquareComm
      (pasteNat (nestedInvNat A f g h x) (A.actNat (MC.assocInvNat f g h) (idNat x)))
      (pasteNat (actInvNat A f g (A.actHom h x)) (actInvNat A (MC.tensorHom f g) h x))
      (actConj A a b c y).hom (actConj A a' b' c' y').hom := by
  refine SquareComm.inv _ _ (squareComm_conjugateEquiv
    (nla := A.pentagonTargetNat f g h x) (nlb := A.pentagonSourceNat f g h x) ?_ ?_
    (A.pentagonator_naturality f g h x))
  · exact squareComm_compCounit
      (nl₁ := A.assocNat (MC.tensorHom f g) h x) (nl₂ := A.assocNat f g (A.actHom h x))
      (assocCounit_squareComm (MC.tensorHom f g) h x)
      (assocCounit_squareComm f g (A.actHom h x))
  · exact squareComm_compUnit
      (squareComm_actAdjunction_unit A (adj := MC.assocAdjunction a b c)
        (adj' := MC.assocAdjunction a' b' c') (Adj := Adjunction.id y) (Adj' := Adjunction.id y')
        (nl := MC.assocNat f g h) (nr := MC.assocInvNat f g h) (nk := idNat x) (nj := idNat x)
        (MC.assocUnitIso_squareComm f g h) (SquareComm.rightUnitor_inv (idNat x)))
      (squareComm_compUnit (assocUnit_squareComm f (MC.tensorHom g h) x)
        (squareComm_actAdjunction_unit A (adj := Adjunction.id a) (adj' := Adjunction.id a')
          (Adj := actAdjunction A b c y) (Adj' := actAdjunction A b' c' y')
          (nl := idNat f) (nr := idNat f) (nk := A.assocNat g h x) (nj := actInvNat A g h x)
          (SquareComm.rightUnitor_inv (idNat f)) (assocUnit_squareComm g h x)))

/-- **Joining three is natural.** -/
theorem joinCell_squareComm :
    SquareComm
      (pasteNat (actInvNat A f g (A.actHom h x))
        (pasteNat (actInvNat A (MC.tensorHom f g) h x)
          (A.actNat (MC.assocNat f g h) (idNat x))))
      (nestedInvNat A f g h x)
      (joinCell A a b c y).hom (joinCell A a' b' c' y').hom := by
  have hε : ∀ (p q r : C) (z : M),
      (((A.freePseudofunctor z).mapUnitIso (MC.assocCounitIso p q r).symm).symm).hom =
        (A.act.mapAdjunction ((MC.assocAdjunction p q r).prod (Adjunction.id z))).counit :=
    fun p q r z => (pointAdjunction_counit A z (MC.assocAdjunction p q r)
      (MC.assocCounitIso p q r).symm rfl).symm
  have hc : SquareComm
      (pasteNat (A.actNat (MC.assocInvNat f g h) (idNat x))
        (A.actNat (MC.assocNat f g h) (idNat x)))
      (idNat (A.actHom (MC.tensorHom f (MC.tensorHom g h)) x))
      (((A.freePseudofunctor y).mapUnitIso (MC.assocCounitIso a b c).symm).symm).hom
      (((A.freePseudofunctor y').mapUnitIso (MC.assocCounitIso a' b' c').symm).symm).hom := by
    rw [hε, hε]
    exact squareComm_actAdjunction_counit A (adj := MC.assocAdjunction a b c)
      (adj' := MC.assocAdjunction a' b' c') (Adj := Adjunction.id y) (Adj' := Adjunction.id y')
      (nl := MC.assocNat f g h) (nr := MC.assocInvNat f g h) (nk := idNat x) (nj := idNat x)
      (MC.assocCounitIso_squareComm f g h) (SquareComm.rightUnitor_hom (idNat x))
  let E := A.actNat (MC.assocNat f g h) (idNat x)
  exact (SquareComm.associator_inv _ _ E).comp <|
    ((SquareComm.inv _ _ (actConj_squareComm A f g h x)).whiskerRight E).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (hc.whiskerLeft _).comp (SquareComm.rightUnitor_hom _)

end FarTopology.Fusion

end
