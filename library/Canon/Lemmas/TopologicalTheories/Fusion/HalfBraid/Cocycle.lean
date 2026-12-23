/-
The monoidality cells of a passing obey the cocycle law.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.CocycleCore
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCellCore
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Threefold
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans

/-!
# The cocycle law of a passing

Passing through a threefold composite is passing through its three factors, and the comparison of
the associativity between the two composites regroups them, so monoidality cells that read as
unitors obey the cocycle law.

* `FarTopology.Fusion.OppEnd.cocycle_at`: the law from readings at one object.
-/

universe w₀ w₃ v₃ u₃ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Readings of threefold composites follow one another. -/
theorem readComp₃_trans {a b c d : Q} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {l l' l'' : c ⟶ d}
    (e : f ≅ f') (e₂ : f' ≅ f'') (i : g ≅ g') (i₂ : g' ≅ g'') (j : l ≅ l') (j₂ : l' ≅ l'') :
    readComp (e ≪≫ e₂) (readComp (i ≪≫ i₂) (j ≪≫ j₂)) =
      readComp e (readComp i j) ≪≫ readComp e₂ (readComp i₂ j₂) :=
  (congrArg (readComp (e ≪≫ e₂)) (readComp_trans i i₂ j j₂)).trans (readComp_trans _ _ _ _)

/-- Readings of cells between threefold composites follow one another. -/
theorem Reads.trans₃ {a b c d b' c' : Q} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c}
    {l l' l'' : c ⟶ d} {u u' u'' : a ⟶ b'} {v v' v'' : b' ⟶ c'} {z z' z'' : c' ⟶ d}
    {η : f ≫ g ≫ l ⟶ u ≫ v ≫ z} {η' : f' ≫ g' ≫ l' ⟶ u' ≫ v' ≫ z'}
    {η'' : f'' ≫ g'' ≫ l'' ⟶ u'' ≫ v'' ≫ z''} {e : f ≅ f'} {i : g ≅ g'} {j : l ≅ l'}
    {e₂ : f' ≅ f''} {i₂ : g' ≅ g''} {j₂ : l' ≅ l''} {d₁ : u ≅ u'} {d₂ : v ≅ v'} {d₃ : z ≅ z'}
    {d₁' : u' ≅ u''} {d₂' : v' ≅ v''} {d₃' : z' ≅ z''}
    (h : Reads η (readComp e (readComp i j)) (readComp d₁ (readComp d₂ d₃)) η')
    (h' : Reads η' (readComp e₂ (readComp i₂ j₂)) (readComp d₁' (readComp d₂' d₃')) η'') :
    Reads η (readComp (e ≪≫ e₂) (readComp (i ≪≫ i₂) (j ≪≫ j₂)))
      (readComp (d₁ ≪≫ d₁') (readComp (d₂ ≪≫ d₂') (d₃ ≪≫ d₃'))) η'' := by
  rw [readComp₃_trans, readComp₃_trans]
  exact h.trans h'

/-- A square carrying a plain identity square, read further along its trivial sides. -/
theorem core_idSquareTrans {p q : Q} {v v' u u' : p ⟶ q} {j : p ⟶ p} {j' : q ⟶ q} {e : v ≅ u}
    {e' : v' ≅ u} {ej : j ≅ 𝟙 p} {ej' : j' ≅ 𝟙 q} {N : v ≫ j' ⟶ j ≫ v'}
    (h : Reads N (readComp e ej') (readComp ej e') ((ρ_ u).hom ≫ (λ_ u).inv)) (f : u ≅ u')
    {E : v ≅ u'} {E' : v' ≅ u'} (hE : E = e ≪≫ f) (hE' : E' = e' ≪≫ f) :
    Reads N (readComp E ej') (readComp ej E') ((ρ_ u').hom ≫ (λ_ u').inv) := by
  subst hE hE'
  have h' : Reads ((ρ_ u).hom ≫ (λ_ u).inv) (readComp f (Iso.refl (𝟙 q)))
      (readComp (Iso.refl (𝟙 p)) f) ((ρ_ u').hom ≫ (λ_ u').inv) := by
    simp [Reads, readComp]
  simpa only [Iso.trans_refl] using h.transComp h'

/-- An identity cell in front of a plain identity square. -/
theorem core_idSquarePre {p q : Q} {v v₀ v' u : p ⟶ q} {j : p ⟶ p} {j' : q ⟶ q} {e : v ≅ u}
    {e₀ : v₀ ≅ u} {e' : v' ≅ u} {ej : j ≅ 𝟙 p} {ej' : j' ≅ 𝟙 q} {η : v₀ ⟶ v}
    {N : v ≫ j' ⟶ j ≫ v'} (h₀ : Reads η e₀ e (𝟙 u))
    (h : Reads N (readComp e ej') (readComp ej e') ((ρ_ u).hom ≫ (λ_ u).inv)) :
    Reads (η ▷ j' ≫ N) (readComp e₀ ej') (readComp ej e') ((ρ_ u).hom ≫ (λ_ u).inv) :=
  (h₀.whiskerRight.comp h).of_eq rfl (by simp)

/-- An identity cell behind a plain identity square. -/
theorem core_idSquarePost {p q : Q} {v v₀ v' u : p ⟶ q} {j : p ⟶ p} {j' : q ⟶ q} {e : v ≅ u}
    {e₀ : v₀ ≅ u} {e' : v' ≅ u} {ej : j ≅ 𝟙 p} {ej' : j' ≅ 𝟙 q} {η : v' ⟶ v₀}
    {N : v ≫ j' ⟶ j ≫ v'} (h₀ : Reads η e' e₀ (𝟙 u))
    (h : Reads N (readComp e ej') (readComp ej e') ((ρ_ u).hom ≫ (λ_ u).inv)) :
    Reads (N ≫ j ◁ η) (readComp e ej') (readComp ej e₀) ((ρ_ u).hom ≫ (λ_ u).inv) :=
  (h.comp h₀.whiskerLeft).of_eq rfl (by simp)

/-- An inverse comparison of an associativity reads as the regrouping of three factors. -/
theorem core_assocSquare {o₀ o₁ o₂ o₃ : Q} {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃}
    {w : o₁ ⟶ o₃} (μ : w ≅ q₁ ≫ r₁) {g₀ J : o₀ ⟶ o₀} {H₁ H₂ : o₀ ⟶ o₃} {t₁ : o₃ ⟶ o₃}
    {a : g₀ ≅ J} (j : J ≅ 𝟙 o₀) {e₁ : H₁ ≅ (p ≫ q₁) ≫ r₁} {e₂ : H₂ ≅ p ≫ w} {d : t₁ ≅ 𝟙 o₃}
    {n : g₀ ≫ H₂ ⟶ H₁ ≫ t₁} {c : ((p ≫ q₁) ≫ r₁) ≫ 𝟙 o₃ ≅ J ≫ (p ≫ w)}
    (h : Reads n (readComp a e₂) (readComp e₁ d) c.inv)
    (hc : c = whiskerRightIso (whiskerLeftIso p μ ≪≫ (α_ p q₁ r₁).symm).symm (𝟙 o₃) ≪≫
      ρ_ (p ≫ w) ≪≫ (λ_ (p ≫ w)).symm ≪≫ whiskerRightIso j.symm (p ≫ w)) :
    Reads n (readComp (a ≪≫ j) e₂) (readComp e₁ d)
      ((λ_ (p ≫ w)).hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv ≫ (ρ_ ((p ≫ q₁) ≫ r₁)).inv) := by
  subst hc
  unfold Reads at h ⊢
  rw [h]
  simp only [readComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc j.hom e₂.hom]
  bicategory

variable {R : Type u₃} [Bicategory.{w₃, v₃} R] (G : R ⥤ᵖ Q)

/-- The image of a cell between threefold composites, between threefold composites of images. -/
abbrev mapThree {x₀ x₁ x₂ x₃ u₁ u₂ : R} {f₁ : x₀ ⟶ x₁} {f₂ : x₁ ⟶ x₂} {f₃ : x₂ ⟶ x₃}
    {g₁ : x₀ ⟶ u₁} {g₂ : u₁ ⟶ u₂} {g₃ : u₂ ⟶ x₃} (η : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₂ ≫ g₃) :=
  G.map f₁ ◁ (G.mapComp f₂ f₃).inv ≫ (G.mapComp f₁ (f₂ ≫ f₃)).inv ≫ G.map₂ η ≫
    (G.mapComp g₁ (g₂ ≫ g₃)).hom ≫ G.map g₁ ◁ (G.mapComp g₂ g₃).hom

/-- The image of a read cell between threefold composites reads as the image. -/
theorem reads_mapThree {x₀ x₁ x₂ x₃ u₁ u₂ : R} {f₁ f₁' : x₀ ⟶ x₁} {f₂ f₂' : x₁ ⟶ x₂}
    {f₃ f₃' : x₂ ⟶ x₃} {g₁ g₁' : x₀ ⟶ u₁} {g₂ g₂' : u₁ ⟶ u₂} {g₃ g₃' : u₂ ⟶ x₃}
    {η : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₂ ≫ g₃} {η' : f₁' ≫ f₂' ≫ f₃' ⟶ g₁' ≫ g₂' ≫ g₃'}
    {a₁ : f₁ ≅ f₁'} {a₂ : f₂ ≅ f₂'} {a₃ : f₃ ≅ f₃'} {b₁ : g₁ ≅ g₁'} {b₂ : g₂ ≅ g₂'}
    {b₃ : g₃ ≅ g₃'}
    (h : Reads η (readComp a₁ (readComp a₂ a₃)) (readComp b₁ (readComp b₂ b₃)) η') :
    Reads (mapThree G η) (readComp (G.map₂Iso a₁) (readComp (G.map₂Iso a₂) (G.map₂Iso a₃)))
      (readComp (G.map₂Iso b₁) (readComp (G.map₂Iso b₂) (G.map₂Iso b₃))) (mapThree G η') := by
  have he : ∀ {z₀ z₁ z₂ : R} {f f' : z₀ ⟶ z₁} {g g' : z₁ ⟶ z₂} (a : f ≅ f') (b : g ≅ g'),
      Reads (G.mapComp f g).inv (readComp (G.map₂Iso a) (G.map₂Iso b))
        (G.map₂Iso (readComp a b)) (G.mapComp f' g').inv := by
    intro z₀ z₁ z₂ f f' g g' a b
    have hr : G.map₂ (a.hom ▷ g ≫ f' ◁ b.hom) =
        (G.mapComp f g).hom ≫ G.map₂ a.hom ▷ G.map g ≫ G.map f' ◁ G.map₂ b.hom ≫
          (G.mapComp f' g').inv := by simp
    simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, hr, Iso.inv_hom_id_assoc, Category.assoc]
  have hi : Reads (G.map₂ η) (G.map₂Iso (readComp a₁ (readComp a₂ a₃)))
      (G.map₂Iso (readComp b₁ (readComp b₂ b₃))) (G.map₂ η') := by
    unfold Reads at h ⊢
    simp only [PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp, h]
  exact (he a₂ a₃).whiskerLeft.comp ((he a₁ (readComp a₂ a₃)).comp (hi.comp
    ((Reads.inv (η := (G.mapComp g₁ (g₂ ≫ g₃)).symm) (η' := (G.mapComp g₁' (g₂' ≫ g₃')).symm)
      (he b₁ (readComp b₂ b₃))).comp
      (Reads.inv (η := (G.mapComp g₂ g₃).symm) (η' := (G.mapComp g₂' g₃').symm)
        (he b₂ b₃)).whiskerLeft)))

/-- The image of an inverse passing through two factors reads as the regrouping of the images. -/
theorem reads_mapThree_passTensor {x y z : R} (q : x ⟶ y) (r : y ⟶ z) :
    Reads (mapThree G (passTensorCellIso q r).inv)
      (readComp (Iso.refl (G.map q)) (readComp (G.mapId y) (Iso.refl (G.map r))))
      (readComp (G.mapId x) (readComp (Iso.refl (G.map (q ≫ r))) (G.mapId z)))
      (𝟙 (G.map q ≫ 𝟙 (G.obj y) ≫ G.map r) ⊗≫ (G.mapComp q r).inv ⊗≫
        𝟙 (𝟙 (G.obj x) ≫ G.map (q ≫ r) ≫ 𝟙 (G.obj z))) := by
  simp only [Reads, readComp, mapThree, passTensorCellIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_left_unitor, Category.assoc]
  have hρ : ∀ {a b : R} (f : a ⟶ b), G.map₂ (ρ_ f).inv =
      (ρ_ (G.map f)).inv ≫ G.map f ◁ (G.mapId b).inv ≫ (G.mapComp f (𝟙 b)).inv := by
    intro a b f
    rw [← cancel_epi (G.map₂ (ρ_ f).hom), ← G.map₂_comp, Iso.hom_inv_id]
    simp
  have hl : ∀ {a b : R} (f : a ⟶ b), G.map₂ (λ_ f).inv =
      (λ_ (G.map f)).inv ≫ (G.mapId a).inv ▷ G.map f ≫ (G.mapComp (𝟙 a) f).inv := by
    intro a b f
    rw [← cancel_epi (G.map₂ (λ_ f).hom), ← G.map₂_comp, Iso.hom_inv_id]
    simp
  rw [hρ, hl]
  calc
    _ = 𝟙 _ ⊗≫ G.map q ◁ (G.mapComp (𝟙 y) r).inv ⊗≫
          ((G.mapComp q (𝟙 y ≫ r)).inv ≫ (G.mapComp q (𝟙 y ≫ r)).hom) ⊗≫
          G.map q ◁ (G.mapComp (𝟙 y) r).hom ⊗≫ G.map q ◁ (G.mapId y).hom ▷ G.map r ⊗≫
          (G.mapComp q r).inv ⊗≫ G.map (q ≫ r) ◁ (G.mapId z).inv ⊗≫
          (G.mapComp (q ≫ r) (𝟙 z)).inv ⊗≫ (G.mapId x).inv ▷ G.map ((q ≫ r) ≫ 𝟙 z) ⊗≫
          ((G.mapComp (𝟙 x) ((q ≫ r) ≫ 𝟙 z)).inv ≫
            (G.mapComp (𝟙 x) ((q ≫ r) ≫ 𝟙 z)).hom) ⊗≫
          (G.map (𝟙 x) ◁ (G.mapComp (q ≫ r) (𝟙 z)).hom ≫
            (G.mapId x).hom ▷ (G.map (q ≫ r) ≫ G.map (𝟙 z))) ⊗≫
          G.map (q ≫ r) ◁ (G.mapId z).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G.map q ◁ ((G.mapComp (𝟙 y) r).inv ≫ (G.mapComp (𝟙 y) r).hom) ⊗≫
          G.map q ◁ (G.mapId y).hom ▷ G.map r ⊗≫
          (G.mapComp q r).inv ⊗≫ G.map (q ≫ r) ◁ (G.mapId z).inv ⊗≫
          (G.mapComp (q ≫ r) (𝟙 z)).inv ⊗≫
          ((G.mapId x).inv ≫ (G.mapId x).hom) ▷ G.map ((q ≫ r) ≫ 𝟙 z) ⊗≫
          (G.mapComp (q ≫ r) (𝟙 z)).hom ⊗≫
          G.map (q ≫ r) ◁ (G.mapId z).hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G.map q ◁ (G.mapId y).hom ▷ G.map r ⊗≫
          (G.mapComp q r).inv ⊗≫ G.map (q ≫ r) ◁ (G.mapId z).inv ⊗≫
          ((G.mapComp (q ≫ r) (𝟙 z)).inv ≫ (G.mapComp (q ≫ r) (𝟙 z)).hom) ⊗≫
          G.map (q ≫ r) ◁ (G.mapId z).hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ G.map q ◁ (G.mapId y).hom ▷ G.map r ⊗≫
          (G.mapComp q r).inv ⊗≫
          G.map (q ≫ r) ◁ ((G.mapId z).inv ≫ (G.mapId z).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An image of two readings, split. -/
theorem core_map₂Iso_split {x y : R} {f f' f'' : x ⟶ y} {l : G.obj x ⟶ G.obj y}
    (e : l ≅ G.map f) (a : f ≅ f') (b : f' ≅ f'') :
    e ≪≫ G.map₂Iso (a ≪≫ b) ≪≫ Iso.refl (G.map f'') = (e ≪≫ G.map₂Iso a) ≪≫ G.map₂Iso b :=
  Iso.ext (by simp only [Iso.trans_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Category.comp_id, Category.assoc])

/-- The image of an identity reading drops out. -/
theorem core_map₂Iso_refl {x y : R} {f : x ⟶ y} {l u : G.obj x ⟶ G.obj y}
    (e : l ≅ G.map f) (i : G.map f ≅ u) :
    e ≪≫ G.map₂Iso (Iso.refl f) ≪≫ i = e ≪≫ i :=
  Iso.ext (by simp only [Iso.trans_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_id, Category.id_comp])

end Plain

namespace OppEnd

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] (k : Type w₀) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

set_option maxHeartbeats 1000000 in
-- The thirteen cells are matched with their readings up to unfolding of the components.
/-- Monoidality cells that read as unitors obey the cocycle law at an object where the square at
an associator reads as the regrouping of three factors. -/
theorem cocycle_at {P : LinearModuleEnd k A} {h : BraidFamily (tensorAssociator k A) P}
    (n : FamilySquares (tensorAssociator k A) h)
    {R : ∀ X Y, MonoidalityCell (tensorAssociator k A) h X Y} (X Y Z : LinearModuleEnd k A) (m : M)
    {p : P.1.obj (X.1.obj (Y.1.obj (Z.1.obj m))) ⟶ X.1.obj (P.1.obj (Y.1.obj (Z.1.obj m)))}
    {q : P.1.obj (Y.1.obj (Z.1.obj m)) ⟶ Y.1.obj (P.1.obj (Z.1.obj m))}
    {r : P.1.obj (Z.1.obj m) ⟶ Z.1.obj (P.1.obj m)}
    (eX : (h X).hom.trans.app (Y.1.obj (Z.1.obj m)) ≅ p)
    (eY : (h Y).hom.trans.app (Z.1.obj m) ≅ q) (eZ : (h Z).hom.trans.app m ≅ r)
    (eXY : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app (Z.1.obj m) ≅
      p ≫ X.1.map q)
    (eYZ : (h ((tensorAssociator k A).tensorObj Y Z)).hom.trans.app m ≅ q ≫ Y.1.map r)
    (eT : (h ((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj X Y)
      Z)).hom.trans.app m ≅ (p ≫ X.1.map q) ≫ X.1.map (Y.1.map r))
    (eT' : (h ((tensorAssociator k A).tensorObj X
      ((tensorAssociator k A).tensorObj Y Z))).hom.trans.app m ≅ p ≫ X.1.map (q ≫ Y.1.map r))
    (hn : Reads (cellApp k A (n ((tensorAssociator k A).assocApp X Y Z)).hom m)
      (readComp (readLeft k A P ((tensorAssociator k A).assocApp X Y Z) m ≪≫ P.1.mapId _) eT')
      (readComp eT (readRight k A ((tensorAssociator k A).assocApp X Y Z) P m ≪≫
        readAssoc k A X Y Z (P.1.obj m)))
      ((λ_ (p ≫ X.1.map (q ≫ Y.1.map r))).hom ≫ p ◁ (X.1.mapComp q (Y.1.map r)).hom ≫
        (α_ p (X.1.map q) (X.1.map (Y.1.map r))).inv ≫ (ρ_ _).inv))
    (hR₁ : Reads (cellApp k A (R X ((tensorAssociator k A).tensorObj Y Z)).hom m)
      (readComp (readAssoc k A P X ((tensorAssociator k A).tensorObj Y Z) m)
        (readComp eT' (readAssoc k A X ((tensorAssociator k A).tensorObj Y Z) P m)))
      (readComp (readRight k A (h X) ((tensorAssociator k A).tensorObj Y Z) m ≪≫ eX)
        (readComp (readAssoc k A X P ((tensorAssociator k A).tensorObj Y Z) m)
          (readLeft k A X (h ((tensorAssociator k A).tensorObj Y Z)) m ≪≫
            X.1.toPseudofunctor.map₂Iso eYZ)))
      (passTensorCell p (X.1.map (q ≫ Y.1.map r))))
    (hR₂ : Reads (cellApp k A (R ((tensorAssociator k A).tensorObj X Y) Z).hom m)
      (readComp (readAssoc k A P ((tensorAssociator k A).tensorObj X Y) Z m)
        (readComp eT (readAssoc k A ((tensorAssociator k A).tensorObj X Y) Z P m)))
      (readComp (readRight k A (h ((tensorAssociator k A).tensorObj X Y)) Z m ≪≫ eXY)
        (readComp (readAssoc k A ((tensorAssociator k A).tensorObj X Y) P Z m)
          (readLeft k A ((tensorAssociator k A).tensorObj X Y) (h Z) m ≪≫
            ((tensorAssociator k A).tensorObj X Y).1.toPseudofunctor.map₂Iso eZ)))
      (passTensorCell (p ≫ X.1.map q) (X.1.map (Y.1.map r))))
    (hR₃ : Reads (cellApp k A (R X Y).hom (Z.1.obj m))
      (readComp (readAssoc k A P X Y (Z.1.obj m))
        (readComp eXY (readAssoc k A X Y P (Z.1.obj m))))
      (readComp (readRight k A (h X) Y (Z.1.obj m) ≪≫ eX)
        (readComp (readAssoc k A X P Y (Z.1.obj m))
          (readLeft k A X (h Y) (Z.1.obj m) ≪≫ X.1.toPseudofunctor.map₂Iso eY)))
      (passTensorCell p (X.1.map q)))
    (hR₄ : Reads (cellApp k A (R Y Z).hom m)
      (readComp (readAssoc k A P Y Z m) (readComp eYZ (readAssoc k A Y Z P m)))
      (readComp (readRight k A (h Y) Z m ≪≫ eY)
        (readComp (readAssoc k A Y P Z m)
          (readLeft k A Y (h Z) m ≪≫ Y.1.toPseudofunctor.map₂Iso eZ)))
      (passTensorCell q (Y.1.map r))) :
    cellApp k A (cocycleA (monoidal k A).pentagonator (fun g => n g) R X Y Z) m =
      cellApp k A (cocycleB (monoidal k A).pentagonator R X Y Z) m := by
  let S := tensorAssociator k A
  have N₁ := core_idSquareTrans (core_idSquarePost
    (core_readsSelf (cellIso k A (S.tensorHomIso (Iso.refl (h X)) (S.tensorIdIso Y Z)) m)
      (readRight k A (h X) (S.tensorObj Y Z) m))
    (reads_assocNat_right k A (h X) Y Z m)) eX
    (E := readRight k A (S.tensorHom (h X) (𝟙 Y)) Z m ≪≫
      readRight k A (h X) Y (Z.1.obj m) ≪≫ eX)
    (E' := readRight k A (h X) (S.tensorObj Y Z) m ≪≫ eX) (Iso.trans_assoc _ _ _).symm rfl
  have N₂ := core_idSquareTrans (core_idSquarePre
    (core_readsSelf_inv (cellIso k A (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (h Z))) m)
      (readLeft k A (S.tensorObj X Y) (h Z) m))
    (reads_assocNat_left k A X Y (h Z) m))
    (X.1.toPseudofunctor.map₂Iso (Y.1.toPseudofunctor.map₂Iso eZ))
    (E := readLeft k A (S.tensorObj X Y) (h Z) m ≪≫
      (S.tensorObj X Y).1.toPseudofunctor.map₂Iso eZ) rfl rfl
  have N₃ := core_idSquareTrans (reads_assocNat_middle k A X (h Y) Z m)
    (X.1.toPseudofunctor.map₂Iso eY)
    (E := readRight k A (S.tensorHom (𝟙 X) (h Y)) Z m ≪≫
      readLeft k A X (h Y) (Z.1.obj m) ≪≫ X.1.toPseudofunctor.map₂Iso eY)
    (Iso.trans_assoc _ _ _).symm rfl
  have R₃ := (reads_tensorRightIso3 k A (R X Y) Z m).trans₃ hR₃
  have hi := reads_mapThree X.1.toPseudofunctor
    (Reads.inv (η := cellIso k A (R Y Z) m) (η' := passTensorCellIso q (Y.1.map r)) hR₄)
  have R₄ := (reads_tensorLeftIso3 k A X (R Y Z).symm m).trans₃
    (hi.trans₃ (reads_mapThree_passTensor X.1.toPseudofunctor q (Y.1.map r)))
  have R₄' := core_reads_congr (Q := M) R₄
    (congrArg₂ readComp (core_map₂Iso_split (Q := M) (R := M) X.1.toPseudofunctor _ _ _)
      (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)
        (core_map₂Iso_split (Q := M) (R := M) X.1.toPseudofunctor _ _ _)))
    (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)
      (congrArg₂ readComp (congrArg (_ ≪≫ ·) (Iso.trans_refl _))
        (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)))
  exact Reads.eq
    (core_reads_cocycleA (Q := M) (X.1.mapComp q (Y.1.map r))
      (π₁ := cellIso k A ((monoidal k A).pentagonator.app X Y Z P) m)
      (n₀ := cellIso k A (n (S.assocApp X Y Z)) m)
      (π₂ := cellIso k A ((monoidal k A).pentagonator.app P X Y Z) m)
      (R₁ := cellIso k A (R X (S.tensorObj Y Z)) m)
      (N₁ := cellIso k A (S.assocNat (h X) (𝟙 Y) (𝟙 Z) ≪≫ whiskerLeftIso _
        (S.tensorHomIso (Iso.refl (h X)) (S.tensorIdIso Y Z))) m)
      (π₃ := cellIso k A ((monoidal k A).pentagonator.app X P Y Z) m)
      (reads_pentagonator k A m X Y Z P) hn (reads_pentagonator k A m P X Y Z) hR₁ N₁
      (reads_pentagonator k A m X P Y Z))
    (core_reads_cocycleB (Q := M) (X.1.mapComp q (Y.1.map r))
      (R₂ := cellIso k A (R (S.tensorObj X Y) Z) m)
      (N₂ := cellIso k A (whiskerRightIso
        (S.tensorHomIso (S.tensorIdIso X Y).symm (Iso.refl (h Z))) _ ≪≫
          S.assocNat (𝟙 X) (𝟙 Y) (h Z)) m)
      (π₄ := cellIso k A ((monoidal k A).pentagonator.app X Y P Z) m)
      (R₃ := cellIso k A (S.tensorRightIso3 (R X Y) Z) m)
      (N₃ := cellIso k A (S.assocNat (𝟙 X) (h Y) (𝟙 Z)) m)
      (R₄ := cellIso k A (S.tensorLeftIso3 X (R Y Z).symm) m)
      hR₂ N₂ (reads_pentagonator k A m X Y P Z) R₃ N₃ R₄')
    rfl

end OppEnd

end FarTopology.Fusion
