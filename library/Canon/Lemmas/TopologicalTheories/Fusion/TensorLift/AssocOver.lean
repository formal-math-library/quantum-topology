/-
The associativity of a module 2-functor on cells over cells.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ActionOver
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Comparison
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PentagonCell

/-!
# The associativities over one another

Along a module 2-functor the inverse of `ω` and the lift cell are squares under which the
associativities, their units and counits, their squares and the pentagonators correspond.

* `FarTopology.Fusion.assocAt`, `FarTopology.Fusion.liftAt`: the squares at an end.
* `FarTopology.Fusion.overCell_assocUnit`, `FarTopology.Fusion.overCell_assocCounit`,
  `FarTopology.Fusion.overCell_actInvNat`, `FarTopology.Fusion.overCell_pentagonator`: the laws.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Squares

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {a a' b b' c c' : D} {x : a ⟶ a'} {y : b ⟶ b'}

/-- A conjugation of the last end passes out of a pasting. -/
theorem sqVPaste_conjSquare {z z' : c ⟶ c'} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (i : z ≅ z') :
    sqVPaste σ (conjSquare τ (Iso.refl _) i) = conjSquare (sqVPaste σ τ) (Iso.refl _) i := by
  ext
  simp only [sqVPaste, conjSquare, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- A conjugation of the last end moves from one of two commuting squares to the other. -/
theorem legsComm_conjSquare_end {y y' : b ⟶ b'} {u w : a ⟶ b} {u' w' : a' ⟶ b'}
    {n : u ≫ y ≅ x ≫ u'} {n₂ : w ≫ y' ≅ x ≫ w'} {i : y ≅ y'} {s : u ⟶ w} {t : u' ⟶ w'}
    (h : LegsComm (Bicategory.conjSquare n (Iso.refl _) i) n₂ s t) :
    LegsComm n (Bicategory.conjSquare n₂ (Iso.refl _) i.symm) s t := by
  unfold LegsComm at *
  simp only [Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, Category.comp_id,
    Category.assoc] at *
  rw [← whisker_exchange_assoc, h]
  simp

/-- A conjugation of the last end moves across two pasted squares. -/
theorem legsComm_conjSquare_paste {d d' e e' : D} {z z' : c ⟶ c'} {y' : d ⟶ d'} {w₀ : e ⟶ e'}
    {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ e} {v' : b' ⟶ e'} {r : e ⟶ c} {r' : e' ⟶ c'}
    {p : a ⟶ d} {p' : a' ⟶ d'} {q : d ⟶ c} {q' : d' ⟶ c'} {P : u ≫ y ≅ x ≫ u'}
    {Q : v ≫ w₀ ≅ y ≫ v'} {T T' : r ≫ z ≅ w₀ ≫ r'} {S : p ≫ y' ≅ x ≫ p'}
    {U : q ≫ z' ≅ y' ≫ q'} {i : z ≅ z'} {s : u ≫ v ≫ r ⟶ p ≫ q} {t : u' ≫ v' ≫ r' ⟶ p' ≫ q'}
    (h : LegsComm (Bicategory.sqVPaste P (Bicategory.sqVPaste Q
      (Bicategory.conjSquare T (Iso.refl _) i))) (Bicategory.sqVPaste S U) s t) (e : T = T') :
    LegsComm (Bicategory.sqVPaste P (Bicategory.sqVPaste Q T'))
      (Bicategory.sqVPaste S (Bicategory.conjSquare U (Iso.refl _) i.symm)) s t := by
  subst e
  rw [sqVPaste_conjSquare, sqVPaste_conjSquare] at h
  rw [sqVPaste_conjSquare]
  exact legsComm_conjSquare_end h

/-- Natural cells between two pasted pairs of squares make the squares commute with the legs. -/
theorem legsComm_of_naturalCell {e e' f f' g g' h h' : D} {l : e ⟶ g} {l' : e' ⟶ g'}
    {u : e ⟶ e'} {u₁ : g ⟶ g'} {p : e ⟶ f} {p' : e' ⟶ f'} {k : f ⟶ h} {k' : f' ⟶ h'}
    {v : f ⟶ f'} {v₁ : h ⟶ h'} {q : g ⟶ h} {q' : g' ⟶ h'} (c : u ≫ p' ≅ p ≫ v)
    (m : v ≫ k' ≅ k ≫ v₁) (N : u ≫ l' ≅ l ≫ u₁) (d : u₁ ≫ q' ≅ q ≫ v₁) (ω : p ≫ k ≅ l ≫ q)
    (ω' : p' ≫ k' ≅ l' ≫ q')
    (H : SquareComm (Bicategory.pasteNat c m) (Bicategory.pasteNat N d) ω.hom ω'.hom) :
    LegsComm (Bicategory.sqVPaste c ω'.symm) (Bicategory.sqVPaste ω.symm d) N.hom m.hom := by
  unfold SquareComm at H
  unfold LegsComm
  simp only [Bicategory.sqVPaste, Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at *
  calc
    _ = 𝟙 _ ⊗≫ u ◁ (ω'.inv ≫ ω'.hom) ⊗≫ N.hom ▷ q' ⊗≫ l ◁ d.hom ⊗≫ ω.inv ▷ v₁ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ ω'.inv ⊗≫ (u ◁ ω'.hom ≫ (α_ u l' q').inv ≫ N.hom ▷ q' ≫ (α_ l u₁ q').hom ≫
          l ◁ d.hom ≫ (α_ l q v₁).inv) ⊗≫ ω.inv ▷ v₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u ◁ ω'.inv ⊗≫ c.hom ▷ k' ⊗≫ p ◁ m.hom ⊗≫ (ω.hom ≫ ω.inv) ▷ v₁ ⊗≫ 𝟙 _ := by
      rw [H]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Squares

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- The square over the associativity at an end. -/
def assocAt (a b : C) {z : N} {X : M} (e : z ⟶ F.obj X) :
    B.assocApp a b z ≫ actEnd F a (actEnd F b e) ≅
      actEnd F (MC.tensorObj a b) e ≫ F.map (A.assocApp a b X) :=
  conjSquare (pasteNat (B.assocIdNat a b e).symm (F.ω a b X).symm) (Iso.refl _)
    (whiskerRightIso ((actLeft B a).mapComp (B.actHom (𝟙 b) e) (F.χApp b X))
        (F.χApp a (A.actObj b X)) ≪≫ α_ _ _ _).symm

/-- The square over the inverse associativity at an end. -/
def liftAt (a b : C) {z : N} {X : M} (e : z ⟶ F.obj X) :
    B.assoc.inv.app ((a, b), z) ≫ actEnd F (MC.tensorObj a b) e ≅
      actEnd F a (actEnd F b e) ≫ F.map (A.assoc.inv.app ((a, b), X)) :=
  F.toPseudofunctor.mateOver (modAppIso A.assoc.unit ((a, b), X)) (actCounit B a b z)
    (assocAt F a b e)

variable (a b : C) {z : N} {X : M} (e : z ⟶ F.obj X) (m : M)

/-- The units of the associativities lie over one another. -/
theorem overCell_assocUnit :
    F.toPseudofunctor.OverCell (F.toPseudofunctor.idOver (F.χApp (MC.tensorObj a b) m))
      (F.toPseudofunctor.compOver (F.ω a b m).symm (liftCell F a b m))
      (modAppIso B.assoc.unit ((a, b), F.obj m)).hom (modAppIso A.assoc.unit ((a, b), m)).hom :=
  Pseudofunctor.overCell_unit (B.assoc.appAdjunction ((a, b), F.obj m)) rfl rfl _

/-- The counits of the associativities lie over one another. -/
theorem overCell_assocCounit :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (liftCell F a b m) (F.ω a b m).symm)
      (F.toPseudofunctor.idOver (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)))
      (actCounit B a b (F.obj m)).hom (actCounit A a b m).hom :=
  Pseudofunctor.overCell_counit (A.assoc.appAdjunction ((a, b), m)) rfl rfl _

/-- The units at an end. -/
theorem overCell_assocUnit_at :
    F.toPseudofunctor.OverCell (F.toPseudofunctor.idOver (actEnd F (MC.tensorObj a b) e))
      (F.toPseudofunctor.compOver (assocAt F a b e) (liftAt F a b e))
      (modAppIso B.assoc.unit ((a, b), z)).hom (modAppIso A.assoc.unit ((a, b), X)).hom :=
  Pseudofunctor.overCell_unit (B.assoc.appAdjunction ((a, b), z)) rfl rfl _

variable {a b m} {a' b' : C} {m' : M} (f : a ⟶ a') (g : b ⟶ b') (y : m ⟶ m')

/-- The squares of the inverse associativities lie over one another. -/
theorem overCell_actInvNat :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F f (F.χNat g y)) (liftCell F a' b' m'))
      (F.toPseudofunctor.compOver (liftCell F a b m) (F.χNat (MC.tensorHom f g) y))
      (actInvNat B f g (F.map y)).hom (actInvNat A f g y).hom := by
  exact Pseudofunctor.OverCell.of_legsComm
    (legsComm_of_naturalCell (actSquare F f (F.χNat g y))
      (F.toPseudofunctor.mapSquare (actInvNat A f g y)) (actInvNat B f g (F.map y)) _
      (liftCell F a b m).symm (liftCell F a' b' m').symm
      (SquareComm.inv _ _ (liftCell_naturality F f g y)))
    rfl

variable (a b m) (c : C)

/-- **The pentagonators lie over one another.** -/
theorem overCell_pentagonator :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passNat F (MC.assocApp a b c) m)
        (F.toPseudofunctor.compOver (F.ω a (MC.tensorObj b c) m).symm
          (actSquare F (𝟙 a) (F.ω b c m).symm)))
      (F.toPseudofunctor.compOver (F.ω (MC.tensorObj a b) c m).symm
        (assocAt F a b (F.χApp c m)))
      (B.pentagonator a b c (F.obj m)).hom (A.pentagonator a b c m).hom := by
  have h := F.assoc_axiom a b c m
  rw [actComp_triple] at h
  have h' := legsComm_pentagon_step (passNat F (MC.assocApp a b c) m)
    (F.ω a (MC.tensorObj b c) m) ((actLeft B a).mapSquare (F.ω b c m))
    ((actLeft B a).mapComp (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m)))
    (F.χNat (𝟙 a) (A.assocApp b c m)) (F.ω (MC.tensorObj a b) c m)
    (B.assocIdNat a b (F.χApp c m)) (F.ω a b (A.actObj c m)) h
  have e : ((actLeft B a).mapSquare (F.ω b c m)).symm =
      B.actNat (idNat (𝟙 a)) (F.ω b c m).symm := by
    rw [← Pseudofunctor.mapSquare_symm, mapSquare_actLeft]
  have h'' := legsComm_conjSquare_paste h' (congrArg (pasteNat · (F.χNat (𝟙 a)
      (A.assocApp b c m))) e)
  have hK := LegsComm.comp (LegsComm.inv (Iso.refl _) (F.mapComp₃ _ _ _).symm
    (Pseudofunctor.OverCell.compOver₃_legsComm (passNat F (MC.assocApp a b c) m)
      (F.ω a (MC.tensorObj b c) m).symm (actSquare F (𝟙 a) (F.ω b c m).symm)))
    (h''.comp
      (Pseudofunctor.OverCell.compOver_legsComm (F.ω (MC.tensorObj a b) c m).symm
        (assocAt F a b (F.χApp c m))))
  refine LegsComm.of_eq hK ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · simp

end FarTopology.Fusion

end
