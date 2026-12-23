/-
The image of a map of strings of arrows under a trifunctor.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageString

/-!
# The image of a map of strings of arrows under a trifunctor

A trifunctor takes maps of strings of arrows to maps of their images.

* `StatementNotions.AlgebraicTrifunctor.imageOver`: the image of a map of strings, as a string over a
  string.
* `StatementNotions.AlgebraicTrifunctor.imageMap`: the image of a map of strings.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The image of the square of a 1-cell with identities. -/
theorem CategoryTheory.Pseudofunctor.mapSquare_idNat {A C : Type*} [Bicategory A] [Bicategory C]
    (T : A ⥤ᵖ C) {a b : A} (f : a ⟶ b) :
    T.mapSquare (idNat f) = whiskerLeftIso (T.map f) (T.mapId b) ≪≫ idNat (T.map f) ≪≫
      whiskerRightIso (T.mapId a).symm (T.map f) := by
  have h : T.map₂ (λ_ f).inv ≫ (T.mapComp (𝟙 a) f).hom =
      (λ_ (T.map f)).inv ≫ (T.mapId a).inv ▷ T.map f := by
    rw [← cancel_epi (T.map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      T.map₂_left_unitor]
    simp
  ext
  simp only [Pseudofunctor.mapSquare, idNat, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, T.map₂_right_unitor, Category.assoc, h,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.inv_hom_id_assoc]

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

section Squares

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B} {u : a ⟶ a'} {χ : a ⟶ b}
  {χ' : a' ⟶ b'} {t : b ⟶ b'} {m : b ⟶ c} {m' : b' ⟶ c'} {r : c ⟶ c'} {i : a ⟶ a} {i' : a' ⟶ a'}

/-- Two squares and their composite, with identities at the ends. -/
theorem idSquare_comm (e : i ≅ 𝟙 a) (e' : i' ≅ 𝟙 a') (X : u ≫ χ' ≅ χ ≫ t) (Y : t ≫ m' ≅ m ≫ r) :
    u ◁ ((α_ χ' m' (𝟙 c')).symm ≪≫ (ρ_ (χ' ≫ m') ≪≫ (λ_ (χ' ≫ m')).symm ≪≫
          whiskerRightIso e'.symm (χ' ≫ m'))).hom ≫
        (pasteNat (whiskerLeftIso u e' ≪≫ idNat u ≪≫ whiskerRightIso e.symm u)
          (pasteNat X Y)).hom =
      (pasteNat X (pasteNat Y (idNat r))).hom ≫ ((α_ χ m (𝟙 c)).symm ≪≫ (ρ_ (χ ≫ m) ≪≫
        (λ_ (χ ≫ m)).symm ≪≫ whiskerRightIso e.symm (χ ≫ m))).hom ▷ r := by
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ (e'.inv ≫ e'.hom) ▷ (χ' ≫ m') ⊗≫ (e.inv ▷ (u ≫ χ') ≫ i ◁ X.hom) ▷ m' ⊗≫
          i ◁ χ ◁ Y.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ X.hom ▷ m' ⊗≫ (e.inv ▷ (χ ≫ t ≫ m') ≫ i ◁ χ ◁ Y.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- Two squares and their composite, with an identity at the other end. -/
theorem unitSquare_comm (X : u ≫ χ' ≅ χ ≫ t) (Y : t ≫ m' ≅ m ≫ r) :
    u ◁ ((α_ χ' m' (𝟙 c')).symm ≪≫ ρ_ (χ' ≫ m')).hom ≫ (pasteNat X Y).hom =
      (pasteNat X (pasteNat Y (idNat r))).hom ≫
        ((α_ χ m (𝟙 c)).symm ≪≫ ρ_ (χ ≫ m)).hom ▷ r := by
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Squares

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} (G : AlgebraicTrifunctor S T obj)
  {n : ℕ} {v : Fin (n + 1) → S.Obj} {σ σ' : ArrowString S.associator S.leftUnitor S.rightUnitor v}
  (M : σ.Map σ')

/-- The comparisons of a trifunctor over the image of a map of strings. -/
def comparisonMap : (G.imageComparison σ).Map (G.imageComparison σ') where
  source := M
  target ij := (G.hom _ _).map (M.app ij)
  comp ij jk := pasteNat (χNat G.comp (M.app ij) (M.app jk)) ((G.hom _ _).mapSquare (M.χ ij jk))
  unit i := pasteNat (ιNat G.unit (v i)) ((G.hom _ _).mapSquare (M.ι i))
  app ij := idNat _
  χ_comm {i j k} ij jk := by
    have h := Pseudofunctor.mapSquare_idNat (T.comp _ _ _) ((G.hom (v i) (v j)).map (M.app ij) ×ₘ
      (G.hom (v j) (v k)).map (M.app jk))
    exact (congrArg (fun t => _ ◁ _ ≫ (pasteNat t _).hom) h).trans (idSquare_comm _ _ _ _)
  ι_comm _ := unitSquare_comm _ _

/-- The square of the comparison of the end of an identity with its image. -/
theorem unitTri_unitIso_symm {a : T.Obj} {i i' : T.Hom a a}
    {ι : idObj T.id a ⟶ i} {ι' : idObj T.id a ⟶ i'} {p : i ⟶ i'}
    (Y : idHom T.id a ≫ ι' ≅ ι ≫ p) : unitTri ι' ≪≫ (unitIso Y).symm = Y := by
  ext
  simp [unitIso]

/-- The image of a map of strings, as a string over a string. -/
def imageOver : ArrowString.Over (G.imageString σ) (G.imageString σ') where
  app ij := (G.hom _ _).map (M.app ij)
  χ ij jk := ((G.comparisonMap M).comp ij jk).symm
  ι i := unitIso ((G.comparisonMap M).unit i)
  ω ij jk kl := assocPush_iff.1 ((G.comparisonMap M).assocPush (λ_ (M.app ij)) (λ_ (M.app jk))
    (λ_ (M.app kl)) (isEquivalence_map_id _) (isEquivalence_map_id _) (isEquivalence_map_id _)
    (G.assocOver σ ij jk kl _ _ _) (G.assocOver σ' ij jk kl _ _ _))
  γ ij := leftPush_iff.1 ((G.comparisonMap M).leftPush (λ_ (M.app ij)) (isEquivalence_map_id _)
    (G.leftOver σ ij _) (G.leftOver σ' ij _))
  δ ij := (G.comparisonMap M).right_triangleComm (λ_ (M.app ij)) (isEquivalence_map_id _)
    (G.rightOver σ ij _) (G.rightOver σ' ij _)

/-- The image of a map of strings. -/
def imageMap : (G.imageString σ).Map (G.imageString σ') where
  app ij := (G.hom _ _).map (M.app ij)
  χ ij jk := (G.comparisonMap M).comp ij jk
  ι i := (G.comparisonMap M).unit i
  ω_comm ij jk kl := (G.imageOver M).toMap.ω_comm ij jk kl
  γ_comm ij := ((G.imageOver M).toMap.γ_comm ij).trans
    (congrArg (fun Y => (pasteNat (compNat T.comp Y (idNat _)) _).hom ≫ _)
      (unitTri_unitIso_symm ((G.comparisonMap M).unit _)))
  δ_comm ij := ((G.imageOver M).toMap.δ_comm ij).trans
    (congrArg (fun Y => (pasteNat (compNat T.comp (idNat _) Y) _).hom ≫ _)
      (unitTri_unitIso_symm ((G.comparisonMap M).unit _)))

end StatementNotions.AlgebraicTrifunctor
