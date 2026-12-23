import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontImages
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneFuse
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValueFrontLoop

/-!
# The values at the disc in the half plane and at its standard pair

The value at one disc is the free module on the label. Read through fusion at the standard pair in
the half plane, the loop of the first disc round a handle jumps the first factor.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.GluingPattern.oneDiscValueIso`: the value at a family of one disc.

## Main results

* `Canon.GluingPattern.discFrontLoop_freeJumpLoop`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe v u

open ModuleCocone (standard)
open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] hJ in
/-- The only list of one index. -/
theorem keyList_fin_one {K : Type*} [LinearOrder K] (k : Fin 1 → K) : keyList k = [0] := by
  simp [keyList, Fin.fin_one_eq_zero]

/-- The value at a family of one disc is the free module on its label. -/
def oneDiscValueIso (e : DiscEmbeddings P.orientation 1) :
    (P.patternDiscValue hJ 1).obj ⟨e⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a :=
  eqToIso (congrArg (value a) (keyList_fin_one (P.key (P.shadow 1 e)))) ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents (fun X => ρ_ (X 0)) fun η => by
      show (η 0 ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ η 0
      rw [tensorHom_id, rightUnitor_naturality]) (freeModule a)

omit [BraidedCategory A] [BalancedBraided A] hJ in
/-- Two neighbours merged into a single disc are its product. -/
theorem blockValueIso_merge_comp (X : Fin 2 → A) {L : List (Fin 1)} {L' : List (Fin 2)}
    (h : L' = L.flatMap (DiscTuple.mergeBlocks 0)) (hL : L = [0]) (hL' : L' = [0, 1])
    (h₁ : (value a L).obj ((DiscTuple.merge A 0).obj X) =
      (value a [(0 : Fin 1)]).obj ((DiscTuple.merge A 0).obj X))
    (h₂ : (value a L').obj X = (value a [(0 : Fin 2), 1]).obj X) :
    (blockValueIso a (DiscTuple.mergeBlockIso A) h).hom.app X ≫ eqToHom h₁ ≫
        (freeModule a).map (ρ_ (X 0 ⊗ X 1)).hom =
      eqToHom h₂ ≫ (freeModule a).map (X 0 ◁ (ρ_ (X 1)).hom) := by
  subst hL hL'
  rw [blockValueIso_app, eqToHom_refl, eqToHom_refl]
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (((freeModule a).map_comp _ _).symm.trans (congrArg (freeModule a).map ?_))
  rw [show (DiscTuple.blocksListIso (DiscTuple.mergeBlockIso A) [(0 : Fin 1)]).hom.app X = _ from
    DiscTuple.mergeListIso_zero_cons [] X]
  have key {x y : A} : (𝟙 (x ⊗ y ⊗ 𝟙_ A) ≫ (α_ x y (𝟙_ A)).inv ≫
      (x ⊗ y) ◁ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A))) ≫ (ρ_ (x ⊗ y)).hom = x ◁ (ρ_ y).hom := by
    simp
  exact key

/-- The canonical class from the shadow of the standard pair goes to an identity. -/
theorem patternValue_map_canonicalHom (c : P.PointFamily 2) (h : P.order c = 1) :
    (patternValue J hJ 2).map (P.canonicalHom c h) =
      eqToHom (patternValue_obj_eq hJ (h.trans (P.order_standardFamily 1).symm)) := by
  have e := patternValue_map_cast hJ (P.canonicalPath c) rfl (congrArg P.standardFamily h.symm) rfl
    (patternValue_obj_eq hJ (by rw [P.order_standardFamily, P.order_standardFamily, h]))
  rw [patternValue_map_canonicalPath] at e
  refine e.trans ?_
  simp

/-- Read through fusion, the loop of the standard pair round a handle jumps the first factor. -/
theorem discFrontLoop_freeJumpLoop (hf : P.IsFusionNatural hJ) (b : Fin n) (X : Fin 2 → A) :
    ((P.patternDiscValue hJ 2).map (P.discFrontLoop b)).app X ≫
        ((P.patternFuse hf 0).hom.app (standard P.frontDisc 1)).app X ≫
          (oneDiscValueIso hJ P.frontDisc).hom.app ((DiscTuple.merge A 0).obj X) =
      ((P.patternFuse hf 0).hom.app (standard P.frontDisc 1)).app X ≫
        (oneDiscValueIso hJ P.frontDisc).hom.app ((DiscTuple.merge A 0).obj X) ≫
          freeJumpLoop a (fun x => freeModuleValue a ((J b).hom.app x)) (X 0) (X 1) := by
  have hk : keyList (P.key (P.shadow 2 (standard P.frontDisc 2).as)) = [0, 1] := by
    rw [keyList_key, P.order_shadow_standard 2]
    rfl
  have hS : keyList (P.key (P.standardFamily (1 : Equiv.Perm (Fin 2)))) = [0, 1] :=
    keyList_standardFamily_two
  have hΦ : ((P.patternFuse hf 0).hom.app (standard P.frontDisc 1)).app X ≫
      (oneDiscValueIso hJ P.frontDisc).hom.app ((DiscTuple.merge A 0).obj X) =
      eqToHom (congrArg (fun L => (value a L).obj X) hk) ≫
        (freeModule a).map (X 0 ◁ (ρ_ (X 1)).hom) := by
    rw [show (P.patternFuse hf 0).hom.app (standard P.frontDisc 1) = _ from
      patternFuse_app_halfPlane hf P.isHalfPlaneRound_frontDisc]
    refine (congrArg (_ ≫ ·) ?_).trans (blockValueIso_merge_comp X
      (keyList_pair P.isHalfPlaneRound_frontDisc) (keyList_fin_one _) hk
      (congrArg (fun L => (value a L).obj ((DiscTuple.merge A 0).obj X)) (keyList_fin_one _)) _)
    exact congrArg (· ≫ (freeModule a).map (ρ_ (X 0 ⊗ X 1)).hom)
      (eqToHom_app (congrArg (value a) (keyList_fin_one _)) _)
  have hmap : ((P.patternDiscValue hJ 2).map (P.discFrontLoop b)).app X ≫
      eqToHom (congrArg (fun L => (value a L).obj X) (hk.trans hS.symm)) =
      eqToHom (congrArg (fun L => (value a L).obj X) (hk.trans hS.symm)) ≫
        ((patternValue J hJ 2).map (pathHom (P.frontLoop b 1))).app X := by
    have hK := patternValue_map_canonicalHom hJ _ (P.order_shadow_standard 2)
    have e := ((patternValue J hJ 2).map_comp _ _).symm.trans
      ((congrArg (patternValue J hJ 2).map (P.map_shadow_discFrontLoop b)).trans
        ((patternValue J hJ 2).map_comp _ _))
    have e' := congr_app
      (((congrArg (_ ≫ ·) hK).symm.trans e).trans (congrArg (· ≫ _) hK)) X
    exact (congrArg (_ ≫ ·) (eqToHom_app _ X)).symm.trans
      (e'.trans (congrArg (· ≫ _) (eqToHom_app _ X)))
  have hloop := frontLoop_freeJumpLoop hJ b X
  have key : ∀ {W W' Z Q : (actionMonad a A).Algebra} {m : W ⟶ W} {f : W' ⟶ W'} {h : W = W'}
      {h' : W' = Z} {h'' : W = Z} {w : Z ⟶ Q} {g : Q ⟶ Q} {Φ : W ⟶ Q},
      m ≫ eqToHom h = eqToHom h ≫ f → f ≫ eqToHom h' ≫ w = (eqToHom h' ≫ w) ≫ g →
      Φ = eqToHom h'' ≫ w → m ≫ Φ = Φ ≫ g := by
    intro W W' Z Q m f h h' h'' w g Φ h₁ h₂ h₃
    subst h h' h₃
    simp_all
  exact (key (h' := congrArg (fun L => (value a L).obj X) hS) hmap hloop hΦ).trans
    (Category.assoc _ _ _)

end Canon.GluingPattern

end
