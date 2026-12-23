import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontImages
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.EssentialImage
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.ObjectOfLoops

/-!
# Modules are the cocones on the surface of a gluing pattern

When a cocone of free modules moves the first of two factors round the handles by the jumps, the
cocones of maps out of its values are an equivalence: a map of cocones is fixed at the front disc,
where it commutes with the jumps, so it is a map of modules over the algebra of the pattern, and
every cocone in the opposite of modules is that of a module.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.faithful_homModel`, `Canon.GluingPattern.full_homModel`
* `Canon.GluingPattern.isEquivalence_homModel`
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe w v u uE uM

attribute [local instance] ModuleActions.linearOpposite

namespace DiscCocone

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {a : Mon A}
  {σ : DiscCocone k A (actionMonad a A).Algebra o} {e₁ : DiscEmbeddings o 1}

open ModuleCocone (standard)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [MonoidalPreadditive A] in
/-- A family of identifications of the entries is an identification of tuples. -/
theorem pi_eqToHom {r : ℕ} {X Y : Fin r → A} (h : ∀ i, X i = Y i) :
    ((fun i => eqToHom (h i)) : ∀ i, X i ⟶ Y i) = eqToHom (funext h) := by
  obtain rfl : X = Y := funext h
  rfl

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [MonoidalPreadditive A] in
/-- A tuple of one entry is the tuple of that entry. -/
theorem entryEvalIso_inv_app (Y : Fin 1 → A) :
    ∃ q, (ModuleCocone.entryEvalIso A).inv.app Y = eqToHom q :=
  ⟨funext fun i => by rw [Fin.fin_one_eq_zero i]; exact (ModuleCocone.entry_obj_zero A _).symm,
    pi_eqToHom fun i => by rw [Fin.fin_one_eq_zero i]; exact (ModuleCocone.entry_obj_zero A _).symm⟩

/-- The standard comparison at two discs is fusion followed by the identification of the merged
pair with one entry. -/
theorem standardIso_two_app (x y : A) :
    (σ.standardIso e₁ 2).hom.app ![x, y] ≫ (σ.oneDisc e₁).map (x ◁ (ρ_ y).hom) =
      (DiscValue.fuseAt σ.fuse e₁ ![x, y]).hom ≫
        (σ.value.cast rfl (merge_zero_eq_update ![x, y])).hom := by
  have hu : (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ A)).hom ≫ x ◁ (ρ_ y).hom = 𝟙 (x ⊗ y) := by simp
  have key : ∀ {V₂ V₁ O O₁ O₂ O₃ : (actionMonad a A).Algebra} {fu : V₂ ⟶ V₁} {m : V₁ ⟶ O}
      {r₁ : O ⟶ O₁} {al : O₁ ⟶ O₂} {w : O₂ ⟶ O₃} {c : V₁ ⟶ O₃} {g : O ⟶ O₃},
      r₁ ≫ al ≫ w = g → m ≫ g = c → (fu ≫ (m ≫ r₁) ≫ al) ≫ w = fu ≫ c := by
    intro V₂ V₁ O O₁ O₂ O₃ fu m r₁ al w c g h h'
    simp only [Category.assoc, h, h']
  refine key ((congrArg (_ ≫ ·) ((σ.oneDisc e₁).map_comp _ _).symm).trans
    (((σ.oneDisc e₁).map_comp _ _).symm.trans ((congrArg (σ.oneDisc e₁).map hu).trans
      ((σ.oneDisc e₁).map_id _)))) ?_
  refine (Category.comp_id _).trans ?_
  obtain ⟨q, hq⟩ := entryEvalIso_inv_app ((DiscTuple.merge A 0).obj ![x, y])
  refine (congrArg ((σ.value 1).obj ⟨e₁⟩).map hq).trans ?_
  rw [eqToHom_map]
  rfl

/-- A motion of the standard pair, read at two discs. -/
theorem map_eq_twoDiscsIso (φ : σ.oneDisc e₁ ≅ freeModule a) (p : standard e₁ 2 ⟶ standard e₁ 2)
    (J : ∀ x : A, x ⟶ a.X ⊗ x)
    (hJ : ∀ x y, σ.loopMap p x y ≫ φ.hom.app (x ⊗ y) = φ.hom.app (x ⊗ y) ≫ freeJumpLoop a J x y)
    (X : Fin 2 → A) :
    ((σ.value 2).map p).app X = (twoDiscsIso φ X).hom ≫ freeJumpLoop a J (X 0) (X 1) ≫
      (twoDiscsIso φ X).inv := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, ![x, y] = X :=
    ⟨X 0, X 1, funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))⟩
  have hT := standardIso_two_app (σ := σ) (e₁ := e₁) x y
  have key : ∀ {V O₂ O₃ P : (actionMonad a A).Algebra} {Vp : V ⟶ V} {S : V ⟶ O₂} {S' : O₂ ⟶ V}
      {w : O₂ ⟶ O₃} {w' : O₃ ⟶ O₂} {φ' : O₃ ⟶ P} {g : P ⟶ P} {T : V ⟶ O₃},
      S ≫ S' = 𝟙 _ → w ≫ w' = 𝟙 _ → S ≫ w = T →
      (w' ≫ (S' ≫ Vp ≫ S) ≫ w) ≫ φ' = φ' ≫ g → ∀ (t : V ≅ P), t.hom = T ≫ φ' →
      Vp = t.hom ≫ g ≫ t.inv := by
    intro V O₂ O₃ P Vp S S' w w' φ' g T hS hw hT h t ht
    subst hT
    rw [← Category.assoc, Iso.eq_comp_inv, ht, Category.assoc (S ≫ w), ← h]
    simp only [Category.assoc, reassoc_of% hw, reassoc_of% hS]
  exact key (Iso.hom_inv_id_app (σ.standardIso e₁ 2) ![x, y])
    (((σ.oneDisc e₁).mapIso (whiskerLeftIso x (ρ_ y))).hom_inv_id) hT (hJ x y)
    (twoDiscsIso φ ![x, y])
    (Category.assoc _ _ _).symm

end DiscCocone

namespace CoendAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {F : CoendAlgebra A} {a : Mon A} (g : F.toMon ⟶ a)
  (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The jump of a right dual, contracted with the object, is the component of the coend. -/
theorem jumpIso_rightDual_contract (V : A) [HasRightDual V] :
    freeModuleValue a ((jumpIso g hd).hom.app (Vᘁ : A)) ▷ V ≫ (α_ a.X (Vᘁ : A) V).hom ≫
        a.X ◁ (ε_ V (Vᘁ : A)) ≫ (ρ_ a.X).hom =
      F.ι V ≫ g.hom := by
  rw [jumpIso_app g hd V (Vᘁ : A), freeJump, freeModuleValue_extend]
  have h : F.pairJump V (Vᘁ : A) ▷ V ≫ (α_ _ _ _).hom ≫ F.pt ◁ ε_ V (Vᘁ : A) ≫ (ρ_ _).hom =
      F.ι V :=
    (tensorRightHomEquiv (Vᘁ : A) V (Vᘁ : A) F.pt).symm_apply_apply (F.ιPair V (Vᘁ : A))
  rw [← h]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

end CoendAlgebra

namespace GluingPattern

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {n : ℕ} {P : GluingPattern n} {F : CoendAlgebra A} {a : Mon A} {e : Fin n → (F.toMon ⟶ a)}
  {σ : DiscCocone k A (actionMonad a A).Algebra P.orientation}
  (φ : σ.oneDisc P.frontDisc ≅ freeModule a)

omit [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
include φ in
/-- Maps of modules are fixed by the cocones of maps out of the values. -/
theorem faithful_homModel : (DiscCocone.homModel k σ).Faithful :=
  DiscCocone.faithful_homModel_of_free φ

include φ in
/-- Every map of the cocones of maps out of the values comes from a map of modules. -/
theorem full_homModel [∀ r, PathConnectedSpace (DiscEmbeddings P.orientation r)]
    (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (ha : IsPatternAlgebra P F a e)
    (hJ : ∀ i x y, σ.loopMap (P.discFrontLoop i) x y ≫ φ.hom.app (x ⊗ y) =
      φ.hom.app (x ⊗ y) ≫ freeJumpLoop a
        (fun x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x)) x y) :
    (DiscCocone.homModel k σ).Full where
  map_surjective {y y'} t := by
    have := fun X : A => isLeftAdjoint_tensorLeft X
    obtain ⟨g, hg⟩ := DiscCocone.exists_homModel_map_of_loops φ ha
      (fun i x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x))
      (fun i => P.discFrontLoop i)
      (fun i X => DiscCocone.map_eq_twoDiscsIso φ (P.discFrontLoop i) _ (hJ i) X)
      (fun i V _ => ⟨(Vᘁ : A), V, ε_ V (Vᘁ : A), 𝟙 _,
        (Category.id_comp _).trans (CoendAlgebra.jumpIso_rightDual_contract (e i) hd V)⟩) t
    exact ⟨g, DiscCocone.modelApp_ext_oneDisc P.frontDisc hg⟩

include φ in
/-- The modules over the algebra of the pattern are the cocones in the opposite of modules, through
the cocones of maps out of the values. -/
theorem isEquivalence_homModel
    (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (ha : IsPatternAlgebra P F a e)
    (hJ : ∀ i x y, σ.loopMap (P.discFrontLoop i) x y ≫ φ.hom.app (x ⊗ y) =
      φ.hom.app (x ⊗ y) ≫ freeJumpLoop a
        (fun x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x)) x y) :
    (DiscCocone.homModel k σ).IsEquivalence :=
  have := P.pathConnectedSpace_discEmbeddings_pattern
  { faithful := faithful_homModel φ
    full := full_homModel φ hd ha hJ
    essSurj := essSurj_homModel φ hd ha hJ }

end GluingPattern

end Canon

end
