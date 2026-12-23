import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.CutFamily

/-!
# The Segal condition in the last direction

With the first indices fixed, the spaces of composite algebras are the spaces of families over the
maps into these indices times a simplex. A vertex cuts such a simplex into two sides from which
families extend, so in the last direction they form a Segal space.

## Main results

* `Canon.isSegalSpace_moritaUple_last`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

variable (F) in
/-- The simplicial space of stably composite levels over the maps into `k`. -/
abbrev stablyCompositeLevels (k : MultiSimplex n) : SimplicialSpace.{u} :=
  NerveSection.levelSpaces (nerveMap (Over.forget k).op) F NerveSection.IsStablyComposite

/-- A point of a simplex splits the base of the levels over it. -/
theorem mono_const_levelBase (k : MultiSimplex n) (b : SimplexCategory) (i : Fin (b.len + 1)) :
    Mono (nerve (Over k)ᵒᵖ ◁ SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ b i)) := by
  have h : SimplexCategory.const ⦋0⦌ b i ≫ SimplexCategory.const b ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have : IsSplitMono (nerve (Over k)ᵒᵖ ◁ SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ b i)) :=
    IsSplitMono.mk' ⟨nerve (Over k)ᵒᵖ ◁ SSet.stdSimplex.{0}.map (SimplexCategory.const b ⦋0⦌ 0),
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg (nerve (Over k)ᵒᵖ ◁ ·) ((SSet.stdSimplex.{0}.map_comp _ _).symm.trans
          ((congrArg SSet.stdSimplex.{0}.map h).trans (SSet.stdSimplex.{0}.map_id _)))).trans
            (MonoidalCategory.whiskerLeft_id _ _))⟩
  infer_instance

/-- Restriction to a point of the simplex is a Kan fibration of levels. -/
theorem fibration_stablyCompositeLevels_map (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (k : MultiSimplex n) (b : SimplexCategory) (i : Fin (b.len + 1)) :
    Fibration ((stablyCompositeLevels F k).map (SimplexCategory.const ⦋0⦌ b i).op) :=
  have := mono_const_levelBase k b i
  NerveSection.fibration_familyMap (F := F) (p := levelProjection k b)
    (φ := nerve (Over k)ᵒᵖ ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ b i))
    (P := IsStablyCompositeLevel) (P' := IsStablyCompositeLevel (k := k) (b := ⦋0⦌)) hF
    (fun _ hs ↦ NerveSection.AtVertices.pullback (R := NerveSection.IsStablyComposite) _ hs)
    fun t ht _ ↦ isStablyCompositeLevel_invariant hF t ht

/-- The levels over the maps into `k` form a Segal space. -/
theorem isSegalSpace_stablyCompositeLevels (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (k : MultiSimplex n) : (stablyCompositeLevels F k).IsSegalSpace := by
  refine ⟨fun b ↦ kanComplex_levelFamilySpace hF k b.unop, fun m l ↦ ?_⟩
  have : SSet.KanComplex (NerveSection.levelSpaces (nerveMap (Over.forget k).op) F
      NerveSection.IsStablyComposite _⦋0⦌) := kanComplex_levelFamilySpace hF k ⦋0⦌
  have : Fibration ((stablyCompositeLevels F k).map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) :=
    fibration_stablyCompositeLevels_map hF k _ _
  exact NerveSection.isHomotopyPullback_levelSpaces hF

/-- Restriction along maps of indices which only move the simplex is a map of levels. -/
theorem levelRestrict_levelCast {k₀ k k' : MultiSimplex n} {b₀ b₀' b b' : SimplexCategory}
    (e₁ : k = k₀) (e₁' : k' = k₀) (e₂ : b = b₀) (e₂' : b' = b₀') (h : k' ⟶ k) (η : b' ⟶ b)
    (θ : b₀' ⟶ b₀) (hh : h = eqToHom (e₁'.trans e₁.symm))
    (hη : η = eqToHom e₂' ≫ θ ≫ eqToHom e₂.symm) :
    levelRestrict F h η ≫ (levelCast e₁' e₂').hom =
      (levelCast e₁ e₂).hom ≫ (stablyCompositeLevels F k₀).map θ.op := by
  refine (levelRestrict_cast e₁ e₁' e₂ e₂' h η (𝟙 k₀) θ (hh.trans (by simp)) hη).trans ?_
  refine congrArg ((levelCast e₁ e₂).hom ≫ ·)
    (SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s.1
    (Prod.ext (Prod.ext ?_ rfl) rfl)))
  show (x.1.1 ⋙ (Over.map (𝟙 _)).op) = x.1.1
  rw [Over.mapId_eq]
  rfl

/-- The indices with the first ones fixed and the last one varying. -/
abbrev lastIndices (k : MultiSimplex (n + 1)) : SimplexCategory ⥤ MultiSimplex (n + 1) :=
  Functor.pi' fun j ↦ if j = Fin.last n then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)

theorem lastIndices_castSucc (k : MultiSimplex (n + 1)) (j : Fin n) :
    (if j.castSucc = Fin.last n then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j.castSucc)) =
      (Functor.const SimplexCategory).obj (k j.castSucc) :=
  if_neg (Fin.castSucc_ne_last j)

theorem firstIndices_lastIndices (k : MultiSimplex (n + 1)) (b : SimplexCategory) :
    (MultiSimplex.firstIndices n).obj ((lastIndices k).obj b) =
      (MultiSimplex.firstIndices n).obj k :=
  funext fun j ↦ Functor.congr_obj (lastIndices_castSucc k j) b

theorem last_lastIndices (k : MultiSimplex (n + 1)) (b : SimplexCategory) :
    (lastIndices k).obj b (Fin.last n) = b :=
  Functor.congr_obj (if_pos rfl) b

/-- The last direction of the spaces of composite algebras consists of the levels over the maps
into the first indices. -/
noncomputable def moritaUpleLastIso (C : EnMonoidalQuasicategory.{u} n)
    (k : MultiSimplex (n + 1)) : C.moritaUple.direction (Fin.last n) k ≅
      stablyCompositeLevels C.diagram ((MultiSimplex.firstIndices n).obj k) :=
  NatIso.ofComponents
    (fun b ↦ moritaLevelIso C ((lastIndices k).obj b.unop) ≪≫
      levelCast (firstIndices_lastIndices k b.unop) (last_lastIndices k b.unop))
    fun {b b'} θ ↦ by
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (moritaUple_map_moritaLevelIso C ((lastIndices k).map θ.unop))).trans
          (Category.assoc _ _ _))).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg ((moritaLevelIso C _).hom ≫ ·) (levelRestrict_levelCast _ _ _ _ _ _ θ.unop
        (funext fun j ↦ ?_) (Functor.congr_hom (if_pos rfl) θ.unop))
      refine ((Functor.congr_hom (lastIndices_castSucc k j) θ.unop).trans ?_).trans
        (Functor.eqToHom_proj ((firstIndices_lastIndices k b'.unop).trans
          (firstIndices_lastIndices k b.unop).symm) j).symm
      exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- In the last direction the spaces of composite algebras form a Segal space. -/
theorem isSegalSpace_moritaUple_last (C : EnMonoidalQuasicategory.{u} n)
    (k : MultiSimplex (n + 1)) : (C.moritaUple.direction (Fin.last n) k).IsSegalSpace := by
  let e := moritaUpleLastIso C k
  have hS := isSegalSpace_stablyCompositeLevels (F := C.diagram) C.isQuasicategory
    ((MultiSimplex.firstIndices n).obj k)
  refine ⟨fun b ↦ kanComplex_moritaUple C ((lastIndices k).obj b.unop), fun m l ↦ ?_⟩
  have := hS.isKan (op ⦋0⦌)
  have := hS.isKan (op ⦋m⦌)
  have := hS.isKan (op ⦋l⦌)
  have : ∀ j, SSet.KanComplex ((C.moritaUple.direction (Fin.last n) k).obj (op j)) :=
    fun j ↦ kanComplex_moritaUple C ((lastIndices k).obj j)
  have he : ∀ b, IsWeakEquivalence (e.hom.app b) := fun b ↦ IsWeakEquivalence.of_isIso _
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (e.hom.naturality _) (e.hom.naturality _)
    (e.hom.naturality _) (e.hom.naturality _) (he _) (he _) (he _) (he _)).2 (hS.segal m l)

end Canon
