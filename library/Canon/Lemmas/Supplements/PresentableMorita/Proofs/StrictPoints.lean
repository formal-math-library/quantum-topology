import Canon.Lemmas.Supplements.MoritaObjects.Proofs.MoritaPairs
import Canon.Lemmas.Supplements.PresentableMorita.Basic

/-!
# Algebras with points and algebras in pointed objects

A chain of length `0` of composite algebras with points is a composite algebra in pointed objects.

## Main results

* `Supplements.PointedMorita.exists_pointedAlgebras`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

namespace Supplements

section Points

variable {K X Y : SSet.{u}} (k : K _⦋0⦌)

/-- A function with values in a part has its value at a point there. -/
theorem range_ihom_map_le (f : X ⟶ Y) : SSet.Subcomplex.range ((ihom K).map f) ≤
    (SSet.Subcomplex.range f).preimage (SSet.evalAt Y k) := by
  rintro d _ ⟨y, rfl⟩
  exact ⟨(SSet.evalAt X k).app d y, (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.NerveCube.ihom_map_evalAt f k) d) y).symm⟩

variable (hK : ∀ d, Subsingleton (K.obj d))

include hK

/-- A function on a point is constant. -/
theorem evalAt_comp_curry_snd : SSet.evalAt Y k ≫ MonoidalClosed.curry (snd K Y) = 𝟙 _ := by
  have h : snd K ((ihom K).obj Y) ≫ lift (SSet.const k) (𝟙 _) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext d x
      exact Subsingleton.elim _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
    SSet.evalAt, ← Category.assoc, h, Category.id_comp, MonoidalClosed.uncurry_id_eq_ev]

/-- A function on a point has values in a part if its value at the point is there. -/
theorem preimage_evalAt_le (f : X ⟶ Y) : (SSet.Subcomplex.range f).preimage (SSet.evalAt Y k) ≤
    SSet.Subcomplex.range ((ihom K).map f) := by
  have h : f ≫ MonoidalClosed.curry (snd K Y) =
      MonoidalClosed.curry (snd K X) ≫ (ihom K).map f := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]
  rintro d z ⟨x, hx⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
  have h₂ := congrArg ((MonoidalClosed.curry (snd K Y)).app d) hx
  have h₃ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (evalAt_comp_curry_snd (Y := Y) k hK) d) z
  exact ⟨(MonoidalClosed.curry (snd K X)).app d x, h₁.symm.trans (h₂.trans h₃)⟩

end Points

/-- A factor of an injective map through an injective map with the same image is invertible. -/
theorem isIso_of_range_le {A B C : SSet.{u}} {F : A ⟶ B} {i : B ⟶ C} {g : A ⟶ C} [Mono i] [Mono g]
    (h : F ≫ i = g) (hr : SSet.Subcomplex.range i ≤ SSet.Subcomplex.range g) : IsIso F := by
  obtain ⟨s, hs⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono g i hr
  exact ⟨s, (cancel_mono g).1 (by rw [Category.assoc, hs, h, Category.id_comp]),
    (cancel_mono i).1 (by rw [Category.assoc, h, hs, Category.id_comp])⟩

/-- The maps of the powers that two maps give compose. -/
theorem gammaAmbientMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    gammaAmbientMap f n ≫ gammaAmbientMap g n = gammaAmbientMap (f ≫ g) n :=
  (Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft _)
    ((Functor.whiskerRight_comp _ _ _).symm.trans (congrArg (Functor.whiskerRight · _)
      (MonoidalClosed.internalHom.flip.map_comp f g).symm)))

/-- Injective maps give injective maps of the powers. -/
theorem mono_gammaAmbientMap {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (n : ℕ) (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : Mono (((gammaAmbientMap f n).app m).app K) := by
  have := FoundationalLemmas.Joyal.mono_whiskerRight
    (s := (ihom (gammaUnder.{u}.obj (op m))).map f) (NDelta.{u} n)
  exact inferInstanceAs (Mono ((ihom _).map ((ihom _).map
    ((ihom (gammaUnder.{u}.obj (op m))).map f ▷ NDelta.{u} n))))

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)
  (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric ((Straightening.leftPart w).ι ≫ w ≫ q) r → HasGoodRelativeTensorProducts r)

/-- The members of chains of pointed objects keep points. -/
theorem range_le_coCartesianMembers (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    SSet.Subcomplex.range (((gammaAmbientMap (Straightening.leftPart w).ι n).app m).app (op K)) ≤
      coCartesianMembers w n m K :=
  le_iInf fun i => range_ihom_map_le i ((ihom (NDelta.over.{u} ((initFunctor n).obj K))).map
    ((ihom (gammaUnder.{u}.obj (op m))).map (Straightening.leftPart w).ι ▷ NDelta.{u} n))

/-- The chains of length `0` whose member keeps points are those of pointed objects. -/
theorem coCartesianMembers_le (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory)
    (hK : K (Fin.last n) = ⦋0⦌) : coCartesianMembers w n m K ≤ SSet.Subcomplex.range
      (((gammaAmbientMap (Straightening.leftPart w).ι n).app m).app (op K)) := by
  have h (d) : Subsingleton ((SSet.stdSimplex.{u}.obj (K (Fin.last n))).obj d) := by
    rw [hK]
    exact SSet.stdSimplex.objEquiv.subsingleton
  refine (iInf_le _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).trans ?_
  exact preimage_evalAt_le _ h _

include h hn hg in
/-- **Chains of length `0` of algebras with points are algebras in pointed objects.** -/
theorem exists_pointedAlgebras : ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (F : Y ⟶ P.pointed),
    IsAlgGamma ((Straightening.leftPart w).ι ≫ w ≫ q) n Y ∧
      (∀ m, IsNFoldSegal ((underlyingSegal (n + 1)).obj (Y.obj m))) ∧
      ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory), K (Fin.last n) = ⦋0⦌ →
        IsIso ((F.app m).app (op K)) := by
  obtain ⟨Y, ⟨ι', h'⟩, sY⟩ := exists_isAlgGamma hn h.isPointedObjects.1 hg
  have hr := range_app_eq_preimage h.isPointedObjects h.isSymmetricMonoidal hn
    h.hasGoodRelativeTensorProducts hg P.isEmbedding_plainι h'
  have hG := gammaAmbientMap_comp (Straightening.leftPart w).ι w n
  have hle (m K) : SSet.Subcomplex.range
      (((ι' ≫ gammaAmbientMap (Straightening.leftPart w).ι n).app m).app K) ≤
      SSet.Subcomplex.range ((P.pointedι.app m).app K) := by
    refine le_of_le_of_eq (le_inf ?_ ?_) (P.isEmbedding_pointedι m K.unop).2.symm
    · rintro d _ ⟨y, rfl⟩
      obtain ⟨y', hy'⟩ := (hr m K).le d ⟨y, rfl⟩
      exact ⟨y', hy'.trans
        (congrArg (fun t => ((t.app m).app K).app d (((ι'.app m).app K).app d y)) hG).symm⟩
    · refine le_trans ?_ (range_le_coCartesianMembers m K.unop)
      rintro d _ ⟨y, rfl⟩
      exact ⟨((ι'.app m).app K).app d y, rfl⟩
  obtain ⟨F, hF⟩ := exists_hom_of_range_le P.pointedι _
    (fun m K => (P.isEmbedding_pointedι m K.unop).1) hle
  refine ⟨Y, F, ⟨ι', h'⟩, sY, fun m K hK => ?_⟩
  have hFm : (F.app m).app (op K) ≫ (P.pointedι.app m).app (op K) = (ι'.app m).app (op K) ≫
      ((gammaAmbientMap (Straightening.leftPart w).ι n).app m).app (op K) :=
    congrArg (fun t => (t.app m).app (op K)) hF
  have := (h' m K).1
  have := (P.isEmbedding_pointedι m K).1
  have := mono_gammaAmbientMap (Straightening.leftPart w).ι n m (op K)
  refine isIso_of_range_le hFm ((P.isEmbedding_pointedι m K).2.trans_le fun d x hx => ?_)
  obtain ⟨y, rfl⟩ := coCartesianMembers_le m K hK d hx.2
  have hy : y ∈ ((SSet.Subcomplex.range ((P.plainι.app m).app (op K))).preimage
      (((gammaAmbientMap ((Straightening.leftPart w).ι ≫ w) n).app m).app (op K))).obj d :=
    hG ▸ hx.1
  rw [← hr] at hy
  obtain ⟨y', rfl⟩ := hy
  exact ⟨y', rfl⟩

end PointedMorita

end Supplements
