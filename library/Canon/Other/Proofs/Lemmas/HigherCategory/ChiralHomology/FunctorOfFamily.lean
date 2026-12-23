import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ModelUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.UniverseLift
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TruncationAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence

/-!
# Functors to the Morita category from families of composite algebras

A family of composite algebras over a diagram equivalent to a small one of `n`-fold Segal spaces
gives a functor from the completion of that diagram to the truncated Morita category: the family
lifts to the underlying fold Segal spaces, hence to the category, and completions keep their
universal property in the universe of the category.

## Main results

* `Canon.MoritaCategory.exists_functor_of_family`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

open MultiSimplicialSpace vertexProducts

namespace MoritaCategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (M : MoritaCategory S n)

/-- When the composite algebras form uple Segal spaces, a map to the fibrant model out of a
diagram constant above every direction lifts to the category through the underlying fold Segal
spaces, up to components. -/
theorem exists_lift_category (hseg : ∀ m, ((S.moritaGamma n).level m).IsNUpleSegalSpace)
    {W : GammaSpace.{u} (n + 1)} (hW : ∀ i, IsConstantAbove W i) (φ : W ⟶ M.uple) :
    ∃ G : W ⟶ M.category, (∃ ψ : Prod.sectR (SegalGamma.mk 1) _ ⋙ W ⟶
        Prod.sectR (SegalGamma.mk 1) _ ⋙ M.fold,
      SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _ M.fromFold)) =
          SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft _ φ)) ∧
        SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _ (M.toCompletion ≫ M.toCategory))) =
          SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft _ G))) ∧
      ∀ (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) (w : (W.obj x) _⦋0⦌),
      ∃ y : (M.fold.obj x) _⦋0⦌,
        SSet.π₀.mk ((M.fromFold.app x).app (op ⦋0⦌) y) =
            SSet.π₀.mk ((φ.app x).app (op ⦋0⦌) w) ∧
          SSet.π₀.mk (((M.toCompletion ≫ M.toCategory).app x).app (op ⦋0⦌) y) =
            SSet.π₀.mk ((G.app x).app (op ⦋0⦌) w) := by
  have hu := M.fromFold_universal
  have hY : ∀ x, SSet.KanComplex (M.uple.obj x) := fun x ↦
    (hu.level x.1.card).fibrant_target.kanComplex_obj x.2
  obtain ⟨X, k, -, hX, hk⟩ := InjectiveReplacement.exists_replacement hY
  have hS : ∀ a, IsNUpleSegalSpace (Prod.sectR a _ ⋙ X) := fun a ↦
    ((hseg a.card).of_levelwise (F := Functor.whiskerLeft (Prod.sectR a _) M.toUple)
      (fun v ↦ M.toUple_equivalence _) fun v ↦ hY (a, v)).of_levelwise
        (F := Functor.whiskerLeft (Prod.sectR a _) k) (fun v ↦ hk _) fun v ↦ hX.kanComplex_obj _
  obtain ⟨U, ι, hU, hι, -, -, huniv⟩ := vertexProducts.exists_underlying hX hS
  have hfold : ∀ i, IsConstantAbove M.fold i := fun i x ↦
    (hu.level x.obj.1.card).isNFold.essentiallyConstant i x.obj.2.unop x.property
  obtain ⟨c, hc⟩ := (huniv W hW).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (φ ≫ k)))
  obtain ⟨φ', rfl⟩ := c.mk_surjective
  obtain ⟨ψ, rfl⟩ := mapSpace.ofHom_surjective φ'
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  obtain ⟨g, hgw, hg⟩ :=
    M.exists_fold_comparison k hk hX hU
      ⟨fun a ↦ hS (SegalGamma.mk a), fun a ↦ hι (SegalGamma.mk a)⟩
      (huniv M.fold hfold).bijective_mapπ₀
  obtain ⟨h, hh⟩ := M.exists_toCategory hgw
  refine ⟨ψ ≫ h, ?_, fun x w ↦ ?_⟩
  · let R := (Functor.whiskeringLeft _ _ SSet.{u}).obj
      (Prod.sectR (SegalGamma.mk 1) (MultiSimplex (n + 1))ᵒᵖ)
    have hg₁ := mapSpace.isWeakEquivalence_postcomp_of_levelwise (g := R.map g) (fun j ↦ hgw _)
      (hu.level 1).fibrant_source (hU.sectR _) (R.obj W)
    have hk₁ := mapSpace.isWeakEquivalence_postcomp_of_levelwise (g := R.map k) (fun j ↦ hk _)
      (hu.level 1).fibrant_target (hX.sectR _) (R.obj W)
    obtain ⟨c', hψ⟩ := hg₁.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (R.map ψ)))
    obtain ⟨ψ₀, rfl⟩ := c'.mk_surjective
    obtain ⟨ψ₁, rfl⟩ := mapSpace.ofHom_surjective ψ₀
    rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hψ
    have hgι := mapSpace.π₀_mk_ofHom_whiskerLeft (Prod.sectR (SegalGamma.mk 1) _) hX hg
    have hgh := mapSpace.π₀_mk_ofHom_whiskerLeft (Prod.sectR (SegalGamma.mk 1) _)
      M.category_fibrant hh
    have hψι := mapSpace.π₀_mk_ofHom_whiskerLeft (Prod.sectR (SegalGamma.mk 1) _) hX hc
    refine ⟨ψ₁, hk₁.bijective_mapπ₀.1 ?_, ?_⟩
    · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
        Category.assoc]
      refine ((mapSpace.π₀_mk_ofHom_comp_left ψ₁ hgι).symm.trans ?_).trans hψι
      exact mapSpace.π₀_mk_ofHom_comp_right hψ (Functor.whiskerLeft _ ι)
    · exact (mapSpace.π₀_mk_ofHom_comp_left ψ₁ hgh).symm.trans
        (mapSpace.π₀_mk_ofHom_comp_right hψ (Functor.whiskerLeft _ h))
  obtain ⟨c, hy⟩ := (hgw x).bijective_mapπ₀.2 (SSet.π₀.mk ((ψ.app x).app (op ⦋0⦌) w))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hy
  have push : ∀ {Z : SSet.{u}} (f : U.obj x ⟶ Z),
      SSet.π₀.mk (f.app _ ((g.app x).app (op ⦋0⦌) y)) =
        SSet.π₀.mk (f.app _ ((ψ.app x).app (op ⦋0⦌) w)) := fun f ↦ by
    simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ f) hy
  refine ⟨y, (hk x).bijective_mapπ₀.1 ?_, ?_⟩
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact ((mapSpace.isHomotopic_app_of_π₀_eq hX hg x).π₀_mk_eq y).symm.trans
      ((push (ι.app x)).trans ((mapSpace.isHomotopic_app_of_π₀_eq hX hc x).π₀_mk_eq w))
  · exact ((mapSpace.isHomotopic_app_of_π₀_eq M.category_fibrant hh x).π₀_mk_eq y).symm.trans
      (push (h.app x))

/-- A family of composite algebras over a diagram equivalent to a small one gives a functor out
of a completion of the small diagram whose cells are given by the family. -/
theorem exists_functor_of_family (hseg : ∀ m, ((S.moritaGamma n).level m).IsNUpleSegalSpace)
    {A B : GammaSpace.{0} n} {η : A ⟶ B} (hη : GammaSpace.IsCompletion η) {P : GammaSpace.{u} n}
    (π : P ⟶ A ⋙ SSet.uliftFunctor.{u, 0}) (hπ : IsLevelwiseWeakEquivalence π)
    (Φ : P ⟶ (S.moritaGamma n).truncate) :
    ∃ F : B ⋙ SSet.uliftFunctor.{u, 0} ⟶ M.category.truncate,
      (∃ ψ : Prod.sectR (SegalGamma.mk 1) _ ⋙ P.extend ⟶ Prod.sectR (SegalGamma.mk 1) _ ⋙ M.fold,
        SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _ M.fromFold)) =
            SSet.π₀.mk (mapSpace.ofHom
              (Functor.whiskerLeft _ (GammaSpace.intoAmbient Φ ≫ M.toUple))) ∧
          SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _ (M.toCompletion ≫ M.toCategory))) =
            SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft _ (GammaSpace.intoAmbient
              ((π ≫ Functor.whiskerRight η SSet.uliftFunctor.{u, 0}) ≫ F))))) ∧
      ∀ (v : MultiSimplex (n + 1))
        (p : (P.obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌),
        M.IsCellOf (((GammaSpace.intoAmbient F).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌)
            (((π ≫ Functor.whiskerRight η SSet.uliftFunctor.{u, 0}).app
              (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))).app (op ⦋0⦌) p))
          (((GammaSpace.intoAmbient Φ).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) p) := by
  have hA : ∀ (m : ℕ) (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
      IsWeakEquivalence ((P.level m).map (toZeroAbove i k).op) := fun m i k hk ↦ by
    have := (hη.level m).isNFold.isKan (op (zeroAbove i k))
    have := (hη.level m).isNFold.isKan (op k)
    have h := IsWeakEquivalence.ulift.{u} ((hη.level m).isNFold.essentiallyConstant i k hk)
    exact (IsWeakEquivalence.comp_iff_left (hπ _)).1
      ((congrArg IsWeakEquivalence (π.naturality _)).mpr ((hπ _).comp h))
  obtain ⟨G, hG⟩ := M.exists_lift_category hseg (W := P.extend)
    (fun i x ↦ GammaSpace.isWeakEquivalence_extend_map_toZeroAbove (hA x.obj.1.card) i
      x.obj.2.unop x.property)
    (GammaSpace.intoAmbient Φ ≫ M.toUple)
  obtain ⟨G, rfl⟩ := (GammaSpace.bijective_intoAmbient P M.category).2 G
  have hT : IsInjectivelyFibrant M.category.truncate :=
    GammaSpace.isInjectivelyFibrant_truncate M.category_fibrant
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise hπ hT).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom G))
  obtain ⟨φ', rfl⟩ := c.mk_surjective
  obtain ⟨φ, rfl⟩ := mapSpace.ofHom_surjective φ'
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  obtain ⟨F, hF⟩ := hη.exists_extension_ulift
    (GammaSpace.isCompleteNFoldSegalSpace_truncate_level
      M.isCompleteNFoldSegalSpace_category_level) hT φ
  obtain ⟨⟨ψ, hψ, hψ'⟩, hG⟩ := hG
  refine ⟨F, ⟨ψ, hψ, ?_⟩, fun v p ↦ ?_⟩
  · have hh := (mapSpace.π₀_mk_ofHom_comp_left π hF).trans hc
    refine hψ'.trans (mapSpace.π₀_mk_ofHom_whiskerLeft _ M.category_fibrant ?_).symm
    exact mapSpace.π₀_mk_ofHom_comp_right (mapSpace.π₀_mk_ofHom_whiskerLeft
      ((𝟭 SegalGamma).prod (MultiSimplex.firstIndices n).op) hT
        ((congrArg (fun f ↦ SSet.π₀.mk (mapSpace.ofHom f)) (Category.assoc π _ F)).trans hh))
          M.category.fromTruncate
  obtain ⟨y, hy, hy'⟩ := hG (SegalGamma.mk 1, op v) p
  refine ⟨y, hy, hy'.trans ?_⟩
  have hh := (mapSpace.π₀_mk_ofHom_comp_left π hF).trans hc
  exact (((mapSpace.isHomotopic_app_of_π₀_eq hT hh
    (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))).postcomp
      (M.category.map (Prod.mkHom (𝟙 _) (MultiSimplex.toSnocZero v).op))).π₀_mk_eq p).symm

end MoritaCategory

end Canon
