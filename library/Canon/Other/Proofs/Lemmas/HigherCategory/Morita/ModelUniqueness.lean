import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.GammaMappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Gamma

/-!
# Models of the Morita category are unique up to equivalence

When the spaces of composite algebras are uple Segal spaces, two models of the Morita category are
joined by a levelwise weak equivalence that takes the cell of a family to the cell of that family.

## Main results

* `Canon.MoritaCategory.exists_equivalence`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplicialSpace

namespace MoritaCategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (M : MoritaCategory S n)

/-- The levels of the category are complete. -/
theorem isCompleteNFoldSegalSpace_category_level (m : ℕ) :
    (M.category.level m).IsCompleteNFoldSegalSpace :=
  (M.toCompletion_universal.level m).isComplete.of_levelwise
    (F := Functor.whiskerLeft (Prod.sectR (SegalGamma.mk m) _) M.toCategory)
    (fun _ ↦ M.toCategory_equivalence _) fun _ ↦ M.category_fibrant.kanComplex_obj _

/-- The fold spaces of a model are equivalent to any underlying fold Segal spaces of an injectively
fibrant diagram equivalent to its uple spaces, compatibly up to homotopy. -/
theorem exists_fold_comparison {X U : GammaSpace.{u} (n + 1)} (k : M.uple ⟶ X)
    (hk : IsLevelwiseWeakEquivalence k) (hX : IsInjectivelyFibrant X) (hU : IsInjectivelyFibrant U)
    {ι : U ⟶ X} (hι : GammaSpace.IsUnderlyingNFold ι)
    (huniv : Function.Bijective (SSet.mapπ₀ (mapSpace.postcomp M.fold ι))) :
    ∃ g : M.fold ⟶ U, IsLevelwiseWeakEquivalence g ∧
      SSet.π₀.mk (mapSpace.ofHom (g ≫ ι)) = SSet.π₀.mk (mapSpace.ofHom (M.fromFold ≫ k)) := by
  have hu := M.fromFold_universal
  obtain ⟨c, hg⟩ := huniv.2 (SSet.π₀.mk (mapSpace.ofHom (M.fromFold ≫ k)))
  obtain ⟨g', rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective g'
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hg
  refine ⟨g, ?_, hg⟩
  rintro ⟨a, v⟩
  let R := (Functor.whiskeringLeft _ _ SSet.{u}).obj (Prod.sectR a (MultiSimplex (n + 1))ᵒᵖ)
  have hloc : ∀ V : MultiSimplicialSpace.{u} (n + 1), V.IsNFoldSegalSpace →
      IsWeakEquivalence (mapSpace.postcomp V (R.map g)) := fun V hV ↦ by
    obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hX hg
    have hh : IsHomotopic (mapSpace.postcomp V (R.map (g ≫ ι)))
        (mapSpace.postcomp V (R.map (M.fromFold ≫ k))) :=
      mapSpace.isHomotopic_postcomp (R.map H) (fun j ↦ h₀ _) fun j ↦ h₁ _
    have hf : IsWeakEquivalence (mapSpace.postcomp V (R.map (M.fromFold ≫ k))) := by
      rw [R.map_comp, mapSpace.postcomp_comp]
      exact ((hu.level a.card).universal V hV).comp (mapSpace.isWeakEquivalence_postcomp_of_levelwise
        (g := R.map k) (fun v ↦ hk _) (hu.level a.card).fibrant_target (hX.sectR a) V)
    have := hf.congr_isHomotopic hh.symm
    rw [R.map_comp, mapSpace.postcomp_comp] at this
    exact (IsWeakEquivalence.comp_iff_left ((hι.level a.card).universal V hV)).1 this
  exact mapSpace.isLevelwiseWeakEquivalence_of_postcomp (R.map g) (hu.level a.card).fibrant_source
    (hU.sectR a) (hloc _ (hu.level a.card).isNFold) (hloc _ (hι.level a.card).isNFold) v

/-- The map from the fold spaces to the category is local at each level. -/
theorem isLevelwiseLocal_toCompletion_toCategory :
    GammaSpace.IsLevelwiseLocal (M.toCompletion ≫ M.toCategory) := fun m Z hZ hZ' ↦ by
  rw [GammaSpace.curry_map_comp_app, mapSpace.precomp_comp]
  exact (GammaSpace.isLevelwiseLocal_of_levelwise M.toCategory_equivalence m Z hZ hZ').comp
    ((M.toCompletion_universal.level m).universal Z hZ hZ')

/-- A diagram equivalent to the fold spaces of a model maps to its category compatibly, up to
homotopy. -/
theorem exists_toCategory {U : GammaSpace.{u} (n + 1)} {g : M.fold ⟶ U}
    (hg : IsLevelwiseWeakEquivalence g) :
    ∃ h : U ⟶ M.category, SSet.π₀.mk (mapSpace.ofHom (g ≫ h)) =
      SSet.π₀.mk (mapSpace.ofHom (M.toCompletion ≫ M.toCategory)) := by
  obtain ⟨c, hh⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise hg
    M.category_fibrant).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom (M.toCompletion ≫ M.toCategory)))
  obtain ⟨h', rfl⟩ := c.mk_surjective
  obtain ⟨h, rfl⟩ := mapSpace.ofHom_surjective h'
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hh
  exact ⟨h, hh⟩

/-- A map out of the fold spaces into an injectively fibrant diagram with complete levels extends
to the category, uniquely up to homotopy. -/
theorem bijective_mapπ₀_precomp_category (M' : MoritaCategory S n) :
    Function.Bijective
      (SSet.mapπ₀ (mapSpace.precomp (M.toCompletion ≫ M.toCategory) M'.category)) :=
  GammaSpace.bijective_mapπ₀_precomp M.isLevelwiseLocal_toCompletion_toCategory
    M'.isCompleteNFoldSegalSpace_category_level M'.category_fibrant

/-- Two models of the Morita category are equivalent, the equivalence taking the cells given by a
family of composite algebras to cells given by the same family, when the composite algebras form
uple Segal spaces. -/
theorem exists_equivalence (hseg : ∀ m, ((S.moritaGamma n).level m).IsNUpleSegalSpace)
    (M' : MoritaCategory S n) :
    ∃ e : M.category ⟶ M'.category, IsLevelwiseWeakEquivalence e ∧
      ∀ (v : MultiSimplex (n + 1)) (a : (M.category.obj (SegalGamma.mk 1, op v)) _⦋0⦌)
        (x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌),
        M.IsCellOf a x → M'.IsCellOf ((e.app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) a) x := by
  have hY' : ∀ x, SSet.KanComplex (M'.uple.obj x) := fun x ↦
    (M'.fromFold_universal.level x.1.card).fibrant_target.kanComplex_obj x.2
  obtain ⟨X, k', -, hX, hk'⟩ := InjectiveReplacement.exists_replacement hY'
  have hS : ∀ a, IsNUpleSegalSpace (Prod.sectR a _ ⋙ X) := fun a ↦
    (hseg a.card).of_levelwise
      (F := Functor.whiskerLeft (Prod.sectR a _) (M'.toUple ≫ k'))
      (fun v ↦ (M'.toUple_equivalence _).comp (hk' _)) fun v ↦ hX.kanComplex_obj _
  obtain ⟨U, ι, hU, hι, -, -, huniv⟩ := vertexProducts.exists_underlying hX hS
  have hι' : GammaSpace.IsUnderlyingNFold ι :=
    ⟨fun a ↦ hS (SegalGamma.mk a), fun a ↦ hι (SegalGamma.mk a)⟩
  have hfold : ∀ N : MoritaCategory S n,
      Function.Bijective (SSet.mapπ₀ (mapSpace.postcomp N.fold ι)) := fun N ↦
    (huniv N.fold fun i x ↦ (N.fromFold_universal.level x.obj.1.card).isNFold.essentiallyConstant i
      x.obj.2.unop x.property).bijective_mapπ₀
  obtain ⟨c, hφ⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise M.toUple_equivalence
    hX).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (M'.toUple ≫ k')))
  obtain ⟨φ', rfl⟩ := c.mk_surjective
  obtain ⟨φ, rfl⟩ := mapSpace.ofHom_surjective φ'
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hφ
  have hφw : IsLevelwiseWeakEquivalence φ := fun x ↦
    (IsWeakEquivalence.comp_iff_right (M.toUple_equivalence x)).1
      (((M'.toUple_equivalence x).comp (hk' x)).congr_isHomotopic
        (mapSpace.isHomotopic_app_of_π₀_eq hX hφ x).symm)
  obtain ⟨g, hgw, hg⟩ := M.exists_fold_comparison φ hφw hX hU hι' (hfold M)
  obtain ⟨g', hgw', hg'⟩ := M'.exists_fold_comparison k' hk' hX hU hι' (hfold M')
  obtain ⟨h, hh⟩ := M.exists_toCategory hgw
  obtain ⟨h', hh'⟩ := M'.exists_toCategory hgw'
  have extend : ∀ (N N' : MoritaCategory S n) (f : N.fold ⟶ N'.category),
      ∃ e : N.category ⟶ N'.category,
        SSet.π₀.mk (mapSpace.ofHom ((N.toCompletion ≫ N.toCategory) ≫ e)) =
          SSet.π₀.mk (mapSpace.ofHom f) := fun N N' f ↦ by
    obtain ⟨c, he⟩ := (N.bijective_mapπ₀_precomp_category N').2 (SSet.π₀.mk (mapSpace.ofHom f))
    obtain ⟨e', rfl⟩ := c.mk_surjective
    obtain ⟨e, rfl⟩ := mapSpace.ofHom_surjective e'
    rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at he
    exact ⟨e, he⟩
  -- two maps each extending the comparison of the other model are inverse up to homotopy
  have inverse : ∀ (N N' : MoritaCategory S n) (g : N.fold ⟶ U) (g' : N'.fold ⟶ U)
      (h : U ⟶ N.category) (h' : U ⟶ N'.category) (e : N.category ⟶ N'.category)
      (e' : N'.category ⟶ N.category), IsLevelwiseWeakEquivalence g' →
      SSet.π₀.mk (mapSpace.ofHom (g ≫ h)) =
        SSet.π₀.mk (mapSpace.ofHom (N.toCompletion ≫ N.toCategory)) →
      SSet.π₀.mk (mapSpace.ofHom (g' ≫ h')) =
        SSet.π₀.mk (mapSpace.ofHom (N'.toCompletion ≫ N'.toCategory)) →
      SSet.π₀.mk (mapSpace.ofHom ((N.toCompletion ≫ N.toCategory) ≫ e)) =
        SSet.π₀.mk (mapSpace.ofHom (g ≫ h')) →
      SSet.π₀.mk (mapSpace.ofHom ((N'.toCompletion ≫ N'.toCategory) ≫ e')) =
        SSet.π₀.mk (mapSpace.ofHom (g' ≫ h)) →
      SSet.π₀.mk (mapSpace.ofHom (e ≫ e')) = SSet.π₀.mk (mapSpace.ofHom (𝟙 N.category)) := by
    intro N N' g g' h h' e e' hgw' hh hh' he he'
    have hk : SSet.π₀.mk (mapSpace.ofHom (h' ≫ e')) = SSet.π₀.mk (mapSpace.ofHom h) := by
      refine (mapSpace.isWeakEquivalence_precomp_of_levelwise hgw'
        N.category_fibrant).bijective_mapπ₀.1 ?_
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
        ← Category.assoc]
      exact (mapSpace.π₀_mk_ofHom_comp_right hh' e').trans he'
    refine (N.bijective_mapπ₀_precomp_category N).1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
      Category.comp_id, ← Category.assoc]
    refine (mapSpace.π₀_mk_ofHom_comp_right he e').trans ?_
    rw [Category.assoc]
    exact (mapSpace.π₀_mk_ofHom_comp_left g hk).trans hh
  obtain ⟨e, he⟩ := extend M M' (g ≫ h')
  obtain ⟨e', he'⟩ := extend M' M (g' ≫ h)
  have h₁ := inverse M M' g g' h h' e e' hgw' hh hh' he he'
  have h₂ := inverse M' M g' g h' h e' e hgw hh' hh he' he
  refine ⟨e, fun x ↦ IsWeakEquivalence.of_isHomotopic
    (mapSpace.isHomotopic_app_of_π₀_eq M.category_fibrant h₁ x)
    (mapSpace.isHomotopic_app_of_π₀_eq M'.category_fibrant h₂ x), ?_⟩
  rintro v a x ⟨y, hy, hya⟩
  let i : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ := (SegalGamma.mk 1, op v)
  obtain ⟨c, hy'⟩ := (hgw' i).bijective_mapπ₀.2 (SSet.π₀.mk ((g.app i).app (op ⦋0⦌) y))
  obtain ⟨y', rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hy'
  have push : ∀ {Z Z' : SSet.{u}} (f : Z ⟶ Z') {z z' : Z _⦋0⦌},
      SSet.π₀.mk z = SSet.π₀.mk z' → SSet.π₀.mk (f.app _ z) = SSet.π₀.mk (f.app _ z') :=
    fun {_ _} f {_ _} hz ↦ by simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ f) hz
  refine ⟨y', (hk' i).bijective_mapπ₀.1 ?_, ?_⟩
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact ((mapSpace.isHomotopic_app_of_π₀_eq hX hg' i).π₀_mk_eq y').symm.trans
      ((push (ι.app i) hy').trans (((mapSpace.isHomotopic_app_of_π₀_eq hX hg i).π₀_mk_eq y).trans
        ((push (φ.app i) hy).trans
          ((mapSpace.isHomotopic_app_of_π₀_eq hX hφ i).π₀_mk_eq x))))
  · exact ((mapSpace.isHomotopic_app_of_π₀_eq M'.category_fibrant hh' i).π₀_mk_eq y').symm.trans
      ((push (h'.app i) hy').trans
        (((mapSpace.isHomotopic_app_of_π₀_eq M'.category_fibrant he i).π₀_mk_eq y).symm.trans
          (push (e.app i) hya)))

end MoritaCategory

end Canon
