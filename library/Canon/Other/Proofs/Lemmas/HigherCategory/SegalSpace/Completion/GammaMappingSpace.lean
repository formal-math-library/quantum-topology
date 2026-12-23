import Canon.Other.Proofs.HigherCategory.SegalSpace.FunctorCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FunctorSpaces

/-!
# Mapping spaces out of completions of diagrams over Segal's category

Completion is functorial, so up to homotopy it has values in injectively fibrant diagrams with
complete levels and inverts the maps which are local at each level. Hence restriction along a
completion is a weak equivalence of mapping spaces into such diagrams, also after multiplying by
a diagram constant over Segal's category, in particular by a shape.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.GammaSpace

variable {n : ℕ} {A B C : GammaSpace.{u} n}

/-- A map of diagrams over Segal's category along whose levels the mapping spaces into complete
`n`-fold Segal spaces are invariant. -/
def IsLevelwiseLocal (f : A ⟶ B) : Prop :=
  ∀ (m : ℕ) (Z : MultiSimplicialSpace.{u} n), Z.IsCompleteNFoldSegalSpace →
    IsInjectivelyFibrant Z →
      IsWeakEquivalence (mapSpace.precomp ((Functor.curry.map f).app (SegalGamma.mk m)) Z)

/-- The maps of levels compose. -/
theorem curry_map_comp_app {A' : GammaSpace.{u} n} (f : A ⟶ B) (g : B ⟶ A') (m : SegalGamma) :
    (Functor.curry.map (f ≫ g)).app m =
      (Functor.curry.map f).app m ≫ (Functor.curry.map g).app m := by
  rw [Functor.map_comp, NatTrans.comp_app]

/-- Levelwise weak equivalences are levelwise local. -/
theorem isLevelwiseLocal_of_levelwise {f : A ⟶ B} (hf : IsLevelwiseWeakEquivalence f) :
    IsLevelwiseLocal f := fun m _ _ hZ ↦
  mapSpace.isWeakEquivalence_precomp_of_levelwise (fun k ↦ hf (SegalGamma.mk m, k)) hZ

/-- Levelwise local maps between injectively fibrant diagrams with complete levels are levelwise
weak equivalences. -/
theorem IsLevelwiseLocal.isLevelwiseWeakEquivalence {f : A ⟶ B} (hf : IsLevelwiseLocal f)
    (hA : IsInjectivelyFibrant A) (hA' : ∀ m, (A.level m).IsCompleteNFoldSegalSpace)
    (hB : IsInjectivelyFibrant B) (hB' : ∀ m, (B.level m).IsCompleteNFoldSegalSpace) :
    IsLevelwiseWeakEquivalence f := fun p ↦
  mapSpace.isLevelwiseWeakEquivalence_of_precomp ((Functor.curry.map f).app p.1)
    (hA.gammaLevel p.1) (hB.gammaLevel p.1)
    (hf p.1.card _ (hA' p.1.card) (hA.gammaLevel p.1))
    (hf p.1.card _ (hB' p.1.card) (hB.gammaLevel p.1)) p.2

variable (n) in
/-- There are a functor to injectively fibrant diagrams with complete levels and a natural
levelwise local map to it. -/
theorem exists_completeReplacement :
    ∃ (F : GammaSpace.{u} n ⥤ GammaSpace.{u} n) (θ : 𝟭 _ ⟶ F), ∀ A,
      IsInjectivelyFibrant (F.obj A) ∧ (∀ m, ((F.obj A).level m).IsCompleteNFoldSegalSpace) ∧
        IsLevelwiseLocal (θ.app A) := by
  obtain ⟨L, η, h⟩ := MultiSimplicialSpace.exists_completion_functor n
  let T : GammaSpace.{u} n ⥤ GammaSpace.{u} n :=
    Functor.curry ⋙ (Functor.whiskeringRight SegalGamma _ _).obj L ⋙ Functor.uncurry
  let θ₀ : 𝟭 _ ⟶ T :=
    { app := fun A ↦ (Functor.currying.counitIso.inv.app A :) ≫
        Functor.uncurry.map (Functor.whiskerLeft (Functor.curry.obj A) η)
      naturality := fun A B f ↦ by
        refine NatTrans.ext (funext fun p ↦ ?_)
        have := NatTrans.congr_app (η.naturality ((Functor.curry.map f).app p.1)) p.2
        exact ((congrArg (f.app p ≫ ·) (Category.id_comp _)).trans this).trans
          (congrArg (· ≫ _) (Category.id_comp _)).symm }
  let e : ∀ (A : GammaSpace.{u} n) (m : ℕ), L.obj (A.level m) ≅ (T.obj A).level m := fun A m ↦
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun u ↦ by
      change _ = 𝟙 _ ≫ (L.map (A.levels.map (𝟙 _))).app _ ≫ (L.obj _).map u
      simp [GammaSpace.level]
      exact Category.comp_id _)
  have hθ₀ : ∀ A m, (Functor.curry.map (θ₀.app A)).app (SegalGamma.mk m) =
      η.app (A.level m) ≫ (e A m).hom := fun A m ↦ by
    ext k : 2
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hT : ∀ A m, ((T.obj A).level m).IsCompleteNFoldSegalSpace := fun A m ↦
    MultiSimplicialSpace.isCompleteNFoldSegalSpace_of_completionCells fun S S' i hi u ↦ by
      obtain ⟨v, hv⟩ := (h (A.level m)).2 i hi (u ≫ (e A m).inv)
      exact ⟨v ≫ (e A m).hom, by rw [reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]⟩
  have hfib : ∀ A, IsInjectivelyFibrant (InjectiveReplacement.obj (T.obj A)) := fun A ↦
    InjectiveReplacement.isInjectivelyFibrant fun p ↦ (hT A p.1.card).isKan p.2
  have hu : ∀ A m, IsLevelwiseWeakEquivalence
      ((Functor.curry.map (InjectiveReplacement.unit (T.obj A))).app (SegalGamma.mk m)) :=
    fun A m k ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit (T.obj A) (SegalGamma.mk m, k)
  refine ⟨{
      obj := fun A ↦ InjectiveReplacement.obj (T.obj A)
      map := fun f ↦ InjectiveReplacement.map (T.map f)
      map_id := fun A ↦ ?_
      map_comp := fun f g ↦ ?_ },
    { app := fun A ↦ θ₀.app A ≫ InjectiveReplacement.unit (T.obj A)
      naturality := fun A B f ↦ ?_ }, fun A ↦ ⟨hfib A, fun m ↦ ?_, fun m Z hZ hZ' ↦ ?_⟩⟩
  · rw [T.map_id]
    exact NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      InjectiveReplacement.Family.ext' fun m σ a ↦ Category.comp_id _)
  · rw [T.map_comp]
    exact NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      InjectiveReplacement.Family.ext' fun m σ a ↦ (Category.assoc _ _ _).symm)
  · exact ((Category.assoc f (θ₀.app B) _).symm.trans
      (congrArg (· ≫ _) (θ₀.naturality f))).trans ((Category.assoc _ _ _).trans
        ((congrArg (θ₀.app A ≫ ·) (InjectiveReplacement.unit_map (T.map f)).symm).trans
          (Category.assoc _ _ _).symm))
  · exact (hT A m).of_levelwise (hu A m)
      ((hfib A).gammaLevel (SegalGamma.mk m)).kanComplex_obj
  · have hcomp : ∀ {X X' X'' : MultiSimplicialSpace.{u} n} (u : X ⟶ X') (v : X' ⟶ X''),
        IsWeakEquivalence (mapSpace.precomp u Z) → IsWeakEquivalence (mapSpace.precomp v Z) →
          IsWeakEquivalence (mapSpace.precomp (u ≫ v) Z) := fun u v hu hv ↦ by
      rw [mapSpace.precomp_comp]
      exact hv.comp hu
    rw [curry_map_comp_app, hθ₀]
    exact hcomp _ _
      (hcomp _ _ (.of_rlp (mapSpace.rlp_precomp_of_llp_rlp
        (fun _ _ _ hi ↦ MultiSimplicialSpace.rlp_precomp_completionCells hZ hZ' hi) (h _).1))
        (mapSpace.isWeakEquivalence_precomp_of_levelwise
          (fun k ↦ IsWeakEquivalence.of_isIso ((e A m).hom.app k)) hZ'))
      (mapSpace.isWeakEquivalence_precomp_of_levelwise (hu A m) hZ')

/-- Restriction along a levelwise local map is bijective on components of mapping spaces into an
injectively fibrant diagram with complete levels. -/
theorem bijective_mapπ₀_precomp {f : A ⟶ B} (hf : IsLevelwiseLocal f)
    (hC : ∀ m, (C.level m).IsCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.precomp f C)) := by
  obtain ⟨F, θ, h⟩ := exists_completeReplacement n
  have inverse : ∀ {S T : GammaSpace.{u} n} {g : S ⟶ T}, IsLevelwiseWeakEquivalence g →
      IsInjectivelyFibrant S → IsInjectivelyFibrant T → ∃ g' : T ⟶ S,
        SSet.π₀.mk (mapSpace.ofHom (g ≫ g')) = SSet.π₀.mk (mapSpace.ofHom (𝟙 S)) ∧
        SSet.π₀.mk (mapSpace.ofHom (g' ≫ g)) = SSet.π₀.mk (mapSpace.ofHom (𝟙 T)) :=
    fun hg hS hT ↦ mapSpace.exists_inverse_of_precomp _ hS
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hg hS)
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hg hT)
  have hF : ∀ {S T : GammaSpace.{u} n} (g : S ⟶ T), IsLevelwiseLocal g →
      IsLevelwiseWeakEquivalence (F.map g) := fun {S T} g hg ↦ by
    refine IsLevelwiseLocal.isLevelwiseWeakEquivalence (fun m Z hZ hZ' ↦ ?_)
      (h S).1 (h S).2.1 (h T).1 (h T).2.1
    refine (IsWeakEquivalence.comp_iff_left ((h S).2.2 m Z hZ hZ')).1 ?_
    have nat : θ.app S ≫ F.map g = g ≫ θ.app T := (θ.naturality g).symm
    rw [← mapSpace.precomp_comp, ← curry_map_comp_app, nat, curry_map_comp_app,
      mapSpace.precomp_comp]
    exact ((h T).2.2 m Z hZ hZ').comp (hg m Z hZ hZ')
  have homotopic : ∀ {u v : A ⟶ C}, SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v) →
      SSet.π₀.mk (mapSpace.ofHom (F.map u)) = SSet.π₀.mk (mapSpace.ofHom (F.map v)) := by
    intro u v huv
    obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hC' huv
    let i₀ : A ⟶ A ⋙ tensorRight (Δ[1] : SSet.{u}) := { app := fun j ↦ SSet.ι₀ }
    let i₁ : A ⟶ A ⋙ tensorRight (Δ[1] : SSet.{u}) := { app := fun j ↦ SSet.ι₁ }
    let pr : A ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ A :=
      { app := fun j ↦ CartesianMonoidalCategory.fst _ _ }
    have hpr : IsLevelwiseWeakEquivalence pr := fun j ↦
      (IsWeakEquivalence.comp_iff_right (isWeakEquivalence_ι (A.obj j)).1).1 (by
        rw [show SSet.ι₀ ≫ pr.app j = 𝟙 _ from SSet.ι₀_fst _]
        exact IsWeakEquivalence.id _)
    obtain ⟨s, hs, -⟩ := inverse (hF pr (isLevelwiseLocal_of_levelwise hpr)) (h _).1 (h A).1
    have key : ∀ i : A ⟶ A ⋙ tensorRight (Δ[1] : SSet.{u}), i ≫ pr = 𝟙 A →
        SSet.π₀.mk (mapSpace.ofHom (F.map i)) = SSet.π₀.mk (mapSpace.ofHom s) := fun i hi ↦ by
      have := mapSpace.π₀_mk_ofHom_comp_left (F.map i) hs
      rw [Category.comp_id, ← Category.assoc, ← F.map_comp, hi, F.map_id, Category.id_comp] at this
      exact this.symm
    have ei : SSet.π₀.mk (mapSpace.ofHom (F.map i₀)) = SSet.π₀.mk (mapSpace.ofHom (F.map i₁)) :=
      (key i₀ (NatTrans.ext (funext fun j ↦ SSet.ι₀_fst _))).trans
        (key i₁ (NatTrans.ext (funext fun j ↦ SSet.ι₁_fst _))).symm
    rw [show u = i₀ ≫ H from NatTrans.ext (funext fun j ↦ (h₀ j).symm),
      show v = i₁ ≫ H from NatTrans.ext (funext fun j ↦ (h₁ j).symm), F.map_comp, F.map_comp]
    exact mapSpace.π₀_mk_ofHom_comp_right ei _
  obtain ⟨k, hk, hk'⟩ := inverse (hF f hf) (h A).1 (h B).1
  obtain ⟨s, hs, -⟩ := inverse
    ((h C).2.2.isLevelwiseWeakEquivalence hC' hC (h C).1 (h C).2.1) hC' (h C).1
  have retract : ∀ {S : GammaSpace.{u} n} (g : S ⟶ C),
      SSet.π₀.mk (mapSpace.ofHom (θ.app S ≫ F.map g ≫ s)) = SSet.π₀.mk (mapSpace.ofHom g) :=
    fun {S} g ↦ by
      have e : g ≫ θ.app C = θ.app S ≫ F.map g := θ.naturality g
      rw [← Category.assoc, ← e, Category.assoc]
      exact (mapSpace.π₀_mk_ofHom_comp_left g hs).trans
        (congrArg (fun t ↦ SSet.π₀.mk (mapSpace.ofHom t)) (Category.comp_id g))
  refine ⟨fun c c' hcc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := c.mk_surjective
    obtain ⟨φ', rfl⟩ := c'.mk_surjective
    obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
    obtain ⟨g', rfl⟩ := mapSpace.ofHom_surjective φ'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hcc
    have expand : ∀ u : B ⟶ C, SSet.π₀.mk (mapSpace.ofHom u) =
        SSet.π₀.mk (mapSpace.ofHom (θ.app B ≫ k ≫ F.map (f ≫ u) ≫ s)) := fun u ↦ by
      have := mapSpace.π₀_mk_ofHom_comp_left (θ.app B)
        (mapSpace.π₀_mk_ofHom_comp_right hk' (F.map u ≫ s))
      rw [Category.id_comp, Category.assoc] at this
      rw [F.map_comp, Category.assoc, this, retract]
    rw [expand g, expand g']
    exact mapSpace.π₀_mk_ofHom_comp_left _ (mapSpace.π₀_mk_ofHom_comp_left _
      (mapSpace.π₀_mk_ofHom_comp_right (homotopic hcc) s))
  · obtain ⟨φ, rfl⟩ := c.mk_surjective
    obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
    refine ⟨SSet.π₀.mk (mapSpace.ofHom (θ.app B ≫ k ≫ F.map g ≫ s)), ?_⟩
    rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom]
    have e : f ≫ θ.app B = θ.app A ≫ F.map f := θ.naturality f
    rw [← Category.assoc, e, Category.assoc]
    have := mapSpace.π₀_mk_ofHom_comp_left (θ.app A)
      (mapSpace.π₀_mk_ofHom_comp_right hk (F.map g ≫ s))
    rw [Category.id_comp, Category.assoc] at this
    rw [this, retract]

end Canon.GammaSpace

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{u} n}

/-- Tensors of stably local maps with simplicial sets are stably local. -/
theorem IsStablyLocal.whiskerRight_tensorRight {g : X ⟶ Y} (hg : IsStablyLocal g)
    (K : SSet.{u}) : IsStablyLocal (Functor.whiskerRight g (tensorRight K)) := by
  let Q : MultiSimplicialSpace.{u} n := (Functor.const _).obj K
  let e : ∀ W : MultiSimplicialSpace.{u} n, W ⋙ tensorRight K ≅ W ⊗ Q := fun W ↦
    NatIso.ofComponents (fun j ↦ Iso.refl _) fun a ↦
      (Category.comp_id _).trans ((tensorHom_id _ _).symm.trans (Category.id_comp _).symm)
  have he : Functor.whiskerRight g (tensorRight K) = (e X).hom ≫ g ▷ Q ≫ (e Y).inv :=
    NatTrans.ext (funext fun j ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [he]
  exact (isStablyLocal_of_iso (e X)).comp
    ((hg.whiskerRight Q).comp (isStablyLocal_of_iso (e Y).symm))

end Canon.MultiSimplicialSpace

namespace Canon.GammaSpace

variable {n : ℕ} {A B C : GammaSpace.{u} n}

/-- Restriction along a map which is stably local at each level is a weak equivalence of mapping
spaces into an injectively fibrant diagram with complete levels. -/
theorem isWeakEquivalence_precomp_of_isStablyLocal {f : A ⟶ B}
    (hf : ∀ m, MultiSimplicialSpace.IsStablyLocal
      ((Functor.curry.map f).app (SegalGamma.mk m)))
    (hC : ∀ m, (C.level m).IsCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C) :
    IsWeakEquivalence (mapSpace.precomp f C) :=
  mapSpace.isWeakEquivalence_precomp_of_bijective hC' f fun K ↦
    bijective_mapπ₀_precomp (fun m _ hZ hZ' ↦
      ((hf m).whiskerRight_tensorRight K).isWeakEquivalence_precomp hZ hZ') hC hC'

variable {A₀ B₀ C₀ : GammaSpace.{0} n} {η : A₀ ⟶ B₀}

/-- Restriction along the product of a completion with a constant diagram is a weak equivalence of
mapping spaces. -/
theorem IsCompletion.isWeakEquivalence_precomp_whiskerRight (hη : IsCompletion η)
    (hC : C₀.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C₀)
    (Q : MultiSimplicialSpace.{0} n) :
    IsWeakEquivalence (mapSpace.precomp (η ▷ constantLevels Q) C₀) :=
  isWeakEquivalence_precomp_of_isStablyLocal
    (fun m ↦ (hη.level m).isStablyLocal.whiskerRight Q) hC.isComplete hC'

/-- Restriction along the product of a completion with a shape is a weak equivalence of mapping
spaces. -/
theorem IsCompletion.isWeakEquivalence_precomp_shape (hη : IsCompletion η)
    (hC : C₀.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C₀)
    (k : MultiSimplex n) : IsWeakEquivalence (mapSpace.precomp (η ▷ shape k) C₀) :=
  hη.isWeakEquivalence_precomp_whiskerRight hC hC'
    (yoneda.obj k ⋙ Functor.const SimplexCategoryᵒᵖ)

end Canon.GammaSpace
