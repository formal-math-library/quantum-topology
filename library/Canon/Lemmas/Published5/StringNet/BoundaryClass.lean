import Canon.Lemmas.Published5.StringNet.CirclesAction
import Canon.Published5.StringNet.BoundarySpace

/-!
# Classes of string nets with an object on the boundary

## Main results

* `Published5.StringNet.BoundarySpace.lift`: linear maps on the string-net space.
* `Published5.StringNet.BoundarySpace.pair`: the class of a pair is linear in both.
* `Published5.StringNet.BoundarySpace.map`: the space is functorial in the object.
* `Published5.StringNet.BoundarySpace.valueEquiv`: for a boundary value as object it is the
  string-net space with this boundary value.
* `Published5.StringNet.BoundarySpace.rangeEquiv`: for the image of an idempotent it is the image of
  its action.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents
open BordismPresentation.StringNet
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type}

/-- The morphisms between boundary values as morphisms of the completion. -/
noncomputable def embedEquiv (V W : A → CircleValue C) :
    (CirclesCat.obj k V ⟶ CirclesCat.obj k W) ≃ₗ[k]
      ((circlesEmbedding k C A).obj (CirclesCat.obj k V) ⟶
        (circlesEmbedding k C A).obj (CirclesCat.obj k W)) :=
  LinearEquiv.ofBijective
    ({ toFun f := (circlesEmbedding k C A).map f
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : _ →ₗ[k] _)
    ((Functor.FullyFaithful.ofFullyFaithful (circlesEmbedding k C A)).map_bijective _ _)

theorem embedEquiv_symm_comp {U V W : A → CircleValue C}
    (f : CirclesCat.obj k U ⟶ CirclesCat.obj k V)
    (g : (circlesEmbedding k C A).obj (CirclesCat.obj k V) ⟶
      (circlesEmbedding k C A).obj (CirclesCat.obj k W)) :
    (embedEquiv k U W).symm ((circlesEmbedding k C A).map f ≫ g) =
      f ≫ (embedEquiv k V W).symm g := by
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ ((circlesEmbedding k C A).map_comp _ _).symm)
  exact congrArg _ ((embedEquiv k V W).apply_symm_apply g).symm

theorem embedEquiv_symm_id (W : A → CircleValue C) :
    (embedEquiv k W W).symm (𝟙 _) = 𝟙 (CirclesCat.obj k W) :=
  (LinearEquiv.symm_apply_eq _).2 ((circlesEmbedding k C A).map_id _).symm

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Fintype A]
  {c : Collars σ A} {Y Y' : Karoubi (Mat_ (CirclesCat k C A))}

namespace BoundarySpace

/-- Linear maps on a string-net space are equal if they are equal on the classes of pairs. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module k N] {f g : BoundarySpace k c Y →ₗ[k] N}
    (h : ∀ Γ, f (mk k Γ) = g (mk k Γ)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun Γ => LinearMap.ext_ring (h Γ))

section Lift

variable {N : Type*} [AddCommGroup N] [Module k N]
  (L : ∀ V : A → CircleValue C, BoundaryHom k Y V →ₗ[k]
    SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] N)
  (hL : ∀ (V W : A → CircleValue C) (φ : BoundaryHom k Y W) (F : ∀ a, AnnulusGraph (V a) (W a))
    (Γ : GraphWithLegs σ c.interior (c.value V)),
    L V ((circlesEmbedding k C A).map (CirclesCat.homMk k F) ≫ φ) (SpaceWithLegs.mk k Γ) =
      L W φ (SpaceWithLegs.mk k (collarInsertion Γ F)))

include hL in
theorem linearCombination_eq_zero {d : BoundaryGraph k c Y →₀ k}
    (h : IsDiscRelation k d ∨ IsCollarRelation k d ∨ IsSumRelation k d) :
    Finsupp.linearCombination k (fun Γ => L Γ.1 Γ.2.1 (SpaceWithLegs.mk k Γ.2.2)) d = 0 := by
  rcases h with ⟨V, φ, e, he, rfl⟩ | ⟨V, W, φ, f, Γ, rfl⟩ | ⟨V, φ, ψ, Γ, rfl⟩
  · have key : Finsupp.linearCombination k (fun Γ => L V φ (SpaceWithLegs.mk k Γ)) =
        L V φ ∘ₗ (nullWithLegs k σ c.interior (c.value V)).mkQ :=
      Finsupp.lhom_ext' fun Γ => LinearMap.ext_ring (by simp [SpaceWithLegs.mk])
    rw [Finsupp.linearCombination_mapDomain]
    refine (LinearMap.congr_fun key e).trans ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 he, map_zero]
  · have key : LinearMap.applyₗ (SpaceWithLegs.mk k Γ) ∘ₗ L V ∘ₗ Linear.rightComp k _ φ ∘ₗ
        (embedEquiv k V W).toLinearMap ∘ₗ Finsupp.linearCombination k (CirclesCat.homMk k) =
        Finsupp.linearCombination k fun F => L W φ (SpaceWithLegs.mk k (collarInsertion Γ F)) :=
      Finsupp.lhom_ext' fun F => LinearMap.ext_ring (by
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          one_smul]
        exact hL V W φ F Γ)
    rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_mapDomain,
      sub_eq_zero]
    exact LinearMap.congr_fun key f
  · simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    rw [map_add, LinearMap.add_apply]
    abel

/-- **Linear maps on a string-net space** come from maps that are linear in the morphism and in the
graph and let the graphs on annuli pass to the morphism. -/
noncomputable def lift : BoundarySpace k c Y →ₗ[k] N :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun Γ => L Γ.1 Γ.2.1 (SpaceWithLegs.mk k Γ.2.2))
    (Submodule.span_le.2 fun _ h => linearCombination_eq_zero k L hL h)

theorem lift_mk (Γ : BoundaryGraph k c Y) :
    lift k L hL (mk k Γ) = L Γ.1 Γ.2.1 (SpaceWithLegs.mk k Γ.2.2) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

end Lift

theorem mk_add {V : A → CircleValue C} (φ ψ : BoundaryHom k Y V)
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    mk k ⟨V, φ + ψ, Γ⟩ = mk k ⟨V, φ, Γ⟩ + mk k ⟨V, ψ, Γ⟩ := by
  have h := (Submodule.Quotient.mk_eq_zero (Submodule.span k {d : BoundaryGraph k c Y →₀ k |
    IsDiscRelation k d ∨ IsCollarRelation k d ∨ IsSumRelation k d})).2
      (Submodule.subset_span (.inr (.inr ⟨V, φ, ψ, Γ, rfl⟩)))
  rwa [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, sub_sub, sub_eq_zero] at h

/-- Combinations of graphs on annuli pass from the graph to the morphism. -/
theorem mk_collar {V W : A → CircleValue C} (φ : BoundaryHom k Y W)
    (f : (∀ a, AnnulusGraph (V a) (W a)) →₀ k) (Γ : GraphWithLegs σ c.interior (c.value V)) :
    mk k ⟨V, (circlesEmbedding k C A).map (Finsupp.linearCombination k (CirclesCat.homMk k) f) ≫ φ,
      Γ⟩ = Finsupp.linearCombination k (fun F => mk k ⟨W, φ, collarInsertion Γ F⟩) f := by
  have h := (Submodule.Quotient.mk_eq_zero (Submodule.span k {d : BoundaryGraph k c Y →₀ k |
    IsDiscRelation k d ∨ IsCollarRelation k d ∨ IsSumRelation k d})).2
      (Submodule.subset_span (.inr (.inl ⟨V, W, φ, f, Γ, rfl⟩)))
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h
  have key : Submodule.mkQ _ ∘ₗ Finsupp.lmapDomain k k (fun F => ⟨W, φ, collarInsertion Γ F⟩) =
      Finsupp.linearCombination k fun F => mk k (c := c) ⟨W, φ, collarInsertion Γ F⟩ :=
    Finsupp.lhom_ext' fun F => LinearMap.ext_ring (by simp [mk])
  exact h.trans (LinearMap.congr_fun key f)

/-- Graphs on annuli pass from the graph to the morphism. -/
theorem mk_homMk {V W : A → CircleValue C} (φ : BoundaryHom k Y W)
    (F : ∀ a, AnnulusGraph (V a) (W a)) (Γ : GraphWithLegs σ c.interior (c.value V)) :
    mk k ⟨V, (circlesEmbedding k C A).map (CirclesCat.homMk k F) ≫ φ, Γ⟩ =
      mk k ⟨W, φ, collarInsertion Γ F⟩ := by
  simpa using mk_collar k φ (.single F 1) Γ

/-- String nets with a given morphism on the boundary. -/
noncomputable def pairMap {V : A → CircleValue C} (φ : BoundaryHom k Y V) :
    SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] BoundarySpace k c Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k fun Γ => ⟨V, φ, Γ⟩) fun _ hd =>
    Submodule.subset_span (.inl ⟨V, φ, _, hd, rfl⟩)

theorem pairMap_mk {V : A → CircleValue C} (φ : BoundaryHom k Y V)
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    pairMap k φ (SpaceWithLegs.mk k Γ) = mk k ⟨V, φ, Γ⟩ := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem mk_smul {V : A → CircleValue C} (r : k) (φ : BoundaryHom k Y V)
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    mk k ⟨V, r • φ, Γ⟩ = r • mk k ⟨V, φ, Γ⟩ := by
  have h := mk_collar k φ (.single (fun a => identityGraph (V a)) r) Γ
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, ← pairMap_mk,
    ← pairMap_mk, c.mk_insertion_identity Γ (isUnitCentral_of_isFusion k C), pairMap_mk,
    pairMap_mk] at h
  have h' : (circlesEmbedding k C A).map (r • 𝟙 (CirclesCat.obj k V)) ≫ φ = r • φ := by
    refine (congrArg (· ≫ φ) ((embedEquiv k V V).map_smul r _)).trans ?_
    refine (Linear.smul_comp _ _ _ r _ φ).trans (congrArg (r • ·) ?_)
    exact (congrArg (· ≫ φ) ((circlesEmbedding k C A).map_id _)).trans (Category.id_comp φ)
  exact (congrArg (fun ψ => mk k ⟨V, ψ, Γ⟩) h'.symm).trans h

/-- **The class of a pair** is linear in the morphism and in the graph. -/
noncomputable def pair (V : A → CircleValue C) : BoundaryHom k Y V →ₗ[k]
    SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] BoundarySpace k c Y where
  toFun φ := pairMap k φ
  map_add' φ ψ := SpaceWithLegs.hom_ext fun Γ => by
    rw [LinearMap.add_apply, pairMap_mk, pairMap_mk, pairMap_mk, mk_add]
  map_smul' r φ := SpaceWithLegs.hom_ext fun Γ => by
    rw [LinearMap.smul_apply, pairMap_mk, pairMap_mk, mk_smul, RingHom.id_apply]

theorem pair_mk {V : A → CircleValue C} (φ : BoundaryHom k Y V)
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    pair k V φ (SpaceWithLegs.mk k Γ) = mk k ⟨V, φ, Γ⟩ :=
  pairMap_mk k φ Γ

/-- **The string-net space is functorial in the object.** -/
noncomputable def map (g : Y ⟶ Y') : BoundarySpace k c Y →ₗ[k] BoundarySpace k c Y' :=
  lift k (fun V => pair k V ∘ₗ Linear.rightComp k _ g) fun V W φ F Γ => by
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]
    rw [pair_mk, pair_mk, ← mk_homMk]

theorem map_mk (g : Y ⟶ Y') (V : A → CircleValue C) (φ : BoundaryHom k Y V)
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    map k g (mk k ⟨V, φ, Γ⟩) = mk k ⟨V, φ ≫ g, Γ⟩ :=
  (lift_mk ..).trans (pair_mk k _ Γ)

theorem map_pair (g : Y ⟶ Y') {V : A → CircleValue C} (φ : BoundaryHom k Y V)
    (z : SpaceWithLegs k σ c.interior (c.value V)) :
    map k g (pair k V φ z) = pair k V (φ ≫ g) z :=
  LinearMap.congr_fun (f := map k g ∘ₗ pair k V φ) (SpaceWithLegs.hom_ext fun Γ => by
    rw [LinearMap.comp_apply, pair_mk, map_mk, pair_mk]) z

/-- String nets on annuli pass from the string net to the morphism. -/
theorem pair_act {V W : A → CircleValue C} (φ : BoundaryHom k Y W)
    (f : CirclesCat.obj k V ⟶ CirclesCat.obj k W) (z : SpaceWithLegs k σ c.interior (c.value V)) :
    pair k W φ (c.act k f z) = pair k V ((circlesEmbedding k C A).map f ≫ φ) z := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := LinearMap.llcomp k _ _ _ (pair k W φ) ∘ₗ c.act k)
    (g := pair k V ∘ₗ Linear.rightComp k _ φ ∘ₗ (embedEquiv k V W).toLinearMap)
    (LinearMap.ext_on_range (span_homMk k) fun F => SpaceWithLegs.hom_ext fun Γ => ?_) f) z
  refine (congrArg _ (c.act_homMk k F Γ)).trans ((pair_mk k _ _).trans ?_)
  exact (mk_homMk k φ F Γ).symm.trans (pair_mk k _ Γ).symm

/-- **For a boundary value as object** the string-net space is that of the boundary value. -/
noncomputable def valueEquiv (W : A → CircleValue C) :
    BoundarySpace k c ((circlesEmbedding k C A).obj (CirclesCat.obj k W)) ≃ₗ[k]
      SpaceWithLegs k σ c.interior (c.value W) :=
  .ofLinearMap
    (lift k (fun V => c.act k ∘ₗ (embedEquiv k V W).symm.toLinearMap) fun V V' φ F Γ => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, embedEquiv_symm_comp, c.act_comp k,
        LinearMap.comp_apply, c.act_homMk k]
      rfl)
    (pair k W (𝟙 _))
    (SpaceWithLegs.hom_ext fun Γ => by
      rw [LinearMap.comp_apply, pair_mk, lift_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
        embedEquiv_symm_id, c.act_id k])
    (hom_ext k fun ⟨V, φ, Γ⟩ => by
      obtain ⟨f, rfl⟩ := (embedEquiv k V W).surjective φ
      rw [LinearMap.comp_apply, lift_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, pair_act, LinearMap.id_apply, ← pair_mk]
      exact congrArg (fun ψ => pair k V ψ _) (Category.comp_id _))

theorem valueEquiv_symm (W : A → CircleValue C) (z : SpaceWithLegs k σ c.interior (c.value W)) :
    (valueEquiv k W).symm z = pair k W (𝟙 _) z :=
  rfl

theorem valueEquiv_pair {V W : A → CircleValue C} (f : CirclesCat.obj k V ⟶ CirclesCat.obj k W)
    (z : SpaceWithLegs k σ c.interior (c.value V)) :
    valueEquiv k W (pair k V ((circlesEmbedding k C A).map f) z) = c.act k f z := by
  rw [← LinearEquiv.eq_symm_apply, valueEquiv_symm, pair_act]
  exact congrArg (fun ψ => pair k V ψ z) (Category.comp_id _).symm

theorem map_map (g : Y ⟶ Y') {Y'' : Karoubi (Mat_ (CirclesCat k C A))} (g' : Y' ⟶ Y'')
    (z : BoundarySpace k c Y) : map k g' (map k g z) = map k (g ≫ g') z :=
  LinearMap.congr_fun (f := map k g' ∘ₗ map k g) (hom_ext k fun ⟨V, φ, Γ⟩ => by
    rw [LinearMap.comp_apply, map_mk, map_mk, map_mk, Category.assoc]) z

theorem map_id (z : BoundarySpace k c Y) : map k (𝟙 Y) z = z :=
  LinearMap.congr_fun (g := .id) (hom_ext k fun ⟨V, φ, Γ⟩ => by
    rw [map_mk, Category.comp_id, LinearMap.id_apply]) z

theorem pair_valueEquiv {W : A → CircleValue C} (φ : BoundaryHom k Y W)
    (z : BoundarySpace k c ((circlesEmbedding k C A).obj (CirclesCat.obj k W))) :
    pair k W φ (valueEquiv k W z) = map k φ z := by
  rw [← (valueEquiv k W).symm_apply_apply z, valueEquiv_symm, map_pair, Category.id_comp,
    ← valueEquiv_symm, LinearEquiv.apply_symm_apply]

section Idempotent

variable {k} {W : A → CircleValue C} {p : CirclesCat.obj k W ⟶ CirclesCat.obj k W}
  {i : Y ⟶ (circlesEmbedding k C A).obj (CirclesCat.obj k W)}
  {r : (circlesEmbedding k C A).obj (CirclesCat.obj k W) ⟶ Y}

/-- **For the image of an idempotent** the string-net space is the image of its action. -/
noncomputable def rangeEquiv (h : i ≫ r = 𝟙 Y) (h' : r ≫ i = (circlesEmbedding k C A).map p) :
    BoundarySpace k c Y ≃ₗ[k] LinearMap.range (c.act k p) :=
  have hi (z : BoundarySpace k c Y) : map k r (map k i z) = z := by rw [map_map, h, map_id]
  have hp (z : SpaceWithLegs k σ c.interior (c.value W)) :
      valueEquiv k W (map k i (map k r ((valueEquiv k W).symm z))) = c.act k p z := by
    rw [valueEquiv_symm, map_map, map_pair, h', Category.id_comp, valueEquiv_pair]
  LinearEquiv.ofInjective ((valueEquiv k W).toLinearMap ∘ₗ map k i)
      ((valueEquiv k W).injective.comp (Function.LeftInverse.injective hi)) ≪≫ₗ
    LinearEquiv.ofEq _ _ (le_antisymm
      (by
        rintro _ ⟨z, rfl⟩
        refine ⟨valueEquiv k W (map k i z), ?_⟩
        rw [← hp, LinearEquiv.symm_apply_apply, hi]
        rfl)
      (by
        rintro _ ⟨z, rfl⟩
        exact ⟨map k r ((valueEquiv k W).symm z), hp z⟩))

end Idempotent

end BoundarySpace

end Published5.StringNet
