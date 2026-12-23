import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopProjector
import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# String nets of a surface with boundary values in the centre as those of an extended surface

A surface with parametrised boundary circles lies in a closed surface with a marked point behind
every circle.  If the string nets of the surface with one leg at every circle are those off the
marked points, and the loops round the circles those round the marked points, then the string nets
with the images of the projectors of these loops as boundary values are those of the extended
surface.

## Main definitions and results

* `Published5.StringNet.Collars.insertAt`: the string nets of the annulus act at one circle.
* `Published5.StringNet.Collars.range_act`: the image of a family of idempotents.
* `Published5.StringNet.nonempty_boundarySpace_equiv_extendedClosedSpace`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open _root_.StringNet (extendedClosedSpace loopProjector)
open scoped Manifold

universe w s s' v u t

namespace Published5.StringNet

section Action

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} [Fintype A] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

namespace Collars

open scoped Classical in
/-- The action of the string nets of the annulus at one boundary circle. -/
noncomputable def insertAt (c : Collars σ A) (V : A → CircleValue C) (a : A) :
    AnnulusSpace k (V a) (V a) →ₗ[k] Module.End k (SpaceWithLegs k σ c.interior (c.value V)) :=
  (c.insertSpace k).toLinearMap (fun b => SpaceWithLegs.mk k (identityGraph (V b))) a

variable {k} {c : Collars σ A} {V : A → CircleValue C}

/-- Two string nets of the annulus at every circle, one after the other. -/
theorem insertSpace_comp (f g : ∀ a, AnnulusSpace k (V a) (V a))
    (x : SpaceWithLegs k σ c.interior (c.value V)) :
    c.insertSpace k g (c.insertSpace k f x) =
      c.insertSpace k (fun a => stackSpace k (f a) (g a)) x := by
  have h := c.act_tprod k (V := V) (W := V)
  refine (congrArg₂ (fun p q => p (q x)) (h g) (h f)).symm.trans
    ((LinearMap.congr_fun (c.act_comp k (U := V) (V := V) (W := V) (tprod k f) (tprod k g))
      x).symm.trans ?_)
  refine Eq.trans ?_ (congrArg (fun p => p x) (h fun a => stackSpace k (f a) (g a)))
  exact congrArg (fun p => c.act k (V := V) (W := V) p x) (map₂_tprod_tprod ..)

/-- The image of a family of idempotents consists of the string nets that are fixed at every
circle. -/
theorem range_act {e : ∀ a, AnnulusSpace k (V a) (V a)} (he : ∀ a, stackSpace k (e a) (e a) = e a) :
    LinearMap.range (c.act k (V := V) (W := V) (tprod k e)) =
      ⨅ a, LinearMap.ker (c.insertAt k V a (e a) - 1) := by
  classical
  have hl : ∀ a (f : AnnulusSpace k (V a) (V a)),
      stackSpace k (SpaceWithLegs.mk k (identityGraph (V a))) f = f := fun a f =>
    Category.id_comp (X := CircleCat.obj k (V a)) (Y := CircleCat.obj k (V a)) f
  have hr : ∀ a (f : AnnulusSpace k (V a) (V a)),
      stackSpace k f (SpaceWithLegs.mk k (identityGraph (V a))) = f := fun a f =>
    Category.comp_id (X := CircleCat.obj k (V a)) (Y := CircleCat.obj k (V a)) f
  have hact : c.act k (V := V) (W := V) (tprod k e) = c.insertSpace k e := c.act_tprod k e
  have hat : ∀ a x, c.insertAt k V a (e a) x = c.insertSpace k
      (Function.update (fun b => SpaceWithLegs.mk k (identityGraph (V b))) a (e a)) x := fun a x =>
    by rw [insertAt, MultilinearMap.toLinearMap_apply]
  rw [hact]
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero, hat]
  constructor
  · rintro ⟨y, rfl⟩ a
    refine (insertSpace_comp e _ y).trans (congrArg (fun f => c.insertSpace k f y) (funext fun b =>
      ?_))
    by_cases hb : b = a
    · subst hb
      rw [Function.update_self, he]
    · rw [Function.update_of_ne hb, hr]
  · intro h
    have key : ∀ t : Finset A, c.insertSpace k (fun a => if a ∈ t then e a else
        SpaceWithLegs.mk k (identityGraph (V a))) x = x := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simpa using LinearMap.congr_fun
          (c.insertSpace_identityGraph k (V := V) (isUnitCentral_of_isFusion k C)) x
      | insert a t hat ih =>
        refine Eq.trans ?_ (h a)
        conv_rhs => rw [← ih]
        rw [insertSpace_comp]
        refine congrArg (fun f => c.insertSpace k f x) (funext fun b => ?_)
        by_cases hb : b = a
        · subst hb
          rw [if_pos (Finset.mem_insert_self b t), if_neg hat, Function.update_self, hl]
        · rw [Function.update_of_ne hb, hr]
          simp [hb]
    exact ⟨x, by simpa using key Finset.univ⟩

end Collars

end Action

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {T : Type s'} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {τ : SurfaceOrientation T} {A : Type} [Fintype A] {c : Collars τ A}

/-- **String nets with boundary values in the centre and those of the extended surface.** The string
nets of a surface with boundary circles and the values `W` are those of a closed surface off its
marked points, and the string nets `ℓ a X` of the annulus add the loops round the marked points.
Then the string nets with the images `Z a` of the projectors of these loops as boundary values are
those of the extended surface. -/
theorem nonempty_boundarySpace_equiv_extendedClosedSpace (Δ : CellDecomposition σ M base)
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (α : A ≃ {f | (Y f).isSome}) {W : A → CircleValue C} {Z : A → Karoubi (Mat_ (CircleCat k C))}
    {i : ∀ a, Z a ⟶ (circleEmbedding k C).obj (CircleCat.obj k (W a))}
    {r : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (W a)) ⟶ Z a}
    (h : ∀ a, i a ≫ r a = 𝟙 (Z a))
    {ℓ : ∀ a, C → (CircleCat.obj k (W a) ⟶ CircleCat.obj k (W a))}
    (h' : ∀ a, r a ≫ i a = (circleEmbedding k C).map
      ((PivotalCategoryB.categoryDim k fun j : SimpleClass C => j.out)⁻¹ •
        ∑ᶠ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • ℓ a j.out))
    (Θ : SpaceWithLegs k τ c.interior (c.value W) ≃ₗ[k] MarkedSpace k σ
      (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y))
    (hΘ : ∀ a X, AddsCrossLoop k Δ (α a) X (Θ.conj (c.insertAt k W a (ℓ a X)))) :
    Nonempty (BoundarySpace k c (boxProduct k Z) ≃ₗ[k] extendedClosedSpace k C M o base Y) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  let e : ∀ a, AnnulusSpace k (W a) (W a) := fun a =>
    (PivotalCategoryB.categoryDim k fun j : SimpleClass C => j.out)⁻¹ •
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • ℓ a j.out
  have he : ∀ a, r a ≫ i a = (circleEmbedding k C).map (X := CircleCat.obj k (W a))
      (Y := CircleCat.obj k (W a)) (e a) := fun a =>
    (h' a).trans (congrArg (fun x => (circleEmbedding k C).map ((PivotalCategoryB.categoryDim k
      fun j : SimpleClass C => j.out)⁻¹ • x)) (finsum_eq_sum_of_fintype _))
  have hi : ∀ a, stackSpace k (e a) (e a) = e a := fun a => (circleEmbedding k C).map_injective
    (X := CircleCat.obj k (W a)) (Y := CircleCat.obj k (W a)) (by
      refine ((circleEmbedding k C).map_comp (X := CircleCat.obj k (W a))
        (Y := CircleCat.obj k (W a)) (Z := CircleCat.obj k (W a)) (e a) (e a)).trans ?_
      rw [← he a, Category.assoc, reassoc_of% h a])
  let L : {f | (Y f).isSome} → C → Module.End k (MarkedSpace k σ
      (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y)) :=
    fun f X => Θ.conj (c.insertAt k W (α.symm f) (ℓ (α.symm f) X))
  have hL : ∀ f X, AddsCrossLoop k Δ f X (L f X) := fun f X => by
    have := hΘ (α.symm f) X
    rwa [α.apply_symm_apply] at this
  have hins : ∀ a, c.insertAt k W a (e a) =
      (PivotalCategoryB.categoryDim k fun j : SimpleClass C => j.out)⁻¹ •
        ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • c.insertAt k W a (ℓ a j.out) :=
    fun a => (LinearMap.map_smul (c.insertAt k W a) _ _).trans (congrArg (_ • ·)
      ((map_sum (c.insertAt k W a) _ _).trans (Finset.sum_congr rfl fun j _ =>
        LinearMap.map_smul (c.insertAt k W a) _ _)))
  have key : ∀ f, loopProjector k (L f) = Θ.conj (c.insertAt k W (α.symm f) (e (α.symm f))) :=
    fun f => by
      rw [hins]
      simp only [loopProjector, finsum_eq_sum_of_fintype, map_smul, map_sum, L]
  have hK : (⨅ a, LinearMap.ker (c.insertAt k W a (e a) - 1)).map Θ.toLinearMap =
      ⨅ f, LinearMap.ker (loopProjector k (L f) - 1) := by
    ext y
    obtain ⟨x, rfl⟩ := Θ.surjective y
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, key,
      LinearEquiv.conj_apply_apply, Θ.injective.eq_iff]
    exact (α.symm.forall_congr_right (q := fun a => c.insertAt k W a (e a) x = x)).symm
  obtain ⟨Ψ⟩ := nonempty_extendedClosedSpace_linearEquiv_iInf_ker o Δ hΦ hL
    (isUnitCentral_of_isFusion k C)
  exact ⟨(BoundarySpace.rangeEquiv (boxOut_comp_boxIn k h) (boxIn_comp_boxOut k he)).trans
    ((LinearEquiv.ofEq _ _ (Collars.range_act hi)).trans
      ((LinearEquiv.ofSubmodules Θ _ _ hK).trans Ψ.symm))⟩

end Published5.StringNet
