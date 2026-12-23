/-
The modular functor of Turaev's construction is unique.
-/
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.SymmetricGlueing.ScaledHandles
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleReframing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Reframing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.TuraevColours
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Isomorphism
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LabelChoices

/-!
# Uniqueness of Turaev's modular functor

Turaev's construction takes a field theory of the modular category, framing vectors of the marked
points and an isomorphism of the colour of each label with the dual of the colour of the dual
label.  Two field theories are isomorphic, the cylinders of the identities change the framing
vectors, and the isomorphisms of the labels, their colours being simple, differ by one scalar for
each label.  So two functors of the construction are isomorphic up to these scalars in the glueing
isomorphisms, and isomorphic when the glueing of both is symmetric.

## Main results

* `FarTopology.ConformalBlocks.isTuraevModularFunctor_iff_exists_equiv`: the functors of the
  construction, when one is given.
* `FarTopology.ConformalBlocks.nonempty_isomorphism_of_isTuraevModularFunctor`: those with symmetric
  glueing are isomorphic.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory
open scoped Manifold TensorProduct DirectSum

noncomputable section

namespace FarTopology.ConformalBlocks

section Equivalences

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

open Classical in
/-- Isomorphisms of the spaces which respect morphisms, the products of vectors under disjoint
union and the inclusions of the summands of a glueing form an isomorphism of modular functors. -/
theorem nonempty_isomorphism_of_equivs (J : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] W.obj X)
    (hmap : ∀ {X Y : Labeled Λ} (f : X ⟶ Y) (x : V.obj X), J Y (V.map f x) = W.map f (J X x))
    (hunion : ∀ (X Y : Labeled Λ) (x : V.obj X) (y : V.obj Y),
      J (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ y)) = (W.unionIso X Y).symm (J X x ⊗ₜ J Y y))
    (hglue : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ)
      (y : V.obj (Labeled.mk S (G.label l μ))),
      J (Labeled.mk S' l) ((V.glueIso G l).symm
          (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S (G.label l ν))) μ y)) =
        (W.glueIso G l).symm (DirectSum.lof ℂ Λ (fun ν => W.obj (Labeled.mk S (G.label l ν))) μ
          (J _ y))) :
    Nonempty (BordismB.ModularFunctor.Isomorphism V W) := by
  refine ⟨{ natIso := NatIso.ofComponents (fun X => (J X).toFGModuleCatIso) fun {X Y} f => ?_
            unionIso_app := fun X Y x => ?_
            glueIso_app := fun {S S' p q c} G l x μ => ?_ }⟩
  · ext x
    exact hmap f x
  · obtain ⟨x, rfl⟩ := (V.unionIso X Y).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    induction x with
    | zero => simp
    | tmul x y =>
      exact (congrArg (W.unionIso X Y) (hunion X Y x y)).trans ((W.unionIso X Y).apply_symm_apply _)
    | add x y hx hy => simp only [map_add, hx, hy]
  · obtain ⟨x, rfl⟩ := (V.glueIso G l).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of ν y =>
      have h := (congrArg (W.glueIso G l) (hglue G l ν y)).trans
        ((W.glueIso G l).apply_symm_apply _)
      refine (congrArg (fun v => v μ) h).trans ?_
      by_cases hν : ν = μ
      · subst hν
        simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rfl
      · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν)]
        exact (map_zero (J _)).symm
    | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

end Equivalences

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ]
  {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C} {V W : BordismB.ModularFunctor Λ}

/-- Two functors of the construction are isomorphic, up to one scalar for each label in the
glueing isomorphisms. -/
theorem IsTuraevModularFunctor.exists_isomorphism_rescale
    (hV : IsTuraevModularFunctor θ D col V) (hW : IsTuraevModularFunctor θ D col W) :
    ∃ a : Λ → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism V (ConformalBlocks.rescale a W)) := by
  classical
  have hcol := hV.isSimpleObject_colour
  obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, hunion, hglue⟩ := hV
  obtain ⟨obj', map', m', η', hZ', δ', e', φ', hmor', hunion', hglue'⟩ := hW
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨_, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  choose a ha0 ha using fun μ =>
    QuantisationTheory.SkeinFunctor.exists_smul_eq_of_isSimpleObject (hcol μ) (φ' μ) (φ μ)
  obtain ⟨Φ, hΦ, hΦm, -⟩ := DefectTQFT.RT.exists_monoidalIso hθ hD ⟨obj, map, m, η, hZ⟩
    ⟨obj', map', m', η', hZ'⟩
  choose U hU using exists_isReframing δ δ' col
  have hiso := fun X => (hU X).isIso_map hZ.1
  let J : ∀ X, V.obj X ≃ₗ[ℂ] W.obj X := fun X =>
    (e X).trans ((asIso (map (U X)) ≪≫ Φ _).toLinearEquiv.trans (e' X).symm)
  have hJ : ∀ X x, e' X (J X x) = (Φ _).hom.hom ((map (U X)).hom (e X x)) := fun X x =>
    (e' X).apply_symm_apply _
  have hmap : ∀ {X Y : Labeled Λ} (f : X ⟶ Y) (x : V.obj X),
      J Y (V.map f x) = W.map f (J X x) := fun {X Y} f x => by
    obtain ⟨M, hM, hMe⟩ := hmor X Y f
    obtain ⟨M', hM', hMe'⟩ := hmor' X Y f
    have h : map M ≫ map (U Y) ≫ (Φ _).hom = map (U X) ≫ (Φ _).hom ≫ map' M' :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Φ _).hom)
        ((hU X).comp_eq_comp hZ.1 hM hM' (hU Y))).trans ((Category.assoc _ _ _).trans
          (congrArg (map (U X) ≫ ·) (hΦ M'))))
    refine (e' Y).injective ((hJ _ _).trans (Eq.trans ?_ (hMe' _).symm))
    rw [hJ, hMe]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (e X x)
  have hun : ∀ (X Y : Labeled Λ) (x : V.obj X) (y : V.obj Y),
      J (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ y)) =
        (W.unionIso X Y).symm (J X x ⊗ₜ J Y y) := fun X Y x y => by
    obtain ⟨M, hM, hMe⟩ := hunion X Y
    obtain ⟨M', hM', hMe'⟩ := hunion' X Y
    have h : (m _ _).hom ≫ map M ≫ map (U (X.sum Y)) ≫ (Φ _).hom =
        (map (U X) ⊗ₘ map (U Y)) ≫ ((Φ _).hom ⊗ₘ (Φ _).hom) ≫ (m' _ _).hom ≫ map' M' := by
      have h1 := (hU X).tensorHom_comp_eq hZ.1 (hU Y) (hU (X.sum Y)) hM hM'
      have h4 := hΦ M'
      have h5 := hΦm (decorationOf δ' col X) (decorationOf δ' col Y)
      dsimp only at h4 h5
      rw [← Category.assoc (map M), ← Category.assoc _ _ (Φ _).hom, ← h1, Category.assoc,
        Category.assoc, h4, ← Category.assoc (m _ _).hom, h5, Category.assoc]
    refine (e' _).injective ((hJ _ _).trans (Eq.trans ?_ (hMe' _ _).symm))
    rw [hJ, hJ, hMe]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (e X x ⊗ₜ e Y y)
  have hgl : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ)
      (y : V.obj (Labeled.mk S (G.label l μ))),
      J (Labeled.mk S' l) ((V.glueIso G l).symm
          (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S (G.label l ν))) μ y)) =
        a μ • (W.glueIso G l).symm
          (DirectSum.lof ℂ Λ (fun ν => W.obj (Labeled.mk S (G.label l ν))) μ (J _ y)) := by
    intro S S' p q c G l μ y
    obtain ⟨M, hM, hMe⟩ := hglue G l μ
    obtain ⟨M', hM', hMe'⟩ := hglue' G l μ
    obtain ⟨M₂, hM₂, hs⟩ := hM'.exists_smul ⟨obj', map', m', η', hZ'⟩ (a μ)
    rw [← Linear.comp_smul, ← Linear.smul_comp, ← ha] at hM₂
    have h : map M ≫ map (U _) ≫ (Φ _).hom = map (U _) ≫ (Φ _).hom ≫ (a μ • map' M') :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Φ _).hom)
        (map_handle_reframe hZ.1 G hM hM₂ (hU _) (hU _)).symm).trans ((Category.assoc _ _ _).trans
          (congrArg (map (U _) ≫ ·) ((hΦ M₂).trans (congrArg ((Φ _).hom ≫ ·) hs)))))
    refine (e' _).injective ((hJ _ _).trans (Eq.trans ?_
      (((e' _).map_smul _ _).trans (congrArg (a μ • ·) (hMe' _))).symm))
    rw [hJ, hMe]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (e _ y)
  exact ⟨fun μ => (Units.mk0 (a μ) (ha0 μ))⁻¹,
    nonempty_isomorphism_of_equivs (W := ConformalBlocks.rescale _ W) J hmap hun
      fun G l μ y => (hgl G l μ y).trans
        ((scaleComponents_symm_lof (W.glueIso G l) _ μ _).trans (by rw [inv_inv]; rfl)).symm⟩

/-- **Turaev's modular functor is unique.**  A modular functor `W` belongs to the construction of
`V` exactly when the spaces of `V` and `W` have isomorphisms which respect morphisms and disjoint
unions, and glueings up to one non-zero scalar for each label. -/
theorem isTuraevModularFunctor_iff_exists_equiv (hV : IsTuraevModularFunctor θ D col V) :
    IsTuraevModularFunctor θ D col W ↔
      ∃ (a : Λ → ℂˣ) (J : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] W.obj X),
        (∀ (X Y : Labeled Λ) (f : X ⟶ Y) (x : V.obj X), J Y (V.map f x) = W.map f (J X x)) ∧
        (∀ (X Y : Labeled Λ) (x : V.obj (X.sum Y)), W.unionIso X Y (J (X.sum Y) x) =
          TensorProduct.map (J X).toLinearMap (J Y).toLinearMap (V.unionIso X Y x)) ∧
        ∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ) (x : V.obj (Labeled.mk S' l)) (μ : Λ),
          W.glueIso G l (J _ x) μ = (a μ : ℂ) • J _ (V.glueIso G l x μ) := by
  constructor
  · intro hW
    obtain ⟨a, ⟨I⟩⟩ := hV.exists_isomorphism_rescale hW
    refine ⟨fun μ => (a μ)⁻¹, fun X => FGModuleCat.isoToLinearEquiv (I.natIso.app X),
      fun X Y f x => ConcreteCategory.congr_hom (I.natIso.hom.naturality f) x,
      I.unionIso_app, fun {S S' p q c} G l x μ => ?_⟩
    have h : (a μ : ℂ) • W.glueIso G l (I.natIso.hom.app _ x) μ =
      I.natIso.hom.app _ (V.glueIso G l x μ) := I.glueIso_app G l x μ
    refine Eq.trans ?_ (congrArg (((a μ)⁻¹ : ℂˣ).1 • ·) h)
    rw [smul_smul, Units.inv_mul, one_smul]
    rfl
  · rintro ⟨a, J, h₁, h₂, h₃⟩
    refine QuantisationTheory.SkeinFunctor.isTuraevModularFunctor_of_isomorphism
      (V := ConformalBlocks.rescale a V) (W := W)
      { natIso := NatIso.ofComponents (fun X => (J X).toFGModuleCatIso) fun {X Y} f => ?_
        unionIso_app := h₂
        glueIso_app := fun {S S' p q c} G l x μ =>
          (h₃ G l x μ).trans ((J _).map_smul _ _).symm } (hV.rescale hV.isModular_and_sq_eq.1 a)
    ext x
    exact h₁ X Y f x

/-- **Two modular functors of Turaev's construction with symmetric glueing are isomorphic.** -/
theorem nonempty_isomorphism_of_isTuraevModularFunctor (hV : IsTuraevModularFunctor θ D col V)
    (hW : IsTuraevModularFunctor θ D col W) (sV : FurtherNotions.HasSymmetricGlueing V)
    (sW : FurtherNotions.HasSymmetricGlueing W) :
    Nonempty (BordismB.ModularFunctor.Isomorphism V W) :=
  let ⟨_, ⟨e⟩⟩ := hV.exists_isomorphism_rescale hW
  FurtherNotions.nonempty_isomorphism_of_rescale sV sW e

end FarTopology.ConformalBlocks

end
