import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationLifts
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.DiscreteEndLifts

/-!
# Operations that keep the tuples

Along an arrow of operations that matches the labels and the clusters of the two outputs and keeps
their kind the tuples over any algebra correspond one to one, so families of such arrows lift to
the tuples from their ends, over constant algebras.

## Main definitions and results

* `SatakeTheory.KeepsLabelsAt`: the condition on arrows.
* `SatakeTheory.exists_tuple_lift`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

section Elements

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} {r : S ⟶ nerve B}
  {F : B ⥤ Type (u + 1)}

/-- Elements move backwards along an arrow on which the functor is bijective. -/
theorem existsUnique_elements_edge {σ : S _⦋1⦌} {y : (nerveElements r F).left _⦋0⦌}
    (hy : (nerveElements r F).hom.app _ y = S.δ 0 σ) {τ : ComposableArrows B 1}
    (hτ : r.app _ σ = τ) (hb : Function.Bijective (F.map (τ.map' 0 1))) :
    ∃! e : (nerveElements r F).left _⦋1⦌, (nerveElements r F).hom.app _ e = σ ∧
      (nerveElements r F).left.δ 0 e = y := by
  subst hτ
  let τ : ComposableArrows B 1 := r.app (op ⦋1⦌) σ
  let c : ComposableArrows F.Elements 0 :=
    (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋0⦌) y
  have hc : (c.obj 0).1 = τ.obj 1 := by
    have h₁ : r.app (op ⦋0⦌) ((nerveElements r F).hom.app _ y) = c ⋙ CategoryOfElements.π F :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := r) (g := nerveMap (CategoryOfElements.π F))) (op ⦋0⦌)) y
    have h₂ : r.app (op ⦋0⦌) (S.δ 0 σ) = (nerve B).δ 0 τ := δ_naturality_apply r 0 σ
    exact (congrArg (fun x : ComposableArrows B 0 => x.obj 0)
      (h₁.symm.trans ((congrArg (r.app (op ⦋0⦌)) hy).trans h₂)))
  obtain ⟨b, hb'⟩ := exists_eq_elements hc
  -- the end of a lifted edge
  have hend : ∀ a : F.obj (τ.obj 0), (nerveElements r F).left.δ 0 (elementsOverMk r F σ a) = y ↔
      F.map (τ.map' 0 1) a = b := by
    intro a
    have hs : (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋0⦌)
        ((nerveElements r F).left.δ 0 (elementsOverMk r F σ a)) =
          (nerve F.Elements).δ 0 (liftElements F τ a) :=
      (δ_naturality_apply _ 0 _).trans (congrArg _ (snd_elementsOverMk r σ a))
    constructor
    · rintro rfl
      have h : (⟨τ.obj 1, F.map (τ.map' 0 1) a⟩ : F.Elements) = ⟨τ.obj 1, b⟩ :=
        (congrArg (fun x : ComposableArrows F.Elements 0 => x.obj 0) hs).symm.trans hb'
      exact eq_of_heq (Sigma.mk.inj h).2
    · intro h
      refine elementsOver_ext r ?_ ?_
      · exact ((δ_naturality_apply _ 0 _).trans
          (congrArg _ (fst_elementsOverMk r σ a))).trans hy.symm
      · refine hs.trans (ComposableArrows.ext₀ (Eq.trans ?_ hb'.symm))
        exact congrArg (Sigma.mk (τ.obj 1)) h
  obtain ⟨a, ha⟩ := hb.2 b
  refine ⟨elementsOverMk r F σ a, ⟨fst_elementsOverMk r σ a, (hend a).2 ha⟩, fun e he => ?_⟩
  obtain ⟨σ', a', rfl⟩ := exists_elementsOverMk r e
  obtain rfl : σ' = σ := (fst_elementsOverMk r σ' a').symm.trans he.1
  exact congrArg _ (hb.1 (((hend a').1 he.2).trans ha.symm))

end Elements

/-- A map of tuples of colours keeps the labels of a colour: they correspond to those of its image,
with the clusters, and the kind stays. -/
structure KeepsLabelsAt {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) {a : Fin Y.index.card}
    {b : Fin Z.index.card} (h : f.index a = some b) : Prop where
  /-- The labels correspond. -/
  bijective : Function.Bijective (f.label a b h)
  /-- Labels of one cluster go to one cluster. -/
  cluster : ∀ i j, (Y.colour a).cluster i j →
    (Z.colour b).cluster (f.label a b h i) (f.label a b h j)
  /-- A colour that becomes a Hecke colour is one. -/
  isHecke : (Z.colour b).isHecke = true → (Y.colour a).isHecke = true

/-- The identity keeps the labels. -/
theorem keepsLabelsAt_id (Y : FactorisationOperad.{u + 1}) {a b : Fin Y.index.card}
    (h : (𝟙 Y : Y ⟶ Y).index a = some b) : KeepsLabelsAt (𝟙 Y) h := by
  obtain rfl : a = b := Option.some_injective _ h
  exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩

section

variable {ρ ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'} {k : Type u} [Field k]
  {X : Over (Spec (CommRingCat.of k))}

/-- The tuples over an algebra correspond along an arrow of operations that matches the labels and
the clusters of the outputs. -/
theorem bijective_operationTupleFunctor_map
    (hf : Function.Bijective (f.post.label _ _ f.map_root))
    (hc : ∀ i j, (FactorisationOperation.colour ρ').cluster i j →
      (FactorisationOperation.colour ρ).cluster (f.post.label _ _ f.map_root i)
        (f.post.label _ _ f.map_root j)) (A : CommAlgCat.{u} k) :
    Function.Bijective ((operationTupleFunctor X).map
      ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (ρ', A))) := by
  have hA : (algSpec (CommRingCat.of k)).map (𝟙 A).op = 𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id]
  have hv : ∀ (x : (operationTupleFunctor X).obj (ρ, A)) i,
      ((operationTupleFunctor X).map
        ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (ρ', A)) x).down.1 i =
          x.down.1 (FactorisationOperation.labelMap f i) := fun x i =>
    (congrArg (· ≫ _) hA).trans (Category.id_comp _)
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
    obtain ⟨i, rfl⟩ := hf.2 i
    exact (hv x i).symm.trans ((congrArg (fun z : (operationTupleFunctor X).obj (ρ', A) =>
      z.down.1 i) h).trans (hv y i))
  · let e := Equiv.ofBijective _ hf
    refine ⟨⟨fun i => y.down.1 (e.symm i), fun i j h => y.down.2 _ _ fun h' => h ?_⟩, ?_⟩
    · exact (congrArg₂ (FactorisationOperation.colour ρ).cluster (e.apply_symm_apply i)
        (e.apply_symm_apply j)).mp (hc _ _ h')
    · refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
      exact (hv _ i).trans (congrArg y.down.1 (e.symm_apply_apply i))

end

namespace KeepsLabelsAt

variable {ρ ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'}
  (hf : KeepsLabelsAt f.post f.map_root)
include hf

/-- An arrow of operations that keeps the labels of the output relabels. -/
theorem isRelabelling : IsRelabelling f :=
  ⟨hf.bijective.2, hf.isHecke⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The tuples over an algebra correspond. -/
theorem bijective_map (A : CommAlgCat.{u} k) :
    Function.Bijective ((operationTupleFunctor X).map
      ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (ρ', A))) :=
  bijective_operationTupleFunctor_map hf.bijective hf.cluster A

end KeepsLabelsAt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : SSet.{u + 1}}

/-- **Families of arrows that keep the labels lift to the tuples from their ends**, over constant
algebras. -/
theorem exists_tuple_lift (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1}))
    (hθ : ∀ c, KeepsLabelsAt (arrowAt θ c).hom.post (arrowAt θ c).hom.map_root)
    (γ : C ⟶ (operationTuples X).left)
    (hγ : γ ≫ (operationTuples X).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc) :
    ∃ τ : C ⊗ Δ[1] ⟶ (operationTuples X).left,
      ι₁ ≫ τ = γ ∧ τ ≫ (operationTuples X).hom = lift (nerveArrowCylinder θ)
        (fst _ _ ≫ γ ≫ (operationTuples X).hom ≫ snd _ _) := by
  let H : C ⊗ Δ[1] ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
    lift (nerveArrowCylinder θ) (fst _ _ ≫ γ ≫ (operationTuples X).hom ≫ snd _ _)
  have hH : γ ≫ (operationTuples X).hom = ι₁ ≫ H := by
    rw [comp_lift, ι₁_nerveArrowCylinder, ι₁_fst_assoc, ← hγ]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have key : ∀ c : C _⦋0⦌, ∃! e : (operationTuples X).left _⦋1⦌,
      (operationTuples X).hom.app _ e = (homotopyEdge H c).edge ∧
        (operationTuples X).left.δ 0 e = γ.app _ c := by
    intro c
    let x : ComposableArrows (CommAlgCat.{u} k) 0 := (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
      ((γ ≫ (operationTuples X).hom ≫ snd _ _).app (op ⦋0⦌) c)
    let τ : ComposableArrows (OperationWithAlgebra k) 1 :=
      Functor.prod' (ComposableArrows.mk₁ (arrowAt θ c).hom) ((nerve (CommAlgCat.{u} k)).σ 0 x)
    refine existsUnique_elements_edge ?_ (τ := τ) ?_ ?_
    · rw [(homotopyEdge H c).tgt_eq, ← hH]
      rfl
    · refine congrArg₂ Functor.prod' (arrowCylinder_component θ c) ?_
      change (animatedAlgebras.reducedPiZero k).app _
        ((γ ≫ (operationTuples X).hom ≫ snd _ _).app (op ⦋1⦌) (C.σ 0 c)) = _
      rw [σ_naturality_apply, σ_naturality_apply]
    · have h : τ.map' 0 1 = ((arrowAt θ c).hom, 𝟙 (x.obj 0)) := Prod.ext rfl (x.map_id 0)
      rw [h]
      exact (hθ c).bijective_map _
  obtain ⟨τ, hτ, hτ₁⟩ := exists_lift_of_end (isDiscreteLeftFibration_operationTuples X) H γ hH key
  exact ⟨τ, hτ₁, hτ⟩

end SatakeTheory

end
