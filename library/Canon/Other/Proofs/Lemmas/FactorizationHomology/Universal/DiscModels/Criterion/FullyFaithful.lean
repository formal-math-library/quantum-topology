import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.HomModel

/-!
# Transformations of composites of a cocone

When maps into objects are fixed by the cocones of maps out of the values of a cocone, a functor
with a right adjoint is fixed, with its transformations, by its composite with the cocone.

## Main results

* `Canon.DiscCocone.postcompNatTrans_injective`, `Canon.DiscCocone.exists_postcompNatTrans`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Canon

universe w v u uD uM uE

attribute [local instance] ModuleActions.linearOpposite

namespace DiscCocone

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {D : Type uD}
  [Category.{v} D] [Preadditive D] [Linear k D] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} {σ : DiscCocone k A D o}

/-- Maps agree if they agree on the maps from the values. -/
theorem hom_ext_values [(homModel k σ).Faithful] {z z' : D} {f g : z ⟶ z'}
    (h : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (q : σ.value.obj e X ⟶ z),
      q ≫ f = q ≫ g) : f = g :=
  (homModel k σ).map_injective (modelApp_ext fun e X => LinearMap.ext fun q => h e X q)

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] {Φ Ψ : D ⥤ E}
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]
  [Ψ.Additive] [Ψ.Linear k] [PreservesColimitsOfSize.{v, v} Ψ] {R : E ⥤ D} (adj : Φ ⊣ R)

include adj in
/-- A transformation out of a left adjoint is fixed by its composite with the cocone. -/
theorem postcompNatTrans_injective [(homModel k σ).Faithful] {η η' : Φ ⟶ Ψ}
    (h : σ.postcompNatTrans η = σ.postcompNatTrans η') : η = η' := by
  refine NatTrans.ext (funext fun d => (adj.homEquiv _ _).injective
    (hom_ext_values (σ := σ) fun e X q => ?_))
  have hX : η.app (σ.value.obj e X) = η'.app (σ.value.obj e X) :=
    congrArg (fun t : (σ.postcomp Φ).Transformation (σ.postcomp Ψ) =>
      ((t.app _).app ⟨e⟩).app X) h
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, η.naturality, η'.naturality,
    hX]

variable (t : (σ.postcomp Φ).Transformation (σ.postcomp Ψ))

/-- The component of a transformation of composites at a family of discs and objects in them. -/
def componentAt {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    Φ.obj (σ.value.obj e X) ⟶ Ψ.obj (σ.value.obj e X) :=
  ((t.app r).app ⟨e⟩).app X

/-- A transformation of composites, transposed, at one family of discs. -/
def transposeAt (d : D) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    (σ.value.obj e X ⟶ d) →ₗ[k] (σ.value.obj e X ⟶ R.obj (Ψ.obj d)) :=
  have := adj.right_adjoint_additive
  have := linear_rightAdjoint (k := k) adj
  { toFun := fun q => adj.unit.app _ ≫ R.map (componentAt t e X ≫ Ψ.map q)
    map_add' := fun q q' => by simp
    map_smul' := fun c q => by simp }

theorem transposeAt_comp (d : D) {r r' : ℕ} {e : DiscEmbeddings o r} {X : Fin r → A}
    {e' : DiscEmbeddings o r'} {X' : Fin r' → A} (q : σ.value.obj e X ⟶ σ.value.obj e' X')
    (hq : Φ.map q ≫ componentAt t e' X' = componentAt t e X ≫ Ψ.map q)
    (x : σ.value.obj e' X' ⟶ d) :
    transposeAt adj t d e X (q ≫ x) = q ≫ transposeAt adj t d e' X' x := by
  change _ ≫ R.map (_ ≫ Ψ.map (q ≫ x)) = q ≫ _ ≫ R.map (_ ≫ Ψ.map x)
  rw [Ψ.map_comp, ← reassoc_of% hq, R.map_comp, ← adj.unit_naturality_assoc]

/-- The transposes as a map of the cocones of maps out of the values. -/
def transposeModel (d : D) :
    (homModel k σ).obj d ⟶ (homModel k σ).obj (R.obj (Ψ.obj d)) :=
  Quiver.Hom.op (show (⟨σ.postcomp ((linearYonedaOp k _).obj (op (R.obj (Ψ.obj d))))⟩ :
      DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o) ⟶ ⟨σ.postcomp ((linearYonedaOp k _).obj (op d))⟩ from
    { app := fun r =>
        { app := fun e =>
            { app := fun X => (ModuleCat.ofHom (transposeAt adj t d e.as X)).op
              naturality := fun X X' f => Quiver.Hom.unop_inj (by
                ext x
                exact (transposeAt_comp adj t d _ ((t.app r).app e |>.naturality f) x).symm) }
          naturality := fun e e' p => by
            ext X
            refine Quiver.Hom.unop_inj ?_
            ext x
            exact (transposeAt_comp adj t d _
              (congrArg (fun s => NatTrans.app s X) ((t.app r).naturality p)) x).symm }
      relabel_comm := fun {r} τ => by
        ext e X
        refine Quiver.Hom.unop_inj ?_
        ext x
        exact (transposeAt_comp adj t d _
          (congrArg (fun s => (s.app e).app X) (t.relabel_comm τ)) x).symm
      fuse_comm := fun r => by
        ext e X
        refine Quiver.Hom.unop_inj ?_
        ext x
        exact (transposeAt_comp adj t d _
          (congrArg (fun s => (s.app e).app X) (t.fuse_comm r)) x).symm
      unit_comm := fun r => by
        ext e X
        refine Quiver.Hom.unop_inj ?_
        ext x
        exact (transposeAt_comp adj t d _
          (congrArg (fun s => (s.app e).app X) (t.unit_comm r)) x).symm })

include adj in
/-- A transformation of composites with the cocone comes from one of the functors. -/
theorem exists_postcompNatTrans [(homModel k σ).Full] [(homModel k σ).Faithful] :
    ∃ η : Φ ⟶ Ψ, σ.postcompNatTrans η = t := by
  choose f hf using fun d => (homModel k σ).map_surjective (transposeModel adj t d)
  have hq {d : D} {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A)
      (q : σ.value.obj e X ⟶ d) : q ≫ f d = transposeAt adj t d e X q :=
    congrArg (fun s => modelApp s e X q) (hf d)
  let η : Φ ⟶ Ψ :=
    { app := fun d => (adj.homEquiv _ _).symm (f d)
      naturality := fun d d' g => (adj.homEquiv _ _).injective (by
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        refine hom_ext_values (σ := σ) fun e X q => ?_
        rw [← Category.assoc, hq, ← Category.assoc, hq]
        change _ ≫ R.map (_ ≫ Ψ.map (q ≫ g)) = (_ ≫ R.map (_ ≫ Ψ.map q)) ≫ _
        simp only [Functor.map_comp, Category.assoc]) }
  refine ⟨η, DiscCocone.Transformation.ext (funext fun r => ?_)⟩
  ext e X
  change η.app (σ.value.obj e.as X) = componentAt t e.as X
  refine (adj.homEquiv _ _).injective ?_
  simp only [η]
  rw [Equiv.apply_symm_apply, ← Category.id_comp (f _), hq, adj.homEquiv_unit]
  change _ ≫ R.map (_ ≫ Ψ.map (𝟙 _)) = _
  simp

end DiscCocone

end Canon

end
