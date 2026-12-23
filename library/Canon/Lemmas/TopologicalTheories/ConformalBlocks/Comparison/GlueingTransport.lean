/-
Transport along a glueing beside an untouched surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport

/-!
# Transport beside another surface

Let `G'` be glueing data of a disjoint union which are `G` on the first surface and the identity
on the second one.  They put on the cut surface the labels of `G` and those of the second surface,
and a family which is multiplicative there is transported along `G'` to the transport along `G`
tensored with the map of the second surface.

## Main results

* `FarTopology.ConformalBlocks.label_union`: the labels.
* `FarTopology.ConformalBlocks.unionIso_glueTransport`: the transported map.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  {G : S.Glueing p q c S'}
  {G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)}

omit [Finite Λ] in
/-- The labels which a glueing beside another surface gives to the cut surface. -/
theorem label_union (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y) (l : S'.points → Λ)
    (m : T.points → Λ) (μ : Λ) :
    G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ =
      ((Labeled.mk S (G.label l μ)).sum (Labeled.mk T m)).label := by
  suffices h : ∀ L : (S'.union T).points → Λ, (∀ y, L (S'.sumInl T y) = l y) →
      (∀ y, L (S'.sumInr T y) = m y) →
      G'.label L μ = ((Labeled.mk S (G.label l μ)).sum (Labeled.mk T m)).label from
    h _ (fun _ => rfl) fun _ => rfl
  intro L hl hm
  funext x
  rcases x with ⟨a | b, h⟩
  · let a' : S.points := ⟨a, Finset.inl_mem_disjSum.1 h⟩
    change G'.label L μ (S.sumInl T a') = G.label l μ a'
    by_cases h1 : a' = p
    · rw [h1, G'.label_left, G.label_left]
    by_cases h2 : a' = q
    · rw [h2, G'.label_right, G.label_right]
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq a' h1 h2
    rw [G.label_collapse l μ y a' hy,
      G'.label_collapse L μ (S'.sumInl T y) (S.sumInl T a')
        ((hG _).trans (congrArg Sum.inl hy)), hl]
  · let b' : T.points := ⟨b, Finset.inr_mem_disjSum.1 h⟩
    change G'.label L μ (S.sumInr T b') = m b'
    rw [G'.label_collapse L μ (S'.sumInr T b') (S.sumInr T b') (hG _), hm]

variable {V W : BordismB.ModularFunctor Λ} {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- **Transport beside another surface** is transport tensored with the map of that surface. -/
theorem unionIso_glueTransport (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (hn : ∀ (m m₂ : (S.union T).points → Λ)
      (g : Labeled.mk (S.union T) m ⟶ Labeled.mk (S.union T) m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (l : S'.points → Λ) (m : T.points → Λ)
    (hu : ∀ (μ : Λ) x,
      W.unionIso (Labeled.mk S (G.label l μ)) (Labeled.mk T m) (I _ x) =
        TensorProduct.map (I (Labeled.mk S (G.label l μ))) (I (Labeled.mk T m))
          (V.unionIso (Labeled.mk S (G.label l μ)) (Labeled.mk T m) x))
    (y : V.obj ((Labeled.mk S' l).sum (Labeled.mk T m))) :
    W.unionIso (Labeled.mk S' l) (Labeled.mk T m)
        (glueTransport V W I G' ((Labeled.mk S' l).sum (Labeled.mk T m)).label y) =
      TensorProduct.map (glueTransport V W I G l) (I (Labeled.mk T m))
        (V.unionIso (Labeled.mk S' l) (Labeled.mk T m) y) := by
  let ι : ∀ μ, Labeled.mk (S.union T)
        (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ) ⟶
      (Labeled.mk S (G.label l μ)).sum (Labeled.mk T m) := fun μ =>
    ⟨Morphism.id _, Morphism.preservesLabels_of_mk
      ⟨Diffeomorph.refl (𝓡 2) (S.union T).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl (S.union T)⟩ rfl fun x =>
      (congrFun (label_union hG l m μ) x).symm⟩
  have hι : ∀ μ, (ι μ).toMorphism = Morphism.id (S.union T) := fun _ => rfl
  refine (LinearEquiv.eq_symm_apply _).1 ((W.glueIso G' _).injective
    (DFinsupp.ext fun μ => (bijective_map W (ι μ)).injective ((W.unionIso _ _).injective ?_)))
  refine Eq.trans ?_ (W.glueIso_sum_left G G' l m ι hι hG _ μ).symm
  rw [LinearEquiv.apply_symm_apply]
  refine (congrArg (fun v => W.unionIso (Labeled.mk S (G.label l μ)) (Labeled.mk T m)
    (W.map (ι μ) v)) (glueIso_glueTransport_apply I G' _ y μ)).trans ?_
  refine (congrArg (W.unionIso _ _) (hn _ _ (ι μ) _).symm).trans ?_
  refine (hu μ _).trans ?_
  refine (congrArg _ (V.glueIso_sum_left G G' l m ι hι hG y μ)).trans ?_
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]
  congr 2
  refine LinearMap.ext fun v => ?_
  exact (glueIso_glueTransport_apply I G l v μ).symm

end FarTopology.ConformalBlocks
