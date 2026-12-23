import Canon.Lemmas.Supergeometry.ConstantHom
import Canon.Lemmas.Supergeometry.Join
import Canon.Lemmas.Supergeometry.OpenUnion

/-!
# Disjoint unions of families of supermanifolds

## Main definitions

* `Supermanifold.disjointUnion M`: the disjoint union of supermanifolds `M i` of the same dimension,
  with the inclusions `Supermanifold.disjointUnionIncl i`.
* `Supermanifold.disjointUnionDesc f`: the morphism from it that is `f i` on `M i`.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace SuperCommAlgebra

variable {ι : Type} {B : SuperCommAlgebra.{u}}

/-- The product of a family of superalgebras. -/
def pi (A : ι → SuperCommAlgebra.{u}) : SuperCommAlgebra.{u} where
  carrier := ∀ i, A i
  parity := AlgEquiv.piCongrRight fun i => (A i).parity
  parity_parity a := funext fun i => (A i).parity_parity (a i)
  even_comm _ _ h := funext fun i => (A i).even_comm _ _ (congrFun h i)
  odd_comm _ _ h := funext fun i => (A i).odd_comm _ _ (congrFun h i)

variable {A : ι → SuperCommAlgebra.{u}}

/-- The homomorphism to a product with given components. -/
def Hom.pi (f : ∀ i, Hom B (A i)) : Hom B (.pi A) where
  toAlgHom := AlgHom.pi fun i => (f i).toAlgHom
  map_parity a := funext fun i => (f i).map_parity a

/-- A component of a product. -/
def Hom.proj (A : ι → SuperCommAlgebra.{u}) (i : ι) : Hom (.pi A) (A i) where
  toAlgHom := Pi.evalAlgHom ℝ _ i
  map_parity _ := rfl

end SuperCommAlgebra

namespace Supermanifold

open SuperCommAlgebra

variable {ι : Type} (M : ι → Supermanifold.{u})

/-- The inclusion of the points of a summand. -/
def toSigma (i : ι) : C((M i).space, Σ i, (M i).space) where
  toFun x := ⟨i, x⟩
  continuous_toFun := continuous_sigmaMk (σ := fun i => (M i).space)

/-- The functions on an open set of the disjoint union. -/
abbrev disjointUnionFunctions (U : Opens (Σ i, (M i).space)) : SuperCommAlgebra.{u} :=
  .pi fun i => (M i).functions (Opens.comap (toSigma M i) U)

/-- The component of a function. -/
def disjointUnionProj (i : ι) (U : Opens (Σ i, (M i).space)) :
    SuperCommAlgebra.Hom (disjointUnionFunctions M U)
      ((M i).functions (Opens.comap (toSigma M i) U)) :=
  .proj _ i

/-- The restriction of functions. -/
def disjointUnionRestrict {U V : Opens (Σ i, (M i).space)} (h : U ≤ V) :
    SuperCommAlgebra.Hom (disjointUnionFunctions M V) (disjointUnionFunctions M U) :=
  .pi fun i => ((M i).restrict fun _ hx => h hx).comp (disjointUnionProj M i V)

theorem bijective_disjointUnionProj (i : ι) {U : Opens (Σ i, (M i).space)}
    (hU : (U : Set (Σ i, (M i).space)) ⊆ range (toSigma M i)) :
    Function.Bijective (disjointUnionProj M i U) := by
  refine ⟨fun a b h => funext fun j => ?_, fun a => ?_⟩
  · by_cases hj : j = i
    · exact hj ▸ h
    · have := (M j).subsingleton_functions (U := Opens.comap (toSigma M j) U) fun y hy => by
        obtain ⟨z, hz⟩ := hU hy
        exact hj (congrArg Sigma.fst hz).symm
      exact Subsingleton.elim _ _
  · classical
    let F (j : ι) : Type u := (M j).functions (Opens.comap (toSigma M j) U)
    let b : disjointUnionFunctions M U := Function.update (β := F) 0 i a
    exact ⟨b, Function.update_self (β := F) i a 0⟩

/-- The disjoint union of countably many supermanifolds of the same dimension. -/
def disjointUnion [Countable ι] {p q : ℕ} (hp : ∀ i, (M i).evenDim = p)
    (hq : ∀ i, (M i).oddDim = q) : Supermanifold.{u} where
  space := Σ i, (M i).space
  evenDim := p
  oddDim := q
  functions := disjointUnionFunctions M
  constants := Algebra.ofId ℝ _
  restrict := disjointUnionRestrict M
  restrict_refl _ a := funext fun i => (M i).restrict_refl _ (a i)
  restrict_restrict _ _ a := funext fun i => (M i).restrict_restrict _ _ (a i)
  glue U s hs := by
    choose a ha ha' using fun i => existsUnique_glue (M := M i)
      (U := Opens.comap (toSigma M i) (iSup U))
      (fun j _ hx => le_iSup U j hx)
      (fun x hx => let ⟨j, hj⟩ := Opens.mem_iSup.1 (show Sigma.mk i x ∈ iSup U from hx); ⟨j, hj⟩)
      (fun j => s j i) fun j k => congrFun (hs j k) i
    exact ⟨a, fun j => funext fun i => ha i j, fun c hc => funext fun i =>
      ha' i (c i) fun j => congrFun (hc j) i⟩
  locallyTrivial := by
    rintro ⟨i, x⟩
    exact exists_chart_of_isOpenEmbedding (disjointUnionRestrict M) (c := toSigma M i)
      (IsOpenEmbedding.sigmaMk (σ := fun i => (M i).space)) (disjointUnionProj M i)
      (fun U hU => bijective_disjointUnionProj M i hU) (fun _ _ => rfl) (hp i) (hq i) x

variable [Countable ι] {M} {p q : ℕ} {hp : ∀ i, (M i).evenDim = p} {hq : ∀ i, (M i).oddDim = q}
  {T : Supermanifold.{u}}

/-- The inclusion of a summand. -/
def disjointUnionIncl (i : ι) : Hom (M i) (disjointUnion M hp hq) where
  toContinuousMap := toSigma M i
  pullback := disjointUnionProj M i
  pullback_restrict _ _ := rfl

theorem isOpenEmbeddingOn_disjointUnionIncl (i : ι) :
    (disjointUnionIncl i : Hom (M i) (disjointUnion M hp hq)).IsOpenEmbeddingOn ⊤ :=
  Hom.isOpenEmbeddingOn_of_bijective (IsOpenEmbedding.sigmaMk (σ := fun i => (M i).space))
    fun _ hV => bijective_disjointUnionProj M i hV

/-- The morphism from the disjoint union that is `f i` on the summand `M i`. -/
def disjointUnionDesc (f : ∀ i, Hom (M i) T) : Hom (disjointUnion M hp hq) T where
  toContinuousMap := ⟨fun x : Σ i, (M i).space => f x.1 x.2,
    continuous_sigma fun i => (f i).toContinuousMap.continuous⟩
  pullback V := .pi fun i => (f i).pullback V
  pullback_restrict h a := funext fun i => (f i).pullback_restrict h a

theorem disjointUnionDesc_comp_disjointUnionIncl (f : ∀ i, Hom (M i) T) (i : ι) :
    (disjointUnionDesc f : Hom (disjointUnion M hp hq) T).comp (disjointUnionIncl i) = f i :=
  rfl

/-- Morphisms from the disjoint union are determined by their restrictions to the summands. -/
theorem disjointUnion_hom_ext {f g : Hom (disjointUnion M hp hq) T}
    (h : ∀ i, f.comp (disjointUnionIncl i) = g.comp (disjointUnionIncl i)) : f = g :=
  Hom.ext_of_pullback (ContinuousMap.ext fun x : Σ i, (M i).space =>
    congrArg (fun k : Hom (M x.1) T => k x.2) (h x.1))
    fun V a => funext fun i => Hom.pullback_congr (h i) V a

end Supermanifold

end
