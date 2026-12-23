import Canon.Topology.Stratified.Tangential
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The orientation obstruction to a homotopy lift

The sign of the determinant is constant on the components of the space of injective
endomorphisms of `ℝⁿ`. Hence, if the loops of a tangential structure all preserve orientation, so
do the loops of every tangent functor that lifts along it up to homotopy.
-/

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
open scoped unitInterval

namespace VectInj

/-- An injective endomorphism of `ℝⁿ` has non-zero determinant. -/
theorem det_ne_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : Function.Injective f) : LinearMap.det f.toLinearMap ≠ 0 := by
  have h := (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo f.toLinearMap hf)).ne_zero
  exact h

/-- The determinant is continuous on the endomorphisms of `ℝⁿ`. -/
theorem continuous_det (n : ℕ) :
    Continuous fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      LinearMap.det f.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  simp only [← LinearMap.det_toMatrix b]
  have : Continuous fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      LinearMap.toMatrix b b f.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  exact this.matrix_det

/-- Along a path of injective endomorphisms the sign of the determinant does not change. -/
theorem det_pos_congr {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {n : ℕ}
    (p : C(Z, {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) //
      Function.Injective f})) (a b : Z) :
    0 < LinearMap.det (p a).1.toLinearMap ↔ 0 < LinearMap.det (p b).1.toLinearMap := by
  have hc : Continuous fun z => LinearMap.det (p z).1.toLinearMap :=
    (continuous_det n).comp (continuous_subtype_val.comp p.continuous)
  have key : ∀ a b : Z, 0 < LinearMap.det (p a).1.toLinearMap →
      0 < LinearMap.det (p b).1.toLinearMap := by
    intro a b h
    by_contra hn
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, not_lt.1 hn⟩ ⟨a, h.le⟩
    exact det_ne_zero (p z).2 hz
  exact ⟨key a b, key b a⟩

/-- A vertex of the endomorphisms of `ℝⁿ` preserves orientation. -/
def VertexPos {V : VectInj.Simplicial} (v : (V ⟶[SSet.{0}] V) _⦋0⦌) : Prop :=
  0 < LinearMap.det (TopCat.toSSetObjEquiv ((show VectInj from V) ⟶[TopCat.{0}]
    (show VectInj from V)) (op ⦋0⦌) v default).1.toLinearMap

/-- Two vertices joined by an edge preserve orientation together. -/
theorem vertexPos_congr {V : VectInj.Simplicial} {x₀ x₁ : (V ⟶[SSet.{0}] V) _⦋0⦌}
    (e : SSet.Edge x₀ x₁) : VertexPos x₀ ↔ VertexPos x₁ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have key : ∀ (i : Fin 2) (x : (V ⟶[SSet.{0}] V) _⦋0⦌),
      (V ⟶[SSet.{0}] V).map (SimplexCategory.δ i).op e.edge = x →
      ∃ z : stdSimplex ℝ (Fin 2), VertexPos x ↔
        0 < LinearMap.det (TopCat.toSSetObjEquiv ((show VectInj from V) ⟶[TopCat.{0}]
          (show VectInj from V)) (op ⦋1⦌) e.edge z).1.toLinearMap := by
    intro i x hx
    exact ⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom default, by subst hx; exact Iff.rfl⟩
  obtain ⟨z₀, h₀⟩ := key 1 x₀ e.src_eq
  obtain ⟨z₁, h₁⟩ := key 0 x₁ e.tgt_eq
  exact h₀.trans ((det_pos_congr (n := (show VectInj from V).dim)
    (TopCat.toSSetObjEquiv ((show VectInj from V) ⟶[TopCat.{0}]
      (show VectInj from V)) (op ⦋1⦌) e.edge) z₀ z₁).trans h₁.symm)

/-- A vertex of `Sing X × Sing Y` is a pair of vertices. -/
theorem vertexPair_μ {X Y : TopCat.{0}} (a : (TopCat.toSSet.obj X) _⦋0⦌)
    (b : (TopCat.toSSet.obj Y) _⦋0⦌) :
    TopCat.toSSetObjEquiv _ (op ⦋0⦌)
        ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app (op ⦋0⦌) (a, b)) default =
      (TopCat.toSSetObjEquiv _ (op ⦋0⦌) a default, TopCat.toSSetObjEquiv _ (op ⦋0⦌) b default) := by
  have h1 := congrArg (fun k => TopCat.toSSetObjEquiv _ (op ⦋0⦌) (k.app (op ⦋0⦌) (a, b)) default)
    (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
  have h2 := congrArg (fun k => TopCat.toSSetObjEquiv _ (op ⦋0⦌) (k.app (op ⦋0⦌) (a, b)) default)
    (Functor.Monoidal.μ_snd TopCat.toSSet X Y)
  exact Prod.ext h1 h2

/-- In `Vectinj` the composite of two vertices is the composite of their linear maps. -/
theorem vertexMap_eComp {U U' : SSet.{0}} {P Q R : VectInj.Simplicial}
    (f : U ⟶ (P ⟶[SSet.{0}] Q)) (g : U' ⟶ (Q ⟶[SSet.{0}] R)) (x : (U ⊗ U') _⦋0⦌) :
    (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from R)) (op ⦋0⦌)
      (((f ⊗ₘ g) ≫ eComp SSet.{0} P Q R).app (op ⦋0⦌) x) default).1 =
      (TopCat.toSSetObjEquiv ((show VectInj from Q) ⟶[TopCat.{0}] (show VectInj from R)) (op ⦋0⦌)
        (g.app _ x.2) default).1.comp
      (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from Q)) (op ⦋0⦌)
        (f.app _ x.1) default).1 :=
  congrArg (fun p => p.2.1.comp p.1.1) (vertexPair_μ (f.app _ x.1) (g.app _ x.2))

/-- Conjugating by an injective map between spaces of equal dimension preserves orientation. -/
theorem det_pos_of_comm {m n : ℕ} (hmn : m = n)
    {b : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hb : Function.Injective b)
    {g : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : b.comp g = k.comp b) (hg : 0 < LinearMap.det g.toLinearMap) :
    0 < LinearMap.det k.toLinearMap := by
  subst hmn
  let e := LinearEquiv.ofInjectiveEndo b.toLinearMap hb
  have hk : k.toLinearMap = e.toLinearMap.comp (g.toLinearMap.comp e.symm.toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    have hv := congrArg (fun q => q (e.symm v)) h
    simp only [ContinuousLinearMap.comp_apply] at hv
    have he : b (e.symm v) = v := e.apply_symm_apply v
    rw [he] at hv
    exact hv.symm
  rw [hk, LinearMap.det_conj]
  exact hg

end VectInj

namespace TangentialStructure

open VectInj

/-- A map of simplicial sets that is a weak equivalence meets every component. -/
theorem exists_π₀_mk_eq {X Y : SSet.{0}} {f : X ⟶ Y} (hf : SSet.IsWeakEquivalence f)
    (y : Y _⦋0⦌) : ∃ x : X _⦋0⦌, SSet.π₀.mk (f.app _ x) = SSet.π₀.mk y := by
  classical
  by_contra hn
  let g : SSet.π₀ Y → Bool := fun c => decide (c = SSet.π₀.mk y)
  let φ : Y ⟶ HigherCat.discrete.obj Bool := HigherCat.discreteHomEquiv.symm g
  let ψ : Y ⟶ HigherCat.discrete.obj Bool := HigherCat.discreteHomEquiv.symm fun _ => false
  have hfφ : f ≫ φ = f ≫ ψ := by
    apply HigherCat.discreteHomEquiv.injective
    funext c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [HigherCat.discreteHomEquiv_comp, Function.comp_apply, SSet.mapπ₀_mk, φ, ψ,
      Equiv.apply_symm_apply]
    simpa [g] using fun h => hn ⟨x, h⟩
  have h := (hf (HigherCat.discrete.obj Bool)).2 φ ψ (hfφ ▸ .refl _)
  have he : φ = ψ := by
    clear hfφ hn
    generalize φ = a, ψ = b at h
    induction h with
    | rel a b H => exact H.elim HigherCat.eq_of_homotopy_discrete
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hy := congrFun (congrArg HigherCat.discreteHomEquiv he) (SSet.π₀.mk y)
  simp only [φ, ψ, Equiv.apply_symm_apply] at hy
  simp [g] at hy

variable {τ : TangentialStructure} {E : Type} [EnrichedCategory SSet.{0} E]
  {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}

/-- Every object of `E` has the dimension of an object of the source of a lift. -/
theorem Lift.exists_source_dim (L : Lift τ T) (X : E) :
    ∃ x : L.source, (T.obj (L.proj.obj x)).dim = (T.obj X).dim := by
  obtain ⟨(x : L.source), ⟨e⟩⟩ := L.isDwyerKanEquivalence_proj.essSurj.mem_essImage X
  obtain ⟨u, -⟩ := SSet.π₀.mk_surjective e.hom
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective e.inv
  let b := TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map (L.proj.obj x) X).app _ u) default
  let c := TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map X (L.proj.obj x)).app _ v) default
  have hb := LinearMap.finrank_le_finrank_of_injective (f := b.1.toLinearMap) b.2
  have hc := LinearMap.finrank_le_finrank_of_injective (f := c.1.toLinearMap) c.2
  simp only [finrank_euclideanSpace_fin] at hb hc
  exact ⟨x, le_antisymm hb hc⟩

/-- If the loops of `τ` preserve orientation, a lift makes the loops of `E` do so too, at an
object that is alone in its dimension. -/
theorem Lift.vertexPos (L : Lift τ T)
    (hτ : ∀ (a : τ.carrier) (γ : (a ⟶[SSet.{0}] a) _⦋0⦌),
      VertexPos ((τ.toVectInj.map a a).app _ γ))
    (X₀ : E) (hX₀ : ∀ X : E, (T.obj X).dim = (T.obj X₀).dim → X = X₀)
    (w : (X₀ ⟶[SSet.{0}] X₀) _⦋0⦌) : VertexPos ((T.map X₀ X₀).app _ w) := by
  obtain ⟨(x : L.source), ⟨e⟩⟩ := L.isDwyerKanEquivalence_proj.essSurj.mem_essImage X₀
  have hdim : (T.obj (L.proj.obj x)).dim = (T.obj X₀).dim := by
    obtain ⟨u, -⟩ := SSet.π₀.mk_surjective e.hom
    obtain ⟨v, -⟩ := SSet.π₀.mk_surjective e.inv
    let b := TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map (L.proj.obj x) X₀).app _ u) default
    let c := TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map X₀ (L.proj.obj x)).app _ v) default
    have hb := LinearMap.finrank_le_finrank_of_injective (f := b.1.toLinearMap) b.2
    have hc := LinearMap.finrank_le_finrank_of_injective (f := c.1.toLinearMap) c.2
    simp only [finrank_euclideanSpace_fin] at hb hc
    exact le_antisymm hb hc
  obtain rfl := hX₀ _ hdim
  obtain ⟨u, hu⟩ := exists_π₀_mk_eq (L.isDwyerKanEquivalence_proj.isWeakEquivalence x x) w
  have hTu : VertexPos ((T.map _ _).app _ ((L.proj.map x x).app _ u)) := by
    have h₀ : VertexPos (((EnrichedFunctor.comp SSet.{0} L.homotopy (PathObj.eval 0)).map x x).app
        _ u) := by
      have key : ∀ G : EnrichedFunctor SSet.{0} L.source VectInj.Simplicial,
          G = EnrichedFunctor.comp SSet.{0} L.functor τ.toVectInj →
          VertexPos ((G.map x x).app _ u) := by
        rintro G rfl
        exact hτ _ _
      exact key _ L.homotopy_zero
    have : PreconnectedSpace I := inferInstance
    have h₁ : VertexPos (((EnrichedFunctor.comp SSet.{0} L.homotopy (PathObj.eval 1)).map x x).app
        _ u) :=
      (det_pos_congr (TopCat.toSSetObjEquiv (TopCat.of C(I,
        {f : (L.homotopy.obj x).obj.space →L[ℝ] (L.homotopy.obj x).obj.space //
          Function.Injective f})) (op ⦋0⦌) ((L.homotopy.map x x).app _ u) default) 0 1).1 h₀
    let G := EnrichedFunctor.comp SSet.{0} L.homotopy (PathObj.eval 1)
    let S := EnrichedFunctor.comp SSet.{0} L.proj T
    have h := congrArg (fun (k : 𝟙_ SSet.{0} ⊗ (x ⟶[SSet.{0}] x) ⟶
        (G.obj x ⟶[SSet.{0}] S.obj x)) =>
        (TopCat.toSSetObjEquiv _ (op ⦋0⦌) (k.app (op ⦋0⦌) (PUnit.unit, u)) default).1)
      (L.hom.naturality x x)
    have hL := vertexMap_eComp (G.map x x) (L.hom.app x) (u, PUnit.unit)
    have hR := vertexMap_eComp (L.hom.app x) (S.map x x) (PUnit.unit, u)
    exact det_pos_of_comm ((congrArg VectInj.dim (congrArg
        (fun G : EnrichedFunctor SSet.{0} L.source VectInj.Simplicial => G.obj x)
          L.homotopy_zero)).trans (L.dim_eq x))
      (TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((L.hom.app x).app _ PUnit.unit) default).2
      (hL.symm.trans (h.trans hR)) h₁
  let pos : SSet.π₀ (L.proj.obj x ⟶[SSet.{0}] L.proj.obj x) → Prop :=
    SSet.π₀.lift (fun v => VertexPos ((T.map _ _).app _ v))
      (fun _ _ e => propext (vertexPos_congr (e.map (T.map _ _))))
  have := congrArg pos hu
  simp only [pos, SSet.π₀.lift_mk] at this
  exact this ▸ hTu

end TangentialStructure
