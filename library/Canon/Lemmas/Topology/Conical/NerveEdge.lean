/-
Vertices and edges of the coherent nerves of singular manifolds and basics.
-/
import Canon.Topology.Stratified.Conical.BasicsNerve
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.OverSlice
import Canon.Lemmas.Topology.Conical.OneStratumExamples

/-!
# Vertices and edges of the nerves of singular manifolds and basics

An open embedding gives an edge of the nerve, and an edge of the nerve gives an open embedding of
the source in the target, so that the strata of the source of an edge are no more than those of
its target.

## Main results

* `Topology.snglrNerve.exists_edge`, `Topology.bscNerve.exists_edge`: edges from morphisms.
* `Topology.bscNerve.nonempty_hom`, `Topology.snglrNerve.nonempty_hom`: morphisms from edges.
* `Topology.snglrNerve.exists_over`: objects of the slice from morphisms.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace Topology

/-- The vertex of a singular manifold is its chain of length zero. -/
theorem snglrNerve.ofNerve_mk₀ (X : SnglrInfty) :
    (CoherentNerve.ofNerve SnglrInfty).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      snglrNerve.vertex X := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  ext d σ
  apply Subtype.ext
  funext z
  rfl

/-- The vertex of a singular manifold is that manifold. -/
theorem snglrNerve.space_vertex (X : SnglrInfty) :
    snglrNerve.space (snglrNerve.vertex X) = X.space :=
  rfl

/-- A vertex is determined by its singular manifold. -/
theorem snglrNerve.vertex_space (s : snglrNerve _⦋0⦌) :
    snglrNerve.vertex (snglrNerve.space s) = s := by
  have hid : ∀ (S : snglrNerve _⦋0⦌) (i : SimplicialThickening (ULift.{0} (Fin 1))) (d : SimplexCategoryᵒᵖ)
      (σ : (i ⟶[SSet] i).obj d),
      (S.map i i).app d σ = CoherentNerve.constSimplex (P := S.obj i) (Q := S.obj i) (𝟙 _) d :=
    fun S i d σ => (CoherentNerve.map_app_eq_constSimplex S (𝟙 i)
      (fun p => SimplicialThickening.hom_ext i i p _ fun t => by
        obtain rfl : t = i.as := Subsingleton.elim _ _
        exact ⟨fun _ => by simp [SimplicialThickening.id_I],
          fun _ => SimplicialThickening.Path.left p⟩) d σ).trans
      (congrArg (CoherentNerve.constSimplex · d) ((CoherentNerve.underlying S).map_id i))
  have : Subsingleton (Fin ((unop (op ⦋0⦌)).len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by rw [Subsingleton.elim i 0]; rfl) fun i j => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Category.comp_id _).trans ?_
  ext d σ
  exact (hid _ _ d σ).trans (hid s _ d σ).symm

/-- A morphism of singular manifolds is an edge from its source to its target. -/
theorem snglrNerve.exists_edge {X Y : SnglrInfty} (f : X ⟶ Y) :
    ∃ e : snglrNerve _⦋1⦌,
      snglrNerve.δ 1 e = snglrNerve.vertex X ∧ snglrNerve.δ 0 e = snglrNerve.vertex Y := by
  refine ⟨(CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f), ?_, ?_⟩
  · rw [← snglrNerve.ofNerve_mk₀]
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  · rw [← snglrNerve.ofNerve_mk₀]
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))

/-- A morphism of basics is an edge from its source to its target. -/
theorem bscNerve.exists_edge {X Y : BscInfty} (f : X ⟶ Y) :
    ∃ e : bscNerve _⦋1⦌, bscNerve.space (bscNerve.δ 1 e) = X.toSnglr.space ∧
      bscNerve.space (bscNerve.δ 0 e) = Y.toSnglr.space :=
  ⟨(CoherentNerve.ofNerve BscInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f), rfl, rfl⟩

/-- Between the vertices of a simplex there are morphisms in the direction of the order. -/
theorem bscNerve.nonempty_hom {m : ℕ} (τ : bscNerve _⦋m⦌) {v w : ⦋0⦌ ⟶ ⦋m⦌}
    (h : v.toOrderHom 0 ≤ w.toOrderHom 0) :
    ∃ f : (Fin 0 → ℝ) × (bscNerve.space (bscNerve.map v.op τ)).carrier →
        (bscNerve.space (bscNerve.map w.op τ)).carrier,
      IsOpenEmbeddingFamily (Fin 0 → ℝ) f :=
  let g := (CoherentNerve.underlying τ).map
    (CoherentNerve.edgePath (ULift.up (v.toOrderHom 0)) (ULift.up (w.toOrderHom 0)) h)
  ⟨_, g.2⟩

/-- A basic which is the source of a member of a family into a space with one stratum has one
stratum. -/
theorem subsingleton_range_strat_of_isBasic {X Y : ConicallySmoothStratifiedSpace}
    (hX : X.IsBasic) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f)
    (h : (Set.range Y.toStratifiedSpace.strat).Subsingleton) :
    (Set.range X.toStratifiedSpace.strat).Subsingleton :=
  letI : TopologicalSpace (X.toStratifiedSpace.poset) := ⊥
  haveI : DiscreteTopology (X.toStratifiedSpace.poset) := ⟨rfl⟩
  ((Conical.range_subsingleton_of_isBasic hX (f := fun x =>
    WithUpper.ofUpper (X.toStratifiedSpace.strat x))
    ((hf.isLocallyConstant_strat h).comp WithUpper.ofUpper).continuous).image
      WithUpper.toUpper).anti (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)

/-- The source of an open embedding has at most the strata of the target. -/
theorem subsingleton_range_strat {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothOpenEmbedding f)
    (h : (Set.range Y.toStratifiedSpace.strat).Subsingleton) :
    (Set.range X.toStratifiedSpace.strat).Subsingleton := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact le_antisymm (hf.1.2.2.1 x y (h ⟨f x, rfl⟩ ⟨f y, rfl⟩).le)
    (hf.1.2.2.1 y x (h ⟨f y, rfl⟩ ⟨f x, rfl⟩).le)

/-- Between the vertices of a simplex of singular manifolds there are morphisms in the direction of
the order. -/
theorem snglrNerve.nonempty_hom {m : ℕ} (τ : snglrNerve _⦋m⦌) {v w : ⦋0⦌ ⟶ ⦋m⦌}
    (h : v.toOrderHom 0 ≤ w.toOrderHom 0) :
    Nonempty (Quiver.Hom (V := SnglrInfty) (snglrNerve.space (snglrNerve.map v.op τ))
      (snglrNerve.space (snglrNerve.map w.op τ))) :=
  ⟨(CoherentNerve.underlying τ).map
    (CoherentNerve.edgePath (ULift.up (v.toOrderHom 0)) (ULift.up (w.toOrderHom 0)) h)⟩

/-- An edge into the vertex of `Z` is an object of the slice over it. -/
theorem snglrNerve.exists_over {X Z : SnglrInfty} (f : X ⟶ Z) :
    ∃ s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌,
      (InfinityCat.altSliceOver.forget _).app (op ⦋0⦌) s = snglrNerve.vertex X := by
  obtain ⟨e, h₁, h₀⟩ := snglrNerve.exists_edge f
  refine ⟨⟨(snd _ _ ≫ SSet.yonedaEquiv.symm e, SSet.yonedaEquiv.symm (snglrNerve.vertex X)),
    ?_, ?_⟩, Equiv.apply_symm_apply _ _⟩
  · ext d ⟨x, y⟩
    change snglrNerve.map _ e = snglrNerve.map _ (snglrNerve.vertex X)
    rw [← h₁]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    obtain ⟨x⟩ := x
    change (0 : Fin 2) = Fin.succAbove 1 (x.toOrderHom a)
    rw [Subsingleton.elim (α := Fin 1) (x.toOrderHom a) 0]
    rfl
  · ext d ⟨x, y⟩
    change snglrNerve.map _ e = snglrNerve.map _ (snglrNerve.vertex Z)
    rw [← h₀]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3

end Topology
