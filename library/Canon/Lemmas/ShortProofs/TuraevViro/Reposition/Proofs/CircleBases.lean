/-
The labels of the first sides of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Labelled

/-!
# The first sides of the discs by labels

The first side of a disc starts at the marked point and runs along its circle in the sense of the
surface.  A triangulated cobordism carries it to the first side on its other end, so a circle map
between two triangulations that are ends of cobordisms from a third carries first sides to first
sides.  In a triangulation made by a slide the first sides have their old labels.

## Main results

* `base_eq_of_isCircleMap`: circle maps carry first sides to first sides.
* `base_labels_of_isCircleMap`: their labels, when the map keeps them.
* `base_labels_of_samePoints`, `base_labels_of_rim`: **their labels after a slide.**
-/

open CategoryTheory hiding SimpleClass
open StringNet PreAbstractSimplicialComplex
open Set Function TuraevViro TuraevViro.Excision BordismB TriangulationB AbstractSimplicialComplex
open SurfaceTriangulation
open scoped Manifold

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' S₀ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}

/-- The ends of the first side of a disc are on the circles. -/
theorem onCircles_base (T : SurfaceTriangulation reversed S p) (i : ι) :
    T.OnCircles {(T.closure.base.1 (Sum.inr i)).1.1} ∧
      T.OnCircles {(T.closure.base.1 (Sum.inr i)).1.2} := by
  obtain ⟨x, y, hxy, hpos⟩ := (onCircles_pair_iff (T.closure.base.1 (Sum.inr i))).2
    (Or.inl ⟨i, T.closure.base.2 (Sum.inr i)⟩)
  exact ⟨hxy.onCircles_singleton (hpos _ (by simp)), hxy.onCircles_singleton (hpos _ (by simp))⟩

/-- A cobordism carries first sides to first sides. -/
theorem base_eq_of_cobordism {W : TwoBordism S S'} (K : CobordismTriangulation W T T')
    (hφ : IsCircleMap T T' φ) (i : ι) :
    (T'.closure.base.1 (Sum.inr i)).1 =
      (φ (T.closure.base.1 (Sum.inr i)).1.1, φ (T.closure.base.1 (Sum.inr i)).1.2) := by
  have : Nonempty (Fin T'.triangulation.numVertices) := ⟨(T'.closure.base.1 (Sum.inr i)).1.1⟩
  obtain ⟨ψ, hψ, hKψ⟩ := K.exists_isCircleMap
  obtain ⟨h₁, h₂⟩ := onCircles_base T i
  have h := congrArg List.head? (K.relative.disc_sides i)
  simp only [List.head?_map, head?_walk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  rw [hφ.eqOn hψ h₁, hφ.eqOn hψ h₂]
  exact Prod.ext (K.relative.target_strictMono.injective (h.1.symm.trans (hKψ _ h₁).symm))
    (K.relative.target_strictMono.injective (h.2.symm.trans (hKψ _ h₂).symm))

/-- **A circle map carries first sides to first sides** between ends of cobordisms from one
surface. -/
theorem base_eq_of_isCircleMap {W : TwoBordism S₀ S} {W' : TwoBordism S₀ S'}
    (K : CobordismTriangulation W T₀ T) (K' : CobordismTriangulation W' T₀ T')
    (hφ : IsCircleMap T T' φ) (i : ι) :
    (T'.closure.base.1 (Sum.inr i)).1 =
      (φ (T.closure.base.1 (Sum.inr i)).1.1, φ (T.closure.base.1 (Sum.inr i)).1.2) := by
  have : Nonempty (Fin T.triangulation.numVertices) := ⟨(T.closure.base.1 (Sum.inr i)).1.1⟩
  obtain ⟨φ₀, hφ₀, -⟩ := K.exists_isCircleMap
  rw [base_eq_of_cobordism K hφ₀ i]
  exact base_eq_of_cobordism K' (hφ₀.comp hφ) i

variable {V : Type*} {ρ : Fin T.triangulation.numVertices → V}
  {ρ' : Fin T'.triangulation.numVertices → V}

/-- **The labels of the first sides along a circle map that keeps the labels.** -/
theorem base_labels_of_isCircleMap {W : TwoBordism S₀ S} {W' : TwoBordism S₀ S'}
    (K : CobordismTriangulation W T₀ T) (K' : CobordismTriangulation W' T₀ T')
    (hφ : IsCircleMap T T' φ) (hlab : ∀ x, T.OnCircles {x} → ρ' (φ x) = ρ x) (i : ι) :
    (ρ' (T'.closure.base.1 (Sum.inr i)).1.1, ρ' (T'.closure.base.1 (Sum.inr i)).1.2) =
      (ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2) := by
  rw [base_eq_of_isCircleMap K K' hφ i]
  exact Prod.ext (hlab _ (onCircles_base T i).1) (hlab _ (onCircles_base T i).2)

section Slide

variable [LinearOrder V] {T' : SurfaceTriangulation reversed S p}
  {ρ' : Fin T'.triangulation.numVertices → V}

/-- A vertex on the circles has the point of the vertex with its label, when this is one of two
labels of a kept edge. -/
private theorem eq_of_samePoints {E : Set (Finset V)}
    (hsame : SamePoints T.triangulation T'.triangulation ρ ρ' E)
    {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (hφ : IsCircleMap T T' φ) {x y : Fin T.triangulation.numVertices} (hx : T.OnCircles {x})
    (hE : {ρ x, ρ y} ∈ E) (hx' : ρ x ∈ range ρ') (hy' : ρ y ∈ range ρ') : ρ' (φ x) = ρ x := by
  obtain ⟨x', hx'⟩ := hx'
  obtain ⟨y', hy'⟩ := hy'
  have h0 : ∀ {n : ℕ} (a b : Fin n),
      stdSimplex.map ![a, b] (stdSimplex.vertex (S := ℝ) 0) = stdSimplex.vertex a := fun a b => by
    rw [stdSimplex.map_vertex]
    rfl
  obtain ⟨c, hz, he⟩ := exists_isCirclePoint_of_onCircles hx (stdSimplex.vertex x) fun v hv =>
    Pi.single_eq_of_ne (by simpa using hv) _
  obtain ⟨hz₂, he₂⟩ := hφ.2 _ _ ⟨hz, he⟩
  have hmem : ∀ (U : TriangulationB S.carrier) (a : Fin U.numVertices),
      ((stdSimplex.vertex a : stdSimplex ℝ (Fin U.numVertices)) : Fin U.numVertices → ℝ) ∈
        U.complex.stdRealization := fun U a =>
    mem_iUnion₂.2 ⟨{a}, U.singleton_mem a, (stdSimplex.vertex a).2, fun v hv =>
      Pi.single_eq_of_ne (by simpa using hv) _⟩
  have hxy : (stdSimplex.map ![x, y] (stdSimplex.vertex 0) :
      Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization := by
    rw [h0]; exact hmem _ x
  have hxy' : (stdSimplex.map ![x', y'] (stdSimplex.vertex 0) :
      Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization := by
    rw [h0]; exact hmem _ x'
  have hpt := hsame x y x' y' hx'.symm hy'.symm hE _ hxy hxy'
  have hcirc : T'.IsCirclePoint (stdSimplex.vertex x') c := by
    refine ⟨hmem _ x', ?_⟩
    have e₁ : T.triangulation.toHomeomorph ⟨_, hxy⟩ = S.outCollar (⟨0, le_rfl⟩, c) :=
      (congrArg T.triangulation.toHomeomorph
        (Subtype.ext (congrArg DFunLike.coe (h0 x y)))).trans he
    exact (congrArg T'.triangulation.toHomeomorph
      (Subtype.ext (congrArg DFunLike.coe (h0 x' y').symm))).trans (hpt.symm.trans e₁)
  have e : stdSimplex.map φ (stdSimplex.vertex (S := ℝ) x) = stdSimplex.vertex x' :=
    (IsCirclePoint.unique ⟨hz₂, he₂⟩ hcirc)
  rw [stdSimplex.map_vertex] at e
  rw [show φ x = x' by
    by_contra hne
    simpa [Pi.single_apply, hne] using
      congrArg (fun q : stdSimplex ℝ _ => (q : Fin T'.triangulation.numVertices → ℝ) (φ x)) e]
  exact hx'

/-- **The labels of the first sides after a slide**, when each first side is a kept edge whose
labels still occur. -/
theorem base_labels_of_samePoints {W W' : TwoBordism S₀ S}
    (K : CobordismTriangulation W T₀ T) (K' : CobordismTriangulation W' T₀ T')
    {E : Set (Finset V)}
    (hsame : SamePoints T.triangulation T'.triangulation ρ ρ' E)
    (hE : ∀ i, {ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2} ∈ E)
    (hrange : ∀ i, ρ (T.closure.base.1 (Sum.inr i)).1.1 ∈ range ρ' ∧
      ρ (T.closure.base.1 (Sum.inr i)).1.2 ∈ range ρ') (i : ι) :
    (ρ' (T'.closure.base.1 (Sum.inr i)).1.1, ρ' (T'.closure.base.1 (Sum.inr i)).1.2) =
      (ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2) := by
  have : Nonempty (Fin T₀.triangulation.numVertices) := ⟨(T₀.closure.base.1 (Sum.inr i)).1.1⟩
  have : Nonempty (Fin T.triangulation.numVertices) := ⟨(T.closure.base.1 (Sum.inr i)).1.1⟩
  have : Nonempty (Fin T'.triangulation.numVertices) := ⟨(T'.closure.base.1 (Sum.inr i)).1.1⟩
  obtain ⟨φ₀, hφ₀, -⟩ := K.exists_isCircleMap
  obtain ⟨ψ, hψ, -⟩ := hφ₀.exists_inverse
  obtain ⟨φ₁, hφ₁, -⟩ := K'.exists_isCircleMap
  have hφ := hψ.comp hφ₁
  obtain ⟨h₁, h₂⟩ := onCircles_base T i
  rw [base_eq_of_isCircleMap K K' hφ i]
  refine Prod.ext (eq_of_samePoints hsame hφ h₁ (hE i) (hrange i).1 (hrange i).2)
    (eq_of_samePoints hsame hφ h₂ ?_ (hrange i).2 (hrange i).1)
  rw [Finset.pair_comm]
  exact hE i

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y : ι → Center C}
  {Rm κ : Type} {Sh : BandShape C Rm κ} {idx : κ → ι} {jV : Rm → V × V}
  {pair : Rm → Rm} {b₀ : Rm} {Tr : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}

/-- **The labels of the first sides after a slide**, read on the rim of a band: the sides of the
discs keep their labels somewhere. -/
theorem base_labels_of_rim {W W' : TwoBordism S₀ S}
    (K : CobordismTriangulation W T₀ T) (K' : CobordismTriangulation W' T₀ T')
    {E : Set (Finset V)}
    (hsame : SamePoints T.triangulation T'.triangulation ρ ρ' E)
    (hE : ∀ i, {ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2} ∈ E)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y) Γ j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    (hrim : IsSubdividedRim Sh pair b₀ Tr arcs cs segs)
    (hword : ∀ b ∈ segs.flatten, pair b = b → (jV b).1 ∈ range ρ' ∧ (jV b).2 ∈ range ρ') (i : ι) :
    (ρ' (T'.closure.base.1 (Sum.inr i)).1.1, ρ' (T'.closure.base.1 (Sum.inr i)).1.2) =
      (ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2) := by
  refine base_labels_of_samePoints K K' hsame hE (fun i => ?_) i
  obtain ⟨c, hc⟩ := h.exists_disc (Sum.inr i) (Option.some_ne_none _)
  have hhead := congrArg List.head? (h.side_eq c)
  rw [List.head?_map, head?_walk] at hhead
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hhead
  have hbs : b ∈ Sh.side c := List.mem_of_head? hb
  obtain ⟨h₁, h₂⟩ := hword b (hrim.cover b) (hrim.pair_circle c b hbs)
  have hd : T.closure.toMap.flip (j b) = T.closure.base.1 (Sum.inr i) :=
    e.trans (congrArg T.closure.base.1 hc)
  rw [← hd]
  rw [← hj b] at h₁ h₂
  exact ⟨h₂, h₁⟩

end Slide

end ShortProofs.TuraevViroExtended
