/-
The strand of a relative graph that runs from its source to its sink: when the first edge of a
relative graph ends at the sink, its projection to `X` is a loop at the base point, and the class
of this loop in the fundamental group is multiplicative for the stacking product.  This gives an
algebra map from the relative graph algebra to the monoid algebra of the fundamental group with
a zero adjoined.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.StackingClass
import Mathlib.Algebra.MonoidAlgebra.Basic

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace RelGraphRep

variable (f g : RelGraphRep X x₀ n)

/-- The loop of `X` under the first edge of a relative graph whose first edge ends at the sink:
the projection to `X` of the path along this edge, which runs from `(x₀, 0)` to `(x₀, 1)`. -/
def throughLoop (h : f.graph.tgt f.firstEdge = f.t) : Path x₀ x₀ :=
  ((edgePath f.map f.firstEdge).map continuous_fst).cast
    (congrArg Prod.fst
      ((congrArg (fun v ↦ f.map (f.graph.vertex v)) f.src_firstEdge).trans f.map_s)).symm
    (congrArg Prod.fst ((congrArg (fun v ↦ f.map (f.graph.vertex v)) h).trans f.map_t)).symm

/-- The loop `f.throughLoop h` is the projection to `X` of the path along the first edge of `f`. -/
theorem throughLoop_apply (h : f.graph.tgt f.firstEdge = f.t) (t : I) :
    f.throughLoop h t = (f.map (f.graph.cellPoint (.inl f.firstEdge) t)).1 :=
  rfl

open scoped Classical in
/-- The class in the fundamental group of the loop under the first edge of a relative graph, if
this edge ends at the sink of the graph, and `0` otherwise. -/
def throughClass : WithZero (FundamentalGroup.Concat X x₀) :=
  if h : f.graph.tgt f.firstEdge = f.t then
    ((FundamentalGroup.Concat.mk (f.throughLoop h) : FundamentalGroup.Concat X x₀) :
      WithZero (FundamentalGroup.Concat X x₀))
  else 0

variable {f g} in
/-- Relative graphs with the same class have the same class of the loop under the first edge. -/
theorem throughClass_eq_of_rel (φ : Iso f.graph g.graph)
    (H : (g.map.comp φ.realize).HomotopicRel f.map {f.graph.vertex f.s, f.graph.vertex f.t}) :
    f.throughClass = g.throughClass := by
  classical
  obtain ⟨F⟩ := H
  have ht : φ.V f.t = g.t := iso_t φ
  have he : φ.E f.firstEdge = g.firstEdge := iso_firstEdge φ
  have htgt : g.graph.tgt g.firstEdge = g.t ↔ f.graph.tgt f.firstEdge = f.t := by
    rw [← he, φ.tgt_comm, ← ht]
    exact φ.V.injective.eq_iff
  unfold throughClass
  by_cases hf : f.graph.tgt f.firstEdge = f.t
  · have hg := htgt.2 hf
    rw [dif_pos hf, dif_pos hg]
    have h0 : ∀ t, (F (0, f.graph.cellPoint (.inl f.firstEdge) t)).1 = g.throughLoop hg t := by
      intro t
      rw [F.apply_zero, throughLoop_apply, ← he]
      rfl
    have hmem : ∀ t ∈ ({0, 1} : Set I), f.graph.cellPoint (.inl f.firstEdge) t ∈
        ({f.graph.vertex f.s, f.graph.vertex f.t} : Set f.graph.Realization) := by
      rintro t (rfl | rfl)
      · exact Or.inl ((Quot.sound (Glue.src _)).trans (congrArg f.graph.vertex f.src_firstEdge))
      · exact Or.inr ((Quot.sound (Glue.tgt _)).trans (congrArg f.graph.vertex hf))
    have hH : (g.throughLoop hg).Homotopic (f.throughLoop hf) := by
      refine ⟨⟨⟨⟨fun x : I × I ↦ (F (x.1, f.graph.cellPoint (.inl f.firstEdge) x.2)).1,
        continuous_fst.comp (F.continuous.comp (continuous_fst.prodMk
          ((continuous_cellPoint _).comp continuous_snd)))⟩, h0, ?_⟩, ?_⟩⟩
      · intro t
        change (F (1, f.graph.cellPoint (.inl f.firstEdge) t)).1 = f.throughLoop hf t
        rw [F.apply_one]
        rfl
      · intro τ t ht
        change (F (τ, f.graph.cellPoint (.inl f.firstEdge) t)).1 = g.throughLoop hg t
        rw [← h0 t, F.eq_fst τ (hmem t ht), F.eq_fst 0 (hmem t ht)]
    exact congrArg (fun c ↦ ((MulOpposite.op (FundamentalGroup.fromPath c) :
      FundamentalGroup.Concat X x₀) : WithZero (FundamentalGroup.Concat X x₀)))
        (Quotient.sound hH).symm
  · rw [dif_neg hf, dif_neg fun hg ↦ hf (htgt.1 hg)]

/-- The first edge of the stacking product is the first edge of the first graph. -/
theorem firstEdge_stack : (f.stack g).firstEdge = ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩ :=
  (eq_firstEdge (f := f.stack g) (e := ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩)
    (Subtype.ext (congrArg Sum.inl f.src_firstEdge))).symm

/-- The class of the loop under the first edge is multiplicative for the stacking product: the
first edge of the stacking product ends at the sink exactly when the first edges of the two
graphs do, and then it runs along the first edge of the first graph and then along the first
edge of the second. -/
theorem throughClass_stack : (f.stack g).throughClass = f.throughClass * g.throughClass := by
  classical
  have hfirst := f.firstEdge_stack g
  unfold throughClass
  by_cases hf : f.graph.tgt f.firstEdge = f.t
  · have hfl : f.firstEdge = f.lastEdge := eq_lastEdge hf
    by_cases hg : g.graph.tgt g.firstEdge = g.t
    · have hst : (f.stack g).graph.tgt (f.stack g).firstEdge = (f.stack g).t := by
        rw [hfirst]
        refine Subtype.ext ?_
        change f.endVertex g true (f.stackEdge g true ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩) =
          .inr g.t
        rw [f.stackEdge_true_of_eq g (congrArg Sum.inl hfl)]
        exact congrArg Sum.inr hg
      rw [dif_pos hf, dif_pos hg, dif_pos hst, ← WithZero.coe_mul,
        FundamentalGroup.Concat.mk_mul_mk]
      refine congrArg _ (congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t ↦ ?_)))
      rw [throughLoop_apply, hfirst]
      change (f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g)
        ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩ t).1 = _
      unfold joinEdgeMap
      rw [if_pos (congrArg Sum.inl hfl)]
      unfold joinPath
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rw [throughLoop_apply, hfl]
        rfl
      · rfl
    · have hst : ¬ (f.stack g).graph.tgt (f.stack g).firstEdge = (f.stack g).t := by
        rw [hfirst]
        intro h
        have h' : f.endVertex g true (f.stackEdge g true ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩) =
          .inr g.t := congrArg Subtype.val h
        rw [f.stackEdge_true_of_eq g (congrArg Sum.inl hfl)] at h'
        exact hg (Sum.inr_injective h')
      rw [dif_pos hf, dif_neg hg, dif_neg hst, mul_zero]
  · have hst : ¬ (f.stack g).graph.tgt (f.stack g).firstEdge = (f.stack g).t := by
      rw [hfirst]
      intro h
      have h' : f.endVertex g true (f.stackEdge g true ⟨.inl f.firstEdge, Sum.inl_ne_inr⟩) =
        .inr g.t := congrArg Subtype.val h
      rw [f.stackEdge_true_of_ne g fun h'' ↦ hf (by
        rw [Sum.inl_injective h'']
        exact f.tgt_lastEdge)] at h'
      exact Sum.inl_ne_inr h'
    rw [dif_neg hf, dif_neg hst, zero_mul]

variable {f} in
/-- The class of the loop under the first edge is `0` for a relative graph whose first edge has a
number at its end: this edge does not end at the sink. -/
theorem throughClass_eq_zero_of_firstIndex {k : ℕ} (h : f.firstIndex = some k) :
    f.throughClass = 0 := by
  classical
  unfold throughClass
  refine dif_neg fun ht ↦ ?_
  rw [firstIndex, if_pos ht] at h
  exact absurd h (Option.some_ne_none k).symm

end RelGraphRep

namespace RelGraphIn

/-- The class in the fundamental group of the loop under the first edge of a relative graph, if
this edge ends at the sink, and `0` otherwise, as a function of the class of the graph. -/
def throughClass (c : RelGraphIn X x₀ n) : WithZero (FundamentalGroup.Concat X x₀) :=
  Quot.lift RelGraphRep.throughClass (fun _ _ ⟨φ, H⟩ ↦ RelGraphRep.throughClass_eq_of_rel φ H) c

/-- The class `throughClass` of the stacking product of two classes of relative graphs is the
product of their classes. -/
theorem throughClass_stack (c d : RelGraphIn X x₀ n) :
    (c.stack d).throughClass = c.throughClass * d.throughClass := by
  induction c using Quot.ind with
  | mk f =>
    induction d using Quot.ind with
    | mk g => exact f.throughClass_stack g

/-- The loop under the single edge along the class `γ` has the class `γ`. -/
theorem throughClass_edgeGraph (γ : FundamentalGroup.Concat X x₀) :
    (edgeGraph n γ).throughClass = (γ : WithZero (FundamentalGroup.Concat X x₀)) := by
  classical
  change RelGraphRep.throughClass _ = _
  unfold RelGraphRep.throughClass
  exact (dif_pos rfl).trans (congrArg (fun c ↦ ((MulOpposite.op (FundamentalGroup.fromPath c) :
    FundamentalGroup.Concat X x₀) : WithZero (FundamentalGroup.Concat X x₀)))
      (Quotient.out_eq (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop)))

end RelGraphIn

/-- The algebra map from the relative graph algebra to the monoid algebra of the fundamental group
with a zero adjoined that sends the class of a relative graph to the class of the loop under its
first edge, if this edge ends at the sink of the graph, and to the adjoined zero otherwise. -/
def throughHom (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) : RelGraphAlgebra X R n x₀ →ₐ[R]
    MonoidAlgebra R (WithZero (FundamentalGroup.Concat X x₀)) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun c : RelGraphIn X x₀ n ↦
    MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀)) c.throughClass, by
    have hι : ∀ c : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun c : RelGraphIn X x₀ n ↦
          MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀)) c.throughClass)
            (FreeAlgebra.ι R c) =
          MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀)) c.throughClass :=
      fun c ↦ FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans ((congrArg _ ((congrArg RelGraphIn.throughClass
        (RelGraphIn.mk_eq_stack_of_isStackingOf hst)).trans
          (RelGraphIn.throughClass_stack _ _))).trans ((map_mul (MonoidAlgebra.of R _) _ _).trans
            ((congrArg₂ (· * ·) (hι _) (hι _)).symm.trans (map_mul (FreeAlgebra.lift R _) _ _).symm)))
    · exact (hι _).trans ((congrArg _ (RelGraphIn.throughClass_edgeGraph _)).trans
        ((map_one (MonoidAlgebra.of R _)).trans (map_one (FreeAlgebra.lift R _)).symm))⟩

/-- The algebra map `throughHom R n x₀` sends the generator of a class `c` of relative graphs to the
basis element of `c.throughClass`. -/
theorem throughHom_of (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    throughHom R n x₀ (RelGraphAlgebra.of X R n x₀ c) =
      MonoidAlgebra.of R (WithZero (FundamentalGroup.Concat X x₀)) c.throughClass := by
  rw [throughHom, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

end Skein

end
