import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers

/-!
# Loops cover the pairs of lattices on a chart

On a chart of pairs of lattices the pairs of the lattices of loops are the points of the base with
a graph of a loop and of the fibre with a lattice.  So loops cover them.

## Main definitions and results

* `SatakeTheory.PairChart.loops`: the points of the chart that come from loops.
* `SatakeTheory.PairChart.coversLocus_loops`: they cover the pairs of lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry DerivedGeometry.ClosedSupport
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

namespace SatakeTheory

open OneLabel

/-- **Covers of a locus in a scheme** are covers of one in another, when the points of this come
from the first. -/
theorem CoversLocus.comp_schemePoints {k : Type u} [Field k] {S : ClassicalPrestack k}
    {V W : Over (Spec (.of k))} {Φ : S.toBasedCategory ⥤ᵇ (schemeFunctor V).toBasedCategory}
    {K : Set V.left} {K' : Set W.left} (h : CoversLocus Φ {x | pointRange x ⊆ K}) {i : V ⟶ W}
    (hi : K ⊆ i.left ⁻¹' K')
    (hK : ∀ (R : CommAlgCat.{u} k) [_root_.IsReduced R] (x : (algSpec (.of k)).obj (op R) ⟶ W),
      Set.range x.left ⊆ K' → ∃ y : (algSpec (.of k)).obj (op R) ⟶ V, y ≫ i = x ∧
        Set.range y.left ⊆ K) :
    CoversLocus (Φ.comp (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map i)))
      {x | pointRange x ⊆ K'} where
  mem b hb := by
    rintro _ ⟨t, rfl⟩
    exact hi (h.mem b hb ⟨t, rfl⟩)
  exists_smooth x hx hred p := by
    have : _root_.IsReduced x.1 := hred
    obtain ⟨y, hy, hyK⟩ := hK x.1 x.2 hx
    obtain ⟨b, m, hm⟩ := h.exists_smooth ⟨x.1, y⟩ hyK hred p
    exact ⟨b, ⟨m.1, (congrArg (_ ≫ ·) hy.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ i) m.2))⟩, hm⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a N : ℕ} {V W : Over (Spec (.of k))} (f : V ⟶ graphAmbient ρ a (a + N))
  (g : V ⟶ ρ.latticeAmbient a k) (i : V ⟶ W)

/-- The points of a scheme that come from loops, in another scheme. -/
def loopPointsAlong : (loopPoints f g).toBasedCategory ⥤ᵇ (schemeFunctor W).toBasedCategory :=
  (restrictPointsι _ _ _).comp (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map i))

/-- Along a monomorphism they have the maps of their images. -/
theorem bijective_map_loopPointsAlong [Mono i] {F} (hF : F = loopPointsAlong f g i) (z w) :
    Function.Bijective (F.map : (z ⟶ w) → _) := by
  subst hF
  refine ⟨fun f g h => ?_, fun f => ⟨ObjectProperty.homMk ⟨f.1,
    (cancel_mono i).1 ((Category.assoc _ _ _).trans f.2)⟩, rfl⟩⟩
  have h' := congrArg Subtype.val h
  exact ObjectProperty.hom_ext _ (Subtype.ext h')

namespace PairChart

variable (c : PairChart ρ a N)

/-- The points of a chart that come from loops. -/
def loops : (loopPoints (prod.fst ≫ c.graph)
      (prod.snd : c.base ⨯ ρ.latticeAmbient a k ⟶ _)).toBasedCategory ⥤ᵇ
    (schemeFunctor (c.base ⨯ ρ.latticeAmbient (a + N) k)).toBasedCategory :=
  loopPointsAlong _ _ (prod.map (𝟙 _) c.fibre)

/-- Points of a chart that come from loops have the maps of their images. -/
theorem bijective_map_loops (z w) : Function.Bijective (c.loops.map : (z ⟶ w) → _) :=
  have : Mono c.fibre := Over.mono_of_mono_left _
  bijective_map_loopPointsAlong _ _ (prod.map (𝟙 _) c.fibre) (F := c.loops) rfl z w

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P

/-- **Loops cover the pairs of lattices on a chart.** -/
theorem coversLocus_loops :
    CoversLocus c.loops {x | pointRange x ⊆ c.pairs.left ⁻¹' framedPairLocus ρ a N} := by
  rw [preimage_framedPairLocus hH P c]
  refine (coversLocus_loopPoints hH P _ _).comp_schemePoints (fun x hx => ?_) fun R _ x hx => ?_
  · have e₁ : prod.map (𝟙 _) c.fibre ≫ prod.fst ≫ c.lattice =
        (prod.fst ≫ c.graph) ≫ graphLattice ρ a (a + N) := by
      rw [prod.map_fst_assoc, Category.id_comp, Category.assoc, c.graph_comp]
    refine ⟨(congrArg (fun f => f.left x ∈ (latticeLocus ρ N (a + N) : Set _)) e₁).mpr
      (graphLattice_mem_closure ρ a N ((coe_graphLocus ρ a N).subset hx.1)), _, hx.2,
        congrArg (fun f => f.left x) (prod.map_snd (𝟙 c.base) c.fibre).symm⟩
  · let T := (algSpec (.of k)).obj (op R)
    have : AlgebraicGeometry.IsReduced T.left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of R)))
    obtain ⟨v₀, hv₀⟩ := exists_lift_of_range_subset c.fibre.left (x ≫ prod.snd).left (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, -, hz⟩ := (hx ⟨t, rfl⟩).2
      exact ⟨z, hz⟩)
    let v : T ⟶ ρ.latticeAmbient a k :=
      Over.homMk v₀ (by rw [← Over.w c.fibre, ← Category.assoc, hv₀, Over.w])
    have hv : v ≫ c.fibre = x ≫ prod.snd := Over.OverMorphism.ext hv₀
    refine ⟨prod.lift (x ≫ prod.fst) v, ?_, ?_⟩
    · rw [prod.lift_map, Category.comp_id, hv, ← prod.comp_lift, prod.lift_fst_snd,
        Category.comp_id]
    · rintro _ ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · have e : prod.lift (x ≫ prod.fst) v ≫ prod.fst ≫ c.graph = x ≫ prod.fst ≫ c.graph := by
          rw [prod.lift_fst_assoc, Category.assoc]
        exact (congrArg (fun f => f.left t ∈ (graphLocus ρ a (a + N) : Set _)) e).mpr
          ((coe_graphLocus ρ a N).superset (c.subset_preimage (hx ⟨t, rfl⟩).1))
      · obtain ⟨z, hz, e⟩ := (hx ⟨t, rfl⟩).2
        have e' : c.fibre.left z = c.fibre.left (v.left t) :=
          e.trans (congrArg (fun f => f.left t) hv).symm
        exact (congrArg (fun f => f.left t ∈ (latticeLocus ρ a a : Set _))
          (prod.lift_snd (x ≫ prod.fst) v)).mpr (c.fibre.left.isClosedEmbedding.injective e' ▸ hz)

end PairChart

end SatakeTheory

end
