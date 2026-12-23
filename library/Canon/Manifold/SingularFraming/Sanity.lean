/-
Tests for the framings of a 3-manifold given by singular chains.
-/
import Canon.Manifold.SingularFraming
import Canon.Manifold.Models.ClosedBallFramingChain
import Canon.Lemmas.Manifold.TorusFramingChain
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Manifold.FundamentalCycleRigid

/-!
# Tests for framings by singular chains

* the image of a fundamental cycle under a section of the oriented frame bundle is a framing;
* the sum of a framing and a boundary is a framing, equivalent to the first; the sum of a
  framing and a cycle whose image in the manifold is a boundary is a framing;
* equivalence is an equivalence relation, equivalent chains have the same boundary, and two
  framings have the same class exactly when they are equivalent;
* a manifold with a framing is compact and of dimension three, and on a manifold without
  boundary a framing is a cycle;
* where the manifold has an interior point, the zero chain is not a framing, a framing is not
  equivalent to the zero chain, the only multiple of a framing which is a framing is the framing
  itself, and the image of a framing is not a fundamental cycle for the opposite orientation;
* the closed unit ball of `ℝ³` with the chain of its constant frame field `(e₀, e₁, e₂)` is
  framed; adding a simplex in the fibre over a point of the boundary sphere gives a framing
  which is not equivalent to it, so the ball has two classes of framings at least, whereas
  adding a simplex in the fibre over an interior point does not give a framing;
* the flat torus `ℝ³ / ℤ³` with the chain of its constant frame field is framed; adding a
  simplex in a fibre never gives a framing of the torus, which has no boundary; that framing
  and the zero chain are both cycles, but are not equivalent; two distinct framings of the torus
  may have the same class;
* the plane `ℝ²` and the space `ℝ³` have no framing.
-/

namespace Manifold

namespace SingularFraming

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- **A section gives a framing.**  The image of a fundamental cycle of `M` under a section of
the oriented frame bundle is a framing of `M`. -/
theorem isFramingChain_singularChainPush {s : C(M, OrientedFrameBundle o)}
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) {z : singularChain M 3}
    (hz : IsFundamentalCycle o z) : IsFramingChain o (singularChainPush 3 s z) := by
  refine ⟨?_, ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn 2 s (fun x hx => ?_) hz.2.1
    change OrientedFrameBundle.proj (s x) ∈ I.boundary M
    rwa [hs x]
  · change IsFundamentalCycle o
      (singularChainPush 3 OrientedFrameBundle.proj (singularChainPush 3 s z))
    have hid : singularSimplexMap 3 ((OrientedFrameBundle.proj (o := o)).comp s) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun t => hs _
    rw [← singularChainPush_comp, singularChainPush, Finsupp.lmapDomain_apply, hid,
      Finsupp.mapDomain_id]
    exact hz

/-- The sum of a framing and a boundary is a framing. -/
theorem IsFramingChain.add_singularChainBoundary
    {a : singularChain (OrientedFrameBundle o) 3} (ha : IsFramingChain o a)
    (c : singularChain (OrientedFrameBundle o) 4) :
    IsFramingChain o (a + singularChainBoundary (OrientedFrameBundle o) 4 c) := by
  refine ⟨?_, ?_⟩
  · rw [map_add, singularChainBoundary_singularChainBoundary 2 c, add_zero]
    exact ha.1
  · change IsFundamentalCycle o (singularChainPush 3 OrientedFrameBundle.proj
      (a + singularChainBoundary (OrientedFrameBundle o) 4 c))
    rw [map_add]
    exact ha.2.add_singularChainBoundary (singularChainPush 4 OrientedFrameBundle.proj c)
      (singularChainBoundary_singularChainPush 4 _ c).symm

/-- The framings with a given boundary: the sum of a framing and a cycle of the frame bundle
whose image in `M` is a boundary is a framing. -/
theorem IsFramingChain.add_of_singularChainBoundary_eq_zero
    {a w : singularChain (OrientedFrameBundle o) 3} (ha : IsFramingChain o a)
    (hw : singularChainBoundary (OrientedFrameBundle o) 3 w = 0) (v : singularChain M 4)
    (hv : singularChainPush 3 OrientedFrameBundle.proj w = singularChainBoundary M 4 v) :
    IsFramingChain o (a + w) := by
  refine ⟨?_, ?_⟩
  · rw [map_add, hw, add_zero]
    exact ha.1
  · change IsFundamentalCycle o (singularChainPush 3 OrientedFrameBundle.proj (a + w))
    rw [map_add]
    exact ha.2.add_singularChainBoundary v hv

/-- The sum of a chain and a boundary is equivalent to the chain. -/
theorem equivalent_add_singularChainBoundary (a : singularChain (OrientedFrameBundle o) 3)
    (c : singularChain (OrientedFrameBundle o) 4) :
    Equivalent (a + singularChainBoundary (OrientedFrameBundle o) 4 c) a :=
  ⟨c, by abel⟩

/-- Equivalence of chains is an equivalence relation. -/
theorem equivalence_equivalent :
    Equivalence (Equivalent : singularChain (OrientedFrameBundle o) 3 → _ → Prop) where
  refl a := ⟨0, by simp⟩
  symm := by
    rintro a b ⟨c, hc⟩
    exact ⟨-c, by rw [map_neg, hc]; abel⟩
  trans := by
    rintro a b d ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [map_add, hc, hc']; abel⟩

/-- Equivalent chains have the same boundary. -/
theorem Equivalent.singularChainBoundary_eq {a b : singularChain (OrientedFrameBundle o) 3}
    (h : Equivalent a b) :
    singularChainBoundary (OrientedFrameBundle o) 3 a =
      singularChainBoundary (OrientedFrameBundle o) 3 b := by
  obtain ⟨c, hc⟩ := h
  have h0 := singularChainBoundary_singularChainBoundary 2 c
  rw [hc, map_sub] at h0
  exact sub_eq_zero.1 h0

/-- Two framings have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff (a b : {a : singularChain (OrientedFrameBundle o) 3 // IsFramingChain o a}) :
    (Quot.mk _ a : SingularFraming o) = Quot.mk _ b ↔ Equivalent a.1 b.1 :=
  ⟨fun h => ((equivalence_equivalent.comap Subtype.val).eqvGen_iff).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every class of framings is the class of a framing. -/
theorem exists_mk_eq (x : SingularFraming o) :
    ∃ a : {a : singularChain (OrientedFrameBundle o) 3 // IsFramingChain o a},
      Quot.mk _ a = x :=
  Quot.exists_rep x

/-- A manifold with a framing has dimension three. -/
theorem IsFramingChain.finrank_eq {a : singularChain (OrientedFrameBundle o) 3}
    (ha : IsFramingChain o a) : finrank ℝ E = 3 :=
  ha.2.1

/-- A manifold whose dimension is not three has no framing. -/
theorem isEmpty_of_finrank_ne (o : Orientation I M) (h : finrank ℝ E ≠ 3) :
    IsEmpty (SingularFraming o) :=
  ⟨fun x => by
    obtain ⟨a, -⟩ := exists_mk_eq x
    exact h a.2.finrank_eq⟩

/-- On a manifold without boundary a framing is a cycle. -/
theorem IsFramingChain.singularChainBoundary_eq_zero [BoundarylessManifold I M]
    {a : singularChain (OrientedFrameBundle o) 3} (ha : IsFramingChain o a) :
    singularChainBoundary (OrientedFrameBundle o) 3 a = 0 := by
  refine eq_zero_of_mem_singularChainsIn_of_disjoint (S := ∅) (T := ∅) (by simp) ?_ ?_ <;>
  · have h := ha.1
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty] at h

variable [T2Space M] [FiniteDimensional ℝ E]

/-- **A framed manifold is compact.** -/
theorem IsFramingChain.compactSpace {a : singularChain (OrientedFrameBundle o) 3}
    (ha : IsFramingChain o a) : CompactSpace M :=
  IsFundamentalCycle.compactSpace (d := 2) ha.2

/-- A manifold which is not compact has no framing. -/
theorem isEmpty_of_noncompactSpace [NoncompactSpace M] (o : Orientation I M) :
    IsEmpty (SingularFraming o) :=
  ⟨fun x => by
    obtain ⟨a, -⟩ := exists_mk_eq x
    have := a.2.compactSpace
    exact not_compactSpace_iff.2 ‹NoncompactSpace M› this⟩

/-- The zero chain is not a framing of a manifold with an interior point. -/
theorem not_isFramingChain_zero (o : Orientation I M) {x : M} (hx : I.IsInteriorPoint x) :
    ¬ IsFramingChain o 0 := fun h =>
  IsFundamentalCycle.ne_zero (d := 2) h.2 hx Finsupp.mapDomain_zero

/-- **A framing does not bound.**  On a manifold with an interior point a framing is not
equivalent to the zero chain; this holds also where the manifold has no boundary, so that the
framing and the zero chain are both cycles. -/
theorem IsFramingChain.not_equivalent_zero {a : singularChain (OrientedFrameBundle o) 3}
    (ha : IsFramingChain o a) {x : M} (hx : I.IsInteriorPoint x) : ¬ Equivalent a 0 := by
  rintro ⟨c, hc⟩
  have h := ha.add_singularChainBoundary (-c)
  rw [map_neg, hc, sub_zero, add_neg_cancel] at h
  exact not_isFramingChain_zero o hx h

/-- On a manifold with an interior point, the multiple `N a` of a framing `a` is a framing only
for `N = 1`. -/
theorem IsFramingChain.zsmul_iff {a : singularChain (OrientedFrameBundle o) 3}
    (ha : IsFramingChain o a) {x : M} (hx : I.IsInteriorPoint x) {N : ℤ} :
    IsFramingChain o (N • a) ↔ N = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]; exact ha⟩
  have h2 : IsFundamentalCycle o (singularChainPush 3 OrientedFrameBundle.proj (N • a)) := h.2
  rw [map_smul] at h2
  exact (IsFundamentalCycle.zsmul_iff (d := 2) ha.2 hx).1 h2

/-- The image in `M` of a framing is not a fundamental cycle for the opposite orientation, when
`M` has an interior point. -/
theorem IsFramingChain.not_isFundamentalCycle_neg
    {a : singularChain (OrientedFrameBundle o) 3} (ha : IsFramingChain o a) {x : M}
    (hx : I.IsInteriorPoint x) :
    ¬ IsFundamentalCycle (-o) (singularChainPush 3 OrientedFrameBundle.proj a) :=
  IsFundamentalCycle.not_neg_orientation (d := 2) ha.2 hx

end General

/-! ### The closed ball -/

section ClosedBall

open ClosedBall

/-- **The closed 3-ball with its constant frame field is framed.**  The section
`constantSection` of the frame bundle of the closed unit ball of `ℝ³` is the frame
`(e₀, e₁, e₂)` at every point, read through the differential of the inclusion of the ball in
`ℝ³`, and the image under it of the fundamental cycle `ballChain 3` of the ball is a framing. -/
theorem isFramingChain_closedBall :
    (∀ (x : ClosedBall 3) (i : Fin 3),
      mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) x
        (OrientedFrameBundle.vec (constantSection x)
          (finCongr finrank_euclideanSpace_fin.symm i)) = EuclideanSpace.single i 1) ∧
      IsFramingChain (ClosedBall.orientation 3)
        (singularChainPush 3 constantSection (ballChain 3)) :=
  ⟨fun x i => (mvfderiv_val_vec_scaledFrame x 1 one_pos i).trans (one_smul ℝ _),
    isFramingChain_singularChainPush proj_constantSection (isFundamentalCycle_ballChain 3)⟩

/-- The closed 3-ball has a class of framings. -/
theorem nonempty_closedBall : Nonempty (SingularFraming (ClosedBall.orientation 3)) :=
  ⟨Quot.mk _ ⟨_, isFramingChain_closedBall.2⟩⟩

/-- **The boundary condition matters.**  Add to the chain of the constant section a singular
simplex in the fibre over an interior point of the ball.  The image of the sum in the ball is
still a fundamental cycle, but the sum is not a framing: its boundary is not carried by the
frames at the boundary sphere. -/
theorem not_isFramingChain_closedBall_add_fibreSimplex {x : ClosedBall 3}
    (hx : ‖x.val‖ < 1) :
    IsFundamentalCycle (ClosedBall.orientation 3)
        (singularChainPush 3 OrientedFrameBundle.proj
          (singularChainPush 3 constantSection (ballChain 3) +
            Finsupp.single (fibreSimplex x) 1)) ∧
      ¬ IsFramingChain (ClosedBall.orientation 3)
        (singularChainPush 3 constantSection (ballChain 3) +
          Finsupp.single (fibreSimplex x) 1) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [map_add, singularChainPush_proj_constantSection, singularChainPush_proj_fibreSimplex]
    exact (isFundamentalCycle_ballChain 3).add_singularChainBoundary _ rfl
  · have h1 := h.1
    rw [map_add] at h1
    refine singularChainBoundary_fibreSimplex_ne_zero x
      (eq_zero_of_mem_singularChainsIn_of_disjoint (Set.disjoint_left.2 fun p hp hpx => ?_)
        ((Submodule.add_mem_iff_right _ singularChainBoundary_constantSection_mem).1 h1)
        (singularChainBoundary_fibreSimplex_mem x))
    have hb : OrientedFrameBundle.proj p ∈ (𝓡∂ 3).boundary (ClosedBall 3) := hp
    rw [show OrientedFrameBundle.proj p = x from hpx, boundary_eq] at hb
    exact hx.ne hb

/-- The sum of the chain of the constant section and a singular simplex in the fibre over a
point of the boundary sphere is a framing of the ball. -/
theorem isFramingChain_closedBall_add_fibreSimplex {x : ClosedBall 3} (hx : ‖x.val‖ = 1) :
    IsFramingChain (ClosedBall.orientation 3)
      (singularChainPush 3 constantSection (ballChain 3) +
        Finsupp.single (fibreSimplex x) 1) := by
  refine ⟨?_, ?_⟩
  · rw [map_add]
    refine Submodule.add_mem _ singularChainBoundary_constantSection_mem
      (singularChainsIn_mono (fun p hp => ?_) 2 (singularChainBoundary_fibreSimplex_mem x))
    change OrientedFrameBundle.proj p ∈ (𝓡∂ 3).boundary (ClosedBall 3)
    rw [show OrientedFrameBundle.proj p = x from hp, boundary_eq]
    exact hx
  · change IsFundamentalCycle _ (singularChainPush 3 OrientedFrameBundle.proj
      (singularChainPush 3 constantSection (ballChain 3) + Finsupp.single (fibreSimplex x) 1))
    rw [map_add, singularChainPush_proj_constantSection, singularChainPush_proj_fibreSimplex]
    exact (isFundamentalCycle_ballChain 3).add_singularChainBoundary _ rfl

/-- The sum of the chain of the constant section and a singular simplex in a fibre is not
equivalent to the chain of the constant section: the two have different boundaries. -/
theorem not_equivalent_closedBall_add_fibreSimplex (x : ClosedBall 3) :
    ¬ Equivalent
      (singularChainPush 3 constantSection (ballChain 3) + Finsupp.single (fibreSimplex x) 1)
      (singularChainPush 3 constantSection (ballChain 3)) := by
  intro h
  have h1 := h.singularChainBoundary_eq
  rw [map_add, add_eq_left] at h1
  exact singularChainBoundary_fibreSimplex_ne_zero x h1

/-- **The closed 3-ball has two classes of framings at least.** -/
theorem exists_ne_closedBall : ∃ p q : SingularFraming (ClosedBall.orientation 3), p ≠ q := by
  have hx : ‖(ClosedBall.mk (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)).val‖ = 1 := by
    simp
  refine ⟨Quot.mk _ ⟨_, isFramingChain_closedBall_add_fibreSimplex hx⟩,
    Quot.mk _ ⟨_, isFramingChain_closedBall.2⟩, fun h => ?_⟩
  exact not_equivalent_closedBall_add_fibreSimplex _ ((mk_eq_mk_iff _ _).1 h)

end ClosedBall

/-! ### The flat torus -/

section FlatTorus

open FlatTorus

/-- **The flat 3-torus with its constant frame field is framed.**  The section
`constantSection` of the frame bundle of the torus `ℝ³ / ℤ³`, whose tangent spaces are `ℝ³`, is
the frame `(e₀, e₁, e₂)` at every point, and the image under it of the fundamental cycle
`cubeCycle 3` of the torus is a framing. -/
theorem isFramingChain_flatTorus :
    (∀ (q : FlatTorus 3) (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      OrientedFrameBundle.vec (constantSection q) i =
        (EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3))) ∧
      IsFramingChain (FlatTorus.orientation 3)
        (singularChainPush 3 constantSection (cubeCycle 3)) :=
  ⟨fun q i => (vec_scaledFrame q 1 one_pos i).trans (one_smul ℝ _),
    isFramingChain_singularChainPush proj_constantSection (isFundamentalCycle_cubeCycle 2)⟩

/-- **On a closed manifold a framing is a cycle.**  Add to the chain of the constant section of
the torus a singular simplex in a fibre of the frame bundle.  The image of the sum in the torus
is still a fundamental cycle, but the sum is not a framing, since it is not a cycle. -/
theorem not_isFramingChain_flatTorus_add_fibreSimplex (q : FlatTorus 3) :
    IsFundamentalCycle (FlatTorus.orientation 3)
        (singularChainPush 3 OrientedFrameBundle.proj
          (singularChainPush 3 constantSection (cubeCycle 3) +
            Finsupp.single (fibreSimplex q) 1)) ∧
      ¬ IsFramingChain (FlatTorus.orientation 3)
        (singularChainPush 3 constantSection (cubeCycle 3) +
          Finsupp.single (fibreSimplex q) 1) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [map_add, singularChainPush_proj_constantSection, singularChainPush_proj_fibreSimplex]
    exact IsFundamentalCycle.add_singularChainBoundary (n := 3)
      (isFundamentalCycle_cubeCycle 2) _ rfl
  · have h1 := h.singularChainBoundary_eq_zero
    rw [map_add, singularChainBoundary_constantSection_cubeCycle, zero_add] at h1
    exact singularChainBoundary_fibreSimplex_ne_zero q h1

/-- **Chains whose difference is a cycle need not be equivalent.**  The framing of the flat
3-torus given by its constant frame field and the zero chain are both cycles, so that they have
the same boundary and their difference is a cycle; but they are not equivalent, since the
framing is not a boundary. -/
theorem not_equivalent_flatTorus_zero :
    singularChainBoundary (OrientedFrameBundle (FlatTorus.orientation 3)) 3
        (singularChainPush 3 constantSection (cubeCycle 3) - 0) = 0 ∧
      ¬ Equivalent (singularChainPush 3 constantSection (cubeCycle 3)) 0 :=
  ⟨by rw [sub_zero, singularChainBoundary_constantSection_cubeCycle],
    isFramingChain_flatTorus.2.not_equivalent_zero
      (BoundarylessManifold.isInteriorPoint (x := (0 : FlatTorus 3)))⟩

/-- **Distinct framings may have the same class**: there are two distinct framings of the flat
3-torus with the same class. -/
theorem exists_ne_and_mk_eq_mk_flatTorus :
    ∃ a b : {a : singularChain (OrientedFrameBundle (FlatTorus.orientation 3)) 3 //
        IsFramingChain (FlatTorus.orientation 3) a},
      a ≠ b ∧ (Quot.mk _ a : SingularFraming (FlatTorus.orientation 3)) = Quot.mk _ b := by
  have hc := singularChainBoundary_single_const (constantSection 0)
  refine ⟨⟨_, isFramingChain_flatTorus.2.add_singularChainBoundary (Finsupp.single
      (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) (constantSection 0)))
        1)⟩,
    ⟨_, isFramingChain_flatTorus.2⟩, fun h => ?_,
    Quot.sound (equivalent_add_singularChainBoundary _ _)⟩
  have h1 := congrArg Subtype.val h
  rw [add_eq_left, hc] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

end FlatTorus

/-! ### Euclidean spaces -/

section Euclidean

/-- The plane `ℝ²` has no framing of this kind: its dimension is not three. -/
theorem isEmpty_euclideanSpace_two : IsEmpty (SingularFraming (Orientation.euclidean 2)) :=
  isEmpty_of_finrank_ne _ (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- The space `ℝ³`, which is not compact, has no framing of this kind, for any orientation. -/
theorem isEmpty_euclideanSpace_three
    (o : Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : IsEmpty (SingularFraming o) :=
  isEmpty_of_noncompactSpace o

end Euclidean

end SingularFraming

end Manifold
