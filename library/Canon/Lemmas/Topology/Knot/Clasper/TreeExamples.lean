import Canon.Lemmas.Topology.Knot.Clasper.PlaneClasper

/-!
# Components of claspers, and two more claspers in `ℂ × ℝ`

* `Clasper.ConstituentKind.isConnected_model`: the annulus and the disc on which the constituents
  of a clasper are modelled are connected.
* `Clasper.exists_component_mem_constituents`: every constituent of a clasper lies in one of its
  components.
* `PlaneClasper.mixClasper`: the I-shaped clasper in `ℂ × ℝ` with a disk-leaf and a leaf joined by
  one band.
* `PlaneClasper.noClasper`: the clasper for the empty link of `ℂ × ℝ` without constituents and
  without edges.

These claspers serve as the standard examples.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace Clasper

namespace ConstituentKind

/-- The models of the constituents, an annulus for a leaf and a disc for the other kinds, are
preconnected. -/
theorem isPreconnected_model (k : ConstituentKind) : IsPreconnected k.model := by
  cases k
  · have : ConstituentKind.model .leaf =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
          (Icc (1 / 2) 1 ×ˢ univ) := by
      ext z
      simp only [ConstituentKind.model, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, mem_univ,
        and_true, Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨‖z‖, Complex.arg z, ⟨h1, h2⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨r, t, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        exact ⟨h1, h2⟩
    rw [this]
    exact (isPreconnected_Icc.prod isPreconnected_univ).image _
      (Continuous.continuousOn (by fun_prop))
  all_goals exact (convex_closedBall (0 : ℂ) 1).isPreconnected

/-- The models of the constituents are connected. -/
theorem isConnected_model (k : ConstituentKind) : IsConnected k.model := by
  refine ⟨⟨1, ?_⟩, isPreconnected_model k⟩
  cases k
  · show 1 / 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    norm_num
  all_goals exact mem_closedBall_zero_iff.2 (by norm_num)

end ConstituentKind

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link}

/-- Every constituent of a clasper lies in one of its components. -/
theorem exists_component_mem_constituents (G : Clasper γ) (c : G.Constituent) :
    ∃ K : G.Component, c ∈ K.constituents := by
  have : PreconnectedSpace (G.kind c).model :=
    isPreconnected_iff_preconnectedSpace.1 (ConstituentKind.isPreconnected_model _)
  obtain ⟨z⟩ : Nonempty (G.kind c).model :=
    (ConstituentKind.isConnected_model _).nonempty.to_subtype
  have hsub : range (G.piece c) ⊆ G.surface :=
    (subset_iUnion (fun c => range (G.piece c)) c).trans subset_union_left
  exact ⟨⟨_, G.piece c z, hsub (mem_range_self z), rfl⟩,
    (isPreconnected_range (G.piece c).continuous).subset_connectedComponentIn
      (mem_range_self z) hsub⟩

end Clasper

namespace PlaneClasper

open Clasper

/-- The kinds of the two constituents: a disk-leaf about `-2` and a leaf about `2`. -/
def mixKind (c : Fin 2) : ConstituentKind := if c = 0 then .diskLeaf else .leaf

/-- Both kinds are a leaf or a disk-leaf. -/
theorem mixKind_cases (c : Fin 2) : mixKind c = .leaf ∨ mixKind c = .diskLeaf := by
  unfold mixKind; split_ifs <;> simp

/-- The I-shaped clasper in `ℂ × ℝ` with a disk-leaf and a leaf joined by one band. -/
def mixClasper : Clasper PlaneClasper.link where
  Constituent := Fin 2
  kind := mixKind
  Edge := Unit
  target := PlaneClasper.target
  piece c := PlaneClasper.piece (mixKind c) c
  piece_tame c := exists_thickening _ _
  band _ := PlaneClasper.band
  piece_injective := piece_injective_of (S := fun c => (mixKind c).model) fun c =>
    model_subset_closedBall (mixKind_cases c)
  band_injective := band_injective_unit
  end_mem _ b t := exists_end (S := fun c => (mixKind c).model)
    (fun c => sphere_subset_model (mixKind_cases c)) b t
  band_meets _ p c z h := band_meets_of (S := fun c => (mixKind c).model)
    (fun c => model_subset_closedBall (mixKind_cases c)) p c z h
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := absurd c.2 (by rcases mixKind_cases c.1 with h | h <;> simp [h])
  target_output c := absurd c.2 (by rcases mixKind_cases c.1 with h | h <;> simp [h])

/-- The clasper without constituents and without edges, for the empty link in `ℂ × ℝ`. -/
def noClasper : Clasper PlaneClasper.link where
  Constituent := Empty
  kind := Empty.elim
  Edge := Empty
  target x := x.1.elim
  piece c := c.elim
  piece_tame c := c.elim
  band e := e.elim
  piece_injective x := x.1.elim
  band_injective x := x.1.elim
  end_mem e := e.elim
  band_meets e := e.elim
  mem_interior := ⟨fun c => c.elim, fun e => e.elim⟩
  disjoint_link := ⟨fun c => c.elim, fun e => e.elim⟩
  diskLeaf_meets c := c.elim
  card_ends c := c.elim
  output c := c.1.elim
  target_output c := c.1.elim

/-- The surface of the clasper without constituents is empty. -/
theorem noClasper_surface : noClasper.surface = ∅ := by
  show (⋃ c : Empty, range (noClasper.piece c)) ∪ (⋃ e : Empty, range (noClasper.band e).toFun) = ∅
  simp

end PlaneClasper
