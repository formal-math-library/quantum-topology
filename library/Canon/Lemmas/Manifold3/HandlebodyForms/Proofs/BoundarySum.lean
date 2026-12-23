/-
Handlebodies as boundary connected sums of solid tori.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Gluing
import Canon.Lemmas.Manifold3.HandlebodyForms.CutHandlebody
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.BoundaryDiscs
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.OneHandles

/-!
# Handlebodies as boundary connected sums

The boundary connected sum of handlebodies of genus `g` and `h` is a handlebody of genus `g + h`,
whatever discs are glued, and every handlebody of this genus is such a sum.  So the handlebodies of
genus `g` are the boundary connected sums of `g` solid tori.

## Main results

* `Manifold3.nonempty_homeomorph_handlebody_add_iff`
* `Manifold3.nonempty_homeomorph_handlebody_iff_isSolidTorusSum`
-/

noncomputable section

universe u

open Function Metric Set Topology
open scoped ComplexConjugate

namespace Manifold3

/-- The space `X` is the **boundary connected sum** of its closed subsets `A` and `B`: they meet in
a disc in the boundary of both. -/
structure IsBoundarySum {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop where
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = univ
  nonempty_homeomorph_inter :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(A ∩ B))
  mem_boundary_left : ∀ x (hx : x ∈ A ∩ B), (⟨x, hx.1⟩ : A) ∈ TopManifold.boundary 3 A
  mem_boundary_right : ∀ x (hx : x ∈ A ∩ B), (⟨x, hx.2⟩ : B) ∈ TopManifold.boundary 3 B

/-- The boundary of a closed subset of three-space which is a handlebody is its frontier. -/
theorem mem_boundary_iff_mem_frontier {g : ℕ} {S : Set (ℂ × ℝ)} (hS : IsClosed S)
    (f : S ≃ₜ handlebody g) {x : S} :
    x ∈ TopManifold.boundary 3 S ↔ (x : ℂ × ℝ) ∈ frontier S := by
  rw [TopManifold.boundary_eq_other_of_other
      ((exists_isBallsWithHandles g).1.1.of_homeomorph f.symm),
    ← Canon.image_manifoldBoundary_eq_frontier finrank_complex_prod_real hS,
    Subtype.val_injective.mem_set_image]

/-- A disc in the boundary of a handlebody can be put into any place. -/
theorem exists_homeomorph_apply_eq {Y : Type*} [TopologicalSpace Y] {g : ℕ} {S : Set (ℂ × ℝ)}
    (hS : IsClosed S) (e : Y ≃ₜ handlebody g) (f : S ≃ₜ handlebody g) {p : plate → Y}
    (hp : Continuous p) (hpi : Injective p) (hpb : ∀ z, p z ∈ TopManifold.boundary 3 Y)
    {κ : ℂ → ℂ × ℝ} (hκ : Continuous κ) (hκi : Injective κ) (hκS : ∀ z ∈ plate, κ z ∈ frontier S) :
    ∃ F : Y ≃ₜ S, (∀ z, (F (p z) : ℂ × ℝ) = κ z) ∨
      ∀ z : plate, (F (p z) : ℂ × ℝ) = κ (conj (z : ℂ)) := by
  have := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have hK := (exists_isBallsWithHandles g).1.1
  have hb := TopManifold.boundary_eq_other_of_other hK
  have hc : IsPreconnected (Canon.manifoldBoundary 3 (handlebody g)) := by
    have := (isConnected_frontier_handlebody g).isPreconnected
    rwa [← Canon.image_manifoldBoundary_eq_frontier finrank_complex_prod_real
      (isClosed_handlebody g), IsInducing.subtypeVal.isPreconnected_image] at this
  have hκ' : ∀ z : plate, κ z ∈ S := fun z => hS.frontier_subset (hκS z z.2)
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_boundary_disc hK hc isCompact_plate convex_plate
    interior_plate_nonempty plate_subset_closedBall (fun z => conj_mem_plate)
    (κ := fun z => e (p z)) (κ' := fun z => f ⟨κ z, hκ' z⟩) (e.continuous.comp hp)
    (e.injective.comp hpi)
    (fun z => by
      rw [← hb, ← TopManifold.image_boundary e]
      exact mem_image_of_mem _ (hpb z))
    (f.continuous.comp ((hκ.comp continuous_subtype_val).subtype_mk _))
    (fun z w h => Subtype.ext (hκi (congrArg Subtype.val (f.injective h))))
    (fun z => by
      rw [← hb, ← TopManifold.image_boundary f]
      exact mem_image_of_mem _ ((mem_boundary_iff_mem_frontier hS f).2 (hκS z z.2)))
  refine ⟨e.trans (ψ.trans f.symm), hψ.imp ?_ ?_⟩ <;> intro h z
  · exact congrArg Subtype.val (f.symm_apply_eq.2 (h z))
  · exact congrArg Subtype.val (f.symm_apply_eq.2 (h z))

/-- A handlebody of genus `g + h` is a boundary connected sum of handlebodies of genus `g` and
`h`. -/
theorem exists_isBoundarySum {X : Type*} [TopologicalSpace X] {g h : ℕ}
    (e : X ≃ₜ handlebody (g + h)) : ∃ A B : Set X, IsBoundarySum A B ∧
      Nonempty (A ≃ₜ handlebody g) ∧ Nonempty (B ≃ₜ handlebody h) := by
  obtain ⟨A, B, κ, -, hA, hB, hU, ⟨f⟩, ⟨f'⟩, hκ, hκi, hκr, hfr, -⟩ := exists_cut_handlebody g h
  obtain ⟨d⟩ := nonempty_homeomorph_plate
  have := isCompact_iff_compactSpace.1 isCompact_plate
  have he : IsEmbedding fun x => (e x : ℂ × ℝ) := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : range (fun x => (e x : ℂ × ℝ)) = A ∪ B :=
    (e.surjective.range_comp _).trans (Subtype.range_coe.trans hU.symm)
  have hpull : ∀ S ⊆ A ∪ B, ∃ E : (fun x => (e x : ℂ × ℝ)) ⁻¹' S ≃ₜ S, ∀ x, (E x : ℂ × ℝ) = e x :=
    fun S hS => ⟨(he.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset (hS.trans hr.ge))), fun _ => rfl⟩
  obtain ⟨E, hE⟩ := hpull A subset_union_left
  obtain ⟨E', hE'⟩ := hpull B subset_union_right
  obtain ⟨D, -⟩ := hpull (A ∩ B) (inter_subset_left.trans subset_union_left)
  refine ⟨_, _, ⟨hA.preimage he.continuous, hB.preimage he.continuous,
    eq_univ_of_forall fun x => hU.ge (e x).2, ⟨?_⟩, fun x hx => ?_, fun x hx => ?_⟩, ⟨E.trans f⟩,
    ⟨E'.trans f'⟩⟩
  · exact d.trans ((((hκ.comp continuous_subtype_val).isClosedEmbedding
      (hκi.comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, hκr]))).trans D.symm)
  · rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding E.isOpenEmbedding,
      mem_boundary_iff_mem_frontier hA f, hE]
    exact (hfr hx).1
  · rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding E'.isOpenEmbedding,
      mem_boundary_iff_mem_frontier hB f', hE']
    exact (hfr hx).2

/-- A boundary connected sum of handlebodies of genus `g` and `h` is a handlebody of genus
`g + h`. -/
theorem IsBoundarySum.nonempty_homeomorph_handlebody {X : Type*} [TopologicalSpace X] {g h : ℕ}
    {A B : Set X} (hs : IsBoundarySum A B) (a : A ≃ₜ handlebody g) (b : B ≃ₜ handlebody h) :
    Nonempty (X ≃ₜ handlebody (g + h)) := by
  obtain ⟨A₀, B₀, κ, σ, hA, hB, hU, ⟨f⟩, ⟨f'⟩, hκ, hκi, hκr, hfr, hσ, hσκ⟩ :=
    exists_cut_handlebody g h
  obtain ⟨d⟩ := nonempty_homeomorph_plate
  obtain ⟨δ₀⟩ := hs.nonempty_homeomorph_inter
  let δ : plate ≃ₜ ↥(A ∩ B) := d.symm.trans δ₀
  have hδ : Continuous fun z => (δ z : X) := by fun_prop
  have hδi : Injective fun z => (δ z : X) := Subtype.val_injective.comp δ.injective
  obtain ⟨F, hF⟩ := exists_homeomorph_apply_eq hA a f (p := fun z => ⟨δ z, (δ z).2.1⟩)
    (hδ.subtype_mk _) (fun z w h => hδi (Subtype.mk.inj h))
    (fun z => hs.mem_boundary_left _ (δ z).2) hκ hκi fun z hz =>
      (hfr (hκr ▸ mem_image_of_mem κ hz)).1
  obtain ⟨G, hG⟩ := exists_homeomorph_apply_eq hB b f' (p := fun z => ⟨δ z, (δ z).2.2⟩)
    (hδ.subtype_mk _) (fun z w h => hδi (Subtype.mk.inj h))
    (fun z => hs.mem_boundary_right _ (δ z).2) hκ hκi fun z hz =>
      (hfr (hκr ▸ mem_image_of_mem κ hz)).2
  obtain ⟨G', hG'⟩ : ∃ G' : B ≃ₜ B₀, ∀ z,
      (F ⟨δ z, (δ z).2.1⟩ : ℂ × ℝ) = G' ⟨δ z, (δ z).2.2⟩ := by
    have hσG : ∀ z, (G.trans (σ.subtype fun p => (hσ p).symm) z : ℂ × ℝ) = σ (G z) := fun _ => rfl
    rcases hF with hF | hF <;> rcases hG with hG | hG
    · exact ⟨G, fun z => (hF z).trans (hG z).symm⟩
    · exact ⟨_, fun z => by rw [hσG, hF, hG, hσκ, Complex.conj_conj]⟩
    · exact ⟨_, fun z => by rw [hσG, hF, hG, hσκ]⟩
    · exact ⟨G, fun z => (hF z).trans (hG z).symm⟩
  have hFs : ∀ w ∈ A₀ ∩ B₀, ∃ z, (F ⟨δ z, (δ z).2.1⟩ : ℂ × ℝ) = w := by
    rintro w hw
    obtain ⟨z, hz, rfl⟩ := hκr.ge hw
    rcases hF with hF | hF
    · exact ⟨⟨z, hz⟩, hF _⟩
    · exact ⟨⟨conj z, conj_mem_plate hz⟩, (hF _).trans (congrArg κ (Complex.conj_conj z))⟩
  have hxy : ∀ (x : A) (y : B), (x : X) = y ↔ (F x : ℂ × ℝ) = G' y := fun x y => by
    constructor
    · intro h
      obtain ⟨z, hz⟩ := δ.surjective ⟨x, x.2, h ▸ y.2⟩
      have hz' : (δ z : X) = x := congrArg Subtype.val hz
      have hx : ⟨δ z, (δ z).2.1⟩ = x := Subtype.ext hz'
      have hy : ⟨δ z, (δ z).2.2⟩ = y := Subtype.ext (hz'.trans h)
      rw [← hx, ← hy, hG']
    · intro h
      obtain ⟨z, hz⟩ := hFs (F x) ⟨(F x).2, h ▸ (G' y).2⟩
      have h1 := F.injective (Subtype.ext hz)
      have h2 := G'.injective (Subtype.ext ((hG' z).symm.trans (hz.trans h)))
      exact (congrArg Subtype.val h1).symm.trans (congrArg Subtype.val h2)
  have := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have := isCompact_iff_compactSpace.1 (isCompact_handlebody h)
  have : CompactSpace X := ⟨hs.union_eq ▸ (isCompact_iff_compactSpace.2 a.symm.compactSpace).union
    (isCompact_iff_compactSpace.2 b.symm.compactSpace)⟩
  obtain ⟨e, -⟩ := HandleCalculus.exists_homeomorph_of_union (X := X) (Y := ↥(A₀ ∪ B₀))
    hs.isClosed_left.isClosedEmbedding_subtypeVal hs.isClosed_right.isClosedEmbedding_subtypeVal
    (.inclusion subset_union_left (hA.preimage continuous_subtype_val))
    (.inclusion subset_union_right (hB.preimage continuous_subtype_val))
    (by rw [Subtype.range_coe, Subtype.range_coe, hs.union_eq])
    (eq_univ_of_forall fun x => x.2.imp (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨x, h⟩, rfl⟩) F G'
    fun x y => (hxy x y).trans ⟨fun h => Subtype.ext h, fun h => Subtype.ext_iff.1 h⟩
  exact ⟨e.trans (Homeomorph.setCongr hU)⟩

/-- **Handlebodies as boundary connected sums.**  A space is a handlebody of genus `g + h` if and
only if it is the boundary connected sum of handlebodies of genus `g` and `h`. -/
theorem nonempty_homeomorph_handlebody_add_iff {X : Type*} [TopologicalSpace X] {g h : ℕ} :
    Nonempty (X ≃ₜ handlebody (g + h)) ↔ ∃ A B : Set X, IsBoundarySum A B ∧
      Nonempty (A ≃ₜ handlebody g) ∧ Nonempty (B ≃ₜ handlebody h) :=
  ⟨fun ⟨e⟩ => exists_isBoundarySum e,
    fun ⟨_, _, hs, ⟨a⟩, ⟨b⟩⟩ => hs.nonempty_homeomorph_handlebody a b⟩

/-- The space `X` is a boundary connected sum of `g` solid tori, which is a ball if `g = 0`. -/
def IsSolidTorusSum : ℕ → ∀ (X : Type u) [TopologicalSpace X], Prop
  | 0, X, _ => Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  | g + 1, X, _ => ∃ A B : Set X, IsBoundarySum A B ∧ IsSolidTorusSum g A ∧
      Nonempty (B ≃ₜ closedBall (0 : ℂ) 1 × Circle)

/-- **Handlebodies as sums of solid tori.**  A space is a handlebody of genus `g` if and only if it
is a boundary connected sum of `g` solid tori. -/
theorem nonempty_homeomorph_handlebody_iff_isSolidTorusSum {X : Type u} [TopologicalSpace X]
    {g : ℕ} : Nonempty (X ≃ₜ handlebody g) ↔ IsSolidTorusSum g X := by
  induction g generalizing X with
  | zero =>
    obtain ⟨e, -⟩ := exists_homeomorph_handlebody_zero
    exact ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩
  | succ g ih =>
    obtain ⟨e, -⟩ := exists_homeomorph_handlebody_one
    rw [nonempty_homeomorph_handlebody_add_iff]
    refine exists₂_congr fun A B => and_congr_right fun _ => and_congr ih ?_
    exact ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩

end Manifold3
