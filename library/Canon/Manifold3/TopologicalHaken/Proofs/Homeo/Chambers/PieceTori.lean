/-
The boundary planes over the tori of a piece.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex

/-!
# Planes over boundary tori

Let finitely many disjoint embedded tori make up the boundary.  Paths from their points to the
base give boundary planes, one in each orbit, stabilised by the transported groups of the tori.

## Main results

* `LowDimensionalTopology.Chambers.exists_planes_of_tori`
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace LowDimensionalTopology.Chambers

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}

/-- A preconnected set in a finite union of disjoint closed sets lies in one that it meets. -/
theorem subset_of_isPreconnected {ι : Type*} [Finite ι] {R : ι → Set X}
    (hR : ∀ i, IsClosed (R i)) (hdisj : Pairwise fun i k => Disjoint (R i) (R k)) {s : Set X}
    (hs : IsPreconnected s) (hsub : s ⊆ ⋃ i, R i) {i : ι} {a : X} (ha : a ∈ s) (hai : a ∈ R i) :
    s ⊆ R i := by
  intro b hb
  by_contra hbi
  obtain ⟨c, -, hci, hck⟩ := isPreconnected_closed_iff.1 hs (R i) (⋃ k ∈ ({i}ᶜ : Set ι), R k)
    (hR i) (Set.toFinite _ |>.isClosed_biUnion fun k _ => hR k)
    (fun c hc => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hc)
      by_cases hki : k = i
      · exact .inl (hki ▸ hk)
      · exact .inr (mem_biUnion (show k ∈ ({i}ᶜ : Set ι) from hki) hk))
    ⟨a, ha, hai⟩ (by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hb)
      exact ⟨b, hb, mem_biUnion (show k ∈ ({i}ᶜ : Set ι) from fun e => hbi (e ▸ hk)) hk⟩)
  obtain ⟨k, hk, hck⟩ := mem_iUnion₂.1 hck
  exact disjoint_left.1 (hdisj (show k ≠ i from hk)) hck hci

/-- **The loops of a subset at a point of an embedded component come from the component.** -/
theorem range_map_subVal_eq (φ : C(Y, X)) (hφ : IsEmbedding φ) {A : Set X} (hA : range φ ⊆ A)
    (y : Y) (hin : ∀ l : Path (φ y) (φ y), range l ⊆ A → range l ⊆ range φ) :
    (FundamentalGroup.map (subVal A) ⟨φ y, hA ⟨y, rfl⟩⟩).range =
      (FundamentalGroup.map φ y).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hl := hin (l.map continuous_subtype_val)
      (range_subset_iff.2 fun t => (l t).2)
    let e := hφ.toHomeomorph
    let k : I → Y := fun t => e.symm ⟨(l t : X), hl ⟨t, rfl⟩⟩
    have hk : ∀ t, φ (k t) = (l t : X) := fun t => congrArg Subtype.val (e.apply_symm_apply _)
    let q : Path y y := ⟨⟨k, e.symm.continuous.comp
      ((continuous_subtype_val.comp l.continuous).subtype_mk _)⟩,
      hφ.injective ((hk 0).trans (congrArg Subtype.val l.source)),
      hφ.injective ((hk 1).trans (congrArg Subtype.val l.target))⟩
    refine ⟨FundamentalGroup.fromPath (qmk q), ?_⟩
    exact congrArg qmk (Path.ext (funext hk) : q.map φ.continuous = l.map continuous_subtype_val)
  · rintro _ ⟨g, rfl⟩
    exact ⟨FundamentalGroup.map (⟨fun a => ⟨φ a, hA ⟨a, rfl⟩⟩,
      φ.continuous.subtype_mk _⟩ : C(Y, ↥A)) y g,
      (Canon.fundamentalGroup_map_comp_apply _ _ _ g).symm⟩

/-- **The planes over the boundary tori**: one in each orbit, with the groups of the tori as
stabilisers. -/
theorem exists_planes_of_tori {n : ℕ} [PathConnectedSpace Y] (φ : Fin n → C(Y, X))
    (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hdisj : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)))
    (hcov : ⋃ i, range (φ i) = manifoldBoundary 3 X) (y : Y) (p : ∀ i, Path (φ i y) x₀) :
    ∃ w : Fin n → Piece x₀ (manifoldBoundary 3 X),
      (∀ i, stabilizer (FundamentalGroup X x₀) (w i) = (FundamentalGroup.map (φ i) y).range.map
        (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom) ∧
      (∀ (i j : Fin n) (g : FundamentalGroup X x₀), g • w i = w j → i = j) ∧
      ∀ u, ∃ i, ∃ g : FundamentalGroup X x₀, g • w i = u := by
  have hA : ∀ i, range (φ i) ⊆ manifoldBoundary 3 X := fun i =>
    hcov ▸ subset_iUnion (fun i => range (φ i)) i
  have hone : ∀ {i : Fin n} {s : Set X}, IsPreconnected s → s ⊆ manifoldBoundary 3 X →
      ∀ {a}, a ∈ s →
      a ∈ range (φ i) → s ⊆ range (φ i) := fun hs hsub _ ha hai =>
    subset_of_isPreconnected (fun k => (hφ k).isClosed_range) hdisj hs (hcov.symm ▸ hsub) ha hai
  let w : Fin n → Piece x₀ (manifoldBoundary 3 X) := fun i =>
    Piece.of (hA i ⟨y, rfl⟩) (qmk (p i).symm)
  refine ⟨w, fun i => ?_, fun i j g hg => ?_, fun u => ?_⟩
  · rw [stabilizer_eq_peripheral, FundamentalGroup.peripheralSubgroupB, Path.symm_symm]
    refine congrArg _ ?_
    exact range_map_subVal_eq (φ i) (hφ i).isEmbedding (hA i) y fun l hl =>
      hone (isPreconnected_range l.continuous) hl ⟨0, l.source⟩ ⟨y, rfl⟩
  · obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 ((Piece.smul_of g _ _).symm.trans hg)
    by_contra hij
    exact disjoint_left.1 (hdisj hij)
      (hone (isPreconnected_range η.continuous) (range_subset_iff.2 hη) ⟨0, η.source⟩ ⟨y, rfl⟩
        ⟨1, η.target⟩) ⟨y, rfl⟩
  · obtain ⟨z, hz, q, rfl⟩ := u.exists_of
    obtain ⟨i, a, rfl⟩ : ∃ i, z ∈ range (φ i) := by
      rw [← hcov] at hz
      exact mem_iUnion.1 hz
    let η : Path (φ i y) (φ i a) := (PathConnectedSpace.somePath y a).map (φ i).continuous
    refine ⟨i, (FundamentalGroup.fromPath ((q.trans (qmk η).symm).trans
      (qmk (p i).symm).symm))⁻¹, ?_⟩
    rw [Piece.smul_of, inv_inv]
    refine Piece.of_eq_of_iff.2 ⟨η, fun t => hA i ⟨_, rfl⟩, ?_⟩
    show q = ((((q.trans (qmk η).symm).trans (qmk (p i).symm).symm)).trans (qmk (p i).symm)).trans
      (qmk η)
    simp [Path.Homotopic.Quotient.trans_assoc]

end LowDimensionalTopology.Chambers

end
