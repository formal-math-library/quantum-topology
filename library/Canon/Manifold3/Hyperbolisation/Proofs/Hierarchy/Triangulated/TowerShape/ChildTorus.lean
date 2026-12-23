/-
Tori of the cusp part cut along a normal surface.
-/
import Canon.Lemmas.Topology.CircleBundle
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildPieces
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.TorusModel

/-!
# Tori after a cut

A torus of the cusp part has no sides, so the rim meets it in essential circles only.  It stays, or
is cut into annuli between new sides.

## Main results

* `Manifold3.Hyperbolisation.isChildShape_torus`
-/

noncomputable section

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped unitInterval

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

/-- **A torus stays or is cut into annuli.** -/
theorem isChildShape_torus (hl : IsTowerLevel A C L P) (hconn : IsConnected A)
    (hband : IsPolyhedralBand A S H) (h : IsBandCut A S A') (hn : IsNormalCut A C L S)
    (hfin : (L ∩ S).Finite) {W : Type} [TopologicalSpace W] {p : W → A}
    (hW : Canon.IsUniversalCover p) {y : E × ℝ} (hy : y ∈ A' ∩ Prod.fst ⁻¹' C)
    (hoff : Disjoint (connectedComponentIn C y.1) (L ∪ outerBoundary A C))
    (φ : Circle × Circle ≃ₜ connectedComponentIn C y.1) : IsChildShape A' C L S y := by
  revert hoff φ
  set K := connectedComponentIn C y.1
  intro hoff φ
  have hKC : K ⊆ C := connectedComponentIn_subset C y.1
  have hKA : K ⊆ A := (hKC.trans hl.cusp_subset).trans (setBoundary_subset A)
  have hSA : S ⊆ A := h.surface_subset
  have := Circle.locallyPathConnectedSpace
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hKL : ∀ z, (φ z : E) ∉ L ∧ (φ z : E) ∉ outerBoundary A C := fun z =>
    ⟨fun hL => disjoint_left.1 hoff (φ z).2 (Or.inl hL),
      fun ho => disjoint_left.1 hoff (φ z).2 (Or.inr ho)⟩
  let J : C(Circle × Circle, A) :=
    ⟨fun m => ⟨φ m, hKA (φ m).2⟩, (continuous_subtype_val.comp φ.continuous).subtype_mk _⟩
  let ι := ↥(rimPieces C S K : Set (Set A))
  have : Finite ι := (finite_rimPieces hl hband hn hW hfin K).to_subtype
  have hcircle : ∀ i : ι, ∃ g : C(Circle, Circle × Circle),
      Injective g ∧ ¬ g.Nullhomotopic ∧ range g = J ⁻¹' (i : Set A) := by
    rintro ⟨Γ, hΓ⟩
    obtain ⟨z, hz, hzK, hΓz⟩ := id hΓ
    have hsubK : ∀ r ∈ Γ, (r : E) ∈ K := fun r hr => (rimPiece_subset hΓ hr).1
    rcases rim_cases hl hband hn hW hz with ⟨c, -, hcr, hcL, -⟩ | ⟨e, he, her, -, hnull⟩
    · refine absurd ((hcL 0).2 (Or.inl rfl)) fun hL => disjoint_left.1 hoff (hsubK (c 0) ?_)
        (Or.inl hL)
      rw [hΓz, ← hcr]
      exact mem_range_self 0
    have hmem : ∀ u, (e u : E) ∈ K := fun u => hsubK _ (by
      rw [hΓz, ← her]
      exact mem_range_self u)
    let g : C(Circle, Circle × Circle) := ⟨fun u => φ.symm ⟨e u, hmem u⟩,
      φ.symm.continuous.comp ((continuous_subtype_val.comp e.continuous).subtype_mk _)⟩
    have hJg : ∀ u, J (g u) = e u := fun u =>
      Subtype.ext (show (φ (φ.symm ⟨e u, hmem u⟩) : E) = e u by rw [φ.apply_symm_apply])
    refine ⟨g, fun u v huv => he.injective ?_, fun hg => hnull ?_, ?_⟩
    · rw [← hJg, ← hJg, huv]
    · rw [← show J.comp g = e from ContinuousMap.ext hJg]
      exact hg.comp_right J
    · ext m
      show m ∈ range g ↔ J m ∈ Γ
      rw [hΓz, ← her]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [← hu, hJg]⟩, fun ⟨u, hu⟩ =>
        ⟨u, φ.injective (Subtype.ext (show (φ (g u) : E) = φ m from
          congrArg (Subtype.val : A → E) ((hJg u).trans hu)))⟩⟩
  choose g hgi hgnull hgr using hcircle
  have hcover : ∀ m, (φ m : E) ∈ S ↔ m ∈ ⋃ i, range (g i) := fun m => by
    simp only [mem_iUnion, hgr, mem_preimage]
    constructor
    · intro hm
      have hR : J m ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := ⟨hm, hKC (φ m).2⟩
      exact ⟨⟨_, J m, hR, (φ m).2, rfl⟩, mem_connectedComponentIn hR⟩
    · rintro ⟨i, hi⟩
      exact (rimPiece_subset i.2 hi).2.1
  have hnew : ∀ m, (φ m : E) ∈ newSides C L S ↔ (φ m : E) ∈ S := fun m => by
    rw [show (φ m : E) = (J m : E) from rfl, mem_newSides_iff hSA]
    refine ⟨fun h' => (h'.resolve_left (hKL m).1).1.1, fun hS' => Or.inr ?_⟩
    have hR : J m ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := ⟨hS', hKC (φ m).2⟩
    refine ⟨hR, fun w hw hL => ?_⟩
    exact disjoint_left.1 hoff
      (rimPiece_subset (x := y.1) ⟨J m, hR, (φ m).2, rfl⟩ hw).1 (Or.inl hL)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hS : ∀ m, (φ m : E) ∉ S := fun m hm => by
      obtain ⟨i, -⟩ := mem_iUnion.1 ((hcover m).1 hm)
      exact hι.elim i
    have hcut : IsCutMap (fun z : Σ _ : Unit, Circle × Circle => φ z.2) (Subtype.val ⁻¹' S) :=
      { continuous := φ.continuous.comp (continuous_sigma fun _ => continuous_id)
        surjective := φ.surjective.comp fun m => ⟨⟨(), m⟩, rfl⟩
        injOn := fun _ _ _ _ he => Sigma.ext rfl (heq_of_eq (φ.injective he))
        pair := fun r hr => (hS _ (show (φ (φ.symm r) : E) ∈ S by
          rw [φ.apply_symm_apply]; exact hr)).elim }
    obtain ⟨⟨e, he⟩, hinj⟩ := exists_child_of_model hl hband h hn hW hconn
      (B₁ := (∅ : Set (Circle × Circle))) isThin_empty hy hcut
      (fun z => ⟨fun hz => (hS _ ((hnew _).1 hz)).elim, fun hz => hz.elim⟩)
      (fun z => ⟨fun hz => hz.elim (hS _) (hKL _).2, fun hz => hz.elim⟩)
      (fun k m => (FundamentalGroup.map_homeomorph_bijective φ m).1)
    refine ⟨Or.inl ⟨disjoint_left.2 fun w hw hw' => ?_, ⟨e⟩⟩, hinj⟩
    obtain ⟨m, hm⟩ := e.surjective ⟨w, hw⟩
    have hwm : (e m : E × ℝ) = w := congrArg Subtype.val hm
    subst hwm
    exact hw'.elim (fun h1 => ((he m).1.1 h1).elim) fun h2 => ((he m).2.1 h2).elim
  · have hdisj : Pairwise fun i j => Disjoint (range (g i)) (range (g j)) := fun i j hij => by
      show Disjoint (range (g i)) (range (g j))
      rw [hgr, hgr]
      exact (disjoint_rimPieces i.2 j.2 fun he => hij (Subtype.ext he)).preimage J
    obtain ⟨n, f, hf, hrim, hedge⟩ := exists_torus_circles_model hgi hgnull hdisj
    have hcut : IsCutMap (φ ∘ f) (Subtype.val ⁻¹' S) := by
      refine IsCutMap.homeomorph_comp φ ?_
      convert hf using 1
      exact Set.ext hcover
    have hthin : IsThin {z : Circle × Icc (-1 : ℝ) 1 | |(z.2 : ℝ)| = 1} := by
      convert (isThin_empty (X := Circle)).prod isThin_Icc using 1
      ext z
      simp
    obtain ⟨⟨e, he⟩, hinj⟩ := exists_child_of_model hl hband h hn hW hconn hthin
      (B₁ := {z : Circle × Icc (-1 : ℝ) 1 | |(z.2 : ℝ)| = 1}) hy hcut
      (fun z => ((hnew _).trans (hcover _)).trans (hrim z))
      (fun z => ((or_iff_left (hKL (f z)).2).trans (hcover _)).trans (hrim z))
      (fun k m => by
        refine injective_map_annulus (Or.inl ⟨φ.symm⟩) _ (fun hnull => ?_) m
        obtain ⟨i, hi⟩ := hedge k
        refine hgnull i ?_
        convert hnull.comp_right (φ.symm : C(K, Circle × Circle)) using 1
        ext u : 1
        show g i u = φ.symm (φ (f ⟨k, u, ⟨-1, _⟩⟩))
        rw [φ.symm_apply_apply, hi])
    exact ⟨Or.inr (Or.inl ⟨e, he⟩), hinj⟩

end Manifold3.Hyperbolisation
