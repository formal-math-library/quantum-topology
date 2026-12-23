/-
Rectangles of the cusp part cut along a normal surface.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildPieces
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.RectModel

/-!
# Rectangles after a cut

In a rectangle of the cusp part a circle of the rim would be null-homotopic, and an arc with both
ends on one side would lift with both ends on one lifted side.  So the rim consists of arcs across,
which miss the corners, and it cuts the rectangle into rectangles.

## Main results

* `Manifold3.Hyperbolisation.isChildShape_rectangle`
-/

noncomputable section

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped unitInterval

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

/-- **A rectangle is cut into rectangles.** -/
theorem isChildShape_rectangle (hl : IsTowerLevel A C L P) (hconn : IsConnected A)
    (hband : IsPolyhedralBand A S H) (h : IsBandCut A S A') (hn : IsNormalCut A C L S)
    (hfin : (L ∩ S).Finite)
    (hcorner : Disjoint (S ∩ L) (closure ((C ∩ outerBoundary A C) \ L)))
    {W : Type} [TopologicalSpace W] {p : W → A} (hW : Canon.IsUniversalCover p) {y : E × ℝ}
    (hy : y ∈ A' ∩ Prod.fst ⁻¹' C) (φ : modelSquare ≃ₜ connectedComponentIn C y.1)
    (hφ : ∀ z, ((φ z : E) ∈ L ↔ |(z.1 : ℝ)| = 1) ∧
      ((φ z : E) ∈ outerBoundary A C ↔ |(z.1 : ℝ)| = 1 ∨ |(z.2 : ℝ)| = 1)) :
    IsChildShape A' C L S y := by
  revert φ
  set K := connectedComponentIn C y.1
  intro φ hφ
  have hKC : K ⊆ C := connectedComponentIn_subset C y.1
  have hKA : K ⊆ A := (hKC.trans hl.cusp_subset).trans (setBoundary_subset A)
  have hSA : S ⊆ A := h.surface_subset
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  have : LocallyPathConnectedSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  let J : C(modelSquare, A) :=
    ⟨fun m => ⟨φ m, hKA (φ m).2⟩, (continuous_subtype_val.comp φ.continuous).subtype_mk _⟩
  let ι := ↥(rimPieces C S K : Set (Set A))
  have : Finite ι := (finite_rimPieces hl hband hn hW hfin K).to_subtype
  -- each piece is an arc across
  have harc : ∀ i : ι, ∃ d : C(I, modelSquare),
      IsSpanArc d ∧ range d = J ⁻¹' (i : Set A) := by
    rintro ⟨Γ, hΓ⟩
    obtain ⟨z, hz, hzK, hΓz⟩ := id hΓ
    have hsubK : ∀ r ∈ Γ, (r : E) ∈ K := fun r hr => (rimPiece_subset hΓ hr).1
    rcases rim_cases hl hband hn hW hz with ⟨c, hc, hcr, hcL, hclift⟩ | ⟨e, -, her, -, hnull⟩
    swap
    · refine absurd ?_ hnull
      have hmem : ∀ u, (e u : E) ∈ K := fun u => hsubK _ (by
        show e u ∈ Γ
        rw [hΓz, ← her]
        exact mem_range_self u)
      let d : C(Circle, modelSquare) := ⟨fun u => φ.symm ⟨e u, hmem u⟩, φ.symm.continuous.comp
        ((continuous_subtype_val.comp e.continuous).subtype_mk _)⟩
      have hd : J.comp d = e := ContinuousMap.ext fun u =>
        Subtype.ext (show (φ (φ.symm ⟨e u, hmem u⟩) : E) = e u by rw [φ.apply_symm_apply])
      rw [← hd]
      exact (((contractible_iff_id_nullhomotopic modelSquare).1 inferInstance).comp_left
        d).comp_right J
    have hmem : ∀ t, (c t : E) ∈ K := fun t => hsubK _ (by
      show c t ∈ Γ
      rw [hΓz, ← hcr]
      exact mem_range_self t)
    let d : C(I, modelSquare) := ⟨fun t => φ.symm ⟨c t, hmem t⟩, φ.symm.continuous.comp
      ((continuous_subtype_val.comp c.continuous).subtype_mk _)⟩
    have hJd : ∀ t, J (d t) = c t := fun t =>
      Subtype.ext (show (φ (φ.symm ⟨c t, hmem t⟩) : E) = c t by rw [φ.apply_symm_apply])
    have hdr : range d = J ⁻¹' Γ := by
      ext m
      rw [mem_preimage, hΓz, ← hcr]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (hJd t).symm⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, φ.injective (Subtype.ext (show (φ (d t) : E) = φ m from
          congrArg (Subtype.val : A → E) ((hJd t).trans ht)))⟩
    have hside : ∀ t, |((d t).1 : ℝ)| = 1 ↔ t = 0 ∨ t = 1 := fun t => by
      rw [← (hφ (d t)).1, ← hcL t]
      exact iff_of_eq (congrArg (fun r : A => (r : E) ∈ L) (hJd t))
    have hlen : ∀ t, t = 0 ∨ t = 1 → |((d t).2 : ℝ)| < 1 := fun t ht => by
      refine (abs_le.2 (d t).2.2).lt_of_ne fun h1 => ?_
      refine disjoint_left.1 hcorner (show (φ (d t) : E) ∈ S ∩ L from
        ⟨?_, (hφ _).1.2 ((hside t).2 ht)⟩) ?_
      · rw [show (φ (d t) : E) = c t from congrArg Subtype.val (hJd t)]
        have hR : range c ⊆ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) :=
          hcr.le.trans (connectedComponentIn_subset _ _)
        exact (hR (mem_range_self t)).1
      · have hcl : d t ∈ closure {m : modelSquare | |(m.1 : ℝ)| ≠ 1 ∧ |(m.2 : ℝ)| = 1} := by
          have hset : {m : modelSquare | |(m.1 : ℝ)| ≠ 1 ∧ |(m.2 : ℝ)| = 1} =
              {a : Icc (-1 : ℝ) 1 | |(a : ℝ)| = 1}ᶜ ×ˢ {b : Icc (-1 : ℝ) 1 | |(b : ℝ)| = 1} := rfl
          rw [hset, closure_prod_eq, isThin_Icc.1.closure_eq]
          exact ⟨trivial, subset_closure h1⟩
        refine closure_mono ?_ (_root_.mem_closure_image (f := fun m => (φ m : E))
          (continuous_subtype_val.comp φ.continuous).continuousAt hcl)
        rintro _ ⟨m, ⟨h1', h2'⟩, rfl⟩
        exact ⟨⟨hKC (φ m).2, (hφ m).2.2 (Or.inr h2')⟩, fun hL => h1' ((hφ m).1.1 hL)⟩
    have hinner : ∀ t, d t ∈ squareRim → t = 0 ∨ t = 1 := by
      rintro t (h1 | h1)
      · exact (hside t).1 h1
      refine (hcL t).1 (hn.rim_frontier ⟨?_, ?_⟩)
      · exact (hcr.trans_subset (connectedComponentIn_subset _ _) (mem_range_self t))
      · rw [show (c t : E) = φ (d t) from congrArg Subtype.val (hJd t).symm]
        exact (hφ _).2.2 (Or.inr h1)
    have hne : (d 0).1 ≠ (d 1).1 := fun heq => by
      have hs : IsPreconnected ({(d 0).1} ×ˢ (univ : Set (Icc (-1 : ℝ) 1))) :=
        isPreconnected_singleton.prod isPreconnected_univ
      refine false_of_lift hW J d c hJd hclift hs ⟨rfl, trivial⟩ ⟨heq.symm, trivial⟩ ?_
      rintro m ⟨hm, -⟩
      refine (hφ m).1.2 ?_
      rw [show m.1 = (d 0).1 from hm]
      exact (hside 0).2 (Or.inl rfl)
    have hdinj : Injective d := fun s t hst =>
      hc ((hJd s).symm.trans ((congrArg J hst).trans (hJd t)))
    rcases (abs_eq zero_le_one).1 ((hside 0).2 (Or.inl rfl)) with h0 | h0 <;>
      rcases (abs_eq zero_le_one).1 ((hside 1).2 (Or.inr rfl)) with h1 | h1
    · exact absurd (Subtype.ext (h0.trans h1.symm)) hne
    · refine ⟨d.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        ⟨hdinj.comp unitInterval.symm_bijective.injective, ?_, ?_, ?_, ?_, fun t ht => ?_⟩, ?_⟩
      · simpa using h1
      · simpa using h0
      · simpa using hlen 1 (Or.inr rfl)
      · simpa using hlen 0 (Or.inl rfl)
      · rcases hinner _ ht with h' | h'
        · exact Or.inr (by simpa using congrArg unitInterval.symm h')
        · exact Or.inl (by simpa using congrArg unitInterval.symm h')
      · rw [ContinuousMap.coe_comp]
        exact (unitInterval.symm_bijective.surjective.range_comp _).trans hdr
    · exact ⟨d, ⟨hdinj, h0, h1, hlen 0 (Or.inl rfl), hlen 1 (Or.inr rfl), hinner⟩, hdr⟩
    · exact absurd (Subtype.ext (h0.trans h1.symm)) hne
  choose d hd hdr using harc
  have hdisj : Pairwise fun i j => Disjoint (range (d i)) (range (d j)) := fun i j hij => by
    show Disjoint (range (d i)) (range (d j))
    rw [hdr, hdr]
    exact (disjoint_rimPieces i.2 j.2 fun h => hij (Subtype.ext h)).preimage J
  obtain ⟨n, g, hg, hmod⟩ := exists_rectangle_model hd hdisj
  have hcover : ∀ m, (φ m : E) ∈ S ↔ m ∈ ⋃ i, range (d i) := fun m => by
    simp only [mem_iUnion, hdr, mem_preimage]
    constructor
    · intro hm
      have hR : J m ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := ⟨hm, hKC (φ m).2⟩
      exact ⟨⟨_, J m, hR, (φ m).2, rfl⟩, mem_connectedComponentIn hR⟩
    · rintro ⟨i, hi⟩
      exact (rimPiece_subset i.2 hi).2.1
  have hcut : IsCutMap (φ ∘ g) (Subtype.val ⁻¹' S) := by
    refine IsCutMap.homeomorph_comp φ ?_
    convert hg using 1
    exact Set.ext hcover
  have hnew : ∀ m, (φ m : E) ∈ newSides C L S ↔ |(m.1 : ℝ)| = 1 := fun m => by
    rw [show (φ m : E) = (J m : E) from rfl, mem_newSides_iff hSA]
    refine ⟨?_, fun hm => Or.inl ((hφ m).1.2 hm)⟩
    rintro (hL | ⟨hR, hmiss⟩)
    · exact (hφ m).1.1 hL
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 ((hcover m).1 hR.1)
    exfalso
    refine hmiss (J (d i 0)) ?_ ((hφ _).1.2 (by rw [(hd i).left]; norm_num))
    have ht : J (d i t) ∈ (i : Set A) := (hdr i).le (mem_range_self t)
    rw [← (rimPiece_subset i.2 ht).2.2]
    exact (hdr i).le (mem_range_self 0)
  obtain ⟨⟨e, he⟩, hinj⟩ := exists_child_of_model hl hband h hn hW hconn (B := squareRim)
    (B₁ := {m : modelSquare | |(m.1 : ℝ)| = 1}) isThin_squareRim hy hcut
    (fun z => (hnew _).trans (hmod z).1)
    (fun z => by
      rw [← (hmod z).2]
      exact (or_congr (hcover (g z)) (hφ (g z)).2).trans Or.comm)
    (fun k m => injective_of_subsingleton _)
  exact ⟨Or.inr (Or.inr ⟨e, he⟩), hinj⟩

end Manifold3.Hyperbolisation
