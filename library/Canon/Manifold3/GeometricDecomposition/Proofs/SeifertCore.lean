/-
The end tori of a Seifert fibration of the interior of a compact 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.SurfaceRegion
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.CollarSides
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Products
import Mathlib.Data.Fintype.Order

/-!
# End tori of a fibred interior

Let the interior of a compact connected 3-manifold be Seifert fibred.  The image of the manifold
pushed inwards lies over the inside of a compact region of the space of fibres bounded by circles
of regular points.  The tori over these circles lie in the collar, so each cuts the manifold in
two; the largest sides away from the pushed manifold that reach the boundary are disjoint,
contain the whole boundary and are bounded by tori of fibres.

## Main results

* `Manifold3.SeifertInterior.exists_bands`: the tori over the circles.
* `Manifold3.SeifertInterior.exists_endTori`: the end tori with their sides.
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertInterior

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
/-- The interior has no boundary points. -/
theorem boundary_interior_eq_empty :
    TopManifold.boundary 3 (Canon.manifoldInterior 3 X) = ∅ :=
  let ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ := cs
  TopManifold.boundary_eq_empty_of_chartedSpace

/-- A band shrunk to a given height about its middle. -/
private theorem exists_squeeze {B : Type*} [TopologicalSpace B] {a : Circle × ℝ → B}
    (ha : IsOpenEmbedding a) {C : Set B} (hC : IsClosed C) (h0 : ∀ u, a (u, 0) ∉ C) :
    ∃ b : Circle × ℝ → B, IsOpenEmbedding b ∧ range b ⊆ range a ∧ Disjoint (range b) C ∧
      ∀ u, b (u, 0) = a (u, 0) := by
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℝ))) ((hC.preimage ha.continuous).isOpen_compl)
    (by rintro ⟨u, t⟩ ⟨-, rfl : t = 0⟩; exact h0 u)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  let h : ℝ → ℝ := fun s => δ * ((orderIsoIooNegOneOne ℝ s : Ioo (-1 : ℝ) 1) : ℝ)
  have hh : IsOpenEmbedding h := (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hb : ∀ s, h s ∈ V := fun s => hδV (by
    have := abs_lt.2 (orderIsoIooNegOneOne ℝ s).2
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ this)
  refine ⟨fun p => a (p.1, h p.2), ha.comp (IsOpenEmbedding.id.prodMap hh),
    range_subset_iff.2 fun p => mem_range_self _,
    disjoint_left.2 fun x ⟨p, hp⟩ hx =>
      hUV (show (p.1, h p.2) ∈ U ×ˢ V from ⟨hU (mem_univ _), hb p.2⟩)
        (show a (p.1, h p.2) ∈ C by rw [← hp] at hx; exact hx),
    fun u => by simp [h, orderIsoIooNegOneOne, Set.codRestrict]⟩

/-- **The tori over the circles**: disjoint collars of tori of fibres in the interior, off the
pushed manifold, that carry the frontier of a compact part of the interior about that. -/
theorem exists_bands (K : Canon.CollarPush 3 X)
    (S : SeifertFibration (Canon.manifoldInterior 3 X)) :
    ∃ (n : ℕ) (d : Fin n → (Circle × Circle) × ℝ → X) (W : Set X),
      (∀ i, IsOpenEmbedding (d i)) ∧ Pairwise (Disjoint on fun i => range (d i)) ∧
      (∀ i, range (d i) ⊆ Canon.manifoldInterior 3 X) ∧
      (∀ i, Disjoint (range (K.push (1 / 4))) (range (d i))) ∧
      (∀ i p (y z : Canon.manifoldInterior 3 X), (y : X) = d i p →
        (S.fibres.r y z ↔ ∃ v, (z : X) = d i ((p.1.1, v), p.2))) ∧
      IsClosed W ∧ W ⊆ Canon.manifoldInterior 3 X ∧ range (K.push (1 / 4)) ⊆ interior W ∧
      frontier W ⊆ ⋃ i, range fun k => d i (k, 0) := by
  have hUo : IsOpen (Canon.manifoldInterior 3 X) := Canon.isOpen_manifoldInterior
  have hM : TopManifold.boundary 3 (Canon.manifoldInterior 3 X) = ∅ := boundary_interior_eq_empty
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  have := S.locallyCompactSpace_fibreSpace hM
  obtain ⟨ψ, -, hψv, -⟩ :=
    NormalSurfaces.TorusFamily.exists_pushIn K (s := 1 / 4) (by norm_num) (by norm_num)
  set C : Set (Quotient S.fibres) := S.fibreMk '' range ψ
  have hC : IsCompact C := (isCompact_range ψ.continuous).image S.continuous_fibreMk
  obtain ⟨n, a, B₀, hB₀, hCB₀, ha, had, hfr, -⟩ := exists_compactRegion
    (S.exists_plane_chart hM) hC (D := S.regularPartᶜ) fun L hL =>
      (S.finite_compl_regularPart_inter hM hL).subset fun x hx => ⟨hx.2, hx.1⟩
  have h0 : ∀ j u, a j (u, 0) ∉ C := fun j u hx => by
    have : a j (u, 0) ∈ frontier B₀ := hfr.symm ▸ mem_iUnion.2 ⟨j, u, rfl⟩
    exact this.2 (hCB₀ hx)
  choose b hb hba hbC hb0 using fun j => exists_squeeze (ha j).1 hC.isClosed (h0 j)
  have hreg : ∀ j, range (b j) ⊆ S.regularPart := fun j x hx =>
    not_not.1 fun h => disjoint_left.1 (ha j).2 (hba j hx) h
  choose c hc hcp hcI using fun j => S.exists_torus_collar (hb j)
    (fun z => S.exists_isTrivialPullback_nhds (hreg j (mem_range_self z)))
    fun x _ hx => by rw [hM] at hx; exact hx
  have hrange : ∀ j z, S.fibreMk z ∈ range (b j) → z ∈ range (c j) := fun j z ⟨q, hq⟩ => by
    obtain ⟨r, -, hr⟩ := (hcI j univ).ge (show z ∈ S.fibreMk ⁻¹' _ from ⟨q, trivial, hq⟩)
    exact ⟨r, hr⟩
  have hlift : ∀ j p z, S.fibreMk z = S.fibreMk (c j p) → ∃ v, z = c j ((p.1.1, v), p.2) :=
    fun j p z hz => by
      rw [hcp] at hz
      obtain ⟨r, hr⟩ := hrange j z ⟨_, hz.symm⟩
      rw [← hr, hcp] at hz
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hb j).injective hz)
      exact ⟨r.1.2, hr.symm.trans (congrArg (c j) (Prod.ext (Prod.ext h1 rfl) h2))⟩
  let d : Fin n → (Circle × Circle) × ℝ → X := fun j p => c j p
  have hclass : ∀ j p y, y ∈ Canon.manifoldInterior 3 X → y ∈ range (K.push (1 / 4)) →
      d j p ≠ y := fun j p y hy hyK h => by
    obtain ⟨x, rfl⟩ := hyK
    refine disjoint_left.1 (hbC j) (hcp j p ▸ mem_range_self _ : S.fibreMk (c j p) ∈ range (b j)) ?_
    exact ⟨ψ x, mem_range_self x, congrArg S.fibreMk (Subtype.ext ((hψv x).trans h.symm))⟩
  refine ⟨n, d, Subtype.val '' (S.fibreMk ⁻¹' B₀),
    fun j => hUo.isOpenEmbedding_subtypeVal.comp (hc j), fun i j hij => ?_,
    fun j => range_subset_iff.2 fun p => (c j p).2,
    fun j => disjoint_left.2 ?_, fun j p y z hy => ?_,
    ((S.isCompact_preimage_fibreMk hM hB₀).image continuous_subtype_val).isClosed,
    Subtype.coe_image_subset _ _, ?_, ?_⟩
  · refine disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => ?_
    have h : c i p = c j q := Subtype.ext (hp.trans hq.symm)
    refine disjoint_left.1 (had hij) (hba i (mem_range_self (p.1.1, p.2)))
      (hba j ⟨(q.1.1, q.2), ?_⟩)
    rw [← hcp j q, ← h, hcp]
  · rintro _ hx ⟨p, rfl⟩
    exact hclass j p _ (c j p).2 hx rfl
  · obtain rfl : y = c j p := Subtype.ext hy
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hlift j p z (S.fibreMk_eq_iff.2 h).symm
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v, hv⟩
      obtain rfl : z = c j ((p.1.1, v), p.2) := Subtype.ext hv
      exact S.fibreMk_eq_iff.1 ((hcp j p).trans (hcp j ((p.1.1, v), p.2)).symm)
  · rintro _ ⟨x, rfl⟩
    refine interior_maximal (image_mono (preimage_mono interior_subset))
      (hUo.isOpenMap_subtype_val _ (isOpen_interior.preimage S.continuous_fibreMk))
      ⟨ψ x, hCB₀ ⟨ψ x, mem_range_self x, rfl⟩, hψv x⟩
  · rintro x ⟨hxW, hxi⟩
    rw [((S.isCompact_preimage_fibreMk hM hB₀).image
      continuous_subtype_val).isClosed.closure_eq] at hxW
    obtain ⟨z, hz, rfl⟩ := hxW
    have hzf : S.fibreMk z ∈ frontier B₀ := by
      refine ⟨subset_closure hz, fun hzi => hxi ?_⟩
      exact interior_maximal (image_mono (preimage_mono interior_subset))
        (hUo.isOpenMap_subtype_val _ (isOpen_interior.preimage S.continuous_fibreMk))
        ⟨z, hzi, rfl⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hfr ▸ hzf)
    obtain ⟨v, hv⟩ := hlift j ((u, 1), 0) z (by rw [hcp]; exact hu.symm.trans (hb0 j u).symm)
    exact mem_iUnion.2 ⟨j, (u, v), (congrArg Subtype.val hv).symm⟩

/-- **The end tori**: collars of tori of fibres with connected sides, the far sides disjoint,
reaching the boundary and containing all of it, and off the pushed manifold. -/
theorem exists_endTori [ConnectedSpace X] (K : Canon.CollarPush 3 X)
    (S : SeifertFibration (Canon.manifoldInterior 3 X)) :
    ∃ (ι : Type) (_ : Finite ι) (d : ι → (Circle × Circle) × ℝ → X) (A Ω : ι → Set X),
      (∀ i, IsOpenEmbedding (d i)) ∧ (∀ i, range (d i) ⊆ Canon.manifoldInterior 3 X) ∧
      (∀ i p (y z : Canon.manifoldInterior 3 X), (y : X) = d i p →
        (S.fibres.r y z ↔ ∃ v, (z : X) = d i ((p.1.1, v), p.2))) ∧
      (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (Ω i)) ∧ (∀ i, IsPreconnected (Ω i)) ∧
      (∀ i, Disjoint (A i) (Ω i)) ∧ (∀ i, A i ∪ Ω i = (range fun k => d i (k, 0))ᶜ) ∧
      (∀ i k s, (0 < s → d i (k, s) ∈ Ω i) ∧ (s < 0 → d i (k, s) ∈ A i)) ∧
      (∀ i, range (K.push (1 / 4)) ⊆ A i) ∧
      (∀ i, Disjoint (range (K.push (1 / 4))) (range (d i))) ∧
      (∀ i, (Ω i ∩ Canon.manifoldBoundary 3 X).Nonempty) ∧
      Pairwise (Disjoint on fun i => Ω i ∪ range (d i)) ∧
      Canon.manifoldBoundary 3 X ⊆ ⋃ i, Ω i := by
  classical
  let _ : ConnectedSpace Circle := Circle.connectedSpace
  obtain ⟨n, c, W, hc, hcd, hci, hcK, hcf, hW, hWi, hKW, hWfr⟩ := exists_bands K S
  obtain ⟨ψ, -, hψv, hψh⟩ :=
    NormalSurfaces.TorusFamily.exists_pushIn K (s := 1 / 4) (by norm_num) (by norm_num)
  let m : C(X, X) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldInterior 3 X, X)).comp ψ
  have hm : range m = range (K.push (1 / 4)) := congrArg range (funext hψv)
  choose ε A Ω hε hA hΩ hAc hΩc hdis hun hmA hside using fun i =>
    CollarSides.exists_sides (hc i) (m := m) hψh.symm (by rw [hm]; exact hcK i)
  -- the collars turned so that the far side is above
  let d : Fin n → (Circle × Circle) × ℝ → X := fun i p => c i (p.1, ε i * p.2)
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hεε : ∀ i s, ε i * (ε i * s) = s := fun i s => by
    rcases hε i with h | h <;> rw [h] <;> ring
  have hd : ∀ i, IsOpenEmbedding (d i) := fun i => (hc i).comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (ε i) (hε0 i)).isOpenEmbedding)
  have hdr : ∀ i, range (d i) ⊆ range (c i) := fun i => range_subset_iff.2 fun p => mem_range_self _
  have hdd : Pairwise (Disjoint on fun i => range (d i)) := fun i j h =>
    (hcd h).mono (hdr i) (hdr j)
  have hd0 : ∀ i, (range fun k => d i (k, 0)) = range fun k => c i (k, 0) := fun i => by
    simp only [d, mul_zero]
  have hun' : ∀ i, A i ∪ Ω i = (range fun k => d i (k, 0))ᶜ := fun i => by rw [hd0, hun]
  have hside' : ∀ i k s, (0 < s → d i (k, s) ∈ Ω i) ∧ (s < 0 → d i (k, s) ∈ A i) := fun i k s =>
    ⟨fun hs => (hside i k _).1 (by rwa [hεε]), fun hs => (hside i k _).2 (by rwa [hεε])⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx₀ : ∀ i, m x ∈ A i := fun i => hmA i (mem_range_self x)
  have hbd : ∀ i, ∀ g ∈ Canon.manifoldBoundary 3 X, g ∉ range fun k => d i (k, 0) :=
    fun i g hg ⟨k, hk⟩ => hg (hci i (hdr i ⟨_, hk⟩))
  -- every boundary point is on some far side
  have hcov : ∀ g ∈ Canon.manifoldBoundary 3 X, ∃ i, g ∈ Ω i := fun g hg => by
    by_contra! h
    have hgO : g ∈ ⋂ i ∈ (Finset.univ : Finset (Fin n)), A i := mem_iInter₂.2 fun i _ =>
      ((hun' i).ge (hbd i g hg)).resolve_right (h i)
    have hO := CollarSides.isPreconnected_iInter hd hdd hA hΩ hdis hun' hside' hx₀ Finset.univ
    refine hg (hWi (interior_subset ?_))
    refine hO.subset_left_of_subset_union isOpen_interior hW.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) (fun y hy => ?_)
      ⟨m x, mem_iInter₂.2 fun i _ => hx₀ i, hKW (hm ▸ mem_range_self x)⟩ hgO
    by_cases hyW : y ∈ W
    · refine .inl (by_contra fun hyi => ?_)
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hWfr ⟨subset_closure hyW, hyi⟩)
      exact ((hun i).le (.inl (mem_iInter₂.1 hy i (Finset.mem_univ i)))) hi
    · exact .inr hyW
  let P : Fin n → Prop := fun i =>
    (Ω i ∩ Canon.manifoldBoundary 3 X).Nonempty ∧ ∀ j, Ω i ⊆ Ω j → Ω j ⊆ Ω i
  have hmax : ∀ g ∈ Canon.manifoldBoundary 3 X, ∃ i, P i ∧ g ∈ Ω i := fun g hg => by
    obtain ⟨i, hi, himax⟩ := (Set.toFinite {i | g ∈ Ω i}).exists_maximalFor Ω _ (hcov g hg)
    exact ⟨i, ⟨⟨g, hi, hg⟩, fun j hij => himax (hij hi) hij⟩, hi⟩
  have hdisΩ : ∀ i j, P i → P j → i ≠ j → Disjoint (Ω i) (Ω j) := fun i j hi hj hij =>
    disjoint_left.2 fun g hgi hgj => by
      have heq : Ω i = Ω j := by
        rcases CollarSides.subset_or_superset hd hdd hA hΩ hdis hun' hside' hAc hΩc hx₀ hij hgi hgj
          with h | h
        exacts [h.antisymm (hi.2 j h), (hj.2 i h).antisymm h]
      have hk := (CollarSides.middle_subset_closure hd hside' i (mem_range_self (1, 1))).2
      have hnot : d i ((1, 1), 0) ∈ A j ∪ Ω j := by
        rw [hun' j]
        exact fun ⟨k, hk⟩ => disjoint_left.1 (hdd hij) (mem_range_self _) ⟨_, hk⟩
      rcases hnot with h | h
      · exact ((hdis j).closure_right (hA j)).le_bot ⟨h, heq ▸ hk⟩
      · exact (hun' i).le (.inr (heq.ge h)) (mem_range_self _)
  have hband : ∀ i j, P i → P j → i ≠ j → range (d j) ⊆ A i := fun i j hi hj hij => by
    rcases CollarSides.subset_or_subset hA hΩ hdis hun' (i := i)
      (isPreconnected_range (hd j).continuous)
      (fun k hk => disjoint_left.1 (hdd hij) (mem_range_self _) hk) with h | h
    · exact h
    · exact absurd (h ⟨((1, 1), 1), rfl⟩)
        (disjoint_left.1 (hdisΩ j i hj hi hij.symm) ((hside' j _ _).1 one_pos))
  refine ⟨{i // P i}, inferInstance, fun i => d i, fun i => A i, fun i => Ω i, fun i => hd i,
    fun i => (hdr i).trans (hci i), fun i p y z hy => hcf i (p.1, ε i * p.2) y z hy,
    fun i => hA i, fun i => hΩ i, fun i => hΩc i, fun i => hdis i, fun i => hun' i,
    fun i => hside' i, fun i => hm ▸ hmA i, fun i => (hcK i).mono_right (hdr i), fun i => i.2.1,
    fun i j hij => ?_, fun g hg => ?_⟩
  · have hij' : (i : Fin n) ≠ j := fun h => hij (Subtype.ext h)
    exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hdisΩ _ _ i.2 j.2 hij',
      ((hdis i).symm).mono_right (hband _ _ i.2 j.2 hij')⟩,
      disjoint_union_right.2 ⟨(hdis j).mono_left (hband _ _ j.2 i.2 hij'.symm), hdd hij'⟩⟩
  · obtain ⟨i, hi, hgi⟩ := hmax g hg
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩

end Manifold3.SeifertInterior
