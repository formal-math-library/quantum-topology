/-
Each way out of the tori of a smallest decomposition comes back otherwise.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.NotParallel
import Canon.Manifold3.TorusDecomposition.Proofs.PieceParallel
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Neighbours
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups

/-!
# The ways out of the tori of a smallest decomposition come back

In the interior of an irreducible orientable manifold take the tori of a decomposition with the
fewest tori.  If all ways back to the tori from the point a way out leads to were homotopic into
them after that way out, then the piece beside the torus would have no other end, and the group of
that end would be the whole group of the piece, which is then toral.  A boundary group of
finite index makes the piece a product, whose torus is then parallel to another torus or to the
boundary, or a piece with connected boundary, which never carries the group.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_return`
-/

noncomputable section

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace NormalSurfaces.TorusUniqueness

open TorusFamily

/-- A path between interior points of a compact 3-manifold is homotopic to one in the interior. -/
private theorem exists_path_interior {P : Type} [TopologicalSpace P] [CompactSpace P]
    (hP : Canon.IsTopologicalManifoldWithBoundary 3 P) {a b : P}
    (ha : a ∈ Canon.manifoldInterior 3 P) (hb : b ∈ Canon.manifoldInterior 3 P) (g : Path a b) :
    ∃ g' : Path a b, (∀ t, g' t ∈ Canon.manifoldInterior 3 P) ∧ qmk g = qmk g' := by
  obtain ⟨K⟩ := hP.nonempty_collarPush
  let f : C(P, P) := ⟨K.push (1 / 2), K.continuous_push.comp (Continuous.prodMk_right _)⟩
  let H : (ContinuousMap.id P).Homotopy f :=
    { toFun := fun q => K.push ((q.1 : ℝ) * (1 / 2)) q.2
      continuous_toFun := K.continuous_push.comp
        (by fun_prop : Continuous fun q : I × P => (((q.1 : ℝ) * (1 / 2)), q.2))
      map_zero_left := fun x => by simp [K.push_zero]
      map_one_left := fun x => by simp [f] }
  have hin : ∀ x ∈ Canon.manifoldInterior 3 P,
      range (H.evalAt x) ⊆ Canon.manifoldInterior 3 P := fun x hx => range_subset_iff.2 fun t => by
    show K.push ((t : ℝ) * (1 / 2)) x ∈ _
    rcases t.2.1.lt_or_eq with h | h
    · exact not_not.1 (K.push_notMem_boundary (by positivity) (by linarith [t.2.2]) x)
    · rw [← h, zero_mul, K.push_zero]
      exact hx
  let Ha : Path a (f a) := H.evalAt a
  let Hb : Path b (f b) := H.evalAt b
  refine ⟨(Ha.trans (g.map f.continuous)).trans Hb.symm,
    fun t => ?_, ?_⟩
  · refine (?_ : range _ ⊆ Canon.manifoldInterior 3 P) (mem_range_self t)
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    refine union_subset (union_subset (hin a ha) (range_subset_iff.2 fun u => ?_)) (hin b hb)
    exact not_not.1 (K.push_notMem_boundary (by norm_num) le_rfl (g u))
  · have h : (qmk g).trans (qmk Hb) = (qmk Ha).trans (qmk (g.map f.continuous)) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H g)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, ← h, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

variable {X : Type*} [TopologicalSpace X]

/-- The way back along two paths. -/
private theorem quotient_trans_symm {x y z : X} (p : Quotient x y) (q : Quotient y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]

/-- The way back of the way back. -/
private theorem quotient_symm_symm {x y : X} (p : Quotient x y) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- A way out of a set followed by a path off it is a way out. -/
private theorem trans_notMem {A : Set X} {x y z : X} {θ : Path x y}
    (hθ : ∀ t : I, t ≠ 0 → θ t ∉ A) {l : Path y z} (hl : ∀ t, l t ∉ A) :
    ∀ t : I, t ≠ 0 → θ.trans l t ∉ A := fun t ht h => by
  rw [Path.trans_apply] at h
  split_ifs at h with h2
  · refine hθ _ (fun e => ht (Subtype.ext ?_)) h
    simpa using congrArg Subtype.val e
  · exact hl _ h

/-- A fibre of a collar leaves the set. -/
private theorem fibre_notMem (D : Canon.TwoSidedCut X) (s : D.surface) {a : ℝ} (ha : a ≠ 0) :
    ∀ t : I, t ≠ 0 → (D.fibrePath s 0 a).cast (D.collar_zero s).symm rfl t ∉ D.surface :=
  fun t ht h => by
    have h' : D.collar (s, AffineMap.lineMap 0 a (t : ℝ)) ∈ D.surface := h
    rw [D.collar_mem_surface_iff, AffineMap.lineMap_apply_ring', sub_zero, add_zero] at h'
    exact mul_ne_zero (fun h0 => ht (Subtype.ext h0)) ha h'

/-- The ways out of a collared set come back otherwise if those to height two on each side do. -/
private theorem exists_return_of_level (D : Canon.TwoSidedCut X)
    (hlev : ∀ (s : D.surface) (a : ℝ), (a = 2 ∨ a = -2) →
      ∃ w ∈ D.surface, ∃ θ : Path w (D.collar (s, a)), (∀ t : I, t ≠ 0 → θ t ∉ D.surface) ∧
        ¬ ∃ η : Path (s : X) w, (∀ t, η t ∈ D.surface) ∧
          (D.out s a).trans (qmk θ).symm = qmk η) :
    ∀ s ∈ D.surface, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ D.surface) →
      ∃ s' ∈ D.surface, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ D.surface) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ D.surface) ∧ (θ.trans θ'.symm).Homotopic η := by
  intro s hs y θ hθ
  have hy : y ∉ D.surface := fun h => hθ 1 one_ne_zero (by rwa [θ.target])
  obtain ⟨c, hc, he⟩ :=
    TorusPosition.exists_side_of_path_out D hs hy θ hθ (Path.Homotopic.Quotient.refl s)
  obtain ⟨a, ha, hca⟩ : ∃ a : ℝ, (a = 2 ∨ a = -2) ∧ 0 < c * a := by
    rcases hc.lt_or_gt with h | h
    · exact ⟨-2, .inr rfl, by linarith⟩
    · exact ⟨2, .inl rfl, by linarith⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at hca
  rw [D.side_eq_side hc ha0 hca, D.side_of, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at he
  obtain ⟨l, hl, hle⟩ := Canon.Piece.of_eq_of_iff.1 he.symm
  obtain ⟨w, hw, θ', hθ', hne⟩ := hlev ⟨s, hs⟩ a ha
  refine ⟨w, hw, θ'.trans l, trans_notMem hθ' hl, fun ⟨η, hη, hh⟩ => hne ⟨η, hη, ?_⟩⟩
  rw [← Path.Homotopic.Quotient.eq.2 hh, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm, hle, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (qmk l), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A collar of a set in the range of an open embedding lifts to the source. -/
private theorem exists_lifted_cut {N : Type*} [TopologicalSpace N] {ι : N → M}
    (hι : IsOpenEmbedding ι) {S : Set M} (hS : IsCompact S) {c : ↥S × ℝ → M}
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (hcr : range c ⊆ range ι) :
    ∃ (C : ↥(ι ⁻¹' S) × ℝ → N) (e : ↥(ι ⁻¹' S) ≃ₜ ↥S), IsOpenEmbedding C ∧
      (∀ u, C (u, 0) = u) ∧ (∀ p, ι (C p) = c (e p.1, p.2)) ∧ IsCompact (ι ⁻¹' S) := by
  have himg : ι '' (ι ⁻¹' S) = S := image_preimage_eq_of_subset fun x hx =>
    hcr ⟨(⟨x, hx⟩, 0), h0 _⟩
  let e : ↥(ι ⁻¹' S) ≃ₜ ↥S :=
    (hι.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
  let ι₀ := hι.isEmbedding.toHomeomorph
  let C : ↥(ι ⁻¹' S) × ℝ → N := fun p =>
    ι₀.symm ⟨c (e p.1, p.2), hcr (mem_range_self (f := c) _)⟩
  have hC : ∀ p, ι (C p) = c (e p.1, p.2) := fun p =>
    congrArg Subtype.val (ι₀.apply_symm_apply ⟨c (e p.1, p.2), hcr (mem_range_self (f := c) _)⟩)
  refine ⟨C, e, IsOpenEmbedding.of_comp _ hι ?_, fun u => hι.injective ((hC _).trans (h0 _)), hC,
    hι.isInducing.isCompact_iff.2 (himg.symm ▸ hS)⟩
  rw [show ι ∘ C = c ∘ (e.prodCongr (Homeomorph.refl ℝ)) from funext hC]
  exact hc.comp (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding

section Beside

/-! The set `D.surface` of the source is the trace of `S`, and its collar is that of `S`. -/

variable {N : Type} [TopologicalSpace N] {ι : N → M} (hι : IsOpenEmbedding ι)
  {S : Set M} (hS : IsCompact S) {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c)
  (hint : range c ⊆ (𝓡∂ 3).interior M) {D : Canon.TwoSidedCut N} {e : D.surface ≃ₜ ↥S}
  (hC : ∀ p, ι (D.collar p) = c (e p.1, p.2))

include hc in
omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The levels of height one and more are off the open band. -/
private theorem collar_mem_cutSet (u : ↥S) {t : ℝ} (ht : 1 ≤ |t|) : c (u, t) ∈ cutSet c := by
  rintro ⟨q, hq, he⟩
  rw [hc.injective he] at hq
  exact absurd ht (not_le.2 (abs_lt.2 hq))

include hι hc hC in
omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The fibre from an end of the band to twice its height lies in the piece of that end. -/
private theorem fibre_mem_piece {y : M} (w : D.surface) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (hwt : c (e w, t) ∈ connectedComponentIn (cutSet c) y) (u : I) :
    ι (D.fibrePath w t (2 * t) u) ∈ connectedComponentIn (cutSet c) y := by
  have hone : 1 ≤ |t| := by rcases ht with rfl | rfl <;> norm_num
  have hpre : IsPreconnected (range fun u => ι (D.fibrePath w t (2 * t) u)) :=
    isPreconnected_range (hι.continuous.comp (D.fibrePath w t (2 * t)).continuous)
  rw [connectedComponentIn_eq hwt]
  refine hpre.subset_connectedComponentIn ⟨0, ?_⟩ ?_ (mem_range_self u)
  · show ι (D.fibrePath w t (2 * t) 0) = _
    rw [(D.fibrePath w t (2 * t)).source]
    exact hC _
  · rintro _ ⟨v, rfl⟩
    show ι (D.collar (w, AffineMap.lineMap t (2 * t) (v : ℝ))) ∈ _
    rw [hC]
    refine collar_mem_cutSet hc _ ?_
    rw [AffineMap.lineMap_apply_ring', show (v : ℝ) * (2 * t - t) + t = ((v : ℝ) + 1) * t by ring,
      abs_mul, abs_of_nonneg (by linarith [v.2.1] : (0 : ℝ) ≤ (v : ℝ) + 1)]
    nlinarith [hone, v.2.1]

include hS hc hint hC in
/-- The point of twice the height of an end is an interior point of its piece. -/
private theorem mem_interior_piece {y : M} (hy : y ∈ cutSet c) (w : D.surface) {t : ℝ}
    (ht : t = 1 ∨ t = -1) (hw : ι (D.collar (w, 2 * t)) ∈ connectedComponentIn (cutSet c) y) :
    (⟨_, hw⟩ : ↥(connectedComponentIn (cutSet c) y)) ∈
      Canon.manifoldInterior 3 ↥(connectedComponentIn (cutSet c) y) := by
  by_contra hb
  rcases (manifoldBoundary_piece hS hc hy).subset hb with ⟨q, hq, hqe⟩ | hb'
  · have hq2 := hqe.trans (hC _)
    rw [hc.injective hq2] at hq
    rcases ht with rfl | rfl <;> norm_num at hq
  · exact absurd (hint (mem_range_self (e w, 2 * t))) (by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not]
      exact hC (w, 2 * t) ▸ hb')

include hι hS hc hC in
/-- A path in a piece between interior points is homotopic to one off the surface of the source. -/
private theorem exists_path_compl (hr : range ι = Canon.manifoldInterior 3 M) {y : M}
    (hy : y ∈ cutSet c) [CompactSpace ↥(connectedComponentIn (cutSet c) y)]
    (hP : Canon.IsTopologicalManifoldWithBoundary 3 ↥(connectedComponentIn (cutSet c) y))
    {n n' : N} {hn : ι n ∈ connectedComponentIn (cutSet c) y}
    {hn' : ι n' ∈ connectedComponentIn (cutSet c) y}
    (hni : (⟨_, hn⟩ : ↥(connectedComponentIn (cutSet c) y)) ∈
      Canon.manifoldInterior 3 ↥(connectedComponentIn (cutSet c) y))
    (hni' : (⟨_, hn'⟩ : ↥(connectedComponentIn (cutSet c) y)) ∈
      Canon.manifoldInterior 3 ↥(connectedComponentIn (cutSet c) y))
    (g : Path (⟨_, hn⟩ : ↥(connectedComponentIn (cutSet c) y)) ⟨_, hn'⟩) :
    ∃ m : Path n n', (∀ t, m t ∉ D.surface) ∧
      qmk (m.map hι.continuous) = qmk (g.map continuous_subtype_val) := by
  let ι₀ := hι.isEmbedding.toHomeomorph
  obtain ⟨g', hg', hgg⟩ := exists_path_interior hP hni hni' g
  have hmem : ∀ t, (g' t : M) ∈ range ι := fun t => by
    rw [hr]
    by_contra hb
    exact (manifoldBoundary_piece hS hc hy).superset
      (.inr (Canon.manifoldBoundary_eq_boundary.subset hb)) (hg' t)
  let m : Path n n' :=
    { toFun := fun t => ι₀.symm ⟨g' t, hmem t⟩
      continuous_toFun := ι₀.symm.continuous.comp
        ((continuous_subtype_val.comp g'.continuous).subtype_mk _)
      source' := hι.injective ((congrArg Subtype.val (ι₀.apply_symm_apply _)).trans
        (congrArg Subtype.val g'.source))
      target' := hι.injective ((congrArg Subtype.val (ι₀.apply_symm_apply _)).trans
        (congrArg Subtype.val g'.target)) }
  have hm : ∀ t, ι (m t) = g' t := fun t => congrArg Subtype.val (ι₀.apply_symm_apply _)
  refine ⟨m, fun t ht => ?_, ?_⟩
  · refine connectedComponentIn_subset _ _ (g' t).2 ⟨(e ⟨m t, ht⟩, 0), by norm_num, ?_⟩
    rw [← hm t, ← hC (⟨m t, ht⟩, 0), D.collar_zero]
  · rw [show m.map hι.continuous = g'.map continuous_subtype_val from Path.ext (funext hm)]
    exact Path.Homotopic.Quotient.eq.2
      ((Path.Homotopic.Quotient.eq.1 hgg.symm).map ⟨_, continuous_subtype_val⟩)

variable {s : D.surface} {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
  (key : ∀ (w : D.surface) (b : ℝ), b ≠ 0 → ∀ m : Path (D.collar (w, b)) (D.collar (s, 2 * κ)),
    (∀ t, m t ∉ D.surface) → ∃ η : Path (s : N) w, (∀ t, η t ∈ D.surface) ∧
      (D.out s (2 * κ)).trans ((D.out w b).trans (qmk m)).symm = qmk η)

include hι hS hc hint hC hκ key in
/-- If the ways back from the doubled height are homotopic into the surface after the way out,
the piece has no end on the other side. -/
private theorem eq_of_end_mem_piece [T2Space N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (hr : range ι = Canon.manifoldInterior 3 M)
    (hloc : ∀ x : N, ∃ U ∈ 𝓝 x, ∀ (b : N) (l : Path b b), range l ⊆ U →
      l.Homotopic (Path.refl b))
    [CompactSpace ↥(connectedComponentIn (cutSet c) (c (e s, κ)))]
    [PathConnectedSpace ↥(connectedComponentIn (cutSet c) (c (e s, κ)))]
    (hP : Canon.IsTopologicalManifoldWithBoundary 3
      ↥(connectedComponentIn (cutSet c) (c (e s, κ))))
    {u : ↥S} {t : ℝ} (ht : t = 1 ∨ t = -1)
    (hut : c (u, t) ∈ connectedComponentIn (cutSet c) (c (e s, κ))) : t = κ := by
  have ha0 : 2 * κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hy := collar_mem_cutSet hc (e s) (t := κ) (by rcases hκ with rfl | rfl <;> norm_num)
  have hfar : ∀ (w : D.surface) (t : ℝ), t = 1 ∨ t = -1 →
      c (e w, t) ∈ connectedComponentIn (cutSet c) (c (e s, κ)) →
      ι (D.collar (w, 2 * t)) ∈ connectedComponentIn (cutSet c) (c (e s, κ)) := fun w t ht hwt =>
    (D.fibrePath w t (2 * t)).target ▸ fibre_mem_piece hι hc hC w ht hwt 1
  by_contra htκ
  obtain ⟨w, rfl⟩ := e.surjective u
  have hts : t = -κ := by rcases ht with rfl | rfl <;> rcases hκ with rfl | rfl <;>
    first | exact absurd rfl htκ | norm_num
  obtain ⟨m, hm, -⟩ := exists_path_compl hι hS hc hC hr hy hP
    (mem_interior_piece hS hc hint hC hy w ht (hfar w t ht hut))
    (mem_interior_piece hS hc hint hC hy s hκ (hfar s κ hκ (mem_connectedComponentIn hy)))
    (PathConnectedSpace.somePath _ _)
  have hb0 : 2 * t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨η, hη, he⟩ := key w _ hb0 m hm
  have hout : D.out s (2 * κ) = ((qmk η).trans (D.out w (2 * t))).trans (qmk m) := by
    rw [← he, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have hside : D.side ha0 (Canon.Piece.of s.2 (Path.Homotopic.Quotient.refl (s : N))) =
      D.side hb0 (Canon.Piece.of s.2 (Path.Homotopic.Quotient.refl (s : N))) := by
    conv_rhs => rw [← Canon.Piece.of_trans s.2 w.2 _ η hη]
    rw [D.side_of, D.side_of, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.refl_trans]
    simp only [hout]
    exact Canon.Piece.of_trans _ _ _ _ hm
  rcases hκ with rfl | rfl <;> subst hts
  · rw [D.side_eq_side ha0 one_ne_zero (by norm_num),
      D.side_eq_side hb0 (neg_ne_zero.2 one_ne_zero) (by norm_num)] at hside
    exact D.minus_ne_plus_self hloc _ hside.symm
  · rw [D.side_eq_side ha0 (neg_ne_zero.2 one_ne_zero) (by norm_num),
      D.side_eq_side hb0 one_ne_zero (by norm_num)] at hside
    exact D.minus_ne_plus_self hloc _ hside

include hι hS hc hint hC hκ key in
/-- If the ways back from the doubled height are homotopic into the surface after the way out,
the end beside the surface carries the group of the piece. -/
private theorem surjective_map_end (hr : range ι = Canon.manifoldInterior 3 M)
    [CompactSpace ↥(connectedComponentIn (cutSet c) (c (e s, κ)))]
    (hP : Canon.IsTopologicalManifoldWithBoundary 3
      ↥(connectedComponentIn (cutSet c) (c (e s, κ))))
    (hinj : Canon.IsPi1Injective (connectedComponentIn (cutSet c) (c (e s, κ))))
    (a₀ : Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (e s, κ))))
    (ha₀ : ((a₀ : ↥(connectedComponentIn (cutSet c) (c (e s, κ)))) : M) = c (e s, κ)) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (e s, κ))), _)) a₀) := by
  obtain ⟨⟨_, hsκ⟩, hb₀⟩ := a₀
  obtain rfl := (ha₀.trans (hC (s, κ)).symm :)
  have hone : 1 ≤ |κ| := by rcases hκ with rfl | rfl <;> norm_num
  have ha0 : 2 * κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hy := collar_mem_cutSet hc (e s) hone
  have hfar : ∀ v, ι (D.fibrePath s κ (2 * κ) v) ∈ connectedComponentIn (cutSet c) (c (e s, κ)) :=
    fibre_mem_piece hι hc hC s hκ (mem_connectedComponentIn hy)
  have hn := (D.fibrePath s κ (2 * κ)).target ▸ hfar 1
  let P := connectedComponentIn (cutSet c) (c (e s, κ))
  let a₀ : Canon.manifoldBoundary 3 P := ⟨⟨_, hsκ⟩, hb₀⟩
  intro q
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let f := D.fibrePath s κ (2 * κ)
  let f' : Path (a₀ : P) ⟨_, hn⟩ :=
    { toFun := fun t => ⟨ι (f t), hfar t⟩
      continuous_toFun := (hι.continuous.comp f.continuous).subtype_mk _
      source' := Subtype.ext (congrArg ι f.source)
      target' := Subtype.ext (congrArg ι f.target) }
  obtain ⟨m, hm, hml⟩ := exists_path_compl hι hS hc hC hr hy hP
      (mem_interior_piece hS hc hint hC hy s hκ hn) (mem_interior_piece hS hc hint hC hy s hκ hn)
    ((f'.symm.trans l.symm).trans f')
  obtain ⟨η, hη, he⟩ := key s _ ha0 m hm
  let η' : Path s s := ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
    Subtype.ext η.source, Subtype.ext η.target⟩
  let L : Path (D.collar (s, κ)) (D.collar (s, κ)) :=
    (η'.prod (Path.refl κ)).map D.isOpenEmbedding.continuous
  have hL : (D.out s κ).trans (qmk L) = (qmk η).trans (D.out s κ) := D.out_trans_collar _
  have hN : ((qmk f).trans (qmk m).symm).trans (qmk f).symm = qmk L := by
    rw [← D.out_trans s κ (2 * κ), quotient_trans_symm, quotient_trans_symm] at he
    have h1 := hL
    rw [← he] at h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h1 ⊢
    have h2 := congrArg ((D.out s κ).symm.trans ·) h1
    simp only [← Path.Homotopic.Quotient.trans_assoc (D.out s κ).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h2
    exact h2.symm
  have hLP : ∀ t, ι (L t) ∈ P := fun t => by
    refine ((isPreconnected_range (hι.continuous.comp L.continuous)).subset_connectedComponentIn
      ⟨0, (congrArg ι L.source).trans (hC _)⟩ ?_) (mem_range_self t)
    rintro _ ⟨v, rfl⟩
    show ι (D.collar (η' v, κ)) ∈ _
    rw [hC]
    exact collar_mem_cutSet hc _ hone
  have hLb : ∀ t, (⟨_, hLP t⟩ : P) ∈ Canon.manifoldBoundary 3 P := fun t =>
    (manifoldBoundary_piece hS hc hy).superset (.inl ⟨(e (η' t), κ), hκ, (hC (η' t, κ)).symm⟩)
  let β : Path a₀ a₀ :=
    { toFun := fun t => ⟨⟨ι (L t), hLP t⟩, hLb t⟩
      continuous_toFun := ((hι.continuous.comp L.continuous).subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext (congrArg ι L.source))
      target' := Subtype.ext (Subtype.ext (congrArg ι L.target)) }
  refine ⟨FundamentalGroup.fromPath (qmk β), ?_⟩
  refine hinj (a₀ : P) ?_
  show qmk ((β.map continuous_subtype_val).map continuous_subtype_val) =
    qmk (l.map continuous_subtype_val)
  have h1 : qmk (((f.trans m.symm).trans f.symm).map hι.continuous) =
      qmk (L.map hι.continuous) := by
    refine Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.Quotient.eq.1 ?_).map ⟨ι, hι.continuous⟩)
    simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using hN
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, hml] at h1
  let F : Quotient ((a₀ : P) : M) (ι (D.collar (s, 2 * κ))) :=
    qmk (f'.map continuous_subtype_val)
  let lM : Quotient ((a₀ : P) : M) (a₀ : P) := qmk (l.map continuous_subtype_val)
  have hl : (F.trans ((F.symm.trans lM.symm).trans F).symm).trans F.symm = lM := by
    simp only [quotient_trans_symm, quotient_symm_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc F, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  exact h1.symm.trans hl

end Beside

/-- The group of a toral piece with connected boundary is not the group of its boundary. -/
private theorem not_isConnected_boundary {P : Type} [TopologicalSpace P] [CompactSpace P]
    [ConnectedSpace P] (htor : IsToralPiece P)
    (a₀ : Canon.manifoldBoundary 3 P)
    (hgroup : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 P, P)) a₀)) :
    ¬ IsConnected (Canon.manifoldBoundary 3 P) := by
  intro hconn
  have hPm := htor.isOrientableManifold.1
  have := hPm.locallyPathConnectedSpace
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let inc : C(Canon.manifoldBoundary 3 P, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hbm := hPm.isClosedTopologicalManifold_boundary (m := 1)
  have := hbm.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace (Canon.manifoldBoundary 3 P) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine hPm.not_bijective_map_of_connected_boundary (ι := inc) IsEmbedding.subtypeVal
    Subtype.range_coe ⟨fun φ => ?_⟩ a₀ ⟨htor.isPi1Injective a₀, hgroup⟩
  obtain ⟨τ⟩ := htor.nonempty_torus a₀ a₀.2
  rw [hconn.isPreconnected.connectedComponentIn a₀.2] at τ
  exact Canon.isEmpty_sphere_homeomorph_torus.false (τ.symm.trans φ)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

/-- **The ways out of the tori of a minimal decomposition come back otherwise**: from the point
a way out of the tori leads to, there is a way back to them that is not homotopic into them after
that way out. -/
theorem exists_return {𝒯 : Set (Set M)} (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ι : N → M} (hι : IsOpenEmbedding ι)
    (hr : range ι = Canon.manifoldInterior 3 M) :
    ∀ s ∈ ι ⁻¹' ⋃₀ 𝒯, ∀ (y : N) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ ι ⁻¹' ⋃₀ 𝒯) →
      ∃ s' ∈ ι ⁻¹' ⋃₀ 𝒯, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ ι ⁻¹' ⋃₀ 𝒯) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ ι ⁻¹' ⋃₀ 𝒯) ∧ (θ.trans θ'.symm).Homotopic η := by
  obtain ⟨c, hc, h0, -, -⟩ := exists_closed_band h
  have hfin := TorusFamily.finite h
  have hd := pairwiseDisjoint h
  have hinc : ∀ T ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) T := fun _ => isIncompressibleTorus_of_mem h
  have hcM : ∀ p, c p ∈ Canon.manifoldInterior 3 M := collar_mem_interior hfin hd hinc hc
  have hint : range c ⊆ (𝓡∂ 3).interior M := range_subset_iff.2 fun p => by
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun hp => hp (hcM p)
  have hS : IsCompact (⋃₀ 𝒯) := hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  obtain ⟨C, e, hCo, hC0, hC, hSN⟩ :=
    exists_lifted_cut hι hS hc h0 (hr.symm ▸ range_subset_iff.2 hcM)
  let D : Canon.TwoSidedCut N :=
    { surface := ι ⁻¹' ⋃₀ 𝒯
      collar := C
      isCompact := hSN
      isOpenEmbedding := hCo
      collar_zero := hC0 }
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : N, ∃ U ∈ 𝓝 x, ∀ (b : N) (l : Path b b), range l ⊆ U →
      l.Homotopic (Path.refl b) :=
    fun x => Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) x
  refine exists_return_of_level D fun s a ha => ?_
  by_contra hbad
  push Not at hbad
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  -- a path off the tori from a height gives a path in them
  have key : ∀ (w : D.surface) (b : ℝ), b ≠ 0 → ∀ m : Path (D.collar (w, b)) (D.collar (s, a)),
      (∀ t, m t ∉ D.surface) → ∃ η : Path (s : N) w, (∀ t, η t ∈ D.surface) ∧
        (D.out s a).trans ((D.out w b).trans (qmk m)).symm = qmk η := fun w b hb m hm => by
    have h := hbad w w.2 (((D.fibrePath w 0 b).cast (D.collar_zero w).symm rfl).trans m)
      (trans_notMem (fibre_notMem D w hb) hm)
    rwa [Path.Homotopic.Quotient.mk_trans, ← D.out_eq] at h
  -- the piece beside the torus
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ a = 2 * κ := by
    rcases ha with rfl | rfl
    exacts [⟨1, .inl rfl, by norm_num⟩, ⟨-1, .inr rfl, by norm_num⟩]
  set x : ↥(⋃₀ 𝒯) := e s
  obtain ⟨T, hT, hxT⟩ := x.2
  set P := connectedComponentIn (cutSet c) (c (x, κ))
  have hone : 1 ≤ |κ| := by rcases hκ with rfl | rfl <;> norm_num
  have hyP : c (x, κ) ∈ cutSet c := collar_mem_cutSet hc _ hone
  have hbord : IsBorderedPiece P :=
    isBorderedPiece_piece hfin hd hinc hc h0 hint hM hirr ⟨T, hT⟩ hyP
  have := hbord.compactSpace
  have := hbord.connectedSpace
  have hPm := hbord.isOrientableManifold.1
  have := hPm.locallyPathConnectedSpace
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hbP : Canon.manifoldBoundary 3 P =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hS hc hyP
  -- the end carries the group
  let inc : C(Canon.manifoldBoundary 3 P, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let a₀ : Canon.manifoldBoundary 3 P :=
    ⟨⟨_, mem_connectedComponentIn hyP⟩, hbP.superset (.inl ⟨(x, κ), hκ, rfl⟩)⟩
  have hgroup : Surjective (FundamentalGroup.map inc a₀) :=
    surjective_map_end hι hS hc hint (e := e) hC hκ key hr hPm
      (isPi1Injective_piece hfin hd hinc hc h0 _) a₀ rfl
  obtain ⟨τ⟩ := nonempty_torus_component_end hfin hd hinc hc h0 hint hyP a₀ ⟨(x, κ), hκ, rfl⟩
  have htor : IsToralPiece P := hbord.isToralPiece_of_surjective τ hgroup
  -- the piece is no product
  have hnot : ¬ IsConnected (Canon.manifoldBoundary 3 P) :=
    not_isConnected_boundary htor a₀ hgroup
  have hfi : IsVirtuallyBoundary P := ⟨a₀, by
    rw [MonoidHom.range_eq_top.2 hgroup]; infer_instance⟩
  obtain hconn | ⟨⟨E⟩⟩ := hfi.product_or_connected htor
  · exact hnot hconn
  rcases exists_isParallelBy_or_ends_of_product hfin hd hinc hc h0 hint hT x hxT hκ E with
    ⟨G, W, hG, hW⟩ | hends
  · exact not_isParallelBy_of_minimal h hleast hT hG hW
  refine hnot ⟨⟨_, a₀.2⟩, ?_⟩
  have hTc := (TorusFamily.isConnected (hinc T hT)).isPreconnected
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hTc
  have hj₀ : Continuous fun u : T => c ((⟨u, T, hT, u.2⟩ : ↥(⋃₀ 𝒯)), κ) :=
    hc.continuous.comp (by fun_prop)
  let j : ↥T → P := fun u => ⟨c (⟨u, T, hT, u.2⟩, κ),
    (isPreconnected_range hj₀).subset_connectedComponentIn ⟨⟨x, hxT⟩, rfl⟩
      (range_subset_iff.2 fun v => collar_mem_cutSet hc _ hone) (mem_range_self u)⟩
  convert isPreconnected_range (f := j) (hj₀.subtype_mk _)
  refine Subset.antisymm (fun z hz => ?_) (range_subset_iff.2 fun u =>
    hbP.superset (.inl ⟨_, hκ, rfl⟩))
  obtain ⟨⟨u, t⟩, ⟨huT, ht⟩, hut⟩ := hends z hz
  obtain rfl := eq_of_end_mem_piece hι hS hc hint (e := e) hC hκ key hr hloc hPm ht (hut ▸ z.2)
  exact ⟨⟨u, huT⟩, Subtype.ext hut⟩

end NormalSurfaces.TorusUniqueness

end
