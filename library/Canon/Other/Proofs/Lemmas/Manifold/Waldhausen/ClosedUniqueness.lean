import Canon.Other.Proofs.Lemmas.GroupTheory.TreeAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CutPaste
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSigns
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BandDescent
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BandSpread
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySeparation
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BundleFlow
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceTrack
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TrackFix
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Inner homeomorphisms of closed Haken manifolds

A homeomorphism that acts as an inner automorphism on the group of a closed manifold is moved,
once it keeps a π₁-injective surface, to one that fixes the tree of the surface, then to one that
is the identity on the surface and fixes its path classes and sides. That one is carried by a
homeomorphism of the cut manifold that fixes the classes of the edge, so it is isotopic to the
identity when the cut manifold is rigid. Moving onto the tree may need a translation: then the cut
manifold is the surface times the interval, and the flow along the fibres translates.

Route: Waldhausen's proof, with the position of the surface and the rigidity of the cut manifold
as hypotheses.

## Main results

* `Canon.TwoSidedCut.exists_isotopic_fixing_tree`
* `Canon.SurfaceBand.exists_isotopic_eqOn`, `Canon.SurfaceBand.exists_product`
* `Canon.isIsotopicToIdRel_of_inner_closed`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- A composite with an isotopy is isotopic to the identity only if the map is. -/
theorem IsIsotopicToIdRel.of_trans {X : Type*} [TopologicalSpace X] {A : Set X} {f χ : X ≃ₜ X}
    (h : IsIsotopicToIdRel A (f.trans χ)) (hχ : IsIsotopicToIdRel A χ) :
    IsIsotopicToIdRel A f := by
  convert h.trans hχ.symm using 1
  ext x
  simp

/-- On a closed orientable surface that is no sphere a loop track is that of an isotopy. -/
theorem IsLoopTrack.exists_isotopy {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : IsOrientableManifold 2 X) (hint : manifoldInterior 2 X = univ)
    (hsph : IsEmpty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {f : X ≃ₜ X} {s : X}
    {ξ : Quotient s (f s)} (hξ : IsLoopTrack (f : C(X, X)) ξ) :
    ∃ G : (ContinuousMap.id X).Homotopy (f : C(X, X)),
      (∀ t, Bijective fun x => G (t, x)) ∧
        (qmk (G.evalAt s) : Quotient s ((f : C(X, X)) s)) = ξ := by
  have := hX.1.t2Space
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hX.isSmoothlyOrientable (n := 2) (M := X)
  let C : ClosedOrientedManifold 2 := { carrier := X, orientation := o }
  have : ConnectedSpace C.carrier := ‹ConnectedSpace X›
  let P : ∀ y, Quotient s y := fun y => qmk (PathConnectedSpace.somePath s y)
  let η : ∀ y, Quotient y (f y) := fun y => (P y).symm.trans (ξ.trans ((P y).map (f : C(X, X))))
  have hη : IsNaturalFamily (f : C(X, X)) η := fun y z c => by
    show c.trans ((P z).symm.trans _) = ((P y).symm.trans _).trans (c.map (f : C(X, X)))
    erw [Path.Homotopic.Quotient.trans_assoc (P y).symm, hξ.trans_map_path (P y) (P z) c]
    rw [Path.Homotopic.Quotient.trans_assoc ((P y).trans c),
      Path.Homotopic.Quotient.trans_assoc (P y),
      ← Path.Homotopic.Quotient.trans_assoc (P y).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨G, hG, hGη⟩ := IsNaturalFamily.exists_isotopy_of_connected (C := C) hsph hη
  refine ⟨G, hG, (hGη s).trans ?_⟩
  show (P s).symm.trans (ξ.trans ((P s).map (f : C(X, X)))) = ξ
  erw [hξ.trans_map (P s)]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

section Topological

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hloc

/-- A homeomorphism with a loop track that keeps a connected collared set can be moved by an
isotopy to one that also fixes the tree, if no vertex is fixed by the group and, when the ends of
an edge have no more symmetry than the edge, some isotopy moves a vertex to a neighbour. -/
theorem TwoSidedCut.exists_isotopic_fixing_tree (C : TwoSidedCut M) [PathConnectedSpace C.surface]
    {x₀ : M} (hfix : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
    (hflow : (∀ (e : Piece x₀ C.surface) (g : FundamentalGroup M x₀),
        g • C.minus e = C.minus e ∨ g • C.plus e = C.plus e → g • e = e) →
      ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ ∃ hφ : φ '' C.surface = C.surface,
        ∃ (K : (ContinuousMap.id M).Homotopy (φ : C(M, M))) (v : Piece x₀ C.surfaceᶜ),
          (C.graph x₀).Adj v (Piece.push (IsLoopTrack.of_homotopy K) (C.mapsTo_compl hφ) v))
    {f : M ≃ₜ M} {p : Quotient x₀ (f x₀)} (hp : IsLoopTrack (f : C(M, M)) p)
    (hf : f '' C.surface = C.surface) :
    ∃ χ : M ≃ₜ M, IsIsotopicToIdRel ∅ χ ∧ ∃ h : (f.trans χ) '' C.surface = C.surface,
      ∃ (q : Quotient x₀ ((f.trans χ) x₀)) (hq : IsLoopTrack (f.trans χ : C(M, M)) q),
        ∀ v, Piece.push hq (C.mapsTo_compl h) v = v := by
  have hT := C.isTree_graph (x₀ := x₀) hloc
  have horb : ∀ a b c d, (C.graph x₀).Adj a b → (C.graph x₀).Adj c d →
      ∃ g : FundamentalGroup M x₀, s(g • a, g • b) = s(c, d) :=
    fun a b c d h h' => C.exists_smul_sym2_eq hloc h h'
  have hauto : ∀ {f : M ≃ₜ M} {p : Quotient x₀ (f x₀)} (hp : IsLoopTrack (f : C(M, M)) p)
      (hf : f '' C.surface = C.surface), ∃ Φ : C.graph x₀ ≃g C.graph x₀,
        (∀ v, Φ v = Piece.push hp (C.mapsTo_compl hf) v) ∧
          ∀ (g : FundamentalGroup M x₀) v, Φ (g • v) = g • Φ v := fun hp hf => by
    obtain ⟨Φ, hΦ⟩ := C.exists_graphIso_push hp hf hloc
    exact ⟨Φ, hΦ, fun g v => by rw [hΦ, hΦ, Piece.push_smul]⟩
  obtain ⟨b⟩ := hT.connected.nonempty
  suffices ∀ n, ∀ (f : M ≃ₜ M) (p : Quotient x₀ (f x₀)) (hp : IsLoopTrack (f : C(M, M)) p)
      (hf : f '' C.surface = C.surface),
      (C.graph x₀).dist (Piece.push hp (C.mapsTo_compl hf) b) b = n →
      ∃ χ : M ≃ₜ M, IsIsotopicToIdRel ∅ χ ∧ ∃ h : (f.trans χ) '' C.surface = C.surface,
        ∃ (q : Quotient x₀ ((f.trans χ) x₀)) (hq : IsLoopTrack (f.trans χ : C(M, M)) q),
          ∀ v, Piece.push hq (C.mapsTo_compl h) v = v from this _ f p hp hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro f p hp hf hn
    obtain ⟨Φ, hΦ, hΦg⟩ := hauto hp hf
    by_cases hb : Φ b = b
    · exact ⟨Homeomorph.refl M, isIsotopicToIdRel_refl _, hf, p, hp, fun v =>
        (hΦ v).symm.trans (TreeSplitting.apply_eq_self_of_fixed hT horb hfix Φ hΦg hb v)⟩
    · have hstab : ∀ (e : Piece x₀ C.surface) (g : FundamentalGroup M x₀),
          g • C.minus e = C.minus e ∨ g • C.plus e = C.plus e → g • e = e := by
        intro e g hg
        have key : ∀ u w, (C.graph x₀).Adj u w → g • u = u → g • w = w := fun u w huw hu => by
          obtain ⟨a, a', -, -, -, honly, hfixed⟩ := TreeSplitting.exists_neighbours_of_ne hT horb
            hfix Φ hΦg C.preservesAdj (C.noInversion hloc) hb u
          rcases honly w huw with rfl | rfl
          exacts [(hfixed g hu).1, (hfixed g hu).2]
        have hadj := C.adj_ends hloc e
        rcases hg with h | h
        · exact C.ends_injective hloc (by rw [C.minus_smul, h])
            (by rw [C.plus_smul, key _ _ hadj h])
        · exact C.ends_injective hloc (by rw [C.minus_smul, key _ _ hadj.symm h])
            (by rw [C.plus_smul, h])
      obtain ⟨φ, hφi, hφ, K, v₁, hadj⟩ := hflow hstab
      obtain ⟨ν, hν, hνg⟩ := hauto (IsLoopTrack.of_homotopy K) hφ
      rw [← hν] at hadj
      -- one step along the translation in the right direction
      have step : ∀ (ψ : M ≃ₜ M) (r : Quotient x₀ (ψ x₀)) (hr : IsLoopTrack (ψ : C(M, M)) r)
          (hψ : ψ '' C.surface = C.surface), IsIsotopicToIdRel ∅ ψ →
          (C.graph x₀).dist (Piece.push hr (C.mapsTo_compl hψ) (Φ b)) b <
            (C.graph x₀).dist (Φ b) b →
          ∃ χ : M ≃ₜ M, IsIsotopicToIdRel ∅ χ ∧ ∃ h : (f.trans χ) '' C.surface = C.surface,
            ∃ (q : Quotient x₀ ((f.trans χ) x₀)) (hq : IsLoopTrack (f.trans χ : C(M, M)) q),
              ∀ v, Piece.push hq (C.mapsTo_compl h) v = v := by
        intro ψ r hr hψ hψi hlt
        rw [hΦ] at hlt
        have himg : (f.trans ψ) '' C.surface = C.surface := by
          rw [show ⇑(f.trans ψ) = ψ ∘ f from rfl, image_comp, hf, hψ]
        rw [Piece.push_push hp hr] at hlt
        obtain ⟨χ, hχ, h, q, hq, hfixv⟩ :=
          IH _ (hlt.trans_eq hn) (f.trans ψ) _ (hp.comp hr) himg rfl
        exact ⟨ψ.trans χ, hψi.trans hχ, h, q, hq, hfixv⟩
      have hφs : φ.symm '' C.surface = C.surface := by
        conv_lhs => rw [← hφ, ← image_comp, φ.symm_comp_self, image_id]
      rcases TreeSplitting.dist_apply_lt_or hT horb hfix ν hνg C.preservesAdj
          (C.noInversion hloc) hadj (v := b) (w := Φ b) hb with h | h
      · exact step φ _ (IsLoopTrack.of_homotopy K) hφ hφi (by rwa [hν] at h)
      · refine step φ.symm _ (IsLoopTrack.of_homotopy (inverseHomotopy K)) hφs hφi.symm ?_
        obtain ⟨w, hw⟩ := ν.surjective (Φ b)
        rw [← hw] at h ⊢
        rw [ν.symm_apply_apply] at h
        rw [hν] at h ⊢
        rwa [Piece.push_inverseHomotopy K]

end Topological

section Band

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {S : Set M} (u : SurfaceBand (∅ : Set M) S) (hS : IsCompact S)
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hloc

/-- A homeomorphism that keeps a connected π₁-injective orientable surface other than the sphere
and fixes its tree can be moved by an isotopy to one that is the identity on the surface, fixes
its path classes and keeps its sides. -/
theorem SurfaceBand.exists_isotopic_eqOn [ConnectedSpace S] (hor : IsOrientableManifold 2 S)
    (hint : manifoldInterior 2 S = univ)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : IsPi1Injective S) {x₀ : M} {f : M ≃ₜ M} {p : Quotient x₀ (f x₀)}
    (hp : IsLoopTrack (f : C(M, M)) p) (hf : f '' S = S)
    (hv : ∀ v, Piece.push hp ((u.twoSidedCut hS).mapsTo_compl hf) v = v) :
    ∃ χ : M ≃ₜ M, IsIsotopicToIdRel ∅ χ ∧ EqOn (f.trans χ) id S ∧
      FixesPathClasses S (f.trans χ : C(M, M)) ∧
      ∀ s : S, ∀ᶠ q in 𝓝 ((s, ⟨0, by norm_num⟩) : S × Icc (-2 : ℝ) 2), (q.2 : ℝ) ≠ 0 →
        ∃ q' : S × Icc (-2 : ℝ) 2,
          (f.trans χ) (u.band q) = u.band q' ∧ 0 < (q.2 : ℝ) * q'.2 := by
  set C := u.twoSidedCut hS
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace C.surface := ‹PathConnectedSpace S›
  have : LocallyPathConnectedSpace C.surface := ‹LocallyPathConnectedSpace S›
  obtain ⟨⟨s, hs⟩⟩ := (inferInstance : Nonempty S)
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ s
  let P : Quotient x₀ s := qmk γ
  obtain ⟨ξ, hξ, hξP⟩ := C.exists_track_surface hp hf hinj hs P
    (C.push_surface_eq_self hp hloc hf hv _)
  let g : S ≃ₜ S := (f.image S).trans (Homeomorph.setCongr hf)
  obtain ⟨G, hG, hGξ⟩ := IsLoopTrack.exists_isotopy (f := g) hor hint hsph hξ
  obtain ⟨φ, hφi, K, hkeep, hKG⟩ := u.exists_spread G hG fun t x hx => absurd hx (notMem_empty _)
  have hφS : ∀ x : S, φ x = f x := fun x => (K.apply_one x).symm.trans
    ((hKG 1 x).trans (congrArg Subtype.val (G.apply_one x)))
  have hfix : ∀ x ∈ C.surface, (f.trans φ.symm) x = x := fun x hx =>
    φ.symm_apply_eq.2 (hφS ⟨x, hx⟩).symm
  have himg : (f.trans φ.symm) '' C.surface = C.surface :=
    (image_congr hfix).trans (image_id' _)
  have hkeep' : ∀ t x, inverseHomotopy K (t, x) ∈ S ↔ x ∈ S := fun t x => by
    show K (_, φ.symm x) ∈ S ↔ _
    rw [hkeep]
    have h1 := hkeep 1 (φ.symm x)
    rw [K.apply_one] at h1
    simpa using h1.symm
  have hp' := hp.comp (IsLoopTrack.of_homotopy (x₀ := x₀) (inverseHomotopy K))
  -- the track at the point of the surface is trivial
  have hP : Quotient.trans (x₁ := (f.trans φ.symm) x₀)
      ((qmk ((inverseHomotopy K).evalAt x₀) : Quotient x₀ (φ.symm x₀)).trans
        (p.map (φ.symm : C(M, M)))) (P.map (f.trans φ.symm : C(M, M))) =
      P.cast rfl (hfix s hs) := by
    rw [show (P.map (f.trans φ.symm : C(M, M))) =
      (P.map (f : C(M, M))).map (φ.symm : C(M, M)) from rfl]
    erw [Path.Homotopic.Quotient.trans_assoc, ← quotient_map_trans, hξP,
      evalAt_trans_map (inverseHomotopy K), Path.Homotopic.Quotient.trans_assoc]
    rw [← hGξ]
    have hpath : ((inverseHomotopy K).evalAt (f s) : Path (f s) (φ.symm (f s))) =
        ((G.evalAt ⟨s, hs⟩).map continuous_subtype_val).symm.cast rfl (hfix s hs) :=
      Path.ext (funext fun t => by
        show K (_, φ.symm (f s)) = _
        rw [show φ.symm (f s) = ((⟨s, hs⟩ : S) : M) from hfix s hs, hKG]
        rfl)
    erw [hpath, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_symm]
    erw [← quotient_trans_cast_right, ← quotient_trans_cast_right,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    rfl
  have hv' : ∀ v, Piece.push hp' (C.mapsTo_compl himg) v = v := fun v => by
    refine (Piece.push_push hp (IsLoopTrack.of_homotopy (inverseHomotopy K)) (C.mapsTo_compl hf)
      (show MapsTo (φ.symm : C(M, M)) C.surfaceᶜ C.surfaceᶜ from fun x hx h =>
        hx ((hkeep' 1 x).1 (((inverseHomotopy K).apply_one x).symm ▸ h))) v).symm.trans ?_
    rw [hv]
    exact Piece.push_of_homotopy (W := C.surfaceᶜ) _ (fun t x hx h => hx ((hkeep' t x).1 h)) _ v
  refine ⟨φ.symm, hφi.symm, hfix, C.fixesPathClasses_surface hp' hfix hs P hP, fun s' => ?_⟩
  -- the sides, read in the band
  obtain ⟨γ'⟩ := PathConnectedSpace.joined (⟨s, hs⟩ : S) s'
  have hP' : ∃ R : Quotient x₀ (s' : M), Quotient.trans (x₁ := (f.trans φ.symm) x₀)
      ((qmk ((inverseHomotopy K).evalAt x₀) : Quotient x₀ (φ.symm x₀)).trans
        (p.map (φ.symm : C(M, M)))) (R.map (f.trans φ.symm : C(M, M))) =
      R.cast rfl (hfix s' s'.2) := C.exists_trivial_track hp' hfix hs P hP s'.2
  obtain ⟨R, hR⟩ := hP'
  have hev := C.eventually_keeps_side hp' hfix hloc himg hv' s'.2 R hR
  have hev' : ∀ᶠ x in 𝓝 (s' : M), x ∉ S → ∃ z z' : C.surface × ℝ, x = C.collar z ∧
      (f.trans φ.symm) x = C.collar z' ∧ 0 < z.2 * z'.2 := by
    have h := Filter.image_mem_map (m := C.collar) hev
    rw [C.isOpenEmbedding.map_nhds_eq, C.collar_zero] at h
    filter_upwards [h]
    rintro x ⟨z, hz, rfl⟩ hx
    obtain ⟨z', h1, h2⟩ := hz fun h => hx (C.collar_mem_surface_iff.2 h)
    exact ⟨z, z', rfl, h1, h2⟩
  have hband : u.band (s', ⟨0, by norm_num⟩) = s' := u.band_zero s'
  filter_upwards [(u.isClosedEmbedding.continuous.tendsto' _ _ hband).eventually hev'] with q hq hq0
  obtain ⟨z, z', hz, hz', hpos⟩ := hq fun h => hq0 ((u.band_mem_iff_mem q).1 h)
  obtain ⟨t, ht, ht0⟩ := u.exists_twoSidedCut_collar hS z.1 (left_ne_zero_of_mul hpos.ne')
  obtain ⟨t', ht', ht'0⟩ := u.exists_twoSidedCut_collar hS z'.1 (right_ne_zero_of_mul hpos.ne')
  obtain rfl : q = (z.1, t) := u.isClosedEmbedding.injective (hz.trans ht)
  refine ⟨(z'.1, t'), hz'.trans ht', ?_⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (pos_of_mul_pos_right ht0 h1.le) (pos_of_mul_pos_right ht'0 h2.le)
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right ht0 h1.le) (neg_of_mul_pos_right ht'0 h2.le)

omit [CompactSpace M] in
/-- When the ends of the edges have no more symmetry than the edges and the side that models the
core is peripherally rigid, the core is the product of the middle with the interval. -/
theorem SurfaceBand.exists_product [ConnectedSpace S]
    (hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hor : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : IsPi1Injective S) {x₀ : M}
    (hfix : ∀ v : Piece x₀ Sᶜ, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
    (hstab : ∀ (e : Piece x₀ (u.twoSidedCut hS).surface) (g : FundamentalGroup M x₀),
      g • (u.twoSidedCut hS).minus e = (u.twoSidedCut hS).minus e ∨
        g • (u.twoSidedCut hS).plus e = (u.twoSidedCut hS).plus e → g • e = e)
    {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {k : P → ℝ} (hk : Chartwise.IsCompactSide k)
    (hkb : Chartwise.SpheresBoundBalls {x | 0 < k x}) (hkne : {x | 0 ≤ k x} ≠ univ)
    (hrig : Chartwise.IsPeripherallyRigid P k) (e : u.core ≃ₜ {x // 0 ≤ k x})
    (he : ∀ x : u.core, k (e x).1 = 0 ↔ (x : M) ∈ u.edge) :
    ∃ (g : S ≃ₜ S) (Ψ : S × I ≃ₜ u.core),
      (∀ x, (Ψ (x, 0) : M) = u.band (x, ⟨-1, by norm_num⟩)) ∧
        ∀ x, (Ψ (x, 1) : M) = u.band (g x, ⟨1, by norm_num⟩) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hSc : IsClosedTopologicalManifold 2 S :=
    ⟨inferInstance, hor.1.t2Space, hor.1.secondCountable, hint⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have := hor.infinite_fundamentalGroup hint hsph s
  have : PathConnectedSpace u.core := u.pathConnectedSpace_core hloc hS hfix hstab
  let m₀ : Icc (-2 : ℝ) 2 := ⟨-1, by norm_num⟩
  let m₁ : Icc (-2 : ℝ) 2 := ⟨1, by norm_num⟩
  have hm₀ : |(m₀ : ℝ)| = 1 := by simp [m₀]
  have hm₁ : |(m₁ : ℝ)| = 1 := by simp [m₁]
  have hb₀ := u.bijective_map_copy hS hinj hnice hstab m₀ hm₀ s
  have hb₁ := u.bijective_map_copy hS hinj hnice hstab m₁ hm₁ s
  obtain ⟨g, w, hw⟩ := exists_homeomorph_conjugating hSc hSc hor hor hb₀ hb₁
    (qmk (PathConnectedSpace.somePath (u.copy m₀ hm₀ s) (u.copy m₁ hm₁ s)))
  have hmem : ∀ (a : Icc (-2 : ℝ) 2) (ha : |(a : ℝ)| = 1) x, k (e (u.copy a ha x)).1 = 0 :=
    fun a ha x => (he _).2 (.inr ⟨(x, a), ha, rfl⟩)
  let toEdge : ∀ (a : Icc (-2 : ℝ) 2), |(a : ℝ)| = 1 → C(S, {x // k x = 0}) := fun a ha =>
    ⟨fun x => ⟨(e (u.copy a ha x)).1, hmem a ha x⟩, (continuous_subtype_val.comp
      (e.continuous.comp (u.copy a ha).continuous)).subtype_mk _⟩
  let i₀ := toEdge m₀ hm₀
  let i₁ := (toEdge m₁ hm₁).comp (g : C(S, S))
  have hval : ∀ (a : Icc (-2 : ℝ) 2) (ha : |(a : ℝ)| = 1) x b hb y,
      toEdge a ha x = toEdge b hb y → (x, a) = (y, b) := fun a ha x b hb y h =>
    u.isClosedEmbedding.injective (congrArg Subtype.val (e.injective (Subtype.ext
      (congrArg (fun z : {x // k x = 0} => (z : P)) h)) : u.copy a ha x = u.copy b hb y))
  have hne : m₀ ≠ m₁ := fun h => by simp [m₀, m₁] at h; norm_num at h
  have hcompl : IsCompl (range i₀) (range i₁) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun z _ => ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hne (congrArg Prod.snd (hval _ _ _ _ _ _ hy.symm))
    · obtain ⟨y, hy⟩ := e.surjective (Chartwise.edgeIncl k z)
      rcases (he y).1 (by rw [hy]; exact z.2) with ⟨h, -⟩ | ⟨q, hq, hqy⟩
      · exact absurd h (notMem_empty _)
      have hz : ∀ ha, toEdge q.2 ha q.1 = z := fun ha => Subtype.ext (by
        show (e (u.copy q.2 ha q.1)).1 = z.1
        rw [show u.copy q.2 ha q.1 = y from Subtype.ext hqy, hy]
        rfl)
      rcases (abs_eq one_pos.le).1 hq with h | h
      · refine .inr ⟨g.symm q.1, ?_⟩
        show toEdge m₁ hm₁ (g (g.symm q.1)) = z
        rw [g.apply_symm_apply]
        have e' : q.2 = m₁ := Subtype.ext h
        obtain ⟨x, t⟩ := q
        change t = m₁ at e'
        subst e'
        exact hz _
      · refine .inl ⟨q.1, ?_⟩
        have e' : q.2 = m₀ := Subtype.ext h
        obtain ⟨x, t⟩ := q
        change t = m₀ at e'
        subst e'
        exact hz _
  have hc : IsPreconnected {x | 0 ≤ k x} := by
    rw [show {x | 0 ≤ k x} = range fun x => (e x : P) from
      (Subtype.range_coe.symm.trans (e.surjective.range_comp Subtype.val).symm)]
    exact isPreconnected_range (continuous_subtype_val.comp e.continuous)
  obtain ⟨Φ, hΦ⟩ := hk.exists_homeomorph_prod_of_bijective hkb hc hkne hrig (i₀ := i₀) (i₁ := i₁)
    (fun x y h => (Prod.mk.inj (hval _ _ _ _ _ _ h)).1)
    (fun x y h => g.injective (Prod.mk.inj (hval _ _ _ _ _ _ h)).1) hcompl (a := s) (by
      rw [show (Chartwise.edgeIncl k).comp i₀ =
        (e : C(u.core, {x // 0 ≤ k x})).comp (u.copy m₀ hm₀) from rfl,
        funext (fundamentalGroup_map_comp_apply (e : C(u.core, {x // 0 ≤ k x})) (u.copy m₀ hm₀) s)]
      exact (fundamentalGroup_map_bijective_of_homeomorph e _).comp hb₀)
    (w.map (e : C(u.core, {x // 0 ≤ k x}))) fun β => by
      have := congrArg (fun r => Path.Homotopic.Quotient.map r (e : C(u.core, {x // 0 ≤ k x})))
        (hw β)
      simp only [quotient_map_trans, quotient_map_symm] at this
      induction β using Path.Homotopic.Quotient.ind with | mk l => exact this
  refine ⟨g, Φ.trans e.symm, fun x => ?_, fun x => ?_⟩
  · show (e.symm (Φ (x, 0)) : M) = _
    rw [(hΦ x).1, show Chartwise.edgeIncl k (i₀ x) = e (u.copy m₀ hm₀ x) from rfl,
      e.symm_apply_apply]
    rfl
  · show (e.symm (Φ (x, 1)) : M) = _
    rw [(hΦ x).2, show Chartwise.edgeIncl k (i₁ x) = e (u.copy m₁ hm₁ (g x)) from rfl,
      e.symm_apply_apply]
    rfl

end Band

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A homeomorphism of a closed orientable manifold, in which spheres bound balls, that acts on
the group as an inner automorphism is isotopic to the identity, if for a connected π₁-injective
surface that is no sphere the cut manifold is rigid, both peripherally and up to isotopy, and the
surface's images can be moved back to it. -/
theorem isIsotopicToIdRel_of_inner_closed (hor : IsOrientableManifold 3 M)
    (hB : Chartwise.SpheresBoundBalls (univ : Set M)) {S : Set M}
    (hS : letI := spaceHalfCharts M; haveI := isManifold_spaceHalfCharts M
      IsSmoothTwoSidedSurface S) (hconn : IsConnected S)
    (hinj : IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hrig : ∀ k : M → ℝ, Chartwise.IsCompactSide k → {x | 0 ≤ k x} ≠ univ →
      Chartwise.SpheresBoundBalls {x | 0 < k x} → Chartwise.DiscsRetreat univ {x | 0 ≤ k x} →
      Chartwise.IsIsotopicallyRigid k)
    {x₀ : M}
    (hpos : ∀ f : M ≃ₜ M,
      InducesOnFundamentalGroup (f : C(M, M)) (MonoidHom.id (FundamentalGroup M x₀)) →
      ∃ φ, IsIsotopicToIdRel ∅ φ ∧ φ '' (f '' S) = S)
    (hperi : ∀ k : M → ℝ, Chartwise.IsCompactSide k → {x | 0 ≤ k x} ≠ univ →
      Chartwise.SpheresBoundBalls {x | 0 < k x} → Chartwise.DiscsRetreat univ {x | 0 ≤ k x} →
      Chartwise.IsPeripherallyRigid M k)
    {f : M ≃ₜ M}
    (hf : InducesOnFundamentalGroup (f : C(M, M)) (MonoidHom.id (FundamentalGroup M x₀))) :
    IsIsotopicToIdRel ∅ f := by
  let := spaceHalfCharts M
  have := isManifold_spaceHalfCharts M
  have hint3 : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace (n := 3)
  have hbd : manifoldBoundary 3 M = ∅ := manifoldBoundary_eq_empty_iff.2 hint3
  have := hor.1.locallyPathConnectedSpace
  have := hor.1.secondCountable
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x => exists_nhds_loops_nullhomotopic_of_model (𝓡 3) x
  have hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun x O hO =>
    let ⟨N, hNO, hN, hxN, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
    ⟨N, hN, hxN, hNO, hs⟩
  have hSint : manifoldInterior 2 S = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hS.boundary_eq.trans (by rw [hbd, inter_empty])))
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hconn
  have hScpt : IsCompact S := hS.1.isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScpt
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  let u : SurfaceBand (∅ : Set M) S :=
    { band := (D.surfaceBand hS.1).band
      isClosedEmbedding := (D.surfaceBand hS.1).isClosedEmbedding
      isOpen_inside := (D.surfaceBand hS.1).isOpen_inside
      band_zero := (D.surfaceBand hS.1).band_zero
      band_mem_iff := fun _ => iff_of_false (notMem_empty _) (notMem_empty _) }
  set C := u.twoSidedCut hScpt with hC
  have : ConnectedSpace C.surface := ‹ConnectedSpace S›
  have : Nonempty C.surface := hconn.nonempty.to_subtype
  have hor2 : IsOrientableManifold 2 S := C.isOrientableManifold_surface hor hSint
  have : LocallyPathConnectedSpace C.surface := hor2.1.locallyPathConnectedSpace
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the cut manifold
  obtain ⟨k, e, hk, hkb, hkne, hkd, hke⟩ := CutFrame.exists_closedCutSide hB hconn.nonempty hinj hS
    (hS.infinite_fundamentalGroup_component hor hbd hconn hsph) D
  let e' : u.core ≃ₜ {x // 0 ≤ k x} :=
    (Homeomorph.setCongr (D.surfaceBand_core hS.1)).trans e
  have hedge : ∀ x : u.core, k (e' x).1 = 0 ↔ (x : M) ∈ u.edge := fun x => by
    rw [show (e' x).1 = (e ⟨x, (D.surfaceBand_core hS.1).le x.2⟩).1 from rfl, hke]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact .inr ⟨(z.1, ⟨z.2, abs_le.1 (le_of_eq_of_le hz one_le_two)⟩), hz, hzx⟩
    · rintro (⟨h, -⟩ | ⟨z, hz, hzx⟩)
      · exact absurd h (notMem_empty _)
      · exact ⟨(z.1, ⟨z.2, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩), hz, hzx⟩
  -- a fibred cut has a flow
  have hflow : (∀ (e : Piece x₀ C.surface) (g : FundamentalGroup M x₀),
        g • C.minus e = C.minus e ∨ g • C.plus e = C.plus e → g • e = e) →
      ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ ∃ hφ : φ '' C.surface = C.surface,
        ∃ (K : (ContinuousMap.id M).Homotopy (φ : C(M, M))) (v : Piece x₀ C.surfaceᶜ),
          (C.graph x₀).Adj v
            (Piece.push (IsLoopTrack.of_homotopy K) (C.mapsTo_compl hφ) v) := fun hstab => by
    obtain ⟨g, Ψ, h0, h1⟩ :=
      u.exists_product hScpt hloc hnice hor2 hSint hsph hinj
        (C.exists_smul_ne hint3 hSint hinj hsph)
        hstab hk hkb hkne (hperi k hk hkne hkb hkd) e' hedge
    exact u.exists_flow hScpt hconn.nonempty hloc Ψ g h0 h1
  -- onto the surface
  obtain ⟨φ₁, hφ₁, hφ₁S⟩ := hpos f hf
  refine IsIsotopicToIdRel.of_trans (χ := φ₁) ?_ hφ₁
  obtain ⟨q₀, hq₀⟩ := hf
  obtain ⟨K₁, -, -⟩ := hφ₁.exists_homotopy
  have hp₀ : IsLoopTrack (f : C(M, M)) (qmk q₀).symm := fun γ => by
    have h := hq₀ γ
    rw [quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]
    exact h.symm
  have hp₁ := hp₀.comp (IsLoopTrack.of_homotopy (x₀ := x₀) K₁)
  have hf₁ : (f.trans φ₁) '' C.surface = C.surface := by
    rw [show ⇑(f.trans φ₁) = φ₁ ∘ f from rfl, image_comp]
    exact hφ₁S
  -- onto the tree
  obtain ⟨χ, hχ, hf₂, p₂, hp₂, hv⟩ := C.exists_isotopic_fixing_tree hloc (x₀ := x₀)
    (C.exists_smul_ne hint3 hSint hinj hsph) hflow (f := f.trans φ₁) hp₁ hf₁
  refine IsIsotopicToIdRel.of_trans (χ := χ) ?_ hχ
  -- onto the identity of the surface
  obtain ⟨ψ, hψ, hfix, hcl, hside⟩ :=
    u.exists_isotopic_eqOn hScpt hloc hor2 hSint hsph hinj hp₂ hf₂ hv
  refine IsIsotopicToIdRel.of_trans (χ := ψ) ?_ hψ
  -- into the cut manifold
  obtain ⟨g, hg, hge⟩ := u.exists_core_lift hfix hside
  have hgcl := u.fixesPathClasses_edge hnice hinj hcl hg hge
  have hg' : FixesPathClasses {x : {x // 0 ≤ k x} | k x = 0}
      (e'.symm.trans (g.trans e') : C({x // 0 ≤ k x}, {x // 0 ≤ k x})) := by
    refine (FixesPathClasses.comap (j := (e'.symm : C({x // 0 ≤ k x}, u.core)))
      e'.symm.injective (fun x y p q h => ?_) (fun y => ?_) hgcl).mono fun x hx => ?_
    · exact (quotientHomeomorphEquiv e'.symm rfl rfl).injective
        (congrArg (fun r => Path.Homotopic.Quotient.cast r rfl rfl) h)
    · show g (e'.symm y) = e'.symm (e' (g (e'.symm y)))
      rw [e'.symm_apply_apply]
    · show (e'.symm x : M) ∈ u.edge
      rw [← hedge, e'.apply_symm_apply]
      exact hx
  have hiso := (hrig k hk hkne hkb hkd _ hg').conj e'.symm
  refine (u.isIsotopicToIdRel_of_core hg ?_).mono (empty_subset _)
  convert hiso using 1
  · ext x
    refine ⟨fun hx => ⟨e' x, (hedge x).2 hx, e'.symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    show (e'.symm y : M) ∈ u.edge
    rw [← hedge, e'.apply_symm_apply]
    exact hy
  · ext x
    simp

end Canon

end
