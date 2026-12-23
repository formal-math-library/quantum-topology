import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maps with a track that fix the pieces of a collared set

Let a homeomorphism keep a collared set and have a loop track that fixes the vertices of its tree.
It fixes the edges, so on a π₁-injective set it has a loop track within the set. When it is the
identity on the set, with a trivial track there, it fixes the classes of paths between points of
the set and keeps the two sides.

## Main results

* `Canon.TwoSidedCut.exists_track_surface`
* `Canon.TwoSidedCut.fixesPathClasses_surface`
* `Canon.TwoSidedCut.eventually_keeps_side`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] {x₀ : M} (C : TwoSidedCut M) {f : M ≃ₜ M}
  {p : Quotient x₀ (f x₀)} (hp : IsLoopTrack (f : C(M, M)) p)

private theorem cast_trans_eq {a x x' y : M} (hx : x' = x) (P : Quotient a x)
    (c : Quotient x' y) : (P.cast rfl hx).trans c = P.trans (c.cast hx.symm rfl) := by
  subst hx
  simp

private theorem trans_left_cancel {a x y : M} (P : Quotient a x) {c d : Quotient x y}
    (h : P.trans c = P.trans d) : c = d := by
  simpa [← Path.Homotopic.Quotient.trans_assoc] using congrArg (fun q => P.symm.trans q) h

include hp in
/-- A homeomorphism fixing the piece of a class in a π₁-injective set has a loop track in the
set. -/
theorem exists_track_surface (hS : f '' C.surface = C.surface) (hinj : IsPi1Injective C.surface)
    {s : M} (hs : s ∈ C.surface) (P : Quotient x₀ s)
    (he : Piece.push hp (C.mapsTo_surface hS) (Piece.of hs P) = Piece.of hs P) :
    ∃ ξ : Quotient (⟨s, hs⟩ : C.surface) ⟨f s, C.mapsTo_surface hS hs⟩,
      IsLoopTrack ((f.image C.surface).trans (Homeomorph.setCongr hS) : C(C.surface, C.surface))
        ξ ∧
      p.trans (P.map (f : C(M, M))) = P.trans (ξ.map ⟨Subtype.val, continuous_subtype_val⟩) := by
  rw [Piece.push_of] at he
  obtain ⟨η, hη, he⟩ := Piece.of_eq_of_iff.1 he.symm
  let ξ : Path (⟨s, hs⟩ : C.surface) ⟨f s, C.mapsTo_surface hS hs⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  let ι : C(C.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hξ : p.trans (P.map (f : C(M, M))) = P.trans ((qmk ξ).map ι) :=
    he.trans (congrArg P.trans (congrArg qmk (Path.ext rfl)))
  refine ⟨qmk ξ, fun δ => hinj ⟨s, hs⟩ ?_, hξ⟩
  have h := hp.trans_map_path P P (δ.map ι)
  rw [hξ, Path.Homotopic.Quotient.trans_assoc (P.trans (δ.map ι)),
    ← Path.Homotopic.Quotient.trans_assoc P.symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc] at h
  show Path.Homotopic.Quotient.map _ ι = Path.Homotopic.Quotient.map δ ι
  erw [quotient_map_trans, quotient_map_trans]
  have hfι : (δ.map ((f.image C.surface).trans (Homeomorph.setCongr hS) :
      C(C.surface, C.surface))).map ι = (δ.map ι).map (f : C(M, M)) := by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact congrArg qmk (Path.ext rfl)
  have hsymm : (qmk ξ).symm.map ι = ((qmk ξ).map ι).symm := congrArg qmk (Path.ext rfl)
  erw [hfι, hsymm]
  erw [trans_left_cancel P h]
  erw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

variable (hfix : ∀ x ∈ C.surface, f x = x)

include hp in
/-- A trivial track at one point of a path connected set fixed pointwise gives one at each. -/
theorem exists_trivial_track [PathConnectedSpace C.surface] {s : M} (hs : s ∈ C.surface)
    (P : Quotient x₀ s) (hP : p.trans (P.map (f : C(M, M))) = P.cast rfl (hfix s hs)) {y : M}
    (hy : y ∈ C.surface) :
    ∃ R : Quotient x₀ y, p.trans (R.map (f : C(M, M))) = R.cast rfl (hfix y hy) := by
  let ξ := (PathConnectedSpace.somePath (⟨s, hs⟩ : C.surface) ⟨y, hy⟩).map continuous_subtype_val
  refine ⟨P.trans (qmk ξ), ?_⟩
  rw [quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc, hP, cast_trans_eq,
    quotient_trans_cast_right]
  refine congrArg P.trans ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun t => hfix _ (Subtype.prop _)))

include hp in
/-- A homeomorphism that is the identity on a path connected set and has a trivial track at one
of its points fixes the classes of paths between its points. -/
theorem fixesPathClasses_surface [PathConnectedSpace C.surface] {s : M} (hs : s ∈ C.surface)
    (P : Quotient x₀ s) (hP : p.trans (P.map (f : C(M, M))) = P.cast rfl (hfix s hs)) :
    FixesPathClasses C.surface (f : C(M, M)) := by
  intro x hx y hy γ
  obtain ⟨Q, hQ⟩ := C.exists_trivial_track hp hfix hs P hP hx
  obtain ⟨R, hR⟩ := C.exists_trivial_track hp hfix hs P hP hy
  refine ⟨hfix x hx, hfix y hy, ?_⟩
  have h := hp.trans_map_path Q R (qmk γ)
  rw [hQ, hR, Path.Homotopic.Quotient.trans_assoc (Q.trans (qmk γ)), ← quotient_trans_cast_right,
    Path.Homotopic.Quotient.symm_trans, ← quotient_trans_cast_right,
    Path.Homotopic.Quotient.trans_refl, cast_trans_eq, quotient_trans_cast_right] at h
  have h' := trans_left_cancel Q h
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq] at h'
  exact h'.pathCast rfl (hfix y hy).symm

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))

include hp hloc in
/-- A homeomorphism that fixes the vertices of the tree fixes its edges. -/
theorem push_surface_eq_self (hS : f '' C.surface = C.surface)
    (hv : ∀ v, Piece.push hp (C.mapsTo_compl hS) v = v) (e : Piece x₀ C.surface) :
    Piece.push hp (C.mapsTo_surface hS) e = e := by
  set e' := Piece.push hp (C.mapsTo_surface hS) e
  have h1 := C.push_side_eq hp hS (neg_ne_zero.2 one_ne_zero) e
  have h2 := C.push_side_eq hp hS one_ne_zero e
  rw [hv] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) (C.minus_ne_plus_self hloc e)
  · exact (C.ends_injective hloc h1 h2).symm
  · exact absurd ⟨h1, h2⟩ (C.minus_ne_plus hloc e e')
  · exact absurd (h1.trans h2.symm) (C.minus_ne_plus_self hloc e)

include hp hfix hloc in
/-- A homeomorphism that is the identity on the set, with a trivial track at one of its points,
and fixes the vertices keeps the two sides there. -/
theorem eventually_keeps_side [LocallyPathConnectedSpace C.surface]
    (hS : f '' C.surface = C.surface) (hv : ∀ v, Piece.push hp (C.mapsTo_compl hS) v = v) {s : M}
    (hs : s ∈ C.surface) (P : Quotient x₀ s)
    (hP : p.trans (P.map (f : C(M, M))) = P.cast rfl (hfix s hs)) :
    ∀ᶠ z in 𝓝 ((⟨s, hs⟩ : C.surface), (0 : ℝ)),
      z.2 ≠ 0 → ∃ z', f (C.collar z) = C.collar z' ∧ 0 < z.2 * z'.2 := by
  let g : C.surface × ℝ → M := fun z => f (C.collar z)
  have hg : Continuous g := f.continuous.comp C.isOpenEmbedding.continuous
  have hg0 : g (⟨s, hs⟩, 0) ∈ range C.collar := by
    show f (C.collar _) ∈ _
    rw [C.collar_zero, hfix s hs]
    exact C.surface_subset_range hs
  obtain ⟨O₁, hO₁, B₁, hB₁, hOB⟩ := mem_nhds_prod_iff.1
    (hg.continuousAt.preimage_mem_nhds (C.isOpenEmbedding.isOpen_range.mem_nhds hg0))
  obtain ⟨O, ⟨hO, hOc⟩, hOO⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (⟨s, hs⟩ : C.surface)).mem_iff.1 hO₁
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB₁
  filter_upwards [prod_mem_nhds hO (Metric.ball_mem_nhds (0 : ℝ) hδ)] with z hz hz0
  obtain ⟨Γ, hΓ⟩ := (hOc.prod ((convex_ball (0 : ℝ) δ).isPathConnected
    ⟨0, Metric.mem_ball_self hδ⟩)).joinedIn (⟨s, hs⟩, 0)
    ⟨mem_of_mem_nhds hO, Metric.mem_ball_self hδ⟩ z hz
  let γ : Path s (C.collar z) :=
    (Γ.map C.isOpenEmbedding.continuous).cast (C.collar_zero ⟨s, hs⟩).symm rfl
  let γ' : Path s (f (C.collar z)) := (γ.map f.continuous).cast (hfix s hs).symm rfl
  have hγ' : ∀ t, γ' t ∈ range C.collar := fun t =>
    hOB ⟨hOO (hΓ t).1, hball (hΓ t).2⟩
  have hc : C.collar z ∈ C.surfaceᶜ := fun h => hz0 (C.collar_mem_surface_iff.1 h)
  have hpush : Piece.of (C.mapsTo_compl hS hc) (P.trans (qmk γ')) =
      Piece.of hc (P.trans (qmk γ)) := by
    conv_rhs => rw [← hv (Piece.of hc _)]
    rw [Piece.push_of, quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc, hP,
      cast_trans_eq]
    rfl
  obtain ⟨z', hz'⟩ : f (C.collar z) ∈ range C.collar := γ'.target ▸ hγ' 1
  have hz'0 : z'.2 ≠ 0 := fun h => by
    have := C.mapsTo_compl hS hc
    rw [← hz'] at this
    exact this (C.collar_mem_surface_iff.2 h)
  refine ⟨z', hz'.symm, ?_⟩
  by_contra hneg
  have key : ∀ {a : ℝ} (ha : a ≠ 0) (w : C.surface × ℝ) {y : M} (hy : y ∈ C.surfaceᶜ)
      (η : Path s y), (∀ t, η t ∈ range C.collar) → C.collar w = y → 0 < a * w.2 →
      Piece.of hy (P.trans (qmk η)) = C.side ha (Piece.of hs P) := by
    intro a ha w y hy η hη hw haw
    subst hw
    exact C.of_trans_collar hs ha (fun h => by simp [h] at haw) haw η hη P
  rcases hz0.lt_or_gt with hlt | hlt
  · rw [key (neg_ne_zero.2 one_ne_zero) z hc γ (fun t => mem_range_self _) rfl (by linarith),
      key one_ne_zero z' _ γ' hγ' hz' (by
        rcases hz'0.lt_or_gt with h | h
        · exact absurd (mul_pos_of_neg_of_neg hlt h) hneg
        · linarith)] at hpush
    exact C.minus_ne_plus_self hloc _ hpush.symm
  · rw [key one_ne_zero z hc γ (fun t => mem_range_self _) rfl (by linarith),
      key (neg_ne_zero.2 one_ne_zero) z' _ γ' hγ' hz' (by
        rcases hz'0.lt_or_gt with h | h
        · linarith
        · exact absurd (mul_pos hlt h) hneg)] at hpush
    exact C.minus_ne_plus_self hloc _ hpush

end Canon.TwoSidedCut

end
