/-
A chord system through prescribed discs on a closed surface of genus `g`.
-/
import Canon.Lemmas.Surface.ChordsArcs
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TorusType

/-!
# Chords and arcs through prescribed discs on a closed surface

Let `S` be a Hausdorff space of type `(g, 0, 0)`, a closed orientable surface of genus `g`, and
let `W k`, `k < g`, be charts of `S` with pairwise disjoint closed unit discs.  Then each chart
carries four points of its unit circle whose two chords cross, and `S` carries arcs outside the
discs joining these points in pairs, such that the `2 g` loops made of a chord and an arc
generate the abelianised fundamental group of `S`:
`Surface.IsOfType.exists_chords_arcs_of_closed`.  This is the statement of
`Surface.IsOfType.exists_chords_arcs` for a surface without boundary.

The standard surface cut by a half-space is the complement of a disc in the standard surface,
and its chord system (`Surface.StandardCut.exists_isChordSystem`) is a chord system of the
standard surface (`Surface.StandardModel.exists_isChordSystem`): the charts stay open
embeddings by invariance of domain, the arcs stay disjoint, and the loops still generate, since
filling a disc is surjective on fundamental groups (`Surface.map_surjective_of_compl_disc`) and
the class of a loop in the abelianised fundamental group does not depend on the path that
carries it to the base point (`FundamentalGroup.abelianization_of_mulEquivOfPath_eq`).  The
chord system is carried to `S` by a homeomorphism that matches the discs
(`Surface.IsOfType.exists_homeomorph_image_ball`, `Surface.IsChordSystem.exists_of_homeomorph`).
-/

open Metric Set Topology

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A class of the fundamental group carried to another base point along two paths gives two
conjugate classes: they agree in the abelianised fundamental group. -/
theorem abelianization_of_mulEquivOfPath_eq {z x : X} (r r' : Path z x)
    (l : FundamentalGroup X z) :
    Abelianization.of (fundamentalGroupMulEquivOfPath r l) =
      Abelianization.of (fundamentalGroupMulEquivOfPath r' l) := by
  have h : r'.Homotopic (r.trans (r.symm.trans r')) :=
    ⟨((Path.Homotopy.reflTrans r').symm.trans
      ((Path.Homotopy.reflTransSymm r).hcomp (Path.Homotopy.refl r'))).trans
      (Path.Homotopy.transAssoc r r.symm r')⟩
  rw [fundamentalGroupMulEquivOfPath_congr h, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm, inv_mul_cancel_left]

/-- The class of the loop `q · l · q⁻¹` is the class of the loop `l` carried to the base point
along the reverse of `q`. -/
theorem mulEquivOfPath_symm_fromPath {x z : X} (q : Path x z) (l : Path z z) :
    fundamentalGroupMulEquivOfPath q.symm (fromPath (Path.Homotopic.Quotient.mk l)) =
      fromPath (Path.Homotopic.Quotient.mk (q.trans (l.trans q.symm))) := by
  rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
  rfl

end FundamentalGroup

namespace Surface

namespace StandardModel

/-- **A chord system on the standard surface.**  The standard closed surface of genus `g`
carries `g` charts with pairwise disjoint closed unit discs and a chord system whose chords are
the two diameters of each disc along the axes: the chord system of the standard surface cut by a
half-space, read in the whole surface. -/
theorem exists_isChordSystem (g : ℕ) :
    ∃ (W : Fin g → EuclideanSpace ℝ (Fin 2) → standard g)
      (hW : ∀ k, IsOpenEmbedding (W k)),
      Pairwise (fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) ∧
      ∃ (ca : ∀ k, Path (W k (axisPoints 2)) (W k (axisPoints 0)))
        (cb : ∀ k, Path (W k (axisPoints 3)) (W k (axisPoints 1))),
        IsChordSystem W (fun k => (hW k).continuous) (fun _ => axisPoints) ca cb := by
  obtain ⟨W₀, hW₀, hdisj₀, ca₀, cb₀, ⟨-, -, hda, hdb, hab, hne⟩, hgen₀⟩ :=
    StandardCut.exists_isChordSystem g
  -- the inclusion of the cut surface
  let ι : C(↥(StandardCut.carrier g), standard g) :=
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hι : IsEmbedding ι := IsEmbedding.inclusion fun q hq => hq.1
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the charts of the cut surface are charts of the whole surface
  have hW : ∀ k, IsOpenEmbedding fun x => ι (W₀ k x) := by
    intro k
    obtain ⟨D, e, -, -, he⟩ := StandardCut.exists_homeomorph_compl_disc g
    have h := isOpenEmbedding_subtype_val_comp (f := fun x => e (W₀ k x))
      (e.isOpenEmbedding.comp (hW₀ k)) isPlanarAt_euclideanSpace hM
    have heq : (fun x => ι (W₀ k x)) = fun x => ((e (W₀ k x) : _) : standard g) :=
      funext fun x => Subtype.ext (he _).symm
    rw [heq]
    exact h
  have himg : ∀ k, (fun x => ι (W₀ k x)) '' closedBall 0 1 = ι '' (W₀ k '' closedBall 0 1) :=
    fun k => (image_image ι (W₀ k) _).symm
  refine ⟨fun k x => ι (W₀ k x), hW, fun k l hkl => ?_,
    fun k => (ca₀ k).map ι.continuous, fun k => (cb₀ k).map ι.continuous,
    ⟨fun k t => hM _, fun k t => hM _, ?_, ?_,
      fun k l t t' e => hab k l t t' (hι.injective e),
      fun k l hkl t t' => ⟨fun e => (hne k l hkl t t').1 (hι.injective e),
        fun e => (hne k l hkl t t').2 (hι.injective e)⟩⟩, ?_⟩
  · show Disjoint ((fun x => ι (W₀ k x)) '' closedBall 0 1)
      ((fun x => ι (W₀ l x)) '' closedBall 0 1)
    rw [himg k, himg l]
    exact (disjoint_image_iff hι.injective).2 (hdisj₀ hkl)
  · rintro k l t ⟨x, hx, e⟩
    exact hda k l t ⟨x, hx, hι.injective e⟩
  · rintro k l t ⟨x, hx, e⟩
    exact hdb k l t ⟨x, hx, hι.injective e⟩
  · intro x₀ qa qb
    have hcut := StandardCut.isOfType_carrier g
    have := hcut.pathConnectedSpace
    have : PathConnectedSpace (standard g) :=
      isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
    obtain ⟨y₀⟩ := hcut.nonempty
    -- filling the cap is surjective on fundamental groups
    obtain ⟨D, hD, hball, -, -⟩ := StandardCut.exists_isOpenEmbedding_cap g
    have hrange : range ι = (D '' ball 0 1)ᶜ := by
      rw [hball]
      ext q
      constructor
      · rintro ⟨y, rfl⟩
        exact not_lt.2 y.2.2
      · intro hq
        exact ⟨⟨q.1, q.2, not_lt.1 hq⟩, rfl⟩
    have h1 := map_surjective_of_compl_disc D hD ι hι hrange y₀
    let c : Path (ι y₀) x₀ := PathConnectedSpace.somePath _ _
    let φ : FundamentalGroup ↥(StandardCut.carrier g) y₀ →* FundamentalGroup (standard g) x₀ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath c).toMonoidHom.comp
        (FundamentalGroup.map ι y₀)
    have hφ : Function.Surjective φ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath c).surjective.comp h1
    -- the generators of the cut surface, at the base point `y₀`
    let pa : ∀ k, Path y₀ (W₀ k (axisPoints 0)) := fun k => PathConnectedSpace.somePath _ _
    let pb : ∀ k, Path y₀ (W₀ k (axisPoints 1)) := fun k => PathConnectedSpace.somePath _ _
    have h0 := hgen₀ y₀ pa pb
    rw [← Sum.elim_range] at h0
    have h2 := Abelianization.closure_range_map_eq_top hφ h0
    -- the image of a loop of the cut surface is conjugate to the loop of the whole surface
    have key : ∀ {a b : EuclideanSpace ℝ (Fin 2)} (k : Fin g) (p : Path y₀ (W₀ k a))
        (q : Path x₀ (ι (W₀ k a))) (r₀ : Path (W₀ k b) (W₀ k a)),
        Abelianization.map φ (Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (p.trans
            (((chordPath (W₀ k) (hW₀ k).continuous a b).trans r₀).trans p.symm))))) =
        Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (q.trans
            (((chordPath (fun x => ι (W₀ k x)) (hW k).continuous a b).trans
              (r₀.map ι.continuous)).trans q.symm)))) := by
      intro a b k p q r₀
      have hc : (((chordPath (W₀ k) (hW₀ k).continuous a b).map ι.continuous).cast rfl
          rfl).Homotopic (chordPath (fun x => ι (W₀ k x)) (hW k).continuous a b) := by
        have e : ((chordPath (W₀ k) (hW₀ k).continuous a b).map ι.continuous).cast rfl rfl =
            chordPath (fun x => ι (W₀ k x)) (hW k).continuous a b := by
          ext t
          rfl
        rw [e]
      have hmap := FundamentalGroup.map_fromPath_trans_trans_symm ι rfl rfl p
        (chordPath (W₀ k) (hW₀ k).continuous a b) r₀ (p.map ι.continuous)
        (chordPath (fun x => ι (W₀ k x)) (hW k).continuous a b) (r₀.map ι.continuous)
        (fun t => rfl) hc (fun t => rfl)
      rw [Abelianization.map_of]
      show Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath c
        (FundamentalGroup.map ι y₀ _)) = _
      rw [hmap, ← FundamentalGroup.mulEquivOfPath_symm_fromPath,
        ← FundamentalGroup.mulEquivOfPath_symm_fromPath,
        ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact FundamentalGroup.abelianization_of_mulEquivOfPath_eq _ _ _
    rw [← h2, ← Sum.elim_range]
    congr 2
    funext x
    rcases x with k | k
    · exact (key k (pa k) (qa k) (ca₀ k)).symm
    · exact (key k (pb k) (qb k) (cb₀ k)).symm

end StandardModel

/-- **Chords and arcs through prescribed discs on a closed surface.** Let `S` be a Hausdorff
space of type `(g, 0, 0)` and `W k`, `k < g`, open embeddings of the plane into `S` with pairwise
disjoint closed unit discs.  Then there are points `P k 0, …, P k 3` on the unit circle, distinct
for each `k`, such that the chords from `P k 0` to `P k 2` and from `P k 1` to `P k 3` cross, and
arcs `ca k` from `W k (P k 2)` to `W k (P k 0)` and `cb k` from `W k (P k 3)` to `W k (P k 1)`
through planar points, which meet the closed discs only at their ends and are pairwise disjoint,
such that the loops made of a chord and its arc, carried to any base point along any paths,
generate the abelianised fundamental group of `S`. -/
theorem IsOfType.exists_chords_arcs_of_closed {S : Type*} [TopologicalSpace S] [T2Space S]
    {g : ℕ} (h : IsOfType S g 0 0) (W : Fin g → EuclideanSpace ℝ (Fin 2) → S)
    (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        (∀ k t, IsPlanarAt (ca k t)) ∧ (∀ k t, IsPlanarAt (cb k t)) ∧
        (∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t t', ca k t ≠ cb l t') ∧
        (∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t') ∧
        ∀ (x₀ : S) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1))),
          Subgroup.closure
            (Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qa k).trans
                  (((chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
                    (qa k).symm))))) ∪
              Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qb k).trans
                  (((chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
                    (qb k).symm)))))) = ⊤ := by
  -- a chord system on the standard surface, and a homeomorphism matching the discs
  obtain ⟨W₀, hW₀, hdisj₀, ca₀, cb₀, hsys⟩ := StandardModel.exists_isChordSystem g
  obtain ⟨Θ, hΘ⟩ := IsOfType.exists_homeomorph_image_ball
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))) h hW₀ hW hdisj₀ hdisj
  obtain ⟨P, h1, h2, h3, ca, cb, ⟨h4, h5, h6, h7, h8, h9⟩, h10⟩ :=
    IsChordSystem.exists_of_homeomorph hW₀ hW Θ hΘ hsys
  exact ⟨P, h1, h2, h3, ca, cb, h4, h5, h6, h7, h8, h9, h10⟩

end Surface
