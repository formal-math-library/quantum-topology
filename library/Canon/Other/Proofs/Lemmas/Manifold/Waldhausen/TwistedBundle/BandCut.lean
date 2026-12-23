import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# Cutting along the band of a carving

The boundary cut along the middle of the band maps to the manifold cut along it. When the band is
boundary incompressible this map of trees has no folds, so points of the outer colour that are
joined in the body along a path homotopic to one in the boundary are so joined in the outer
colour.

## Main definitions

* `Canon.Carving.coreCut`: the middle of the band with the band as collar.

## Main results

* `Canon.Carving.homotopic_body`: paths in the body homotopic in the manifold are homotopic there.
* `Canon.Carving.IsBoundaryIncompressible.exists_path_outer`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- Pieces with one image over a part have one image over every part above it. -/
theorem Piece.map_eq_map_of_subset {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {x₀ : X}
    {A : Set X} {B B' : Set M} (f : C(X, M)) (hf : MapsTo f A B) (hf' : MapsTo f A B')
    (hBB : B ⊆ B') {u v : Piece x₀ A} (h : Piece.map f hf u = Piece.map f hf v) :
    Piece.map f hf' u = Piece.map f hf' v := by
  obtain ⟨x, hx, p, rfl⟩ := u.exists_of
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at h ⊢
  obtain ⟨η, hη, he⟩ := h
  exact ⟨η, fun t => hBB (hη t), he⟩

/-- An equation between composites with cast middle parts holds of the parts uncast. -/
theorem quotient_trans_cast_eq {X : Type*} [TopologicalSpace X] {a a' c c' d d' : X}
    {s : Quotient a a'} {o : Quotient a c} {o' : Quotient a' c'} {e : Path d d'} (hc : c = d)
    (hc' : c' = d') (h : s.trans (o'.cast rfl hc'.symm) = (o.cast rfl hc.symm).trans (qmk e)) :
    o.trans (qmk (e.cast hc hc')) = s.trans o' := by
  subst hc hc'
  simpa using h.symm

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W)

/-- The middle of the band with the band as collar. -/
def coreCut : TwoSidedCut W := TwoSidedCut.ofBand K.isEmbedding_band K.isOpen_openBand

theorem coreCut_surface :
    K.coreCut.surface = range fun g => K.band (g, bandMiddle) := rfl

theorem body_subset_compl : K.body ⊆ K.coreCut.surfaceᶜ := fun _ hx ⟨g, hg⟩ =>
  hx ⟨(g, bandMiddle), by simp, hg⟩

/-- The body is a retract of the manifold off the middle of the band, and the boundary goes to
the outer colour. -/
theorem exists_pushOut_body :
    ∃ r : C(↥K.coreCut.surfaceᶜ, K.body),
      (∀ z : ↥K.coreCut.surfaceᶜ, (z : W) ∈ K.body → (r z : W) = z) ∧
      (∀ z : ↥K.coreCut.surfaceᶜ, (z : W) ∈ manifoldBoundary 3 W → (r z : W) ∈ K.outer) ∧
      ∀ (z : ↥K.coreCut.surfaceᶜ) g s, (z : W) = K.band (g, s) →
        ∃ b : Icc (-1 : ℝ) 1, (b : ℝ) = Real.sign s ∧ (r z : W) = K.band (g, b) := by
  obtain ⟨r, hr, hrb⟩ := exists_pushOut_band K.isEmbedding_band K.isOpen_openBand
  refine ⟨r, fun z hz => hr z hz, fun z hz => ⟨?_, (r z).2⟩, hrb⟩
  by_cases h : (z : W) ∈ range K.band
  · obtain ⟨⟨g, s⟩, hs⟩ := h
    obtain ⟨b, -, hb⟩ := hrb z g s hs.symm
    exact (congrArg (· ∈ manifoldBoundary 3 W) hb).mpr ((K.band_mem_boundary_iff (g, b)).2
      ((K.band_mem_boundary_iff (g, s)).1 (hs ▸ hz)))
  · exact (congrArg (· ∈ manifoldBoundary 3 W)
      (hr z fun h' => h (image_subset_range _ _ h'))).mpr hz

theorem isPi1Injective_coreCut : IsPi1Injective K.coreCut.surface := by
  have hι : IsEmbedding fun g => K.band (g, bandMiddle) :=
    K.isEmbedding_band.comp (isEmbedding_prodMkLeft _)
  rw [coreCut_surface]
  refine isPi1Injective_range hι fun a l hl => Path.Homotopic.Quotient.exact
    (((fundamentalGroup_map_injective_iff _ _).1 (K.injective_core a) (qmk l) ?_).trans
      (Path.Homotopic.Quotient.mk_refl a).symm)
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq]
  exact hl

/-- Paths off the middle of the band homotopic in the manifold are homotopic there. -/
theorem homotopic_coreCompl (hW : IsTopologicalManifoldWithBoundary 3 W)
    {a b : ↥K.coreCut.surfaceᶜ} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ :=
  homotopic_of_isPi1Injective_range IsEmbedding.subtypeVal
    (Subtype.range_coe.symm ▸ K.coreCut.isPi1Injective_compl hW K.isPi1Injective_coreCut) γ δ h

/-- Paths in the body homotopic in the manifold are homotopic in it. -/
theorem homotopic_body (hW : IsTopologicalManifoldWithBoundary 3 W) {a b : K.body} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  obtain ⟨r, hr, -, -⟩ := K.exists_pushOut_body
  let j : C(K.body, ↥K.coreCut.surfaceᶜ) :=
    ⟨inclusion K.body_subset_compl, continuous_inclusion _⟩
  have hrj : ∀ z, r (j z) = z := fun z => Subtype.ext (hr (j z) z.2)
  have h' := ((K.homotopic_coreCompl hW (γ.map j.continuous) (δ.map j.continuous) h).map r).pathCast
    (hrj a).symm (hrj b).symm
  convert h' using 1 <;> ext t <;> exact congrArg Subtype.val (hrj _).symm

variable {K}

/-- A path of the outer colour homotopic off the band to a path along a side of the band moves into
the seam, so its shadow in the middle moves into the boundary. -/
private theorem exists_shadow (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hbi : K.IsBoundaryIncompressible) {g g' : K.surface}
    (hg : g ∈ manifoldBoundary 2 K.surface) (hg' : g' ∈ manifoldBoundary 2 K.surface)
    (σ : Path g g') {s : Icc (-1 : ℝ) 1} (hs : (s : ℝ) ≠ 0)
    {hmem : ∀ g, K.band (g, s) ∈ K.coreCut.surfaceᶜ}
    (η : Path (⟨_, hmem g⟩ : ↥K.coreCut.surfaceᶜ) ⟨_, hmem g'⟩)
    (hη : ∀ t, (η t : W) ∈ manifoldBoundary 3 W)
    (h : (η.map continuous_subtype_val).Homotopic
      (σ.map (K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const)) :
        Path (K.band (g, s)) (K.band (g', s)))) :
    ∃ σ₀ : Path g g', (∀ t, σ₀ t ∈ manifoldBoundary 2 K.surface) ∧
      σ₀.Homotopic σ := by
  obtain ⟨r, -, hro, hrb⟩ := K.exists_pushOut_body
  let σs : Path (⟨_, hmem g⟩ : ↥K.coreCut.surfaceᶜ) ⟨_, hmem g'⟩ :=
    { toFun := fun t => ⟨K.band (σ t, s), hmem _⟩
      continuous_toFun := (K.isEmbedding_band.continuous.comp
        (σ.continuous.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (congrArg (fun z => K.band (z, s)) σ.source)
      target' := Subtype.ext (congrArg (fun z => K.band (z, s)) σ.target) }
  obtain ⟨b, hb, hbg⟩ := hrb ⟨_, hmem g⟩ g s rfl
  have hrs : ∀ z : K.surface, (r ⟨_, hmem z⟩ : W) = K.band (z, b) := fun z => by
    obtain ⟨b', hb', hbz⟩ := hrb ⟨_, hmem z⟩ z s rfl
    rwa [show b = b' from Subtype.ext (hb.trans hb'.symm)]
  have hb1 : |(b : ℝ)| = 1 := by
    rw [hb]
    rcases hs.lt_or_gt with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have hside : ∀ z : K.surface, K.band (z, b) ∈ K.bandSides := fun z => ⟨(z, b), hb1, rfl⟩
  have hseam : ∀ z ∈ manifoldBoundary 2 K.surface, (r ⟨_, hmem z⟩ : W) ∈ K.seam := fun z hz =>
    hrs z ▸ ⟨(z, b), ⟨hb1, hz⟩, rfl⟩
  let γ : Path (⟨_, K.seam_subset_bandSides (hseam g hg)⟩ : K.bandSides)
      ⟨_, K.seam_subset_bandSides (hseam g' hg')⟩ :=
    { toFun := fun t => ⟨K.band (σ t, b), hside _⟩
      continuous_toFun := (K.isEmbedding_band.continuous.comp
        (σ.continuous.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (by rw [hrs, σ.source])
      target' := Subtype.ext (by rw [hrs, σ.target]) }
  obtain ⟨η₀, hη₀, hη₀γ⟩ := hbi _ _ _ _ (r ⟨_, hmem g⟩).2 (r ⟨_, hmem g'⟩).2 (hseam g hg)
    (hseam g' hg') γ (η.map r.continuous) (σs.map r.continuous) (fun t => hro _ (hη t))
    (fun t => hrs (σ t)) ((K.homotopic_coreCompl hW η σs h).map r)
  let e := K.isEmbedding_band.toHomeomorph.symm
  let pr : C(K.bandSides, K.surface) :=
    ⟨fun z => (e ⟨z, image_subset_range _ _ z.2⟩).1,
      continuous_fst.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hpr : ∀ (z : K.bandSides) q, (z : W) = K.band q → pr z = q.1 := fun z q hz =>
    congrArg Prod.fst (K.isEmbedding_band.toHomeomorph.symm_apply_eq.2 (Subtype.ext hz) :
      e ⟨z, image_subset_range _ _ z.2⟩ = q)
  have h0 := hpr ⟨_, K.seam_subset_bandSides (hseam g hg)⟩ (g, b) (hrs g)
  have h1 := hpr ⟨_, K.seam_subset_bandSides (hseam g' hg')⟩ (g', b) (hrs g')
  refine ⟨(η₀.map pr.continuous).cast h0.symm h1.symm, fun t => ?_, ?_⟩
  · obtain ⟨q, hq, hq'⟩ := hη₀ t
    show pr (η₀ t) ∈ manifoldBoundary 2 K.surface
    rw [hpr _ q hq'.symm]
    exact hq.2
  · convert (hη₀γ.map pr).pathCast h0.symm h1.symm using 1
    ext t
    exact (hpr (γ t) (σ t, b) rfl).symm

/-- When the band is boundary incompressible, points of the outer colour joined by a path in the
boundary homotopic to one in the body are joined by such a path in the outer colour. -/
theorem IsBoundaryIncompressible.exists_path_outer (hbi : K.IsBoundaryIncompressible)
    (hW : IsTopologicalManifoldWithBoundary 3 W) [CompactSpace W] [ConnectedSpace W]
    [PreconnectedSpace (manifoldBoundary 3 W)]
    {x y : W} (hx : x ∈ K.outer) (hy : y ∈ K.outer) (α : Path x y)
    (hα : ∀ t, α t ∈ manifoldBoundary 3 W)
    (β : Path (⟨x, hx.2⟩ : K.body) ⟨y, hy.2⟩) (h : α.Homotopic (β.map continuous_subtype_val)) :
    ∃ α' : Path (⟨x, hx.2⟩ : K.body) ⟨y, hy.2⟩, (∀ t, (α' t : W) ∈ K.outer) ∧
      α'.Homotopic β := by
  have hB := hW.isClosedTopologicalManifold_boundary (m := 1)
  have := hB.compactSpace
  have := hB.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : Nonempty (manifoldBoundary 3 W) := ⟨⟨x, hx.1⟩⟩
  have : ConnectedSpace (manifoldBoundary 3 W) := { toNonempty := inferInstance }
  have : PathConnectedSpace (manifoldBoundary 3 W) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hW.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace (manifoldBoundary 2 K.surface) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  -- the boundary cut along the middle of the band
  let kb : manifoldBoundary 2 K.surface × Icc (-1 : ℝ) 1 → manifoldBoundary 3 W := fun q =>
    ⟨K.band (q.1.1, q.2), (K.band_mem_boundary_iff _).2 q.1.2⟩
  have hkb : IsEmbedding kb := by
    refine IsEmbedding.of_comp (Continuous.subtype_mk ?_ _) continuous_subtype_val
      (K.isEmbedding_band.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
    exact K.isEmbedding_band.continuous.comp (by fun_prop)
  have hkbo : IsOpen (kb '' {q | |(q.2 : ℝ)| < 1}) := by
    convert K.isOpen_openBand.preimage continuous_subtype_val using 1
    ext z
    refine ⟨?_, fun ⟨q, hq, e⟩ => ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1.1, q.2), hq, rfl⟩
    · have hq' := (K.band_mem_boundary_iff q).1 (e ▸ z.2)
      exact ⟨(⟨q.1, hq'⟩, q.2), hq, Subtype.ext e⟩
  let D := TwoSidedCut.ofBand hkb hkbo
  let f : C(manifoldBoundary 3 W, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hS : MapsTo f D.surface K.coreCut.surface := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g.1, rfl⟩
  have hc : MapsTo f D.surfaceᶜ K.coreCut.surfaceᶜ := fun z hz ⟨g, hg⟩ =>
    hz ⟨⟨g, (K.band_mem_boundary_iff (g, bandMiddle)).1
      ((congrArg (· ∈ manifoldBoundary 3 W) hg).mpr z.2)⟩, Subtype.ext hg⟩
  have hcol : ∀ (z : D.surface) t, f (D.collar (z, t)) = K.coreCut.collar (⟨f z, hS z.2⟩, t) := by
    rintro ⟨_, g, rfl⟩ t
    exact (congrArg f (TwoSidedCut.collar_ofBand hkb hkbo (a := g) ⟨g, rfl⟩ t)).trans
      (TwoSidedCut.collar_ofBand K.isEmbedding_band K.isOpen_openBand (a := g.1)
        ⟨g.1, rfl⟩ t).symm
  let A : Set W := Subtype.val '' D.surfaceᶜ
  have hA : MapsTo f D.surfaceᶜ A := fun z hz => ⟨z, hz, rfl⟩
  have hAC : A ⊆ K.coreCut.surfaceᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hc hz
  let x₀ : manifoldBoundary 3 W := ⟨x, hx.1⟩
  let q : Piece x₀ D.surfaceᶜ → Piece (f x₀) A := Piece.map f hA
  have hfold : ∀ e e' : Piece x₀ D.surface, Piece.map f hS e = Piece.map f hS e' →
      q (D.minus e) = q (D.minus e') ∨ q (D.plus e) = q (D.plus e') →
        q (D.minus e) = q (D.minus e') ∧ q (D.plus e) = q (D.plus e') := by
    intro e e' he hor
    have hmemD : ∀ g, kb (g, bandMiddle) ∈ D.surface := fun g => ⟨g, rfl⟩
    have hrep : ∀ e : Piece x₀ D.surface, ∃ g, ∃ p : Quotient x₀ (kb (g, bandMiddle)),
        Piece.of (hmemD g) p = e := fun e => by
      obtain ⟨_, ⟨g, rfl⟩, p, rfl⟩ := e.exists_of
      exact ⟨g, p, rfl⟩
    obtain ⟨g, p, rfl⟩ := hrep e
    obtain ⟨g', p', rfl⟩ := hrep e'
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at he
    obtain ⟨σ, hσ, hpσ⟩ := he
    let coord : C(K.coreCut.surface, K.surface) :=
      ⟨(K.isEmbedding_band.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.symm,
        Homeomorph.continuous _⟩
    have hcoord : ∀ z (h : K.band (z, bandMiddle) ∈ K.coreCut.surface), coord ⟨_, h⟩ = z :=
      fun z h =>
      (K.isEmbedding_band.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.symm_apply_apply z
    let σg : Path g.1 g'.1 :=
      ((⟨⟨fun t => (⟨σ t, hσ t⟩ : K.coreCut.surface), σ.continuous.subtype_mk _⟩,
        Subtype.ext σ.source, Subtype.ext σ.target⟩ :
          Path (⟨f (kb (g, bandMiddle)), hS ⟨g, rfl⟩⟩ : K.coreCut.surface)
            ⟨f (kb (g', bandMiddle)), hS ⟨g', rfl⟩⟩).map coord.continuous).cast
        (hcoord g.1 _).symm (hcoord g'.1 _).symm
    have hσg : ∀ t, K.band (σg t, bandMiddle) = σ t := fun t => congrArg Subtype.val
      ((K.isEmbedding_band.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.apply_symm_apply
        ⟨σ t, hσ t⟩)
    -- it is enough to move the path in the middle into the boundary
    suffices ∃ σ₀ : Path g.1 g'.1, (∀ t, σ₀ t ∈ manifoldBoundary 2 K.surface) ∧
        σ₀.Homotopic σg by
      obtain ⟨σ₀, hσ₀, hh⟩ := this
      let σb : Path (kb (g, bandMiddle)) (kb (g', bandMiddle)) :=
        ⟨⟨fun t => kb (⟨σ₀ t, hσ₀ t⟩, bandMiddle), hkb.continuous.comp
          ((σ₀.continuous.subtype_mk _).prodMk continuous_const)⟩,
          congrArg (fun z => kb (z, bandMiddle)) (Subtype.ext σ₀.source),
          congrArg (fun z => kb (z, bandMiddle)) (Subtype.ext σ₀.target)⟩
      have hpe : Piece.of (hmemD g) p =
          Piece.of (hmemD g') (p.trans (qmk σb)) :=
        (Piece.of_trans (hmemD g) (hmemD g') p σb fun t => ⟨⟨σ₀ t, hσ₀ t⟩, rfl⟩).symm
      have hf : (p.trans (qmk σb)).map f = p'.map f := by
        rw [hpσ, quotient_map_trans]
        congr 1
        rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq]
        obtain ⟨F⟩ := hh.map (⟨fun z => K.band (z, bandMiddle),
          K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(_, W))
        exact ⟨F.cast (Path.ext rfl) (Path.ext (funext hσg))⟩
      have key : ∀ {a : ℝ} (ha : a ≠ 0), q (D.side ha (Piece.of (hmemD g) p)) =
          q (D.side ha (Piece.of (hmemD g') p')) := fun {a} ha => by
        rw [hpe]
        simp only [q, TwoSidedCut.side_of, Piece.map_of, quotient_map_trans]
        rw [← quotient_map_trans, hf]
      exact ⟨key _, key _⟩
    have main : ∀ {a : ℝ} (ha : a ≠ 0),
        q (D.side ha (Piece.of (hmemD g) p)) =
          q (D.side ha (Piece.of (hmemD g') p')) →
        ∃ σ₀ : Path g.1 g'.1, (∀ t, σ₀ t ∈ manifoldBoundary 2 K.surface) ∧ σ₀.Homotopic σg := by
      intro a ha hq
      simp only [q, TwoSidedCut.side_of, Piece.map_of, Piece.of_eq_of_iff] at hq
      obtain ⟨η, hη, hpη⟩ := hq
      rw [quotient_map_trans, quotient_map_trans, hpσ, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_assoc] at hpη
      have hpη' : (qmk σ).trans ((D.out ⟨kb (g', bandMiddle), hmemD g'⟩ a).map f) =
          ((D.out ⟨kb (g, bandMiddle), hmemD g⟩ a).map f).trans (qmk η) := by
        simpa [← Path.Homotopic.Quotient.trans_assoc] using
          congrArg (fun w => ((p.map f).symm).trans w) hpη
      let out : ∀ z : K.surface, Path (K.band (z, bandMiddle)) (K.band (z, openLevel a)) :=
        fun z =>
        { toFun := fun u => K.band (z, openLevel ((u : ℝ) * a))
          continuous_toFun := K.isEmbedding_band.continuous.comp (continuous_const.prodMk
            (isEmbedding_openLevel.continuous.comp (by fun_prop)))
          source' := by simp [openLevel_zero]
          target' := by simp }
      have hout : ∀ z : manifoldBoundary 2 K.surface, (D.out ⟨kb (z, bandMiddle), hmemD z⟩ a).map f =
          (qmk (out z.1)).cast rfl (congrArg Subtype.val
            (TwoSidedCut.collar_ofBand hkb hkbo _ a)) := fun z => by
        rw [TwoSidedCut.out_eq, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        refine congrArg qmk (Path.ext (funext fun u => ?_))
        show (D.collar (⟨kb (z, bandMiddle), _⟩, AffineMap.lineMap 0 a (u : ℝ)) : W) = _
        rw [TwoSidedCut.collar_ofBand hkb hkbo]
        simp [kb, out, AffineMap.lineMap_apply_ring']
      rw [hout, hout] at hpη'
      have hend : ∀ z : manifoldBoundary 2 K.surface, K.band (z.1, openLevel a) =
          f (D.collar (⟨kb (z, bandMiddle), hmemD z⟩, a)) := fun z =>
        (congrArg Subtype.val (TwoSidedCut.collar_ofBand hkb hkbo _ a)).symm
      let η' : Path (K.band (g.1, openLevel a)) (K.band (g'.1, openLevel a)) :=
        η.cast (hend g) (hend g')
      -- the square with the fibres at the ends
      let sq : C(K.surface × Icc (-1 : ℝ) 1, W) := ⟨K.band, K.isEmbedding_band.continuous⟩
      let σa : Path (K.band (g.1, openLevel a)) (K.band (g'.1, openLevel a)) :=
        σg.map (K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const))
      have hsq : (qmk σ).trans (qmk (out g'.1)) = (qmk (out g.1)).trans (qmk σa) := by
        let o : Path bandMiddle (openLevel a) :=
          { toFun := fun u => openLevel ((u : ℝ) * a)
            continuous_toFun := isEmbedding_openLevel.continuous.comp (by fun_prop)
            source' := by simp [openLevel_zero]
            target' := by simp }
        have h1 : ((σg.prod (Path.refl bandMiddle)).trans ((Path.refl g'.1).prod o)).Homotopic
            (((Path.refl g.1).prod o).trans (σg.prod (Path.refl (openLevel a)))) := by
          rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
          have h3 : (σg.trans (Path.refl g'.1)).Homotopic ((Path.refl g.1).trans σg) :=
            Path.Homotopic.trans ⟨Path.Homotopy.transRefl σg⟩
              ⟨(Path.Homotopy.reflTrans σg).symm⟩
          have h4 : ((Path.refl bandMiddle).trans o).Homotopic
              (o.trans (Path.refl (openLevel a))) :=
            Path.Homotopic.trans ⟨Path.Homotopy.reflTrans o⟩
              ⟨(Path.Homotopy.transRefl o).symm⟩
          obtain ⟨F3⟩ := h3
          obtain ⟨F4⟩ := h4
          exact ⟨Path.Homotopic.prodHomotopy F3 F4⟩
        have h2 := Path.Homotopic.Quotient.eq.2 (h1.map sq)
        rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans] at h2
        rw [show qmk σ = qmk ((σg.prod (Path.refl bandMiddle)).map sq.continuous) from
          congrArg qmk (Path.ext (funext fun t => (hσg t).symm))]
        exact h2
      have hηh : qmk η' = qmk σa := by
        have h3 : (qmk (out g.1)).trans (qmk η') = (qmk σ).trans (qmk (out g'.1)) :=
          quotient_trans_cast_eq (hend g) (hend g') hpη'
        rw [hsq] at h3
        simpa [← Path.Homotopic.Quotient.trans_assoc] using
          congrArg (fun w => ((qmk (out g.1)).symm).trans w) h3
      have hband : ∀ z : K.surface, K.band (z, openLevel a) ∈ K.coreCut.surfaceᶜ := fun z =>
        TwoSidedCut.band_notMem_surface _ _ (openLevel_ne_middle ha)
      exact exists_shadow hW hbi g.2 g'.2 σg (openLevel_ne_middle ha) (hmem := hband)
        ⟨⟨fun t => ⟨η' t, hAC (hη t)⟩, η'.continuous.subtype_mk _⟩, Subtype.ext η'.source,
          Subtype.ext η'.target⟩
        (fun t => by obtain ⟨z, -, hz⟩ := hη t; exact (congrArg (· ∈ manifoldBoundary 3 W) hz).mp z.2)
        (Path.Homotopic.Quotient.eq.1 hηh)
    rcases hor with h' | h'
    exacts [main _ h', main _ h']
  let α₀ : Path x₀ ⟨y, hy.1⟩ :=
    ⟨⟨fun t => ⟨α t, hα t⟩, α.continuous.subtype_mk _⟩, Subtype.ext α.source,
      Subtype.ext α.target⟩
  have hoff : ∀ {z : W} (hz : z ∈ K.outer), (⟨z, hz.1⟩ : manifoldBoundary 3 W) ∈ D.surfaceᶜ :=
    fun hz hzD => K.body_subset_compl hz.2 (hS hzD)
  have hmap : Piece.map f hc (Piece.of (hoff hx) (Quotient.refl x₀)) =
      Piece.map f hc (Piece.of (hoff hy) (qmk α₀)) := by
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff]
    refine ⟨β.map continuous_subtype_val, fun t => K.body_subset_compl (β t).2, ?_⟩
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact h.trans ⟨(Path.Homotopy.reflTrans _).symm⟩
  have hq := D.apply_eq_of_map_compl_eq K.coreCut f
    (HasPlaneCharts.exists_nhds_loops_nullhomotopic
      (DehnLemma.hasPlaneCharts_manifoldBoundary hW))
    (fun z => letI := hW.atlas; exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z)
    hS hc hcol q (fun u v huv => Piece.map_eq_map_of_subset f hA hc hAC huv) hfold hmap
  simp only [q, Piece.map_of, Piece.of_eq_of_iff] at hq
  obtain ⟨η, hη, he⟩ := hq
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq] at he
  have hηα : η.Homotopic α :=
    Path.Homotopic.trans ⟨(Path.Homotopy.reflTrans η).symm⟩ he.symm
  obtain ⟨r, hr, hro, -⟩ := K.exists_pushOut_body
  let η' : Path (⟨x, K.body_subset_compl hx.2⟩ : ↥K.coreCut.surfaceᶜ)
      ⟨y, K.body_subset_compl hy.2⟩ :=
    ⟨⟨fun t => ⟨η t, hAC (hη t)⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  have hrx : r ⟨x, K.body_subset_compl hx.2⟩ = ⟨x, hx.2⟩ := Subtype.ext (hr _ hx.2)
  have hry : r ⟨y, K.body_subset_compl hy.2⟩ = ⟨y, hy.2⟩ := Subtype.ext (hr _ hy.2)
  refine ⟨(η'.map r.continuous).cast hrx.symm hry.symm, fun t => hro _ ?_, ?_⟩
  · obtain ⟨z, -, hz⟩ := hη t
    exact (congrArg (· ∈ manifoldBoundary 3 W) hz).mp z.2
  · let j : C(K.body, ↥K.coreCut.surfaceᶜ) :=
      ⟨inclusion K.body_subset_compl, continuous_inclusion _⟩
    have h1 := ((K.homotopic_coreCompl hW η' (β.map j.continuous)
      (hηα.trans h)).map r).pathCast hrx.symm hry.symm
    convert h1 using 1
    ext t
    exact (hr (j (β t)) (β t).2).symm

end Carving

end Canon

end
