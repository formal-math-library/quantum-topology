import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Fibration.Proofs.ProductEnds
import Canon.Manifold3.Fibration.Proofs.TracedPart
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Discs under the strips of a manifold with product ends

The tree of the cut of the lower end along the middles of the bands is acted on by the
fundamental group of the manifold, as the lower end carries it.  A surface dual to this action
which meets the core of the boundary in the strips at one height has, through the middles of the
strips, components that are discs, a different one for each strip.

## Main results

* `Manifold3.SmoothProductStrips.exists_discs`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon

namespace Manifold3

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]

/-! ### Labels pulled back along tracks -/

/-- A retraction of a set onto a subspace up to homotopy in the whole space. -/
private structure EndTrack (b : C(P, X)) (W : Set X) where
  /-- The retraction. -/
  ret : C(W, P)
  /-- The tracks. -/
  track : (b.comp ret).Homotopy ⟨Subtype.val, continuous_subtype_val⟩

namespace EndTrack

variable {b : C(P, X)} (hb : ∀ x y, Bijective fun γ : Quotient x y => γ.map b) {p₀ : P}
  {W : Set X} (T : EndTrack b W)

/-- The class of the track of a point. -/
private def cls (x : W) : Quotient (b (T.ret x)) (x : X) := qmk (T.track.evalAt x)

/-- The isomorphism of the fundamental groups. -/
private def groupIso (p₀ : P) : FundamentalGroup P p₀ ≃* FundamentalGroup X (b p₀) :=
  MulEquiv.ofBijective (FundamentalGroup.map b p₀) (hb p₀ p₀)

private theorem map_groupIso_symm (g : FundamentalGroup X (b p₀)) :
    ((groupIso hb p₀).symm g).toPath.map b = g.toPath :=
  (groupIso hb p₀).apply_symm_apply g

/-- The class in the subspace of a class ending in the set. -/
private def lift (x : W) (p : Quotient (b p₀) (x : X)) : Quotient p₀ (T.ret x) :=
  (Equiv.ofBijective _ (hb p₀ (T.ret x))).symm (p.trans (T.cls x).symm)

private theorem map_lift (x : W) (p : Quotient (b p₀) (x : X)) :
    ((T.lift hb x p).map b).trans (T.cls x) = p := by
  rw [show (T.lift hb x p).map b = p.trans (T.cls x).symm from
    (Equiv.ofBijective _ (hb p₀ (T.ret x))).apply_symm_apply _, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

private theorem lift_eq {x : W} {p : Quotient (b p₀) (x : X)} {q : Quotient p₀ (T.ret x)}
    (h : (q.map b).trans (T.cls x) = p) : T.lift hb x p = q := by
  refine (Equiv.ofBijective _ (hb p₀ (T.ret x))).symm_apply_eq.2 ?_
  show _ = q.map b
  rw [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

private theorem lift_injective (x : W) :
    Injective (T.lift hb x : Quotient (b p₀) (x : X) → Quotient p₀ (T.ret x)) := fun p p' h =>
  ((T.map_lift hb x p).symm.trans (by rw [h])).trans (T.map_lift hb x p')

/-- A labelling of a part of the subspace, pulled back. -/
private def pull {V : Type} [MulAction (FundamentalGroup P p₀) V] {W' : Set P}
    (L : Labelling (fun (g : FundamentalGroup P p₀) (v : V) => g • v) W') {W₁ : Set X}
    (hW : W₁ ⊆ W) (hM : ∀ x (hx : x ∈ W₁), T.ret ⟨x, hW hx⟩ ∈ W') :
    Labelling (fun (g : FundamentalGroup X (b p₀)) (v : V) => (groupIso hb p₀).symm g • v) W₁ where
  toFun x hx p := L.toFun _ (hM x hx) (T.lift hb ⟨x, hW hx⟩ p)
  map_loop x hx g p := by
    rw [T.lift_eq hb (q := ((groupIso hb p₀).symm g).toPath.trans (T.lift hb ⟨x, hW hx⟩ p))
      (by rw [quotient_map_trans, map_groupIso_symm, Path.Homotopic.Quotient.trans_assoc,
        T.map_lift]), L.map_loop, map_inv]
  map_path x y hx hy p η hη := by
    let η' : Path (⟨x, hW hx⟩ : W) ⟨y, hW hy⟩ :=
      ⟨⟨fun t => ⟨η t, hW (hη t)⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    rw [T.lift_eq hb (q := (T.lift hb ⟨x, hW hx⟩ p).trans (qmk (η'.map T.ret.continuous))) (by
      have hsq := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt T.track η')
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hsq
      have hsq' : ((qmk (η'.map T.ret.continuous)).map b).trans (T.cls ⟨y, hW hy⟩) =
          (T.cls ⟨x, hW hx⟩).trans (qmk η) := hsq
      rw [quotient_map_trans, Path.Homotopic.Quotient.trans_assoc, hsq',
        ← Path.Homotopic.Quotient.trans_assoc, T.map_lift])]
    exact L.map_path _ _ (hM x hx) (hM y hy) _ _ fun t => hM _ (hη t)

/-- The tracks of a set pushed into one with tracks. -/
private def comp {U : Set X} (st : C(U, W))
    (push : ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp st).Homotopy
      ⟨Subtype.val, continuous_subtype_val⟩) : EndTrack b U :=
  ⟨T.ret.comp st, (T.track.compContinuousMap st).trans push⟩

/-- Where nothing is pushed the pushed tracks give the same labels. -/
private theorem apply_lift_comp {U : Set X} (st : C(U, W))
    (push : ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp st).Homotopy
      ⟨Subtype.val, continuous_subtype_val⟩) {V : Type} {W' : Set P}
    (L : ∀ a ∈ W', Quotient p₀ a → V) {x : X} (hxU : x ∈ U) (hxW : x ∈ W)
    (hst : (st ⟨x, hxU⟩ : X) = x) (hpush : ∀ t, push (t, ⟨x, hxU⟩) = x)
    (h₁ : T.ret (st ⟨x, hxU⟩) ∈ W') (h₂ : T.ret ⟨x, hxW⟩ ∈ W') (p : Quotient (b p₀) x) :
    L _ h₁ ((T.comp st push).lift hb ⟨x, hxU⟩ p) = L _ h₂ (T.lift hb ⟨x, hxW⟩ p) := by
  have hc : (T.comp st push).cls ⟨x, hxU⟩ =
      (T.cls (st ⟨x, hxU⟩)).trans (qmk (push.evalAt ⟨x, hxU⟩)) := by
    refine Eq.trans (congrArg qmk ?_) (Path.Homotopic.Quotient.mk_trans _ _)
    refine Path.ext (funext fun t => ?_)
    show ((T.track.compContinuousMap st).trans push) (t, ⟨x, hxU⟩) = _
    refine (ContinuousMap.Homotopy.trans_apply _ _ _).trans
      (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
    by_cases h : (t : ℝ) ≤ 1 / 2
    · exact (dif_pos h).trans (Eq.trans (by rfl) (dif_pos h).symm)
    · exact (dif_neg h).trans (Eq.trans (by rfl) (dif_neg h).symm)
  have aux : ∀ y : W, y = ⟨x, hxW⟩ → ∀ (B : Path (y : X) x), (∀ t, B t = x) →
      ∀ hy : T.ret y ∈ W', L _ hy ((Equiv.ofBijective _ (hb p₀ (T.ret y))).symm
        (p.trans ((T.cls y).trans (qmk B)).symm)) = L _ h₂ (T.lift hb ⟨x, hxW⟩ p) := by
    rintro y rfl B hB hy
    rw [show B = Path.refl x from Path.ext (funext hB), Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    rfl
  have h := aux _ (Subtype.ext hst) (push.evalAt ⟨x, hxU⟩) hpush h₁
  rw [← hc] at h
  exact h

end EndTrack

/-! ### Functions given on disjoint open sets -/

open Classical in
/-- The function that is `f j` on the set `N j`. -/
private def glue {Y α ι : Type*} (N : ι → Set Y) (f : ι → Y → α) (d : Y → α) (y : Y) : α :=
  if h : ∃ j, y ∈ N j then f h.choose y else d y

private theorem glue_eq {Y α ι : Type*} {N : ι → Set Y}
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (f : ι → Y → α) (d : Y → α) {j : ι} {y : Y}
    (hy : y ∈ N j) : glue N f d y = f j y := by
  have h : ∃ i, y ∈ N i := ⟨j, hy⟩
  rw [glue, dif_pos h]
  have e : h.choose = j := by
    by_contra hne
    exact disjoint_left.1 (hN _ _ hne) h.choose_spec hy
  rw [e]

private theorem continuousOn_glue {Y α ι : Type*} [TopologicalSpace Y] [TopologicalSpace α]
    {N : ι → Set Y} (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (ho : ∀ j, IsOpen (N j))
    {f : ι → Y → α} (d : Y → α) (hf : ∀ j, ContinuousOn (f j) (N j)) :
    ContinuousOn (glue N f d) (⋃ j, N j) := fun y hy => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  exact (((hf j).congr fun z hz => glue_eq hN f d hz).continuousAt
    ((ho j).mem_nhds hj)).continuousWithinAt

/-! ### The cut along the middles of bands -/

variable {k : ℕ} {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P} (hβ : IsEmbedding β)
  (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))

private theorem strictMono_openLevel : StrictMono fun t => (openLevel t : ℝ) :=
  fun _ _ h => (orderIsoIooNegOneOne ℝ).strictMono h

/-- The coordinates of a point inside a band. -/
private theorem exists_coord_ofBand (a : Fin k × Icc (-1 : ℝ) 1) {t : Icc (-1 : ℝ) 1}
    (ht : |(t : ℝ)| < 1) : ∃ h : β (a, t) ∈ range (TwoSidedCut.ofBand hβ hopen).collar,
      ∃ u, openLevel u = t ∧ (TwoSidedCut.ofBand hβ hopen).coord ⟨β (a, t), h⟩ =
        (⟨β (a, bandMiddle), mem_range_self a⟩, u) := by
  obtain ⟨u, rfl⟩ := exists_openLevel_eq ht
  set C := TwoSidedCut.ofBand hβ hopen
  have e : C.collar (⟨β (a, bandMiddle), mem_range_self a⟩, u) = β (a, openLevel u) :=
    TwoSidedCut.collar_ofBand hβ hopen _ u
  refine ⟨⟨_, e⟩, u, rfl, C.isOpenEmbedding.injective ?_⟩
  rw [C.collar_coord, e]

include hβ in
/-- A path in the middles stays in one band. -/
private theorem fst_eq_of_path {i j : Fin k} {a a' : Icc (-1 : ℝ) 1}
    (η : Path (β ((i, a), bandMiddle)) (β ((j, a'), bandMiddle)))
    (hη : ∀ t, η t ∈ range fun q => β (q, bandMiddle)) :
    ∃ f : Path a a', ∀ t, η t = β ((i, f t), bandMiddle) ∧ i = j := by
  have hm : IsEmbedding fun q : Fin k × Icc (-1 : ℝ) 1 => β (q, bandMiddle) :=
    hβ.comp (isEmbedding_prodMkLeft _)
  let g : I → Fin k × Icc (-1 : ℝ) 1 := fun t => hm.toHomeomorph.symm ⟨η t, hη t⟩
  have hg : Continuous g := hm.toHomeomorph.symm.continuous.comp (η.continuous.subtype_mk _)
  have he : ∀ t, β (g t, bandMiddle) = η t := fun t =>
    congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply ⟨η t, hη t⟩)
  have h0 : g 0 = (i, a) := hm.injective ((he 0).trans η.source)
  have h1 : g 1 = (j, a') := hm.injective ((he 1).trans η.target)
  have hi : ∀ t, (g t).1 = i := fun t =>
    (PreconnectedSpace.constant inferInstance (continuous_fst.comp hg)).trans
      (congrArg Prod.fst h0)
  refine ⟨⟨⟨fun t => (g t).2, continuous_snd.comp hg⟩, congrArg Prod.snd h0,
    congrArg Prod.snd h1⟩, fun t => ⟨?_, ((hi 1).symm.trans (congrArg Prod.fst h1))⟩⟩
  exact (he t).symm.trans (congrArg (fun w => β (w, bandMiddle)) (Prod.ext (hi t) rfl))

include hβ in
/-- Loops in the middles of bands are null. -/
private theorem mk_eq_refl_of_mem {x : P} (η : Path x x)
    (hη : ∀ t, η t ∈ range fun q => β (q, bandMiddle)) : qmk η = Quotient.refl x := by
  obtain ⟨⟨i, a⟩, rfl⟩ : x ∈ range fun q => β (q, bandMiddle) := η.source ▸ hη 0
  obtain ⟨f, hf⟩ := fst_eq_of_path hβ η hη
  have hI : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let g : C(Icc (-1 : ℝ) 1, P) := ⟨fun c => β ((i, c), bandMiddle),
    hβ.continuous.comp (by fun_prop)⟩
  have h := (SimplyConnectedSpace.paths_homotopic f (Path.refl a)).map g
  rw [show η = f.map g.continuous from Path.ext (funext fun t => (hf t).1),
    ← Path.Homotopic.Quotient.mk_refl]
  exact Path.Homotopic.Quotient.eq.2 h

/-- An edge of the middles determines the class of a point on it. -/
private theorem collarLabelling_injective {p₀ x : P}
    (hx : x ∈ range (TwoSidedCut.ofBand hβ hopen).collar) {p p' : Quotient p₀ x}
    (h : (TwoSidedCut.ofBand hβ hopen).collarLabelling.toFun x hx p =
      (TwoSidedCut.ofBand hβ hopen).collarLabelling.toFun x hx p') : p = p' := by
  obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 h
  rw [mk_eq_refl_of_mem hβ η hη, Path.Homotopic.Quotient.trans_refl] at e
  have cancel : ∀ {a b c : P} {q q' : Quotient a b} {o : Quotient c b},
      q'.trans o.symm = q.trans o.symm → q' = q := fun {a b c q q' o} e₀ => by
    simpa [Path.Homotopic.Quotient.trans_assoc] using congrArg (fun r => r.trans o) e₀
  have e' := cancel e
  have cast_injective : ∀ {z z' : P} (hz : z' = z) {q q' : Quotient p₀ z},
      q'.cast rfl hz = q.cast rfl hz → q = q' := by
    rintro z z' rfl q q' hq
    simpa using hq.symm
  exact cast_injective _ e'

/-- An edge of the middles is in one band. -/
private theorem eq_of_collarLabelling_eq {p₀ x y : P}
    {hx : x ∈ range (TwoSidedCut.ofBand hβ hopen).collar}
    {hy : y ∈ range (TwoSidedCut.ofBand hβ hopen).collar} {p : Quotient p₀ x}
    {p' : Quotient p₀ y}
    (h : (TwoSidedCut.ofBand hβ hopen).collarLabelling.toFun x hx p =
      (TwoSidedCut.ofBand hβ hopen).collarLabelling.toFun y hy p')
    {a a' : Fin k × Icc (-1 : ℝ) 1} {s t : Icc (-1 : ℝ) 1} (hs : |(s : ℝ)| < 1)
    (ht : |(t : ℝ)| < 1) (ha : x = β (a, s)) (ha' : y = β (a', t)) : a.1 = a'.1 := by
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h
  subst ha ha'
  obtain ⟨_, u, -, hu⟩ := exists_coord_ofBand hβ hopen a hs
  obtain ⟨_, u', -, hu'⟩ := exists_coord_ofBand hβ hopen a' ht
  revert η
  rw [hu, hu']
  intro η hη
  obtain ⟨f, hf⟩ := fst_eq_of_path (a := a.2) (a' := a'.2) (i := a.1) (j := a'.1) hβ η hη
  exact (hf 0).2

/-! ### The discs -/

variable [ChartedSpace (EuclideanHalfSpace 3) X] [ChartedSpace (EuclideanHalfSpace 2) P]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  {E : ProductEnds X P Q} (S : SmoothProductStrips E β)

/-- The part of the trace at one height. -/
private theorem setOf_mem_core {s : ℝ} (hs : |s| < 1 / 2) (lvl : X → ℝ)
    (hlvl : ∀ j, ∀ x ∈ S.nbhd j, lvl x = (S.coord j x).im) :
    {x ∈ (⋃ j, S.nbhd j) ∩ S.core | lvl x = s} =
      ⋃ j, S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s} := by
  have h31 : stripDomain (11 / 4) (1 / 2) ⊆ stripDomain 3 1 :=
    stripDomain_mono (by norm_num) (by norm_num)
  ext x
  constructor
  · rintro ⟨⟨hxU, hxc⟩, hxs⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
    have hz := S.mapsTo_coord j hj
    have e := S.strip_coord j x hj (S.carrier_subset (S.outer_subset (S.core_subset hxc)))
    refine mem_iUnion.2 ⟨j, _, ⟨(S.strip_mem_core_iff j _ (h31 hz)).1 (e.symm ▸ hxc), ?_⟩, e⟩
    exact (hlvl j x hj).symm.trans hxs
  · intro hx
    obtain ⟨j, z, ⟨hre, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    have hz : z ∈ stripDomain (11 / 4) (1 / 2) := ⟨hre.trans_lt (by norm_num), hs⟩
    refine ⟨⟨mem_iUnion.2 ⟨j, S.strip_mem_nbhd j z hz⟩,
      (S.strip_mem_core_iff j z (h31 hz)).2 hre⟩, ?_⟩
    rw [hlvl j _ (S.strip_mem_nbhd j z hz), S.coord_strip j z hz]

/-- **Discs under the strips.**  In an irreducible manifold with product ends, smooth strips over
bands of the lower end are, at some height, cut out of the core by disjoint discs, one for each
band. -/
theorem SmoothProductStrips.exists_discs [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    [IsManifold (𝓡∂ 2) ∞ P] (hirr : Manifold3.IsIrreducible X) (hβ : IsEmbedding β)
    (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1})) :
    ∃ s : ℝ, |s| < 1 / 4 ∧ ∃ D : Set X, Canon.IsSmoothTwoSidedSurface D ∧
      (∀ x ∈ D, Nonempty (connectedComponentIn D x ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (∀ x ∈ D, ∃ j, S.strip j ⟨0, s⟩ ∈ connectedComponentIn D x) ∧
      (∀ i, S.strip i ⟨0, s⟩ ∈ D) ∧
      (∀ i j, S.strip j ⟨0, s⟩ ∈ connectedComponentIn D (S.strip i ⟨0, s⟩) → i = j) ∧
      D ∩ S.core = ⋃ j, S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s} := by
  classical
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace P := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 2) (M := P)
  have hbd3 : manifoldBoundary 3 X = (𝓡∂ 3).boundary X :=
    manifoldBoundary_eq_boundary (n := 3) (M := X)
  have hcore : S.core ⊆ (𝓡∂ 3).boundary X :=
    S.core_subset.trans (S.outer_subset.trans S.carrier_subset)
  have h31 : stripDomain (11 / 4) (1 / 2) ⊆ stripDomain 3 1 :=
    stripDomain_mono (by norm_num) (by norm_num)
  set C := TwoSidedCut.ofBand hβ hopen
  obtain ⟨p₀⟩ : Nonempty P := inferInstance
  let hb := E.bottom_bijective
  let act : MulAction (FundamentalGroup X (E.bottom p₀)) (Piece p₀ C.surfaceᶜ) :=
    MulAction.compHom _ (EndTrack.groupIso hb p₀).symm.toMonoidHom
  -- the neighbourhoods of the strips, the height and the pushes
  set U : Set X := ⋃ j, S.nbhd j with hUdef
  let lvl : X → ℝ := glue S.nbhd (fun j x => (S.coord j x).im) fun _ => 0
  have hlvl : ∀ j, ∀ x ∈ S.nbhd j, lvl x = (S.coord j x).im :=
    fun j x hx => glue_eq S.disjoint_nbhd _ _ hx
  have hlvls : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lvl U := by
    refine contMDiffOn_of_locally_contMDiffOn fun x hx => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine ⟨S.nbhd j, S.isOpen_nbhd j, hj, ?_⟩
    exact ((Complex.imCLM.contMDiff.comp_contMDiffOn (S.contMDiffOn_coord j)).congr
      (hlvl j)).mono inter_subset_right
  have hlvlI : ∀ x ∈ U, lvl x ∈ Ioo (-1) 1 := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := abs_lt.1 (S.mapsTo_coord j hj).2
    rw [hlvl j x hj]
    constructor <;> linarith
  let st₀ : X → X := glue S.nbhd (fun j x => S.strip j (S.coord j x)) id
  have hst₀ : ∀ j, ∀ x ∈ S.nbhd j, st₀ x = S.strip j (S.coord j x) :=
    fun j x hx => glue_eq S.disjoint_nbhd _ _ hx
  have hstm : MapsTo st₀ U S.carrier := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [hst₀ j x hj]
    exact S.mapsTo_strip j (h31 (S.mapsTo_coord j hj))
  have hstc : ContinuousOn st₀ U :=
    continuousOn_glue S.disjoint_nbhd S.isOpen_nbhd _ fun j =>
      ((S.continuousOn_strip j).mono h31).comp (S.contMDiffOn_coord j).continuousOn
        (S.mapsTo_coord j)
  let N : Fin k → Set (X × I) := fun j => S.nbhd j ×ˢ univ
  have hN : ∀ i j, i ≠ j → Disjoint (N i) (N j) :=
    fun i j h => Disjoint.set_prod_left (S.disjoint_nbhd i j h) _ _
  let pu : X × I → X := glue N S.push Prod.fst
  have hpu : ∀ j, ∀ x ∈ S.nbhd j, ∀ t, pu (x, t) = S.push j (x, t) :=
    fun j x hx t => glue_eq hN _ _ (show (x, t) ∈ N j from ⟨hx, trivial⟩)
  have hpuc : ContinuousOn pu (⋃ j, N j) :=
    continuousOn_glue hN (fun j => (S.isOpen_nbhd j).prod isOpen_univ) _ S.continuousOn_push
  let T : EndTrack E.bottom S.carrier :=
    ⟨⟨S.carrier.domRestrict S.ret, S.continuousOn_ret.domRestrict⟩,
      { toFun := fun q => S.track (q.2, q.1)
        continuous_toFun := S.continuousOn_track.comp_continuous
          ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
          fun q => ⟨q.2.2, trivial⟩
        map_zero_left := fun x => S.track_zero x x.2
        map_one_left := fun x => S.track_one x x.2 }⟩
  let st : C(U, S.carrier) := ⟨fun x => ⟨st₀ x, hstm x.2⟩,
    (hstc.domRestrict).subtype_mk fun x => hstm x.2⟩
  let push : ((⟨Subtype.val, continuous_subtype_val⟩ : C(S.carrier, X)).comp st).Homotopy
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) :=
    { toFun := fun q => pu (q.2, q.1)
      continuous_toFun := hpuc.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst) fun q => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 q.2.2
          exact mem_iUnion.2 ⟨j, hj, trivial⟩
      map_zero_left := fun x => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
        show pu (x.1, 0) = st₀ x.1
        rw [hpu j _ hj, S.push_zero j _ hj, hst₀ j _ hj]
      map_one_left := fun x => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
        exact (hpu j _ hj 1).trans (S.push_one j _ hj) }
  -- the points of the neighbourhoods over the bands
  have hret : ∀ j, ∀ x ∈ S.nbhd j, ∃ t : Icc (-1 : ℝ) 1, (t : ℝ) = lvl x ∧ |(t : ℝ)| < 1 ∧
      S.ret (st₀ x) = β ((j, projIcc (-1) 1 (by norm_num) (S.coord j x).re), t) := by
    intro j x hx
    have h := abs_lt.2 (hlvlI x (mem_iUnion.2 ⟨j, hx⟩))
    refine ⟨projIcc (-1) 1 (by norm_num) (S.coord j x).im, ?_⟩
    rw [hst₀ j x hx, S.ret_strip j _ (h31 (S.mapsTo_coord j hx))]
    rw [hlvl j x hx] at h ⊢
    rw [projIcc_of_mem _ (abs_le.1 h.le)]
    exact ⟨rfl, h, by rw [bandPoint, projIcc_of_mem _ (abs_le.1 h.le)]⟩
  have hM : ∀ x (hx : x ∈ U), T.ret (st ⟨x, hx⟩) ∈ range C.collar := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨t, -, ht, e⟩ := hret j x hj
    show S.ret (st₀ x) ∈ _
    exact e ▸ (exists_coord_ofBand hβ hopen _ ht).fst
  let La : Labelling (fun (g : FundamentalGroup X (E.bottom p₀)) (v : Piece p₀ C.surfaceᶜ) =>
      g • v) U :=
    (T.comp st push).pull hb (C.endLabelling p₀ (neg_ne_zero.2 one_ne_zero)) subset_rfl hM
  let Lb : Labelling (fun (g : FundamentalGroup X (E.bottom p₀)) (v : Piece p₀ C.surfaceᶜ) =>
      g • v) U :=
    (T.comp st push).pull hb (C.endLabelling p₀ one_ne_zero) subset_rfl hM
  have houter : ∀ x ∈ S.outer \ {x ∈ U | lvl x = 0}, S.ret x ∈ C.surfaceᶜ := by
    rintro x ⟨hxo, hx0⟩ ⟨⟨j, a⟩, ha⟩
    obtain ⟨z, hz, rfl⟩ := S.exists_strip_eq x hxo j a bandMiddle (by norm_num) ha.symm
    have e := congrArg (fun q : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 => (q.2 : ℝ))
      (hβ.injective ((S.ret_strip j z hz).symm.trans ha.symm))
    simp only [projIcc_of_mem _ (abs_le.1 hz.2.le)] at e
    have hz' : z ∈ stripDomain (11 / 4) (1 / 2) :=
      ⟨(S.strip_mem_outer_iff j z hz).1 hxo, by rw [e]; norm_num⟩
    refine hx0 ⟨mem_iUnion.2 ⟨j, S.strip_mem_nbhd j z hz'⟩, ?_⟩
    rw [hlvl j _ (S.strip_mem_nbhd j z hz'), S.coord_strip j z hz', e]
  let L₀ : Labelling (fun (g : FundamentalGroup X (E.bottom p₀)) (v : Piece p₀ C.surfaceᶜ) =>
      g • v) (S.outer \ {x ∈ U | lvl x = 0}) :=
    T.pull hb (Piece.labelling p₀ C.surfaceᶜ) (fun x hx => S.outer_subset hx.1) houter
  -- on the boundary the pushed tracks are the tracks
  have hfix : ∀ x (hx : x ∈ U), x ∈ (𝓡∂ 3).boundary X →
      st₀ x = x ∧ ∀ t, push (t, ⟨x, hx⟩) = x := fun x hx hxb => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact ⟨(hst₀ j x hj).trans (S.strip_coord j x hj hxb),
      fun t => (hpu j x hj t).trans (S.push_boundary j x hj hxb t)⟩
  have hside : ∀ (a : ℝ) (ha : a ≠ 0) x (hx₀ : x ∈ S.outer \ {x ∈ U | lvl x = 0}) (hx : x ∈ U),
      0 < a * lvl x → ∀ p, L₀.toFun x hx₀ p = (C.endLabelling p₀ ha).toFun _ (hM x hx)
        ((T.comp st push).lift hb ⟨x, hx⟩ p) := by
    intro a ha x hx₀ hx hpos p
    have hxc : x ∈ S.carrier := S.outer_subset hx₀.1
    obtain ⟨hst, hpush⟩ := hfix x hx (S.carrier_subset hxc)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨t, htlvl, ht, e⟩ := hret j x hj
    rw [hst] at e
    obtain ⟨hmem', u, hu, hcoord⟩ := exists_coord_ofBand hβ hopen
      (j, projIcc (-1) 1 (by norm_num) (S.coord j x).re) ht
    have hxr : S.ret x ∈ range C.collar := e ▸ hmem'
    refine ((T.apply_lift_comp hb st push (fun a h q => (C.endLabelling p₀ ha).toFun a h q) hx hxc
      hst hpush (hM x hx) hxr p).trans ?_).symm
    refine C.endLabelling_eq_of ha hxr (houter x hx₀) ?_ _
    have hc : C.coord ⟨S.ret x, hxr⟩ = C.coord ⟨_, hmem'⟩ := congrArg C.coord (Subtype.ext e)
    rw [hc, hcoord]
    rw [← htlvl, ← hu] at hpos
    have h0 : (openLevel 0 : ℝ) = 0 := congrArg Subtype.val openLevel_zero
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h0] at h2
      exact mul_pos h1 (strictMono_openLevel.lt_iff_lt.1 h2)
    · rw [← h0] at h2
      exact mul_pos_of_neg_of_neg h1 (strictMono_openLevel.lt_iff_lt.1 h2)
  -- the dual surface
  have hK : IsCompact {x ∈ U ∩ S.core | |lvl x| ≤ 1 / 4} := by
    have hsub : {z : ℂ | |z.re| ≤ 5 / 2 ∧ |z.im| ≤ 1 / 4} ⊆ stripDomain (11 / 4) (1 / 2) :=
      fun z hz => ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt (by norm_num)⟩
    have e : {x ∈ U ∩ S.core | |lvl x| ≤ 1 / 4} =
        ⋃ j, S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ |z.im| ≤ 1 / 4} := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j => image_subset_iff.2
        fun z hz => ?_)
      · have hlt : |lvl x| < 1 / 2 := hx.2.trans_lt (by norm_num)
        obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 ((setOf_mem_core S hlt lvl hlvl).le ⟨hx.1, rfl⟩)
        exact mem_iUnion.2 ⟨j, z, ⟨hz.1, by rw [hz.2]; exact hx.2⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := (setOf_mem_core S (hsub hz).2 lvl hlvl).ge
          (mem_iUnion.2 ⟨j, z, ⟨hz.1, rfl⟩, rfl⟩)
        exact ⟨h1, h2.symm ▸ hz.2⟩
    rw [e]
    exact isCompact_iUnion fun j => (isCompact_closure_stripDomain _ _).image_of_continuousOn
      ((S.continuousOn_strip j).mono (hsub.trans h31))
  have hz : closure {x ∈ U ∩ S.outer | lvl x = 0} ∩ S.core ⊆ U := by
    have hsub : {z : ℂ | |z.re| ≤ 11 / 4 ∧ |z.im| ≤ 0} ⊆ stripDomain 3 1 :=
      fun z hz => ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt (by norm_num)⟩
    have hcl : closure {x ∈ U ∩ S.outer | lvl x = 0} ⊆
        ⋃ j, S.strip j '' {z | |z.re| ≤ 11 / 4 ∧ |z.im| ≤ 0} := by
      refine closure_minimal (fun x ⟨⟨hxU, hxo⟩, hx0⟩ => ?_)
        (isCompact_iUnion fun j => (isCompact_closure_stripDomain _ _).image_of_continuousOn
          ((S.continuousOn_strip j).mono hsub)).isClosed
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
      refine mem_iUnion.2 ⟨j, _, ⟨(S.mapsTo_coord j hj).1.le, ?_⟩,
        S.strip_coord j x hj (S.carrier_subset (S.outer_subset hxo))⟩
      rw [← hlvl j x hj, hx0, abs_zero]
    rintro x ⟨hxcl, hxc⟩
    obtain ⟨j, z, hzz, rfl⟩ := mem_iUnion.1 (hcl hxcl)
    exact mem_iUnion.2 ⟨j, S.strip_mem_nbhd j z
      ⟨((S.strip_mem_core_iff j z (hsub hzz)).1 hxc).trans_lt (by norm_num),
        hzz.2.trans_lt (by norm_num)⟩⟩
  have hirr' : Canon.IsIrreducible X :=
    hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace
  obtain ⟨s, hs, Sd, hSd, htr, hinj, -, -, Ls, -, hLs, -⟩ :=
    exists_dualSurface_part (M := X) (V := Piece p₀ C.surfaceᶜ) (x₀ := E.bottom p₀)
      (fun W hW x _ ⟨f⟩ => hirr'.2 _ ⟨f⟩ (hW.component x).isTwoSided) (C.isTree_graph hloc)
      (fun g u v h => C.preservesAdj ((EndTrack.groupIso hb p₀).symm g) h)
      (pos := C.IsPositive)
      (fun g u v => C.isPositive_smul_iff ((EndTrack.groupIso hb p₀).symm g) u v)
      (fun u v h => C.isPositive_iff_not hloc h) (hbd3 ▸ hcore) S.isClosed_core S.core_subset
      (hbd3 ▸ S.isClosed_rest) (isOpen_iUnion S.isOpen_nbhd) hlvls hlvlI
      (show (0 : ℝ) < 1 / 4 by norm_num) hK hz La Lb
      (fun x hx p => ⟨C.adj_ends hloc (C.collarLabelling.toFun _ (hM x hx)
        ((T.comp st push).lift hb ⟨x, hx⟩ p)), C.collarLabelling.toFun _ (hM x hx)
        ((T.comp st push).lift hb ⟨x, hx⟩ p), rfl, rfl⟩) L₀
      (fun x hx₀ hx h p => hside (-1) (neg_ne_zero.2 one_ne_zero) x hx₀ hx (by linarith) p)
      (fun x hx₀ hx h p => hside 1 one_ne_zero x hx₀ hx (by linarith) p)
  have hs2 : |s| < 1 / 2 := hs.trans (by norm_num)
  rw [setOf_mem_core S hs2 lvl hlvl] at htr
  let q : Fin k → X := fun j => S.strip j ⟨0, s⟩
  have hqs : ∀ j, q j ∈ Sd ∩ S.core := fun j =>
    htr.ge (mem_iUnion.2 ⟨j, _, ⟨by norm_num, rfl⟩, rfl⟩)
  have hqN : ∀ j, q j ∈ S.nbhd j := fun j => S.strip_mem_nbhd j _ ⟨by norm_num, hs2⟩
  have hqU : ∀ j, q j ∈ U := fun j => mem_iUnion.2 ⟨j, hqN j⟩
  let lf : ∀ i, Quotient (E.bottom p₀) (q i) → Quotient p₀ (T.ret (st ⟨q i, hqU i⟩)) :=
    fun i p => (T.comp st push).lift hb ⟨q i, hqU i⟩ p
  -- a path in the surface keeps the edge
  have hedge : ∀ i j (γ : Path (q i) (q j)), (∀ t, γ t ∈ Sd) → ∀ p,
      C.collarLabelling.toFun _ (hM _ (hqU j)) (lf j (p.trans (qmk γ))) =
        C.collarLabelling.toFun _ (hM _ (hqU i)) (lf i p) := by
    intro i j γ hγ p
    have h := Ls.map_path (q i) (q j) (hqs i).1 (hqs j).1 p γ hγ
    rw [hLs _ _ (hqs i).2 (hqU i), hLs _ _ (hqs j).2 (hqU j)] at h
    exact C.ends_injective hloc (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hone : ∀ i j (γ : Path (q i) (q j)), (∀ t, γ t ∈ Sd) → i = j := by
    intro i j γ hγ
    obtain ⟨ti, -, hti, ei⟩ := hret i _ (hqN i)
    obtain ⟨tj, -, htj, ej⟩ := hret j _ (hqN j)
    exact (eq_of_collarLabelling_eq hβ hopen
      (hedge i j γ hγ (qmk (PathConnectedSpace.somePath _ _))) htj hti ej ei).symm
  have hnull : ∀ j (γ : Path (q j) (q j)), (∀ t, γ t ∈ Sd) → γ.Homotopic (Path.refl _) := by
    intro j γ hγ
    let p : Quotient (E.bottom p₀) (q j) := qmk (PathConnectedSpace.somePath _ _)
    have h : p.trans (qmk γ) = p := (T.comp st push).lift_injective hb ⟨q j, hqU j⟩
      (collarLabelling_injective hβ hopen (hM _ (hqU j)) (hedge j j γ hγ p))
    have h' := congrArg p.symm.trans h
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl] at h'
    exact Path.Homotopic.Quotient.eq.1 h'
  -- the components through the middles
  let D : Set X := ⋃ j, connectedComponentIn Sd (q j)
  have hDS : D ⊆ Sd := iUnion_subset fun j => connectedComponentIn_subset _ _
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun j => (hSd.isClosed_component _).1
  have hDr : IsClosed (Sd \ D) := by
    have e : Sd \ D = Sd ∩ ⋂ j, Sd \ connectedComponentIn Sd (q j) := by
      ext x
      simp only [D, mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, not_exists]
      exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
    rw [e]
    exact hSd.1.inter (isClosed_iInter fun j => (hSd.isClosed_component _).2)
  have hqD : ∀ j, q j ∈ D := fun j => mem_iUnion.2 ⟨j, mem_connectedComponentIn (hqs j).1⟩
  have hcomp : ∀ x ∈ D, ∃ j, connectedComponentIn D x = connectedComponentIn Sd (q j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine ⟨j, Subset.antisymm ?_ ?_⟩
    · exact (connectedComponentIn_mono _ hDS).trans (connectedComponentIn_eq hj).ge
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hj
        (subset_iUnion (fun j => connectedComponentIn Sd (q j)) j)
  have hDisc : ∀ j, IsPathConnected (connectedComponentIn Sd (q j)) ∧
      Nonempty (connectedComponentIn Sd (q j) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    intro j
    set K := connectedComponentIn Sd (q j)
    have hK : IsSmoothTwoSidedSurface K := hSd.component _
    have hqK : q j ∈ K := mem_connectedComponentIn (hqs j).1
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.isCompact
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1
      (isConnected_connectedComponentIn_iff.2 (hqs j).1)
    have hKm := hK.isTopologicalManifoldWithBoundary
    choose c hc using hKm.exists_chart
    let : ChartedSpace (EuclideanHalfSpace 2) K :=
      { atlas := range c
        chartAt := c
        mem_chart_source := hc
        chart_mem_atlas := fun y => mem_range_self y }
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) K
    have hKp : PathConnectedSpace K := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hsub : Subsingleton (FundamentalGroup K ⟨q j, hqK⟩) := ⟨fun g g' => by
      have one : ∀ g : FundamentalGroup K ⟨q j, hqK⟩, g = 1 := fun g => by
        refine hinj.connectedComponentIn (q j) ⟨q j, hqK⟩ ?_
        rw [map_one]
        obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
        exact Path.Homotopic.Quotient.eq.2 (hnull j _ fun t =>
          connectedComponentIn_subset _ _ (l t).2)
      rw [one g, one g']⟩
    have hsc : SimplyConnectedSpace K := simply_connected_iff_loops_nullhomotopic.2 ⟨hKp, fun y γ => by
      have : Subsingleton (FundamentalGroup K y) := (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (hKp.somePath ⟨q j, hqK⟩ y)).toEquiv.symm.subsingleton
      exact Path.Homotopic.Quotient.eq.1
        (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
    obtain ⟨φ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hKm
      ⟨⟨q j, hqK⟩, (hK.mem_boundary_iff _).2 (hbd3 ▸ hcore (hqs j).2)⟩
    exact ⟨isPathConnected_iff_pathConnectedSpace.2 hKp, ⟨φ.trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp)⟩⟩
  refine ⟨s, hs, D, hSd.of_isClosed hDS hDc hDr, fun x hx => ?_, fun x hx => ?_, hqD,
    fun i j h => ?_, ?_⟩
  · obtain ⟨j, e⟩ := hcomp x hx
    rw [e]
    exact (hDisc j).2
  · obtain ⟨j, e⟩ := hcomp x hx
    exact ⟨j, e ▸ mem_connectedComponentIn (hqs j).1⟩
  · have h' : q j ∈ connectedComponentIn Sd (q i) := connectedComponentIn_mono _ hDS h
    obtain ⟨γ, hγ⟩ := (hDisc i).1.joinedIn _ (mem_connectedComponentIn (hqs i).1) _ h'
    exact hone i j γ fun t => connectedComponentIn_subset _ _ (hγ t)
  · refine Subset.antisymm ((inter_subset_inter_left _ hDS).trans htr.le) fun x hx => ?_
    refine ⟨?_, (htr.ge hx).2⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    have hc : IsPreconnected (S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s}) := by
      refine IsPreconnected.image ?_ _ ((S.continuousOn_strip j).mono fun w hw =>
        ⟨hw.1.trans_lt (by norm_num), by rw [hw.2]; exact hs.trans (by norm_num)⟩)
      have e : {z : ℂ | |z.re| ≤ 5 / 2 ∧ z.im = s} =
          (fun a : ℝ => (a : ℂ) + s * Complex.I) '' Icc (-(5 / 2)) (5 / 2) := by
        ext w
        refine ⟨fun hw => ⟨w.re, abs_le.1 hw.1, Complex.ext (by simp) (by simp [hw.2])⟩, ?_⟩
        rintro ⟨a, ha, rfl⟩
        simpa [abs_le] using ha
      rw [e]
      exact isPreconnected_Icc.image _ (by fun_prop)
    exact mem_iUnion.2 ⟨j, hc.subset_connectedComponentIn ⟨_, ⟨by norm_num, rfl⟩, rfl⟩
      (fun w hw => (htr.ge (mem_iUnion.2 ⟨j, hw⟩)).1) ⟨z, hz, rfl⟩⟩

end Manifold3
