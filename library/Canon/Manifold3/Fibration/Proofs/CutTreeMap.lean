import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast

/-!
# Maps of collared sets that keep the fundamental group

A map that is bijective on classes of paths and carries a collared set into one, the complement
into the complement, gives a bijection of the trees when the pieces of the two sets correspond and
the two sides of each piece go to different sides.  So the complement of one set is path connected
with all loops null in the space exactly when this holds for the other.

## Main results

* `Canon.TwoSidedCut.map_sides_of_collar`: sides go to different sides, from one collar fibre.
* `Canon.TwoSidedCut.injective_map_compl`, `Canon.TwoSidedCut.surjective_map_compl`
* `Canon.TwoSidedCut.loops_null_compl_of_map`, `Canon.TwoSidedCut.isPathConnected_compl_of_map`
* `Canon.TwoSidedCut.loops_null_compl_map`, `Canon.TwoSidedCut.isPathConnected_compl_map`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : TwoSidedCut X)
  (C : TwoSidedCut M) (f : C(X, M)) {x₀ : X}

/-- The point of the collar where a fibre arrives at a given height lies on that side of the
piece of the middle. -/
private theorem map_side_eq_of_segment (hS : MapsTo f D.surface C.surface)
    (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ) (s : D.surface) {t a : ℝ} (ha : a ≠ 0) {b : ℝ}
    (hb : b ≠ 0) (hbt : 0 < b * t)
    (hseg : ∀ u : I, f (D.fibrePath s 0 t u) ∈ range C.collar)
    (hsign : 0 < a * (C.coord ⟨f (D.collar (s, t)), by simpa using hseg 1⟩).2)
    (p : Quotient x₀ (s : X)) :
    Piece.map f hc (D.side hb (Piece.of s.2 p)) =
      C.side ha (Piece.map f hS (Piece.of s.2 p)) := by
  have ht : t ≠ 0 := fun h => by simp [h] at hbt
  have hz : D.collar (s, t) ∈ D.surfaceᶜ := fun h => ht (D.collar_mem_surface_iff.1 h)
  rw [D.side_of_out hb ht hbt, Piece.map_of, Piece.map_of]
  set η : Path (f s) (f (D.collar (s, t))) :=
    ((D.fibrePath s 0 t).map f.continuous).cast (congrArg f (D.collar_zero s).symm) rfl with hη
  have hkey : (p.trans (D.out s t)).map f = (p.map f).trans (qmk η) := by
    induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [D.out_eq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg qmk (Path.ext (funext fun u => by
      simp only [η, Path.map_coe, Path.cast_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl))
  rw [hkey]
  set g := C.coord ⟨f (D.collar (s, t)), by simpa using hseg 1⟩ with hg
  have hgc : C.collar g = f (D.collar (s, t)) := C.collar_coord _
  have hfs : f s ∈ range C.collar := C.surface_subset_range (hS s.2)
  have hy : f (D.collar (s, t)) ∈ range C.collar := ⟨g, hgc⟩
  have hmid : C.coord ⟨f s, hfs⟩ = (⟨f s, hS s.2⟩, 0) :=
    C.isOpenEmbedding.injective ((C.collar_coord _).trans (C.collar_zero ⟨f s, hS s.2⟩).symm)
  have hpath := C.collarLabelling.map_path _ _ hfs hy (p.map f) η fun u => hseg u
  have h0 : C.collarLabelling.toFun _ hfs (p.map f) = Piece.of (hS s.2) (p.map f) :=
    C.edgeAt_of_mem hmid _ _
  rw [h0] at hpath
  rw [← hpath]
  show _ = C.side ha (C.edgeAt (((p.map f).trans (qmk η)).cast rfl hgc))
  exact ((C.side_edgeAt ha (fun h => hsign.ne' (by rw [h, mul_zero])) hsign _).trans
    (Piece.of_cast hgc _ _ _)).symm

/-- If the two ends of a short fibre of each piece go to different sides, the two sides of every
piece go to different sides. -/
theorem map_sides_of_collar (hS : MapsTo f D.surface C.surface)
    (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
    (hfib : ∀ x ∈ D.surface, ∃ s : D.surface, JoinedIn D.surface (s : X) x ∧ ∃ (t : ℝ) (ht : 0 < t),
      ∃ hr : ∀ r ∈ Icc (-t) t, f (D.collar (s, r)) ∈ range C.collar,
        (C.coord ⟨_, hr t ⟨by linarith, le_rfl⟩⟩).2 *
          (C.coord ⟨_, hr (-t) ⟨le_rfl, by linarith⟩⟩).2 < 0)
    (e : Piece x₀ D.surface) :
    (Piece.map f hc (D.minus e) = C.minus (Piece.map f hS e) ∧
        Piece.map f hc (D.plus e) = C.plus (Piece.map f hS e)) ∨
      (Piece.map f hc (D.minus e) = C.plus (Piece.map f hS e) ∧
        Piece.map f hc (D.plus e) = C.minus (Piece.map f hS e)) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨s, hsx, t, ht, hr, hsign⟩ := hfib x hx
  have heq : Piece.of hx p = Piece.of s.2 (p.trans (qmk hsx.somePath.symm)) :=
    (Piece.of_trans hx s.2 p _ fun u => hsx.somePath_mem _).symm
  rw [heq]
  set q := p.trans (qmk hsx.somePath.symm)
  have hseg : ∀ {r : ℝ}, |r| = t → ∀ u : I, f (D.fibrePath s 0 r u) ∈ range C.collar := by
    intro r hrt u
    rw [fibrePath_apply, AffineMap.lineMap_apply_ring']
    refine hr _ (abs_le.1 ?_)
    rw [sub_zero, add_zero, abs_mul, hrt, abs_of_nonneg u.2.1]
    exact mul_le_of_le_one_left ht.le u.2.2
  have hp := hseg (abs_of_pos ht)
  have hm := hseg (show |(-t)| = t by rw [abs_neg, abs_of_pos ht])
  have hne : ∀ {a : ℝ}, a ≠ 0 → (0 < a → 0 < (1 : ℝ) * a) ∧ (a < 0 → 0 < (-1 : ℝ) * a) :=
    fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨D.map_side_eq_of_segment C f hS hc s _ _ (by linarith) hm ((hne h2.ne).2 h2) q,
      D.map_side_eq_of_segment C f hS hc s _ _ (by linarith) hp ((hne h1.ne').1 h1) q⟩
  · exact .inr ⟨D.map_side_eq_of_segment C f hS hc s _ _ (by linarith) hm ((hne h2.ne').1 h2) q,
      D.map_side_eq_of_segment C f hS hc s _ _ (by linarith) hp ((hne h1.ne).2 h1) q⟩

variable [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hlocX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hlocM : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hbij : ∀ x y : X, Bijective fun γ : Quotient x y => γ.map f)
  (hS : MapsTo f D.surface C.surface) (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
  (hsides : ∀ e : Piece x₀ D.surface,
    (Piece.map f hc (D.minus e) = C.minus (Piece.map f hS e) ∧
        Piece.map f hc (D.plus e) = C.plus (Piece.map f hS e)) ∨
      (Piece.map f hc (D.minus e) = C.plus (Piece.map f hS e) ∧
        Piece.map f hc (D.plus e) = C.minus (Piece.map f hS e)))
  (hjoin : ∀ x ∈ D.surface, ∀ y ∈ D.surface,
    JoinedIn C.surface (f x) (f y) → JoinedIn D.surface x y)
  (hnull : ∀ (z : M) (l : Path z z), (∀ t, l t ∈ C.surface) → l.Homotopic (Path.refl z))

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
include hbij hjoin hnull in
/-- Pieces of the set with one image are one when each piece of the image holds one piece and
loops in it are null. -/
theorem injective_map_surface : Injective (Piece.map f hS (x₀ := x₀)) := by
  intro e e' h
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨y, hy, q, rfl⟩ := e'.exists_of
  rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, h⟩ := h
  have hxy := hjoin x hx y hy ⟨η, hη⟩
  refine Piece.of_eq_of_iff.2 ⟨hxy.somePath, hxy.somePath_mem, (hbij _ _).1 ?_⟩
  show q.map f = (p.trans _).map f
  rw [h, quotient_map_trans]
  congr 1
  have hl := Path.Homotopic.Quotient.eq.2 <| hnull _
    (η.trans (hxy.somePath.map f.continuous).symm) fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hη _, hS (hxy.somePath_mem _)]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at hl
  rw [← Path.Homotopic.Quotient.mk_map]
  calc qmk η = ((qmk η).trans (qmk (hxy.somePath.map f.continuous)).symm).trans
        (qmk (hxy.somePath.map f.continuous)) := by simp
    _ = qmk (hxy.somePath.map f.continuous) := by
      rw [hl, Path.Homotopic.Quotient.refl_trans]

include hlocX hlocM hbij hsides hjoin hnull in
/-- The map of the vertices of the trees is injective. -/
theorem injective_map_compl : Injective (Piece.map f hc (x₀ := x₀)) := by
  have hinj := D.injective_map_surface C f hbij hS hjoin hnull (x₀ := x₀)
  have hadj : ∀ {u v}, (D.graph x₀).Adj u v →
      (C.graph (f x₀)).Adj (Piece.map f hc u) (Piece.map f hc v) := fun {u v} huv => by
    rcases (D.graph_adj_iff hlocX).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      rcases hsides e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [C.adj_ends hlocM _, (C.adj_ends hlocM _).symm, (C.adj_ends hlocM _).symm,
      C.adj_ends hlocM _]
  -- edges whose ends have one image are one
  have hedge : ∀ e e' : Piece x₀ D.surface,
      s(Piece.map f hc (D.minus e), Piece.map f hc (D.plus e)) =
        s(Piece.map f hc (D.minus e'), Piece.map f hc (D.plus e')) → e = e' := by
    intro e e' h
    refine hinj ?_
    rcases hsides e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsides e' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      rw [h1, h2, h1', h2'] at h <;> rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals first
      | exact C.ends_injective hlocM ha hb
      | exact C.ends_injective hlocM hb ha
      | exact (C.minus_ne_plus hlocM _ _ ⟨ha, hb⟩).elim
      | exact (C.minus_ne_plus hlocM _ _ ⟨hb, ha⟩).elim
  refine injective_hom_of_injOn_neighbours (D.isTree_graph hlocX).connected
    (C.isTree_graph hlocM).isAcyclic ⟨Piece.map f hc, hadj⟩ fun u v w hu hw h => ?_
  obtain ⟨e, he⟩ : ∃ e, s(v, u) = s(D.minus e, D.plus e) := by
    rcases (D.graph_adj_iff hlocX).1 hu with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;> refine ⟨e, ?_⟩ <;>
      rw [h1, h2]
    exact Sym2.eq_swap
  obtain ⟨e', he'⟩ : ∃ e, s(v, w) = s(D.minus e, D.plus e) := by
    rcases (D.graph_adj_iff hlocX).1 hw with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;> refine ⟨e, ?_⟩ <;>
      rw [h1, h2]
    exact Sym2.eq_swap
  change Piece.map f hc u = Piece.map f hc w at h
  have heq : e = e' := hedge e e' <| by
    have h1 := congrArg (Sym2.map (Piece.map f hc)) he
    have h2 := congrArg (Sym2.map (Piece.map f hc)) he'
    simp only [Sym2.map_mk] at h1 h2
    rw [← h1, ← h2, h]
  rw [← heq, ← he] at he'
  exact (Sym2.congr_right.1 he').symm

variable (hmeet : ∀ z ∈ C.surface, ∃ x ∈ D.surface, JoinedIn C.surface (f x) z)

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
include hbij hmeet in
/-- Every piece of the image set comes from one of the set. -/
theorem surjective_map_surface : Surjective (Piece.map f hS (x₀ := x₀)) := by
  intro e
  obtain ⟨z, hz, r, rfl⟩ := e.exists_of
  obtain ⟨x, hx, hxz⟩ := hmeet z hz
  obtain ⟨q, hq⟩ := (hbij x₀ x).2 (r.trans (qmk hxz.somePath).symm)
  refine ⟨Piece.of hx q, ?_⟩
  rw [Piece.map_of, Piece.of_eq_of_iff]
  refine ⟨hxz.somePath, hxz.somePath_mem, ?_⟩
  rw [show q.map f = _ from hq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hlocM hbij hsides hmeet in
/-- The map of the vertices of the trees is surjective. -/
theorem surjective_map_compl (hx₀ : x₀ ∈ D.surfaceᶜ) :
    Surjective (Piece.map f hc (x₀ := x₀)) := by
  intro v
  obtain ⟨w⟩ := (C.isTree_graph hlocM).connected.preconnected v
    (Piece.map f hc (Piece.of hx₀ (Path.Homotopic.Quotient.refl x₀)))
  cases w with
  | nil => exact ⟨_, rfl⟩
  | cons h _ =>
    rcases (C.graph_adj_iff hlocM).1 h with ⟨e, h1, -⟩ | ⟨e, -, h2⟩
    · obtain ⟨e, rfl⟩ := D.surjective_map_surface C f hbij hS hmeet e
      rcases hsides e with ⟨h, -⟩ | ⟨-, h⟩
      exacts [⟨_, h.trans h1⟩, ⟨_, h.trans h1⟩]
    · obtain ⟨e, rfl⟩ := D.surjective_map_surface C f hbij hS hmeet e
      rcases hsides e with ⟨-, h⟩ | ⟨h, -⟩
      exacts [⟨_, h.trans h2⟩, ⟨_, h.trans h2⟩]

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
include hbij hc in
/-- Loops off the set are null if those off its image set are. -/
theorem loops_null_compl_of_map
    (h : ∀ (z : M) (l : Path z z), (∀ t, l t ∉ C.surface) → l.Homotopic (Path.refl z)) (x : X)
    (l : Path x x) (hl : ∀ t, l t ∉ D.surface) : l.Homotopic (Path.refl x) := by
  refine Path.Homotopic.Quotient.eq.1 ((hbij x x).1 ?_)
  show (qmk l).map f = (qmk (Path.refl x)).map f
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq]
  exact h _ _ fun t => hc (hl t)

include hlocX hlocM hbij hsides hjoin hnull in
/-- The complement of the set is path connected if that of its image set is. -/
theorem isPathConnected_compl_of_map (hx₀ : x₀ ∈ D.surfaceᶜ)
    (h : IsPathConnected C.surfaceᶜ) : IsPathConnected D.surfaceᶜ := by
  refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
  have hη := h.joinedIn (f x₀) (hc hx₀) (f y) (hc hy)
  obtain ⟨q, hq⟩ := (hbij x₀ y).2 (qmk hη.somePath)
  have := D.injective_map_compl C f hlocX hlocM hbij hS hc hsides hjoin hnull
    (a₁ := Piece.of hx₀ (Path.Homotopic.Quotient.refl x₀)) (a₂ := Piece.of hy q) (by
      rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff]
      refine ⟨hη.somePath, hη.somePath_mem, ?_⟩
      rw [show q.map f = _ from hq]
      exact (Path.Homotopic.Quotient.refl_trans _).symm)
  obtain ⟨η, hη', -⟩ := Piece.of_eq_of_iff.1 this
  exact ⟨η, hη'⟩

include hlocM hbij hsides hmeet in
omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The complement of the image set is path connected if that of the set is. -/
theorem isPathConnected_compl_map (hx₀ : x₀ ∈ D.surfaceᶜ) (h : IsPathConnected D.surfaceᶜ) :
    IsPathConnected C.surfaceᶜ := by
  refine ⟨f x₀, hc hx₀, fun {z} hz => ?_⟩
  obtain ⟨r⟩ := PathConnectedSpace.joined (f x₀) z
  obtain ⟨v, hv⟩ := D.surjective_map_compl C f hlocM hbij hS hc hsides hmeet hx₀
    (Piece.of hz (qmk r))
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 hv
  exact (((h.joinedIn x₀ hx₀ y hy : JoinedIn D.surfaceᶜ x₀ y).map f.continuous).mono
      hc.image_subset).trans
    ⟨η, hη⟩

include hlocX hlocM hbij hsides hjoin hnull hmeet in
/-- Loops off the image set are null if those off the set are. -/
theorem loops_null_compl_map (hx₀ : x₀ ∈ D.surfaceᶜ)
    (h : ∀ (x : X) (l : Path x x), (∀ t, l t ∉ D.surface) → l.Homotopic (Path.refl x))
    (z : M) (l : Path z z) (hl : ∀ t, l t ∉ C.surface) : l.Homotopic (Path.refl z) := by
  have hz : z ∈ C.surfaceᶜ := fun hm => hl 0 (by rwa [l.source])
  obtain ⟨r⟩ := PathConnectedSpace.joined (f x₀) z
  obtain ⟨v, hv⟩ := D.surjective_map_compl C f hlocM hbij hS hc hsides hmeet hx₀
    (Piece.of hz (qmk r))
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  obtain ⟨η, hη, hr⟩ := Piece.of_eq_of_iff.1 hv
  -- the loop moved to a point of the image comes from a loop which keeps the vertex
  let L : Quotient (f y) (f y) := (qmk η).trans ((qmk l).trans (qmk η).symm)
  obtain ⟨m, hm⟩ := (hbij y y).2 L
  have hv' : Piece.map f hc (Piece.of hy (q.trans m)) = Piece.map f hc (Piece.of hy q) := by
    rw [hv, Piece.map_of]
    refine Piece.of_eq_of_iff.2 ⟨η.trans l.symm, fun t => ?_, ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      exacts [hη _, hl _]
    · rw [quotient_map_trans, show m.map f = L from hm, hr, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      simp only [L, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (qmk η).symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
  obtain ⟨η', hη', hq⟩ := Piece.of_eq_of_iff.1
    (D.injective_map_compl C f hlocX hlocM hbij hS hc hsides hjoin hnull hv').symm
  have hm' : m = Path.Homotopic.Quotient.refl y := by
    have : m = qmk η' := by
      calc m = q.symm.trans (q.trans m) := by simp [← Path.Homotopic.Quotient.trans_assoc]
        _ = qmk η' := by rw [hq, ← Path.Homotopic.Quotient.trans_assoc]; simp
    rw [this, ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    exact h y η' hη'
  have hL : L = Path.Homotopic.Quotient.refl (f y) := by
    rw [← show m.map f = L from hm, hm', ← Path.Homotopic.Quotient.mk_refl,
      ← Path.Homotopic.Quotient.mk_map]
    exact congrArg qmk (Path.ext rfl)
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_refl]
  calc qmk l = (qmk η).symm.trans (L.trans (qmk η)) := by
        simp [L, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (qmk η).symm]
    _ = _ := by simp [hL]

end Canon.TwoSidedCut

end
