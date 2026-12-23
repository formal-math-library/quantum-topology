import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sides of corresponding bands

Two collared surfaces are labelled by edges and their complements by vertices, alike along a
correspondence of boundary path classes, and the boundary map carries collar to collar at each
boundary point of the first surface, keeping or reversing the height. The two sides of a point of
the second surface carry different vertices, so the choice is constant along each piece of the
first surface. A band of a surface is such a collar, so signs on its rim extend.

## Main definitions

* `Canon.SurfaceBand.twoSidedCut`: a band of a compact set as a collar.
* `Canon.SurfaceBand.outPath`: the path out of the set along a fibre of the band.

## Main results

* `Canon.TwoSidedCut.sym2_label_out`, `Canon.SurfaceBand.sym2_label_outPath`: the two sides of a
  point carry the two ends of its edge.
* `Canon.TwoSidedCut.label_out_ne`: the two sides of a point carry different vertices.
* `Canon.SurfaceBand.label_outPath`: along a path in the set a side keeps its vertex.
* `Canon.TwoSidedCut.exists_sideSigns`, `Canon.SurfaceBand.exists_sideSigns`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M} {V : Type*}
  {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → V × V → V × V}

/-- Off height zero the collar misses the set. -/
theorem collar_notMem {t : ℝ} (ht : t ≠ 0) (x : C.surface) : C.collar (x, t) ∈ C.surfaceᶜ :=
  fun h => ht (C.collar_mem_surface_iff.1 h)

/-- Along a path in the set and heights of one sign the vertex of the fibre is constant. -/
theorem label_out_eq (Lc : Labelling actV C.surfaceᶜ) {x y : C.surface} (α : Path x y) {a c : ℝ}
    (hac : 0 < a * c) (q : Quotient x₀ (x : M)) (ha : C.collar (x, a) ∈ C.surfaceᶜ)
    (hc : C.collar (y, c) ∈ C.surfaceᶜ) :
    Lc.toFun _ hc ((q.trans (qmk (α.map continuous_subtype_val))).trans (C.out y c)) =
      Lc.toFun _ ha (q.trans (C.out x a)) := by
  have h := C.out_trans_collar (α.prod (Path.segment a c))
  rw [Path.Homotopic.Quotient.trans_assoc,
    show α.map continuous_subtype_val =
      ((α.prod (Path.segment a c)).map continuous_fst).map continuous_subtype_val from Path.ext rfl,
    ← h, ← Path.Homotopic.Quotient.trans_assoc]
  refine Lc.map_path _ _ ha hc _ _ fun u hu => ?_
  have hu' : AffineMap.lineMap a c (u : ℝ) = 0 :=
    C.collar_mem_surface_iff.1 (show C.collar (α u, AffineMap.lineMap a c (u : ℝ)) ∈ C.surface from
      hu)
  rw [AffineMap.lineMap_apply_ring'] at hu'
  obtain ⟨h0, h1⟩ := u.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hac with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · nlinarith [mul_nonneg h0 h3.le, mul_nonneg (sub_nonneg.2 h1) h2.le]
  · nlinarith [mul_nonneg h0 (neg_nonneg.2 h3.le),
      mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h2.le)]

/-- Vertices with the heights of one sign agree at one point. -/
theorem label_out_eq_of_pos (Lc : Labelling actV C.surfaceᶜ) (x : C.surface) {a c : ℝ}
    (hac : 0 < a * c) (q : Quotient x₀ (x : M)) (ha : C.collar (x, a) ∈ C.surfaceᶜ)
    (hc : C.collar (x, c) ∈ C.surfaceᶜ) :
    Lc.toFun _ hc (q.trans (C.out x c)) = Lc.toFun _ ha (q.trans (C.out x a)) := by
  have h := C.label_out_eq Lc (Path.refl x) hac q ha hc
  rw [show (Path.refl x).map continuous_subtype_val = Path.refl (x : M) from Path.ext rfl,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at h
  exact h

/-- When the labellings have sides and edges have two ends, the two sides of a point carry the two
ends of its edge. -/
theorem sym2_label_out [LocallyPathConnectedSpace M] {Lc : Labelling actV C.surfaceᶜ}
    {Ls : Labelling actE C.surface} (hsides : Lc.HasSides Ls)
    (hne : ∀ x hx q, (Ls.toFun x hx q).1 ≠ (Ls.toFun x hx q).2) (x : C.surface) {a c : ℝ}
    (hac : a * c < 0) (q : Quotient x₀ (x : M)) (ha : C.collar (x, a) ∈ C.surfaceᶜ)
    (hc : C.collar (x, c) ∈ C.surfaceᶜ) :
    s(Lc.toFun _ ha (q.trans (C.out x a)), Lc.toFun _ hc (q.trans (C.out x c))) =
      s((Ls.toFun x x.2 q).1, (Ls.toFun x x.2 q).2) := by
  have := C.locallyPathConnectedSpace_surface
  obtain ⟨O, hO, hxO, -, -, -, A, B, -, ⟨-, hAO, hxA, hlA⟩, ⟨-, hBO, hxB, hlB⟩⟩ := hsides x x.2
  have hmem : C.collar ⁻¹' O ∈ 𝓝 ((x, 0) : C.surface × ℝ) :=
    C.isOpenEmbedding.continuous.continuousAt (hO.mem_nhds ((C.collar_zero x).symm ▸ hxO))
  rw [nhds_prod_eq] at hmem
  obtain ⟨N₀, hN₀, J, hJ, hsub⟩ := Filter.mem_prod_iff.1 hmem
  obtain ⟨N, ⟨hN, hxN, hNc⟩, hNN⟩ := (isOpen_isPathConnected_basis _).mem_iff.1 hN₀
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 hJ
  have hW : C.collar '' (N ×ˢ Metric.ball 0 ε) ∈ 𝓝 (x : M) :=
    (C.isOpenEmbedding.isOpenMap _ (hN.prod Metric.isOpen_ball)).mem_nhds
      ⟨(x, 0), ⟨hxN, Metric.mem_ball_self hε⟩, C.collar_zero x⟩
  -- a half meets the collar at a height of one sign, and its vertex is that of the sign
  have key : ∀ (H : Set M) (v : V), H ⊆ O \ C.surface → (x : M) ∈ closure H →
      (∀ y ∈ H, ∀ (hy : y ∈ C.surfaceᶜ) (η : Path (x : M) y), (∀ t, η t ∈ O) →
        Lc.toFun y hy (q.trans (qmk η)) = v) →
      ∃ s : ℝ, s ≠ 0 ∧ ∀ r, 0 < s * r → ∀ hr : C.collar (x, r) ∈ C.surfaceᶜ,
        Lc.toFun _ hr (q.trans (C.out x r)) = v := by
    intro H v hH hxH hl
    obtain ⟨_, ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩, hz⟩ := mem_closure_iff_nhds.1 hxH _ hW
    have hs0 : s ≠ 0 := fun h => (hH hz).2 (C.collar_mem_surface_iff.2 h)
    refine ⟨s, hs0, fun r hr hrS => ?_⟩
    obtain ⟨α, hα⟩ := hNc.joinedIn x hxN y hy
    have hlow : ∀ u, (α.map continuous_subtype_val) u ∈ O := fun u => by
      rw [show (α.map continuous_subtype_val) u = C.collar (α u, 0) from (C.collar_zero _).symm]
      exact hsub ⟨hNN (hα u), hεJ (Metric.mem_ball_self hε)⟩
    have hvert : ∀ u, (C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl u ∈ O := fun u => by
      refine hsub (show (y, AffineMap.lineMap 0 s (u : ℝ)) ∈ N₀ ×ˢ J from ⟨hNN hy, hεJ ?_⟩)
      exact (convex_ball (0 : ℝ) ε).lineMap_mem (Metric.mem_ball_self hε) hs u.2
    set η := (α.map continuous_subtype_val).trans
      ((C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl)
    have hηO : ∀ u, η u ∈ O := fun u => by
      have hu : η u ∈ range η := mem_range_self u
      rw [Path.trans_range] at hu
      rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [← hw]
      exacts [hlow w, hvert w]
    rw [← hl _ hz (hH hz).2 η hηO, Path.Homotopic.Quotient.mk_trans, ← out_eq,
      ← Path.Homotopic.Quotient.trans_assoc]
    exact (C.label_out_eq Lc α (by rwa [mul_comm]) q hrS _).symm
  obtain ⟨sA, hsA, hA⟩ := key A _ hAO hxA fun y hy hy' η hη => hlA y hy hy' η hη q
  obtain ⟨sB, hsB, hB⟩ := key B _ hBO hxB fun y hy hy' η hη => hlB y hy hy' η hη q
  -- the halves lie at heights of opposite signs
  rcases (mul_ne_zero hsA hsB).lt_or_gt with hAB | hAB
  · rcases lt_or_gt_of_ne (mul_ne_zero hsA (left_ne_zero_of_mul hac.ne)) with h | h
    · rw [hA c (by nlinarith [mul_self_pos.2 (left_ne_zero_of_mul hac.ne)]) hc,
        hB a (by nlinarith [mul_self_pos.2 hsA]) ha]
      exact Sym2.eq_swap
    · rw [hA a h ha, hB c (by nlinarith [mul_self_pos.2 hsA]) hc]
  · refine absurd ((hA sA (mul_self_pos.2 hsA) (C.collar_notMem hsA _)).symm.trans
      (hB sA (by rwa [mul_comm]) (C.collar_notMem hsA _))) (hne _ _ _)

/-- When the labellings have sides and edges have two ends, the two sides of a point carry
different vertices. -/
theorem label_out_ne [LocallyPathConnectedSpace M] {Lc : Labelling actV C.surfaceᶜ}
    {Ls : Labelling actE C.surface} (hsides : Lc.HasSides Ls)
    (hne : ∀ x hx q, (Ls.toFun x hx q).1 ≠ (Ls.toFun x hx q).2) (x : C.surface) {a c : ℝ}
    (hac : a * c < 0) (q : Quotient x₀ (x : M)) (ha : C.collar (x, a) ∈ C.surfaceᶜ)
    (hc : C.collar (x, c) ∈ C.surfaceᶜ) :
    Lc.toFun _ ha (q.trans (C.out x a)) ≠ Lc.toFun _ hc (q.trans (C.out x c)) := fun h => by
  have h' := C.sym2_label_out hsides hne x hac q ha hc
  rw [h] at h'
  rcases Sym2.eq_iff.1 h' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  exacts [hne _ _ _ (e₁.symm.trans e₂), hne _ _ _ (e₂.symm.trans e₁)]

variable {A A' M' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace M']
  {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}

private theorem label_congr {W : Set M} (L : Labelling actV W) {x z w : M} (h : w = z)
    (hz : z ∈ W) (hw : w ∈ W) (q : Quotient x₀ x) (η : Path x z) (η' : Path x w)
    (he : ∀ u, η u = η' u) :
    L.toFun z hz (q.trans (qmk η)) = L.toFun w hw (q.trans (qmk η')) := by
  subst h
  rw [Path.ext (funext he)]

/-- Signs with which the boundary map carries one collar to the other on the rim extend to a
locally constant choice on the surface. -/
theorem exists_sideSigns [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [LocallyPathConnectedSpace M'] (C' : TwoSidedCut M') (hi : IsEmbedding i)
    (Θ : BoundaryPathIso i i' b) {a₀ : A}
    {actV : FundamentalGroup M (i a₀) → V → V} {actE : FundamentalGroup M (i a₀) → V × V → V × V}
    {actV' : FundamentalGroup M' (i' (b a₀)) → V → V}
    {actE' : FundamentalGroup M' (i' (b a₀)) → V × V → V × V}
    (Lc : Labelling actV C.surfaceᶜ) (Ls : Labelling actE C.surface)
    (Lc' : Labelling actV' C'.surfaceᶜ) (Ls' : Labelling actE' C'.surface)
    (hlabc : ∀ a (ha : i a ∈ C.surfaceᶜ) (ha' : i' (b a) ∈ C'.surfaceᶜ) p,
      Lc.toFun (i a) ha p = Lc'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p))
    (hlab : ∀ a (ha : i a ∈ C.surface) (ha' : i' (b a) ∈ C'.surface) p,
      s((Ls.toFun (i a) ha p).1, (Ls.toFun (i a) ha p).2) =
        s((Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ C'.surface) q y (hy : y ∈ C'.surface) q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ C'.surface) ∧ q' = q.trans (qmk η))
    (hsides' : Lc'.HasSides Ls')
    (hne' : ∀ x hx q, (Ls'.toFun x hx q).1 ≠ (Ls'.toFun x hx q).2)
    (g : C.surface → C'.surface) (ε : {a // i a ∈ C.surface} → Bool)
    (hband : ∀ (a : {a // i a ∈ C.surface}) (t : ℝ), |t| ≤ 1 → ∃ c,
      i c = C.collar (⟨i a, a.2⟩, t) ∧
        i' (b c) = C'.collar (g ⟨i a, a.2⟩, if ε a then t else -t))
    (hmeet : ∀ x : C.surface, ∃ a : {a // i a ∈ C.surface}, Joined x ⟨i a, a.2⟩) :
    ∃ e : C.surface → Bool, IsLocallyConstant e ∧ ∀ a, e ⟨i a.1, a.2⟩ = ε a := by
  classical
  have hgb : ∀ a : {a // i a ∈ C.surface}, (g ⟨i a, a.2⟩ : M') = i' (b a) := fun a => by
    obtain ⟨c, hc, hc'⟩ := hband a 0 (by simp)
    obtain rfl : c = a := hi.injective (hc.trans (C.collar_zero _))
    simpa [C'.collar_zero] using hc'.symm
  have hbS : ∀ a : {a // i a ∈ C.surface}, i' (b a) ∈ C'.surface := fun a => hgb a ▸ (g _).2
  let sg : Bool → ℝ → ℝ := fun e t => if e then t else -t
  have hsg : ∀ e t, t ≠ 0 → sg e t ≠ 0 := fun e t ht => by cases e <;> simpa [sg] using ht
  -- on the rim
  have hrim : ∀ (a : {a // i a ∈ C.surface}) (p : Quotient (i a₀) (i a)) (t : ℝ) (ht : t ≠ 0),
      Lc.toFun _ (C.collar_notMem ht _) (p.trans (C.out ⟨i a, a.2⟩ t)) =
        Lc'.toFun _ (C'.collar_notMem (hsg (ε a) t ht) _)
        ((Θ.toEquiv a₀ a p).trans (C'.out ⟨i' (b a), hbS a⟩ (sg (ε a) t))) := by
    intro a p t ht
    set s : ℝ := if 0 < t then 1 else -1 with hs
    have hs0 : s ≠ 0 := by rw [hs]; split_ifs <;> norm_num
    have hst : 0 < s * t := by
      rw [hs]; split_ifs with h
      · linarith
      · linarith [lt_of_le_of_ne (not_lt.1 h) ht]
    have hsgst : 0 < sg (ε a) s * sg (ε a) t := by cases ε a <;> simpa [sg] using hst
    rw [C.label_out_eq_of_pos Lc _ hst _ (C.collar_notMem hs0 _) _,
      C'.label_out_eq_of_pos Lc' _ hsgst _ (C'.collar_notMem (hsg _ _ hs0) _) _]
    have habs : ∀ u : I, |AffineMap.lineMap 0 s (u : ℝ)| ≤ 1 := fun u => by
      rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero, abs_mul,
        show |s| = 1 by rw [hs]; split_ifs <;> norm_num, mul_one, abs_of_nonneg u.2.1]
      exact u.2.2
    choose f hf hf' using fun u : I => hband a _ (habs u)
    have hfc : Continuous f := hi.continuous_iff.2 (((C.fibrePath ⟨i a, a.2⟩ 0 s).continuous).congr
      fun u => (hf u).symm)
    have hf0 : f 0 = a := hi.injective ((hf 0).trans (by simp [C.collar_zero]))
    let η : Path (a : A) (f 1) := ⟨⟨f, hfc⟩, hf0, rfl⟩
    have hg : g ⟨i a, a.2⟩ = ⟨i' (b a), hbS a⟩ := Subtype.ext (hgb a)
    have hη' : ∀ u, i' (b (η u)) =
        C'.collar (⟨i' (b a), hbS a⟩, AffineMap.lineMap 0 (sg (ε a) s) (u : ℝ)) := fun u => by
      rw [← hg]
      refine (hf' u).trans (congrArg (fun r => C'.collar (_, r)) ?_)
      simp only [AffineMap.lineMap_apply_ring', sg]
      split_ifs <;> ring
    have hc : i (f 1) = C.collar (⟨i a, a.2⟩, s) := by
      rw [hf 1]; simp
    have hc' : i' (b (f 1)) = C'.collar (⟨i' (b a), hbS a⟩, sg (ε a) s) := by
      rw [show f 1 = η 1 from rfl, hη' 1]; simp
    have h := hlabc (f 1) (hc ▸ C.collar_notMem hs0 _) (hc' ▸ C'.collar_notMem (hsg _ _ hs0) _)
      (p.trans (qmk (η.map i.continuous)))
    rw [Θ.map_trans, show qmk (η.map i.continuous) = (qmk η).map i from rfl, Θ.map_boundary] at h
    have e := label_congr Lc hc.symm (hc ▸ C.collar_notMem hs0 _) (C.collar_notMem hs0 _) p
      (η.map i.continuous) ((C.fibrePath ⟨i a, a.2⟩ 0 s).cast
        (C.collar_zero ⟨i a, a.2⟩).symm rfl)
      fun u => hf u
    have e' := label_congr Lc' hc'.symm (hc' ▸ C'.collar_notMem (hsg _ _ hs0) _)
      (C'.collar_notMem (hsg _ _ hs0) _) (Θ.toEquiv a₀ a p) ((η.map b.continuous).map i'.continuous)
      ((C'.fibrePath ⟨i' (b a), hbS a⟩ 0 (sg (ε a) s)).cast
        (C'.collar_zero ⟨i' (b a), hbS a⟩).symm rfl) hη'
    rw [out_eq, out_eq, ← e, ← e']
    exact h
  -- carried along the surface
  have hcarry : ∀ (x : C.surface) (q : Quotient (i a₀) (x : M)) (a : {a // i a ∈ C.surface})
      (α : Path x ⟨i a, a.2⟩) (y : C'.surface) (q' : Quotient (i' (b a₀)) (y : M')),
      s((Ls.toFun x x.2 q).1, (Ls.toFun x x.2 q).2) =
          s((Ls'.toFun y y.2 q').1, (Ls'.toFun y y.2 q').2) →
        ∀ t (ht : t ≠ 0), Lc.toFun _ (C.collar_notMem ht _) (q.trans (C.out x t)) =
          Lc'.toFun _ (C'.collar_notMem (hsg (ε a) t ht) _) (q'.trans (C'.out y (sg (ε a) t))) := by
    intro x q a α y q' he t ht
    set qa : Quotient (i a₀) (i a) := q.trans (qmk (α.map continuous_subtype_val))
    obtain ⟨η, hη, hqa⟩ := hfibre' y y.2 q' _ (hbS a) (Θ.toEquiv a₀ a qa) (by
      rw [← hlab a a.2 (hbS a), Ls.map_path _ _ x.2 a.2 q _ fun u => (α u).2]
      exact he)
    let η₀ : Path y ⟨i' (b a), hbS a⟩ := ⟨⟨fun u => ⟨η u, hη u⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    rw [← C.label_out_eq Lc α (mul_self_pos.2 ht) q _ (C.collar_notMem ht _),
      ← C'.label_out_eq Lc' η₀ (mul_self_pos.2 (hsg (ε a) t ht)) q' _
        (C'.collar_notMem (hsg (ε a) t ht) _)]
    exact (hrim a qa t ht).trans (by rw [hqa]; rfl)
  -- joined rim points have one sign
  have hwell : ∀ a c : {a // i a ∈ C.surface},
      Joined (⟨i a, a.2⟩ : C.surface) ⟨i c, c.2⟩ → ε a = ε c := by
    intro a c hac
    let q : Quotient (i a₀) (i a) := qmk (PathConnectedSpace.somePath _ _)
    have he := hlab a a.2 (hbS a) q
    have h1 := (hcarry ⟨i a, a.2⟩ q a (Path.refl _) ⟨i' (b a), hbS a⟩ _ he 1 one_ne_zero).symm.trans
      (hcarry ⟨i a, a.2⟩ q c hac.somePath ⟨i' (b a), hbS a⟩ _ he 1 one_ne_zero)
    by_contra hne
    have hlt : sg (ε a) 1 * sg (ε c) 1 < 0 := by
      clear h1 he
      revert hne
      cases ε a <;> cases ε c <;> simp [sg]
    exact C'.label_out_ne hsides' hne' _ hlt _ _ _ h1
  choose k hk using hmeet
  have := C.locallyPathConnectedSpace_surface
  refine ⟨fun x => ε (k x), IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_, fun a => ?_⟩
  · filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
    exact hwell _ _ (((hk y).symm.trans (Joined.symm hy)).trans (hk x))
  · exact hwell _ _ (hk _).symm

end Canon.TwoSidedCut

namespace Canon.SurfaceBand

/-- The line as the open heights of a band. -/
private def height (t : ℝ) : Icc (-2 : ℝ) 2 :=
  ⟨4 / Real.pi * Real.arctan t, by
    have hπ := Real.pi_pos
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; linarith⟩

private theorem height_turn (e : Bool) (t : ℝ) :
    height (if e then t else -t) = turn e (height t) := by
  cases e <;> refine Subtype.ext ?_ <;> simp [height, turn, Real.arctan_neg]

private theorem isEmbedding_height : IsEmbedding height := by
  refine IsEmbedding.of_comp (by unfold height; fun_prop) continuous_subtype_val ?_
  exact (Real.arctan_strictMono.const_mul (by positivity)).isEmbedding_of_ordConnected
    (isPreconnected_range (by fun_prop)).ordConnected

variable {M : Type*} [TopologicalSpace M] {A₀ S : Set M}

/-- A band of a compact set, its inside as a collar. -/
def twoSidedCut (u : SurfaceBand A₀ S) (hS : IsCompact S) : TwoSidedCut M where
  surface := S
  collar z := u.band (z.1, height z.2)
  isCompact := hS
  isOpenEmbedding := by
    refine ⟨u.isClosedEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap isEmbedding_height), ?_⟩
    convert u.isOpen_inside using 1
    have hπ := Real.pi_pos
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show |4 / Real.pi * Real.arctan z.2| < 2
      rw [abs_lt, div_mul_eq_mul_div, lt_div_iff₀ hπ, div_lt_iff₀ hπ]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan z.2, Real.arctan_lt_pi_div_two z.2]
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |(t : ℝ)| < 2 from ht)
      refine ⟨(x, Real.tan (Real.pi / 4 * t)), congrArg u.band (Prod.ext rfl (Subtype.ext ?_))⟩
      show 4 / Real.pi * Real.arctan (Real.tan (Real.pi / 4 * t)) = t
      rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
      field_simp
  collar_zero x := by
    refine (congrArg (fun r => u.band (x, r)) (Subtype.ext ?_)).trans (u.band_zero x)
    simp [height]

/-- A nonzero height of the collar is a height of the band of the same sign. -/
theorem exists_twoSidedCut_collar (u : SurfaceBand A₀ S) (hS : IsCompact S) (x : S) {r : ℝ}
    (hr : r ≠ 0) : ∃ t : Icc (-2 : ℝ) 2,
      (u.twoSidedCut hS).collar (x, r) = u.band (x, t) ∧ 0 < r * (t : ℝ) := by
  refine ⟨height r, rfl, ?_⟩
  show 0 < r * (4 / Real.pi * Real.arctan r)
  have hπ : 0 < 4 / Real.pi := by positivity
  rcases hr.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (mul_neg_of_pos_of_neg hπ
      (Real.arctan_zero ▸ Real.arctan_strictMono h))
  · exact mul_pos h (mul_pos hπ (Real.arctan_zero ▸ Real.arctan_strictMono h))

/-- A height inside the band is a height of the collar, of the same sign unless zero. -/
theorem exists_collar_eq_band (u : SurfaceBand A₀ S) (hS : IsCompact S) (x : S)
    {t : Icc (-2 : ℝ) 2} (ht : |(t : ℝ)| < 2) :
    ∃ r : ℝ, (u.twoSidedCut hS).collar (x, r) = u.band (x, t) ∧
      ((t : ℝ) ≠ 0 → 0 < r * (t : ℝ)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hπ := Real.pi_pos
  have hlo : -(Real.pi / 2) < Real.pi / 4 * t := by nlinarith
  have hhi : Real.pi / 4 * (t : ℝ) < Real.pi / 2 := by nlinarith
  have hh : height (Real.tan (Real.pi / 4 * t)) = t := Subtype.ext (by
    show 4 / Real.pi * Real.arctan (Real.tan (Real.pi / 4 * t)) = t
    rw [Real.arctan_tan hlo hhi]
    field_simp)
  refine ⟨Real.tan (Real.pi / 4 * t), congrArg (fun z => u.band (x, z)) hh, fun h0 => ?_⟩
  rcases h0.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt (by nlinarith) hlo) h
  · exact mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hhi) h

private theorem mul_mem (s : I) (t : Icc (-2 : ℝ) 2) : (s : ℝ) * t ∈ Icc (-2 : ℝ) 2 :=
  (convex_Icc (-2 : ℝ) 2).smul_mem_of_zero_mem (by norm_num) t.2 s.2

/-- The path from a point of the set out along its fibre in the band. -/
def outPath (u : SurfaceBand A₀ S) (z : S × Icc (-2 : ℝ) 2) : Path (z.1 : M) (u.band z) where
  toFun s := u.band (z.1, ⟨(s : ℝ) * z.2, mul_mem s z.2⟩)
  continuous_toFun := u.isClosedEmbedding.continuous.comp
    (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
  source' := Eq.trans (congrArg (fun t => u.band (z.1, t))
    (Subtype.ext (by simp))) (u.band_zero z.1)
  target' := congrArg u.band (Prod.ext rfl (Subtype.ext (one_mul _)))

/-- Along a path in the set a nonzero height keeps the vertex. -/
theorem label_outPath (u : SurfaceBand A₀ S) {x₀ : M} {V : Type*}
    {act : FundamentalGroup M x₀ → V → V} (Lc : Labelling act Sᶜ) {x y : S} (α : Path x y)
    (t : Icc (-2 : ℝ) 2) (ht : (t : ℝ) ≠ 0) (q : Quotient x₀ (x : M)) :
    Lc.toFun (u.band (y, t)) (fun h => ht ((u.band_mem_iff_mem _).1 h))
        ((q.trans (qmk (α.map continuous_subtype_val))).trans (qmk (u.outPath (y, t)))) =
      Lc.toFun (u.band (x, t)) (fun h => ht ((u.band_mem_iff_mem _).1 h))
        (q.trans (qmk (u.outPath (x, t)))) := by
  let j : C(S, M) := ⟨fun z => u.band (z, t),
    u.isClosedEmbedding.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let F : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) j :=
    { toFun := fun p => u.band (p.2, ⟨(p.1 : ℝ) * t, mul_mem p.1 t⟩)
      continuous_toFun := u.isClosedEmbedding.continuous.comp
        (continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop) _))
      map_zero_left := fun z => Eq.trans (congrArg (fun r => u.band (z, r))
        (Subtype.ext (by simp))) (u.band_zero z)
      map_one_left := fun z => congrArg u.band (Prod.ext rfl (Subtype.ext (one_mul _))) }
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F α)
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  have hF : ∀ z, qmk (F.evalAt z) = qmk (u.outPath (z, t)) := fun z => congrArg qmk (Path.ext rfl)
  rw [hF, hF] at h
  rw [Path.Homotopic.Quotient.trans_assoc]
  erw [h]
  rw [← Path.Homotopic.Quotient.trans_assoc]
  exact Lc.map_path _ _ _ _ _ _ fun s hs => ht ((u.band_mem_iff_mem _).1 hs)

/-- The two sides of a point carry the two ends of its edge. -/
theorem sym2_label_outPath [LocallyPathConnectedSpace M] (u : SurfaceBand A₀ S) (hS : IsCompact S)
    {x₀ : M} {V : Type*} {actV : FundamentalGroup M x₀ → V → V}
    {actE : FundamentalGroup M x₀ → V × V → V × V} {Lc : Labelling actV Sᶜ}
    {Ls : Labelling actE S} (hsides : Lc.HasSides Ls)
    (hne : ∀ x hx q, (Ls.toFun x hx q).1 ≠ (Ls.toFun x hx q).2) (x : S)
    (q : Quotient x₀ (x : M)) :
    s(Lc.toFun (u.band (x, ⟨1, by norm_num⟩))
        (fun h => one_ne_zero ((u.band_mem_iff_mem _).1 h))
        (q.trans (qmk (u.outPath (x, ⟨1, by norm_num⟩)))),
      Lc.toFun (u.band (x, ⟨-1, by norm_num⟩))
        (fun h => neg_ne_zero.2 one_ne_zero ((u.band_mem_iff_mem _).1 h))
        (q.trans (qmk (u.outPath (x, ⟨-1, by norm_num⟩))))) =
      s((Ls.toFun x x.2 q).1, (Ls.toFun x x.2 q).2) := by
  -- in the fibre all paths out are homotopic
  have key : ∀ (r : ℝ) (t : Icc (-2 : ℝ) 2) (ht : (t : ℝ) ≠ 0),
      height r = t → ∀ hr : (u.twoSidedCut hS).collar (x, r) ∈ Sᶜ,
      Lc.toFun _ hr (q.trans ((u.twoSidedCut hS).out x r)) =
        Lc.toFun (u.band (x, t)) (fun h => ht ((u.band_mem_iff_mem _).1 h))
          (q.trans (qmk (u.outPath (x, t)))) := by
    rintro r _ ht rfl hr
    let o : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩
    let Γ : Path o (height r) :=
      { toFun := fun s => ⟨(s : ℝ) * height r, mul_mem s _⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (zero_mul _)
        target' := Subtype.ext (one_mul _) }
    let Γ' : Path o (height r) := ((Path.segment 0 r).map isEmbedding_height.continuous).cast
      (Subtype.ext (by simp [o, height])) rfl
    have : ContractibleSpace (Icc (-2 : ℝ) 2) :=
      (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by norm_num))
    let j : C(Icc (-2 : ℝ) 2, M) := ⟨fun s => u.band (x, s),
      u.isClosedEmbedding.continuous.comp (continuous_const.prodMk continuous_id)⟩
    refine congrArg (fun η => Lc.toFun _ hr (q.trans η)) ?_
    have hj := ((SimplyConnectedSpace.paths_homotopic Γ' Γ).map j).pathCast
      (u.band_zero x).symm rfl
    exact (congrArg qmk (Path.ext rfl)).trans ((Path.Homotopic.Quotient.eq.2 hj).trans
      (congrArg qmk (Path.ext rfl)))
  have h1 : height 1 = ⟨1, by norm_num⟩ := by
    refine Subtype.ext ?_
    simp [height]
  have h2 : height (-1) = ⟨-1, by norm_num⟩ := by
    refine Subtype.ext ?_
    simp [height, Real.arctan_neg]
  have h := (u.twoSidedCut hS).sym2_label_out hsides hne x (a := 1) (c := -1) (by norm_num) q
    ((u.twoSidedCut hS).collar_notMem one_ne_zero x)
    ((u.twoSidedCut hS).collar_notMem (neg_ne_zero.2 one_ne_zero) x)
  exact (congrArg₂ (fun v w => s(v, w)) (key 1 _ one_ne_zero h1 _).symm
    (key (-1) _ (neg_ne_zero.2 one_ne_zero) h2 _).symm).trans h

variable {A A' M' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace M']
  {A₀' S' : Set M'} {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')} {V : Type*}

/-- Signs with which the boundary map turns one band into the other on the rim are those of a
locally constant choice on the surface. -/
theorem exists_sideSigns [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [LocallyPathConnectedSpace M'] (u : SurfaceBand A₀ S) (u' : SurfaceBand A₀' S')
    (hS : IsCompact S) (hS' : IsCompact S') (hi : IsEmbedding i) (Θ : BoundaryPathIso i i' b)
    {a₀ : A} {actV : FundamentalGroup M (i a₀) → V → V}
    {actE : FundamentalGroup M (i a₀) → V × V → V × V}
    {actV' : FundamentalGroup M' (i' (b a₀)) → V → V}
    {actE' : FundamentalGroup M' (i' (b a₀)) → V × V → V × V}
    (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S)
    (Lc' : Labelling actV' S'ᶜ) (Ls' : Labelling actE' S')
    (hlabc : ∀ a (ha : i a ∈ Sᶜ) (ha' : i' (b a) ∈ S'ᶜ) p,
      Lc.toFun (i a) ha p = Lc'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p))
    (hlab : ∀ a (ha : i a ∈ S) (ha' : i' (b a) ∈ S') p,
      s((Ls.toFun (i a) ha p).1, (Ls.toFun (i a) ha p).2) =
        s((Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ S') q y (hy : y ∈ S') q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S') ∧ q' = q.trans (qmk η))
    (hsides' : Lc'.HasSides Ls') (hne' : ∀ x hx q, (Ls'.toFun x hx q).1 ≠ (Ls'.toFun x hx q).2)
    (g : S → S') (ε : {a // i a ∈ S} → Bool)
    (hband : ∀ (a : {a // i a ∈ S}) (t : Icc (-2 : ℝ) 2), ∃ c,
      i c = u.band (⟨i a, a.2⟩, t) ∧ i' (b c) = u'.band (g ⟨i a, a.2⟩, turn (ε a) t))
    (hmeet : ∀ x : S, ∃ a : {a // i a ∈ S}, Joined x ⟨i a, a.2⟩) :
    ∃ e : S → Bool, IsLocallyConstant e ∧ ∀ a, e ⟨i a.1, a.2⟩ = ε a := by
  exact TwoSidedCut.exists_sideSigns (u.twoSidedCut hS) (u'.twoSidedCut hS') hi
    Θ Lc Ls Lc' Ls' hlabc hlab hfibre' hsides' hne' g ε (fun a t _ => by
      obtain ⟨c, h, h'⟩ := hband a (height t)
      exact ⟨c, h, h'.trans (congrArg (fun r => u'.band (_, r)) (height_turn (ε a) t).symm)⟩) hmeet

end Canon.SurfaceBand

end
