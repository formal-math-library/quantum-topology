/-
The product structure of a handle.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.Topology.ConvexCuts
import Canon.NormalSurfaces.Crushing.Proofs.FibredBalls

/-!
# The product structure of a handle

When the strip of a handle is a bundle of intervals from one circle of the handle to the other, the
handle is a product of its end disc with the interval, read from either end and extending the
bundle.

## Main results

* `NormalSurfaces.isBallPair_prod_unitInterval`: a disc times an interval is a ball.
* `NormalSurfaces.Filling.exists_handleProduct`: the product.
-/

open Set Metric Topology Function
open scoped unitInterval

namespace NormalSurfaces

/-- A disc times the interval is a ball; its sphere is the circle times the interval with the two
ends. -/
theorem isBallPair_prod_unitInterval {X : Type*} [TopologicalSpace X] {D C : Set X}
    (h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) D C) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (D ×ˢ (univ : Set I)) (C ×ˢ univ ∪ univ ×ˢ {0, 1})
        := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := EuclideanSpace ℝ (Fin 2) × ℝ) (F := EuclideanSpace ℝ (Fin 3))
    (by simp) ((convex_closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1).prod (convex_Icc (0 : ℝ) 1))
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact (Nonempty.mono ball_subset_interior_closedBall ⟨0, mem_ball_self one_pos⟩).prod
        (nonempty_Ioo.2 one_pos))
    (convex_closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) (isCompact_closedBall _ _)
    (Nonempty.mono ball_subset_interior_closedBall ⟨0, mem_ball_self one_pos⟩)
  let j : ↥(D ×ˢ (univ : Set I)) ≃ₜ ↥(closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (0 : ℝ)
      1) :=
    { toFun := fun p => ⟨(a ⟨p.1.1, p.2.1⟩, p.1.2), (a _).2, p.1.2.2⟩
      invFun := fun p => ⟨(a.symm ⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), (a.symm _).2, trivial⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨j.trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← mem_sphere_zero_iff_norm, ← frontier_closedBall _ one_ne_zero,
    ← he, frontier_prod_eq, closure_closedBall, closure_Icc, frontier_Icc zero_le_one,
    frontier_closedBall _ one_ne_zero]
  have hj : ((j p : (EuclideanSpace ℝ (Fin 2)) × ℝ))
      = ((a ⟨p.1.1, p.2.1⟩ : (EuclideanSpace ℝ (Fin 2))), (p.1.2 : ℝ)) := rfl
  simp only [hj, mem_union, mem_prod, mem_univ, true_and, and_true, mem_insert_iff,
    mem_singleton_iff, mem_sphere_zero_iff_norm, ← ha,
    Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one, Subtype.coe_prop]
  exact or_comm

namespace Filling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type*} (F : Filling X ι κ)

omit [T2Space X] in
/-- A map of the sphere of the product that is the identity at one end, the map of the discs at
the other and the reading between maps it onto the sphere of the handle. -/
private theorem bijOn_productRim (i : ι) {q : X × I → X} (hq0 : ∀ x ∈ F.horizontal, q (x, 0) = x)
    (hqeq : ∀ x ∈ F.horizontal, ∀ y ∈ F.horizontal, ∀ s t, q (x, s) = q (y, t) →
      (y = x ∧ t = s) ∨ (y = q (x, 1) ∧ t = σ s))
    (hstrip : F.strip i = q '' (F.circle i false ×ˢ univ))
    (hb1 : MapsTo (fun x => q (x, 1)) (F.circle i false) (F.circle i true)) {h : X → X}
    (hhb : BijOn h (F.endDisc i false) (F.endDisc i true)) {g : X × I → X}
    (hgq : ∀ x ∈ F.circle i false, ∀ s, g (x, s) = q (x, s)) (hg0 : ∀ x, g (x, 0) = x)
    (hg1 : ∀ x, g (x, 1) = h x) :
    BijOn g (F.circle i false ×ˢ univ ∪ (F.endDisc i false ×ˢ {0} ∪ F.endDisc i false ×ˢ {1}))
      (F.handle i ∩ (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true)) := by
  set D := F.endDisc i false
  set D' := F.endDisc i true
  have hcirc : ∀ b, F.circle i b ⊆ F.horizontal := fun b x hx =>
    ⟨F.strip_subset_core i hx.2, F.endDisc_subset_region i b hx.1⟩
  -- a point of the sphere of the product lies on regions only at the ends
  have hgt : ∀ x ∈ F.circle i false, ∀ s, q (x, s) ∈ F.horizontal → s = 0 ∨ s = 1 := by
    intro x hx s hh
    rcases hqeq x (hcirc false hx) _ hh s 0 (hq0 _ hh).symm with ⟨-, e⟩ | ⟨-, e⟩
    · exact .inl e.symm
    · exact .inr (by simpa using (congrArg σ e).symm)
  have hgD : ∀ b, ∀ x ∈ F.circle i false, ∀ s, q (x, s) ∈ F.endDisc i b → s = 0 ∨ s = 1 :=
    fun b x hx s hb => hgt x hx s (hcirc b ((F.endDisc_inter_core i b).subset
      ⟨hb, F.strip_subset_core i (hstrip.superset ⟨(x, s), ⟨hx, trivial⟩, rfl⟩)⟩))
  have hdd : ∀ x, x ∈ D → x ∈ D' → False :=
    fun x h h' => Set.disjoint_left.1 (F.disjoint_endDisc i) h h'
  have hcases : ∀ p ∈ F.circle i false ×ˢ (univ : Set I) ∪ (D ×ˢ {0} ∪ D ×ˢ {1}),
      (p.1 ∈ D ∧ p.2 = 0) ∨ (p.1 ∈ D ∧ p.2 = 1) ∨
        (p.1 ∈ F.circle i false ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) := by
    rintro ⟨x, s⟩ (⟨hx, -⟩ | ⟨hx, e⟩ | ⟨hx, e⟩)
    · by_cases h0 : s = 0
      · exact .inl ⟨hx.1, h0⟩
      by_cases h1 : s = 1
      exacts [.inr (.inl ⟨hx.1, h1⟩), .inr (.inr ⟨hx, h0, h1⟩)]
    exacts [.inl ⟨hx, e⟩, .inr (.inl ⟨hx, e⟩)]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, s⟩ hp
    rcases hcases _ hp with ⟨hx, rfl : s = 0⟩ | ⟨hx, rfl : s = 1⟩ | ⟨hx, -⟩
    · rw [hg0]
      exact ⟨F.endDisc_subset i false hx, .inl (.inr hx)⟩
    · rw [hg1]
      exact ⟨F.endDisc_subset i true (hhb.mapsTo hx), .inr (hhb.mapsTo hx)⟩
    · rw [hgq x hx]
      have := hstrip.superset (mem_image_of_mem q (mk_mem_prod hx (mem_univ s)))
      exact ⟨F.strip_subset_handle i this, .inl (.inl this)⟩
  · rintro ⟨x, s⟩ hp ⟨y, t⟩ hp' e
    rcases hcases _ hp with ⟨hx, rfl : s = 0⟩ | ⟨hx, rfl : s = 1⟩ | ⟨hx, hs⟩ <;>
      rcases hcases _ hp' with ⟨hy, rfl : t = 0⟩ | ⟨hy, rfl : t = 1⟩ | ⟨hy, ht⟩ <;>
      simp -failIfUnchanged only [hg0, hg1] at e
    · rw [e]
    · exact (hdd x hx (e ▸ hhb.mapsTo hy)).elim
    · rw [hgq y hy] at e
      exact ((hgD false y hy t (e ▸ hx)).elim ht.1 ht.2).elim
    · exact (hdd y hy (e ▸ hhb.mapsTo hx)).elim
    · exact Prod.ext (hhb.injOn hx hy e) rfl
    · rw [hgq y hy] at e
      exact ((hgD true y hy t (e ▸ hhb.mapsTo hx)).elim ht.1 ht.2).elim
    · rw [hgq x hx] at e
      exact ((hgD false x hx s (e ▸ hy)).elim hs.1 hs.2).elim
    · rw [hgq x hx] at e
      exact ((hgD true x hx s (e ▸ hhb.mapsTo hy)).elim hs.1 hs.2).elim
    · rw [hgq x hx, hgq y hy] at e
      rcases hqeq x (hcirc false hx) y (hcirc false hy) s t e with ⟨rfl, rfl⟩ | ⟨e₁, -⟩
      · rfl
      · exact (hdd y hy.1 (e₁ ▸ (hb1 hx).1)).elim
  · rintro z ⟨-, (hz | hz) | hz⟩
    · obtain ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩ := hstrip.subset hz
      exact ⟨(x, s), .inl ⟨hx, trivial⟩, hgq x hx s⟩
    · exact ⟨(z, 0), .inr (.inl ⟨hz, rfl⟩), hg0 z⟩
    · obtain ⟨x, hx, rfl⟩ := hhb.surjOn hz
      exact ⟨(x, 1), .inr (.inr ⟨hx, rfl⟩), hg1 x⟩

/-- The product structure of a handle extending a map of its end discs. -/
private theorem exists_product_of_map (i : ι) {q : X × I → X}
    (hq : ContinuousOn q (F.horizontal ×ˢ univ)) (hq0 : ∀ x ∈ F.horizontal, q (x, 0) = x)
    (hqeq : ∀ x ∈ F.horizontal, ∀ y ∈ F.horizontal, ∀ s t, q (x, s) = q (y, t) →
      (y = x ∧ t = s) ∨ (y = q (x, 1) ∧ t = σ s))
    (hstrip : F.strip i = q '' (F.circle i false ×ˢ univ))
    (hb1 : MapsTo (fun x => q (x, 1)) (F.circle i false) (F.circle i true)) {h : X → X}
    (hhc : ContinuousOn h (F.endDisc i false))
    (hhb : BijOn h (F.endDisc i false) (F.endDisc i true))
    (hhe : ∀ ⦃x⦄, x ∈ F.circle i false → h x = q (x, 1)) :
    ∃ A : X × I → X, ContinuousOn A (F.endDisc i false ×ˢ univ) ∧
      BijOn A (F.endDisc i false ×ˢ univ) (F.handle i) ∧
      (∀ x ∈ F.endDisc i false, A (x, 0) = x) ∧ (∀ x ∈ F.endDisc i false, A (x, 1) = h x) ∧
      ∀ x ∈ F.circle i false, ∀ s, A (x, s) = q (x, s) := by
  classical
  set D := F.endDisc i false
  set D' := F.endDisc i true
  have hcirc : ∀ b, F.circle i b ⊆ F.horizontal := fun b x hx =>
    ⟨F.strip_subset_core i hx.2, F.endDisc_subset_region i b hx.1⟩
  have hsub : ∀ b, (F.endDisc i b ∩ F.strip i) ×ˢ (univ : Set I) ⊆ F.horizontal ×ˢ univ :=
    fun b => prod_mono (hcirc b) Subset.rfl
  let g : X × I → X := fun p => if p.2 = 0 then p.1 else if p.2 = 1 then h p.1 else q p
  have hgq : ∀ x ∈ F.circle i false, ∀ s, g (x, s) = q (x, s) := by
    intro x hx s
    show (if s = 0 then x else if s = 1 then h x else q (x, s)) = _
    split_ifs with h0 h1
    · rw [h0, hq0 x (hcirc false hx)]
    · rw [h1, hhe hx]
    · rfl
  have hg0 : ∀ x, g (x, 0) = x := fun x => if_pos rfl
  have hg1 : ∀ x, g (x, 1) = h x := fun x => by simp [g]
  have hprod := isBallPair_prod_unitInterval (F.endDisc_disc i false)
  have hT : D ×ˢ (univ : Set I) ∩ (F.strip i ×ˢ univ ∪ univ ×ˢ {0, 1}) =
      F.circle i false ×ˢ univ ∪ (D ×ˢ {0} ∪ D ×ˢ {1}) := by
    ext ⟨x, s⟩
    simp [circle, D]
    tauto
  have hDc : IsClosed D := (F.endDisc_disc i false).isClosed
  have hCc : IsClosed (F.circle i false) :=
    hDc.inter (F.handle_inter_core i ▸ (F.handle_ball i).isClosed.inter F.isCompact_core.isClosed)
  have hgc : ContinuousOn g (D ×ˢ (univ : Set I) ∩ (F.strip i ×ˢ univ ∪ univ ×ˢ {0, 1})) := by
    rw [hT]
    refine ContinuousOn.union_of_isClosed ((hq.mono (hsub false)).congr fun p hp =>
        hgq p.1 hp.1 p.2) (ContinuousOn.union_of_isClosed
      (continuousOn_fst.congr ?_) ((hhc.comp continuousOn_fst fun p hp => hp.1).congr ?_)
      (hDc.prod isClosed_singleton) (hDc.prod isClosed_singleton)) (hCc.prod isClosed_univ)
      ((hDc.prod isClosed_singleton).union (hDc.prod isClosed_singleton))
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
      exact hg0 x
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 1⟩
      exact hg1 x
  have hgb : BijOn g (D ×ˢ (univ : Set I) ∩ (F.strip i ×ˢ univ ∪ univ ×ˢ {0, 1}))
      (F.handle i ∩ (F.strip i ∪ D ∪ D')) :=
    hT.symm ▸ F.bijOn_productRim i hq0 hqeq hstrip hb1 hhb hgq hg0 hg1
  obtain ⟨A, hAc, hAb, hAe⟩ := exists_extend_ball hprod (F.handle_ball i) hgc hgb
  have hA0 : ∀ x ∈ D, A (x, 0) = x := fun x hx =>
    (hAe (x := (x, (0 : I))) ⟨⟨hx, trivial⟩, .inr ⟨trivial, .inl rfl⟩⟩).trans (hg0 x)
  have hA1 : ∀ x ∈ D, A (x, 1) = h x := fun x hx =>
    (hAe (x := (x, (1 : I))) ⟨⟨hx, trivial⟩, .inr ⟨trivial, .inr rfl⟩⟩).trans (hg1 x)
  have hAq : ∀ x ∈ F.circle i false, ∀ s, A (x, s) = q (x, s) := fun x hx s =>
    (hAe ⟨⟨hx.1, trivial⟩, .inl ⟨hx.2, trivial⟩⟩).trans (hgq x hx s)
  exact ⟨A, hAc, hAb, hA0, hA1, hAq⟩

/-- A continuous bijection of a compact set has a continuous inverse on the image. -/
private theorem exists_inverse {D D' : Set X} (hD : IsCompact D) {h : X → X}
    (hhc : ContinuousOn h D) (hhb : BijOn h D D') :
    ∃ k : X → X, ContinuousOn k D' ∧ (∀ y ∈ D', k y ∈ D ∧ h (k y) = y) ∧ ∀ x ∈ D, k (h x) = x := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  let e : D ≃ₜ D' := (hhc.domRestrict.subtype_mk fun x => hhb.mapsTo x.2).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : D => (⟨h x, hhb.mapsTo x.2⟩ : D'))
      ⟨fun x y e => Subtype.ext (hhb.injOn x.2 y.2 (congrArg Subtype.val e :)),
        fun y => (hhb.surjOn y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩)
  let k : X → X := fun y => if hy : y ∈ D' then e.symm ⟨y, hy⟩ else y
  have hkc : ContinuousOn k D' := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => by simp [k]
  have hkD : ∀ y ∈ D', k y ∈ D ∧ h (k y) = y := fun y hy => by
    simp only [k, dif_pos hy]
    exact ⟨(e.symm ⟨y, hy⟩).2, (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩) :)⟩
  have hkh : ∀ x ∈ D, k (h x) = x := fun x hx =>
    hhb.injOn (hkD _ (hhb.mapsTo hx)).1 hx (hkD _ (hhb.mapsTo hx)).2
  exact ⟨k, hkc, hkD, hkh⟩

/-- The product structure of a handle, read from either end disc. -/
theorem exists_handleProduct (i : ι) {q : X × I → X}
    (hq : ContinuousOn q (F.horizontal ×ˢ univ)) (hq0 : ∀ x ∈ F.horizontal, q (x, 0) = x)
    (hflip : ∀ x ∈ F.horizontal, ∀ s, q (q (x, 1), s) = q (x, σ s))
    (hqeq : ∀ x ∈ F.horizontal, ∀ y ∈ F.horizontal, ∀ s t, q (x, s) = q (y, t) →
      (y = x ∧ t = s) ∨ (y = q (x, 1) ∧ t = σ s))
    (hstrip : F.strip i = q '' (F.circle i false ×ˢ univ))
    (hends : F.circle i true = (fun x => q (x, 1)) '' F.circle i false) :
    ∃ Ψ : Bool → X × I → X, ∀ b,
      ContinuousOn (Ψ b) (F.endDisc i b ×ˢ univ) ∧
      BijOn (Ψ b) (F.endDisc i b ×ˢ univ) (F.handle i) ∧
      (∀ x ∈ F.endDisc i b, Ψ b (x, 0) = x ∧ Ψ b (x, 1) ∈ F.endDisc i (!b) ∧
        ∀ s, Ψ (!b) (Ψ b (x, 1), s) = Ψ b (x, σ s)) ∧
      ∀ x ∈ F.circle i b, ∀ s, Ψ b (x, s) = q (x, s) := by
  set D := F.endDisc i false
  set D' := F.endDisc i true
  have hcirc : ∀ b, F.circle i b ⊆ F.horizontal := fun b x hx =>
    ⟨F.strip_subset_core i hx.2, F.endDisc_subset_region i b hx.1⟩
  -- the map of the end discs
  have hq1 : ContinuousOn (fun x => q (x, 1)) F.horizontal :=
    hq.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, trivial⟩
  have hb1 : BijOn (fun x => q (x, 1)) (D ∩ F.strip i) (D' ∩ F.strip i) :=
    ⟨fun x hx => hends.symm.subset (mem_image_of_mem _ hx), fun x hx y hy e => by
      have h := congrArg (fun z => q (z, (1 : I))) e
      simp only [hflip _ (hcirc false hx), hflip _ (hcirc false hy), unitInterval.symm_one,
        hq0 _ (hcirc false hx), hq0 _ (hcirc false hy)] at h
      exact h, fun y hy => hends.subset hy⟩
  obtain ⟨h, hhc, hhb, hhe⟩ := exists_extend_ball (F.endDisc_disc i false) (F.endDisc_disc i true)
    (hq1.mono (hcirc false)) hb1
  obtain ⟨A, hAc, hAb, hA0, hA1, hAq⟩ :=
    F.exists_product_of_map i hq hq0 hqeq hstrip hb1.mapsTo hhc hhb hhe
  -- the same read from the other disc
  obtain ⟨k, hkc, hkD, hkh⟩ := exists_inverse (F.endDisc_disc i false).isCompact hhc hhb
  refine ⟨fun b => cond b (fun p => A (k p.1, σ p.2)) A, fun b => ?_⟩
  cases b
  · exact ⟨hAc, hAb, fun x hx => ⟨hA0 x hx,
      show A (x, 1) ∈ D' by rw [hA1 x hx]; exact hhb.mapsTo hx, fun s => by
      simp only [Bool.not_false, cond_true, cond_false]
      rw [hA1 x hx, hkh x hx]⟩, hAq⟩
  · refine ⟨hAc.comp ((hkc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (unitInterval.continuous_symm.comp continuous_snd).continuousOn)
      fun p hp => ⟨(hkD _ hp.1).1, trivial⟩,
      ⟨fun p hp => hAb.mapsTo ⟨(hkD _ hp.1).1, trivial⟩, fun p hp p' hp' e => ?_, fun z hz => ?_⟩,
      fun y hy => ?_, fun y hy s => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hAb.injOn ⟨(hkD _ hp.1).1, trivial⟩
        ⟨(hkD _ hp'.1).1, trivial⟩ e)
      exact Prod.ext (by rw [← (hkD _ hp.1).2, ← (hkD _ hp'.1).2, show k p.1 = k p'.1 from e₁])
        (unitInterval.symm_bijective.injective e₂)
    · obtain ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩ := hAb.surjOn hz
      exact ⟨(h x, σ s), ⟨hhb.mapsTo hx, trivial⟩, by simp [hkh x hx]⟩
    · simp only [Bool.not_true, cond_true, cond_false, unitInterval.symm_zero,
        unitInterval.symm_one, hA0 _ (hkD y hy).1, hA1 _ (hkD y hy).1, (hkD y hy).2]
      exact ⟨trivial, (hkD y hy).1, fun s => by simp⟩
    · obtain ⟨x, hx, rfl⟩ := hends.subset hy
      simp only [cond_true, ← hhe hx, hkh x hx.1, hAq x hx]
      rw [hhe hx]
      exact (hflip x (hcirc false hx) s).symm

end Filling

end NormalSurfaces
