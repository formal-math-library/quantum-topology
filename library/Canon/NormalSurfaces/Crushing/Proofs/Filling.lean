/-
Fillings with the same core are homeomorphic.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Cone
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Uniqueness of fillings

A bijection between the cores of two fillings which carries strips to strips and the horizontal
part to the horizontal part extends over the end discs, then over the handles and, the rims being
the components of the part of the body on regions, over the regions.

## Main results

* `NormalSurfaces.nonempty_homeomorph_of_fillings`.
-/

open Set Metric Topology

namespace NormalSurfaces

/-- The sphere of a disc is connected. -/
theorem isConnected_inter_of_isBallPair {X : Type*} [TopologicalSpace X] {A T : Set X}
    (h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) A T) : IsConnected (A ∩ T) := by
  obtain ⟨a, ha⟩ := h
  have hs : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1 hs
  have hr : A ∩ T = range fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (a.symm ⟨p, sphere_subset_closedBall p.2⟩ : X) := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      exact ⟨⟨a ⟨x, hx⟩, mem_sphere_zero_iff_norm.2 ((ha ⟨x, hx⟩).1 hxT)⟩, by simp⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(a.symm _).2, (ha _).2 (by
        rw [a.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 p.2)⟩
  rw [hr]
  exact isConnected_range (by fun_prop)

/-- A preconnected set in two disjoint closed sets lies in one of them. -/
theorem subset_or_subset_of_isClosed {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hC : IsPreconnected C) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hsub : C ⊆ A ∪ B) : C ⊆ A ∨ C ⊆ B :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hA hB hsub
    (by rw [hAB.inter_eq, inter_empty])

/-- A connected set covered by finitely many disjoint closed sets lies in one. -/
theorem exists_subset_of_isClosed {X : Type*} [TopologicalSpace X] {κ : Type*} [Finite κ]
    {C : Set X} (hC : IsConnected C) {A : κ → Set X} (hA : ∀ k, IsClosed (A k))
    (hd : Pairwise fun k l => Disjoint (A k) (A l)) (hsub : C ⊆ ⋃ k, A k) :
    ∃ k, C ⊆ A k := by
  classical
  obtain ⟨z, hz⟩ := hC.nonempty
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hz)
  refine ⟨k, (subset_or_subset_of_isClosed hC.isPreconnected (hA k)
    (isClosed_iUnion_of_finite fun l : {l // l ≠ k} => hA l)
    (disjoint_iUnion_right.2 fun l => hd l.2.symm) fun y hy => ?_).resolve_right fun h => ?_⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hy)
    by_cases h : l = k
    · exact .inl (h ▸ hl)
    · exact .inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (h hz)
    exact disjoint_left.1 (hd l.2) hl hk

/-- The bottom of a cone on a set homeomorphic to the two-sphere makes it a ball. -/
theorem isBallPair_of_isConeOn {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A R : Set Y}
    (h : IsConeOn A R) (e : R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : BallCut.IsBallPair
        (EuclideanSpace ℝ (Fin 3)) A R := by
  obtain ⟨Q, hQ, hA, h0, htop, hinj⟩ := h
  have hR : (range fun a => Q (a, 0)) = R := by
    simp only [h0]
    exact Subtype.range_coe
  have h1 := isBallPair_of_cone e Q hQ htop hinj
  rwa [hR, hA] at h1

namespace Filling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type*} (F : Filling X ι κ)

/-- The core is closed. -/
theorem isClosed_core : IsClosed F.core := F.isCompact_core.isClosed

/-- The body is closed. -/
theorem isClosed_body [Finite ι] : IsClosed F.body :=
  F.isClosed_core.union (isClosed_iUnion_of_finite fun i => (F.handle_ball i).isClosed)

omit [T2Space X] in
/-- The circle of an end disc is connected. -/
theorem isConnected_circle (i : ι) (b : Bool) : IsConnected (F.circle i b) :=
  isConnected_inter_of_isBallPair (F.endDisc_disc i b)

/-- The circle of an end disc is closed. -/
theorem isClosed_circle (i : ι) (b : Bool) : IsClosed (F.circle i b) := by
  rw [← F.endDisc_inter_core]
  exact (F.endDisc_disc i b).isClosed.inter F.isClosed_core

omit [T2Space X] in
/-- All end discs are disjoint. -/
theorem disjoint_endDiscs :
    Pairwise fun p q : ι × Bool => Disjoint (F.endDisc p.1 p.2) (F.endDisc q.1 q.2) := by
  intro p q hpq
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  rcases eq_or_ne i j with rfl | hij
  · cases b <;> cases c
    exacts [absurd rfl hpq, F.disjoint_endDisc i, (F.disjoint_endDisc i).symm, absurd rfl hpq]
  · exact (F.disjoint_handle hij).mono (F.endDisc_subset i b) (F.endDisc_subset j c)

omit [T2Space X] in
/-- A handle meets the core with all end discs in its sphere. -/
theorem handle_inter_discs {ξ : Type*} (u : ξ ≃ ι × Bool) (i : ι) :
    F.handle i ∩ (F.core ∪ ⋃ p, F.endDisc (u p).1 (u p).2) =
      F.handle i ∩ (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true) := by
  rw [u.surjective.iUnion_comp fun q => F.endDisc q.1 q.2]
  ext z
  constructor
  · rintro ⟨hz, hc' | hd⟩
    · exact ⟨hz, .inl (.inl ((F.handle_inter_core i).subset ⟨hz, hc'⟩))⟩
    · obtain ⟨⟨j, c⟩, hp⟩ := mem_iUnion.1 hd
      obtain rfl : j = i := by_contra fun hne =>
        disjoint_left.1 (F.disjoint_handle hne) (F.endDisc_subset j c hp) hz
      cases c
      exacts [⟨hz, .inl (.inr hp)⟩, ⟨hz, .inr hp⟩]
  · rintro ⟨hz, (hs' | hd) | hd⟩
    · exact ⟨hz, .inl (F.strip_subset_core i hs')⟩
    · exact ⟨hz, .inr (mem_iUnion.2 ⟨(i, false), hd⟩)⟩
    · exact ⟨hz, .inr (mem_iUnion.2 ⟨(i, true), hd⟩)⟩

omit [T2Space X] in
/-- The sphere of a handle lies on it. -/
theorem handle_inter_sphere (i : ι) :
    F.handle i ∩ (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true) =
      F.strip i ∪ F.endDisc i false ∪ F.endDisc i true :=
  inter_eq_right.2 (union_subset (union_subset (F.strip_subset_handle i)
    (F.endDisc_subset i false)) (F.endDisc_subset i true))

omit [T2Space X] in
/-- The core, the end discs and the handles make the body. -/
theorem core_union_discs_union_handles {ξ ξ' : Type*} (u : ξ ≃ ι × Bool) (w : ξ' ≃ ι) :
    (F.core ∪ ⋃ p, F.endDisc (u p).1 (u p).2) ∪ ⋃ i, F.handle (w i) = F.body := by
  rw [u.surjective.iUnion_comp fun q => F.endDisc q.1 q.2, w.surjective.iUnion_comp F.handle,
    union_assoc, body, union_eq_right.2 (iUnion_subset fun p : ι × Bool =>
      (F.endDisc_subset p.1 p.2).trans (subset_iUnion F.handle p.1))]

end Filling

/-- Disjoint parts of a set on which a map is injective have disjoint images. -/
theorem disjoint_image_of_injOn {X Y : Type*} {f : X → Y} {A B C : Set X} (hf : InjOn f C)
    (hA : A ⊆ C) (hB : B ⊆ C) (h : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  rw [disjoint_iff_inter_eq_empty, ← hf.image_inter hA hB, h.inter_eq, image_empty]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {ι ι' κ κ' : Type*} (F : Filling X ι κ) (F' : Filling Y ι' κ') {h : X → Y}

omit [T2Space X] in
/-- The circles of a handle go to those of its image. -/
theorem exists_image_circle (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core) {i : ι}
    {i' : ι'} (hs : h '' F.strip i = F'.strip i') (hh : h '' F.horizontal = F'.horizontal) :
    ∃ π : Equiv.Perm Bool, ∀ b, h '' F.circle i b = F'.circle i' (π b) := by
  have himg : h '' (F.strip i ∩ F.horizontal) = F'.strip i' ∩ F'.horizontal := by
    rw [hb.injOn.image_inter (F.strip_subset_core i)
      (show F.horizontal ⊆ F.core from inter_subset_left), hs, hh]
  rw [F.strip_inter_horizontal, F'.strip_inter_horizontal, image_union] at himg
  have hconn : ∀ b, IsConnected (h '' F.circle i b) := fun b =>
    (F.isConnected_circle i b).image h
      (hc.mono fun z hz => F.strip_subset_core i hz.2)
  have hor : ∀ b, h '' F.circle i b ⊆ F'.circle i' false ∨
      h '' F.circle i b ⊆ F'.circle i' true := fun b =>
    subset_or_subset_of_isClosed (hconn b).isPreconnected (F'.isClosed_circle i' false)
      (F'.isClosed_circle i' true) (F'.disjoint_circle i') (by
        rw [← himg]; cases b
        exacts [subset_union_left, subset_union_right])
  have key : ∀ {A B : Set Y}, A ∪ B = F'.circle i' false ∪ F'.circle i' true →
      A ⊆ F'.circle i' false → B ⊆ F'.circle i' true →
        A = F'.circle i' false ∧ B = F'.circle i' true := by
    intro A B e hA hB
    refine ⟨hA.antisymm fun y hy => ?_, hB.antisymm fun y hy => ?_⟩
    · exact (e.symm.subset (.inl hy)).resolve_right fun h' =>
        disjoint_left.1 (F'.disjoint_circle i') hy (hB h')
    · exact (e.symm.subset (.inr hy)).resolve_left fun h' =>
        disjoint_left.1 (F'.disjoint_circle i') (hA h') hy
  have hne : ∀ b, ¬∀ b', h '' F.circle i b' ⊆ F'.circle i' b := fun b hall => by
    obtain ⟨y, hy⟩ := (F'.isConnected_circle i' !b).nonempty
    have hy' : y ∈ F'.circle i' b := by
      have : y ∈ h '' F.circle i false ∪ h '' F.circle i true := himg.superset (by
        cases b
        exacts [.inr hy, .inl hy])
      exact this.elim (fun h' => hall false h') fun h' => hall true h'
    cases b
    exacts [disjoint_left.1 (F'.disjoint_circle i') hy' hy,
      disjoint_left.1 (F'.disjoint_circle i') hy hy']
  rcases hor false with h0 | h0 <;> rcases hor true with h1 | h1
  · exact absurd (fun b' => by cases b' <;> assumption) (hne false)
  · obtain ⟨e0, e1⟩ := key himg h0 h1
    exact ⟨1, fun b => by cases b; exacts [e0, e1]⟩
  · obtain ⟨e1, e0⟩ := key ((union_comm _ _).trans himg) h1 h0
    exact ⟨Equiv.swap false true, fun b => by cases b; exacts [e0, e1]⟩
  · exact absurd (fun b' => by cases b' <;> assumption) (hne true)

/-- **The bijection extends over the handles.** -/
theorem exists_extend_body [Finite ι] (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core)
    (e : ι ≃ ι') (hs : ∀ i, h '' F.strip i = F'.strip (e i))
    (hh : h '' F.horizontal = F'.horizontal) :
    ∃ g : X → Y, ContinuousOn g F.body ∧ BijOn g F.body F'.body ∧ EqOn g h F.core ∧
      g '' (F.body ∩ ⋃ k, F.region k) = F'.body ∩ ⋃ k, F'.region k := by
  choose π hπ using fun i => exists_image_circle F F' hc hb (hs i) hh
  let e₂ : ι × Bool ≃ ι' × Bool :=
    (Equiv.prodShear e π : ι × Bool ≃ ι' × Bool)
  -- the discs
  obtain ⟨g₁, hg₁c, hg₁b, hg₁h, hg₁d⟩ := exists_extend_cells (E := EuclideanSpace ℝ (Fin 2))
      F.isClosed_core
    (B := fun p : ι × Bool => F.endDisc p.1 p.2) (R := fun p => F.strip p.1)
    (B' := fun p => F'.endDisc (e₂ p).1 (e₂ p).2) (R' := fun p => F'.strip (e₂ p).1)
    (fun p => F.endDisc_disc p.1 p.2) (fun p => F'.endDisc_disc _ _)
    (fun p => F.endDisc_inter_core p.1 p.2) (fun p => F'.endDisc_inter_core _ _)
    (fun p q hpq => by
      show F.endDisc p.1 p.2 ∩ F.endDisc q.1 q.2 ⊆ F.core
      rw [(F.disjoint_endDiscs hpq).inter_eq]; exact empty_subset _)
    (fun p q hpq => by
      show F'.endDisc (e₂ p).1 (e₂ p).2 ∩ F'.endDisc (e₂ q).1 (e₂ q).2 ⊆ F'.core
      rw [(F'.disjoint_endDiscs (e₂.injective.ne hpq)).inter_eq]; exact empty_subset _)
    hc hb (fun p => hπ p.1 p.2)
  have hA₁ : IsClosed (F.core ∪ ⋃ p : ι × Bool, F.endDisc p.1 p.2) :=
    F.isClosed_core.union (isClosed_iUnion_of_finite fun p => (F.endDisc_disc p.1 p.2).isClosed)
  have himg : ∀ i, g₁ '' (F.handle i ∩ (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true)) =
      F'.handle (e i) ∩ (F'.strip (e i) ∪ F'.endDisc (e i) false ∪ F'.endDisc (e i) true) := by
    intro i
    rw [F.handle_inter_sphere, F'.handle_inter_sphere, image_union, image_union,
      (hg₁h.mono (F.strip_subset_core i)).image_eq, hs, hg₁d (i, false), hg₁d (i, true)]
    show F'.strip (e i) ∪ F'.endDisc (e i) (π i false) ∪ F'.endDisc (e i) (π i true) = _
    rcases hf : π i false with _ | _ <;> rcases ht : π i true with _ | _
    · exact absurd ((π i).injective (hf.trans ht.symm)) Bool.false_ne_true
    · rfl
    · exact union_right_comm _ _ _
    · exact absurd ((π i).injective (hf.trans ht.symm)) Bool.false_ne_true
  -- the handles
  obtain ⟨g₂, hg₂c, hg₂b, hg₂1, -⟩ := exists_extend_cells (E := EuclideanSpace ℝ (Fin 3)) hA₁
    (B := F.handle) (R := fun i => F.strip i ∪ F.endDisc i false ∪ F.endDisc i true)
    (B' := fun i => F'.handle (e i))
    (R' := fun i => F'.strip (e i) ∪ F'.endDisc (e i) false ∪ F'.endDisc (e i) true)
    F.handle_ball (fun i => F'.handle_ball _) (fun i => F.handle_inter_discs (Equiv.refl _) i)
    (fun i => F'.handle_inter_discs e₂ (e i))
    (fun i j hij => by
      show F.handle i ∩ F.handle j ⊆ _
      rw [(F.disjoint_handle hij).inter_eq]; exact empty_subset _)
    (fun i j hij => by
      show F'.handle (e i) ∩ F'.handle (e j) ⊆ _
      rw [(F'.disjoint_handle fun h' => hij (e.injective h')).inter_eq]; exact empty_subset _)
    hg₁c hg₁b himg
  have e1 := F.core_union_discs_union_handles (Equiv.refl _) (Equiv.refl ι)
  have e2 := F'.core_union_discs_union_handles e₂ e
  simp only [Equiv.refl_apply] at e1
  rw [e1, e2] at hg₂b
  rw [e1] at hg₂c
  refine ⟨g₂, hg₂c, hg₂b, fun z hz => (hg₂1 (.inl hz)).trans (hg₁h hz), ?_⟩
  rw [F.body_inter_iUnion_region, F'.body_inter_iUnion_region, image_union,
    (show EqOn g₂ h F.horizontal from fun z hz => (hg₂1 (.inl hz.1)).trans (hg₁h hz.1)).image_eq,
    hh, image_iUnion]
  congr 1
  have hd : ∀ p : ι × Bool,
      g₂ '' F.endDisc p.1 p.2 = F'.endDisc (e₂ p).1 (e₂ p).2 := fun p =>
    (hg₂1.mono fun z hz => Or.inr (mem_iUnion.2 ⟨p, hz⟩)).image_eq.trans (hg₁d p)
  simp only [hd]
  exact e₂.surjective.iUnion_comp fun q => F'.endDisc q.1 q.2

/-- **Fillings with the same core are homeomorphic.**  In the first the regions are balls, in the
second it is enough that they are cones on their rims. -/
theorem nonempty_homeomorph_of_fillings [CompactSpace X] [Finite ι] [Finite κ] [Finite κ']
    (hball : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    (hcone : ∀ k, IsConeOn (F'.region k) (F'.rim k))
    (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core) (e : ι ≃ ι')
    (hs : ∀ i, h '' F.strip i = F'.strip (e i)) (hh : h '' F.horizontal = F'.horizontal) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨g, hgc, hgb, -, hgZ⟩ := exists_extend_body F F' hc hb e hs hh
  have : Finite ι' := Finite.of_equiv ι e
  have hsub : ∀ k, F.rim k ⊆ F.body := fun k => inter_subset_right
  have hsub' : ∀ k, F.rim k ⊆ F.body ∩ ⋃ k, F.region k := fun k z hz =>
    ⟨hz.2, mem_iUnion.2 ⟨k, hz.1⟩⟩
  have hclosed : ∀ k, IsClosed (F.rim k) := fun k =>
    (F.isClosed_region k).inter F.isClosed_body
  have hclosed' : ∀ k, IsClosed (F'.rim k) := fun k =>
    (F'.isClosed_region k).inter F'.isClosed_body
  have hrd : Pairwise fun k l => Disjoint (F.rim k) (F.rim l) :=
    fun k l hkl => (F.disjoint_region hkl).mono inter_subset_left inter_subset_left
  have hrd' : Pairwise fun k l => Disjoint (F'.rim k) (F'.rim l) :=
    fun k l hkl => (F'.disjoint_region hkl).mono inter_subset_left inter_subset_left
  -- rims go into rims
  have hconn : ∀ k, IsConnected (g '' F.rim k) := fun k =>
    (F.isConnected_rim k).image g (hgc.mono (hsub k))
  have hex : ∀ k, ∃ k', g '' F.rim k ⊆ F'.rim k' := fun k =>
    exists_subset_of_isClosed (hconn k) hclosed' hrd' <| by
      refine ((image_mono (hsub' k)).trans hgZ.subset).trans ?_
      rintro y ⟨hy, hy'⟩
      obtain ⟨k', hk'⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨k', hk', hy⟩
  choose σ hσ using hex
  -- every rim of the second filling is covered by the images
  have hcov : ∀ k', F'.rim k' ⊆ ⋃ k, g '' F.rim k := fun k' y hy => by
    obtain ⟨z, ⟨hzb, hzr⟩, rfl⟩ := hgZ.superset ⟨hy.2, mem_iUnion.2 ⟨k', hy.1⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzr
    exact mem_iUnion.2 ⟨k, z, ⟨hk, hzb⟩, rfl⟩
  have himgc : ∀ k, IsClosed (g '' F.rim k) := fun k =>
    ((hclosed k).isCompact.image_of_continuousOn (hgc.mono (hsub k))).isClosed
  have himgd : Pairwise fun k l => Disjoint (g '' F.rim k) (g '' F.rim l) := fun k l hkl =>
    disjoint_image_of_injOn hgb.injOn (hsub k) (hsub l) (hrd hkl)
  have heq : ∀ k, g '' F.rim k = F'.rim (σ k) := fun k => by
    obtain ⟨l, hl⟩ := exists_subset_of_isClosed (F'.isConnected_rim (σ k)) himgc himgd (hcov _)
    obtain ⟨z, hz⟩ := (F.isConnected_rim k).nonempty
    have hy := hσ k (mem_image_of_mem g hz)
    obtain rfl : l = k := by_contra fun hne =>
      disjoint_left.1 (himgd hne) (hl hy) (mem_image_of_mem g hz)
    exact (hσ l).antisymm hl
  have hσi : Function.Injective σ := fun k l hkl => by
    by_contra hne
    obtain ⟨z, hz⟩ := (F.isConnected_rim k).nonempty
    have hy : g z ∈ g '' F.rim l := (heq l).symm ▸ hkl ▸ hσ k (mem_image_of_mem g hz)
    exact disjoint_left.1 (himgd hne) (mem_image_of_mem g hz) hy
  have hσs : Function.Surjective σ := fun k' => by
    obtain ⟨y, hy⟩ := (F'.isConnected_rim k').nonempty
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov k' hy)
    exact ⟨k, by_contra fun hne => disjoint_left.1 (hrd' hne) ((heq k).subset hk) hy⟩
  -- the second regions are balls
  have hball' : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F'.region (σ k)) (F'.rim (σ k))
      := by
    intro k
    obtain ⟨a, ha⟩ := hball k
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun p => (a.symm ⟨p,
        sphere_subset_closedBall p.2⟩ : X)
    have hu : ∀ p, u p ∈ F.rim k := fun p => (ha _).2 (by
      rw [a.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 p.2)
    have hui : Function.Injective u := fun p q hpq =>
      Subtype.ext (congrArg Subtype.val (a.symm.injective (Subtype.ext hpq)) :)
    let w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → F'.rim (σ k) := fun p =>
      ⟨g (u p), hσ k (mem_image_of_mem g (hu p))⟩
    have hwc : Continuous w := ((hgc.mono (hsub k)).comp_continuous (by fun_prop) hu).subtype_mk _
    have hwb : Function.Bijective w := by
      refine ⟨fun p q hpq => hui (hgb.injOn (hu p).2 (hu q).2 (congrArg Subtype.val hpq)),
        fun y => ?_⟩
      obtain ⟨z, hz, hzy⟩ := (heq k).superset y.2
      refine ⟨⟨a ⟨z, hz.1⟩, mem_sphere_zero_iff_norm.2 ((ha ⟨z, hz.1⟩).1 hz)⟩, Subtype.ext ?_⟩
      simp [w, u, hzy]
    exact isBallPair_of_isConeOn (hcone _)
      (hwc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w hwb)).symm
  obtain ⟨φ, -, -⟩ := exists_homeomorph_of_cells (E := EuclideanSpace ℝ (Fin 3)) F.isClosed_body
    (B := F.region) (R := F.rim) (B' := fun k => F'.region (σ k))
    (R' := fun k => F'.rim (σ k)) hball hball'
    (fun k => (inter_eq_right.2 inter_subset_left).symm)
    (fun k => (inter_eq_right.2 inter_subset_left).symm)
    (fun k l hkl => by
      show F.region k ∩ F.region l ⊆ _
      rw [(F.disjoint_region hkl).inter_eq]; exact empty_subset _)
    (fun k l hkl => by
      show F'.region (σ k) ∩ F'.region (σ l) ⊆ _
      rw [(F'.disjoint_region fun h' => hkl (hσi h')).inter_eq]; exact empty_subset _)
    F.cover (by rw [hσs.iUnion_comp fun k => F'.region k]; exact F'.cover) hgc hgb
    (fun k => by
      rw [show F.region k ∩ F.rim k = F.rim k from inter_eq_right.2 inter_subset_left,
        show F'.region (σ k) ∩ F'.rim (σ k) = F'.rim (σ k) from inter_eq_right.2 inter_subset_left]
      exact heq k)
  exact ⟨φ⟩

end NormalSurfaces
