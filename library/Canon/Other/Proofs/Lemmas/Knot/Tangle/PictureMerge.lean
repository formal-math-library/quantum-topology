import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureUniqueness

/-!
# A picture of paths joined at their ends

Finitely many paths in space, reversed in pairs, meet only at their starting points. Some of these
are paired by wires, the others are the slots and ends. If a code has a picture on the points of
the paths and of circles beside them, it is, up to a half turn at each crossing, the code of the
runs of edges and wires: its edges join the two ends of the runs, and its free circles are those
beside and the runs that are closed.

## Main results

* `Canon.IsArcNet.exists_isIso`
-/

noncomputable section

open Set Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Paths `arc`, reversed by `f`, that meet only at their starting points, of which those outside
`dbl` are paired by the wire `w`. -/
structure IsArcNet {X : Type*} (f w : X → X) (arc : X → ℝ → E) (dbl : Set E) : Prop where
  edge_edge : ∀ x, f (f x) = x
  arc_edge : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, arc (f x) t = arc x (1 - t)
  continuousOn_arc : ∀ x, ContinuousOn (arc x) (Icc 0 1)
  zero_wire : ∀ x, arc (w x) 0 = arc x 0
  notMem_start : ∀ x y, ∀ t ∈ Ioo (0 : ℝ) 1, arc x t ≠ arc y 0
  notMem_dbl : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, arc x t ∉ dbl
  wire_eq_self : ∀ x, arc x 0 ∈ dbl → w x = x
  eq_start : ∀ x y, arc x 0 = arc y 0 → arc x 0 ∉ dbl → y = x ∨ y = w x
  disjoint : ∀ x y, (arc x '' Ioo 0 1 ∩ arc y '' Ioo 0 1).Nonempty → y = x ∨ y = f x

/-- The points of the run of edges and wires through `x`. -/
def runPoints {X : Type*} (f w : X → X) (arc : X → ℝ → E) (x : X) : Set E :=
  ⋃ y ∈ {y | generatedSetoid f w x y}, arc y '' Icc (0 : ℝ) 1

namespace IsArcNet

variable {X : Type*} {f w : X → X} {arc : X → ℝ → E} {dbl : Set E}
  (h : IsArcNet f w arc dbl)

include h

lemma arc_one (x : X) : arc x 1 = arc (f x) 0 := by
  rw [h.arc_edge x 0 (by simp), sub_zero]

omit h in
lemma mem_runPoints {x y : X} (hxy : generatedSetoid f w x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc y t ∈ runPoints f w arc x :=
  mem_biUnion (show y ∈ {y | generatedSetoid f w x y} from hxy) (mem_image_of_mem _ ht)

/-- Paths through a point without second branch lie in one run. -/
lemma rel_of_meet {x y : X} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : arc x s = arc y t) (hd : arc x s ∉ dbl) : generatedSetoid f w x y := by
  have key : ∀ x, arc x 0 ∉ dbl → ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, arc x 0 = arc y t →
      generatedSetoid f w x y := by
    intro x hx y t ht he
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rcases h.eq_start x y he hx with rfl | rfl
      exacts [.refl _, .rel _ _ (.inr rfl)]
    · rw [h.arc_one] at he
      refine .trans _ (f y) _ ?_ (.symm _ _ (.rel _ _ (.inl rfl)))
      rcases h.eq_start x (f y) he hx with e | e
      exacts [e ▸ .refl _, .rel _ _ (.inr e.symm)]
    · exact absurd he.symm (h.notMem_start y x t ht')
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
  · exact key x hd y t ht he
  · rw [h.arc_one] at he hd
    exact .trans _ (f x) _ (.rel _ _ (.inl rfl)) (key (f x) hd y t ht he)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · exact absurd he (h.notMem_start x y s hs')
  · exact absurd (he.trans (h.arc_one y)) (h.notMem_start x (f y) s hs')
  · rcases h.disjoint x y ⟨_, mem_image_of_mem _ hs', he ▸ mem_image_of_mem _ ht'⟩ with rfl | rfl
    exacts [.refl _, .rel _ _ (.inl rfl)]

lemma isClosed_runPoints [Finite X] (x : X) : IsClosed (runPoints f w arc x) :=
  (toFinite _).isClosed_biUnion fun y _ =>
    (isCompact_Icc.image_of_continuousOn (h.continuousOn_arc y)).isClosed

lemma mem_runPoints_iff {x y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : arc y t ∉ dbl) :
    arc y t ∈ runPoints f w arc x ↔ generatedSetoid f w x y := by
  refine ⟨fun hm => ?_, fun hxy => mem_runPoints hxy ht⟩
  obtain ⟨z, hz, s, hs, e⟩ := mem_iUnion₂.1 hm
  exact .trans _ _ _ hz (h.rel_of_meet hs ht e (e ▸ hd))

lemma isConnected_runPoints (x : X) : IsConnected (runPoints f w arc x) := by
  set S := runPoints f w arc x
  have h0 : ∀ y, generatedSetoid f w x y → arc y 0 ∈ S := fun y hy =>
    mem_runPoints hy (left_mem_Icc.2 zero_le_one)
  have hedge : ∀ y, generatedSetoid f w x y → ∀ t ∈ Icc (0 : ℝ) 1,
      arc y t ∈ connectedComponentIn S (arc y 0) := fun y hy t ht =>
    (isPreconnected_Icc.image _ (h.continuousOn_arc y)).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact mem_runPoints hy hs) ⟨t, ht, rfl⟩
  have hrel : ∀ a b, generatedSetoid f w a b → generatedSetoid f w x a →
      connectedComponentIn S (arc a 0) = connectedComponentIn S (arc b 0) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro ha
      rcases hab with rfl | rfl
      · exact connectedComponentIn_eq (h.arc_one a ▸ hedge a ha 1 (right_mem_Icc.2 zero_le_one))
      · rw [h.zero_wire]
    | refl a => exact fun _ => rfl
    | symm a b hab ih => exact fun hb => (ih (.trans _ _ _ hb (.symm _ _ hab))).symm
    | trans a b c hab hbc ih ih' => exact fun ha => (ih ha).trans (ih' (.trans _ _ _ ha hab))
  refine ⟨⟨_, h0 x (.refl _)⟩, ?_⟩
  have : S = connectedComponentIn S (arc x 0) := by
    refine subset_antisymm (fun q hq => ?_) (connectedComponentIn_subset _ _)
    obtain ⟨y, hy, t, ht, rfl⟩ := mem_iUnion₂.1 hq
    exact hrel x y hy (.refl _) ▸ hedge y hy t ht
  rw [this]
  exact isPreconnected_connectedComponentIn

/-- A preconnected set in the paths without second branch lies in one run. -/
lemma subset_runPoints [Finite X] {S : Set E} (hS : IsPreconnected S)
    (hsub : S ⊆ ⋃ x, arc x '' Icc (0 : ℝ) 1) (hd : Disjoint S dbl) {x : X}
    (hx : (S ∩ runPoints f w arc x).Nonempty) : S ⊆ runPoints f w arc x := by
  refine hS.subset_of_closed_union (h.isClosed_runPoints x)
    (isClosed_iUnion_of_finite fun y : {y // ¬ generatedSetoid f w x y} =>
      (isCompact_Icc.image_of_continuousOn (h.continuousOn_arc y.1)).isClosed)
    (fun q hq => ?_) ?_ hx
  · obtain ⟨y, t, ht, rfl⟩ := mem_iUnion.1 (hsub hq)
    by_cases hy : generatedSetoid f w x y
    exacts [.inl (mem_runPoints hy ht), .inr (mem_iUnion.2 ⟨⟨y, hy⟩, t, ht, rfl⟩)]
  · refine eq_empty_iff_forall_notMem.2 fun q ⟨hq, hqx, hqy⟩ => ?_
    obtain ⟨⟨y, hy⟩, t, ht, rfl⟩ := mem_iUnion.1 hqy
    exact hy ((h.mem_runPoints_iff ht (disjoint_left.1 hd hq)).1 hqx)

open UnorientedVirtualTangleDiagram in
/-- **The code of joined paths.** A code with a picture on the points of the paths and of the
circles beside them is isomorphic to one whose edges join ends of one run and whose free circles
are the circles and the closed runs. -/
theorem exists_isIso [Finite X] {N b k : ℕ} {slot : Fin N × Fin 4 → X} {o : Fin b → X}
    {vel : Fin N × Fin 4 → E}
    (hkept : ∀ x, w x = x ↔ x ∈ range slot ∪ range o)
    (hgerm : ∀ y, ∃ r : ℝ, 0 < r ∧ HasDerivWithinAt (arc (slot y)) (r • vel y) (Ici 0) 0)
    (hcross : ∀ c s, 0 < Link.planeCross (vel (c, s) 0, vel (c, s) 1)
      (vel (c, s + 1) 0, vel (c, s + 1) 1))
    {G : UnorientedVirtualTangleDiagram b} {A : Set E} (R : G.Picture A dbl)
    {g : Fin G.numFreeCircles → Set E} (hg : IsLoopFamily A dbl g)
    (κ : Fin N ≃ Fin G.numCrossings) (hslot : ∀ c s, R.pos (.inl (κ c, s)) = arc (slot (c, s)) 0)
    (hend : ∀ i, R.pos (.inr i) = arc (o i) 0) {free : Fin k → Set E}
    (hfree : IsLoopFamily (⋃ x, arc x '' Icc (0 : ℝ) 1) dbl free)
    (htotal : A ∪ ⋃ i, g i = (⋃ x, arc x '' Icc (0 : ℝ) 1) ∪ ⋃ i, free i) :
    ∃ U : UnorientedVirtualTangleDiagram b, U.IsIso G ∧
      ∃ e : Fin N ≃ Fin U.numCrossings,
        (∀ z : U.Place,
          generatedSetoid f w (Sum.elim (fun y => slot (e.symm y.1, y.2)) o z)
            (Sum.elim (fun y => slot (e.symm y.1, y.2)) o (U.edge z))) ∧
        U.numFreeCircles = k + Nat.card {q : Quotient (generatedSetoid f w) //
          ∀ x, w x = x → q ≠ Quotient.mk _ x} := by
  classical
  set r := generatedSetoid f w
  set V : Set E := ⋃ x, arc x '' Icc (0 : ℝ) 1 with hV
  have hVc : IsClosed V := isClosed_iUnion_of_finite fun x =>
    (isCompact_Icc.image_of_continuousOn (h.continuousOn_arc x)).isClosed
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hstart : ∀ z : G.Place, ∃ x, w x = x ∧ arc x 0 = R.pos z := by
    rintro (⟨d, s⟩ | i)
    · obtain ⟨c, rfl⟩ := κ.surjective d
      exact ⟨_, (hkept _).2 (.inl ⟨_, rfl⟩), (hslot c s).symm⟩
    · exact ⟨_, (hkept _).2 (.inr ⟨i, rfl⟩), (hend i).symm⟩
  -- the carrier runs in the paths
  have hAV : A ⊆ V := by
    intro q hq
    obtain ⟨z, t, ht, rfl⟩ := (R.cover q).1 hq
    obtain ⟨x, -, hx⟩ := hstart z
    refine IsPreconnected.subset_of_closed_union (isPreconnected_Icc.image _ (R.continuousOn_arc z))
      hVc (isClosed_iUnion_of_finite hfree.isClosed) ?_ ?_
      ⟨R.pos z, ⟨0, h01, R.arc_zero z⟩, mem_iUnion.2 ⟨x, 0, h01, hx⟩⟩ ⟨t, ht, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact htotal.subset (.inl (R.arc_mem hu))
    · refine eq_empty_iff_forall_notMem.2 fun r ⟨_, hrV, hrf⟩ => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hrf
      exact disjoint_left.1 (hfree.disjoint_picture i) hi hrV
  have hInside : ∀ z : G.Place, R.arc z '' Ioo (0 : ℝ) 1 ⊆ V := fun z => by
    rintro _ ⟨t, ht, rfl⟩
    exact hAV (R.arc_mem (Ioo_subset_Icc_self ht))
  have hdisj : ∀ z : G.Place, Disjoint (R.arc z '' Ioo (0 : ℝ) 1) dbl := fun z =>
    disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact R.arc_notMem z t ht)
  have hconn : ∀ z : G.Place, IsPreconnected (R.arc z '' Ioo (0 : ℝ) 1) := fun z =>
    isPreconnected_Ioo.image _ ((R.continuousOn_arc z).mono Ioo_subset_Icc_self)
  -- the slots match with the same directions
  have hσ : ∀ c s, ∃ s', R.pos (.inl (κ c, s')) = R.pos (.inl (κ c, s)) ∧
      (∃ a : ℝ, 0 < a ∧ R.vel (κ c, s) = a • vel (c, s')) ∧
      R.arc (.inl (κ c, s)) '' Ioo 0 1 ⊆ runPoints f w arc (slot (c, s')) := by
    intro c s
    set z : G.Place := .inl (κ c, s)
    have hp : R.arc z 0 ∈ dbl := by rw [R.arc_zero]; exact R.pos_mem _
    obtain ⟨a, ha, hd⟩ := R.germ (κ c, s)
    have hRv : R.vel (κ c, s) ≠ 0 := fun e => by
      have := R.cross_pos (κ c) s
      simp [e, Link.planeCross] at this
    set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with htdef
    have ht0 : ∀ n, t n ∈ Ioo (0 : ℝ) 1 := fun n =>
      ⟨by positivity, by
        rw [htdef, div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
    have htz : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp [htdef, add_assoc]; norm_num
    choose x u hu hxu using fun n => mem_iUnion.1 (hInside z (mem_image_of_mem _ (ht0 n)))
    obtain ⟨x₀, hx₀⟩ := Finite.exists_infinite_fiber x
    obtain ⟨φ, hφ, hφx⟩ := Filter.extraction_of_frequently_atTop (P := fun n => x n = x₀)
      (frequently_atTop.2 fun N => by
        obtain ⟨n, hn, hNn⟩ := (Set.infinite_coe_iff.1 hx₀).exists_gt N
        exact ⟨n, hNn.le, hn⟩)
    obtain ⟨u₀, hu₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => hu (φ n)
    set m : ℕ → ℕ := φ ∘ ψ
    have hm : Tendsto (fun n => t (m n)) atTop (𝓝 0) :=
      htz.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hev : ∀ n, arc x₀ (u (m n)) = R.arc z (t (m n)) := fun n => by
      have := hxu (m n)
      rwa [show x (m n) = x₀ from hφx _] at this
    have hval : arc x₀ u₀ = R.arc z 0 := by
      refine tendsto_nhds_unique (f := fun n => arc x₀ (u (m n))) (l := atTop) ?_ ?_
      · exact ((h.continuousOn_arc x₀) u₀ hu₀).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hlim, .of_forall fun n => hu _⟩)
      · simp only [hev]
        exact ((R.continuousOn_arc z) 0 h01).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hm, .of_forall fun n => Ioo_subset_Icc_self (ht0 _)⟩)
    have hne : ∀ n, arc x₀ (u (m n)) ≠ R.arc z 0 := fun n e =>
      R.arc_notMem z _ (ht0 (m n)) (hev n ▸ e ▸ hp)
    -- measured from the end it converges to
    have key : ∀ (y : X) (v : ℕ → ℝ), (∀ n, v n ∈ Icc (0 : ℝ) 1) → Tendsto v atTop (𝓝 0) →
        (∀ n, arc y (v n) = R.arc z (t (m n))) → arc y 0 = R.arc z 0 →
        ∃ s', R.pos (.inl (κ c, s')) = R.pos (.inl (κ c, s)) ∧
          (∃ b : ℝ, 0 < b ∧ R.vel (κ c, s) = b • vel (c, s')) ∧ slot (c, s') = y := by
      intro y v hv hv0 he hy
      rcases (hkept y).1 (h.wire_eq_self y (hy ▸ hp)) with ⟨⟨c', s'⟩, rfl⟩ | ⟨i, rfl⟩
      swap
      · exact absurd hp (hy ▸ hend i ▸ R.end_notMem i)
      have hpos : R.pos (.inl (κ c', s')) = R.pos (.inl (κ c, s)) :=
        (hslot c' s').trans (hy.trans (R.arc_zero z))
      obtain rfl : c' = c := κ.injective (R.pos_inj (κ c', s') (κ c, s) hpos)
      obtain ⟨b, hb, hd'⟩ := hgerm (c', s')
      have hvv : vel (c', s') ≠ 0 := fun e => by
        have := hcross c' s'
        simp [e, Link.planeCross] at this
      have hvpos : ∀ n, 0 < v n := fun n => (hv n).1.lt_of_ne fun e =>
        R.arc_notMem z _ (ht0 (m n)) (by rw [← he n, ← e, hy]; exact hp)
      obtain ⟨q, hq, hqv⟩ := exists_pos_smul_of_meet hd hd' (smul_ne_zero ha.ne' hRv)
        (smul_ne_zero hb.ne' hvv) hy.symm (fun n => (ht0 (m n)).1) hm hvpos hv0 he
      refine ⟨s', hpos, ⟨q * b / a, by positivity, ?_⟩, rfl⟩
      rw [eq_inv_smul_iff₀ ha.ne' |>.2 hqv, smul_smul, smul_smul]
      congr 1
      ring
    have hmeet : ∀ y s', generatedSetoid f w (slot (c, s')) y →
        ∀ v ∈ Icc (0 : ℝ) 1, arc y v = R.arc z (t (m 0)) →
        R.arc z '' Ioo 0 1 ⊆ runPoints f w arc (slot (c, s')) := fun y s' hy v hv he =>
      h.subset_runPoints (hconn z) (hInside z) (hdisj z)
        ⟨_, mem_image_of_mem _ (ht0 (m 0)), he ▸ mem_runPoints hy hv⟩
    have hu0 : u₀ = 0 ∨ u₀ = 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu₀ with e | e | e
      exacts [.inl e, .inr e, absurd (hval ▸ hp) (h.notMem_dbl x₀ u₀ e)]
    rcases hu0 with rfl | rfl
    · obtain ⟨s', h₁, h₂, h₃⟩ := key x₀ (fun n => u (m n)) (fun n => hu _) hlim hev hval
      exact ⟨s', h₁, h₂, hmeet x₀ s' (h₃ ▸ .refl _) _ (hu _) (hev 0)⟩
    · obtain ⟨s', h₁, h₂, h₃⟩ := key (f x₀) (fun n => 1 - u (m n))
        (fun n => ⟨by linarith [(hu (m n)).2], by linarith [(hu (m n)).1]⟩)
        (by simpa [m] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim)
        (fun n => by
          rw [h.arc_edge x₀ _ ⟨by linarith [(hu (m n)).2], by linarith [(hu (m n)).1]⟩,
            sub_sub_cancel]
          exact hev n) ((h.arc_one x₀).symm.trans hval)
      exact ⟨s', h₁, h₂, hmeet x₀ s' (h₃ ▸ .symm _ _ (.rel _ _ (.inl rfl))) _ (hu _) (hev 0)⟩
  choose σ hσpos hσvel hσsub using hσ
  choose rot hrot using fun c => exists_rotation (hcross c) (R.cross_pos (κ c)) (hσvel c)
    fun s => (R.pos_slot_eq_iff _ _ _).1 (hσpos c s)
  -- the place of the paths at a slot or end
  set ι : G.Place → X := Sum.elim
    (fun y => slot (κ.symm y.1, y.2 + if rot (κ.symm y.1) then 2 else 0)) o with hι
  have hιw : ∀ z, w (ι z) = ι z := fun z => (hkept _).2 (by
    rcases z with y | i
    exacts [.inl ⟨_, rfl⟩, .inr ⟨i, rfl⟩])
  have hrun : ∀ z, R.arc z '' Ioo 0 1 ⊆ runPoints f w arc (ι z) := by
    rintro (⟨d, s⟩ | i)
    · obtain ⟨c, rfl⟩ := κ.surjective d
      have := hσsub c s
      rw [hrot] at this
      simpa [hι] using this
    · refine Subset.trans (image_mono Ioo_subset_Ico_self) (h.subset_runPoints
        (isPreconnected_Ico.image _ ((R.continuousOn_arc _).mono Ico_subset_Icc_self)) ?_ ?_
        ⟨R.arc (.inr i) 0, mem_image_of_mem _ (left_mem_Ico.2 zero_lt_one),
          (show R.arc (.inr i) 0 = arc (o i) 0 from (R.arc_zero _).trans (hend i)) ▸
            mem_runPoints (show r (o i) (o i) from .refl _) h01⟩)
      · rintro _ ⟨t, ht, rfl⟩
        exact hAV (R.arc_mem (Ico_subset_Icc_self ht))
      · refine disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.1.eq_or_lt with rfl | h0
        exacts [R.arc_zero (.inr i) ▸ R.end_notMem i, R.arc_notMem _ t ⟨h0, ht.2⟩]
  have hedge : ∀ z, r (ι z) (ι (G.edge z)) := fun z => by
    obtain ⟨t, ht⟩ : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
    have e1 := hrun z (mem_image_of_mem _ ht)
    have e2 := hrun (G.edge z) (mem_image_of_mem _
      (show 1 - t ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    rw [R.arc_edge z _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel] at e2
    obtain ⟨y, hy, v, hv, e⟩ := mem_iUnion₂.1 e1
    rw [← e] at e2
    exact .trans _ _ _ hy (.symm _ _ ((h.mem_runPoints_iff hv
      (e ▸ R.arc_notMem z t ht)).1 e2))
  -- the closed runs
  let Mid := {q : Quotient r // ∀ x, w x = x → q ≠ Quotient.mk _ x}
  have hmid : ∀ (q : Mid) y, r q.1.out y → w y ≠ y := fun q y hy e =>
    q.2 y e ((Quotient.out_eq _).symm.trans (Quotient.sound hy))
  have hmd : ∀ q : Mid, Disjoint (runPoints f w arc q.1.out) dbl := fun q => by
    refine disjoint_left.2 fun p hp hd => ?_
    obtain ⟨y, hy, t, ht, rfl⟩ := mem_iUnion₂.1 hp
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact hmid q y hy (h.wire_eq_self y hd)
    · rw [h.arc_one] at hd
      exact hmid q (f y) (.trans _ _ _ hy (.rel _ _ (.inl rfl))) (h.wire_eq_self _ hd)
    · exact h.notMem_dbl y t ht' hd
  have hAmid : ∀ q : Mid, Disjoint (runPoints f w arc q.1.out) A := fun q => by
    refine disjoint_left.2 fun p hp hA => ?_
    have hpd := disjoint_left.1 (hmd q) hp
    obtain ⟨y, hy, v, hv, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨z, t, ht, e⟩ := (R.cover _).1 hA
    have hend' : ∀ z, arc y v = R.pos z → False := by
      rintro (y' | i) e'
      · exact hpd (e' ▸ R.pos_mem y')
      · exact hmid q (o i) (.trans _ _ _ hy (h.rel_of_meet hv h01 (e'.trans (hend i)) hpd))
          ((hkept _).2 (.inr ⟨i, rfl⟩))
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact hend' z (e.symm.trans (R.arc_zero z))
    · exact hend' _ (e.symm.trans (R.arc_one z))
    · exact hmid q (ι z) (.trans _ _ _ hy (.symm _ _ ((h.mem_runPoints_iff hv hpd).1
        (e ▸ hrun z (mem_image_of_mem _ ht'))))) (hιw z)
  have hkeep : ∀ x, w x = x → runPoints f w arc x ⊆ A := by
    intro x hx
    have hin : arc x 0 ∈ A := by
      rcases (hkept x).1 hx with ⟨⟨c, s⟩, rfl⟩ | ⟨i, rfl⟩
      exacts [hslot c s ▸ R.pos_mem_carrier _, hend i ▸ R.pos_mem_carrier _]
    refine (h.isConnected_runPoints x).isPreconnected.subset_of_closed_union R.isClosed_carrier
      (isClosed_iUnion_of_finite hg.isClosed) (fun p hp => htotal.superset (.inl ?_)) ?_
      ⟨_, mem_runPoints (show r x x from .refl _) h01, hin⟩
    · obtain ⟨y, -, t, ht, rfl⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion.2 ⟨y, t, ht, rfl⟩
    · refine eq_empty_iff_forall_notMem.2 fun p ⟨_, hpA, hpg⟩ => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hpg
      exact disjoint_left.1 (hg.disjoint_picture i) hi hpA
  -- they and the circles beside fill what the picture leaves
  have hrunV : ∀ x, runPoints f w arc x ⊆ V := fun x => iUnion₂_subset fun y _ =>
    subset_iUnion (fun y => arc y '' Icc (0 : ℝ) 1) y
  let fam : Fin k ⊕ Mid → Set E := Sum.elim free fun q => runPoints f w arc q.1.out
  have : Finite Mid := inferInstance
  let en : Fin (k + Nat.card Mid) ≃ Fin k ⊕ Mid :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Finite.equivFin Mid).symm)
  have hfam : IsLoopFamily A dbl fun i => fam (en i) := by
    have hvert : ∀ i : Fin k, Disjoint (free i) A := fun i =>
      (hfree.disjoint_picture i).mono_right hAV
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
    · rcases en i with a | q
      exacts [hfree.isConnected a, h.isConnected_runPoints _]
    · rcases en i with a | q
      exacts [hfree.isClosed a, h.isClosed_runPoints _]
    · have hne : en i ≠ en j := en.injective.ne hij
      show Disjoint (fam (en i)) (fam (en j))
      revert hne
      rcases en i with a | q <;> rcases en j with a' | q' <;> intro hne
      · exact hfree.disjoint fun e => hne (congrArg _ e)
      · exact (hfree.disjoint_picture a).mono_right (hrunV _)
      · exact ((hfree.disjoint_picture a').mono_right (hrunV _)).symm
      · refine disjoint_left.2 fun p hp hp' => hne ?_
        have hpd := disjoint_left.1 (hmd q) hp
        obtain ⟨y, hy, v, hv, rfl⟩ := mem_iUnion₂.1 hp
        have := (h.mem_runPoints_iff hv hpd).1 hp'
        refine congrArg Sum.inr (Subtype.ext ?_)
        rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
        exact Quotient.sound (.trans _ _ _ hy (.symm _ _ this))
    · rcases en i with a | q
      exacts [hvert a, hAmid q]
    · rcases en i with a | q
      exacts [hfree.disjoint_dbl a, hmd q]
  have hcount : G.numFreeCircles = k + Nat.card Mid := by
    refine hg.card_eq hfam (htotal.trans ?_)
    refine subset_antisymm (union_subset (fun p hp => ?_) ?_) (union_subset ?_ ?_)
    · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hp
      by_cases hx : ∃ y, w y = y ∧ r x y
      · obtain ⟨y, hy, hxy⟩ := hx
        exact .inl (hkeep y hy (mem_runPoints (.symm _ _ hxy) ht))
      · push Not at hx
        let q : Mid := ⟨Quotient.mk _ x, fun y hy e => hx y hy (Quotient.exact e)⟩
        exact .inr (mem_iUnion.2 ⟨en.symm (.inr q),
          (by simpa [fam] using mem_runPoints (Quotient.mk_out x) ht)⟩)
    · exact iUnion_subset fun i p hp => .inr (mem_iUnion.2 ⟨en.symm (.inl i), by simpa [fam]⟩)
    · exact fun p hp => .inl (hAV hp)
    · refine iUnion_subset fun i => ?_
      show fam (en i) ⊆ _
      rcases en i with a | q
      exacts [fun p hp => .inr (mem_iUnion.2 ⟨a, hp⟩), (hrunV _).trans subset_union_left]
  -- the crossings turned to the directions of the paths
  let turn : Fin 4 → Bool → Fin 4 := fun s b => s + if b then 2 else 0
  have hturn : ∀ (s : Fin 4) b, turn (turn s b) b = s := by decide
  let φ : (Fin N × Fin 4) ⊕ Fin b ≃ G.Place := Equiv.sumCongr
    ⟨fun y => (κ y.1, turn y.2 (rot y.1)), fun y => (κ.symm y.1, turn y.2 (rot (κ.symm y.1))),
      fun y => Prod.ext (κ.symm_apply_apply _) (by simp [hturn]),
      fun y => Prod.ext (κ.apply_symm_apply _) (by simp [hturn])⟩ (Equiv.refl _)
  let U : UnorientedVirtualTangleDiagram b :=
    { numCrossings := N
      numFreeCircles := G.numFreeCircles
      edge := φ.symm.permCongr G.edge
      edge_edge := fun x => by simp [Equiv.permCongr_apply, G.edge_edge]
      edge_ne := fun x e => G.edge_ne (φ x) (by
        simpa [Equiv.permCongr_apply, Equiv.symm_apply_eq] using e) }
  refine ⟨U, ⟨rfl, κ, rot, fun x => ?_⟩, Equiv.refl _, fun z => ?_, hcount⟩
  · show φ (φ.symm.permCongr G.edge x) = G.edge (φ x)
    simp [Equiv.permCongr_apply]
  · have hφ : ∀ z : (Fin N × Fin 4) ⊕ Fin b,
        ι (φ z) = Sum.elim slot o z := by
      rintro (⟨c, s⟩ | i)
      · simp [hι, φ, turn]
        congr 2
        exact hturn s (rot c)
      · rfl
    show r (Sum.elim slot o z) (Sum.elim slot o (φ.symm (G.edge (φ z))))
    rw [← hφ, ← hφ, Equiv.apply_symm_apply]
    exact hedge _

end IsArcNet

end Canon
