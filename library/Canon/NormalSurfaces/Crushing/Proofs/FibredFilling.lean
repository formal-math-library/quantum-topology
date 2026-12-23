/-
Fillings of a bundle of intervals.
-/
import Canon.NormalSurfaces.Crushing.Proofs.FibredProduct

/-!
# Fillings of a bundle of intervals

The core of a filling is a bundle of intervals over its horizontal part, the strips lie over the
circles and every interval of a strip runs from one circle of its handle to the other.  The
product structure extends over the handles, so the body is a bundle of intervals over the union
of the rims.  Hence such a filling is a union of spheres once it has potentials for the group of
order two.

## Main results

* `NormalSurfaces.Filling.isSphereUnion_of_fibred`.
-/

open Set Metric Topology Function
open scoped unitInterval

namespace NormalSurfaces

namespace Filling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type*} (F : Filling X ι κ)

/-- The bundle read from the horizontal part. -/
private theorem exists_horizontalReading {R : Type*} [TopologicalSpace R] [CompactSpace R]
    {flip : R → R} {Φ : R × I → X} (hΦ : Continuous Φ)
    (hΦeq : ∀ p p', Φ p = Φ p' ↔ p' = p ∨ p' = (flip p.1, σ p.2))
    (hhor : F.horizontal = range fun r => Φ (r, 0)) :
    ∃ q : X × I → X, (∀ r s, q (Φ (r, 0), s) = Φ (r, s)) ∧
      ContinuousOn q (F.horizontal ×ˢ univ) := by
  classical
  let e : R ≃ₜ F.horizontal :=
    ((hΦ.comp (continuous_id.prodMk continuous_const)).subtype_mk fun r =>
      hhor.symm.subset (mem_range_self r)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun r => (⟨Φ (r, 0), hhor.symm.subset (mem_range_self r)⟩ :
        F.horizontal)) ⟨fun r r' h => by
          rcases (hΦeq _ _).1 (congrArg Subtype.val h) with h | h
          · exact (congrArg Prod.fst h).symm
          · exact absurd (congrArg Prod.snd h) (by simp),
        fun x => (hhor.subset x.2).elim fun r hr => ⟨r, Subtype.ext hr⟩⟩)
  let q : X × I → X := fun p =>
    if hx : p.1 ∈ F.horizontal then Φ (e.symm ⟨p.1, hx⟩, p.2) else p.1
  have hqe : ∀ r s, q (Φ (r, 0), s) = Φ (r, s) := fun r s => by
    have hx := hhor.symm.subset (mem_range_self r)
    simp only [q, dif_pos hx]
    rw [show (⟨Φ (r, 0), hx⟩ : F.horizontal) = e r from rfl, e.symm_apply_apply]
  have hq : ContinuousOn q (F.horizontal ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hΦ.comp ((e.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun p : ↥(F.horizontal ×ˢ (univ : Set I)) => p.2.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))).congr fun p => by simp [q, p.2.1]
  exact ⟨q, hqe, hq⟩

omit [T2Space X] in
/-- Readings of the core and of the handles that agree on the circles combine to one. -/
private theorem exists_combinedReading {q : X × I → X} {Ψ : ι → Bool → X × I → X}
    (hΨ : ∀ i b, ∀ x ∈ F.circle i b, ∀ s, Ψ i b (x, s) = q (x, s)) :
    ∃ Q : X × I → X, (∀ x ∈ F.horizontal, ∀ s, Q (x, s) = q (x, s)) ∧
      ∀ i b, ∀ x ∈ F.endDisc i b, ∀ s, Q (x, s) = Ψ i b (x, s) := by
  classical
  let Q : X × I → X := fun p =>
    if p.1 ∈ F.horizontal then q p
    else if h : ∃ j : ι × Bool, p.1 ∈ F.endDisc j.1 j.2 then Ψ h.choose.1 h.choose.2 p else p.1
  have hQh : ∀ x ∈ F.horizontal, ∀ s, Q (x, s) = q (x, s) := fun x hx s => if_pos hx
  have hsep : ∀ {x} {j j' : ι × Bool}, x ∈ F.endDisc j.1 j.2 → x ∈ F.endDisc j'.1 j'.2 →
      j' = j := by
    intro x j j' hx hx'
    have hi : j'.1 = j.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (F.disjoint_handle hne) (F.endDisc_subset _ _ hx')
        (F.endDisc_subset _ _ hx)
    refine Prod.ext hi ?_
    obtain ⟨i, b⟩ := j
    obtain ⟨i', b'⟩ := j'
    obtain rfl : i' = i := hi
    cases b <;> cases b' <;> first | rfl | skip
    · exact (Set.disjoint_left.1 (F.disjoint_endDisc i') hx hx').elim
    · exact (Set.disjoint_left.1 (F.disjoint_endDisc i') hx' hx).elim
  have hQd : ∀ i b, ∀ x ∈ F.endDisc i b, ∀ s, Q (x, s) = Ψ i b (x, s) := by
    intro i b x hx s
    by_cases hh : x ∈ F.horizontal
    · rw [hQh _ hh _, hΨ i b x ((F.endDisc_inter_core i b).subset ⟨hx, hh.1⟩) s]
    · have h : ∃ j : ι × Bool, x ∈ F.endDisc j.1 j.2 := ⟨(i, b), hx⟩
      have hj : h.choose = (i, b) := hsep (j := (i, b)) hx h.choose_spec
      simp only [Q, if_neg hh, dif_pos h, hj]
  exact ⟨Q, hQh, hQd⟩

/-- The body of a filling read as intervals from the horizontal part and the end discs. -/
private structure BundleReading where
  /-- The intervals of the core. -/
  q : X × I → X
  /-- The intervals of the handles, from either end disc. -/
  Ψ : ι → Bool → X × I → X
  /-- All intervals. -/
  Q : X × I → X
  /-- The intervals of the core are continuous. -/
  continuousOn_q : ContinuousOn q (F.horizontal ×ˢ univ)
  /-- They start at their point. -/
  q_zero : ∀ x ∈ F.horizontal, q (x, 0) = x
  /-- They end in the horizontal part, not at their point. -/
  q_one : ∀ x ∈ F.horizontal, q (x, 1) ∈ F.horizontal ∧ q (x, 1) ≠ x
  /-- They lie in the core. -/
  q_mem : ∀ x ∈ F.horizontal, ∀ s, q (x, s) ∈ F.core
  /-- They fill the core. -/
  q_surj : ∀ z ∈ F.core, ∃ x ∈ F.horizontal, ∃ s, q (x, s) = z
  /-- An interval is read from either end. -/
  q_flip : ∀ x ∈ F.horizontal, ∀ s, q (q (x, 1), s) = q (x, σ s)
  /-- Only so are two points read alike. -/
  q_eq : ∀ x ∈ F.horizontal, ∀ y ∈ F.horizontal, ∀ s t, q (x, s) = q (y, t) →
    (y = x ∧ t = s) ∨ (y = q (x, 1) ∧ t = σ s)
  /-- The strips lie over the first circles. -/
  strip_eq : ∀ i, F.strip i = q '' (F.circle i false ×ˢ univ)
  /-- The second circles are at the ends over the first. -/
  ends : ∀ i, F.circle i true = (fun x => q (x, 1)) '' F.circle i false
  /-- The products over the handles. -/
  product : ∀ i b, ContinuousOn (Ψ i b) (F.endDisc i b ×ˢ univ) ∧
    BijOn (Ψ i b) (F.endDisc i b ×ˢ univ) (F.handle i) ∧
    (∀ x ∈ F.endDisc i b, Ψ i b (x, 0) = x ∧ Ψ i b (x, 1) ∈ F.endDisc i (!b) ∧
      ∀ s, Ψ i (!b) (Ψ i b (x, 1), s) = Ψ i b (x, σ s)) ∧
    ∀ x ∈ F.circle i b, ∀ s, Ψ i b (x, s) = q (x, s)
  /-- On the horizontal part the intervals are those of the core. -/
  Q_horizontal : ∀ x ∈ F.horizontal, ∀ s, Q (x, s) = q (x, s)
  /-- On an end disc they are those of the handle. -/
  Q_endDisc : ∀ i b, ∀ x ∈ F.endDisc i b, ∀ s, Q (x, s) = Ψ i b (x, s)

/-- A filling of a bundle of intervals has such a reading. -/
private theorem nonempty_bundleReading {R : Type*} [TopologicalSpace R] [CompactSpace R]
    {flip : R → R} (hinv : Involutive flip) (hfree : ∀ r, flip r ≠ r) {Φ : R × I → X}
    (hΦ : Continuous Φ) (hrange : range Φ = F.core)
    (hΦeq : ∀ p p', Φ p = Φ p' ↔ p' = p ∨ p' = (flip p.1, σ p.2))
    (hhor : F.horizontal = range fun r => Φ (r, 0)) {C : ι → Set R}
    (hstrip : ∀ i, F.strip i = Φ '' (C i ×ˢ univ))
    (hcircle : ∀ i, F.circle i false = Φ '' (C i ×ˢ {0}) ∧ F.circle i true = Φ '' (C i ×ˢ {1})) :
    Nonempty (BundleReading F) := by
  obtain ⟨q, hqe, hq⟩ := F.exists_horizontalReading hΦ hΦeq hhor
  have hread : ∀ x ∈ F.horizontal, ∃ r, Φ (r, 0) = x := fun x hx => hhor.subset hx
  have hΦflip : ∀ r s, Φ (flip r, s) = Φ (r, σ s) := fun r s =>
    (hΦeq _ _).2 (.inr (by simp [hinv r]))
  have hq1 : ∀ r, q (Φ (r, 0), 1) = Φ (flip r, 0) := fun r => by
    rw [hqe, hΦflip, unitInterval.symm_zero]
  have hq1h : ∀ x ∈ F.horizontal, q (x, 1) ∈ F.horizontal := fun x hx => by
    obtain ⟨r, rfl⟩ := hread x hx
    rw [hq1]
    exact hhor.symm.subset (mem_range_self _)
  have hq0 : ∀ x ∈ F.horizontal, q (x, 0) = x := fun x hx => by
    obtain ⟨r, rfl⟩ := hread x hx
    exact hqe r 0
  have hflip : ∀ x ∈ F.horizontal, ∀ s, q (q (x, 1), s) = q (x, σ s) := fun x hx s => by
    obtain ⟨r, rfl⟩ := hread x hx
    rw [hq1, hqe, hqe, hΦflip]
  have hqeq : ∀ x ∈ F.horizontal, ∀ y ∈ F.horizontal, ∀ s t, q (x, s) = q (y, t) →
      (y = x ∧ t = s) ∨ (y = q (x, 1) ∧ t = σ s) := fun x hx y hy s t h => by
    obtain ⟨r, rfl⟩ := hread x hx
    obtain ⟨r', rfl⟩ := hread y hy
    rw [hqe, hqe] at h
    rw [hq1]
    rcases (hΦeq _ _).1 h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  have hstrip' : ∀ i, F.strip i = q '' (F.circle i false ×ˢ univ) := fun i => by
    rw [hstrip, (hcircle i).1]
    ext z
    constructor
    · rintro ⟨⟨r, s⟩, ⟨hr, -⟩, rfl⟩
      exact ⟨(Φ (r, 0), s), ⟨⟨(r, 0), ⟨hr, rfl⟩, rfl⟩, trivial⟩, hqe r s⟩
    · rintro ⟨⟨_, s⟩, ⟨⟨⟨r, _⟩, ⟨hr, rfl⟩, rfl⟩, -⟩, rfl⟩
      exact ⟨(r, s), ⟨hr, trivial⟩, (hqe r s).symm⟩
  have hends : ∀ i, F.circle i true = (fun x => q (x, 1)) '' F.circle i false := fun i => by
    rw [(hcircle i).1, (hcircle i).2, prod_singleton, prod_singleton, image_image, image_image,
      image_image]
    exact image_congr fun r _ => (hqe r 1).symm
  choose Ψ hΨ using fun i => F.exists_handleProduct i hq hq0 hflip hqeq (hstrip' i) (hends i)
  obtain ⟨Q, hQh, hQd⟩ := F.exists_combinedReading fun i b x hx s => (hΨ i b).2.2.2 x hx s
  refine ⟨⟨q, Ψ, Q, hq, hq0, fun x hx => ⟨hq1h x hx, fun h => ?_⟩, fun x hx s => ?_,
    fun z hz => ?_, hflip, hqeq, hstrip', hends, hΨ, hQh, hQd⟩⟩
  · obtain ⟨r, rfl⟩ := hread x hx
    rw [hq1] at h
    rcases (hΦeq _ _).1 h with h | h
    · exact hfree r (congrArg Prod.fst h).symm
    · exact absurd (congrArg Prod.snd h) (by simp)
  · obtain ⟨r, rfl⟩ := hread x hx
    rw [hqe, ← hrange]
    exact mem_range_self _
  · obtain ⟨⟨r, s⟩, rfl⟩ := hrange.symm.subset hz
    exact ⟨_, hhor.symm.subset (mem_range_self r), s, hqe r s⟩

variable {F}

omit [T2Space X] in
/-- The intervals start from a point of the horizontal part or of an end disc. -/
private theorem mem_cases {x : X} (hx : x ∈ F.body ∩ ⋃ k, F.region k) :
    x ∈ F.horizontal ∨ ∃ i b, x ∈ F.endDisc i b := by
  rcases F.body_inter_iUnion_region.subset hx with h | h
  · exact .inl h
  · obtain ⟨⟨i, b⟩, h⟩ := mem_iUnion.1 h
    exact .inr ⟨i, b, h⟩

omit [T2Space X] in
/-- The horizontal part is among the starting points. -/
private theorem horizontal_subset : F.horizontal ⊆ F.body ∩ ⋃ k, F.region k :=
  fun _ hx => F.body_inter_iUnion_region.symm.subset (.inl hx)

omit [T2Space X] in
/-- The end discs are among the starting points. -/
private theorem endDisc_subset_ends (i : ι) (b : Bool) :
    F.endDisc i b ⊆ F.body ∩ ⋃ k, F.region k :=
  fun _ hx => F.body_inter_iUnion_region.symm.subset (.inr (mem_iUnion.2 ⟨(i, b), hx⟩))

namespace BundleReading

variable (B : BundleReading F)

/-- The intervals are continuous. -/
private theorem continuousOn_Q [Finite ι] [Finite κ] :
    ContinuousOn B.Q ((F.body ∩ ⋃ k, F.region k) ×ˢ univ) := by
  rw [F.body_inter_iUnion_region, union_prod, iUnion_prod_const]
  have hhc : IsClosed F.horizontal :=
    F.isCompact_core.isClosed.inter (isClosed_iUnion_of_finite F.isClosed_region)
  have hdc : ∀ j : ι × Bool, IsClosed (F.endDisc j.1 j.2 ×ˢ (univ : Set I)) := fun j =>
    (F.endDisc_disc j.1 j.2).isClosed.prod isClosed_univ
  exact ContinuousOn.union_of_isClosed
    (B.continuousOn_q.congr fun p hp => B.Q_horizontal p.1 hp.1 p.2)
    ((locallyFinite_of_finite _).continuousOn_iUnion hdc
      fun j => (B.product j.1 j.2).1.congr fun p hp => B.Q_endDisc j.1 j.2 p.1 hp.1 p.2)
    (hhc.prod isClosed_univ) (isClosed_iUnion_of_finite hdc)

omit [T2Space X] in
/-- An interval starts at its point, ends elsewhere, and is read from either end. -/
private theorem at_point {x : X} (hx : x ∈ F.body ∩ ⋃ k, F.region k) :
    B.Q (x, 0) = x ∧ B.Q (x, 1) ∈ F.body ∩ ⋃ k, F.region k ∧ B.Q (x, 1) ≠ x ∧
      ∀ s, B.Q (B.Q (x, 1), s) = B.Q (x, σ s) := by
  rcases mem_cases hx with hh | ⟨i, b, hd⟩
  · simp only [B.Q_horizontal _ hh _, B.q_zero x hh, true_and]
    refine ⟨horizontal_subset ((B.q_one x hh).1), (B.q_one x hh).2, fun s => ?_⟩
    rw [B.Q_horizontal _ ((B.q_one x hh).1) _, B.q_flip x hh]
  · obtain ⟨h0, h1, hs⟩ := (B.product i b).2.2.1 x hd
    simp only [B.Q_endDisc i b _ hd _, h0, true_and]
    refine ⟨endDisc_subset_ends i _ h1, fun h => ?_, fun s => ?_⟩
    · exact absurd (congrArg Prod.snd ((B.product i b).2.1.injOn ⟨hd, trivial⟩ ⟨hd, trivial⟩
        (h.trans h0.symm))) one_ne_zero
    · rw [B.Q_endDisc i (!b) _ h1 _, hs]

omit [T2Space X] in
/-- An interval of a handle read in the core starts in the horizontal part. -/
private theorem mem_horizontal_of_eq {x : X} (hx : x ∈ F.horizontal) {y : X} {i : ι} {b : Bool}
    (hy : y ∈ F.endDisc i b) {s t : I} (h : B.Q (x, s) = B.Q (y, t)) : y ∈ F.horizontal := by
  rw [B.Q_horizontal _ hx _, B.Q_endDisc i b _ hy _] at h
  have hcore : B.Ψ i b (y, t) ∈ F.core := h ▸ B.q_mem x hx s
  obtain ⟨⟨c, u⟩, ⟨hc, -⟩, hcu⟩ := (B.strip_eq i).subset
    ((F.handle_inter_core i).subset ⟨(B.product i b).2.1.mapsTo ⟨hy, trivial⟩, hcore⟩)
  have hch : c ∈ F.horizontal := ⟨F.strip_subset_core i hc.2, F.endDisc_subset_region i _ hc.1⟩
  cases b
  · rw [← (B.product i false).2.2.2 c hc] at hcu
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 ((B.product i false).2.1.injOn
      ⟨hc.1, trivial⟩ ⟨hy, trivial⟩ hcu)
    exact hch
  · have hc' : B.q (c, 1) ∈ F.circle i true := (B.ends i).superset (mem_image_of_mem _ hc)
    have h3 := B.q_flip c hch (σ u)
    rw [unitInterval.symm_symm, hcu, ← (B.product i true).2.2.2 _ hc'] at h3
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 ((B.product i true).2.1.injOn
      ⟨hc'.1, trivial⟩ ⟨hy, trivial⟩ h3)
    exact (B.q_one c hch).1

omit [T2Space X] in
/-- Two points read alike are one point or the two ends of one interval. -/
private theorem eq_cases {x y : X} (hx : x ∈ F.body ∩ ⋃ k, F.region k)
    (hy : y ∈ F.body ∩ ⋃ k, F.region k) {s t : I} (h : B.Q (x, s) = B.Q (y, t)) :
    (y = x ∧ t = s) ∨ (y = B.Q (x, 1) ∧ t = σ s) := by
  have hboth : x ∈ F.horizontal → y ∈ F.horizontal →
      (y = x ∧ t = s) ∨ (y = B.Q (x, 1) ∧ t = σ s) := fun hx hy => by
    rw [B.Q_horizontal _ hx _, B.Q_horizontal _ hy _] at h
    rw [B.Q_horizontal _ hx _]
    exact B.q_eq x hx y hy s t h
  rcases mem_cases hx with hxh | ⟨i, b, hxd⟩ <;> rcases mem_cases hy with hyh | ⟨i', b', hyd⟩
  · exact hboth hxh hyh
  · exact hboth hxh (B.mem_horizontal_of_eq hxh hyd h)
  · exact hboth (B.mem_horizontal_of_eq hyh hxd h.symm) hyh
  rw [B.Q_endDisc i b _ hxd _, B.Q_endDisc i' b' _ hyd _] at h
  rw [B.Q_endDisc i b _ hxd _]
  obtain rfl : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (F.disjoint_handle hne)
      ((B.product i' b').2.1.mapsTo ⟨hyd, trivial⟩) (h ▸ (B.product i b).2.1.mapsTo ⟨hxd, trivial⟩)
  by_cases hb : b' = b
  · subst hb
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((B.product i' b').2.1.injOn
      ⟨hxd, trivial⟩ ⟨hyd, trivial⟩ h)
    exact .inl ⟨rfl, rfl⟩
  · obtain rfl : b' = !b := by cases b <;> cases b' <;> first | rfl | exact absurd rfl hb
    obtain ⟨h0, h1, hs⟩ := (B.product i' b).2.2.1 x hxd
    rw [← unitInterval.symm_symm s, ← hs (σ s)] at h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((B.product i' (!b)).2.1.injOn
      ⟨h1, trivial⟩ ⟨hyd, trivial⟩ h)
    exact .inr ⟨rfl, rfl⟩

omit [T2Space X] in
/-- The intervals fill the body. -/
private theorem range_eq :
    (range fun p : ↥(F.body ∩ ⋃ k, F.region k) × I => B.Q (p.1, p.2)) = F.body := by
  refine Subset.antisymm (range_subset_iff.2 fun ⟨x, s⟩ => ?_) ?_
  · rcases mem_cases x.2 with hh | ⟨i, b, hd⟩
    · refine .inl ?_
      show B.Q (x, s) ∈ F.core
      rw [B.Q_horizontal _ hh]
      exact B.q_mem _ hh s
    · refine .inr (mem_iUnion.2 ⟨i, ?_⟩)
      show B.Q (x, s) ∈ F.handle i
      rw [B.Q_endDisc i b _ hd]
      exact (B.product i b).2.1.mapsTo ⟨hd, trivial⟩
  · rintro z (hz | hz)
    · obtain ⟨x, hx, s, rfl⟩ := B.q_surj z hz
      exact ⟨(⟨x, horizontal_subset hx⟩, s), B.Q_horizontal x hx s⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩ := (B.product i false).2.1.surjOn hi
      exact ⟨(⟨x, endDisc_subset_ends i _ hx⟩, s), B.Q_endDisc i false _ hx _⟩

end BundleReading

variable (F)

/-- **A filling of a bundle of intervals with potentials of order two is a union of spheres.**
The core is the image of `R × I`, met twice from either end, the horizontal part is the image of
the ends, and over each of some disjoint parts `C i` of `R` lies the strip of a handle, each end
on a circle of the handle. -/
theorem isSphereUnion_of_fibred [Finite ι] [Finite κ]
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {R : Type*} [TopologicalSpace R] [CompactSpace R] {flip : R → R}
    (hinv : Involutive flip) (hfree : ∀ r, flip r ≠ r) {Φ : R × I → X} (hΦ : Continuous Φ)
    (hrange : range Φ = F.core) (hΦeq : ∀ p p', Φ p = Φ p' ↔ p' = p ∨ p' = (flip p.1, σ p.2))
    (hhor : F.horizontal = range fun r => Φ (r, 0)) {C : ι → Set R}
    (hstrip : ∀ i, F.strip i = Φ '' (C i ×ˢ univ))
    (hcircle : ∀ i, F.circle i false = Φ '' (C i ×ˢ {0}) ∧ F.circle i true = Φ '' (C i ×ˢ {1}))
    (hpot : HasPotentials (Multiplicative (ZMod 2)) X) : IsSphereUnion X := by
  obtain ⟨B⟩ := F.nonempty_bundleReading hinv hfree hΦ hrange hΦeq hhor hstrip hcircle
  set S := F.body ∩ ⋃ k, F.region k
  -- the hypotheses on balls joined by intervals
  let Q' : S × I → X := fun p => B.Q (p.1, p.2)
  let ι' : S → S := fun r => ⟨B.Q (r, 1), (B.at_point r.2).2.1⟩
  have hrQ : range Q' = F.body := B.range_eq
  have hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) S := fun k => by
    obtain ⟨a, ha⟩ := hreg k
    exact ⟨a, fun x => (show (x : X) ∈ S ↔ (x : X) ∈ F.rim k from
      ⟨fun h => ⟨x.2, h.1⟩, fun h => ⟨h.2, mem_iUnion.2 ⟨k, x.2⟩⟩⟩).trans (ha x)⟩
  have hinv' : ∀ r, ι' (ι' r) = r := fun r => Subtype.ext <| by
    show B.Q (B.Q (r, 1), 1) = r
    rw [(B.at_point r.2).2.2.2, unitInterval.symm_one, (B.at_point r.2).1]
  have hfree' : ∀ r, ι' r ≠ r := fun r h => (B.at_point r.2).2.2.1 (congrArg Subtype.val h)
  have hι' : ∀ r s, Q' (ι' r, s) = Q' (r, σ s) := fun r s => (B.at_point r.2).2.2.2 s
  have hQ'eq : ∀ p p', Q' p = Q' p' → p' = p ∨ p' = (ι' p.1, σ p.2) := fun p p' h => by
    rcases B.eq_cases p.1.2 p'.1.2 h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [.inl (Prod.ext (Subtype.ext e₁) e₂), .inr (Prod.ext (Subtype.ext e₁) e₂)]
  have hQ'c : Continuous Q' :=
    B.continuousOn_Q.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p => ⟨p.1.2, trivial⟩
  have hPQ : ∀ k, F.region k ∩ range Q' ⊆ S := fun k x hx =>
    ⟨hrQ ▸ hx.2, mem_iUnion.2 ⟨k, hx.1⟩⟩
  have hcover : range Q' ∪ ⋃ k, F.region k = univ := hrQ ▸ F.cover
  refine NormalSurfaces.isSphereUnion_of_fibred hP F.disjoint_region inter_subset_right hQ'c
    (fun r => (B.at_point r.2).1) hinv' hι' hQ'eq hPQ hcover fun k r hr hr' => ?_
  exact not_hasPotentials_of_fibred hP F.disjoint_region inter_subset_right hQ'c
    (fun r => (B.at_point r.2).1) hinv' hι' hfree' hQ'eq hPQ hcover hr hr' hpot

end Filling

end NormalSurfaces
