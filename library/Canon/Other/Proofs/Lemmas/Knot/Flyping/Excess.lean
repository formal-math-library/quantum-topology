import Canon.Other.Proofs.Lemmas.Knot.Flyping.PotentialSpace
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The excess of a state is less than the number of black faces

Weights of the curves of both spheres with potentials are mapped to their differences along the
chords in black faces and to the difference of the potentials on each black face. A kernel
element gives a functional on the differences along chords that vanishes on all of them, and
apart from these functionals the kernel has one dimension for the link, two for each class off the
link and one more. So the excess is less than the number of black faces, and in the case of
equality every function of the black faces is the difference of two matched potentials.

## Main results

* `Canon.Flyping.State.exists_hole_eq`
-/

namespace Canon.Flyping.State

open Module Finset

variable {C : Type*} {F : Frame C} [Fintype C] {S : State F} {K : Type*} [Field K]
  {ε : S.Gap → K} {x x' : S.TopPoint → K} {y y' : S.Point → K} {h h' : S.Gap → K}

omit [Fintype C] in
/-- Potentials that agree along the chords in black faces and at one gap of each black face are
matched. -/
theorem isMatched_of_corner (hx : S.IsTopPotential ε x h) (hy : S.IsBottomPotential ε y h')
    (hxy : ∀ p, x (S.holeTop p) = y (.inl (S.holeBottom p)))
    (h0 : ∀ r : F.BlackFace, h (.corner r.out 0) =
      S.bottomHole (S.bandJump ε y) h' (.corner r.out 0)) : S.IsMatched ε x y h h' := by
  refine ⟨hx, hy, hxy, fun g hg => ?_⟩
  obtain ⟨hc, hb, hk⟩ := hx.sub_bottomHole hy hxy
  have key : ∀ k, h (.corner k 0) - S.bottomHole (S.bandJump ε y) h' (.corner k 0) = 0 :=
    fun k => (hk k (F.blackFace k).out (Quotient.out_eq _).symm).trans (sub_eq_zero.2 (h0 _))
  rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
  · exact sub_eq_zero.1 ((hc k i).trans (key k))
  · exact hg.elim
  · exact sub_eq_zero.1 ((hb e i).trans (key e))

/-- The functional of a kernel element at a point of a black face. -/
def chordWeight (ε : S.Gap → K) (x : S.TopPoint → K) (y : S.Point → K) (p : S.HoleItem) : K :=
  ε (S.holeBefore p) * (x (S.holeTop p) - y (.inl (S.holeTop p)))

/-- The functional of a kernel element vanishes on the differences along chords of all weights. -/
theorem IsMatched.sum_chordWeight_eq_zero (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (hm : S.IsMatched ε x y h h') (hx' : ∀ a b, S.TopStep (.inl a) (.inl b) → x' a = x' b)
    (hy' : ∀ a b, S.BottomStep a b → y' a = y' b) :
    ∑ p, chordWeight ε x y p * (x' (S.holeTop p) - y' (.inl (S.holeBottom p))) = 0 := by
  classical
  let d : S.FaceItem → K := fun q =>
    ε (S.faceBefore q) * (x (.inl q) - y (.inl (.inl q)))
  have hzero : ∀ z : S.FaceItem → K, (∀ q, z (S.faceMate q) = z q) →
      ∑ v : S.Event, d (.inr v) * z (.inr v) = 0 := by
    intro z hz
    have hall : ∑ q, d q * z q = 0 :=
      Finset.sum_involution (fun q _ => S.faceMate q)
        (fun q _ => by
          simp only [d, hε.faceMate, hz,
            hm.top.step (.inl (S.faceMate q)) (.inl q)
              (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩),
            hm.bottom.step (.inl (.inl (S.faceMate q))) (.inl (.inl q))
              (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)]
          ring)
        (fun q _ _ => S.faceMate_ne q) (fun q _ => Finset.mem_univ _)
        (fun q _ => S.faceMate_mate q)
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun e _ => ?_, zero_add] at hall
    · exact hall
    · simp only [d, hm.eq_at_endpoint hS hε e, sub_self, mul_zero, zero_mul]
  have h1 := hzero (fun q => x' (.inl q)) fun q =>
    hx' _ _ (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)
  have h2 := hzero (fun q => y' (.inl (.inl q))) fun q =>
    hy' _ _ (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)
  have hl : ∀ l, chordWeight ε x y (.inl l) = 0 := fun l => by
    simp only [chordWeight, Marks.holeTop, Sum.elim_inl]
    rw [show x (.inr l) = y (.inl (.inr l)) from hm.weight (.inl l), sub_self, mul_zero]
  have hv : ∀ v : S.Event, chordWeight ε x y (.inr v) = -d (.inr v) := fun v => by
    simp only [chordWeight, d, Marks.holeTop, Sum.elim_inr, Marks.holeBefore, Marks.faceBefore,
      hε.corner_succ]
    ring
  have hflip : ∀ v : S.Event, d (.inr (S.eventFlip v)) = d (.inr v) := fun v => by
    have e1 : y (.inl (.inl (.inr (S.eventFlip v)))) = x (.inl (.inr v)) :=
      (hm.weight (.inr v)).symm
    have e2 := hm.weight (.inr (S.eventFlip v))
    simp only [Marks.holeTop, Marks.holeBottom, Sum.elim_inr, S.eventFlip_eventFlip] at e2
    simp only [d, hε.eventFlip, e1, e2]
    ring
  have h3 : ∑ v : S.Event, d (.inr v) * y' (.inl (.inl (.inr (S.eventFlip v)))) = 0 := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm S.eventFlip S.eventFlip_eventFlip)]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h2
    show d (.inr (S.eventFlip v)) *
        y' (.inl (.inl (.inr (S.eventFlip (S.eventFlip v))))) = _
    rw [hflip, S.eventFlip_eventFlip]
  rw [Fintype.sum_sum_type]
  simp only [hl, zero_mul, Finset.sum_const_zero, zero_add, hv, Marks.holeTop, Marks.holeBottom,
    Sum.elim_inr, mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1, h3,
    neg_zero, sub_self]

/-- The difference of the two weights at a point. -/
def discrepancy (x : S.TopPoint → K) (y : S.Point → K) : S.Point → K :=
  Sum.elim (fun a => x a - y (.inl a)) 0

/-- In matched weights there is no discrepancy on or next to the link. -/
theorem IsMatched.discrepancy_eq_zero (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (hm : S.IsMatched ε x y h h') {a : S.Point} (ha : S.IsBoundaryPoint a) :
    discrepancy x y a = 0 := by
  rcases a with ((e | v) | l) | c
  · exact sub_eq_zero.2 (hm.eq_at_endpoint hS hε e)
  · exact ha.elim
  · exact sub_eq_zero.2 (hm.weight (.inl l))
  · rfl

/-- When the functional of matched weights is zero, to have a given weight in the lower sphere and
no discrepancy is passed on within each component. -/
theorem IsMatched.state_iff (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (hε : S.IsSign ε) (hm : S.IsMatched ε x y h h')
    (hw : ∀ p, chordWeight ε x y p + chordWeight ε x y (S.holeMate p) = 0) (c : K) {a b : S.Point}
    (hab : S.AnyStep a b ∨ (S.ReachesLink a ∧ S.ReachesLink b)) :
    discrepancy x y a = 0 ∧ y a = c ↔ discrepancy x y b = 0 ∧ y b = c := by
  have hεne : ∀ g, ε g ≠ 0 := fun g h0 => by simpa [h0] using hε.mul_self g
  let δ : S.Point → K := Sum.elim (fun a => x a - y (.inl a)) 0
  have hbd : ∀ a, S.IsBoundaryPoint a → δ a = 0 := fun a ha => hm.discrepancy_eq_zero hS hε ha
  have hflip : ∀ v, y (.inl (.inl (.inr (S.eventFlip v)))) = x (.inl (.inr v)) := fun v =>
    (hm.weight (.inr v)).symm
  have hflip' : ∀ v, x (.inl (.inr (S.eventFlip v))) = y (.inl (.inl (.inr v))) := fun v => by
    have h := hm.weight (.inr (S.eventFlip v))
    simp only [Marks.holeTop, Marks.holeBottom, Sum.elim_inr, S.eventFlip_eventFlip] at h
    exact h
  have hmate : ∀ p, δ (.inl (S.holeTop (S.holeMate p))) = δ (.inl (S.holeTop p)) := by
    intro p
    have h := hw p
    simp only [chordWeight, hε.holeMate] at h
    simp only [δ, Sum.elim_inl]
    exact (mul_left_cancel₀ (hεne (S.holeBefore p)) (sub_eq_zero.1 (by linear_combination h))).symm
  have hlink : ∀ {u v}, S.TopLink u v ∨ S.BottomLink u v → δ u = 0 ∧ δ v = 0 := by
    have hlist : ∀ e i, S.IsBoundaryPoint (S.listPoint e i) := fun e i => by
      simp only [Marks.listPoint]
      split_ifs <;> trivial
    have hlast : ∀ e, S.IsBoundaryPoint (S.lastPoint e) := fun e => by
      by_cases h0 : S.listLength e = 0
      · rw [Marks.lastPoint, dif_pos h0]
        trivial
      · rw [Marks.lastPoint, dif_neg h0]
        exact hlist _ _
    rintro u v ((⟨l, hl⟩ | ⟨c, hc⟩) | (⟨l, hl⟩ | ⟨c, hc⟩ | ⟨k, hk⟩))
    exacts [⟨hbd _ trivial, hbd _ (hlist _ _)⟩,
      ⟨hbd _ (isBoundaryPoint_firstPoint _), hbd _ (isBoundaryPoint_firstPoint _)⟩,
      ⟨hbd _ trivial, hbd _ (hlist _ _)⟩, ⟨hbd _ (hlast _), hbd _ (hlast _)⟩,
      ⟨hbd _ (hlast _), hbd _ trivial⟩]
  have htop : ∀ {u v}, S.TopStep u v → y u = y v ∧ δ u = δ v := by
    intro u v huv
    obtain ⟨u', v', rfl, rfl⟩ := exists_inl_of_topStep huv
    have hx := hm.top.step u' v' huv
    suffices hd : δ (.inl u') = δ (.inl v') from
      ⟨by simp only [δ, Sum.elim_inl] at hd; linear_combination hx - hd, hd⟩
    rcases huv with ⟨p, hp, hp'⟩ | hl | ⟨p, hp, hp'⟩
    · simp only [δ, Sum.elim_inl, hx, hm.bottom.step (.inl u') (.inl v') (.inl ⟨p, hp, hp'⟩)]
    · rw [(hlink (.inl hl)).1, (hlink (.inl hl)).2]
    · rw [hp, hp']
      exact (hmate p).symm
  have hbot : ∀ {u v}, S.BottomStep u v → y u = y v ∧ δ u = δ v := by
    intro u v huv
    refine ⟨hm.bottom.step u v huv, ?_⟩
    rcases huv with ⟨p, rfl, rfl⟩ | hl | ⟨p, rfl, rfl⟩
    · exact (htop (.inl ⟨p, rfl, rfl⟩)).2
    · rw [(hlink (.inr hl)).1, (hlink (.inr hl)).2]
    · have key : ∀ q, δ (.inl (S.holeBottom q)) = -δ (.inl (S.holeTop q)) := by
        rintro (l | v)
        · show δ (.inl (.inr l)) = -δ (.inl (.inr l))
          rw [hbd (.inl (.inr l)) trivial, neg_zero]
        · simp only [δ, Marks.holeBottom, Marks.holeTop, Sum.elim_inl, Sum.elim_inr, hflip, hflip']
          ring
      rw [key, key, hmate]
  have hQ : ∀ c u v, S.AnyStep u v → (δ u = 0 ∧ y u = c ↔ δ v = 0 ∧ y v = c) := by
    rintro c u v (huv | huv | ⟨v', rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := htop huv
      simp only [h1, h2]
    · obtain ⟨h1, h2⟩ := hbot huv
      simp only [h1, h2]
    · simp only [δ, Sum.elim_inl, hflip, hflip']
      refine ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
      · linear_combination -h1
      · linear_combination h1 + h2
      · linear_combination -h1
      · linear_combination h1 + h2
  rcases hab with hab | ⟨⟨a', ha', ha⟩, ⟨b', hb', hb⟩⟩
  · exact hQ c a b hab
  · let Q : S.Point → Prop := fun u => δ u = 0 ∧ y u = y a'
    have hQband : ∀ c (hc : S.band c = true),
        Q (.inr ⟨(c, false), hc⟩) ↔ Q (.inr ⟨(c, true), hc⟩) := by
      intro c hc
      have h1 : h (.corner (c, false) 0) = h' (.corner (c, true) 0) -
          ε (.corner (c, false) 0) * y (.inr ⟨(c, false), hc⟩) := by
        have := hm.gap (.corner (c, false) 0) trivial
        simp only [Marks.bottomHole, dif_pos hc, bandJump] at this
        exact this
      have h2 : h (.corner (c, true) 0) = h' (.corner (c, false) 0) -
          ε (.corner (c, true) 0) * y (.inr ⟨(c, true), hc⟩) := by
        have := hm.gap (.corner (c, true) 0) trivial
        simp only [Marks.bottomHole, dif_pos hc, bandJump] at this
        exact this
      have e1 : h (.corner (c, true) 0) = h (.corner (c, false) 0) :=
        hm.top.corner_band (k := (c, false)) hc
      have e2 : h' (.corner (c, true) 0) = h' (.corner (c, false) 0) :=
        hm.bottom.corner_band hε (k := (c, false)) hc
      have e3 : ε (.corner (c, true) 0) = ε (.corner (c, false) 0) :=
        hε.corner_flip_band (k := (c, false)) hc
      rw [e3, e1] at h2
      rw [e2] at h1
      have : y (.inr ⟨(c, false), hc⟩) = y (.inr ⟨(c, true), hc⟩) :=
        mul_left_cancel₀ (hεne (.corner (c, false) 0)) (by linear_combination h1 - h2)
      simp only [Q, δ, Sum.elim_inr, Pi.zero_apply, this]
    have hcl : ∀ {u v}, Relation.EqvGen S.AnyStep u v → (Q u ↔ Q v) := fun {u v} huv =>
      Eq.to_iff (congrArg (Quot.lift Q fun u v h => propext (hQ (y a') u v h))
        (Quot.eqvGen_sound huv))
    have hb'' := (boundary_invariant hF hS (hQ (y a')) hQband ha' hb').1 ⟨hbd _ ha', rfl⟩
    obtain ⟨ha0, ha1⟩ := (hcl ha).2 ⟨hbd _ ha', rfl⟩
    obtain ⟨hb0, hb1⟩ := (hcl hb).2 hb''
    show δ a = 0 ∧ y a = c ↔ δ b = 0 ∧ y b = c
    rw [ha0, ha1, hb0, hb1]

/-- The excess is less than the number of black faces, and if it is not smaller than that
number less one, then every function of the black faces is the difference of matched weights. -/
theorem excess_bound_and_exists (hF : F.IsSpherical) (hS : S.IsNonCrossing) (hε : S.IsSign ε) :
    S.excess + 1 ≤ F.numBlack ∧ ((F.numBlack : ℤ) ≤ S.excess + 1 → ∀ d : F.BlackFace → K,
      ∃ x y h h', S.IsTopPotential ε x h ∧ S.IsBottomPotential ε y h' ∧
        (∀ p, x (S.holeTop p) = y (.inl (S.holeBottom p))) ∧
          ∀ k, h (.corner k 0) - S.bottomHole (S.bandJump ε y) h' (.corner k 0) =
            d (F.blackFace k)) := by
  classical
  obtain ⟨half, hhalf, hcard⟩ := exists_half S.holeMate S.holeMate_mate S.holeMate_ne
  let P := S.potentialSpace ε
  let Φ : P →ₗ[K] (half → K) × (F.BlackFace → K) :=
    { toFun := fun q => (fun p => q.1.1 (S.holeTop p.1) - q.1.2.1 (.inl (S.holeBottom p.1)),
        fun r => q.1.2.2.1 (.corner r.out 0) -
          S.bottomHole (S.bandJump ε q.1.2.1) q.1.2.2.2 (.corner r.out 0))
      map_add' := fun q q' => by
        refine Prod.ext (funext fun p => ?_) (funext fun r => ?_)
        · simp; ring
        · simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, bottomHole_add]
          ring
      map_smul' := fun c q => by
        refine Prod.ext (funext fun p => ?_) (funext fun r => ?_)
        · simp; ring
        · simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            bottomHole_smul, RingHom.id_apply]
          ring }
  have hweight : ∀ q : P, (Φ q).1 = 0 →
      ∀ p, q.1.1 (S.holeTop p) = q.1.2.1 (.inl (S.holeBottom p)) := by
    intro q hq p
    rcases hhalf p with hp | hp
    · exact sub_eq_zero.1 (congrFun hq ⟨p, hp⟩)
    · have h : q.1.1 (S.holeTop (S.holeMate p)) = q.1.2.1 (.inl (S.holeBottom (S.holeMate p))) :=
        sub_eq_zero.1 (congrFun hq ⟨_, hp⟩)
      rw [q.2.1.step _ _ (.inr (.inr ⟨p, rfl, rfl⟩)),
        q.2.2.step _ _ (.inr (.inr ⟨p, rfl, rfl⟩))]
      exact h
  have hmatched : ∀ q : LinearMap.ker Φ,
      S.IsMatched ε q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 := fun q =>
    isMatched_of_corner q.1.2.1 q.1.2.2 (hweight q.1 (congrArg Prod.fst q.2))
      fun r => sub_eq_zero.1 (congrFun (congrArg Prod.snd q.2) r)
  let _ : AddCommGroup (LinearMap.ker Φ) := Submodule.addCommGroup _
  let ω : LinearMap.ker Φ →ₗ[K] half → K :=
    { toFun := fun q p => chordWeight ε q.1.1.1 q.1.1.2.1 p.1 +
        chordWeight ε q.1.1.1 q.1.1.2.1 (S.holeMate p.1)
      map_add' := fun q q' => funext fun p => by simp [chordWeight]; ring
      map_smul' := fun c q => funext fun p => by simp [chordWeight]; ring }
  let Y := LinearMap.range ω
  let rC : S.Point → S.Point → Prop := fun a b =>
    S.AnyStep a b ∨ (S.ReachesLink a ∧ S.ReachesLink b)
  let Q := Quotient (Relation.EqvGen.setoid rC)
  have := Fintype.ofFinite Q
  obtain ⟨k₀⟩ := hF.nonempty
  let link : Q := Quotient.mk _ (S.firstPoint k₀)
  let ev : LinearMap.ker ω →ₗ[K] (Q → K) × ({c : Q // c ≠ link} → K) × K :=
    { toFun := fun q => (fun c => q.1.1.1.2.1 c.out,
        fun c => discrepancy q.1.1.1.1 q.1.1.1.2.1 c.1.out, q.1.1.1.2.2.1 (.corner k₀ 0))
      map_add' := fun q q' => by
        refine Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl)
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rcases (Quotient.out c.1) with a | a <;> simp [discrepancy]
        ring
      map_smul' := fun r q => by
        refine Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl)
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply]
        rcases (Quotient.out c.1) with a | a <;> simp [discrepancy]
        ring }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q, hq⟩ hq0
    have hm := hmatched q
    have hw : ∀ p, chordWeight ε q.1.1.1 q.1.1.2.1 p +
        chordWeight ε q.1.1.1 q.1.1.2.1 (S.holeMate p) = 0 := by
      intro p
      rcases hhalf p with hp | hp
      · exact congrFun (LinearMap.mem_ker.1 hq) ⟨p, hp⟩
      · have h := congrFun (LinearMap.mem_ker.1 hq) ⟨_, hp⟩
        simp only [ω, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, S.holeMate_mate] at h
        linear_combination h
    let Z : S.Point → Prop := fun a =>
      discrepancy q.1.1.1 q.1.1.2.1 a = 0 ∧ q.1.1.2.1 a = 0
    have hiff : ∀ {a b}, (Quotient.mk _ a : Q) = Quotient.mk _ b → (Z a ↔ Z b) :=
      fun {a b} hab => Eq.to_iff (congrArg
        (Quot.lift Z fun u v huv => propext (hm.state_iff hF hS hε hw 0 huv))
        (Quot.eqvGen_sound (Quotient.exact hab)))
    have hout : ∀ c : Q, q.1.1.2.1 c.out = 0 := fun c => congrFun (congrArg Prod.fst hq0) c
    have hZ : ∀ a, Z a := fun a => by
      by_cases hc : (Quotient.mk _ a : Q) = link
      · refine (hiff hc).2 ⟨hm.discrepancy_eq_zero hS hε (isBoundaryPoint_firstPoint k₀), ?_⟩
        let Z' : S.Point → Prop := fun b => discrepancy q.1.1.1 q.1.1.2.1 b = 0 ∧
          q.1.1.2.1 b = q.1.1.2.1 (S.firstPoint k₀)
        have h1 : Z' (S.firstPoint k₀) = Z' link.out := congrArg
          (Quot.lift Z' fun u v huv => propext (hm.state_iff hF hS hε hw _ huv))
          (Quot.eqvGen_sound (Quotient.exact (Quotient.out_eq link).symm))
        have h2 : Z' link.out :=
          h1.mp ⟨hm.discrepancy_eq_zero hS hε (isBoundaryPoint_firstPoint k₀), rfl⟩
        exact h2.2.symm.trans (hout link)
      · exact (hiff (Quotient.out_eq (Quotient.mk _ a)).symm).2
          ⟨congrFun (congrArg (fun z => z.2.1) hq0) ⟨_, hc⟩, hout _⟩
    have hy : q.1.1.2.1 = 0 := funext fun a => (hZ a).2
    have hx : q.1.1.1 = 0 := funext fun a => by
      rcases a with (e | v) | l
      · rw [hm.eq_at_endpoint hS hε e, hy]; rfl
      · refine (hm.weight (.inr v)).trans ?_
        rw [hy]; rfl
      · refine (hm.weight (.inl l)).trans ?_
        rw [hy]; rfl
    have htop : ∀ g, q.1.1.2.2.1 g = 0 := fun g => by
      have h := hm.top
      rw [hx] at h
      exact (h.const hF g (.corner k₀ 0)).trans (congrArg (fun z => z.2.2) hq0)
    have hbot : ∀ g, q.1.1.2.2.2 g = 0 := fun g => by
      have h := hm.bottom
      rw [hy] at h
      refine (h.const hF g (.corner (k₀.1, !k₀.2) 0)).trans ?_
      have h0 := hm.gap (.corner k₀ 0) trivial
      simp [Marks.bottomHole, bandJump, hy, htop] at h0
      exact h0.symm
    exact Subtype.ext (Subtype.ext (Subtype.ext
      (Prod.ext hx (Prod.ext hy (Prod.ext (funext htop) (funext hbot))))))
  let Θ : (half → K) →ₗ[K] Dual K Y :=
    Y.dualRestrict ∘ₗ (dotProductEquiv K half).toLinearMap
  have hΘ : Function.Surjective Θ :=
    Subspace.dualRestrict_surjective.comp (dotProductEquiv K half).surjective
  let Θ' : (half → K) × (F.BlackFace → K) →ₗ[K] Dual K Y := Θ ∘ₗ LinearMap.fst K _ _
  have hΘ' : Function.Surjective Θ' := hΘ.comp Prod.fst_surjective
  have hle : LinearMap.range Φ ≤ LinearMap.ker Θ' := by
    rintro _ ⟨q, rfl⟩
    refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    obtain ⟨u, hu⟩ := w.2
    have hsum := (hmatched u).sum_chordWeight_eq_zero hS hε q.2.1.step q.2.2.step
    let c : S.HoleItem → K := fun p => q.1.1 (S.holeTop p) - q.1.2.1 (.inl (S.holeBottom p))
    let g : S.HoleItem → K := fun p => chordWeight ε u.1.1.1 u.1.1.2.1 p
    show ∑ p : half, c p.1 * (w : half → K) p = 0
    rw [← hu]
    refine Eq.trans ?_ hsum
    show ∑ p : half, c p.1 * (g p.1 + g (S.holeMate p.1)) = ∑ p, g p * c p
    have hc : ∀ p, c (S.holeMate p) = c p := fun p => by
      simp only [c]
      rw [q.2.1.step _ _ (.inr (.inr ⟨p, rfl, rfl⟩)),
        q.2.2.step (.inl (S.holeBottom p)) (.inl (S.holeBottom (S.holeMate p)))
          (.inr (.inr ⟨p, rfl, rfl⟩))]
    rw [Finset.sum_coe_sort half fun p => c p * (g p + g (S.holeMate p))]
    exact (sum_half S.holeMate S.holeMate_mate hhalf hcard c g hc).symm
  have h1 : finrank K (LinearMap.range Φ) + finrank K (LinearMap.ker Φ) = finrank K P :=
    LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : finrank K Y + finrank K (LinearMap.ker ω) = finrank K (LinearMap.ker Φ) :=
    LinearMap.finrank_range_add_finrank_ker ω
  have h3 := LinearMap.finrank_le_finrank_of_injective hev
  have h4 := LinearMap.finrank_range_add_finrank_ker Θ'
  have h5 := Submodule.finrank_mono hle
  have h6 : S.numTop + S.numBottom + 2 ≤ finrank K P := curves_add_two_le_finrank hF hε
  rw [LinearMap.range_eq_top.2 hΘ', finrank_top, Subspace.dual_finrank_eq] at h4
  simp only [finrank_prod, finrank_fintype_fun_eq_card, finrank_self, Fintype.card_coe] at h3 h4
  have e1 : S.numComponents = 2 * Fintype.card Q - 1 :=
    congrArg (2 * · - 1) Nat.card_eq_fintype_card
  have e4 : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.2 ⟨link⟩
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h3
  have e2 : F.numBlack = Fintype.card F.BlackFace := Nat.card_eq_fintype_card
  have e3 : Nat.card S.HoleItem = 2 * half.card := by rw [Nat.card_eq_fintype_card, hcard]
  refine ⟨by simp only [excess, e3]; omega, fun he d => ?_⟩
  have heq : LinearMap.range Φ = LinearMap.ker Θ' :=
    Submodule.eq_of_le_of_finrank_le hle (by simp only [excess, e3] at he; omega)
  obtain ⟨q, hq⟩ : ((0 : half → K), d) ∈ LinearMap.range Φ := by
    rw [heq]
    exact LinearMap.mem_ker.2 (map_zero Θ)
  have hxy := hweight q (congrArg Prod.fst hq)
  obtain ⟨-, -, hk⟩ := q.2.1.sub_bottomHole q.2.2 hxy
  refine ⟨_, _, _, _, q.2.1, q.2.2, hxy, fun k => ?_⟩
  exact (hk k (F.blackFace k).out (Quotient.out_eq _).symm).trans
    (congrFun (congrArg Prod.snd hq) (F.blackFace k))

/-- When the excess is as large as it can be, every function of the black faces is the difference
of potentials whose weights agree along the chords in black faces. -/
theorem exists_hole_eq (hF : F.IsSpherical) (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) (d : F.BlackFace → K) :
    ∃ x y h h', S.IsTopPotential ε x h ∧ S.IsBottomPotential ε y h' ∧
      (∀ p, x (S.holeTop p) = y (.inl (S.holeBottom p))) ∧
        ∀ k, h (.corner k 0) - S.bottomHole (S.bandJump ε y) h' (.corner k 0) =
          d (F.blackFace k) :=
  (excess_bound_and_exists hF hS hε).2 (by omega) d

end Canon.Flyping.State
