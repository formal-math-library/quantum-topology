/-
Absorbing cylinders and pairings into surface data.
-/
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep
import Canon.Lemmas.OpenClosedTFT.Data.DisjointUnion
import Canon.Lemmas.OpenClosedTFT.Data.Word

/-!
# Absorbing a wiring

A wiring is a datum of annuli and strips only, so that its pieces come in pairs.  When a surface
with pieces `C₁ ⊕ C₂` is glued along `C₂` to a wiring on `C₂ ⊕ C₃` every piece of `C₃` of which
is paired with one of `C₂`, the result is the surface glued to itself along the pairs of the
wiring inside `C₂`, the other pieces of `C₂` taking the names of their partners in `C₃`.

## Main definitions and results

* `OpenClosedTFT.SurfaceDatum.IsWiring`: annuli and strips only.
* `OpenClosedTFT.SurfaceDatum.IsContraction.of_wiring`: absorbing a wiring.
* `OpenClosedTFT.SurfaceDatum.IsContraction.of_relabel`: renaming a datum which is contracted.
* `OpenClosedTFT.SurfaceDatum.isContraction_cylinderDatum`: cylinders rename the pieces.
-/

open Set Equiv Equiv.Perm Function

namespace OpenClosedTFT.SurfaceDatum

variable {γ γ' γ'' α α' α'' : Type}

/-- Isomorphic data have components of the same Euler characteristics. -/
theorem Iso.eulerChar_eq {d e : SurfaceDatum.{0, 0, 0} γ α} (x : Iso d e) (p : d.Comp) :
    e.eulerChar (x.compEquiv p) = d.eulerChar p := by
  unfold eulerChar boundaryCount
  rw [x.genus_eq, x.windows_eq, ← x.succ_eq,
    show e.circ ⁻¹' {x.compEquiv p} = d.circ ⁻¹' {p} from ext fun c => by simp [← x.circ_eq c],
    show e.intv ⁻¹' {x.compEquiv p} = d.intv ⁻¹' {p} from ext fun a => by simp [← x.intv_eq a]]

/-- The datum `w` consists of annuli and strips, the annuli pairing the circles by `u` and the
strips the intervals by the successor. -/
structure IsWiring (w : SurfaceDatum.{0, 0, 0} γ α) (u : Perm γ) : Prop where
  /-- There are no windows. -/
  windows_eq : ∀ p, w.windows p = 0
  /-- All components have genus zero. -/
  genus_eq : ∀ p, w.genus p = 0
  /-- Two circles lie on one annulus exactly when they are paired. -/
  circ_eq_iff : ∀ x y, w.circ x = w.circ y ↔ y = x ∨ y = u x
  /-- Two intervals lie on one strip exactly when they are paired. -/
  intv_eq_iff : ∀ x y, w.intv x = w.intv y ↔ y = x ∨ y = w.succ x
  /-- No circle is paired with itself. -/
  apply_ne : ∀ x, u x ≠ x
  /-- No interval is paired with itself. -/
  succ_ne : ∀ x, w.succ x ≠ x
  /-- Annuli are not strips. -/
  circ_ne_intv : ∀ x a, w.circ x ≠ w.intv a
  /-- Every component is an annulus or a strip. -/
  exists_piece : ∀ p, (∃ x, w.circ x = p) ∨ ∃ a, w.intv a = p

namespace IsWiring

variable {w : SurfaceDatum.{0, 0, 0} γ α} {u : Perm γ} (hw : w.IsWiring u)
include hw

/-- The pairing of the circles is an involution. -/
theorem involutive : Involutive u := fun x =>
  (((hw.circ_eq_iff (u x) x).1 ((hw.circ_eq_iff x (u x)).2 (.inr rfl)).symm).resolve_left
    fun h => hw.apply_ne x h.symm).symm

/-- The pairing of the intervals is an involution. -/
theorem involutive_succ : Involutive w.succ := fun x =>
  (((hw.intv_eq_iff (w.succ x) x).1 (w.intv_succ x)).resolve_left
    fun h => hw.succ_ne x h.symm).symm

/-- Annuli have Euler characteristic zero and strips one. -/
theorem two_mul_eulerChar (p : w.Comp) :
    2 * w.eulerChar p = ((w.intv ⁻¹' {p}).ncard : ℤ) := by
  unfold eulerChar boundaryCount
  rw [hw.genus_eq, hw.windows_eq]
  rcases hw.exists_piece p with ⟨x, rfl⟩ | ⟨a, rfl⟩
  · rw [show w.intv ⁻¹' {w.circ x} = ∅ from
        eq_empty_of_forall_notMem fun a ha => hw.circ_ne_intv x a (Eq.symm ha),
      show w.circ ⁻¹' {w.circ x} = {x, u x} from ext fun y => by simp [eq_comm, hw.circ_eq_iff],
      ncard_pair (hw.apply_ne x).symm, cycleCount, image_empty, ncard_empty]
    norm_num
  · have hpair : w.intv ⁻¹' {w.intv a} = {a, w.succ a} :=
      ext fun y => by simp [eq_comm, hw.intv_eq_iff]
    rw [show w.circ ⁻¹' {w.intv a} = ∅ from
        eq_empty_of_forall_notMem fun x hx => hw.circ_ne_intv x a hx,
      hpair, ncard_empty, ncard_pair (hw.succ_ne a).symm, cycleCount, image_pair,
      show Quotient.mk (SameCycle.setoid w.succ) (w.succ a) = Quotient.mk _ a from
        Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl w.succ a)), pair_eq_singleton,
      ncard_singleton]
    norm_num

end IsWiring

/-- The sum over a fibre of two maps on a disjoint union. -/
private theorem finsum_fibre_sum {A B E M : Type*} [Finite A] [Finite B] [AddCommMonoid M]
    (f : A ⊕ B → M) (q : A ⊕ B → E) (p : E) :
    (∑ᶠ x ∈ q ⁻¹' {p}, f x) = (∑ᶠ a ∈ (q ∘ Sum.inl) ⁻¹' {p}, f (Sum.inl a)) +
      ∑ᶠ b ∈ (q ∘ Sum.inr) ⁻¹' {p}, f (Sum.inr b) := by
  have h : q ⁻¹' {p} =
      Sum.inl '' ((q ∘ Sum.inl) ⁻¹' {p}) ∪ Sum.inr '' ((q ∘ Sum.inr) ⁻¹' {p}) := by
    ext (a | b) <;> simp
  rw [h, finsum_mem_union (disjoint_left.2 ?_) (toFinite _) (toFinite _),
    finsum_mem_image Sum.inl_injective.injOn, finsum_mem_image Sum.inr_injective.injOn]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
  exact Sum.inr_ne_inl h

/-- A number which is the size of every fibre sums to the size of their union. -/
private theorem finsum_ncard_fibre {A B : Type*} [Finite A] [Finite B] (f : B → A) (s : Set A) :
    (∑ᶠ a ∈ s, ((f ⁻¹' {a}).ncard : ℤ)) = ((f ⁻¹' s).ncard : ℤ) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [finsum_mem_eq_toFinset_sum, ncard_eq_toFinset_card',
    Finset.card_eq_sum_card_fiberwise (f := f) (t := s.toFinset) fun b hb => by simpa using hb,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ncard_eq_toFinset_card']
  congr 2
  ext b
  simp only [mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_filter]
  exact ⟨fun hb => ⟨by rw [hb]; simpa using ha, hb⟩, fun hb => hb.2⟩

section Absorb

variable {C₁ C₂ C₃ I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
  {d : SurfaceDatum.{0, 0, 0} (C₁ ⊕ C₂) (I₁ ⊕ I₂)}
  {w : SurfaceDatum.{0, 0, 0} (C₂ ⊕ C₃) (I₂ ⊕ I₃)} {u : Perm (C₂ ⊕ C₃)}
  {e : SurfaceDatum.{0, 0, 0} (C₁ ⊕ C₃) (I₁ ⊕ I₃)} {gc : Perm (C₁ ⊕ C₂)} {ga : Perm (I₁ ⊕ I₂)}
  {bc : C₃ → C₂} {ba : I₃ → I₂}

/-- **Absorbing a wiring.** -/
theorem IsContraction.of_wiring (hw : w.IsWiring u) (hbc : ∀ c, u (Sum.inr c) = Sum.inl (bc c))
    (hba : ∀ c, w.succ (Sum.inr c) = Sum.inl (ba c))
    (hgc : ∀ b b', u (Sum.inl b) = Sum.inl b' → gc (Sum.inr b) = Sum.inr b')
    (hga : ∀ b b', w.succ (Sum.inl b) = Sum.inl b' → ga (Sum.inr b) = Sum.inr b')
    (h : d.IsContraction e gc ga (Sum.map id bc) (Sum.map id ba)) :
    (d.disjointUnion w).IsContraction e (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃)
      (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr) := by
  obtain ⟨q, hq, hqc, hqa, hker, hp⟩ := h.exists_merge
  set D := d.disjointUnion w with hD
  set g := D.succ * middleSwap I₁ I₂ I₃ with hg
  set T := d.succ * ga with hT
  -- the pieces which are fixed by the induced pairings
  have hu := hw.involutive
  have hv := hw.involutive_succ
  have hc₁ : ∀ i, gc (Sum.inl i) = Sum.inl i := fun i =>
    (Set.ext_iff.1 h.range_circles _).1 ⟨Sum.inl i, rfl⟩
  have ha₁ : ∀ i, ga (Sum.inl i) = Sum.inl i := fun i =>
    (Set.ext_iff.1 h.range_intervals _).1 ⟨Sum.inl i, rfl⟩
  have hc₃ : ∀ b c, u (Sum.inl b) = Sum.inr c → bc c = b ∧ gc (Sum.inr b) = Sum.inr b := by
    intro b c hb
    have : bc c = b := Sum.inl_injective ((hbc c).symm.trans (hb ▸ hu (Sum.inl b)))
    exact ⟨this, this ▸ (Set.ext_iff.1 h.range_circles _).1 ⟨Sum.inr c, rfl⟩⟩
  have ha₃ : ∀ b c, w.succ (Sum.inl b) = Sum.inr c → ba c = b ∧ ga (Sum.inr b) = Sum.inr b := by
    intro b c hb
    have : ba c = b := Sum.inl_injective ((hba c).symm.trans (hb ▸ hv (Sum.inl b)))
    exact ⟨this, this ▸ (Set.ext_iff.1 h.range_intervals _).1 ⟨Sum.inr c, rfl⟩⟩
  -- the representative of an interval of `d` among the intervals of the union
  let ι : I₁ ⊕ I₂ → (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃) := Sum.elim (fun i => .inl (.inl i)) fun b =>
    Sum.elim (fun _ => .inl (.inr b)) (fun c => .inr (.inr c)) (w.succ (Sum.inl b))
  have hι₀ : ∀ b b', w.succ (Sum.inl b) = Sum.inl b' → ι (Sum.inr b) = .inl (.inr b) :=
    fun b b' hb => by simp [ι, hb]
  have hι₃ : ∀ b c, w.succ (Sum.inl b) = Sum.inr c → ι (Sum.inr b) = .inr (.inr c) :=
    fun b c hb => by simp [ι, hb]
  have hιia : ι ∘ Sum.map id ba = Sum.map Sum.inl Sum.inr := by
    funext x
    rcases x with i | c
    · rfl
    · exact hι₃ _ c (by rw [← hba, hv])
  have hιinj : Injective ι := by
    rintro (i | b) (i' | b') he
    · exact congrArg Sum.inl (by simpa [ι] using he)
    · rcases hb : w.succ (Sum.inl b') with x | c <;> simp [ι, hb] at he
    · rcases hb : w.succ (Sum.inl b) with x | c <;> simp [ι, hb] at he
    · rcases hb : w.succ (Sum.inl b) with x | c <;>
        rcases hb' : w.succ (Sum.inl b') with x' | c' <;> simp [ι, hb, hb'] at he
      · rw [he]
      · subst he
        rw [Sum.inl_injective (w.succ.injective (hb.trans hb'.symm))]
  have hnot₀ : ∀ b c, w.succ (Sum.inl b) = Sum.inr c →
      (.inl (.inr b) : (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃)) ∉ range ι := by
    rintro b c hb ⟨i | b', he⟩
    · simp [ι] at he
    · rcases hb' : w.succ (Sum.inl b') with x | c' <;> simp [ι, hb'] at he
      subst he
      simp [hb] at hb'
  have hnot₁ : ∀ b, (.inr (.inl b) : (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃)) ∉ range ι := by
    rintro b ⟨i | b', he⟩
    · simp [ι] at he
    · rcases hb' : w.succ (Sum.inl b') with x | c' <;> simp [ι, hb'] at he
  -- one step of the union
  have hgl : ∀ i, g (.inl (.inl i)) = .inl (d.succ (.inl i)) := fun i => rfl
  have hgm : ∀ b, g (.inl (.inr b)) = .inr (w.succ (.inl b)) := fun b => rfl
  have hgw : ∀ b, g (.inr (.inl b)) = .inl (d.succ (.inr b)) := fun b => rfl
  have hgr : ∀ c, g (.inr (.inr c)) = .inr (.inl (ba c)) := fun c => congrArg Sum.inr (hba c)
  have harrive : ∀ z y, g z = .inl y → ReturnsTo g (range ι) z (ι y) := by
    intro z y hz
    rcases y with i | b
    · exact .of_apply hz
    · rcases hb : w.succ (Sum.inl b) with b' | c
      · exact .of_apply (hz.trans (hι₀ b b' hb).symm)
      · refine .of_step (by rw [hz]; exact hnot₀ b c hb) (.of_apply ?_)
        rw [hz, hι₃ b c hb, hgm, hb]
  have hret : ∀ x, ReturnsTo g (range ι) (ι x) (ι (T x)) := by
    rintro (i | b)
    · refine harrive _ _ ((hgl i).trans ?_)
      rw [hT, mul_apply, ha₁]
    · rcases hb : w.succ (Sum.inl b) with b' | c
      · rw [hι₀ b b' hb, hT, mul_apply, hga b b' hb]
        refine .of_step (by rw [hgm, hb]; exact hnot₁ b') ?_
        rw [hgm, hb]
        exact harrive _ _ (hgw b')
      · obtain ⟨hbc', hfix⟩ := ha₃ b c hb
        rw [hι₃ b c hb, hT, mul_apply, hfix]
        refine .of_step (by rw [hgr]; exact hnot₁ _) ?_
        rw [hgr, hbc']
        exact harrive _ _ (hgw b)
  refine ⟨involutive_middleSwap, involutive_middleSwap,
    Sum.inl_injective.sumMap Sum.inr_injective, Sum.inl_injective.sumMap Sum.inr_injective,
    Set.ext fun x => (middleSwap_eq_self_iff x).symm,
    Set.ext fun x => (middleSwap_eq_self_iff x).symm, fun a => ?_, ?_⟩
  · show ReturnsTo g (range (Sum.map Sum.inl Sum.inr)) _ _
    rw [← hιia, range_comp]
    exact ReturnsTo.trans hιinj hret (h.isFirstReturn a)
  -- a component of the wiring goes with a component of `d` to which it is glued
  have hmeet : ∀ π : w.Comp, ∃ x : d.Comp,
      (∃ b, w.circ (Sum.inl b) = π ∧ d.circ (Sum.inr b) = x) ∨
        ∃ b, w.intv (Sum.inl b) = π ∧ d.intv (Sum.inr b) = x := by
    intro π
    rcases hw.exists_piece π with ⟨b | c, rfl⟩ | ⟨b | c, rfl⟩
    · exact ⟨_, .inl ⟨b, rfl, rfl⟩⟩
    · exact ⟨_, .inl ⟨bc c, ((hw.circ_eq_iff _ _).2 (.inr (hbc c).symm)).symm, rfl⟩⟩
    · exact ⟨_, .inr ⟨b, rfl, rfl⟩⟩
    · exact ⟨_, .inr ⟨ba c, ((hw.intv_eq_iff _ _).2 (.inr (hba c).symm)).symm, rfl⟩⟩
  choose r hr using hmeet
  let q' : d.Comp ⊕ w.Comp → e.Comp := Sum.elim q (q ∘ r)
  have hkc : ∀ b, q (r (w.circ (Sum.inl b))) = q (d.circ (Sum.inr b)) := by
    intro b
    rcases hr (w.circ (Sum.inl b)) with ⟨b', hb', hx⟩ | ⟨b', hb', -⟩
    · rcases (hw.circ_eq_iff _ _).1 hb' with he | he
      · rw [← hx, Sum.inl_injective he]
      · rw [← hx, hker]
        exact .rel _ _ (.inl ⟨.inr b', rfl, by rw [hgc b' b he.symm]⟩)
    · exact absurd hb'.symm (hw.circ_ne_intv _ _)
  have hka : ∀ b, q (r (w.intv (Sum.inl b))) = q (d.intv (Sum.inr b)) := by
    intro b
    rcases hr (w.intv (Sum.inl b)) with ⟨b', hb', -⟩ | ⟨b', hb', hx⟩
    · exact absurd hb' (hw.circ_ne_intv _ _)
    · rcases (hw.intv_eq_iff _ _).1 hb' with he | he
      · rw [← hx, Sum.inl_injective he]
      · rw [← hx, hker]
        exact .rel _ _ (.inr ⟨.inr b', rfl, by rw [hga b' b he.symm]⟩)
  have hkc₃ : ∀ c, q (r (w.circ (Sum.inr c))) = q (d.circ (Sum.inr (bc c))) := fun c => by
    rw [(hw.circ_eq_iff _ _).2 (.inr (hbc c).symm), hkc]
  have hka₃ : ∀ c, q (r (w.intv (Sum.inr c))) = q (d.intv (Sum.inr (ba c))) := fun c => by
    rw [(hw.intv_eq_iff _ _).2 (.inr (hba c).symm), hka]
  let R := D.glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃)
  have hnode : ∀ z : d.Comp ⊕ w.Comp, Relation.EqvGen R z (.inl (Sum.elim id r z)) := by
    rintro (x | π)
    · exact .refl _
    · rcases hr π with ⟨b, hb, hx⟩ | ⟨b, hb, hx⟩
      · exact .rel _ _ (.inl ⟨.inr (.inl b), congrArg Sum.inr hb, congrArg Sum.inl hx⟩)
      · exact .rel _ _ (.inr ⟨.inr (.inl b), congrArg Sum.inr hb, congrArg Sum.inl hx⟩)
  have hlift : ∀ x y, Relation.EqvGen (d.glueRel gc ga) x y →
      Relation.EqvGen R (Sum.inl x) (Sum.inl y) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      rcases h with ⟨i | b, rfl, rfl⟩ | ⟨i | b, rfl, rfl⟩
      · rw [hc₁]; exact .refl _
      · rcases hb : u (Sum.inl b) with b' | c
        · rw [hgc b b' hb]
          refine .trans _ _ _ (.rel _ (Sum.inr (w.circ (Sum.inl b)))
            (.inl ⟨.inl (.inr b), rfl, rfl⟩)) (.rel _ _ (.inl ⟨.inr (.inl b'), ?_, rfl⟩))
          exact congrArg Sum.inr ((hw.circ_eq_iff _ _).2 (.inr hb.symm)).symm
        · rw [(hc₃ b c hb).2]; exact .refl _
      · rw [ha₁]; exact .refl _
      · rcases hb : w.succ (Sum.inl b) with b' | c
        · rw [hga b b' hb]
          refine .trans _ _ _ (.rel _ (Sum.inr (w.intv (Sum.inl b)))
            (.inr ⟨.inl (.inr b), rfl, rfl⟩)) (.rel _ _ (.inr ⟨.inr (.inl b'), ?_, rfl⟩))
          exact congrArg Sum.inr ((hw.intv_eq_iff _ _).2 (.inr hb.symm)).symm
        · rw [(ha₃ b c hb).2]; exact .refl _
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hrel : ∀ x y, R x y → q' x = q' y := by
    rintro x y (⟨(i | b) | (b | c), rfl, rfl⟩ | ⟨(i | b) | (b | c), rfl, rfl⟩)
    exacts [rfl, (hkc b).symm, hkc b, rfl, rfl, (hka b).symm, hka b, rfl]
  have hiff : ∀ x y, q' x = q' y ↔ Relation.EqvGen R x y := by
    intro x y
    refine ⟨fun he => ?_, fun he => ?_⟩
    · refine .trans _ _ _ (hnode x) (.trans _ _ _ (hlift _ _ ((hker _ _).1 ?_))
        (.symm _ _ (hnode y)))
      rcases x with x | x <;> rcases y with y | y <;> exact he
    · induction he with
      | rel x y h => exact hrel x y h
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
  refine ⟨q', fun p => (hq p).elim fun x hx => ⟨.inl x, hx⟩, ?_, ?_, hiff, fun p => ?_⟩
  · rintro (i | c)
    · exact hqc (.inl i)
    · exact (hkc₃ c).trans (hqc (.inr c))
  · rintro (i | c)
    · exact hqa (.inl i)
    · exact (hka₃ c).trans (hqa (.inr c))
  obtain ⟨hwin, heul⟩ := hp p
  have hιp : ∀ x, q' (D.intv (ι x)) = q (d.intv x) := by
    rintro (i | b)
    · rfl
    · rcases hb : w.succ (Sum.inl b) with b' | c
      · rw [hι₀ b b' hb]; rfl
      · rw [hι₃ b c hb]
        exact (hka₃ c).trans (by rw [(ha₃ b c hb).1])
  constructor
  · -- windows
    have hcycle : ∀ y z, g.SameCycle y z → q' (D.intv y) = q' (D.intv z) := by
      refine fun y z hyz => SameCycle.rel_of_forall_rel_apply
        (r := fun y z => q' (D.intv y) = q' (D.intv z))
        ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun z => ?_) hyz
      rw [hg, mul_apply, D.intv_succ]
      exact hrel _ _ (.inr ⟨z, rfl, rfl⟩)
    have hfix : ∀ x, middleSwap I₁ I₂ I₃ (ι x) = ι x ↔ ga x = x := by
      rintro (i | b)
      · exact iff_of_true rfl (ha₁ i)
      · rcases hb : w.succ (Sum.inl b) with b' | c
        · rw [hι₀ b b' hb, hga b b' hb]
          refine iff_of_false Sum.inr_ne_inl fun he => hw.succ_ne (Sum.inl b) ?_
          rw [hb, Sum.inr_injective he]
        · rw [hι₃ b c hb]
          exact iff_of_true rfl (ha₃ b c hb).2
    have hcover : ∀ z, ∃ x, g.SameCycle z (ι x) := by
      have hinl : ∀ y, ∃ x, g.SameCycle (.inl y) (ι x) := by
        rintro (i | b)
        · exact ⟨.inl i, .refl _ _⟩
        · rcases hb : w.succ (Sum.inl b) with b' | c
          · exact ⟨.inr b, by rw [hι₀ b b' hb]⟩
          · refine ⟨.inr b, ⟨1, ?_⟩⟩
            rw [zpow_one, hgm, hb, hι₃ b c hb]
      rintro (y | (b | c))
      · exact hinl y
      · obtain ⟨x, hx⟩ := hinl (d.succ (.inr b))
        exact ⟨x, sameCycle_apply_left.1 (by rwa [hgw])⟩
      · exact ⟨.inr (ba c), by rw [hι₃ (ba c) c (by rw [← hba, hv])]⟩
    have himage : Quotient.mk (SameCycle.setoid g) ''
        {z | q' (D.intv z) = p ∧ ∀ z', g.SameCycle z z' → middleSwap I₁ I₂ I₃ z' ≠ z'} =
        Quotient.mk (SameCycle.setoid g) ''
          (ι '' {x | q (d.intv x) = p ∧ ∀ y, T.SameCycle x y → ga y ≠ y}) := by
      refine subset_antisymm ?_ (image_mono ?_)
      · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
        obtain ⟨x, hx⟩ := hcover z
        refine ⟨ι x, ⟨x, ⟨(hιp x).symm.trans ((hcycle _ _ hx).symm.trans hz), fun y hy => ?_⟩,
          rfl⟩, Quotient.sound (s := SameCycle.setoid g) hx.symm⟩
        exact fun he => hz' (ι y)
          (hx.trans ((sameCycle_iff_of_returnsTo hιinj hret x y).2 hy)) ((hfix y).2 he)
      · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
        refine ⟨(hιp x).trans hx, fun z' hz' he => ?_⟩
        obtain ⟨y, rfl⟩ : ∃ y, ι y = z' := by
          obtain ⟨i | c, rfl⟩ := (middleSwap_eq_self_iff z').1 he
          · exact ⟨.inl i, rfl⟩
          · exact ⟨.inr (ba c), congrFun hιia (.inr c)⟩
        exact hx' y ((sameCycle_iff_of_returnsTo hιinj hret x y).1 hz') ((hfix y).1 he)
    have hsum : (∑ᶠ z ∈ q' ⁻¹' {p}, D.windows z) = ∑ᶠ x ∈ q ⁻¹' {p}, d.windows x := by
      refine (finsum_fibre_sum (Sum.elim d.windows w.windows) q' p).trans ?_
      rw [finsum_mem_eq_zero_of_forall_eq_zero
        (f := fun π => Sum.elim d.windows w.windows (Sum.inr π)) fun π _ => hw.windows_eq π,
        add_zero]
      rfl
    rw [hwin, ← cycleCount_image_of_returnsTo hιinj hret]
    show _ = (∑ᶠ z ∈ q' ⁻¹' {p}, D.windows z) + _
    rw [hsum]
    unfold cycleCount
    rw [himage]
  · -- Euler characteristics
    have hsum : (∑ᶠ z ∈ q' ⁻¹' {p}, D.eulerChar z) =
        (∑ᶠ x ∈ q ⁻¹' {p}, d.eulerChar x) + ∑ᶠ π ∈ (q ∘ r) ⁻¹' {p}, w.eulerChar π := by
      refine (finsum_fibre_sum _ q' p).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact finsum_mem_congr rfl fun x _ => eulerChar_disjointUnion_inl d w x
      · exact finsum_mem_congr rfl fun π _ => eulerChar_disjointUnion_inr d w π
    set B := {b | q (d.intv (Sum.inr b)) = p} with hB
    set O := {c | q (d.intv (Sum.inr (ba c))) = p} with hO
    set P := {x | q (d.intv x) = p ∧ ga x ≠ x} with hP
    have hY : (2 : ℤ) * ∑ᶠ π ∈ (q ∘ r) ⁻¹' {p}, w.eulerChar π = B.ncard + O.ncard := by
      rw [mul_finsum_mem, finsum_mem_congr rfl fun π _ => hw.two_mul_eulerChar π,
        finsum_ncard_fibre, ← ncard_image_of_injective B (Sum.inl_injective (β := I₃)),
        ← ncard_image_of_injective O (Sum.inr_injective (α := I₂)), ← Nat.cast_add,
        ← ncard_union_eq (disjoint_left.2 ?_) (toFinite _) (toFinite _)]
      · congr 2
        ext (b | c) <;> simp [B, O, hka, hka₃]
      · rintro _ ⟨b, -, rfl⟩ ⟨c, -, h⟩
        exact Sum.inr_ne_inl h
    have hBP : B.ncard = P.ncard + O.ncard := by
      have hinj : Injective ((Sum.inr : I₂ → I₁ ⊕ I₂) ∘ ba) := fun c c' he =>
        Sum.inr_injective (w.succ.injective (((hba c).trans
          (congrArg Sum.inl (Sum.inr_injective he))).trans (hba c').symm))
      rw [← ncard_image_of_injective B (Sum.inr_injective (α := I₁)),
        ← ncard_image_of_injective O hinj,
        ← ncard_union_eq (disjoint_left.2 ?_) (toFinite _) (toFinite _)]
      · congr 1
        ext (i | b)
        · simp [P, ha₁]
        · rcases hb : w.succ (Sum.inl b) with b' | c
          · have hne : b' ≠ b := fun e => hw.succ_ne (Sum.inl b) (by rw [hb, e])
            have hno : ∀ c, ba c ≠ b := fun c e => by
              subst e; rw [← hba, hv] at hb; exact Sum.inr_ne_inl hb
            simp [P, B, O, hga b b' hb, hne, hno]
          · obtain ⟨hbc', hfix'⟩ := ha₃ b c hb
            simp only [B, O, P, mem_image, mem_union, mem_ofPred_eq, hfix', ne_eq,
              not_true_eq_false, and_false, false_or, Sum.inr.injEq, exists_eq_right,
              Function.comp_apply]
            exact ⟨fun hb₁ => ⟨c, by rw [hbc']; exact hb₁, hbc'⟩, fun ⟨c', h₁, h₂⟩ => h₂ ▸ h₁⟩
      · rintro _ hx ⟨c, -, rfl⟩
        exact hx.2 ((Set.ext_iff.1 h.range_intervals _).1 ⟨Sum.inr c, rfl⟩)
    have hmoved : ({z | q' (D.intv z) = p ∧ middleSwap I₁ I₂ I₃ z ≠ z}.ncard : ℤ) =
        2 * B.ncard := by
      have : {z | q' (D.intv z) = p ∧ middleSwap I₁ I₂ I₃ z ≠ z} =
          (fun b => Sum.inl (Sum.inr b)) '' B ∪ (fun b => Sum.inr (Sum.inl b)) '' B := by
        ext ((i | b) | (b | c)) <;> simp [B, q', D, disjointUnion, middleSwap, hka]
      rw [this, ncard_union_eq (disjoint_left.2 ?_) (toFinite _) (toFinite _),
        ncard_image_of_injective B fun _ _ h => Sum.inr_injective (Sum.inl_injective h),
        ncard_image_of_injective B fun _ _ h => Sum.inl_injective (Sum.inr_injective h)]
      · push_cast; ring
      · rintro _ ⟨b, -, rfl⟩ ⟨b', -, h⟩
        exact Sum.inr_ne_inl h
    show 2 * e.eulerChar p + _ = 2 * ∑ᶠ z ∈ q' ⁻¹' {p}, D.eulerChar z
    rw [hsum, mul_add, hY, hmoved, ← heul]
    omega

end Absorb

/-- A contraction of a datum gives one of every renamed isomorphic datum. -/
theorem IsContraction.of_relabel [Finite α] [Finite α'] {d : SurfaceDatum.{0, 0, 0} γ α}
    {d' : SurfaceDatum.{0, 0, 0} γ' α'} {e : SurfaceDatum.{0, 0, 0} γ'' α''} {gc : Perm γ}
    {ga : Perm α} {ic : γ'' → γ} {ia : α'' → α} {ec : γ ≃ γ'} {ea : α ≃ α'}
    (x : Iso (d.relabel ec ea) d') (h : d.IsContraction e gc ga ic ia) :
    d'.IsContraction e (ec.permCongr gc) (ea.permCongr ga) (ec ∘ ic) (ea ∘ ia) := by
  obtain ⟨q, hq, hqc, hqa, hker, hp⟩ := h.exists_merge
  let φ : d.Comp ≃ d'.Comp := x.compEquiv
  have hc : ∀ c, d'.circ (ec c) = φ (d.circ c) := fun c => by
    rw [← x.circ_eq]; exact congrArg (fun z => φ (d.circ z)) (ec.symm_apply_apply c)
  have ha : ∀ a, d'.intv (ea a) = φ (d.intv a) := fun a => by
    rw [← x.intv_eq]; exact congrArg (fun z => φ (d.intv z)) (ea.symm_apply_apply a)
  have hT : ∀ a, (d'.succ * ea.permCongr ga) (ea a) = ea ((d.succ * ga) a) := fun a => by
    rw [← x.succ_eq]; simp [relabel]
  have hret : ∀ a, ReturnsTo (d'.succ * ea.permCongr ga) (range ea) (ea a) (ea ((d.succ * ga) a)) :=
    fun a => .of_apply (hT a)
  let q' : d'.Comp → e.Comp := fun z => q (φ.symm z)
  have hqx : ∀ z : d.Comp, q' (φ z) = q z := fun z =>
    congrArg q (φ.symm_apply_apply z)
  have hfib : ∀ p : e.Comp, q' ⁻¹' {p} = φ '' (q ⁻¹' {p}) := fun p =>
    (φ.image_eq_preimage_symm (q ⁻¹' {p})).symm
  refine ⟨fun c => ?_, fun a => ?_, ec.injective.comp h.injective_circles,
    ea.injective.comp h.injective_intervals, ?_, ?_, fun a => ?_, q',
    hq.comp φ.symm.surjective, fun c => ?_, fun a => ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := ec.surjective c
    simp [h.involutive_circles c]
  · obtain ⟨a, rfl⟩ := ea.surjective a
    simp [h.involutive_intervals a]
  · rw [range_comp, h.range_circles]
    ext c
    obtain ⟨c, rfl⟩ := ec.surjective c
    simp
  · rw [range_comp, h.range_intervals]
    ext a
    obtain ⟨a, rfl⟩ := ea.surjective a
    simp
  · show ReturnsTo _ (range (ea ∘ ia)) _ _
    rw [range_comp]
    exact ReturnsTo.trans ea.injective hret (h.isFirstReturn a)
  · rw [Function.comp_apply, hc, hqx, hqc]
  · rw [Function.comp_apply, ha, hqx, hqa]
  · have hR : ∀ y z, d.glueRel gc ga y z ↔
        d'.glueRel (ec.permCongr gc) (ea.permCongr ga) (φ y) (φ z) := by
      intro y z
      refine or_congr ?_ ?_
      · exact ⟨fun ⟨c, h₁, h₂⟩ => ⟨ec c, by rw [hc, h₁], by simp [hc, h₂]⟩,
          fun ⟨c, h₁, h₂⟩ => by
            obtain ⟨c, rfl⟩ := ec.surjective c
            exact ⟨c, φ.injective (by rw [← hc, h₁]),
              φ.injective (by rw [← hc, ← h₂]; simp)⟩⟩
      · exact ⟨fun ⟨a, h₁, h₂⟩ => ⟨ea a, by rw [ha, h₁], by simp [ha, h₂]⟩,
          fun ⟨a, h₁, h₂⟩ => by
            obtain ⟨a, rfl⟩ := ea.surjective a
            exact ⟨a, φ.injective (by rw [← ha, h₁]),
              φ.injective (by rw [← ha, ← h₂]; simp)⟩⟩
    intro y z
    obtain ⟨y, rfl⟩ := φ.surjective y
    obtain ⟨z, rfl⟩ := φ.surjective z
    rw [hqx, hqx, hker]
    refine ⟨fun hyz => ?_, fun hyz => ?_⟩
    · induction hyz with
      | rel y z h => exact .rel _ _ ((hR y z).1 h)
      | refl y => exact .refl _
      | symm y z _ ih => exact .symm _ _ ih
      | trans y z t _ _ ih ih' => exact .trans _ _ _ ih ih'
    · have key : ∀ y z, Relation.EqvGen (d'.glueRel (ec.permCongr gc) (ea.permCongr ga)) y z →
          Relation.EqvGen (d.glueRel gc ga) (φ.symm y) (φ.symm z) := by
        intro y z hyz
        induction hyz with
        | rel y z h =>
          refine .rel _ _ ((hR _ _).2 ?_)
          rwa [φ.apply_symm_apply, φ.apply_symm_apply]
        | refl y => exact .refl _
        | symm y z _ ih => exact .symm _ _ ih
        | trans y z t _ _ ih ih' => exact .trans _ _ _ ih ih'
      have := key _ _ hyz
      rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
  · rw [(hp p).1, hfib, finsum_mem_image φ.injective.injOn,
      ← cycleCount_image_of_returnsTo ea.injective hret]
    refine congrArg₂ (· + ·) (finsum_mem_congr rfl fun z _ => (x.windows_eq z).symm) ?_
    congr 1
    refine (ea.image_eq_preimage_symm _).trans (ext fun a => ?_)
    obtain ⟨a, rfl⟩ := ea.surjective a
    simp only [mem_preimage, symm_apply_apply, mem_ofPred_eq, ha, hqx]
    refine and_congr_right fun _ => ⟨fun hb b hab => ?_, fun hb b hab => ?_⟩
    · obtain ⟨b, rfl⟩ := ea.surjective b
      simpa using hb b ((sameCycle_iff_of_returnsTo ea.injective hret a b).1 hab)
    · simpa using hb (ea b) ((sameCycle_iff_of_returnsTo ea.injective hret a b).2 hab)
  · have hset : {a | q' (d'.intv a) = p ∧ ea.permCongr ga a ≠ a} =
        ea '' {a | q (d.intv a) = p ∧ ga a ≠ a} := by
      refine ext fun a => ?_
      obtain ⟨a, rfl⟩ := ea.surjective a
      rw [ea.injective.mem_set_image]
      simp [ha, hqx]
    rw [hfib, finsum_mem_image φ.injective.injOn, hset,
      ncard_image_of_injective _ ea.injective, (hp p).2]
    refine congrArg (2 * ·) (finsum_mem_congr rfl fun z _ => ?_)
    exact (eulerChar_relabel (d := d) ec.symm ea.symm z).symm.trans (x.eulerChar_eq z).symm

/-- The pieces of a contracted datum may be renamed. -/
theorem IsContraction.relabel_result {γ₀ α₀ : Type} [Finite α'']
    {d : SurfaceDatum.{0, 0, 0} γ α} {e : SurfaceDatum.{0, 0, 0} γ'' α''} {gc : Perm γ}
    {ga : Perm α} {ic : γ'' → γ} {ia : α'' → α} (h : d.IsContraction e gc ga ic ia)
    (ec : γ'' ≃ γ₀) (ea : α'' ≃ α₀) :
    d.IsContraction (e.relabel ec ea) gc ga (ic ∘ ec.symm) (ia ∘ ea.symm) := by
  obtain ⟨q, hq, hqc, hqa, hker, hp⟩ := h.exists_merge
  refine ⟨h.involutive_circles, h.involutive_intervals,
    h.injective_circles.comp ec.symm.injective, h.injective_intervals.comp ea.symm.injective,
    (ec.symm.surjective.range_comp ic).trans h.range_circles,
    (ea.symm.surjective.range_comp ia).trans h.range_intervals, fun a => ?_,
    q, hq, fun c => hqc _, fun a => hqa _, hker, fun p => ⟨(hp p).1, ?_⟩⟩
  · show ReturnsTo _ (range (ia ∘ ea.symm)) _ _
    rw [ea.symm.surjective.range_comp]
    simpa [SurfaceDatum.relabel, ReturnsTo] using! h.isFirstReturn (ea.symm a)
  · exact (congrArg (fun t : ℤ => 2 * t + _)
      (eulerChar_relabel (d := e) ec.symm ea.symm p)).trans (hp p).2

namespace IsWiring

variable {w : SurfaceDatum.{0, 0, 0} γ α} {w' : SurfaceDatum.{0, 0, 0} γ' α'} {u : Perm γ}
  {u' : Perm γ'}

/-- Two wirings side by side are a wiring. -/
theorem disjointUnion (hw : w.IsWiring u) (hw' : w'.IsWiring u') :
    (w.disjointUnion w').IsWiring (u.sumCongr u') where
  windows_eq := Sum.forall.2 ⟨hw.windows_eq, hw'.windows_eq⟩
  genus_eq := Sum.forall.2 ⟨hw.genus_eq, hw'.genus_eq⟩
  circ_eq_iff := by
    rintro (x | x) (y | y) <;>
      simp [SurfaceDatum.disjointUnion, hw.circ_eq_iff, hw'.circ_eq_iff]
  intv_eq_iff := by
    rintro (x | x) (y | y) <;>
      simp [SurfaceDatum.disjointUnion, hw.intv_eq_iff, hw'.intv_eq_iff]
  apply_ne := by rintro (x | x) <;> simp [hw.apply_ne, hw'.apply_ne]
  succ_ne := by rintro (x | x) <;> simp [SurfaceDatum.disjointUnion, hw.succ_ne, hw'.succ_ne]
  circ_ne_intv := by
    rintro (x | x) (y | y) <;>
      simp [SurfaceDatum.disjointUnion, hw.circ_ne_intv, hw'.circ_ne_intv]
  exists_piece := by
    rintro (p | p)
    · rcases hw.exists_piece p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨.inl x, rfl⟩
      · exact .inr ⟨.inl x, rfl⟩
    · rcases hw'.exists_piece p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨.inr x, rfl⟩
      · exact .inr ⟨.inr x, rfl⟩

/-- A renamed wiring is a wiring. -/
theorem relabel (hw : w.IsWiring u) (ec : γ ≃ γ') (ea : α ≃ α') :
    (w.relabel ec ea).IsWiring (ec.permCongr u) where
  windows_eq := hw.windows_eq
  genus_eq := hw.genus_eq
  circ_eq_iff x y := by
    simp [SurfaceDatum.relabel, hw.circ_eq_iff, ec.symm_apply_eq]
  intv_eq_iff x y := by
    simp [SurfaceDatum.relabel, hw.intv_eq_iff, ea.symm_apply_eq]
  apply_ne x he := hw.apply_ne (ec.symm x) (ec.injective (by simpa using he))
  succ_ne x he := hw.succ_ne (ea.symm x) (ea.injective (by simpa [SurfaceDatum.relabel] using he))
  circ_ne_intv _ _ := hw.circ_ne_intv _ _
  exists_piece p := (hw.exists_piece p).imp (fun ⟨x, hx⟩ => ⟨ec x, (congrArg w.circ (ec.symm_apply_apply x)).trans hx⟩)
    fun ⟨x, hx⟩ => ⟨ea x, (congrArg w.intv (ea.symm_apply_apply x)).trans hx⟩

end IsWiring

/-- A reindexed cylinder is a wiring of the two ends. -/
theorem isWiring_cylinderDatum [Finite γ] [Finite α] (ec : γ ≃ γ') (ea : α ≃ α') :
    (cylinderDatum ec ea).IsWiring ((Equiv.sumCongr ec ec.symm).trans (Equiv.sumComm γ' γ)) where
  windows_eq _ := rfl
  genus_eq _ := rfl
  circ_eq_iff := by rintro (x | x) (y | y) <;> simp [cylinderDatum, eq_comm, ec.eq_symm_apply]
  intv_eq_iff := by rintro (x | x) (y | y) <;> simp [cylinderDatum, eq_comm, ea.eq_symm_apply]
  apply_ne := by rintro (x | x) <;> simp
  succ_ne := by rintro (x | x) <;> simp [cylinderDatum]
  circ_ne_intv := by rintro (x | x) (y | y) <;> simp [cylinderDatum]
  exists_piece := by
    rintro (x | x)
    · exact .inl ⟨.inl x, rfl⟩
    · exact .inr ⟨.inl x, rfl⟩

/-- A surface glued to a reindexed cylinder is the surface with renamed pieces. -/
theorem isContraction_cylinderDatum {C₁ I₁ : Type} [Finite I₁] [Finite γ] [Finite α]
    [Finite α'] (d : SurfaceDatum.{0, 0, 0} (C₁ ⊕ γ) (I₁ ⊕ α)) (ec : γ ≃ γ') (ea : α ≃ α') :
    (d.disjointUnion (cylinderDatum ec ea)).IsContraction
      (d.relabel ((Equiv.refl C₁).sumCongr ec) ((Equiv.refl I₁).sumCongr ea))
      (middleSwap C₁ γ γ') (middleSwap I₁ α α') (Sum.map Sum.inl Sum.inr)
      (Sum.map Sum.inl Sum.inr) := by
  refine IsContraction.of_wiring (bc := ec.symm) (ba := ea.symm) (gc := 1) (ga := 1)
    (isWiring_cylinderDatum ec ea) (fun c => by simp) (fun c => by simp [cylinderDatum])
    (fun b b' h => by simp at h) (fun b b' h => by simp [cylinderDatum] at h) ?_
  exact isContraction_relabel (d := d) (((Equiv.refl C₁).sumCongr ec).symm)
    (((Equiv.refl I₁).sumCongr ea).symm)

end OpenClosedTFT.SurfaceDatum
