/-
The quads and the upper copy over a band disc, counted.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Tails
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupNumbers

/-!
# The quads and the upper copy over a band disc, counted

Over each frontier side crossed downwards is one quad, whose far end is chosen here. The darts and
regions of the quads, the runs and the regions of the upper copy are counted by the frontier and by
the circles of the disc. The open disc has Euler characteristic one.

## Main results

* `IsBallRim.card_quads`, `IsBallRim.card_runEdges`, `IsBallRim.card_quadRegions`,
  `IsBallRim.card_upperRegions`: the counts.
* `IsBallRim.exists_openDiscPerm`: the counts of the open disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- Three kinds of elements, counted. -/
theorem card_subtype_three {X : Type*} [Finite X] {p a b c : X → Prop}
    (ha : ∀ x, a x → p x) (hb : ∀ x, b x → p x) (hc : ∀ x, c x → p x)
    (hcov : ∀ x, p x → a x ∨ b x ∨ c x) (hab : ∀ x, a x → ¬ b x) (hac : ∀ x, a x → ¬ c x)
    (hbc : ∀ x, b x → ¬ c x) :
    Nat.card {x // p x} = Nat.card {x // a x} + Nat.card {x // b x} + Nat.card {x // c x} := by
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim (Sum.elim (fun x : {x // a x} => (⟨x.1, ha _ x.2⟩ :
    {x // p x})) fun x : {x // b x} => ⟨x.1, hb _ x.2⟩) fun x : {x // c x} => ⟨x.1, hc _ x.2⟩)
    ⟨?_, ?_⟩).symm
  · rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩) ((⟨y, hy⟩ | ⟨y, hy⟩) | ⟨y, hy⟩) e <;>
      obtain rfl : x = y := congrArg Subtype.val e <;>
      first
        | rfl
        | exact absurd hy (hab x hx)
        | exact absurd hx (hab x hy)
        | exact absurd hy (hac x hx)
        | exact absurd hx (hac x hy)
        | exact absurd hy (hbc x hx)
        | exact absurd hx (hbc x hy)
  · rintro ⟨x, hx⟩
    rcases hcov x hx with h' | h' | h'
    exacts [⟨.inl (.inl ⟨x, h'⟩), rfl⟩, ⟨.inl (.inr ⟨x, h'⟩), rfl⟩, ⟨.inr ⟨x, h'⟩, rfl⟩]

/-- Classes of three kinds, counted. -/
theorem card_classes_three {X : Type*} [Finite X] (r : Setoid X) {p a b c : X → Prop}
    (ha : ∀ x, a x → p x) (hb : ∀ x, b x → p x) (hc : ∀ x, c x → p x)
    (hcov : ∀ x, p x → a x ∨ b x ∨ c x) (hab : ∀ x, a x → ¬ b x) (hac : ∀ x, a x → ¬ c x)
    (hbc : ∀ x, b x → ¬ c x) (hsa : ∀ x y, p x → p y → r x y → a x → a y)
    (hsb : ∀ x y, p x → p y → r x y → b x → b y) :
    Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → X))) =
      Nat.card (Quotient (r.comap (Subtype.val : {x // a x} → X))) +
        Nat.card (Quotient (r.comap (Subtype.val : {x // b x} → X))) +
        Nat.card (Quotient (r.comap (Subtype.val : {x // c x} → X))) := by
  have hcongr : ∀ {p q : X → Prop}, (∀ x, p x ↔ q x) →
      Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → X))) =
        Nat.card (Quotient (r.comap (Subtype.val : {x // q x} → X))) := fun h =>
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight h) fun _ _ => Iff.rfl)
  rw [card_quotient_comap_split r p a (fun x => b x ∨ c x)
      (fun x hx => ⟨fun e ea => e.elim (hab x ea) (hac x ea),
        fun na => (hcov x hx).resolve_left na⟩) hsa,
    card_quotient_comap_split r (fun x => p x ∧ (b x ∨ c x)) b c
      (fun x hx => ⟨fun e eb => hbc x eb e, fun nb => hx.2.resolve_left nb⟩)
      fun x y hx hy => hsb x y hx.1 hy.1, add_assoc]
  refine congrArg₂ (· + ·) (hcongr fun x => and_iff_right_of_imp (ha x)) (congrArg₂ (· + ·)
    (hcongr fun x => and_iff_right_of_imp fun e => ⟨hb x e, Or.inl e⟩)
    (hcongr fun x => and_iff_right_of_imp fun e => ⟨hc x e, Or.inr e⟩))

variable (h : P.IsBallRim s A)
include h

/-- Half the sides of a set of whole arcs are crossed downwards. -/
theorem two_mul_card_down {Q : Point P.count → Prop} (hQ : ∀ p, Q (P.arc p) ↔ Q p) :
    Nat.card {p // Q p} = 2 * Nat.card {p // Q p ∧ s p = false} := by
  rw [two_mul, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun p => if hp : s p.1 = false then .inl ⟨p.1, p.2, hp⟩
        else .inr ⟨P.arc p.1, (hQ _).2 p.2, by rw [h.coorient.arc, eq_true_of_ne_false hp]; rfl⟩
      invFun := Sum.elim (fun q => ⟨q.1, q.2.1⟩) fun q => ⟨P.arc q.1, (hQ _).2 q.2.1⟩
      left_inv := fun p => ?_
      right_inv := ?_ }
  · by_cases hp : s p.1 = false <;> simp [hp, P.arc_arc]
  · rintro (q | q)
    · simp [q.2.2]
    · simp [h.coorient.arc, q.2.2, P.arc_arc]

/-- The far end of the quad over a frontier side. -/
private theorem exists_top (p : {p // P.IsFrontier A p ∧ s p = false}) :
    ∃ q, s q = true ∧ P.gapBefore q = P.upperGap s (P.arc p.1) ∧
      P.gapBefore q = (P.arc p.1).place := by
  obtain ⟨q, hq, hg, -⟩ := h.cutNext_quad p.2.1 p.2.2
  exact ⟨q, hq, hg, hg.trans (upperGap_of_up (by rw [h.coorient.arc, p.2.2]; rfl))⟩

/-- The far end of the quad over a frontier side, chosen. -/
noncomputable def quadTop (p : {p // P.IsFrontier A p ∧ s p = false}) : Point P.count :=
  (h.exists_top p).choose

/-- The chosen far end is crossed upwards. -/
private theorem apply_top (p : {p // P.IsFrontier A p ∧ s p = false}) : s (h.quadTop p) = true :=
  (h.exists_top p).choose_spec.1

/-- The far ends of different quads differ. -/
private theorem top_injective : Function.Injective h.quadTop := fun p p' e =>
  Subtype.ext (P.arc.injective (place_injective
    ((h.exists_top p).choose_spec.2.2.symm.trans
      ((congrArg P.gapBefore e).trans (h.exists_top p').choose_spec.2.2))))

/-- A quad holds its four darts. -/
theorem isRimQuadDart_quadTop (p : {p // P.IsFrontier A p ∧ s p = false}) :
    P.IsRimQuadDart s A (.along (h.quadTop p)) ∧ P.IsFarEdge s A (.beside (h.quadTop p)) := by
  have hup : s (P.arc p.1) = true := by rw [h.coorient.arc, p.2.2]; rfl
  have hg := (h.exists_top p).choose_spec.2.2
  exact ⟨(h.boundaryMate_opened_far (h.isFrontier_arc p.2.1) hup hg).1,
    P.arc p.1, _, h.isFrontier_arc p.2.1, hup, hg, rfl⟩

/-- The dart at the far end of a quad is that chosen. -/
private theorem eq_top {p q : Point P.count} (hp : P.IsFrontier A p) (hd : s p = false)
    (hg : P.gapBefore q = P.upperGap s (P.arc p)) : q = h.quadTop ⟨p, hp, hd⟩ :=
  eq_of_gapBefore_eq (hg.trans (h.exists_top ⟨p, hp, hd⟩).choose_spec.2.1.symm)

/-- A far edge is the edge above some quad. -/
private theorem exists_top_of_isFarEdge {u : P.CutDart} (hu : P.IsFarEdge s A u) :
    ∃ p, u = .beside (h.quadTop p) := by
  obtain ⟨p, q, hp, hup, hq, rfl⟩ := hu
  refine ⟨⟨P.arc p, h.isFrontier_arc hp, by rw [h.coorient.arc, hup]; rfl⟩,
    congrArg CutDart.beside (h.eq_top (h.isFrontier_arc hp) (by rw [h.coorient.arc, hup]; rfl) ?_)⟩
  rw [P.arc_arc, upperGap_of_up hup, hq]

/-- The darts of the quads. -/
theorem card_quads :
    Nat.card {u // P.IsRimQuadDart s A u} =
      4 * Nat.card {p // P.IsFrontier A p ∧ s p = false} := by
  let Fd := {p // P.IsFrontier A p ∧ s p = false}
  have hfr : Nat.card {p // P.IsFrontier A p} = 2 * Nat.card Fd := h.two_mul_card_down
    fun p => ⟨fun e => P.arc_arc p ▸ h.isFrontier_arc e, h.isFrontier_arc⟩
  rw [show 4 * Nat.card Fd = Nat.card Fd + Nat.card {p // P.IsFrontier A p} + Nat.card Fd by omega,
    ← Nat.card_sum, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim (Sum.elim
    (fun p : Fd => (⟨.along p.1, (h.isRimQuadDart_along_iff p.2.2).2 p.2.1⟩ :
      {u // P.IsRimQuadDart s A u}))
    (fun a : {p // P.IsFrontier A p} => ⟨.seg (P.upperGap s a.1),
      (h.isRimQuadDart_seg_upperGap_iff a.2.1).2 a.2⟩))
    fun p : Fd => ⟨.along (h.quadTop p), (h.isRimQuadDart_quadTop p).1⟩) ⟨?_, ?_⟩).symm
  · rintro ((x | x) | x) ((y | y) | y) e <;> have e' := congrArg Subtype.val e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, CutDart.along.injEq,
        CutDart.seg.injEq] at e'
    · rw [Subtype.ext e']
    · have := h.apply_top y
      rw [← e', x.2.2] at this
      cases this
    · rw [Subtype.ext (h.disc.apart _ _ x.2.isRim y.2.1 e').symm]
    · have := h.apply_top x
      rw [e', y.2.2] at this
      cases this
    · rw [h.top_injective e']
  · rintro ⟨u, hu⟩
    obtain ⟨p, hp, hd, q, -, hg, rfl | rfl | rfl | rfl⟩ := h.exists_quad_cases hu
    · exact ⟨.inl (.inl ⟨p, hp, hd⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨_, h.isFrontier_arc hp⟩), rfl⟩
    · exact ⟨.inr ⟨p, hp, hd⟩, Subtype.ext (congrArg CutDart.along (h.eq_top hp hd hg).symm)⟩
    · exact ⟨.inl (.inr ⟨_, hp⟩), rfl⟩

/-- The edges along which the parallel runs. -/
theorem card_runEdges :
    Nat.card {u // P.IsRunEdge s A u} = Nat.card {p // P.IsFrontier A p ∧ s p = false} +
      Nat.card {p // (A p ∧ C.kind p.1 = .lake) ∧ s p = false} + P.lakeEnds A := by
  rw [lakeEnds, ← Nat.card_sum, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim (Sum.elim
    (fun p : {p // P.IsFrontier A p ∧ s p = false} =>
      (⟨.beside (h.quadTop p), Or.inl (h.isRimQuadDart_quadTop p).2⟩ : {u // P.IsRunEdge s A u}))
    (fun p : {p // (A p ∧ C.kind p.1 = .lake) ∧ s p = false} =>
      ⟨.along p.1, Or.inr ⟨p.1, p.2.1.1, p.2.1.2, Or.inl ⟨p.2.2, rfl⟩⟩⟩))
    fun p : {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p} =>
      ⟨.seg (P.upperGap s p.1), Or.inr ⟨p.1, p.2.1, p.2.2.1, Or.inr ⟨p.2.2.2, rfl⟩⟩⟩)
    ⟨?_, ?_⟩).symm
  · rintro ((x | x) | x) ((y | y) | y) e <;> have e' := congrArg Subtype.val e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, CutDart.along.injEq,
        CutDart.seg.injEq, CutDart.beside.injEq] at e'
    · rw [h.top_injective e']
    · rw [Subtype.ext e']
    · rw [Subtype.ext (h.disc.apart _ _ x.2.2.2 y.2.1 e').symm]
  · rintro ⟨u, hu | ⟨p, hA, hk, ⟨hd, rfl⟩ | ⟨hr, rfl⟩⟩⟩
    · obtain ⟨p, rfl⟩ := h.exists_top_of_isFarEdge hu
      exact ⟨.inl (.inl p), rfl⟩
    · exact ⟨.inl (.inr ⟨p, ⟨hA, hk⟩, hd⟩), rfl⟩
    · exact ⟨.inr ⟨p, hA, hk, hr⟩, rfl⟩

/-- The quads are one region each. -/
theorem card_quadRegions :
    Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
      (Subtype.val : {d // P.IsRimQuadDart s A ((cutEquiv P).symm d)} → Fin (C.cut P).size))) =
      Nat.card {p // P.IsFrontier A p ∧ s p = false} := by
  let D := {d // P.IsRimQuadDart s A ((cutEquiv P).symm d)}
  let a : {p // P.IsFrontier A p ∧ s p = false} → D := fun p => ⟨cutEquiv P (.along p.1), by
    rw [symm_apply_apply]
    exact (h.isRimQuadDart_along_iff p.2.2).2 p.2.1⟩
  refine (Nat.card_eq_of_bijective (fun p => Quotient.mk _ (a p)) ⟨fun p p' e => ?_,
    fun c => ?_⟩).symm
  · obtain ⟨q, hq, -, e₁, e₂, e₃, e₄⟩ := h.cutNext_quad p.2.1 p.2.2
    obtain ⟨n, hn⟩ := (Quotient.exact e : (C.cut P).next.SameCycle _ _).exists_nat_pow_eq
    have key : ∀ m, ∃ u, ((C.cut P).next ^ m) (cutEquiv P (.along p.1)) = cutEquiv P u ∧
        (u = .along p.1 ∨ u = .seg (P.upperGap s (P.arc p.1)) ∨ u = .along q ∨
          u = .seg (P.upperGap s p.1)) := fun m => by
      induction m with
      | zero => exact ⟨_, rfl, Or.inl rfl⟩
      | succ m ih =>
        obtain ⟨u, hu, hu'⟩ := ih
        refine ⟨P.cutNext u, by rw [pow_succ', Perm.mul_apply, hu, cut_next], ?_⟩
        rcases hu' with rfl | rfl | rfl | rfl
        exacts [Or.inr (Or.inl e₁), Or.inr (Or.inr (Or.inl e₂)), Or.inr (Or.inr (Or.inr e₃)),
          Or.inl e₄]
    obtain ⟨u, hu, hu'⟩ := key n
    have := (cutEquiv P).injective (hn.symm.trans hu)
    rcases hu' with rfl | rfl | rfl | rfl
    · exact Subtype.ext (CutDart.along.inj this).symm
    · cases this
    · rw [← CutDart.along.inj this, p'.2.2] at hq
      cases hq
    · cases this
  · induction c using Quotient.inductionOn with | _ d => ?_
    obtain ⟨p, hp, hd, i, -, e⟩ := d.2
    refine ⟨⟨p, hp, hd⟩, Quotient.sound ?_⟩
    show (C.cut P).next.SameCycle (cutEquiv P (.along p)) d.1
    rw [← apply_symm_apply (cutEquiv P) d.1, e]
    clear e
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← cut_next]
      exact Perm.sameCycle_apply_right.2 ih

variable (s A) in
omit h in
/-- A dart of the upper copy, seen from its lake. -/
def IsUpperDart (d : Fin (C.cut P).size) : Prop :=
  ∃ r, A r ∧ s r = false ∧ d = cutEquiv P (.beside r)

/-- The lakes of the upper copy are its curves. -/
theorem card_upperRegions :
    Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
      (Subtype.val : {d // IsUpperDart s A d} → Fin (C.cut P).size))) =
      numCircles (P.arc.subtypePerm h.disc.arc) (P.flipPoint.subtypePerm h.disc.flip) := by
  classical
  set a := P.arc.subtypePerm h.disc.arc
  set b := P.flipPoint.subtypePerm h.disc.flip
  let ρ : {p // A p} → {p // A p} := fun p => if s p.1 = false then p else a p
  have hρd : ∀ p, s (ρ p).1 = false := fun p => by
    by_cases hp : s p.1 = false
    · rwa [show ρ p = p from if_pos hp]
    · rw [show ρ p = a p from if_neg hp]
      show s (P.arc p.1) = false
      rw [h.coorient.arc, eq_true_of_ne_false hp]; rfl
  have hstep : ∀ r, (C.cut P).next.SameCycle (cutEquiv P (.beside r))
      (cutEquiv P (.beside (P.arc (P.flipPoint r)))) := fun r =>
    ⟨1, by rw [zpow_one, cut_next]; rfl⟩
  let f : {d // IsUpperDart s A d} → {p // A p} := fun d => ⟨_, d.2.choose_spec.1⟩
  let g : {p // A p} → {d // IsUpperDart s A d} := fun p =>
    ⟨cutEquiv P (.beside (ρ p).1), _, (ρ p).2, hρd p, rfl⟩
  have hfd : ∀ d, d.1 = cutEquiv P (.beside (f d).1) ∧ s (f d).1 = false := fun d =>
    ⟨d.2.choose_spec.2.2, d.2.choose_spec.2.1⟩
  refine card_quotient_eq_of_maps f g (fun x y e => ?_) (fun p q e => ?_) (fun p => ?_)
    fun d => ?_
  · have key : ∀ n, ∃ r : {p // A p}, circleSetoid a b (f x) r ∧
        ((C.cut P).next ^ n) x.1 = cutEquiv P (.beside r.1) := fun n => by
      induction n with
      | zero => exact ⟨f x, Setoid.refl' _ _, (hfd x).1⟩
      | succ n ih =>
        obtain ⟨r, hr, hr'⟩ := ih
        refine ⟨a (b r), Setoid.trans' _ hr (Setoid.trans' _ (circleSetoid_right a b r)
          (circleSetoid_left a b _)), ?_⟩
        rw [pow_succ', Perm.mul_apply, hr', cut_next]
        rfl
    obtain ⟨n, hn⟩ := (e : (C.cut P).next.SameCycle x.1 y.1).exists_nat_pow_eq
    obtain ⟨r, hr, hr'⟩ := key n
    exact (Subtype.ext (CutDart.beside.inj ((cutEquiv P).injective
      (hr'.symm.trans (hn.trans (hfd y).1)))) : r = f y) ▸ hr
  · refine (circleSetoid_le (α := a) (τ := b) (r := (Perm.SameCycle.setoid (C.cut P).next).comap
      fun p => (g p).1) (fun p => ?_) fun p => ?_) e
    · show (C.cut P).next.SameCycle (g p).1 (g (a p)).1
      have hρ : ρ (a p) = ρ p := Subtype.ext (by
        cases hp : s p.1 <;>
          simp [ρ, a, hp, h.coorient.arc, P.arc_arc, Equiv.Perm.subtypePerm])
      show (C.cut P).next.SameCycle _ (cutEquiv P (.beside (ρ (a p)).1))
      rw [hρ]
    · show (C.cut P).next.SameCycle (cutEquiv P (.beside (ρ p).1))
        (cutEquiv P (.beside (ρ (b p)).1))
      have hb : s (b p).1 = !s p.1 := h.coorient.flip _
      cases hp : s p.1 <;> rw [hp] at hb
      · rw [show ρ p = p from if_pos hp, show ρ (b p) = a (b p) from if_neg (by simp [hb])]
        exact hstep p.1
      · rw [show ρ p = a p from if_neg (by simp [hp]), show ρ (b p) = b p from if_pos hb]
        have := hstep (P.flipPoint p.1)
        rw [P.flipPoint_flipPoint] at this
        exact this.symm
  · have e : f (g p) = ρ p :=
      Subtype.ext (CutDart.beside.inj ((cutEquiv P).injective (hfd (g p)).1.symm))
    rw [e]
    by_cases hp : s p.1 = false
    · rw [show ρ p = p from if_pos hp]
    · rw [show ρ p = a p from if_neg hp]
      exact Setoid.symm' _ (circleSetoid_left a b p)
  · show (C.cut P).next.SameCycle (cutEquiv P (.beside (ρ (f d)).1)) d.1
    rw [show ρ (f d) = f d from if_pos (hfd d).2, ← (hfd d).1]

/-- The open disc in the counts: the partner across the glued sides on the piece, the Euler
characteristic one, and the circles of arcs and partners by the unpaired points. -/
theorem exists_openDiscPerm : ∃ g : Perm {p // A p},
    (∀ p, (g p).1 = P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) p.1) ∧
    (numCircles (P.flipPoint.subtypePerm h.disc.flip) g : ℤ) -
      numCircles (P.arc.subtypePerm h.disc.arc) g +
      numCircles (P.arc.subtypePerm h.disc.arc) (P.flipPoint.subtypePerm h.disc.flip) = 1 ∧
    4 * numCircles (P.arc.subtypePerm h.disc.arc) g =
      Nat.card {p // A p} + Nat.card {p : {p // A p} // g p = p} ∧
    Nat.card {p : {p // A p} // g p = p} =
      Nat.card {p // P.IsFrontier A p} + Nat.card {p // A p ∧ C.kind p.1 = .lake} := by
  classical
  let a := P.arc.subtypePerm h.disc.arc
  let b := P.flipPoint.subtypePerm h.disc.flip
  let g : Perm {p // A p} := Function.Involutive.toPerm
    (fun p => if hp : A (P.gluePoint p.1) then ⟨_, hp⟩ else p) fun p => by
      by_cases hp : A (P.gluePoint p.1)
      · simp [hp, P.gluePoint_gluePoint, p.2]
      · simp [hp]
  have hg : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1 := fun p => by
    show (if hp : A (P.gluePoint p.1) then (⟨_, hp⟩ : {p // A p}) else p).1 = _
    by_cases hp : A (P.gluePoint p.1) <;> simp [hp]
  have hg' : ∀ p, (g p).1 = P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) p.1 := fun p => by
    rw [hg, pieceGlue]
    by_cases hp : A (P.gluePoint p.1) <;> simp [hp, p.2]
  have hopen : (numCircles b g : ℤ) - numCircles a g + numCircles a b = 1 := by
    rw [← h.disc.openEuler_eq, openEuler_eq_eulerChar h.disc.arc h.disc.flip a b g (fun _ => rfl)
      (fun _ => rfl) hg]
  have hag : 4 * numCircles a g = Nat.card {p // A p} + Nat.card {p : {p // A p} // g p = p} := by
    refine four_mul_numCircles (fun p => Subtype.ext (P.arc_arc _))
      (fun p e => P.arc_ne _ (congrArg Subtype.val e)) (fun p => Equiv.apply_symm_apply g p)
      (fun p => Subtype.ext ?_) fun p e => ?_
    · show P.arc (g p).1 = (g (a p)).1
      rw [hg p, hg (a p)]
      show _ = if A (P.gluePoint (P.arc p.1)) then _ else P.arc p.1
      rw [← P.arc_gluePoint, h.disc.arc]
      split_ifs <;> first | rfl | exact P.arc_gluePoint _
    · have e' : P.arc p.1 = (g p).1 := congrArg Subtype.val e
      rw [hg p] at e'
      by_cases hp : A (P.gluePoint p.1)
      · exact P.isBorderedSurface.ne₀₂ p.1 (e'.trans (if_pos hp))
      · exact P.arc_ne p.1 (e'.trans (if_neg hp))
  have hfix : Nat.card {p : {p // A p} // g p = p} =
      Nat.card {p // P.IsFrontier A p} + Nat.card {p // A p ∧ C.kind p.1 = .lake} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr (((Equiv.subtypeEquivRight fun p => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtype (q := fun p => P.IsFrontier A p ∨
        (A p ∧ C.kind p.1 = .lake)) fun e => e.elim (fun e => e.1) fun e => e.1)).trans
      (subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun p => Prop.disjoint_iff.2 ?_)))
    · rw [Subtype.ext_iff, hg', pieceGlue_eq_self_iff p.2]
      exact ⟨fun ⟨_, e⟩ => e.elim (fun e => Or.inr ⟨p.2, e⟩) Or.inl,
        fun e => ⟨p.2, e.elim Or.inr fun e => Or.inl e.2⟩⟩
    · rintro ⟨hf, e⟩
      have := hf.kind_eq
      rw [e.2] at this
      cases this
  exact ⟨g, hg', hopen, hag, hfix⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim
