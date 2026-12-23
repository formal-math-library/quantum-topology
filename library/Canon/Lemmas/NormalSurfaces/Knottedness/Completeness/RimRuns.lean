/-
Rim runs on the frontier of a set of curves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimSide

/-!
# Rim runs on a frontier

The sides on the upper side of a surface where a set of curves ends are seen from both ends and
meet an even number at a time away from the lakes, as round a point the set is entered as often as
it is left. So they form circles and paths between the lakes, and those joined to a given side
hold one circle or one path: a rim run. An untouched surface colours joined sides alike.

## Main definitions

* `PatternedComplex.Pattern.IsFrontierSide`: the sides where a set of curves ends.
* `PatternedComplex.Pattern.rimJoin`: sides joined along curves and at points off the lakes.

## Main results

* `exists_subset_ends_le_two`: the count, for any involution on ends at vertices.
* `PatternedComplex.Pattern.exists_isRimRun_subset`: the run.
* `PatternedComplex.Pattern.IsColouring.apply_beside_eq_of_rimJoin`: one colour along it.
-/

namespace NormalSurfaces.Knottedness

open Equiv Finset

/-- **Joined ends bound a path**: if two edges are joined by the involution and at vertices
that are not special, a mod-2 chain of edges, invariant under the involution, has boundary their
two ends away from special vertices and holds at special vertices just those two edges. -/
theorem exists_weight_of_eqvGen {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    {m : X → X} (hm : ∀ x, m (m x) = x) (k : X → V) (Sp : V → Prop) {R : Finset X} {x y : X}
    (h : Relation.EqvGen (fun x y => x ∈ R ∧ y ∈ R ∧ (y = m x ∨ ¬ Sp (k x) ∧ k y = k x)) x y) :
    ∃ w : X → ZMod 2, (∀ z, w z ≠ 0 → z ∈ R) ∧ (∀ z, w (m z) = w z) ∧
      (∀ v, ¬ Sp v → ∑ z with k z = v, w z =
        (if k x = v then 1 else 0) + if k y = v then 1 else 0) ∧
      ∀ z, Sp (k z) → w z = (if z = x then 1 else 0) + if z = y then 1 else 0 := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, hy, rfl | ⟨hxs, hk⟩⟩ := hxy
    · refine ⟨fun z => (if z = x then 1 else 0) + if z = m x then 1 else 0, fun z hz => ?_,
        fun z => ?_, fun v _ => ?_, fun _ _ => rfl⟩
      · by_contra hzR
        simp only [if_neg (fun e : z = x => hzR (e ▸ hx)),
          if_neg (fun e : z = m x => hzR (e ▸ hy))] at hz
        exact hz (add_zero 0)
      · have e₁ : m z = x ↔ z = m x := ⟨fun e => by rw [← e, hm], fun e => by rw [e, hm]⟩
        have e₂ : m z = m x ↔ z = x :=
          ⟨fun e => by simpa [hm] using congrArg m e, fun e => by rw [e]⟩
        simp only [e₁, e₂]
        exact add_comm _ _
      · simp [sum_add_distrib, Finset.sum_ite_eq']
    · refine ⟨0, fun _ h => absurd rfl h, fun _ => rfl, fun v _ => ?_, fun z hz => ?_⟩
      · simp [hk, CharTwo.add_self_eq_zero]
      · rw [if_neg (fun e : z = x => hxs (e ▸ hz)), if_neg (fun e : z = y => hxs (hk ▸ e ▸ hz))]
        rfl
  | refl x =>
    exact ⟨0, fun _ h => absurd rfl h, fun _ => rfl,
      fun v _ => by simp [CharTwo.add_self_eq_zero], fun z _ => by simp [CharTwo.add_self_eq_zero]⟩
  | symm x y _ ih =>
    obtain ⟨w, h1, h2, h3, h4⟩ := ih
    exact ⟨w, h1, h2, fun v hv => by rw [h3 v hv, add_comm],
      fun z hz => by rw [h4 z hz, add_comm]⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨w, h1, h2, h3, h4⟩ := ih
    obtain ⟨w', h1', h2', h3', h4'⟩ := ih'
    refine ⟨fun u => w u + w' u, fun u hu => ?_, fun u => by simp only [h2 u, h2' u],
      fun v hv => ?_, fun u hu => ?_⟩
    · by_contra hu'
      simp only [not_not.1 fun h => hu' (h1 u h), not_not.1 fun h => hu' (h1' u h)] at hu
      exact hu (add_zero 0)
    · rw [sum_add_distrib, h3 v hv, h3' v hv, add_assoc, ← add_assoc (if k y = v then 1 else 0),
        CharTwo.add_self_eq_zero, zero_add]
    · simp only [h4 u hu, h4' u hu]
      rw [add_assoc, ← add_assoc (if u = y then 1 else 0), CharTwo.add_self_eq_zero, zero_add]

/-- **A set of edges even away from special vertices holds a set of the same kind with two
special ends at most**: a circle or a path between two special ends. -/
theorem exists_subset_ends_le_two {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    {m : X → X} (hm : ∀ x, m (m x) = x) (hne : ∀ x, m x ≠ x) (k : X → V) (Sp : V → Prop)
    [DecidablePred Sp] {R : Finset X} (hnon : R.Nonempty) (hR : ∀ x ∈ R, m x ∈ R)
    (heven : ∀ x ∈ R, ¬ Sp (k x) → Even (R.filter fun y => k y = k x).card) :
    ∃ T ⊆ R, T.Nonempty ∧ (∀ x ∈ T, m x ∈ T) ∧
      (∀ x ∈ T, ¬ Sp (k x) → Even (T.filter fun y => k y = k x).card) ∧
      (T.filter fun x => Sp (k x)).card ≤ 2 := by
  classical
  by_cases hsp : ∀ x ∈ R, ¬ Sp (k x)
  · refine ⟨R, subset_rfl, hnon, hR, heven, ?_⟩
    rw [filter_eq_empty_iff.2 hsp]
    simp
  push Not at hsp
  obtain ⟨a, ha, hka⟩ := hsp
  let r : X → X → Prop := fun x y => x ∈ R ∧ y ∈ R ∧ (y = m x ∨ ¬ Sp (k x) ∧ k y = k x)
  let K : Finset X := R.filter fun y => Relation.EqvGen r a y
  have hstep : ∀ x y, x ∈ K → r x y → y ∈ K := fun x y hx hxy =>
    mem_filter.2 ⟨hxy.2.1, .trans _ _ _ (mem_filter.1 hx).2 (.rel _ _ hxy)⟩
  -- the class of an end has another end
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ K.filter (fun y => Sp (k y)), b ≠ a := by
    have haK : a ∈ K.filter fun y => Sp (k y) :=
      mem_filter.2 ⟨mem_filter.2 ⟨ha, .refl a⟩, hka⟩
    refine exists_mem_ne (lt_of_le_of_ne (card_pos.2 ⟨a, haK⟩) fun e => ?_) a
    have hK : Even K.card := even_card_of_involution K m (fun x hx => hstep x _ hx
      ⟨(mem_filter.1 hx).1, hR x (mem_filter.1 hx).1, .inl rfl⟩) (fun x _ => hm x) fun x _ => hne x
    have hoff : Even (K.filter fun y => ¬ Sp (k y)).card := by
      rw [card_eq_sum_card_image k]
      refine even_sum _ fun v hv => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      obtain ⟨hxK, hxs⟩ := mem_filter.1 hx
      refine (congrArg Even (congrArg Finset.card ?_)).mpr (heven x (mem_filter.1 hxK).1 hxs)
      ext y
      simp only [mem_filter]
      refine ⟨fun h => ⟨(mem_filter.1 h.1.1).1, h.2⟩, fun h => ?_⟩
      have hy := hstep x y hxK ⟨(mem_filter.1 hxK).1, h.1, .inr ⟨hxs, h.2⟩⟩
      exact ⟨⟨hy, by rw [h.2]; exact hxs⟩, h.2⟩
    have := card_filter_add_card_filter_not (s := K) fun y => Sp (k y)
    rw [← e] at this
    rw [Nat.even_iff] at hK hoff
    omega
  obtain ⟨hbK, hkb⟩ := mem_filter.1 hb
  -- a path between them
  obtain ⟨w, hwR, hwm, hwv, hwz⟩ :=
    exists_weight_of_eqvGen hm k Sp (mem_filter.1 hbK).2
  let T : Finset X := univ.filter fun z => w z ≠ 0
  refine ⟨T, fun z hz => hwR z (mem_filter.1 hz).2, ⟨a, mem_filter.2 ⟨mem_univ a, ?_⟩⟩,
    fun z hz => mem_filter.2 ⟨mem_univ _, by rw [hwm]; exact (mem_filter.1 hz).2⟩,
    fun z _ hz => ?_, (card_le_card (t := {a, b}) fun z hz => ?_).trans card_le_two⟩
  · rw [hwz a hka, if_pos rfl, if_neg fun e => hba e.symm]
    decide
  · have h0 := hwv (k z) hz
    rw [if_neg (fun e : k a = k z => hz (e ▸ hka)), if_neg (fun e : k b = k z => hz (e ▸ hkb)),
      add_zero] at h0
    have hval : ∀ t : ZMod 2, t = if t ≠ 0 then 1 else 0 := by decide
    rw [sum_congr rfl fun y _ => hval (w y), sum_boole, ZMod.natCast_eq_zero_iff_even,
      filter_filter] at h0
    refine (congrArg Even (congrArg Finset.card ?_)).mpr h0
    ext y
    simp [T, and_comm]
  · obtain ⟨hzT, hzs⟩ := mem_filter.1 hz
    have hz0 := (mem_filter.1 hzT).2
    rw [hwz z hzs] at hz0
    by_contra hno
    simp only [mem_insert, mem_singleton, not_or] at hno
    simp [hno.1, hno.2] at hz0

namespace PatternedComplex.Pattern

open StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **Rim sides closed at their curves and even off the lakes hold a rim run.** -/
theorem exists_isRimRun {R₀ : Finset (Point P.count)} (hnon : R₀.Nonempty)
    (hkind : ∀ p ∈ R₀, C.kind p.1 = .glued) (hsign : ∀ p ∈ R₀, s p = false)
    (hmate : ∀ p ∈ R₀, P.gluePoint (P.arc p) ∈ R₀)
    (heven : ∀ p ∈ R₀,
      (∀ u, circleSetoid P.flipPoint P.gluePoint (P.arc p) u → C.kind u.1 ≠ .lake) →
      Even (Nat.card {q // q ∈ R₀ ∧ circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc q)})) :
    ∃ R ⊆ R₀, P.IsRimRun s R := by
  classical
  let X := {p : Point P.count // C.kind p.1 = .glued}
  let m : X → X := fun p => ⟨P.gluePoint (P.arc p.1), by
    rw [fst_gluePoint, C.kind_glue, P.kind_arc, p.2]⟩
  have hm : ∀ x, m (m x) = x := fun x => Subtype.ext (by
    simp only [m, P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint])
  have hmne : ∀ x, m x ≠ x := fun x e =>
    not_sameRegion_gluePoint x.2 (P.sameRegion_arc x.1)
      (show C.SameRegion x.1.1 (m x).1.1 by rw [e]; exact Perm.SameCycle.refl _ _)
  let k : X → Quotient (circleSetoid P.flipPoint P.gluePoint) := fun x => ⟦P.arc x.1⟧
  let Sp : Quotient (circleSetoid P.flipPoint P.gluePoint) → Prop :=
    fun c => ∃ u, C.kind u.1 = .lake ∧ (⟦u⟧ : Quotient (circleSetoid P.flipPoint P.gluePoint)) = c
  let R₁ : Finset X := R₀.subtype _
  have hcard : ∀ (T : Finset X) (q : Point P.count → Prop),
      Nat.card {p // p ∈ T.map (Function.Embedding.subtype _) ∧ q p} =
        (T.filter fun x => q x.1).card := fun T q => by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun p => ⟨⟨p.1, ?_⟩, ?_⟩, invFun := fun x => ⟨x.1.1, ?_⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · obtain ⟨x, -, hx⟩ := Finset.mem_map.1 p.2.1
      exact hx ▸ x.2
    · obtain ⟨x, hx, hxp⟩ := Finset.mem_map.1 p.2.1
      exact Finset.mem_filter.2 ⟨(show x = ⟨p.1, _⟩ from Subtype.ext hxp) ▸ hx, p.2.2⟩
    · exact ⟨Finset.mem_map.2 ⟨x.1, (Finset.mem_filter.1 x.2).1, rfl⟩,
        (Finset.mem_filter.1 x.2).2⟩
  have hR₁ : R₁.map (Function.Embedding.subtype _) = R₀ :=
    Finset.subtype_map_of_mem hkind
  have hmem : ∀ {x : X}, x ∈ R₁ ↔ x.1 ∈ R₀ := fun {x} => Finset.mem_subtype
  have hoff : ∀ x : X, ¬ Sp (k x) ↔
      ∀ u, circleSetoid P.flipPoint P.gluePoint (P.arc x.1) u → C.kind u.1 ≠ .lake := fun x =>
    ⟨fun h u hu hk => h ⟨u, hk, Quotient.sound (Setoid.symm' _ hu)⟩,
      fun h ⟨u, hk, e⟩ => h u (Setoid.symm' _ (Quotient.exact e)) hk⟩
  have hfib : ∀ (T : Finset X) (x : X), (T.filter fun y => k y = k x).card =
      Nat.card {q // q ∈ T.map (Function.Embedding.subtype _) ∧
        circleSetoid P.flipPoint P.gluePoint (P.arc x.1) (P.arc q)} := fun T x => by
    rw [hcard]
    refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
    exact ⟨fun e => Setoid.symm' _ (Quotient.exact e), fun e => Quotient.sound (Setoid.symm' _ e)⟩
  obtain ⟨p₀, hp₀⟩ := hnon
  obtain ⟨T, hT, hTne, hTm, hTeven, hTends⟩ := exists_subset_ends_le_two hm hmne k Sp (R := R₁)
    ⟨⟨p₀, hkind p₀ hp₀⟩, hmem.2 hp₀⟩ (fun x hx => hmem.2 (hmate _ (hmem.1 hx)))
    fun x hx hxs => by
      rw [hfib, hR₁]
      exact heven _ (hmem.1 hx) ((hoff x).1 hxs)
  refine ⟨T.map (Function.Embedding.subtype _), fun p hp => ?_, hTne.map, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp hlake => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact hmem.1 (hT hx)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
    exact x.2
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact hsign _ (hmem.1 (hT hx))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mem_map.2 ⟨m x, hTm x hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact (congrArg Even (hfib T x)).mp (hTeven x hx ((hoff x).2 hlake))
  · refine le_of_eq_of_le ?_ hTends
    refine (hcard T fun q => ∃ u, C.kind u.1 = .lake ∧
      circleSetoid P.flipPoint P.gluePoint (P.arc q) u).trans (congrArg Finset.card ?_)
    convert Finset.filter_congr (s := T) fun x _ => ?_ using 2
    exact ⟨fun ⟨u, hk, hu⟩ => ⟨u, hk, Quotient.sound (Setoid.symm' _ hu)⟩,
      fun ⟨u, hk, hu⟩ => ⟨u, hk, Setoid.symm' _ (Quotient.exact hu)⟩⟩

variable (P s) in
/-- A side on the upper side of the surface where a set of curves ends. -/
def IsFrontierSide (T : Point P.count → Prop) (p : Point P.count) : Prop :=
  C.kind p.1 = .glued ∧ s p = false ∧ ¬ (T p ↔ T (P.gluePoint p))

variable (P) in
/-- Sides of a set joined by their curves and at their points away from the lakes. -/
def rimJoin (F : Point P.count → Prop) : Setoid (Point P.count) :=
  Relation.EqvGen.setoid fun p q => F p ∧ F q ∧ (q = P.gluePoint (P.arc p) ∨
    circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc q) ∧
      ∀ u, circleSetoid P.flipPoint P.gluePoint (P.arc p) u → C.kind u.1 ≠ .lake)

variable {T : Point P.count → Prop}

/-- A frontier side is seen from both its curves. -/
theorem IsFrontierSide.mate (hs : P.IsCoorientation s) (harc : ∀ p, T (P.arc p) ↔ T p)
    {p : Point P.count} (hp : P.IsFrontierSide s T p) :
    P.IsFrontierSide s T (P.gluePoint (P.arc p)) := by
  refine ⟨by rw [fst_gluePoint, C.kind_glue, P.kind_arc, hp.1], ?_, fun e => hp.2.2 ?_⟩
  · rw [hs.glue _ ((P.kind_arc p).trans hp.1), hs.arc, hp.2.1]
    rfl
  · rw [P.gluePoint_gluePoint, ← P.arc_gluePoint, harc, harc] at e
    exact e.symm

/-- **Away from the lakes evenly many frontier sides meet**: round a point the set is entered as
often as it is left. -/
theorem even_card_frontierSides (hs : P.IsCoorientation s) (harc : ∀ p, T (P.arc p) ↔ T p)
    (hflip : ∀ p, T (P.flipPoint p) ↔ T p) {v : Point P.count}
    (hv : ∀ u, circleSetoid P.flipPoint P.gluePoint v u → C.kind u.1 ≠ .lake) :
    Even (Nat.card {q // P.IsFrontierSide s T q ∧
      circleSetoid P.flipPoint P.gluePoint v (P.arc q)}) := by
  classical
  have hg : ∀ u, circleSetoid P.flipPoint P.gluePoint v u → C.kind u.1 = .glued := fun u hu => by
    cases hk : C.kind u.1 with
    | glued => rfl
    | lake => exact absurd hk (hv u hu)
    | cap => exact absurd hk (P.kind_ne_cap u)
  let K : Finset (Point P.count) := {u | circleSetoid P.flipPoint P.gluePoint v u}
  have hK : ∀ {u}, u ∈ K ↔ circleSetoid P.flipPoint P.gluePoint v u := fun {u} => by simp [K]
  have hKg : ∀ u, u ∈ K → P.gluePoint u ∈ K := fun u hu =>
    hK.2 (Setoid.trans' _ (hK.1 hu) (circleSetoid_right _ _ u))
  let t : Point P.count → ZMod 2 := fun u => if T u then 1 else 0
  have hall : ∑ u ∈ K, t u = 0 := Finset.sum_involution (fun u _ => P.flipPoint u)
    (fun u _ => by rw [show t (P.flipPoint u) = t u from if_congr (hflip u) rfl rfl,
      CharTwo.add_self_eq_zero])
    (fun u _ _ => P.flipPoint_ne u)
    (fun u hu => hK.2 (Setoid.trans' _ (hK.1 hu) (circleSetoid_left _ _ u)))
    fun u _ => P.flipPoint_flipPoint u
  have hswap : ∑ u ∈ K with s u = true, t (P.gluePoint u) = ∑ u ∈ K with ¬ s u = true, t u := by
    refine Finset.sum_nbij' P.gluePoint P.gluePoint (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => P.gluePoint_gluePoint u) (fun u _ => P.gluePoint_gluePoint u) fun _ _ => rfl
    all_goals
      obtain ⟨huK, hus⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_filter.2 ⟨hKg u huK, ?_⟩
      rw [hs.glue u (hg u (hK.1 huK))]
      simpa using hus
  have h0 : ∑ u ∈ K with s u = true,
      (if T u ↔ T (P.gluePoint u) then (0 : ZMod 2) else 1) = 0 := by
    refine Eq.trans ?_ hall
    rw [← Finset.sum_filter_add_sum_filter_not K (fun u => s u = true), ← hswap,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : T u <;> by_cases h' : T (P.gluePoint u) <;>
      simp [t, h, h', CharTwo.add_self_eq_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one,
    ZMod.natCast_eq_zero_iff_even, Finset.filter_filter] at h0
  refine (congrArg Even ?_).mpr h0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' P.arc P.arc (fun q hq => ?_) (fun u hu => ?_)
    (fun q _ => P.arc_arc q) fun u _ => P.arc_arc u
  · obtain ⟨-, ⟨-, hqs, hqT⟩, hqv⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨hK.2 hqv, by rw [hs.arc, hqs]; rfl, fun e => hqT ?_⟩
    rwa [← P.arc_gluePoint, harc, harc] at e
  · obtain ⟨huK, hus, huT⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_, fun e => huT ?_⟩, ?_⟩
    · rw [P.kind_arc]
      exact hg u (hK.1 huK)
    · rw [hs.arc, hus]
      rfl
    · rwa [← P.arc_gluePoint, harc, harc] at e
    · rw [P.arc_arc]
      exact hK.1 huK

/-- **A rim run on a frontier**, of sides joined to a given one. -/
theorem exists_isRimRun_subset (hs : P.IsCoorientation s) (harc : ∀ p, T (P.arc p) ↔ T p)
    (hflip : ∀ p, T (P.flipPoint p) ↔ T p) {p₀ : Point P.count}
    (hp₀ : P.IsFrontierSide s T p₀) :
    ∃ R, P.IsRimRun s R ∧ ∀ q ∈ R,
      P.IsFrontierSide s T q ∧ P.rimJoin (P.IsFrontierSide s T) p₀ q := by
  classical
  let F : Finset (Point P.count) :=
    {q | P.IsFrontierSide s T q ∧ P.rimJoin (P.IsFrontierSide s T) p₀ q}
  have hF : ∀ {q}, q ∈ F ↔ P.IsFrontierSide s T q ∧ P.rimJoin (P.IsFrontierSide s T) p₀ q :=
    fun {q} => by simp [F]
  obtain ⟨R, hR, hrun⟩ := exists_isRimRun (s := s) (R₀ := F) ⟨p₀, hF.2 ⟨hp₀, Setoid.refl' _ _⟩⟩
    (fun p hp => (hF.1 hp).1.1) (fun p hp => (hF.1 hp).1.2.1)
    (fun p hp => hF.2 ⟨(hF.1 hp).1.mate hs harc, Setoid.trans' _ (hF.1 hp).2
      (Relation.EqvGen.rel _ _ ⟨(hF.1 hp).1, (hF.1 hp).1.mate hs harc, .inl rfl⟩)⟩)
    fun p hp hno => by
      obtain ⟨hpF, hpj⟩ := hF.1 hp
      refine (congrArg Even (Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_))).mpr
        (even_card_frontierSides hs harc hflip hno)
      exact ⟨fun h => ⟨(hF.1 h.1).1, h.2⟩, fun h => ⟨hF.2 ⟨h.1, Setoid.trans' _ hpj
        (Relation.EqvGen.rel _ _ ⟨hpF, h.1, .inr ⟨h.2, hno⟩⟩)⟩, h.2⟩⟩
  exact ⟨R, hrun, fun q hq => hF.1 (hR hq)⟩

/-- **An untouched colour is constant along joined sides**, seen from the new lakes above. -/
theorem IsColouring.apply_beside_eq_of_rimJoin {L : (C.cut P).Pattern}
    {col : Place L.count → Bool}
    (hc : L.IsColouring col) (hs : P.IsCoorientation s) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices) {F : Point P.count → Prop}
    (hkind : ∀ p, F p → C.kind p.1 = .glued) (hsign : ∀ p, F p → s p = false)
    (hfree : ∀ p, F p → L.count (cutEquiv P (.beside p)) = 0) {p q : Point P.count}
    (h : P.rimJoin F p q) :
    col ⟨cutEquiv P (.beside q), 0⟩ = col ⟨cutEquiv P (.beside p), 0⟩ := by
  have hlake : ∀ p, (C.cut P).kind (cutEquiv P (.beside p)) = .lake := fun p => cut_kind P _
  induction h with
  | rel p q h =>
    obtain ⟨hp, hq, rfl | ⟨hv, -⟩⟩ := h
    · rw [← hc.apply_mateGap (x := ⟨cutEquiv P (.beside p), 0⟩) (hlake p)]
      refine congrArg col (Place.ext_val ?_ ?_)
      · rw [fst_mateGap, boundaryMate_beside, if_pos (hkind p hp)]
      · simp [val_mateGap, hfree p hp]
    · exact hc.apply_eq_of_vertexSetoid hsep hreg (hlake p) (by rw [hlake]; decide)
        ((vertexSetoid_beside_iff hs).2 ⟨hv, by rw [hsign p hp, hsign q hq]⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
