/-
The orbits of the system of a gluing are the components of its pieces.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Blocks
import Canon.Lemmas.NormalSurfaces.OrbitCount.Classes
import Canon.Lemmas.NormalSurfaces.OrbitCount.Lifts

/-!
# Orbits and components

The orbits with parity of `systemPairings` correspond to the classes of pieces under shared arcs:
the weight of an orbit is the sum over the class and an orbit is odd when the class has no signs.

## Main results

* `OrbitCount.census_systemPairings`: the census is that of the classes.
* `OrbitCount.count_census_systemPairings`: the number of orbits with given weight and parity.
* `OrbitCount.isEdgeChoice_leastEdges`: the least edges of the classes are an edge choice.
-/

namespace NormalSurfaces.OrbitCount

open Relation Finset

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ)

/-- A shared arc between two pieces, with its change of sign. -/
def ArcStep (p q : Piece n) (o : Bool) : Prop :=
  ∃ (a b : Fin 4) (i : ℕ) (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)),
    G.pairing (p.1, a) = some (f, σ) ∧ SharesArc G x p q a b i ∧
      o = flips σ p.2.1 q.2.1 b

/-- The pieces of the class of a piece. -/
noncomputable def componentPieces (p : Piece n) : Finset (Piece n) :=
  letI := Classical.decPred (SameComponent G x p)
  (allPieces x).filter (SameComponent G x p)

/-- The relation of the system on the lifts of numbers. -/
def systemEdge (u v : ℕ × Bool) : Prop := ∃ p ∈ systemPairings G x, p.Edge u v

variable {G x}

/-- The classes of arcs with signs are the classes of pieces. -/
theorem eqvGen_arcStep_iff {p q : Piece n} :
    EqvGen (fun p q => ∃ o, ArcStep G x p q o) p q ↔ SameComponent G x p q :=
  eqvGen_congr (fun _ _ ⟨_, a, b, i, _, _, _, hs, _⟩ => .rel _ _ ⟨a, b, i, hs⟩)
    (fun _ _ ⟨a, b, i, hs⟩ => by
      obtain ⟨f, σ, hf, -⟩ := id hs
      exact .rel _ _ ⟨_, a, b, i, f, σ, hf, hs, rfl⟩) p q

/-- Lifted classes project to classes. -/
theorem sameComponent_of_eqvGen_liftedRel {u v : Piece n × Bool}
    (h : EqvGen (LiftedRel (ArcStep G x)) u v) : SameComponent G x u.1 v.1 :=
  eqvGen_arcStep_iff.1 (eqvGen_of_eqvGen_liftedRel h)

/-- **The parity criterion.**  A class has signs exactly when it joins the two lifts of none of
its pieces. -/
theorem isOrientableComponent_iff (p : Piece n) :
    IsOrientableComponent G x p ↔
      ∀ q, SameComponent G x p q → ¬ EqvGen (LiftedRel (ArcStep G x)) (q, false) (q, true) := by
  classical
  constructor
  · rintro ⟨ε, hε⟩ q hq h
    have key : ∀ u v : Piece n × Bool, EqvGen (LiftedRel (ArcStep G x)) u v →
        SameComponent G x p u.1 →
        Bool.xor u.2 (ε u.1) = Bool.xor v.2 (ε v.1) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨_, ⟨a, b, i, f, σ, hf, hs, rfl⟩, hv⟩ := huv
        intro hu
        rw [hv, hε _ _ a b i hu hs f σ hf]
        cases u.2 <;> cases ε u.1 <;> cases flips σ u.1.2.1 v.1.2.1 b <;> rfl
      | refl u => exact fun _ => rfl
      | symm u v huv ih =>
        exact fun hv => (ih (.trans _ _ _ hv
          (.symm _ _ (sameComponent_of_eqvGen_liftedRel huv)))).symm
      | trans u v w huv _ ih₁ ih₂ =>
        exact fun hu => (ih₁ hu).trans
          (ih₂ (.trans _ _ _ hu (sameComponent_of_eqvGen_liftedRel huv)))
    have := key _ _ h hq
    revert this
    cases ε q <;> simp
  · intro hodd
    have uniq : ∀ q s s', SameComponent G x p q →
        EqvGen (LiftedRel (ArcStep G x)) (p, false) (q, s) →
        EqvGen (LiftedRel (ArcStep G x)) (p, false) (q, s') → s = s' := by
      intro q s s' hq h h'
      by_contra hne
      have h'' := EqvGen.trans _ _ _ (EqvGen.symm _ _ h) h'
      cases s <;> cases s' <;> try exact absurd rfl hne
      · exact hodd q hq h''
      · exact hodd q hq (.symm _ _ h'')
    refine ⟨fun q => decide (EqvGen (LiftedRel (ArcStep G x)) (p, false) (q, true)),
      fun q r a b i hq hs f σ hf => ?_⟩
    obtain ⟨s, hsq⟩ := (exists_liftedRel (eqvGen_arcStep_iff.2 hq)).1 false
    have hr := EqvGen.trans _ _ _ hsq (EqvGen.rel _ _
      (show LiftedRel (ArcStep G x) (q, s) (r, Bool.xor s (flips σ q.2.1 r.2.1 b)) from
        ⟨_, ⟨a, b, i, f, σ, hf, hs, rfl⟩, rfl⟩))
    have hval : ∀ (q : Piece n) (s : Bool), SameComponent G x p q →
        EqvGen (LiftedRel (ArcStep G x)) (p, false) (q, s) →
        decide (EqvGen (LiftedRel (ArcStep G x)) (p, false) (q, true)) = s := by
      intro q s hq h
      cases s
      · exact decide_eq_false fun h' => Bool.false_ne_true (uniq q _ _ hq h h')
      · exact decide_eq_true h
    dsimp only
    rw [hval q s hq hsq, hval r _ (sameComponent_of_eqvGen_liftedRel hr) hr]

/-- Orientability belongs to the class. -/
theorem isOrientableComponent_congr {p q : Piece n} (h : SameComponent G x p q) :
    IsOrientableComponent G x p ↔ IsOrientableComponent G x q := by
  have key : ∀ {p q}, SameComponent G x p q → IsOrientableComponent G x p →
      IsOrientableComponent G x q := fun h ⟨ε, hε⟩ =>
    ⟨ε, fun r r' a b i hr => hε r r' a b i (.trans _ _ _ h hr)⟩
  exact ⟨key h, key (.symm _ _ h)⟩

/-- A class has pieces of the coordinates only, unless it is a single piece. -/
theorem mem_allPieces_of_sameComponent {p q : Piece n} (h : SameComponent G x p q) :
    p = q ∨ p ∈ allPieces x ∧ q ∈ allPieces x := by
  induction h with
  | rel p q h =>
    obtain ⟨a, b, i, hs⟩ := h
    exact .inr hs.mem
  | refl p => exact .inl rfl
  | symm p q _ ih => exact ih.imp Eq.symm And.symm
  | trans p q r _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      · exact .inr h₁
      · exact .inr ⟨h₁.1, h₂.2⟩

/-- **The lifted classes are those of the system.** -/
theorem eqvGen_systemEdge_iff {p q : Piece n} (hp : p ∈ allPieces x) (hq : q ∈ allPieces x)
    (s s' : Bool) :
    EqvGen (systemEdge G x) (position x p, s) (position x q, s') ↔
      EqvGen (LiftedRel (ArcStep G x)) (p, s) (q, s') := by
  refine eqvGen_position_iff (position_injOn x)
    (fun _ _ _ ⟨_, _, _, _, _, _, hs, _⟩ => ⟨hs.mem.1, hs.mem.2⟩) (fun u v => ?_) hp hq s s'
  refine (exists_edge_systemPairings_iff G x u v).trans ⟨?_, ?_⟩
  · rintro ⟨p, q, a, b, i, f, σ, hf, hs, hu, hv, hpar⟩
    exact ⟨p, q, _, ⟨a, b, i, f, σ, hf, hs, rfl⟩, hu, hv, hpar⟩
  · rintro ⟨p, q, _, ⟨a, b, i, f, σ, hf, hs, rfl⟩, hu, hv, hpar⟩
    exact ⟨p, q, a, b, i, f, σ, hf, hs, hu, hv, hpar⟩

/-- Membership in a class. -/
theorem mem_componentPieces {p q : Piece n} :
    q ∈ componentPieces G x p ↔ q ∈ allPieces x ∧ SameComponent G x p q := by
  simp [componentPieces]

/-- The orbit of the number of a piece is the numbers of its class. -/
theorem orbit_position {p : Piece n} (hp : p ∈ allPieces x) :
    orbit (total x) (systemEdge G x) (position x p) =
      (componentPieces G x p).image (position x) := by
  classical
  ext y
  simp only [orbit, mem_filter, mem_image, mem_componentPieces]
  constructor
  · rintro ⟨hy, s, s', h⟩
    rw [← image_position x, mem_image] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨q,
      ⟨hq, sameComponent_of_eqvGen_liftedRel ((eqvGen_systemEdge_iff hp hq s s').1 h)⟩,
      rfl⟩
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    obtain ⟨s', h⟩ := (exists_liftedRel (eqvGen_arcStep_iff.2 hs)).1 false
    exact ⟨image_position x ▸ mem_image_of_mem _ hq, false, s',
      (eqvGen_systemEdge_iff hp hq _ _).2 h⟩

open scoped Classical in
/-- **The census of the system is that of the classes of pieces.** -/
theorem census_systemPairings {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (w : Piece n → M) (hf : ∀ p ∈ allPieces x, f (position x p) = w p) :
    census (total x) (systemEdge G x) f =
      ((allPieces x).image (componentPieces G x)).val.map fun c =>
        (∑ q ∈ c, w q, decide (∃ q ∈ c, ¬ IsOrientableComponent G x q)) := by
  have himg : (range (total x)).image (orbit (total x) (systemEdge G x)) =
      ((allPieces x).image (componentPieces G x)).image (fun c => c.image (position x)) := by
    rw [← image_position x, image_image, image_image]
    exact image_congr fun p hp => by
      simp [orbit_position (G := G) (mem_coe.1 hp)]
  have hsub : ∀ c ∈ (allPieces x).image (componentPieces G x), c ⊆ allPieces x := by
    intro c hc
    obtain ⟨p, -, rfl⟩ := mem_image.1 hc
    exact filter_subset _ _
  rw [census, himg, image_val_of_injOn (fun c hc d hd e => ?_), Multiset.map_map]
  · refine Multiset.map_congr rfl fun c hc => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (Finset.mem_val ▸ hc)
    have hinj : Set.InjOn (position x) (componentPieces G x p : Set (Piece n)) :=
      (position_injOn x).mono (coe_subset.2 (filter_subset _ _))
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_apply]
      rw [sum_image hinj]
      exact sum_congr rfl fun q hq => hf q (mem_componentPieces.1 hq).1
    · simp only [Function.comp_apply, decide_eq_decide, mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨q, hq, h⟩
        have hq' := (mem_componentPieces.1 hq).1
        refine ⟨q, hq, fun ho => (isOrientableComponent_iff q).1 ho q (.refl _) ?_⟩
        exact (eqvGen_systemEdge_iff hq' hq' _ _).1 h
      · rintro ⟨q, hq, h⟩
        rw [isOrientableComponent_iff] at h
        push Not at h
        obtain ⟨r, hqr, hr⟩ := h
        obtain ⟨hq', hpq⟩ := mem_componentPieces.1 hq
        have hr' : r ∈ allPieces x := by
          rcases mem_allPieces_of_sameComponent hqr with rfl | h
          exacts [hq', h.2]
        exact ⟨r, mem_componentPieces.2 ⟨hr', .trans _ _ _ hpq hqr⟩,
          (eqvGen_systemEdge_iff hr' hr' _ _).2 hr⟩
  · have key : ∀ c ⊆ allPieces x, ∀ d ⊆ allPieces x,
        c.image (position x) = d.image (position x) → c ⊆ d := by
      intro c hc d hd e q hq
      obtain ⟨q', hq', e'⟩ := mem_image.1 (e ▸ mem_image_of_mem (position x) hq)
      rwa [← position_injOn x (hd hq') (hc hq) e']
    have hc' := hsub c (mem_coe.1 hc)
    have hd' := hsub d (mem_coe.1 hd)
    exact Subset.antisymm (key c hc' d hd' e) (key d hd' c hc' e.symm)

open scoped Classical in
/-- **The number of orbits with given weight and parity** is the number of classes with this sum
and this orientability. -/
theorem count_census_systemPairings {M : Type*} [AddCommMonoid M] [DecidableEq M] (f : ℕ → M)
    (w : Piece n → M) (hf : ∀ p ∈ allPieces x, f (position x p) = w p) (m : M) (odd : Bool) :
    Multiset.count (m, odd) (census (total x) (systemEdge G x) f) =
      Nat.card {c : Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1 //
        ∃ p, Quot.mk _ p = c ∧ ∑ q ∈ componentPieces G x p.1, w q = m ∧
          (odd = true ↔ ¬ IsOrientableComponent G x p.1)} := by
  rw [census_systemPairings f w hf, Multiset.count_map]
  have hclass : ∀ p q : {p : Piece n // p ∈ allPieces x},
      componentPieces G x p.1 = componentPieces G x q.1 ↔ SameComponent G x p.1 q.1 := by
    intro p q
    refine ⟨fun e => ?_, fun h => ?_⟩
    · have : q.1 ∈ componentPieces G x q.1 := mem_componentPieces.2 ⟨q.2, .refl _⟩
      exact (mem_componentPieces.1 (e ▸ this)).2
    · ext r
      simp only [mem_componentPieces]
      exact and_congr_right fun _ =>
        ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
  have hodd : ∀ p : Piece n, p ∈ allPieces x →
      ((∃ q ∈ componentPieces G x p, ¬ IsOrientableComponent G x q) ↔
        ¬ IsOrientableComponent G x p) := fun p hp =>
    ⟨fun ⟨q, hq, h⟩ ho => h ((isOrientableComponent_congr (mem_componentPieces.1 hq).2).1 ho),
      fun h => ⟨p, mem_componentPieces.2 ⟨hp, .refl _⟩, h⟩⟩
  rw [← Finset.filter_val, Finset.card_val, ← Nat.card_eq_finsetCard]
  let F : (Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1) →
      Finset (Piece n) :=
    Quot.lift (fun p => componentPieces G x p.1) fun p q h => (hclass p q).2 h
  have hFinj : Function.Injective F := by
    intro c d e
    induction c using Quot.ind with
    | mk p =>
      induction d using Quot.ind with
      | mk q => exact Quot.sound ((hclass p q).1 e)
  symm
  refine Nat.card_eq_of_bijective (fun c => ⟨F c.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨c, p, rfl, hm, ho⟩ := c
    simp only [mem_filter, mem_image, F, Prod.ext_iff]
    refine ⟨⟨p.1, p.2, rfl⟩, hm.symm, ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hodd p.1 p.2]
    exact ho
  · exact fun c d e => Subtype.ext (hFinj (congrArg Subtype.val e :))
  · rintro ⟨c, hc⟩
    simp only [mem_filter, mem_image, Prod.ext_iff] at hc
    obtain ⟨⟨p, hp, rfl⟩, hm, ho⟩ := hc
    refine ⟨⟨Quot.mk _ ⟨p, hp⟩, ⟨p, hp⟩, rfl, hm.symm, ?_⟩, rfl⟩
    rw [ho, decide_eq_true_iff, hodd p hp]

/-- The other direction of an oriented edge. -/
def Edge.flip (e : Edge n) : Edge n := (e.1, e.2.2, e.2.1)

/-- Reversing keeps gluing. -/
theorem eqvGen_edgeGlued_flip {e e' : Edge n} (h : EqvGen (EdgeGlued G) e e') :
    EqvGen (EdgeGlued G) e.flip e'.flip := by
  induction h with
  | rel e e' h =>
    obtain ⟨a, f, σ, hf, h1, h2, rfl⟩ := h
    exact .rel _ _ ⟨a, f, σ, hf, h2, h1, rfl⟩
  | refl e => exact .refl _
  | symm e e' _ ih => exact .symm _ _ ih
  | trans e e' e'' _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Naming the same edge is symmetric. -/
theorem SameEdge.symm {e e' : Edge n} (h : SameEdge G e e') : SameEdge G e' e := by
  rcases h with h | h
  · exact .inl (.symm _ _ h)
  · exact .inr (.symm _ _ (eqvGen_edgeGlued_flip h))

/-- Naming the same edge is transitive. -/
theorem SameEdge.trans {e e' e'' : Edge n} (h : SameEdge G e e') (h' : SameEdge G e' e'') :
    SameEdge G e e'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (.trans _ _ _ h h')
  · exact .inr (.trans _ _ _ h h')
  · exact .inr (.trans _ _ _ h (eqvGen_edgeGlued_flip h'))
  · exact .inl (.trans _ _ _ h (eqvGen_edgeGlued_flip h'))

/-- The number of an oriented edge. -/
def edgeCode (e : Edge n) : ℕ := 16 * e.1.val + 4 * e.2.1.val + e.2.2.val

/-- The number determines the oriented edge. -/
theorem edgeCode_injective : Function.Injective (edgeCode (n := n)) := fun e e' h => by
  obtain ⟨t, b, c⟩ := e
  obtain ⟨t', b', c'⟩ := e'
  simp only [edgeCode] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

variable (G) in
open scoped Classical in
/-- The least oriented edge of each edge of the glued space, from the smaller corner. -/
noncomputable def leastEdges : Finset (Edge n) :=
  univ.filter fun e => e.2.1 < e.2.2 ∧
    ∀ e' : Edge n, e'.2.1 < e'.2.2 → SameEdge G e e' → edgeCode e ≤ edgeCode e'

/-- The least edges choose one edge of each class. -/
theorem isEdgeChoice_leastEdges : IsEdgeChoice G (leastEdges G) := by
  classical
  refine ⟨fun e he => (mem_filter.1 he).2.1.ne, fun e he => ?_, fun e he e' he' h => ?_⟩
  · have hne : (univ.filter fun e' : Edge n => e'.2.1 < e'.2.2 ∧ SameEdge G e e').Nonempty := by
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨e, mem_filter.2 ⟨mem_univ _, h, .inl (.refl _)⟩⟩
      · exact ⟨e.flip, mem_filter.2 ⟨mem_univ _, h, .inr (.refl _)⟩⟩
    obtain ⟨m, hm, hmin⟩ := exists_min_image _ edgeCode hne
    obtain ⟨-, hlt, hs⟩ := mem_filter.1 hm
    exact ⟨m, mem_filter.2 ⟨mem_univ _, hlt, fun e' h' hs' =>
      hmin e' (mem_filter.2 ⟨mem_univ _, h', hs.trans hs'⟩)⟩, hs⟩
  · obtain ⟨-, h1, h1'⟩ := mem_filter.1 he
    obtain ⟨-, h2, h2'⟩ := mem_filter.1 he'
    exact edgeCode_injective (le_antisymm (h1' e' h2 h) (h2' e h1 h.symm))

end NormalSurfaces.OrbitCount
