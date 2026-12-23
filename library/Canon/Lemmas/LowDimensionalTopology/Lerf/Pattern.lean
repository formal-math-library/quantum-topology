/-
Finitely many shapes of cuts, up to translation.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Sides
import Mathlib.Tactic.Group
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Finiteness

/-!
# Patterns of cuts

A cut whose set is invariant under right translation by `H` and whose class meets at most `A`
cosets of `H` is determined, after translating its point to the origin, by what it looks like in
one ball: the class, the set, the stabiliser of the class and the side.  Hence such cuts have
finitely many patterns, and two cuts with one pattern differ by a translation.

## Main results

* `LowDimensionalTopology.FarCut.exists_mul_mem_of_mem_cls`: the class is the stabiliser's orbit of a ball.
* `LowDimensionalTopology.FarCut.fg_stab`: the stabiliser is finitely generated.
* `LowDimensionalTopology.FarCut.finite_range_pattern`: there are finitely many patterns.
* `LowDimensionalTopology.FarCut.exists_translation`: cuts with one pattern differ by a translation.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K] {S : Finset K} {ρ r r' : ℕ}

theorem Near.trans {a b c : K} (h : Near S r a b) (h' : Near S r' b c) : Near S (r + r') a c := by
  obtain ⟨l, hl, hlen, rfl⟩ := h
  obtain ⟨l', hl', hlen', rfl⟩ := h'
  exact ⟨l ++ l', fun s hs => (List.mem_append.1 hs).elim (hl s) (hl' s),
    by simp only [List.length_append]; omega, endPoint_append _ _ _⟩

theorem Near.mono {a b : K} (h : Near S r a b) (hr : r ≤ r') : Near S r' a b :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans hr, h.2.2⟩

theorem Near.mul_right {a b : K} (h : Near S r a b) (k : K) : Near S r (a * k) (b * k) :=
  h.imp fun l h => ⟨h.1, h.2.1, by rw [endPoint_mul_right, h.2.2]⟩

theorem Near.symm (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) {a b : K} (h : Near S r a b) : Near S r b a := by
  obtain ⟨l, hl, hlen, rfl⟩ := h
  induction l generalizing a r with
  | nil => exact near_refl _ _ _
  | cons s l ih =>
    simp only [List.length_cons] at hlen
    have h1 : Near S l.length (endPoint (s :: l) a) (s * a) :=
      ih (fun t ht => hl t (by simp [ht])) le_rfl
    have h2 : Near S 1 (s * a) a :=
      ⟨[s⁻¹], by simp [hSinv s (hl s (by simp))], le_rfl, by simp [endPoint]⟩
    exact (h1.trans h2).mono hlen

/-- Balls of the Cayley graph are finite. -/
theorem finite_near (S : Finset K) : ∀ (r : ℕ) (a : K), {b | Near S r a b}.Finite := by
  intro r
  induction r with
  | zero =>
    intro a
    refine (Set.finite_singleton a).subset fun b hb => ?_
    obtain ⟨l, -, hlen, rfl⟩ := hb
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)]
    rfl
  | succ r ih =>
    intro a
    refine ((Set.finite_singleton a).union
      (S.finite_toSet.biUnion fun s _ => ih (s * a))).subset fun b hb => ?_
    obtain ⟨l, hl, hlen, rfl⟩ := hb
    rcases l with _ | ⟨s, l⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (hl s (by simp))
        ⟨l, fun t ht => hl t (by simp [ht]), by simpa using hlen, rfl⟩)

namespace FarCut

variable {L : Set K} {H : Subgroup K} {A : ℕ}

/-- The points of the class reached by `n` short steps from the point of the cut. -/
def reach (c : FarCut S ρ L) : ℕ → Set K
  | 0 => {c.pt}
  | n + 1 => c.reach n ∪ {x | ∃ y ∈ c.reach n, NearBoundary S ρ c.set y x}

theorem reach_subset_cls (c : FarCut S ρ L) (n : ℕ) : c.reach n ⊆ c.cls := by
  induction n with
  | zero => exact Set.singleton_subset_iff.2 c.pt_mem_cls
  | succ n ih =>
    rintro x (hx | ⟨y, hy, hxy⟩)
    exacts [ih hx, (ih hy).trans _ _ _ (Relation.EqvGen.rel _ _ hxy)]

theorem near_of_mem_reach (c : FarCut S ρ L) (n : ℕ) {x : K} (hx : x ∈ c.reach n) :
    Near S (n * ρ) c.pt x := by
  induction n generalizing x with
  | zero =>
    rw [Set.mem_singleton_iff.1 hx]
    exact near_refl _ _ _
  | succ n ih =>
    rcases hx with hx | ⟨y, hy, hxy⟩
    · exact (ih hx).mono (Nat.mul_le_mul_right _ n.le_succ)
    · exact ((ih hy).trans hxy.2.2).mono (by rw [Nat.succ_mul])

variable {c c' : FarCut S ρ L} (hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set)
include hΩ

theorem mul_mem_set_iff {h : K} (hh : h ∈ H) {x : K} : x * h ∈ c.set ↔ x ∈ c.set := by
  conv_lhs => rw [← hΩ h hh]
  exact (mul_left_injective h).mem_set_image

theorem mem_stab_of_mul_mem_cls {h : K} (hh : h ∈ H) {x : K} (hx : x ∈ c.cls)
    (hxh : x * h ∈ c.cls) : h ∈ c.stab H := by
  refine ⟨hh, ?_⟩
  have e1 : component S ρ c.set x = c.cls := component_eq_of_mem hx
  have e2 : component S ρ c.set (x * h) = c.cls := component_eq_of_mem hxh
  conv_rhs => rw [← e2, ← hΩ h hh]
  rw [component_image_mul_right, e1]

theorem mul_mem_boundary {h : K} (hh : h ∈ H) {x : K} (hx : x ∈ boundary S c.set) :
    x * h ∈ boundary S c.set := by
  rw [← hΩ h hh, boundary_image_mul_right]
  exact ⟨x, hx, rfl⟩

variable (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
  (hfin : ((QuotientGroup.mk : K → K ⧸ H) '' c.cls).Finite)
  (hA : ((QuotientGroup.mk : K → K ⧸ H) '' c.cls).ncard ≤ A)
include hSinv hfin hA

/-- The class is the orbit of a ball under the part of the stabiliser in a ball. -/
theorem exists_mul_mem_of_mem_cls {x : K} (hx : x ∈ c.cls) :
    ∃ v ∈ Subgroup.closure {v | v ∈ c.stab H ∧ Near S ((2 * A + 3) * ρ) c.pt (c.pt * v)},
      x * v⁻¹ ∈ c.cls ∧ Near S ((A + 1) * ρ) c.pt (x * v⁻¹) := by
  -- after `A` steps no new coset is reached
  obtain ⟨n, hn, hstab⟩ : ∃ n ≤ A, (QuotientGroup.mk : K → K ⧸ H) '' c.reach (n + 1) ⊆
      (QuotientGroup.mk : K → K ⧸ H) '' c.reach n := by
    by_contra hcon
    push Not at hcon
    have hfin' : ∀ n, ((QuotientGroup.mk : K → K ⧸ H) '' c.reach n).Finite := fun n =>
      hfin.subset (Set.image_mono (c.reach_subset_cls n))
    have hgrow : ∀ n ≤ A + 1, n < ((QuotientGroup.mk : K → K ⧸ H) '' c.reach n).ncard := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Set.ncard_pos (hfin' 0)]
        exact ⟨_, c.pt, rfl, rfl⟩
      | succ n ih =>
        intro hn
        have hss : (QuotientGroup.mk : K → K ⧸ H) '' c.reach n ⊂
            (QuotientGroup.mk : K → K ⧸ H) '' c.reach (n + 1) :=
          ⟨Set.image_mono Set.subset_union_left, hcon n (by omega)⟩
        exact lt_of_le_of_lt (ih (by omega)) (Set.ncard_lt_ncard hss (hfin' _))
    have h1 := hgrow (A + 1) le_rfl
    have h2 := (Set.ncard_le_ncard (Set.image_mono (c.reach_subset_cls (A + 1))) hfin).trans hA
    omega
  set T := {v | v ∈ c.stab H ∧ Near S ((2 * A + 3) * ρ) c.pt (c.pt * v)}
  let Good : K → Prop := fun x => ∃ v ∈ Subgroup.closure T, x * v⁻¹ ∈ c.reach n
  have hstep : ∀ x y, Near S ρ x y → y ∈ boundary S c.set → x ∈ c.cls → Good x → Good y := by
    rintro x y hxy hy hxc ⟨v, hv, hxv⟩
    have hvs : v ∈ c.stab H := (Subgroup.closure_le _).2 (fun w hw => hw.1) hv
    have hvH : v⁻¹ ∈ H := inv_mem hvs.1
    have hyv : y * v⁻¹ ∈ c.reach (n + 1) := Or.inr ⟨_, hxv,
      mul_mem_boundary hΩ hvH (c.cls_subset_boundary hxc), mul_mem_boundary hΩ hvH hy,
      hxy.mul_right _⟩
    obtain ⟨p, hp, hpe⟩ := hstab ⟨_, hyv, rfl⟩
    set w := p⁻¹ * (y * v⁻¹) with hw
    have hwH : w ∈ H := QuotientGroup.eq.1 hpe
    have hpw : p * w = y * v⁻¹ := by rw [hw]; group
    have hws : w ∈ c.stab H := mem_stab_of_mul_mem_cls hΩ hwH (c.reach_subset_cls n hp)
      (hpw ▸ c.reach_subset_cls _ hyv)
    have hwT : w ∈ T := by
      refine ⟨hws, ((c.near_of_mem_reach _ hyv).trans ?_).mono (r := (n + 1) * ρ + n * ρ) ?_⟩
      · rw [← hpw]
        exact ((c.near_of_mem_reach n hp).symm hSinv).mul_right w
      · rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨w * v, mul_mem (Subgroup.subset_closure hwT) hv, by
      rwa [mul_inv_rev, ← mul_assoc, ← hpw, mul_inv_cancel_right]⟩
  have key : ∀ x y, Relation.EqvGen (NearBoundary S ρ c.set) x y → x ∈ c.cls →
      (Good x ↔ Good y) := by
    intro x y h
    induction h with
    | rel x y h =>
      exact fun hx => ⟨hstep x y h.2.2 h.2.1 hx,
        hstep y x (h.2.2.symm hSinv) h.1 (hx.trans _ _ _ (Relation.EqvGen.rel _ _ h))⟩
    | refl _ => exact fun _ => Iff.rfl
    | symm x y h ih => exact fun hy => (ih (hy.trans _ _ _ (h.symm _ _))).symm
    | trans x y z h h' ih ih' => exact fun hx => (ih hx).trans (ih' (hx.trans _ _ _ h))
  have h0 : c.pt ∈ c.reach n := by
    clear hn hstab key hstep Good
    induction n with
    | zero => rfl
    | succ n ih => exact Or.inl ih
  obtain ⟨v, hv, hxv⟩ := (key c.pt x hx c.pt_mem_cls).1 ⟨1, one_mem _, by simpa using h0⟩
  exact ⟨v, hv, c.reach_subset_cls n hxv,
    (c.near_of_mem_reach n hxv).mono (Nat.mul_le_mul_right _ (by omega))⟩

/-- The part of the stabiliser in a ball generates it. -/
theorem stab_eq_closure :
    c.stab H = Subgroup.closure {v | v ∈ c.stab H ∧ Near S ((2 * A + 3) * ρ) c.pt (c.pt * v)} := by
  refine le_antisymm (fun h hh => ?_) ((Subgroup.closure_le _).2 fun w hw => hw.1)
  obtain ⟨v, hv, hmem, hnear⟩ := exists_mul_mem_of_mem_cls hΩ hSinv hfin hA
    (x := c.pt * h) (hh.2 ▸ ⟨_, c.pt_mem_cls, rfl⟩)
  have hvs : v ∈ c.stab H := (Subgroup.closure_le _).2 (fun w hw => hw.1) hv
  have : h * v⁻¹ ∈ Subgroup.closure
      {v | v ∈ c.stab H ∧ Near S ((2 * A + 3) * ρ) c.pt (c.pt * v)} :=
    Subgroup.subset_closure ⟨mul_mem hh (inv_mem hvs), by
      rw [← mul_assoc]; exact hnear.mono (Nat.mul_le_mul_right _ (by omega))⟩
  simpa using mul_mem this hv

/-- The stabiliser is finitely generated. -/
theorem fg_stab : (c.stab H).FG := by
  rw [stab_eq_closure hΩ hSinv hfin hA, Subgroup.fg_iff]
  refine ⟨_, rfl, ((finite_near S ((2 * A + 3) * ρ) c.pt).image fun x => c.pt⁻¹ * x).subset
    fun v hv => ?_⟩
  exact ⟨_, hv.2, inv_mul_cancel_left _ _⟩

omit hΩ hSinv hfin hA

/-- The look of a cut in the ball of radius `R`, its point moved to the origin. -/
def pattern (c : FarCut S ρ L) (H : Subgroup K) (R : ℕ) : Set K × Set K × Set K × Set K :=
  ({x | x * c.pt ∈ c.cls ∧ Near S R 1 x}, {x | x * c.pt ∈ c.set ∧ Near S R 1 x},
    {x | c.pt⁻¹ * x * c.pt ∈ c.stab H ∧ Near S R 1 x}, {x | x * c.pt ∈ c.side ∧ Near S R 1 x})

/-- There are finitely many patterns. -/
theorem finite_range_pattern (H : Subgroup K) (R : ℕ) :
    (Set.range fun c : FarCut S ρ L => c.pattern H R).Finite := by
  have hP := (finite_near S R (1 : K)).finite_subsets
  refine (hP.prod (hP.prod (hP.prod hP))).subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

/-- **Cuts with one pattern differ by a translation.** -/
theorem exists_translation (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hρ : 1 ≤ ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set)
    (hfin : ((QuotientGroup.mk : K → K ⧸ H) '' c.cls).Finite)
    (hA : ((QuotientGroup.mk : K → K ⧸ H) '' c.cls).ncard ≤ A)
    (hΩ' : ∀ h ∈ H, (· * h) '' c'.set = c'.set)
    (hfin' : ((QuotientGroup.mk : K → K ⧸ H) '' c'.cls).Finite)
    (hA' : ((QuotientGroup.mk : K → K ⧸ H) '' c'.cls).ncard ≤ A)
    (h : c.pattern H ((2 * A + 3) * ρ) = c'.pattern H ((2 * A + 3) * ρ)) :
    c'.side = (· * (c.pt⁻¹ * c'.pt)) '' c.side ∧
      ∀ v, v ∈ c'.stab H ↔ (c.pt⁻¹ * c'.pt) * v * (c.pt⁻¹ * c'.pt)⁻¹ ∈ c.stab H := by
  set R := (2 * A + 3) * ρ
  set k := c.pt⁻¹ * c'.pt with hk
  obtain ⟨h1, h2, h3, h4⟩ := by simpa [pattern, Prod.ext_iff] using h
  simp only [Set.ext_iff, Set.mem_ofPred_eq] at h1 h2 h3 h4
  have hconj : ∀ x : K, k * (c'.pt⁻¹ * x * c'.pt) * k⁻¹ = c.pt⁻¹ * x * c.pt := fun x => by
    rw [hk]; group
  have hstab : ∀ v, v ∈ c'.stab H ↔ k * v * k⁻¹ ∈ c.stab H := by
    intro v
    constructor
    · intro hv
      rw [stab_eq_closure hΩ' hSinv hfin' hA'] at hv
      induction hv using Subgroup.closure_induction with
      | mem w hw =>
        set x := c'.pt * w * c'.pt⁻¹
        have hx : c'.pt⁻¹ * x * c'.pt = w := by simp [x, mul_assoc]
        have hn : Near S R 1 x := by simpa [x] using hw.2.mul_right c'.pt⁻¹
        rw [← hx, hconj]
        exact ((h3 x).2 ⟨hx.symm ▸ hw.1, hn⟩).1
      | one => simp
      | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
      | inv a _ ha => simpa [mul_assoc] using inv_mem ha
    · intro hv
      rw [stab_eq_closure hΩ hSinv hfin hA] at hv
      rw [show v = k⁻¹ * (k * v * k⁻¹) * k by group]
      generalize k * v * k⁻¹ = u at hv
      induction hv using Subgroup.closure_induction with
      | mem w hw =>
        set x := c.pt * w * c.pt⁻¹
        have hx : c.pt⁻¹ * x * c.pt = w := by simp [x, mul_assoc]
        have hn : Near S R 1 x := by simpa [x] using hw.2.mul_right c.pt⁻¹
        rw [show k⁻¹ * w * k = c'.pt⁻¹ * x * c'.pt by rw [hk, ← hx]; group]
        exact ((h3 x).1 ⟨hx.symm ▸ hw.1, hn⟩).1
      | one => simp
      | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
      | inv a _ ha => simpa [mul_assoc] using inv_mem ha
  refine ⟨?_, hstab⟩
  -- classes and crossings correspond
  have hball : ∀ {s x : K}, s ∈ S → Near S ((A + 1) * ρ) 1 x → Near S R 1 (s * x) ∧ Near S R 1 x :=
    fun hs hx => ⟨(hx.trans (near_step hρ hs _)).mono
      (le_of_eq_of_le (Nat.succ_mul _ _).symm (Nat.mul_le_mul_right ρ (by omega))),
      hx.mono (Nat.mul_le_mul_right _ (by omega))⟩
  have hcls : ∀ x, x ∈ c'.cls → x * k⁻¹ ∈ c.cls ∧
      ∀ s ∈ S, (s * x ∈ c'.set ↔ s * x * k⁻¹ ∈ c.set) := by
    intro x hx
    obtain ⟨v, hv, hxv, hn⟩ := exists_mul_mem_of_mem_cls hΩ' hSinv hfin' hA' hx
    have hv' : v ∈ c'.stab H := (Subgroup.closure_le _).2 (fun w hw => hw.1) hv
    have hv'' := (hstab v).1 hv'
    set q := x * v⁻¹ * c'.pt⁻¹ with hq
    have hq' : q * c'.pt = x * v⁻¹ := by rw [hq]; group
    have hqn : Near S ((A + 1) * ρ) 1 q := by simpa [hq] using hn.mul_right c'.pt⁻¹
    have hxq : x * k⁻¹ = q * c.pt * (k * v * k⁻¹) := by rw [hq, hk]; group
    refine ⟨?_, fun s hs => ?_⟩
    · rw [hxq, ← hv''.2]
      exact ⟨_, ((h1 q).2 ⟨hq'.symm ▸ hxv, hqn.mono (Nat.mul_le_mul_right _ (by omega))⟩).1, rfl⟩
    · rw [show s * x = s * q * c'.pt * v by rw [hq]; group,
        show s * q * c'.pt * v * k⁻¹ = s * q * c.pt * (k * v * k⁻¹) by rw [hk]; group,
        mul_mem_set_iff hΩ' hv'.1, mul_mem_set_iff hΩ hv''.1]
      have := h2 (s * q)
      have hb := (hball hs hqn).1
      tauto
  have hcls' : ∀ x, x ∈ c.cls → x * k ∈ c'.cls := by
    intro x hx
    obtain ⟨v, hv, hxv, hn⟩ := exists_mul_mem_of_mem_cls hΩ hSinv hfin hA hx
    have hv' : v ∈ c.stab H := (Subgroup.closure_le _).2 (fun w hw => hw.1) hv
    have hv'' : k⁻¹ * v * k ∈ c'.stab H := (hstab _).2 (by simpa [mul_assoc] using hv')
    set q := x * v⁻¹ * c.pt⁻¹ with hq
    have hq' : q * c.pt = x * v⁻¹ := by rw [hq]; group
    have hqn : Near S R 1 q := (by simpa [hq] using hn.mul_right c.pt⁻¹ :
      Near S ((A + 1) * ρ) 1 q).mono (Nat.mul_le_mul_right _ (by omega))
    rw [show x * k = q * c'.pt * (k⁻¹ * v * k) by rw [hq, hk]; group, ← hv''.2]
    exact ⟨_, ((h1 q).1 ⟨hq'.symm ▸ hxv, hqn⟩).1, rfl⟩
  have hiff : ∀ x, x ∈ c'.cls ↔ x * k⁻¹ ∈ c.cls := fun x =>
    ⟨fun h => (hcls x h).1, fun h => by simpa using hcls' _ h⟩
  have hset : ∀ x ∈ c'.cls, x ∈ c'.set ∧ x * k⁻¹ ∈ c.set := fun x hx =>
    ⟨(c'.cls_subset_boundary hx).1, (c.cls_subset_boundary (hcls x hx).1).1⟩
  have hcross : ∀ s ∈ S, ∀ g, (Crosses c'.set c'.cls s g ↔
      Crosses ((· * k) '' c.set) ((· * k) '' c.cls) s g) := by
    intro s hs g
    simp only [Crosses, Set.image_mul_right, Set.mem_preimage]
    constructor
    · rintro (⟨-, h2', h3'⟩ | ⟨h1', -, h3'⟩)
      · exact Or.inl ⟨(hset g h3').2, fun h => h2' (((hcls g h3').2 s hs).2 (by
          simpa [mul_assoc] using h)), (hiff g).1 h3'⟩
      · refine Or.inr ⟨fun h => h1' ?_, by simpa [mul_assoc] using (hset _ h3').2,
          by simpa [mul_assoc] using (hiff _).1 h3'⟩
        have := ((hcls _ h3').2 s⁻¹ (hSinv s hs)).2
        simpa using this (by simpa [mul_assoc] using h)
    · rintro (⟨-, h2', h3'⟩ | ⟨h1', -, h3'⟩)
      · have h3'' := (hiff g).2 h3'
        exact Or.inl ⟨(hset g h3'').1, fun h => h2' (by
          simpa [mul_assoc] using ((hcls g h3'').2 s hs).1 h), h3''⟩
      · have h3'' := (hiff (s * g)).2 (by simpa [mul_assoc] using h3')
        refine Or.inr ⟨fun h => h1' ?_, (hset _ h3'').1, h3''⟩
        have := ((hcls _ h3'').2 s⁻¹ (hSinv s hs)).1
        simpa using this (by simpa using h)
  have hside : IsSide S c'.set (component S ρ c'.set c'.pt) ((· * k) '' c.side) := fun s hs g =>
    (c.isSide.image_mul_right k s hs g).trans (hcross s hs g).symm
  refine ((hside.eq_or_eq_compl hgen c'.isSide).resolve_right fun hcompl => ?_)
  have hone := h4 1
  simp only [one_mul, near_refl, and_true] at hone
  have hiff' : c'.pt ∈ c'.side ↔ c'.pt ∉ (· * k) '' c.side := by rw [hcompl]; rfl
  have : c'.pt ∈ (· * k) '' c.side ↔ c.pt ∈ c.side := by
    rw [show c'.pt = c.pt * k by rw [hk]; group]
    exact (mul_left_injective k).mem_set_image
  tauto

end FarCut

end LowDimensionalTopology
