/-
Gluing arc systems at their end points.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.ArcSystem
import Canon.Lemmas.Perm.FirstReturn

/-!
# Gluing arc systems

When end points of an arc system are identified in pairs, a first point with a last point, the
arcs concatenate.  If the first point of every interval `s` outside the set `O` of remaining
intervals is identified with the last point of `g s`, an arc that ends at `s` continues to the
interval after `g s`, so the new successor is the first return of `succ * g` to `O`, and the new
windows are the old ones and the cycles of `succ * g` that avoid `O`.

## Main definitions and results

* `ConnectedComponents.eqvGen_of_mk_eq`: the components of a quotient of a compact space.
* `Equiv.Perm.returnPerm`: the first return permutation, with `Equiv.Perm.isFirstReturn_returnPerm`
  and `Equiv.Perm.IsFirstReturn.eq_returnPerm`.
* `OpenClosedTFT.BoundaryArcs.IsGlued`: the identification.
* `OpenClosedTFT.BoundaryArcs.IsGlued.boundaryArcs`, `glue_succ`, `windowEquiv`: the glued arc
  system, its successor and its windows.
-/

open Function Set

noncomputable section

/-- The components of a quotient of a compact space with finitely many components: two components
whose images lie in one component are joined by a chain of components with identified points. -/
theorem ConnectedComponents.eqvGen_of_mk_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [Finite (ConnectedComponents X)] [T2Space Y] {q : X → Y} (hq : Continuous q)
    (hsurj : Surjective q) {r : ConnectedComponents X → ConnectedComponents X → Prop}
    (hr : ∀ u v, q u = q v →
      Relation.EqvGen r (ConnectedComponents.mk u) (ConnectedComponents.mk v))
    {u v : X} (h : ConnectedComponents.mk (q u) = ConnectedComponents.mk (q v)) :
    Relation.EqvGen r (ConnectedComponents.mk u) (ConnectedComponents.mk v) := by
  set C : Set (ConnectedComponents X) := {c | Relation.EqvGen r (ConnectedComponents.mk u) c}
  have hpre' : ∀ C : Set (ConnectedComponents X), IsClosed (ConnectedComponents.mk ⁻¹' C) := by
    intro C
    rw [← biUnion_preimage_singleton]
    refine C.toFinite.isClosed_biUnion fun c _ => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hclosed : ∀ C : Set (ConnectedComponents X),
      IsClosed (q '' (ConnectedComponents.mk ⁻¹' C)) := fun C =>
    ((hpre' C).isCompact.image hq).isClosed
  have hmem : ∀ {x : X}, q x ∈ q '' (ConnectedComponents.mk ⁻¹' C) →
      ConnectedComponents.mk x ∈ C := by
    rintro x ⟨y, hy, hyx⟩
    exact Relation.EqvGen.trans _ _ _ hy (hr _ _ hyx)
  have hpre := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponent (x := q u)) _ _ (hclosed C) (hclosed Cᶜ)
    (fun y _ => by
      obtain ⟨x, rfl⟩ := hsurj y
      by_cases hx : ConnectedComponents.mk x ∈ C
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩)
    (by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨-, hy, x, hx, rfl⟩
      exact hx (hmem hy))
  rcases hpre with h1 | h1
  · exact hmem (h1 (ConnectedComponents.coe_eq_coe'.1 h.symm))
  · obtain ⟨x, hx, hxu⟩ := h1 mem_connectedComponent
    exact absurd (hmem (x := x) ⟨u, Relation.EqvGen.refl _, hxu.symm⟩) hx

namespace Equiv.Perm

variable {α : Type*} [Finite α] (φ : Perm α) (T : Set α)

open Classical in
/-- A point of a finite set returns to `T`. -/
theorem exists_pow_mem_of_mem {t : α} (ht : t ∈ T) : ∃ k, 0 < k ∧ (φ ^ k) t ∈ T :=
  ⟨orderOf φ, orderOf_pos φ, by rwa [pow_orderOf_eq_one]⟩

open Classical in
/-- The first return permutation of `φ` to the set `T`. -/
def returnPerm : Perm T :=
  Equiv.ofBijective
    (fun t => ⟨(φ ^ Nat.find (φ.exists_pow_mem_of_mem T t.2)) t,
      (Nat.find_spec (φ.exists_pow_mem_of_mem T t.2)).2⟩)
    (Finite.injective_iff_bijective.1 fun t u h => by
      have h' := congrArg Subtype.val h
      simp only at h'
      wlog hle : Nat.find (φ.exists_pow_mem_of_mem T t.2) ≤
          Nat.find (φ.exists_pow_mem_of_mem T u.2) generalizing t u
      · exact (this u t h.symm h'.symm (le_of_not_ge hle)).symm
      rcases hle.eq_or_lt with he | hlt
      · exact Subtype.ext ((φ ^ _).injective (by rw [he] at h'; exact h'))
      · exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, pow_add, Perm.mul_apply] at h'
        have hd' : (φ ^ d) (u : α) = t := ((φ ^ _).injective h').symm
        refine Nat.find_min (φ.exists_pow_mem_of_mem T u.2) (m := d) ?_
          ⟨by omega, hd' ▸ t.2⟩
        have := (Nat.find_spec (φ.exists_pow_mem_of_mem T t.2)).1
        omega)

/-- The first return permutation is a first-return map. -/
theorem isFirstReturn_returnPerm : IsFirstReturn φ T (φ.returnPerm T) := by
  classical
  intro t
  refine ⟨Nat.find (φ.exists_pow_mem_of_mem T t.2),
    (Nat.find_spec (φ.exists_pow_mem_of_mem T t.2)).1, rfl, fun j hj hjk hmem => ?_⟩
  exact Nat.find_min (φ.exists_pow_mem_of_mem T t.2) hjk ⟨hj, hmem⟩

variable {φ T}

/-- A first-return map is the first return permutation. -/
theorem IsFirstReturn.eq_returnPerm {ψ : T → T} (h : IsFirstReturn φ T ψ) :
    ψ = φ.returnPerm T := by
  ext t
  obtain ⟨k, hk, he, hmin⟩ := h t
  obtain ⟨k', hk', he', hmin'⟩ := φ.isFirstReturn_returnPerm T t
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd (he ▸ (ψ t).2) (hmin' k hk hlt)
  · rw [he, he']
  · exact absurd (he' ▸ (φ.returnPerm T t).2) (hmin k' hk' hlt)

variable (φ T)

/-- A cycle of `φ` that avoids `T`. -/
def InnerCycle : Type _ :=
  {c : Quotient (SameCycle.setoid φ) // ∀ t ∈ T, Quotient.mk _ t ≠ c}

open Classical in
/-- The point of `T` at which a point first arrives, or its cycle if that avoids `T`. -/
def arrival (x : α) : T ⊕ φ.InnerCycle T :=
  if h : ∃ n, (φ ^ n) x ∈ T then .inl ⟨(φ ^ Nat.find h) x, Nat.find_spec h⟩
  else .inr ⟨Quotient.mk _ x, fun t ht htx => by
    obtain ⟨n, hn⟩ := (Quotient.exact htx : φ.SameCycle t x).symm.exists_nat_pow_eq
    exact h ⟨n, hn ▸ ht⟩⟩

omit [Finite α] in
/-- A point of `T` has arrived. -/
theorem arrival_of_mem [Finite α] {x : α} (hx : x ∈ T) : φ.arrival T x = .inl ⟨x, hx⟩ := by
  classical
  have h : ∃ n, (φ ^ n) x ∈ T := ⟨0, hx⟩
  rw [arrival, dif_pos h]
  congr 2
  rw [(Nat.find_eq_zero h).2 hx]
  rfl

omit [Finite α] in
/-- Outside `T` a point arrives where its image does. -/
theorem arrival_apply [Finite α] {x : α} (hx : x ∉ T) :
    φ.arrival T (φ x) = φ.arrival T x := by
  classical
  by_cases h : ∃ n, (φ ^ n) x ∈ T
  · have h' : ∃ n, (φ ^ n) (φ x) ∈ T := by
      obtain ⟨n, hn⟩ := h
      cases n with
      | zero => exact absurd hn hx
      | succ m => exact ⟨m, by simpa [pow_succ] using hn⟩
    have hfind : Nat.find h = Nat.find h' + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [pow_succ, Perm.mul_apply]; exact Nat.find_spec h', fun m hm hmem => ?_⟩
      cases m with
      | zero => exact hx hmem
      | succ m =>
        rw [pow_succ, Perm.mul_apply] at hmem
        exact Nat.find_min h' (by omega) hmem
    rw [arrival, dif_pos h', arrival, dif_pos h]
    congr 2
    rw [hfind, pow_succ, Perm.mul_apply]
  · have h' : ¬ ∃ n, (φ ^ n) (φ x) ∈ T := fun ⟨n, hn⟩ =>
      h ⟨n + 1, by rwa [pow_succ, Perm.mul_apply]⟩
    rw [arrival, dif_neg h', arrival, dif_neg h]
    exact congrArg Sum.inr (Subtype.ext (Quotient.sound
      (sameCycle_apply_left.2 (SameCycle.refl φ x))))

/-- A point of `T` returns where its image arrives. -/
theorem arrival_apply_of_mem (t : T) :
    φ.arrival T (φ t) = .inl (φ.returnPerm T t) := by
  obtain ⟨k, hk, he, hmin⟩ := φ.isFirstReturn_returnPerm T t
  have key : ∀ j, 0 < j → j ≤ k → φ.arrival T ((φ ^ j) t) = φ.arrival T (φ t) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjk
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [pow_succ', Perm.mul_apply,
          φ.arrival_apply T (hmin j hj0 (by omega)), ih hj0 (by omega)]
  rw [← key k hk le_rfl, ← he, φ.arrival_of_mem T (φ.returnPerm T t).2]

end Equiv.Perm

namespace OpenClosedTFT.BoundaryArcs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {I : Type*}
  (A : BoundaryArcs X I)

/-- The map `q` identifies, for every interval `s` outside `O`, its first point with the last
point of `g s`, and nothing else. -/
structure IsGlued (g : Equiv.Perm I) (O : Set I) (q : X → Y) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  fixed : ∀ o ∈ O, g o = o
  glue : ∀ s ∉ O, q (A.start s) = q (A.finish (g s))
  eq_or_glued : ∀ u v, q u = q v → u = v ∨
    ∃ s ∉ O, (u = A.start s ∧ v = A.finish (g s)) ∨ (v = A.start s ∧ u = A.finish (g s))

variable {A} {g : Equiv.Perm I} {O : Set I} {q : X → Y}

/-- The components, each arc labelled by the interval at which it ends. -/
def arcLabel : ConnectedComponents X ≃ I ⊕ A.Window :=
  A.componentsEquiv.symm.trans (A.succ.sumCongr (Equiv.refl _))

/-- The component of the first point of an interval `i` has the label `i`. -/
@[simp]
theorem arcLabel_mk_start (A : BoundaryArcs X I) (i : I) :
    A.arcLabel (ConnectedComponents.mk (A.start i)) = .inl i := by
  obtain ⟨j, rfl⟩ := A.succ.surjective i
  rw [← A.mk_finish_eq_mk_start_succ, ← A.componentsEquiv_inl, arcLabel, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

variable [Finite I] [CompactSpace X] [Finite (ConnectedComponents X)] [T2Space Y]

/-- The glued component of a component: where its arc arrives, or its window or inner cycle. -/
def gluedLabel (A : BoundaryArcs X I) (g : Equiv.Perm I) (O : Set I)
    (c : ConnectedComponents X) : O ⊕ (A.Window ⊕ (A.succ * g).InnerCycle O) :=
  (A.arcLabel c).elim (fun i => ((A.succ * g).arrival O i).map id Sum.inr) (fun w => .inr (.inl w))

omit [CompactSpace X] [Finite (ConnectedComponents X)] [T2Space Y] [TopologicalSpace Y] in
/-- The label of an arc is where it arrives. -/
theorem gluedLabel_mk_start (i : I) :
    A.gluedLabel g O (ConnectedComponents.mk (A.start i)) =
      ((A.succ * g).arrival O i).map id Sum.inr := by
  simp [gluedLabel]

omit [CompactSpace X] [Finite (ConnectedComponents X)] [T2Space Y] [TopologicalSpace Y] in
/-- Every label is taken. -/
theorem gluedLabel_surjective : Surjective (A.gluedLabel g O) := by
  classical
  rintro (t | w | c)
  · refine ⟨ConnectedComponents.mk (A.start t), ?_⟩
    rw [gluedLabel_mk_start, Equiv.Perm.arrival_of_mem _ _ t.2]
    rfl
  · exact ⟨A.arcLabel.symm (.inr w), by simp [gluedLabel]⟩
  · obtain ⟨c, hc⟩ := c
    induction c using Quotient.ind with
    | _ x =>
      have hno : ¬ ∃ n, ((A.succ * g) ^ n) x ∈ O := fun ⟨n, hn⟩ => hc _ hn
        (Quotient.sound (Equiv.Perm.sameCycle_pow_left.2 (.refl _ x)))
      refine ⟨ConnectedComponents.mk (A.start x), ?_⟩
      rw [gluedLabel_mk_start, Equiv.Perm.arrival, dif_neg hno]
      rfl

namespace IsGlued

variable (h : A.IsGlued g O q)

omit [CompactSpace X] [Finite (ConnectedComponents X)] [T2Space Y] in
include h in
/-- The glued last point of a remaining interval carries the label of its return. -/
theorem gluedLabel_mk_finish (t : O) :
    A.gluedLabel g O (ConnectedComponents.mk (A.finish t)) =
      .inl ((A.succ * g).returnPerm O t) := by
  rw [A.mk_finish_eq_mk_start_succ, gluedLabel_mk_start]
  have : A.succ t = (A.succ * g) t := by simp [h.fixed t t.2]
  rw [this, Equiv.Perm.arrival_apply_of_mem]
  rfl

include h in
/-- Components of `X` that lie in one component of `Y` have one label, and conversely. -/
theorem mk_eq_mk_iff (u v : X) :
    ConnectedComponents.mk (q u) = ConnectedComponents.mk (q v) ↔
      A.gluedLabel g O (ConnectedComponents.mk u) =
        A.gluedLabel g O (ConnectedComponents.mk v) := by
  set ρ := A.succ * g with hρ
  have hstep : ∀ s ∉ O, A.gluedLabel g O (ConnectedComponents.mk (A.start s)) =
      A.gluedLabel g O (ConnectedComponents.mk (A.finish (g s))) := by
    intro s hs
    rw [A.mk_finish_eq_mk_start_succ, gluedLabel_mk_start, gluedLabel_mk_start,
      ← ρ.arrival_apply O hs]
    rfl
  constructor
  · intro huv
    have key := ConnectedComponents.eqvGen_of_mk_eq h.continuous h.surjective
      (r := fun c c' => A.gluedLabel g O c = A.gluedLabel g O c') (fun x y hxy => by
        rcases h.eq_or_glued x y hxy with rfl | ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact .refl _
        · exact .rel _ _ (hstep s hs)
        · exact .rel _ _ (hstep s hs).symm) huv
    exact (Equivalence.eqvGen_iff (r := fun c c' => A.gluedLabel g O c = A.gluedLabel g O c')
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩).1 key
  · -- the image of an arc lies in the component of the image of the arc it continues to
    have hmap : ∀ {x y : X}, ConnectedComponents.mk x = ConnectedComponents.mk y →
        ConnectedComponents.mk (q x) = ConnectedComponents.mk (q y) := fun hxy =>
      congrArg h.continuous.connectedComponentsMap hxy
    have hρs : ∀ s ∉ O, ConnectedComponents.mk (q (A.start s)) =
        ConnectedComponents.mk (q (A.start (ρ s))) := fun s hs => by
      rw [h.glue s hs]
      exact hmap (A.mk_finish_eq_mk_start_succ (g s))
    have hpow : ∀ i (n : ℕ), (∀ m < n, (ρ ^ m) i ∉ O) →
        ConnectedComponents.mk (q (A.start i)) =
          ConnectedComponents.mk (q (A.start ((ρ ^ n) i))) := by
      intro i n
      induction n with
      | zero => intro; rfl
      | succ n ih =>
        intro hn
        rw [ih fun m hm => hn m (by omega), hρs _ (hn n (by omega)), pow_succ' ρ n]
        rfl
    intro huv
    have hrep : ∀ x : X, (∃ w, A.arcLabel (ConnectedComponents.mk x) = .inr w) ∨
        ∃ i, ConnectedComponents.mk x = ConnectedComponents.mk (A.start i) := fun x => by
      rcases hx : A.arcLabel (ConnectedComponents.mk x) with i | w
      · exact Or.inr ⟨i, A.arcLabel.injective (by simp [hx])⟩
      · exact Or.inl ⟨w, rfl⟩
    rcases hrep u with ⟨w, hw⟩ | ⟨i, hi⟩ <;> rcases hrep v with ⟨w', hw'⟩ | ⟨j, hj⟩
    · simp only [gluedLabel, hw, hw', Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq] at huv
      exact hmap (A.arcLabel.injective (by rw [hw, hw', huv]))
    · rw [hj, gluedLabel_mk_start, gluedLabel, hw, ← hρ] at huv
      rcases hz : ρ.arrival O j with z | z <;> simp [hz] at huv
    · rw [hi, gluedLabel_mk_start, gluedLabel, hw', ← hρ] at huv
      rcases hz : ρ.arrival O i with z | z <;> simp [hz] at huv
    · rw [hi, hj, gluedLabel_mk_start, gluedLabel_mk_start] at huv
      rw [hmap hi, hmap hj]
      have huv' : ρ.arrival O i = ρ.arrival O j :=
        Sum.map_injective.2 ⟨injective_id, Sum.inr_injective⟩ huv
      classical
      unfold Equiv.Perm.arrival at huv'
      split_ifs at huv' with h1 h2 h2
      · rw [hpow i _ fun m hm => Nat.find_min h1 hm, hpow j _ fun m hm => Nat.find_min h2 hm]
        rw [show (ρ ^ Nat.find h1) i = (ρ ^ Nat.find h2) j from
          congrArg Subtype.val (Sum.inl_injective huv')]
      · have hc : ρ.SameCycle i j :=
          Quotient.exact (congrArg Subtype.val (Sum.inr_injective huv'))
        obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
        exact hpow i n fun m _ hm => h1 ⟨m, hm⟩

/-- The components after gluing. -/
def componentsEquiv : O ⊕ (A.Window ⊕ (A.succ * g).InnerCycle O) ≃ ConnectedComponents Y :=
  Equiv.ofBijective
    (fun k => ConnectedComponents.mk
      (q (ConnectedComponents.surjective_coe
        (gluedLabel_surjective (A := A) (g := g) (O := O) k).choose).choose))
    ⟨fun k k' hk => by
      have := (h.mk_eq_mk_iff _ _).1 hk
      rw [(ConnectedComponents.surjective_coe _).choose_spec,
        (ConnectedComponents.surjective_coe _).choose_spec,
        (gluedLabel_surjective (A := A) (g := g) (O := O) k).choose_spec,
        (gluedLabel_surjective (A := A) (g := g) (O := O) k').choose_spec] at this
      exact this, fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨x, rfl⟩ := h.surjective y
      refine ⟨A.gluedLabel g O (ConnectedComponents.mk x), (h.mk_eq_mk_iff _ _).2 ?_⟩
      rw [(ConnectedComponents.surjective_coe _).choose_spec,
        (gluedLabel_surjective (A := A) (g := g) (O := O) _).choose_spec]⟩

/-- The component of the image of a point is the one with the label of the point. -/
theorem componentsEquiv_gluedLabel (x : X) :
    h.componentsEquiv (A.gluedLabel g O (ConnectedComponents.mk x)) =
      ConnectedComponents.mk (q x) := by
  refine (h.mk_eq_mk_iff _ _).2 ?_
  rw [(ConnectedComponents.surjective_coe _).choose_spec,
    (gluedLabel_surjective (A := A) (g := g) (O := O) _).choose_spec]

include h in
/-- The labels of the ends of a remaining interval after gluing. -/
theorem componentsEquiv_inl (t : O) :
    h.componentsEquiv (.inl t) = ConnectedComponents.mk (q (A.start t)) := by
  rw [← h.componentsEquiv_gluedLabel, gluedLabel_mk_start,
    Equiv.Perm.arrival_of_mem _ _ t.2]
  rfl

/-- The arc system after gluing. -/
def boundaryArcs : BoundaryArcs Y O where
  start t := q (A.start t)
  finish t := q (A.finish t)
  existsUnique_start t := by
    simp only [← h.componentsEquiv_gluedLabel (A.finish t), h.gluedLabel_mk_finish,
      ← h.componentsEquiv_inl, h.componentsEquiv.injective.eq_iff, Sum.inl.injEq]
    exact existsUnique_eq'
  existsUnique_finish t := by
    simp only [← h.componentsEquiv_gluedLabel (A.finish _), h.gluedLabel_mk_finish,
      ← h.componentsEquiv_inl, h.componentsEquiv.injective.eq_iff, Sum.inl.injEq]
    exact ((A.succ * g).returnPerm O).bijective.existsUnique t

/-- The successor after gluing is the first return of `succ * g` to the remaining intervals. -/
theorem glue_succ : h.boundaryArcs.succ = (A.succ * g).returnPerm O := by
  ext t
  refine congrArg Subtype.val ((BoundaryArcs.succ_eq_iff _ _ _).2 ?_)
  show ConnectedComponents.mk (q (A.finish t)) = ConnectedComponents.mk (q (A.start _))
  rw [← h.componentsEquiv_gluedLabel, h.gluedLabel_mk_finish, h.componentsEquiv_inl]

/-- The windows after gluing are the old windows and the cycles that avoid the remaining
intervals. -/
def windowEquiv : A.Window ⊕ (A.succ * g).InnerCycle O ≃ h.boundaryArcs.Window :=
  Equiv.ofBijective
    (fun k => ⟨h.componentsEquiv (.inr k), by
      rintro ⟨t, ht⟩
      change ConnectedComponents.mk (q (A.finish t)) = _ at ht
      rw [← h.componentsEquiv_gluedLabel, h.gluedLabel_mk_finish] at ht
      exact Sum.inl_ne_inr (h.componentsEquiv.injective ht)⟩)
    ⟨fun k k' hk => Sum.inr_injective (h.componentsEquiv.injective (congrArg Subtype.val hk)),
      fun ⟨c, hc⟩ => by
      obtain ⟨t | k, rfl⟩ := h.componentsEquiv.surjective c
      · refine absurd ⟨((A.succ * g).returnPerm O).symm t, ?_⟩ hc
        show ConnectedComponents.mk (q (A.finish _)) = _
        rw [← h.componentsEquiv_gluedLabel, h.gluedLabel_mk_finish, Equiv.apply_symm_apply]
      · exact ⟨k, rfl⟩⟩

end IsGlued

end OpenClosedTFT.BoundaryArcs
