/-
Loops in the developed covering space contract.
-/
import Canon.Lemmas.Topology.CubeComplex.Development
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Homotopy.Path

/-!
# The developed covering space is simply connected

The points whose cubes have all corner labels in a finite set of labels that is closed under
going down form a closed set. If `g` is a longest label in the set, then the ends going down at
`g` span one cube, and pushing this cube away from that corner moves the set onto the one without
`g`. As a compact loop lies in such a set, every loop at the base point is null-homotopic.
-/

noncomputable section

universe u w

open Set unitInterval

namespace CubeComplex.Labelling

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type w} [Group G]
  (Λ : K.Labelling G)

/-- The points of the covering space whose cubes are reached from the base point and have all
corner labels in `D`. -/
def reachedOn (x₀ : X) (D : Set G) : Set Λ.Cover :=
  {p | ∃ (n : ℕ) (e : K.cell n) (z : Cube n), IsInterior z ∧ K.map e z = p.base ∧
    Λ.Reach x₀ (K.map e (corner fun _ => false)) p.label ∧ ∀ c, p.label * Λ.cornerLabel e c ∈ D}

/-- Membership read in any cube through the face of the point. -/
theorem cubePoint_mem_reachedOn_iff {x₀ : X} {D : Set G} {m n : ℕ} {e : K.cell n}
    {φ : Subcube m n} {e' : K.cell m} {w : Cube m} {z : Cube n} (h : G) (hw : IsInterior w)
    (hq : φ.apply w = z) (hφ : K.IsFace e φ e') :
    Λ.cubePoint e h z ∈ Λ.reachedOn x₀ D ↔
      Λ.Reach x₀ (K.map e (corner fun _ => false)) h ∧
        ∀ c, h * Λ.cornerLabel e (φ.applyCorner c) ∈ D := by
  have hreach : Λ.Reach x₀ (K.map e' (corner fun _ => false))
      (h * Λ.cornerLabel e (φ.applyCorner fun _ => false)) ↔
      Λ.Reach x₀ (K.map e (corner fun _ => false)) h := by
    rw [← hφ (corner fun _ => false), Subcube.apply_corner]
    exact Λ.reach_corner_iff x₀ e h _
  rw [← hq, Λ.cubePoint_face hφ, Λ.cubePoint_of_isInterior _ _ hw]
  constructor
  · rintro ⟨k, e₁, z₁, hz₁, hb, hr, hc⟩
    have hm := K.eq_of_interior_eq hw hz₁ hb.symm
    simp only [Sigma.mk.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    simp only [heq_eq_eq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨hreach.1 hr, fun c => ?_⟩
    rw [Λ.cornerLabel_face hφ, ← mul_assoc]
    exact hc c
  · rintro ⟨hr, hc⟩
    refine ⟨m, e', w, hw, rfl, hreach.2 hr, fun c => ?_⟩
    have := hc c
    rwa [Λ.cornerLabel_face hφ, ← mul_assoc] at this

/-- The set `reachedOn` is closed. -/
theorem isClosed_reachedOn (x₀ : X) (D : Set G) : IsClosed (Λ.reachedOn x₀ D) := by
  refine Λ.isClosed_cover_iff.2 fun n e h => ?_
  let S : Set (Σ m : Fin (n + 1), Subcube m n) := {p | (∃ e', K.IsFace e p.2 e') ∧
    Λ.Reach x₀ (K.map e (corner fun _ => false)) h ∧
      ∀ c, h * Λ.cornerLabel e (p.2.applyCorner c) ∈ D}
  have hset : Λ.cubePoint e h ⁻¹' Λ.reachedOn x₀ D = ⋃ p ∈ S, range p.2.apply := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, φ, e', w, hw, hq, hφ⟩ := K.exists_rep e z
      have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective _ φ.free.injective
      exact mem_iUnion₂.2 ⟨⟨⟨m, Nat.lt_succ_of_le hmn⟩, φ⟩,
        ⟨⟨e', hφ⟩, (Λ.cubePoint_mem_reachedOn_iff h hw hq hφ).1 hz⟩, w, hq⟩
    · intro hz
      obtain ⟨⟨m, φ⟩, ⟨⟨e', hφ⟩, hr, hc⟩, u, rfl⟩ := mem_iUnion₂.1 hz
      obtain ⟨k, ψ, e'', w, hw, hq, hψ⟩ := K.exists_rep e' u
      refine (Λ.cubePoint_mem_reachedOn_iff h hw (by rw [Subcube.comp_apply, hq])
        (hφ.comp hψ)).2 ⟨hr, fun c => ?_⟩
      rw [Subcube.comp_applyCorner]
      exact hc _
  rw [hset]
  exact (toFinite S).isClosed_biUnion fun p _ =>
    (isCompact_range p.2.continuous_apply).isClosed

/-- The reached component is open. -/
theorem isOpen_reachedOn_univ (x₀ : X) : IsOpen (Λ.reachedOn x₀ univ) := by
  refine Λ.isOpen_cover_iff.2 fun n e h => ?_
  by_cases hr : Λ.Reach x₀ (K.map e (corner fun _ => false)) h
  · convert isOpen_univ
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨m, φ, e', w, hw, hq, hφ⟩ := K.exists_rep e z
    exact (Λ.cubePoint_mem_reachedOn_iff h hw hq hφ).2 ⟨hr, fun _ => mem_univ _⟩
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun z hz => hr ?_
    obtain ⟨m, φ, e', w, hw, hq, hφ⟩ := K.exists_rep e z
    exact ((Λ.cubePoint_mem_reachedOn_iff h hw hq hφ).1 hz).1

/-- The base point of the covering space. -/
def basePoint (x₀ : X) : Λ.Cover :=
  ⟨x₀, 1⟩

/-- The base vertex lies in `reachedOn` when `1` is allowed. -/
theorem basePoint_mem (v : K.cell 0) {D : Set G} (hD : (1 : G) ∈ D) :
    Λ.basePoint (K.vertexPoint v) ∈ Λ.reachedOn (K.vertexPoint v) D := by
  refine ⟨0, v, fun i => i.elim0, fun i => i.elim0, rfl, ?_, fun c => ?_⟩
  · rw [Subsingleton.elim (corner (n := 0) fun _ => false) (fun i => i.elim0)]
    exact Λ.reach_base _
  · rw [Subsingleton.elim c (fun _ => false), cornerLabel_zero, mul_one]
    exact hD

/-- A set of reached labels is closed under going down. -/
def IsDownClosed (x₀ : X) (len : G → ℕ) (D : Set G) : Prop :=
  ∀ v g (a : K.End), Λ.Reach x₀ v g → a.origin = v → g ∈ D →
    len (g * Λ.lab a) < len g → g * Λ.lab a ∈ D

variable {Λ}

/-- Two ends going down at one vertex have different labels. -/
theorem IsDeveloping.injOn_lab {x₀ : X} {len : G → ℕ}
    (hD : Λ.IsDeveloping x₀ len) {v : X} {g : G} (hr : Λ.Reach x₀ v g) :
    InjOn Λ.lab {a : K.End | a.origin = v ∧ len (g * Λ.lab a) < len g} := by
  intro a ha b hb hab
  by_contra hne
  obtain ⟨-, e, c, hends⟩ := (hD.down_square v g a b hr ha.1 hb.1 hne ha.2 hb.2).1
  rw [endsAt_eq_range] at hends
  obtain ⟨i, hi⟩ : a ∈ range (K.side e c) := hends ▸ Or.inl rfl
  obtain ⟨j, hj⟩ : b ∈ range (K.side e c) := hends ▸ Or.inr rfl
  have hlab : Λ.sideLabel e c i = Λ.sideLabel e c j := by
    rw [sideLabel, sideLabel, hi, hj, hab]
  have hc := hD.cornerLabel_injective 2 e (a₁ := Function.update c i (!c i))
    (a₂ := Function.update c j (!c j)) (by rw [cornerLabel_update, cornerLabel_update, hlab])
  have hij : i ≠ j := fun h => hne (hi.symm.trans (h ▸ hj))
  have := congrFun hc i
  simp [Function.update_of_ne hij] at this

/-- The label `1` is the shortest reached label. -/
theorem IsDeveloping.len_one_lt {x₀ : X} {len : G → ℕ} (hD : Λ.IsDeveloping x₀ len) {v : X}
    {g : G} (hr : Λ.Reach x₀ v g) (hg : g ≠ 1) : len 1 < len g := by
  induction hN : len g using Nat.strong_induction_on generalizing v g with
  | _ N ih =>
    obtain ⟨a, ha, hlt⟩ := hD.exists_down v g hr hg
    rw [← hN]
    rcases eq_or_ne (g * Λ.lab a) 1 with he | he
    · rwa [he] at hlt
    · exact lt_trans (ih _ (hN ▸ hlt) (hr.step Λ a ha) he rfl) hlt

/-- The cube spanned by the ends going down at a longest label. -/
theorem IsDeveloping.exists_top_cube (hK : K.IsNonpositivelyCurved) {x₀ : X} {len : G → ℕ}
    (hD : Λ.IsDeveloping x₀ len) {D : Set G} (hdown : Λ.IsDownClosed x₀ len D)
    (hfin : D.Finite) {v : X} {g : G} (hr : Λ.Reach x₀ v g) (hg : g ∈ D) (hg1 : g ≠ 1) :
    ∃ (n : ℕ) (e : K.cell n) (c₀ : Fin n → Bool) (h : G), 0 < n ∧
      Λ.Reach x₀ (K.map e (corner fun _ => false)) h ∧ h * Λ.cornerLabel e c₀ = g ∧
      K.map e (corner c₀) = v ∧
      K.endsAt e c₀ = {a : K.End | a.origin = v ∧ len (g * Λ.lab a) < len g} ∧
      ∀ c, h * Λ.cornerLabel e c ∈ D ∧ (c ≠ c₀ → h * Λ.cornerLabel e c ≠ g) := by
  set A := {a : K.End | a.origin = v ∧ len (g * Λ.lab a) < len g} with hA
  have hAfin : A.Finite := Finite.of_finite_image
    (hfin.subset (s := D) (t := (fun a => g * Λ.lab a) '' A) (by
      rintro _ ⟨a, ha, rfl⟩
      exact hdown v g a hr ha.1 hg ha.2))
    fun a ha b hb h => hD.injOn_lab hr ha hb (mul_left_cancel h)
  obtain ⟨a₀, ha₀⟩ := hD.exists_down v g hr hg1
  have hne : hAfin.toFinset.Nonempty := ⟨a₀, hAfin.mem_toFinset.2 ha₀⟩
  obtain ⟨n, e, c₀, he⟩ := hK.2.2 hAfin.toFinset hne (by
    rw [Finite.coe_toFinset]
    intro a ha b hb hab
    exact (hD.down_square v g a b hr ha.1 hb.1 hab ha.2 hb.2).1)
  rw [Finite.coe_toFinset, endsAt_eq_range] at he
  obtain ⟨i₀, hi₀⟩ : a₀ ∈ range (K.side e c₀) := he ▸ ha₀
  have hv : K.map e (corner c₀) = v := by rw [← K.origin_side e c₀ i₀, hi₀, ha₀.1]
  set h := g * (Λ.cornerLabel e c₀)⁻¹ with hh
  have hh' : h * Λ.cornerLabel e c₀ = g := by rw [hh, inv_mul_cancel_right]
  let flipOn : Finset (Fin n) → Fin n → Bool := fun s i => if i ∈ s then !c₀ i else c₀ i
  have key : ∀ s, Λ.Reach x₀ (K.map e (corner (flipOn s))) (h * Λ.cornerLabel e (flipOn s)) ∧
      h * Λ.cornerLabel e (flipOn s) ∈ D ∧
      (s.Nonempty → len (h * Λ.cornerLabel e (flipOn s)) < len g) ∧
      ∀ i ∉ s, len (h * Λ.cornerLabel e (flipOn s) * Λ.sideLabel e (flipOn s) i) <
        len (h * Λ.cornerLabel e (flipOn s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : flipOn ∅ = c₀ := funext fun i => by simp [flipOn]
      rw [h0, hh', hv]
      refine ⟨hr, hg, fun h => absurd h Finset.not_nonempty_empty, fun i _ => ?_⟩
      exact (he ▸ mem_range_self i : K.side e c₀ i ∈ A).2
    | @insert j s hj ih =>
      obtain ⟨hrs, hDs, hls, hds⟩ := ih
      have hu : flipOn (insert j s) = Function.update (flipOn s) j (!flipOn s j) :=
        funext fun i => by
          rcases eq_or_ne i j with rfl | hi
          · simp [flipOn, hj]
          · simp [flipOn, hi]
      have hj' := hds j hj
      have hlab : h * Λ.cornerLabel e (flipOn (insert j s)) =
          h * Λ.cornerLabel e (flipOn s) * Λ.sideLabel e (flipOn s) j := by
        rw [hu, cornerLabel_update, ← mul_assoc]
      have ho := K.origin_side e (flipOn s) j
      refine ⟨?_, ?_, fun _ => ?_, fun i hi => ?_⟩
      · rw [hlab, hu, ← K.origin_reverse_side e (flipOn s) j]
        exact hrs.step Λ _ ho
      · rw [hlab]
        exact hdown _ _ (K.side e (flipOn s) j) hrs ho hDs hj'
      · rw [hlab]
        refine lt_of_lt_of_le hj' ?_
        rcases s.eq_empty_or_nonempty with rfl | hs
        · have h0 : flipOn ∅ = c₀ := funext fun i => by simp [flipOn]
          rw [h0, hh']
        · exact (hls hs).le
      · simp only [Finset.mem_insert, not_or] at hi
        rw [hlab, hu, Λ.sideLabel_update_of_ne e _ hi.1]
        exact (hD.down_square _ _ (K.side e (flipOn s) j) (K.side e (flipOn s) i) hrs ho
          (K.origin_side e _ i) ((side_injective hK e _).ne (Ne.symm hi.1)) hj' (hds i hi.2)).2
  refine ⟨n, e, c₀, h, i₀.pos, ?_, hh', hv, ?_, fun c => ?_⟩
  · exact (Λ.reach_corner_iff x₀ e h c₀).1 (by rwa [hv, hh'])
  · rwa [endsAt_eq_range]
  · have hc : flipOn (Finset.univ.filter fun i => c i ≠ c₀ i) = c := funext fun i => by
      cases h1 : c i <;> cases h2 : c₀ i <;> simp [flipOn, h1, h2]
    obtain ⟨-, hDc, hlc, -⟩ := key (Finset.univ.filter fun i => c i ≠ c₀ i)
    rw [hc] at hDc hlc
    refine ⟨hDc, fun hne heq => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact (lt_irrefl (len g)) (heq ▸ hlc ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)

/-- A point of `reachedOn D` is a point of the set without a longest label or of its cube. -/
theorem IsDeveloping.mem_or_mem_range (hK : K.IsNonpositivelyCurved) {x₀ : X} {len : G → ℕ}
    (hD : Λ.IsDeveloping x₀ len) {D : Set G} {v : X} {g : G}
    (hmax : ∀ g' ∈ D, len g' ≤ len g) (hr : Λ.Reach x₀ v g) {n : ℕ} {e : K.cell n}
    {c₀ : Fin n → Bool} {h : G} (hh : h * Λ.cornerLabel e c₀ = g)
    (hv : K.map e (corner c₀) = v)
    (hends : K.endsAt e c₀ = {a : K.End | a.origin = v ∧ len (g * Λ.lab a) < len g})
    {p : Λ.Cover} (hp : p ∈ Λ.reachedOn x₀ D) :
    p ∈ Λ.reachedOn x₀ (D \ {g}) ∨ p ∈ range (Λ.cubePoint e h) := by
  obtain ⟨m, e', w, hw, hwp, hr', hc'⟩ := hp
  by_cases hall : ∀ c, p.label * Λ.cornerLabel e' c ≠ g
  · exact Or.inl ⟨m, e', w, hw, hwp, hr', fun c => ⟨hc' c, hall c⟩⟩
  push Not at hall
  obtain ⟨c, hc⟩ := hall
  refine Or.inr ?_
  have hrc := (Λ.reach_corner_iff x₀ e' p.label c).2 hr'
  have hvc : K.map e' (corner c) = v := hD.endpoint_unique _ _ g (hc ▸ hrc) hr
  have hside : ∀ i, K.side e' c i ∈ K.endsAt e c₀ := by
    intro i
    rw [hends]
    have ho : (K.side e' c i).origin = v := (K.origin_side e' c i).trans hvc
    refine ⟨ho, lt_of_le_of_ne ?_ (hD.length_ne v g _ hr ho)⟩
    have hm := hc' (Function.update c i (!c i))
    rw [cornerLabel_update, ← mul_assoc, hc] at hm
    exact hmax _ hm
  simp only [endsAt_eq_range, mem_range] at hside
  choose j hj using hside
  have hjinj : Function.Injective j := fun a b hab =>
    side_injective hK e' c (by rw [← hj a, ← hj b, hab])
  obtain ⟨e'', ψ, hrange, hval, hψ⟩ :=
    K.exists_face_of e ⟨⟨j, hjinj⟩, fun _ => false, c₀⟩
  let c'' : Fin m → Bool := fun a => xor (ψ.flip a) (c₀ (ψ.free a))
  have hc'' : ψ.applyCorner c'' = c₀ := funext fun x => by
    by_cases hx : x ∈ range ψ.free
    · obtain ⟨a, rfl⟩ := hx
      simp [c'']
    · rw [ψ.applyCorner_fixed _ hx, hval x (hrange ▸ hx)]
  have heq : K.endsAt e'' c'' = K.endsAt e' c := by
    rw [endsAt_eq_range, endsAt_eq_range]
    have h1 : K.side e'' c'' = fun i => K.side e c₀ (ψ.free i) :=
      funext fun i => by rw [← hψ.side_eq c'' i, hc'']
    have h2 : K.side e' c = fun i => K.side e c₀ (j i) := funext fun i => (hj i).symm
    rw [h1, h2]
    exact (range_comp (K.side e c₀) ψ.free).trans
      ((congrArg _ hrange).trans (range_comp (K.side e c₀) j).symm)
  have hcell : e'' = e' ∧ c'' = c := by
    cases m with
    | zero =>
      have hpt : K.map e'' (corner c'') = K.map e' (corner c) := by
        rw [← hψ, Subcube.apply_corner, hc'', hv, hvc]
      have := K.eq_of_interior_eq (fun i => i.elim0) (fun i => i.elim0) hpt
      simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at this
      exact ⟨this.1, Subsingleton.elim _ _⟩
    | succ k => exact hK.2.1 k e'' e' c'' c heq
  obtain ⟨rfl, hcc⟩ := hcell
  refine ⟨ψ.apply w, ?_⟩
  rw [Λ.cubePoint_face hψ, Λ.cubePoint_of_isInterior _ _ hw]
  refine Cover.ext hwp (mul_right_cancel (b := Λ.cornerLabel e'' c) ?_)
  rw [hc, mul_assoc, ← hcc, ← Λ.cornerLabel_face hψ, hc'', hh]

/-- A cube with different corner labels is embedded in the covering space. -/
theorem cubePoint_injective (hK : K.IsNonpositivelyCurved) {n : ℕ} {e : K.cell n}
    (hinj : Function.Injective (Λ.cornerLabel e)) (h : G) :
    Function.Injective (Λ.cubePoint e h) := by
  intro z z' hzz
  obtain ⟨m, φ, e₁, w, hw, rfl, hφ⟩ := K.exists_rep e z
  obtain ⟨m', φ', e₂, w', hw', rfl, hφ'⟩ := K.exists_rep e z'
  rw [Λ.cubePoint_face hφ, Λ.cubePoint_face hφ', Λ.cubePoint_of_isInterior _ _ hw,
    Λ.cubePoint_of_isInterior _ _ hw'] at hzz
  simp only [Cover.mk.injEq] at hzz
  have hm := K.eq_of_interior_eq hw hw' hzz.1
  simp only [Sigma.mk.injEq] at hm
  obtain ⟨rfl, hm⟩ := hm
  simp only [heq_eq_eq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  have h0 := hinj (mul_left_cancel hzz.2)
  have hfree : ∀ i, φ.free i = φ'.free i := fun i => side_injective hK e _ <| by
    rw [hφ.side_eq, h0, hφ'.side_eq]
  funext x
  by_cases hx : x ∈ range φ.free
  · obtain ⟨i, rfl⟩ := hx
    have hflip : φ.flip i = φ'.flip i := by
      have := congrFun h0 (φ.free i)
      rw [φ.applyCorner_free, hfree i, φ'.applyCorner_free] at this
      simpa using this
    rw [φ.apply_free, hfree i, φ'.apply_free, hflip]
  · have hx' : x ∉ range φ'.free := fun ⟨i, hi⟩ => hx ⟨i, (hfree i).trans hi⟩
    rw [φ.apply_fixed _ hx, φ'.apply_fixed _ hx']
    have := congrFun h0 x
    rw [φ.applyCorner_fixed _ hx, φ'.applyCorner_fixed _ hx'] at this
    rw [this]

end CubeComplex.Labelling

namespace CubeComplex

variable {n : ℕ} [NeZero n]

/-- The largest coordinate, seen from a corner. -/
def farthest (c₀ : Fin n → Bool) (z : Cube n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (turn (c₀ i) (z i) : ℝ)

/-- A coordinate is at most the largest one. -/
theorem le_farthest (c₀ : Fin n → Bool) (z : Cube n) (i : Fin n) :
    (turn (c₀ i) (z i) : ℝ) ≤ farthest c₀ z :=
  Finset.le_sup' (fun i => (turn (c₀ i) (z i) : ℝ)) (Finset.mem_univ i)

/-- The largest coordinate is at most one. -/
theorem farthest_le_one (c₀ : Fin n → Bool) (z : Cube n) : farthest c₀ z ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => (turn (c₀ i) (z i)).2.2

/-- Pushing a cube away from a corner, at time `t`. -/
def push (c₀ : Fin n → Bool) (p : Cube n × I) : Cube n := fun i =>
  turn (c₀ i) ⟨(turn (c₀ i) (p.1 i) : ℝ) + p.2 * (1 - farthest c₀ p.1), by
    have := mul_nonneg p.2.2.1 (sub_nonneg.2 (farthest_le_one c₀ p.1))
    linarith [(turn (c₀ i) (p.1 i)).2.1], by
    have h1 := mul_le_mul_of_nonneg_right p.2.2.2 (sub_nonneg.2 (farthest_le_one c₀ p.1))
    linarith [le_farthest c₀ p.1 i]⟩

/-- Pushing is continuous. -/
theorem continuous_push (c₀ : Fin n → Bool) : Continuous (push c₀) := by
  have hy : ∀ i, Continuous fun z : Cube n => (turn (c₀ i) (z i) : ℝ) := fun i =>
    continuous_subtype_val.comp ((continuous_turn _).comp (continuous_apply i))
  have hf : Continuous (farthest c₀) := by
    unfold farthest
    exact Continuous.finset_sup'_apply _ fun i _ => hy i
  refine continuous_pi fun i => (continuous_turn _).comp (Continuous.subtype_mk ?_ _)
  exact ((hy i).comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.sub (hf.comp continuous_fst)))

/-- At time `0` nothing moves. -/
theorem push_zero (c₀ : Fin n → Bool) (z : Cube n) : push c₀ (z, 0) = z :=
  funext fun i => by simp [push]

/-- A point on a face away from the corner does not move. -/
theorem push_of_far (c₀ : Fin n → Bool) (z : Cube n) (t : I)
    (h : ∃ i, z i = endPoint (!c₀ i)) : push c₀ (z, t) = z := by
  obtain ⟨i, hi⟩ := h
  have h1 : farthest c₀ z = 1 := le_antisymm (farthest_le_one c₀ z) (by
    refine le_trans ?_ (le_farthest c₀ z i)
    rw [hi, turn_endPoint]
    simp [endPoint])
  exact funext fun j => by simp [push, h1]

/-- At time `1` every point is on a face away from the corner. -/
theorem exists_far_push_one (c₀ : Fin n → Bool) (z : Cube n) :
    ∃ i, push c₀ (z, 1) i = endPoint (!c₀ i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
    fun i => (turn (c₀ i) (z i) : ℝ)
  refine ⟨i, ?_⟩
  rw [← turn_turn (c₀ i) (endPoint (!c₀ i)), turn_endPoint]
  refine congrArg (turn (c₀ i)) (Subtype.ext ?_)
  change _ + (1 : ℝ) * (1 - farthest c₀ z) = _
  rw [farthest, hi]
  simp [endPoint]

end CubeComplex

namespace CubeComplex.Labelling

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type w} [Group G]
  {Λ : K.Labelling G}

/-- A loop in a finite set closed under going down is null-homotopic in the covering space. -/
theorem IsDeveloping.homotopic_refl_of_mem (hK : K.IsNonpositivelyCurved) (v : K.cell 0)
    {len : G → ℕ} (hD : Λ.IsDeveloping (K.vertexPoint v) len) (D : Finset G)
    (h1 : (1 : G) ∈ D) (hreach : ∀ g ∈ D, ∃ u, Λ.Reach (K.vertexPoint v) u g)
    (hdown : Λ.IsDownClosed (K.vertexPoint v) len D)
    (γ : Path (Λ.basePoint (K.vertexPoint v)) (Λ.basePoint (K.vertexPoint v)))
    (hγ : ∀ t, γ t ∈ Λ.reachedOn (K.vertexPoint v) D) :
    γ.Homotopic (Path.refl _) := by
  classical
  induction D using Finset.strongInduction generalizing γ with
  | H D ih =>
  by_cases hne : (D.erase 1).Nonempty
  · obtain ⟨g, hgmem, hgmax⟩ := (D.erase 1).exists_max_image len hne
    obtain ⟨hg1, hg⟩ := Finset.mem_erase.1 hgmem
    obtain ⟨u, hu⟩ := hreach g hg
    have hmax : ∀ g' ∈ (D : Set G), len g' ≤ len g := by
      intro g' hg'
      rcases eq_or_ne g' 1 with rfl | hg'1
      · exact (hD.len_one_lt hu hg1).le
      · exact hgmax g' (Finset.mem_erase.2 ⟨hg'1, hg'⟩)
    obtain ⟨n, e, c₀, h, hn, hr0, hh, hv, hends, hall⟩ :=
      hD.exists_top_cube hK hdown D.finite_toSet hu hg hg1
    have : NeZero n := ⟨hn.ne'⟩
    set C := Λ.cubePoint e h
    have hCinj : Function.Injective C := Λ.cubePoint_injective hK (hD.cornerLabel_injective n e) h
    have hfar : ∀ z, C z ∈ Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G) ↔
        ∃ i, z i = endPoint (!c₀ i) := by
      intro z
      obtain ⟨m, φ, e', w, hw, hq, hφ⟩ := K.exists_rep e z
      rw [Λ.cubePoint_mem_reachedOn_iff h hw hq hφ]
      constructor
      · rintro ⟨-, hc⟩
        by_contra hno
        push Not at hno
        let c : Fin m → Bool := fun a => xor (φ.flip a) (c₀ (φ.free a))
        have hcc : φ.applyCorner c = c₀ := funext fun x => by
          by_cases hx : x ∈ range φ.free
          · obtain ⟨a, rfl⟩ := hx
            simp [c]
          · rw [φ.applyCorner_fixed _ hx]
            have := hno x
            rw [← hq, φ.apply_fixed _ hx] at this
            revert this
            cases φ.value x <;> cases c₀ x <;> simp
        have := hc c
        rw [hcc, hh] at this
        exact (Finset.notMem_erase g D) this
      · rintro ⟨i, hi⟩
        refine ⟨hr0, fun c => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(hall _).2 fun hc => ?_,
          (hall _).1⟩)⟩
        have hir : i ∉ range φ.free := fun hir => by
          have := (φ.mem_range_free_iff hw i).1 hir
          rw [hq, hi] at this
          cases hci : c₀ i <;> simp [hci, endPoint] at this
        have h2 := congrFun hc i
        rw [φ.applyCorner_fixed _ hir] at h2
        rw [← hq, φ.apply_fixed _ hir, h2] at hi
        have := StandardCube.endPoint_injective hi
        cases hci : c₀ i <;> simp [hci] at this
    have hcover : ∀ p ∈ Λ.reachedOn (K.vertexPoint v) (↑D : Set G),
        p ∈ Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G) ∨ p ∈ range C := fun p hp => by
      rw [Finset.coe_erase]
      exact hD.mem_or_mem_range hK hmax hu hh hv hends hp
    let F : Λ.Cover × I → Λ.Cover := fun q =>
      if hq : q.1 ∈ range C then C (push c₀ (hq.choose, q.2)) else q.1
    have hFC : ∀ z t, F (C z, t) = C (push c₀ (z, t)) := fun z t => by
      have hq : (C z, t).1 ∈ range C := ⟨z, rfl⟩
      simp only [F, dif_pos hq]
      rw [hCinj hq.choose_spec]
    have hF' : ∀ p ∈ Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G), ∀ t, F (p, t) = p := by
      intro p hp t
      by_cases hq : p ∈ range C
      · obtain ⟨z, rfl⟩ := hq
        rw [hFC, push_of_far c₀ z t ((hfar z).1 hp)]
      · simp only [F]
        rw [dif_neg hq]
    have hCemb : Topology.IsClosedEmbedding C :=
      .of_continuous_injective_isClosedMap (Λ.continuous_cubePoint e h) hCinj
        (Λ.isClosedMap_cubePoint e h)
    have hFcont : ContinuousOn F (Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G) ×ˢ univ ∪
        range C ×ˢ univ) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((Λ.isClosed_reachedOn (K.vertexPoint v) _).prod isClosed_univ) (hCemb.isClosed_range.prod isClosed_univ)
      · exact continuousOn_fst.congr fun q hq => hF' q.1 hq.1 q.2
      · rw [continuousOn_iff_continuous_domRestrict]
        let ι := hCemb.isEmbedding.toHomeomorph
        have : (range C ×ˢ (univ : Set I)).domRestrict F =
            fun q => C (push c₀ (ι.symm ⟨q.1.1, q.2.1⟩, q.1.2)) := by
          funext q
          obtain ⟨⟨p, t⟩, hq⟩ := q
          obtain ⟨z, hpz⟩ := hq.1
          have hz : ι.symm ⟨p, hq.1⟩ = z := ι.symm_apply_eq.2 (Subtype.ext hpz.symm)
          change F (p, t) = C (push c₀ (ι.symm ⟨p, hq.1⟩, t))
          rw [hz]
          exact (congrArg (fun x => F (x, t)) hpz.symm).trans (hFC z t)
        rw [this]
        exact (Λ.continuous_cubePoint e h).comp ((continuous_push c₀).comp
          ((ι.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
            (continuous_snd.comp continuous_subtype_val)))
    have hmemU : ∀ (t : I) (s : I), (γ t, s) ∈ Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G) ×ˢ univ ∪
        range C ×ˢ (univ : Set I) := fun t s =>
      (hcover _ (hγ t)).imp (fun h => ⟨h, mem_univ _⟩) fun h => ⟨h, mem_univ _⟩
    have hend : ∀ t, F (γ t, 1) ∈ Λ.reachedOn (K.vertexPoint v) (↑(D.erase g) : Set G) := by
      intro t
      rcases hcover _ (hγ t) with hp | ⟨z, hz⟩
      · rw [hF' _ hp]
        exact hp
      · rw [← hz, hFC, hfar]
        exact exists_far_push_one c₀ z
    have hzero : ∀ t, F (γ t, 0) = γ t := by
      intro t
      rcases hcover _ (hγ t) with hp | ⟨z, hz⟩
      · exact hF' _ hp 0
      · rw [← hz, hFC, push_zero]
    have hb1 : (1 : G) ∈ D.erase g := Finset.mem_erase.2 ⟨Ne.symm hg1, h1⟩
    have hbase : ∀ s, F (Λ.basePoint (K.vertexPoint v), s) = Λ.basePoint (K.vertexPoint v) :=
      hF' _ (Λ.basePoint_mem v (Finset.mem_coe.2 hb1))
    let γ' : Path (Λ.basePoint (K.vertexPoint v)) (Λ.basePoint (K.vertexPoint v)) :=
      { toFun := fun t => F (γ t, 1)
        continuous_toFun := hFcont.comp_continuous (γ.continuous.prodMk continuous_const)
          fun t => hmemU t 1
        source' := by simp [hbase]
        target' := by simp [hbase] }
    have hhom : γ.Homotopic γ' := ⟨
      { toFun := fun q => F (γ q.2, q.1)
        continuous_toFun := hFcont.comp_continuous
          ((γ.continuous.comp continuous_snd).prodMk continuous_fst) fun q => hmemU q.2 q.1
        map_zero_left := fun t => hzero t
        map_one_left := fun t => rfl
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · simp [hbase]
          · simp [hbase] }⟩
    refine hhom.trans (ih (D.erase g) (Finset.erase_ssubset hg) hb1
      (fun g' hg' => hreach g' (Finset.mem_of_mem_erase hg')) ?_ γ' hend)
    intro v' g' a hr' ha hg' hlt
    have hg'D : g' ∈ (↑D : Set G) := Finset.mem_of_mem_erase hg'
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun heq => ?_, hdown v' g' a hr' ha hg'D hlt⟩)
    have := hmax g' hg'D
    rw [heq] at hlt
    omega
  · have hD1 : ∀ g ∈ D, g = 1 := fun g hg => by
      by_contra hg1
      exact hne ⟨g, Finset.mem_erase.2 ⟨hg1, hg⟩⟩
    have hpt : ∀ t, γ t = Λ.basePoint (K.vertexPoint v) := by
      intro t
      obtain ⟨m, e, z, hz, hzp, hr, hc⟩ := hγ t
      have hP : ∀ c, Λ.cornerLabel e c = Λ.cornerLabel e fun _ => false := fun c =>
        mul_left_cancel ((hD1 _ (hc c)).trans (hD1 _ (hc _)).symm)
      have hl : (γ t).label = 1 := by simpa using hD1 _ (hc fun _ => false)
      rcases m with _ | k
      · refine Cover.ext ?_ hl
        change (γ t).base = (K.vertexPoint v)
        rw [← hzp]
        rw [Subsingleton.elim z (corner fun _ => false)]
        exact hD.endpoint_unique _ _ 1 (hl ▸ hr) (Λ.reach_base (K.vertexPoint v))
      · have := congrFun (hD.cornerLabel_injective _ e (hP fun _ => true)) 0
        simp at this
    have : γ = Path.refl _ := Path.ext (funext hpt)
    rw [this]

/-- Every loop at the base point of the developed covering space is null-homotopic. -/
theorem IsDeveloping.homotopic_refl (hK : K.IsNonpositivelyCurved) (v : K.cell 0)
    {len : G → ℕ} (hD : Λ.IsDeveloping (K.vertexPoint v) len)
    (γ : Path (Λ.basePoint (K.vertexPoint v)) (Λ.basePoint (K.vertexPoint v))) :
    γ.Homotopic (Path.refl _) := by
  classical
  have hcomp : range γ ⊆ Λ.reachedOn (K.vertexPoint v) univ :=
    (isPreconnected_range γ.continuous).subset_isClopen
      ⟨Λ.isClosed_reachedOn (K.vertexPoint v) univ, Λ.isOpen_reachedOn_univ (K.vertexPoint v)⟩
      ⟨γ 0, mem_range_self 0, by
        rw [γ.source]
        exact Λ.basePoint_mem v (mem_univ _)⟩
  have hcells := Λ.complex.finite_openCell_image (isCompact_range γ.continuous)
  let corners : (Σ m, K.cell m × G) → Set G := fun p =>
    range fun c => p.2.2 * Λ.cornerLabel p.2.1 c
  obtain ⟨N, hN⟩ := (((hcells.biUnion fun p _ => finite_range _ :
    (⋃ p ∈ Λ.complex.openCell '' range γ, corners p).Finite).insert 1).image len).bddAbove
  set D := (hD.finite_le N).toFinset with hDdef
  have hmemD : ∀ g, g ∈ D ↔ (∃ u, Λ.Reach (K.vertexPoint v) u g) ∧ len g ≤ N := fun g => by simp [hDdef]
  refine hD.homotopic_refl_of_mem hK v D
    ((hmemD 1).2 ⟨⟨(K.vertexPoint v), Λ.reach_base (K.vertexPoint v)⟩, hN ⟨1, mem_insert _ _, rfl⟩⟩)
    (fun g hg => ((hmemD g).1 hg).1) ?_ γ fun t => ?_
  · intro u g a hr ha hg hlt
    exact (hmemD _).2 ⟨⟨_, hr.step Λ a ha⟩, le_trans hlt.le ((hmemD g).1 hg).2⟩
  · obtain ⟨m, e, z, hz, hzp, hr, -⟩ := hcomp (mem_range_self t)
    refine ⟨m, e, z, hz, hzp, hr, fun c => (hmemD _).2
      ⟨⟨_, (Λ.reach_corner_iff (K.vertexPoint v) e _ c).2 hr⟩, hN ⟨_, mem_insert_of_mem _ ?_, rfl⟩⟩⟩
    have hcell : Λ.complex.openCell (γ t) = ⟨m, (e, (γ t).label)⟩ := by
      have hpt : γ t = Λ.complex.map (n := m) (e, (γ t).label) z := by
        refine Eq.trans ?_ (Λ.cubePoint_of_isInterior e _ hz).symm
        exact Cover.ext hzp.symm rfl
      conv_lhs => rw [hpt]
      exact Λ.complex.openCell_map _ hz
    exact mem_iUnion₂.2 ⟨_, ⟨γ t, mem_range_self t, rfl⟩, by
      rw [hcell]
      exact ⟨c, rfl⟩⟩

end CubeComplex.Labelling
