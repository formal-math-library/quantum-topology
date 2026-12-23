import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleAcyclic

/-!
# The twisted flags on a side of the core

A closed chain of middle triangles and tetrahedra, each tetrahedron through two of the triangles,
carries the flags from the core whose faces off it lie on the chain. With weights that are one
between flags with equal faces off the core they form a twisted circle: they are acyclic when the
two products of the ratios of the weights along the chain differ.

## Main definitions

* `Canon.EndingFlag.IsFaceCycle`, `Canon.EndingFlag.IsSideFlag`, `Canon.EndingFlag.restFaces`

## Main results

* `Canon.EndingFlag.apply_eq_of_prefix`
* `Canon.EndingFlag.isAcyclic_side`
-/

noncomputable section

open Finset
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ} {C : Finset V} {F : Type*} [Field F]

/-- A periodic chain of triangles `b i` meeting the core, each between the distinct tetrahedra
`t i` and `t (i + 1)`. -/
structure IsFaceCycle (face : ι → Finset V) (dim : ι → ℕ) (C : Finset V) (k : ℕ) (b t : ℕ → ι) :
    Prop where
  two_le : 2 ≤ k
  periodic_wall : Function.Periodic b k
  periodic_tet : Function.Periodic t k
  dim_wall : ∀ i, dim (b i) = 2
  dim_tet : ∀ i, dim (t i) = 3
  wall_meets : ∀ i, (face (b i) ∩ C).Nonempty
  wall_left : ∀ i, face (b i) ⊂ face (t i)
  wall_right : ∀ i, face (b i) ⊂ face (t (i + 1))
  injOn_wall : Set.InjOn b (Set.Iio k)
  injOn_tet : Set.InjOn t (Set.Iio k)

/-- A face is one of the chain. -/
def IsOnCycle (b t : ℕ → ι) (g : ι) : Prop :=
  (∃ i, g = b i) ∨ ∃ i, g = t i

/-- A flag starts in the core and its faces off it are on the chain. -/
def IsSideFlag (b t : ℕ → ι) (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
    3)) : Prop :=
  face s.first ⊆ C ∧ ∀ l, ¬face (s.seq rfl l) ⊆ C → IsOnCycle b t (s.seq rfl l)

open Classical in
/-- The faces of a flag off the core. -/
def restFaces (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) : Finset ι :=
  (univ.image (s.seq rfl)).filter fun g => ¬face g ⊆ C

omit [DecidableEq V] [Fintype ι] in
theorem exists_seq_of_rfl (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3))
    {k : ℕ} (h : s.deg = k) (l : Fin (s.deg + 1)) :
    ∃ l', s.seq rfl l = s.seq h l' := by
  subst h
  exact ⟨l, rfl⟩

omit [Fintype ι] in
open Classical in
theorem mem_restFaces {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
    {k : ℕ} (h : s.deg = k) {g : ι} :
    g ∈ restFaces s ↔ (∃ l, s.seq h l = g) ∧ ¬face g ⊆ C := by
  subst h
  simp [restFaces]

namespace IsFaceCycle

variable {k : ℕ} {b t : ℕ → ι} (hc : IsFaceCycle face dim C k b t)
include hc

omit [Fintype ι] in
theorem tet_eq_iff (i j : ℕ) : t i = t j ↔ i % k = j % k := by
  have hk : 0 < k := by linarith [hc.two_le]
  refine ⟨fun h => hc.injOn_tet (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
    (by rw [hc.periodic_tet.map_mod_nat, hc.periodic_tet.map_mod_nat, h]), fun h => ?_⟩
  rw [← hc.periodic_tet.map_mod_nat i, h, hc.periodic_tet.map_mod_nat]

omit [Fintype ι] in
theorem wall_eq_iff (i j : ℕ) : b i = b j ↔ i % k = j % k := by
  have hk : 0 < k := by linarith [hc.two_le]
  refine ⟨fun h => hc.injOn_wall (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
    (by rw [hc.periodic_wall.map_mod_nat, hc.periodic_wall.map_mod_nat, h]), fun h => ?_⟩
  rw [← hc.periodic_wall.map_mod_nat i, h, hc.periodic_wall.map_mod_nat]

omit [Fintype ι] in
theorem succ_mod_ne (i : ℕ) : (i + 1) % k ≠ i % k := fun h => by
  have := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by linarith [hc.two_le] : 1 < k)] at this
  exact one_ne_zero this

omit [Fintype ι] in
theorem tet_ne_succ (i : ℕ) : t i ≠ t (i + 1) := fun h =>
  hc.succ_mod_ne i ((hc.tet_eq_iff _ _).1 h.symm)

omit [Fintype ι] in
theorem wall_ne_succ (i : ℕ) : b i ≠ b (i + 1) := fun h =>
  hc.succ_mod_ne i ((hc.wall_eq_iff _ _).1 h.symm)

omit [Fintype ι] in
theorem dim_eq {g : ι} (hg : IsOnCycle b t g) : dim g = 2 ∨ dim g = 3 := by
  rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [.inl (hc.dim_wall i), .inr (hc.dim_tet i)]

theorem tet_of_wall_subset (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0) {i : ℕ} {x : ι}
    (hx : dim x = 3) (h : face (b i) ⊂ face x) : x = t i ∨ x = t (i + 1) := by
  have key : ∀ {y}, dim y = 3 → face (b i) ⊂ face y → d (b i) y ≠ 0 := fun hy h =>
    hd _ _ h.subset (by rw [hy, hc.dim_wall])
  exact hE.eq_or_eq_of_incidence (m := 2) (hc.dim_wall i) (key (hc.dim_tet i) (hc.wall_left i))
    (key (hc.dim_tet _) (hc.wall_right i)) (key hx h) (hc.tet_ne_succ i)

theorem wall_of_subset_tet (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0) {i j : ℕ}
    (h : face (b j) ⊂ face (t (i + 1))) : b j = b i ∨ b j = b (i + 1) := by
  rcases hc.tet_of_wall_subset hE hd (hc.dim_tet _) h with e | e
  · exact .inr ((hc.wall_eq_iff _ _).2 ((hc.tet_eq_iff _ _).1 e).symm)
  · exact .inl ((hc.wall_eq_iff _ _).2
      (Nat.ModEq.add_right_cancel' 1 ((hc.tet_eq_iff _ _).1 e)).symm)

end IsFaceCycle

omit [DecidableEq V] [Fintype ι] in
theorem first_last_of_pair {r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
    (hr : r.deg = 1) : r.seq hr = ![r.first, r.last] := by
  funext i
  fin_cases i
  exacts [r.seq_zero hr, r.seq_last hr]

omit [DecidableEq V] [Fintype ι] in
theorem eq_of_pair {r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
    (hr : r.deg = 1) (hr' : r'.deg = 1) (h₁ : r.first = r'.first)
    (h₂ : r.last = r'.last) : r = r' :=
  ext_seq hr hr' (by rw [first_last_of_pair hr, first_last_of_pair hr', h₁, h₂])

omit [DecidableEq V] in
open Classical in
/-- A flat function takes at the two ends of a step, from one face of the core, values in the
ratio of the weights. -/
theorem apply_eq_mul_of_flat {w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
    3) → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ}
        {φ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F}
    (hφ : ∀ x, φ x ≠ 0 → x.deg = 1 ∧ face x.first ⊆ C) {f g g' : ι}
    (hgg : face g ⊂ face g') (hg : ¬face g ⊆ C)
    {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} (hs : s.deg = 2)
        (hseq : s.seq hs = ![f, g, g'])
    (hflat : ∑ x, φ x * twist incidence w x s = 0) {r r' :
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} (hr : r.deg = 1)
    (hr₁ : r.first = f) (hr₂ : r.last = g) (hr' : r'.deg = 1) (hr₁' : r'.first = f)
    (hr₂' : r'.last = g') {ρ : Fˣ} (hρ : ρ * w r s = w r' s) : φ r = ρ * φ r' := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have e₁ := incidence_eq_neg_one_pow hirr hr hs 2
    (by rw [first_last_of_pair hr, hr₁, hr₂, hseq]; funext l; fin_cases l <;> rfl)
  have e₂ := incidence_eq_neg_one_pow hirr hr' hs 1
    (by rw [first_last_of_pair hr', hr₁', hr₂', hseq]; funext l; fin_cases l <;> rfl)
  have hne : r ≠ r' := fun e => (hgg.ne (congrArg face (by rw [← hr₂, ← hr₂', e])))
  rw [sum_eq_add_of_mem r r' (mem_univ r) (mem_univ r') hne fun x _ hx => ?_] at hflat
  · simp only [twist, e₁, e₂] at hflat
    push_cast at hflat
    rw [← hρ, Units.val_mul] at hflat
    refine mul_right_cancel₀ (w r s).ne_zero (show φ r * w r s = ρ * φ r' * w r s from ?_)
    norm_num at hflat
    linear_combination hflat
  by_contra h'
  obtain ⟨hφx, ha⟩ := mul_ne_zero_iff.1 h'
  obtain ⟨hx1, hxC⟩ := hφ x hφx
  obtain ⟨j, hj⟩ := exists_of_incidence hx1 hs fun e => ha (by simp [twist, e])
  have h₁ := congrFun hj 0
  have h₂ := congrFun hj (Fin.last 1)
  rw [x.seq_zero, hseq] at h₁
  rw [x.seq_last, hseq] at h₂
  fin_cases j
  · exact hg (show face g ⊆ C from (show x.first = g from h₁) ▸ hxC)
  · exact hx.2 (eq_of_pair hx1 hr' (h₁.trans hr₁'.symm) (h₂.trans hr₂'.symm))
  · exact hx.1 (eq_of_pair hx1 hr (h₁.trans hr₁.symm) (h₂.trans hr₂.symm))

omit [Fintype ι] in
open Classical in
/-- A flag of one step from the core and the flag with one more core face in front have the same
faces off the core. -/
theorem restFaces_eq_of_prefix {x s : (EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3)} (hx : x.deg = 1) (hs : s.deg = 2) {f B g : ι}
    (hseq : s.seq hs = ![f, B, g]) (hfC : face f ⊆ C) (hBC : face B ⊆ C) (hxC : face x.first ⊆ C)
    (hxl : x.last = g) : restFaces x = restFaces s := by
  ext u
  rw [mem_restFaces hx, mem_restFaces hs, first_last_of_pair hx, hxl, hseq]
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨rfl | rfl, h'⟩
    exacts [absurd hxC h', ⟨.inr (.inr rfl), h'⟩]
  · rintro ⟨rfl | rfl | rfl, h'⟩
    exacts [absurd hfC h', absurd hBC h', ⟨.inr rfl, h'⟩]

open Classical in
/-- With weights one between equal faces off the core, a flat function has one value over all
prefixes in the core. -/
theorem apply_eq_of_prefix {w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)
    → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ}
        {φ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F}
    (hφ : ∀ x, φ x ≠ 0 → x.deg = 1 ∧ face x.first ⊆ C)
        {r r' s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
          (hr : r.deg = 1)
    (hr' : r'.deg = 1) (hs : s.deg = 2) (hrC : face r.first ⊆ C) (hr'C : face r'.first ⊆ C)
    (hl : r'.last = r.last) (hne : r.first ≠ r'.first)
    (hseq : s.seq hs = ![r.first, r'.first, r.last])
    (hw₁ : ∀ x : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), x = r ∨ x = r'
        → incidence x s ≠ 0 → restFaces x = restFaces s →
      w x s = 1)
    (hflat : ∑ x, φ x * twist incidence w x s = 0) : φ r = φ r' := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have e₁ := incidence_eq_neg_one_pow hirr hr hs 1
    (by rw [first_last_of_pair hr, hseq]; funext l; fin_cases l <;> rfl)
  have e₀ := incidence_eq_neg_one_pow hirr hr' hs 0
    (by rw [first_last_of_pair hr', hl, hseq]; funext l; fin_cases l <;> rfl)
  rw [sum_eq_add_of_mem r r' (mem_univ r) (mem_univ r') (fun e => hne (e ▸ rfl))
    fun x _ hx => ?_] at hflat
  · simp only [twist, e₁, e₀,
      hw₁ r (.inl rfl) (incidence_ne_zero e₁)
        (restFaces_eq_of_prefix hr hs hseq hrC hr'C hrC rfl),
      hw₁ r' (.inr rfl) (incidence_ne_zero e₀)
        (restFaces_eq_of_prefix hr' hs hseq hrC hr'C hr'C hl)] at hflat
    norm_num at hflat
    linear_combination -hflat
  by_contra h'
  obtain ⟨hφx, ha⟩ := mul_ne_zero_iff.1 h'
  have hx1 := (hφ x hφx).1
  obtain ⟨j, hj⟩ := exists_of_incidence hx1 hs fun e => ha (by simp [twist, e])
  have u₁ := congrFun hj 0
  have u₂ := congrFun hj (Fin.last 1)
  rw [x.seq_zero, hseq] at u₁
  rw [x.seq_last, hseq] at u₂
  fin_cases j
  · exact hx.2 (eq_of_pair hx1 hr' u₁ (u₂.trans hl.symm))
  · exact hx.1 (eq_of_pair hx1 hr u₁ u₂)
  · exact x.mem_last ((show x.last = r'.first from u₂) ▸ hr'C)

variable (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
  (hcore : ∀ r, face r ⊆ C → dim r ≤ 1) {k : ℕ} {b t : ℕ → ι}
  (hc : IsFaceCycle face dim C k b t)
  (w : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 →
    EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 → Fˣ) (ρ ρ' : ℕ → Fˣ)
  (hρ : ∀ i < k, ∀ s r r' : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3,
    ∀ hs : s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
    incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
      (s.last = t i → r'.last = t i → ρ i * w r s = w r' s) ∧
      (s.last = t (i + 1) → r'.last = t (i + 1) → ρ' i * w r s = w r' s))
  (hne : ∏ i ∈ range k, ρ i ≠ ∏ i ∈ range k, ρ' i)
include hE hcore hc hρ hne

omit hE in
open Classical in
/-- Values at the ends of the steps, one prefix per face, vanish when the products differ. -/
theorem eq_zero_on_cycle {φ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
    F} (hφ : ∀ x, φ x ≠ 0 → x.deg = 1 ∧ face x.first ⊆ C)
    (pre : ι → ι) (hpre : ∀ g, IsOnCycle b t g → face (pre g) ⊆ C ∧ face (pre g) ⊂ face g)
    (hstep : ∀ i x, (x = t i ∨ x = t (i + 1)) → ∀ (r r' :
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)),
          r.deg = 1 → r'.deg = 1 →
      r.first = pre (b i) → r'.first = pre x → r.last = x → r'.last = x → φ r = φ r')
    (hflat : ∀ s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀ hs : s.deg
        = 2, (∃ i, s.first = pre (b i) ∧ s.seq hs 1 = b i ∧
      (s.last = t i ∨ s.last = t (i + 1))) → ∑ x, φ x * twist incidence w x s = 0)
    (r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hr : r.deg = 1)
        (hr₁ : r.first = pre r.last) (hr₂ : IsOnCycle b t r.last) :
    φ r = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have hoff : ∀ g, IsOnCycle b t g → ¬face g ⊆ C := fun g hg h => by
    have := hcore g h
    rcases hc.dim_eq hg with e | e <;> omega
  have hflag : ∀ {f g}, face f ⊂ face g → ¬face g ⊆ C →
      ∃ r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), r.deg = 1 ∧ r.first
          = f ∧ r.last = g := fun {f g} h hg => by
    obtain ⟨r, hr, hrs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 1) (by omega) (f := ![f, g])
      (fun j => by fin_cases j; exact h) hg
    exact ⟨r, hr, by rw [← r.seq_zero hr, hrs]; rfl, by rw [← r.seq_last hr, hrs]; rfl⟩
  have hex : ∀ g : {g // IsOnCycle b t g}, ∃ r : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3), r.deg = 1 ∧ r.first = pre g ∧
      r.last = g.1 := fun g => hflag (hpre g.1 g.2).2 (hoff g.1 g.2)
  choose P hP₁ hP₂ hP₃ using hex
  let val : ι → F := fun g => if h : IsOnCycle b t g then φ (P ⟨g, h⟩) else 0
  have key : ∀ i < k, ∀ x ν, (x = t i ∨ x = t (i + 1)) →
      (∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀ hs : s.deg
          = 2, face s.first ⊆ C → s.seq hs 1 = b i →
        incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
        s.last = x → r'.last = x →
        ν * w r s = w r' s) → val (b i) = (ν : Fˣ) * val x := by
    intro i _ x ν hx hν
    have hb : IsOnCycle b t (b i) := .inl ⟨i, rfl⟩
    have hxc : IsOnCycle b t x := hx.elim (fun e => .inr ⟨i, e⟩) fun e => .inr ⟨i + 1, e⟩
    have hbx : face (b i) ⊂ face x :=
      hx.elim (fun e => e ▸ hc.wall_left i) fun e => e ▸ hc.wall_right i
    obtain ⟨hfC, hfb⟩ := hpre _ hb
    obtain ⟨s, hs, hseq⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![pre (b i), b i, x])
      (fun j => by fin_cases j; exacts [hfb, hbx]) (hoff x hxc)
    have hs₀ : s.first = pre (b i) := by rw [← s.seq_zero hs, hseq]; rfl
    have hs₁ : s.seq hs 1 = b i := by rw [hseq]; rfl
    have hs₂ : s.last = x := by rw [← s.seq_last hs, hseq]; rfl
    obtain ⟨r', hr', hr₁', hr₂'⟩ := hflag (hfb.trans hbx) (hoff x hxc)
    have hw := hν s (P ⟨b i, hb⟩) r' hs (hs₀ ▸ hfC) hs₁
      (incidence_ne_zero (incidence_eq_neg_one_pow hirr (hP₁ _) hs 2 (by
        rw [first_last_of_pair (hP₁ _), hP₂, hP₃, hseq]; funext l; fin_cases l <;> rfl)))
      (incidence_ne_zero (incidence_eq_neg_one_pow hirr hr' hs 1 (by
        rw [first_last_of_pair hr', hr₁', hr₂', hseq]; funext l; fin_cases l <;> rfl)))
      (hP₃ _) (hr₁'.trans hs₀.symm) hs₂ hr₂'
    have h₁ := apply_eq_mul_of_flat hφ hbx (hoff _ hb) hs hseq
      (hflat s hs ⟨i, hs₀, hs₁, hs₂.symm ▸ hx⟩) (hP₁ _) (hP₂ _) (hP₃ _) hr' hr₁' hr₂' hw
    simp only [val, dif_pos hb, dif_pos hxc]
    rw [h₁, hstep i x hx r' (P ⟨x, hxc⟩) hr' (hP₁ _) hr₁' (hP₂ _) hr₂' (hP₃ _)]
  have hz := eq_zero_of_zigzag (F := F) (show 0 < k by linarith [hc.two_le])
    (fun i => val (b i)) (fun i => val (t i)) (fun i => by simp only [hc.periodic_wall i])
    (fun i => by simp only [hc.periodic_tet i]) ρ ρ'
    (fun i hi => key i hi _ _ (.inl rfl) fun s r r' hs h₁ h₂ h₃ h₄ h₅ h₈ h₆ h₇ =>
      (hρ i hi s r r' hs h₁ h₂ h₃ h₄ h₅ h₈).1 h₆ h₇)
    (fun i hi => key i hi _ _ (.inr rfl) fun s r r' hs h₁ h₂ h₃ h₄ h₅ h₈ h₆ h₇ =>
      (hρ i hi s r r' hs h₁ h₂ h₃ h₄ h₅ h₈).2 h₆ h₇) hne
  have hr0 : val r.last = 0 := by
    rcases hr₂ with ⟨i, hi⟩ | ⟨i, hi⟩
    exacts [hi ▸ hz.1 i, hi ▸ hz.2 i]
  simp only [val, dif_pos hr₂] at hr0
  rwa [eq_of_pair hr (hP₁ ⟨_, hr₂⟩) (hr₁.trans (hP₂ ⟨_, hr₂⟩).symm) (hP₃ ⟨_, hr₂⟩).symm]

omit hρ hne hcore hc in
open Classical in
/-- The flags on a set of faces that end at a face count to the function that with its values
below adds up to one there. -/
theorem sum_flags_of_forall {P : ι → Prop} [DecidablePred P] {c : ι → ℤ}
    (hP : ∀ r, P r → c r + ∑ x ∈ univ.filter (fun x => face x ⊂ face r ∧ P x), c x = 1)
    {S : Finset (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
        (hS : ∀ s, s ∈ S ↔ ∀ l, P (s.seq rfl l)) :
    ∑ s ∈ S, (-1 : ℤ) ^ s.deg =
      ∑ g ∈ univ.filter (fun g => P g ∧ ¬face g ⊆ C), c g := by
  let lt' : ι → ι → Prop := fun r s => face r ⊂ face s ∧ P r
  let c' : ι → ℤ := fun r =>
    if P r then c r else 1 - ∑ x ∈ univ.filter (fun x => face x ⊂ face r ∧ P x), c x
  have hc' : ∀ r, c' r + ∑ x ∈ @filter ι (lt' · r) (fun x => propDecidable _) univ, c' x = 1 :=
    fun r => by
      rw [show @filter ι (lt' · r) (fun x => propDecidable _) univ =
        univ.filter (fun x => face x ⊂ face r ∧ P x) by ext; simp [lt'],
        sum_congr rfl (g := c) fun x hx => if_pos (mem_filter.1 hx).2.2]
      simp only [c']
      split_ifs with h
      exacts [hP r h, sub_add_cancel _ _]
  let G := EndingFlag lt' (fun g => P g ∧ ¬face g ⊆ C) 3
  have hG : ∑ f : G, (-1 : ℤ) ^ f.deg = ∑ g ∈ univ.filter (fun g => P g ∧ ¬face g ⊆ C), c g := by
    rw [← sum_fiberwise univ (fun f : G => f.last) fun f => (-1 : ℤ) ^ f.deg, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : P g ∧ ¬face g ⊆ C
    · rw [if_pos hg, sum_last_eq (ht := dim) (fun r s h => hE.deg_lt h.1) hE.deg_le hc' hg]
      exact if_pos hg.1
    · rw [if_neg hg]
      exact sum_eq_zero fun f hf => absurd ((mem_filter.1 hf).2 ▸ f.mem_last) hg
  rw [← hG]
  refine sum_bij (fun s hs => (⟨s.1, s.2.1, fun j => ⟨s.2.2.1 j, (hS s).1 hs j.castSucc⟩,
    (hS s).1 hs (Fin.last _), s.mem_last⟩ : G)) (fun _ _ => mem_univ _) ?_ (fun f _ => ?_)
    fun _ _ => rfl
  · rintro ⟨n, g, hg⟩ _ ⟨n', g', hg'⟩ _ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : g = g' := congrArg Subtype.val (eq_of_heq h)
    rfl
  · refine ⟨⟨f.1, f.2.1, fun j => (f.2.2.1 j).1, f.mem_last.2⟩,
      (hS _).2 fun l => ?_, rfl⟩
    induction l using Fin.lastCases with
    | last => exact f.mem_last.1
    | cast j => exact (f.2.2.1 j).2

omit hρ hne hc hE hcore in
open Classical in
/-- The faces in the core of a face that meets it count to one. -/
theorem sum_core_below_eq_one (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A) {r : ι}
    (hr : (face r ∩ C).Nonempty) :
    ∑ x ∈ univ.filter (fun x => face x ⊆ face r ∧ face x ⊆ C), (-1 : ℤ) ^ dim x = 1 := by
  have h := sum_powerset_neg_one_pow_card (x := face r ∩ C)
  rw [if_neg hr.ne_empty, ← insert_erase (empty_mem_powerset (face r ∩ C)),
    sum_insert (notMem_erase _ _), card_empty, pow_zero] at h
  have h' : ∑ x ∈ univ.filter (fun x => face x ⊆ face r ∧ face x ⊆ C), (-1 : ℤ) ^ dim x =
      -∑ A ∈ (face r ∩ C).powerset.erase ∅, (-1 : ℤ) ^ A.card := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun x _ => face x) (fun x hx => ?_) (fun x _ x' _ e => hinj e)
      (fun A hA => ?_) fun x _ => by rw [hcard, pow_succ]; ring
    · rw [mem_erase, mem_powerset]
      exact ⟨(card_pos.1 (by rw [hcard]; omega) : (face x).Nonempty).ne_empty,
        subset_inter (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2⟩
    · rw [mem_erase, mem_powerset] at hA
      obtain ⟨x, rfl⟩ := hdown r A (hA.2.trans inter_subset_left) (nonempty_iff_ne_empty.2 hA.1)
      exact ⟨x, mem_filter.2 ⟨mem_univ _, hA.2.trans inter_subset_left,
        hA.2.trans inter_subset_right⟩, rfl⟩
  linarith

omit hρ hne in
open Classical in
/-- The flags on the chain count to zero. -/
theorem sum_side_eq_zero (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0) :
    ∑ s : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // IsSideFlag b t
        s}, (-1 : ℤ) ^ s.1.deg = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hoff : ∀ g, IsOnCycle b t g → ¬face g ⊆ C := fun g hg h => by
    have := hcore g h
    rcases hc.dim_eq hg with e | e <;> omega
  have hmeets : ∀ g, IsOnCycle b t g → (face g ∩ C).Nonempty := by
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hc.wall_meets i
    · exact (hc.wall_meets i).mono (inter_subset_inter_right (hc.wall_left i).subset)
  -- with the core, everything cancels at the chain
  let P : ι → Prop := fun r => face r ⊆ C ∨ IsOnCycle b t r
  have hP : ∑ s ∈ univ.filter (fun s : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3) => ∀ l, P (s.seq rfl l)), (-1 : ℤ) ^ s.deg = 0 := by
    let c : ι → ℤ := fun r => if face r ⊆ C then (-1) ^ dim r else 0
    refine Eq.trans (sum_flags_of_forall (P := P) hE (c := c)
      (fun r hr => ?_) (fun s => by simp only [mem_filter, mem_univ, true_and])) ?_
    rotate_left
    · exact sum_eq_zero fun g hg => if_neg (mem_filter.1 hg).2.2
    have hsum : ∑ x ∈ univ.filter (fun x => face x ⊂ face r ∧ P x), c x =
        ∑ x ∈ univ.filter (fun x => face x ⊂ face r ∧ face x ⊆ C), (-1 : ℤ) ^ dim x := by
      simp only [c, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : face x ⊆ C <;> simp [P, h]
    rw [hsum]
    rcases hr with hr | hr
    · have h := sum_core_below_eq_one (C := C) hinj hcard hdown (r := r)
        (by rw [inter_eq_left.2 hr]; exact card_pos.1 (by rw [hcard]; omega))
      rw [show univ.filter (fun x => face x ⊆ face r ∧ face x ⊆ C) =
        insert r (univ.filter fun x => face x ⊂ face r ∧ face x ⊆ C) from ?_,
        sum_insert (by simp)] at h
      · simpa [c, hr] using h
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun h => h.1.eq_or_ssubset.imp (fun e => hinj e) fun e => ⟨e, h.2⟩, ?_⟩
      rintro (rfl | h)
      exacts [⟨subset_rfl, hr⟩, ⟨h.1.subset, h.2⟩]
    · rw [show c r = 0 from if_neg (hoff r hr), zero_add, filter_congr fun x _ =>
        show face x ⊂ face r ∧ face x ⊆ C ↔ face x ⊆ face r ∧ face x ⊆ C from
          ⟨fun h => ⟨h.1.subset, h.2⟩, fun h => ⟨h.1.ssubset_of_ne fun e =>
            hoff r hr (e ▸ h.2), h.2⟩⟩]
      exact sum_core_below_eq_one hinj hcard hdown (hmeets r hr)
  -- and the chain alone is a circle
  have hQ : ∑ s ∈ univ.filter (fun s : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3) => ∀ l, IsOnCycle b t (s.seq rfl l)),
      (-1 : ℤ) ^ s.deg = 0 := by
    let c : ι → ℤ := fun r => if dim r = 2 then 1 else -1
    refine Eq.trans (sum_flags_of_forall (P := IsOnCycle b t) hE (c := c)
      (fun r hr => ?_) (fun s => by simp only [mem_filter, mem_univ, true_and])) ?_
    rotate_left
    · have hk : 0 < k := by linarith [hc.two_le]
      have himg : ∀ {f : ℕ → ι}, Function.Periodic f k → Set.InjOn f (Set.Iio k) →
          ((range k).image f).card = k ∧ ∀ i, f i ∈ (range k).image f := fun hp hi =>
        ⟨by rw [card_image_of_injOn (by simpa using hi), card_range], fun i => mem_image.2
          ⟨i % k, mem_range.2 (Nat.mod_lt _ hk), hp.map_mod_nat i⟩⟩
      obtain ⟨hb₁, hb₂⟩ := himg hc.periodic_wall hc.injOn_wall
      obtain ⟨ht₁, ht₂⟩ := himg hc.periodic_tet hc.injOn_tet
      rw [show univ.filter (fun g => IsOnCycle b t g ∧ ¬face g ⊆ C) =
        (range k).image b ∪ (range k).image t from ?_, sum_union (disjoint_left.2 fun g h h' => ?_),
        sum_congr rfl (g := fun _ => (1 : ℤ)) fun g hg => ?_,
        sum_congr rfl (s₁ := (range k).image t) (g := fun _ => (-1 : ℤ)) fun g hg => ?_,
        sum_const, sum_const, hb₁, ht₁]
      · simp
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hg
        simp [c, hc.dim_tet]
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hg
        simp [c, hc.dim_wall]
      · obtain ⟨i, -, rfl⟩ := mem_image.1 h
        obtain ⟨j, -, hj⟩ := mem_image.1 h'
        have := congrArg dim hj
        rw [hc.dim_wall, hc.dim_tet] at this
        omega
      · ext g
        simp only [mem_filter, mem_univ, true_and, mem_union]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases h.1 with ⟨i, rfl⟩ | ⟨i, rfl⟩
          exacts [.inl (hb₂ i), .inr (ht₂ i)]
        · have : IsOnCycle b t g := by
            rcases h with h | h <;> obtain ⟨i, -, rfl⟩ := mem_image.1 h
            exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
          exact ⟨this, hoff g this⟩
    rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show univ.filter (fun x => face x ⊂ face (b i) ∧ IsOnCycle b t x) = ∅ from
        filter_eq_empty_iff.2 fun x _ h => by
          have := hE.deg_lt h.1
          rw [hc.dim_wall] at this
          rcases hc.dim_eq h.2 with e | e <;> omega]
      simp [c, hc.dim_wall]
    · obtain ⟨j, hj⟩ : ∃ j, t i = t (j + 1) := ⟨i + (k - 1), by
        rw [show i + (k - 1) + 1 = i + k by have := hc.two_le; omega, hc.periodic_tet]⟩
      rw [hj, show univ.filter (fun x => face x ⊂ face (t (j + 1)) ∧ IsOnCycle b t x) =
        {b j, b (j + 1)} from ?_, sum_pair (hc.wall_ne_succ j)]
      · simp [c, hc.dim_wall, hc.dim_tet]
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun h => ?_, ?_⟩
      · rcases h.2 with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · exact hc.wall_of_subset_tet hE hd h.1
        · have := hE.deg_lt h.1
          simp [hc.dim_tet] at this
      · rintro (rfl | rfl)
        exacts [⟨hc.wall_right j, .inl ⟨j, rfl⟩⟩, ⟨hc.wall_left _, .inl ⟨j + 1, rfl⟩⟩]
  rw [← sum_filter_add_sum_filter_not (univ.filter fun s :
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) => ∀ l, P (s.seq rfl l))
    (fun s => face s.first ⊆ C), filter_filter, filter_filter] at hP
  rw [filter_congr (s := univ)
    (p := fun s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) =>
        (∀ l, P (s.seq rfl l)) ∧ ¬face s.first ⊆ C)
    (q := fun s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) => ∀ l,
        IsOnCycle b t (s.seq rfl l)) fun s _ => ?_, hQ, add_zero] at hP
  · rw [← hP]
    symm
    refine sum_subtype _ (fun s => ?_) fun s : (EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3) => (-1 : ℤ) ^ s.deg
    simp only [mem_filter, mem_univ, true_and, IsSideFlag]
    exact ⟨fun h => ⟨h.2, fun l hl => (h.1 l).resolve_left hl⟩,
      fun h => ⟨fun l => (Classical.em _).imp id (h.2 l), h.1⟩⟩
  refine ⟨fun h l => (h.1 l).resolve_left fun hl => h.2 ?_, fun h => ⟨fun l => .inr (h l), ?_⟩⟩
  · have hle : face s.first ⊆ face (s.seq rfl l) := by
      rcases eq_or_lt_of_le (f := s.seq rfl) (isFlagFor_iff_liftFun.1 (s.isFlagFor_seq rfl))
        (Fin.zero_le l) with e | e <;> rw [s.seq_zero] at e
      exacts [(congrArg face e).subset, e.subset]
    exact hle.trans hl
  · have := hoff _ (h 0)
    rwa [s.seq_zero] at this

omit hE in
open Classical in
/-- The twisted flags on a chain are acyclic when the products of the ratios differ. -/
theorem isAcyclic_side (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
    (hw₁ : ∀ r s, incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1)
    (h : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
        3) // IsSideFlag b t s} => s.1.deg)
      fun r s => twist incidence w r.1 s.1) : (ofFaces _ _ h).IsAcyclic := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have hoff : ∀ g, IsOnCycle b t g → ¬face g ⊆ C := fun g hg h => by
    have := hcore g h
    rcases hc.dim_eq hg with e | e <;> omega
  have hseqP : ∀ {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)},
      IsSideFlag b t s → ∀ {n : ℕ} (hn : s.deg = n) l,
      ¬face (s.seq hn l) ⊆ C → IsOnCycle b t (s.seq hn l) := fun {s} hs n hn l hl => by
    subst hn; exact hs.2 l hl
  let σ := {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // IsSideFlag b
      t s}
  let ext : (σ → F) → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F := fun
      φ f => if hf : IsSideFlag b t f then φ ⟨f, hf⟩ else 0
  have hsum : ∀ (φ : σ → F) (G : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)
      → F), ∑ f, ext φ f * G f = ∑ r : σ, φ r * G r.1 :=
    fun φ G => by
      refine Eq.trans (sum_filter_of_ne (p := IsSideFlag b t)
        fun f _ hne => of_not_not fun hn => hne (by simp [ext, hn])).symm ?_
      rw [Finset.sum_subtype (p := IsSideFlag b t) _ (fun f => by simp)]
      exact sum_congr rfl fun r _ => by simp [ext, r.2]
  have hval : ∀ (φ : σ → F) (r : σ), ext φ r.1 = φ r := fun φ r => dif_pos r.2
  have hsupp : ∀ (φ : σ → F) {f}, ext φ f ≠ 0 → ∃ hf, φ ⟨f, hf⟩ ≠ 0 := fun φ {f} hne => by
    by_cases hf : IsSideFlag b t f
    · exact ⟨hf, by simpa [ext, hf] using hne⟩
    · exact absurd (dif_neg hf) hne
  refine BasedChainComplex.isAcyclic_ofFaces_of_three_degrees h 1
    (fun s => ⟨one_le_deg (C := C) s.2.1, s.1.deg_le⟩) (fun x hx hrow => ?_)
    (fun φ hφ hcol => ?_) (sum_side_eq_zero hE hcore hc hinj hcard hdown hd)
  · -- a quad has its edge in the core, the only filling of that place
    funext S
    by_contra hS
    have hS3 := hx S hS
    have hq := S.1.isFlagFor_seq hS3
    have hdimS := dim_eq_of_quad hE hq
    have h1C : face (S.1.seq hS3 1) ⊆ C := by
      by_contra h1
      have := hc.dim_eq (hseqP S.2 hS3 1 h1)
      rw [hdimS] at this
      simp at this
    have hmono := isFlagFor_iff_liftFun.1 hq
    obtain ⟨r, hr, hrs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega)
      (f := S.1.seq hS3 ∘ (1 : Fin 4).succAbove)
      (isFlagFor_iff_liftFun.2 fun a a' ha => hmono _ _ (Fin.strictMono_succAbove _ ha))
      (by show ¬face (S.1.seq hS3 (Fin.last 3)) ⊆ C; rw [S.1.seq_last]; exact S.1.mem_last)
    have hrσ : IsSideFlag b t r := by
      refine ⟨?_, fun l hl => ?_⟩
      · rw [← r.seq_zero hr, hrs]
        show face (S.1.seq hS3 0) ⊆ C
        rw [S.1.seq_zero]; exact S.2.1
      · obtain ⟨l', hl'⟩ := exists_seq_of_rfl r hr l
        rw [hl', hrs] at hl ⊢
        exact hseqP S.2 hS3 _ hl
    have h0 := hrow ⟨r, hrσ⟩ hr
    rw [sum_eq_single_of_mem S (mem_univ S) fun S' _ hS' => ?_] at h0
    · exact hS ((mul_eq_zero.1 h0).resolve_left
        (twist_ne_zero (incidence_eq_neg_one_pow hirr hr hS3 1 hrs)))
    by_contra h'
    obtain ⟨ha, hxS⟩ := mul_ne_zero_iff.1 h'
    have hS3' := hx S' hxS
    obtain ⟨j, hj⟩ := exists_of_incidence hr hS3' fun e => ha (by simp [twist, e])
    have hd' := dim_eq_of_quad hE (S'.1.isFlagFor_seq hS3')
    rw [hrs] at hj
    obtain rfl : 1 = j := Fin.succAbove_left_injective (funext fun a => Fin.ext (by
      rw [← hd' (j.succAbove a), ← hdimS (Fin.succAbove 1 a)]
      exact congrArg dim (congrFun hj a)))
    have hcap : ∀ (T : σ) (hT : T.1.deg = 3), face (T.1.seq hT 1) ⊆ C →
        face (T.1.seq hT 1) = face (T.1.seq hT 2) ∩ C := fun T hT hTC => by
      have hm := isFlagFor_iff_liftFun.1 (T.1.isFlagFor_seq hT)
      refine eq_of_subset_of_card_le (subset_inter (hm 1 2 (by decide)).subset hTC) ?_
      obtain ⟨x, hx⟩ := hdown (T.1.seq hT 2) (face (T.1.seq hT 2) ∩ C) inter_subset_left
        ((card_pos.1 (by rw [hcard]; omega) : (face (T.1.seq hT 1)).Nonempty).mono
          (subset_inter (hm 1 2 (by decide)).subset hTC))
      have := hcore x (hx ▸ inter_subset_right)
      rw [← hx, hcard, hcard, dim_eq_of_quad hE (T.1.isFlagFor_seq hT)]
      simp
      omega
    have h1C' : face (S'.1.seq hS3' 1) ⊆ C := by
      by_contra h1
      have := hc.dim_eq (hseqP S'.2 hS3' 1 h1)
      rw [hd'] at this
      simp at this
    refine hS' (Subtype.ext (ext_seq hS3' hS3 (funext fun l => ?_)))
    rcases Decidable.em (l = 1) with rfl | hl
    · refine hinj ?_
      rw [hcap S' hS3' h1C', hcap S hS3 h1C, show S'.1.seq hS3' 2 = S.1.seq hS3 2 from
        (congrFun hj 1).symm]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
      exact (congrFun hj a).symm
  · -- the values are constant over the prefixes of a face and flat along the chain
    set ψ := ext φ
    have hψ : ∀ x, ψ x ≠ 0 → x.deg = 1 ∧ face x.first ⊆ C := fun x hx => by
      obtain ⟨hf, hne⟩ := hsupp φ hx
      exact ⟨hφ _ hne, hf.1⟩
    have hflat : ∀ s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), s.deg =
        2 → IsSideFlag b t s →
        ∑ x, ψ x * twist incidence w x s = 0 := fun s hs hsσ => by
      rw [hsum]
      exact hcol ⟨s, hsσ⟩ hs
    have hmeets : ∀ g, IsOnCycle b t g → (face g ∩ C).Nonempty := by
      rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hc.wall_meets i
      · exact (hc.wall_meets i).mono (inter_subset_inter_right (hc.wall_left i).subset)
    have hpre : ∀ g, ∃ f, IsOnCycle b t g → face f = face g ∩ C := fun g => by
      by_cases hg : IsOnCycle b t g
      · obtain ⟨f, hf⟩ := hdown g _ inter_subset_left (hmeets g hg)
        exact ⟨f, fun _ => hf⟩
      · exact ⟨g, fun h => absurd h hg⟩
    choose pre hpre using hpre
    have hpre' : ∀ g, IsOnCycle b t g → face (pre g) ⊆ C ∧ face (pre g) ⊂ face g := fun g hg =>
      ⟨hpre g hg ▸ inter_subset_right, (hpre g hg ▸ inter_subset_left).ssubset_of_ne fun e =>
        hoff g hg (e ▸ hpre g hg ▸ inter_subset_right)⟩
    -- one value over all prefixes
    have hconst : ∀ (r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)),
        r.deg = 1 → r'.deg = 1 → face r.first ⊆ C →
        IsOnCycle b t r.last → r'.first = pre r.last → r'.last = r.last → ψ r = ψ r' := by
      intro r r' hr hr' hrC hg h₁ h₂
      by_cases hf : r.first = pre r.last
      · rw [eq_of_pair hr hr' (hf.trans h₁.symm) h₂.symm]
      have hrl : face r.first ⊂ face r.last := by
        have := (r.isFlagFor_seq hr) 0
        rwa [show Fin.castSucc (0 : Fin 1) = 0 from rfl,
          show (Fin.succ (0 : Fin 1)) = Fin.last 1 from rfl, r.seq_zero, r.seq_last] at this
      have hfp : face r.first ⊂ face (pre r.last) :=
        (hpre _ hg ▸ subset_inter hrl.subset hrC).ssubset_of_ne fun e => hf (hinj e)
      obtain ⟨s, hs, hseq⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
        (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega)
        (f := ![r.first, pre r.last, r.last])
        (fun j => by fin_cases j; exacts [hfp, (hpre' _ hg).2]) (hoff _ hg)
      have hσs : IsSideFlag b t s := by
        refine ⟨by rw [← s.seq_zero hs, hseq]; exact hrC, fun l hl => ?_⟩
        obtain ⟨l', hl'⟩ := exists_seq_of_rfl s hs l
        rw [hl', hseq] at hl ⊢
        fin_cases l'
        exacts [absurd hrC hl, absurd (hpre' _ hg).1 hl, hg]
      refine apply_eq_of_prefix hψ hr hr' hs hrC (h₁ ▸ (hpre' _ hg).1) h₂ (h₁.symm ▸ hf)
        (by rw [h₁, hseq]) (fun x _ hx hres => hw₁ x s hx hres) (hflat s hs hσs)
    funext r₀
    by_contra hr₀
    have hr1 := hφ r₀ hr₀
    have hg : IsOnCycle b t r₀.1.last := by
      have := hseqP r₀.2 hr1 (Fin.last 1)
      rw [r₀.1.seq_last] at this
      exact this r₀.1.mem_last
    obtain ⟨r', hr', hrs'⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 1) (by omega)
      (f := ![pre r₀.1.last, r₀.1.last]) (fun j => by fin_cases j; exact (hpre' _ hg).2)
      (hoff _ hg)
    have h₁ : r'.first = pre r₀.1.last := by rw [← r'.seq_zero hr', hrs']; rfl
    have h₂ : r'.last = r₀.1.last := by rw [← r'.seq_last hr', hrs']; rfl
    refine hr₀ ?_
    rw [← hval φ r₀, show ext φ r₀.1 = ψ r₀.1 from rfl, hconst r₀.1 r' hr1 hr' r₀.2.1 hg h₁ h₂]
    refine eq_zero_on_cycle hcore hc w ρ ρ' hρ hne hψ pre hpre'
      (fun i x hx r r'' hr hr'' e₁ e₁' e₂ e₂' => ?_) (fun s hs ⟨i, h₀, h₁', h₂'⟩ => ?_)
      r' hr' (by rw [h₁, h₂]) (h₂ ▸ hg)
    · refine hconst r r'' hr hr'' (e₁ ▸ (hpre' _ (.inl ⟨i, rfl⟩)).1) ?_ (e₁'.trans (by rw [e₂]))
        (e₂'.trans e₂.symm)
      exact e₂ ▸ hx.elim (fun e => .inr ⟨i, e⟩) fun e => .inr ⟨i + 1, e⟩
    · refine hflat s hs ⟨h₀ ▸ (hpre' _ (.inl ⟨i, rfl⟩)).1, fun l hl => ?_⟩
      obtain ⟨l', hl'⟩ := exists_seq_of_rfl s hs l
      rw [hl'] at hl ⊢
      fin_cases l'
      · exact absurd (show face (s.seq hs 0) ⊆ C by
          rw [s.seq_zero, h₀]; exact (hpre' _ (.inl ⟨i, rfl⟩)).1) hl
      · exact .inl ⟨i, h₁'⟩
      · show IsOnCycle b t (s.seq hs (Fin.last 2))
        rw [s.seq_last]
        exact h₂'.elim (fun e => .inr ⟨i, e⟩) fun e => .inr ⟨i + 1, e⟩

end Canon.EndingFlag

end
