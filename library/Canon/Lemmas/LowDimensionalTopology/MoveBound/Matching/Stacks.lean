/-
Stacks of parallel chords of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Stacks of parallel chords

The sites of the binding are the `n` vertices and the `n` gaps after them.  As the chords of a level
do not cross, they join at most `4 n` pairs of sites.  If no chord joins two points of one gap, the
points of a gap whose chords lead to one site are consecutive there and their chords are nested.  So
all but `8 n` of the interior points of a level have a successor with a parallel chord, and the far
ends of two such chords are consecutive as well.

## Main results

* `LowDimensionalTopology.Matching.card_le_two_mul_of_noncrossing`: pairs without crossings are few.
* `LowDimensionalTopology.Matching.Sheet.exists_parallel_succ`, `exists_parallel_pred`: chords to one site are
  consecutive.
* `LowDimensionalTopology.Matching.Sheet.IsSucc.mate_adjacent`, `exists_isSucc_mate`: their far ends too.
* `LowDimensionalTopology.Matching.Sheet.card_no_parallel_succ_le`: at most `8 n` exceptions on a level.
-/

namespace LowDimensionalTopology.Matching

open Finset

/-- **Pairs of points of a line that do not cross are at most twice as many as the points.** -/
theorem card_le_two_mul_of_noncrossing {m : ℕ} {E : Finset (Fin m × Fin m)}
    (hlt : ∀ e ∈ E, e.1 < e.2)
    (hcross : ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → f.1 < e.2 → f.2 ≤ e.2) : E.card ≤ 2 * m := by
  classical
  let f : Fin m × Fin m → Fin m × Bool := fun e =>
    if ∀ b, (e.1, b) ∈ E → b ≤ e.2 then (e.1, true) else (e.2, false)
  have hf : Set.InjOn f (E : Set (Fin m × Fin m)) := by
    rintro ⟨a, b⟩ he ⟨c, d⟩ hf' h
    simp only [f] at h
    split at h <;> rename_i h₁ <;> split at h <;> rename_i h₂ <;>
      simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false] at h
    · subst h
      exact Prod.ext rfl (le_antisymm (h₂ b he) (h₁ d hf'))
    · subst h
      push Not at h₁ h₂
      obtain ⟨b₁, hb₁, hb⟩ := h₁
      obtain ⟨d₁, hd₁, hd⟩ := h₂
      rcases lt_trichotomy a c with hac | hac | hac
      · exact absurd (hcross _ he _ hd₁ hac (hlt _ hf')) hd.not_ge
      · exact Prod.ext hac rfl
      · exact absurd (hcross _ hf' _ hb₁ hac (hlt _ he)) hb.not_ge
  calc E.card ≤ (univ : Finset (Fin m × Bool)).card :=
        card_le_card_of_injOn f (fun _ _ => mem_univ _) hf
    _ = 2 * m := by simp [mul_comm]

variable {n : ℕ}

/-- The site of a point: its vertex, or the gap in which it lies. -/
def site : Point n → Fin (2 * n)
  | .inl x => ⟨2 * x.1 + 1, by omega⟩
  | .inr x => ⟨2 * x.1, by omega⟩

/-- An interior point shares its site only with the points of its gap. -/
theorem site_eq_inl_iff {p : Point n} {x : Fin n × ℤ} :
    site p = site (.inl x) ↔ ∃ i, p = .inl (x.1, i) := by
  refine ⟨fun h => ?_, fun ⟨i, h⟩ => h ▸ rfl⟩
  rcases p with ⟨g, i⟩ | ⟨g, i⟩ <;> simp only [site, Fin.mk.injEq] at h
  · obtain rfl : g = x.1 := Fin.ext (by omega)
    exact ⟨i, rfl⟩
  · omega

/-- The order along the binding refines that of the sites. -/
theorem Rim.key_lt_key_of_site (R : Rim n) {p q : Point n} (h : site p < site q) :
    R.key p < R.key q := by
  rcases p with x | x <;> rcases q with y | y <;>
    simp only [site, Fin.mk_lt_mk] at h <;>
    simp only [Rim.key, Prod.Lex.toLex_lt_toLex] <;> exact Or.inl (by omega)

/-- The sites follow the order along the binding. -/
theorem Rim.site_le_site_of_key (R : Rim n) {p q : Point n} (h : R.key p ≤ R.key q) :
    site p ≤ site q :=
  not_lt.1 fun hlt => (R.key_lt_key_of_site hlt).not_ge h

/-- In one gap the places give the order along the binding. -/
theorem Rim.key_inl_lt_iff (R : Rim n) {x y : Fin n × ℤ} (h : y.1 = x.1) :
    R.key (.inl x) < R.key (.inl y) ↔ x.2 < y.2 := by
  simp [Rim.key, Prod.Lex.toLex_lt_toLex, h]

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- No chord joins two points of one gap. -/
def NoGapChord : Prop :=
  ∀ k, ∀ x ∈ S.pts, site (S.mate k (.inl x)) ≠ site (Sum.inl x : Point n)

/-- The interior point `y` follows `x` directly in its gap. -/
def IsSucc (x y : Fin n × ℤ) : Prop :=
  y ∈ S.pts ∧ y.1 = x.1 ∧ x.2 < y.2 ∧ ∀ z ∈ S.pts, z.1 = x.1 → z.2 ≤ x.2 ∨ y.2 ≤ z.2

/-- The chords at two points lead to one site. -/
def IsParallel (k : ZMod n) (p q : Point n) : Prop :=
  site (S.mate k p) = site (S.mate k q)

variable {S}

/-- Two parallel chords from one site to another are nested. -/
theorem key_mate_lt_key_mate {k : ZMod n} {p q : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hq : q ∈ R.levelPts S.pts k) (hpq : R.key p < R.key q) (hsite : site q = site p)
    (hne : site (S.mate k p) ≠ site p) (hpar : S.IsParallel k p q) :
    R.key (S.mate k q) < R.key (S.mate k p) := by
  rcases hne.lt_or_gt with h | h
  · by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with he | hlt
    · have := congrArg (S.mate k) (R.key_injective he)
      rw [S.mate_mate k q hq, S.mate_mate k p hp] at this
      exact hpq.ne (congrArg R.key this)
    · have hmq : site (S.mate k q) < site p := hpar ▸ h
      have h₁ := S.noncrossing k _ (S.mate_mem k p hp) _ (S.mate_mem k q hq) hlt
        (by rw [S.mate_mate k p hp]; exact R.key_lt_key_of_site hmq)
      rw [S.mate_mate k q hq, S.mate_mate k p hp] at h₁
      exact h₁.2.not_gt hpq
  · refine (S.noncrossing k p hp q hq hpq (R.key_lt_key_of_site ?_)).2
    rwa [hsite]

/-- The points between two parallel chords at one gap lead to the same site. -/
theorem isParallel_of_between (hS : S.NoGapChord) {k : ZMod n} {x y z : Fin n × ℤ}
    (hx : x ∈ S.pts) (hy : y ∈ S.pts) (hz : z ∈ S.pts) (hy₁ : y.1 = x.1) (hz₁ : z.1 = x.1)
    (hxz : x.2 < z.2) (hzy : z.2 < y.2) (hpar : S.IsParallel k (.inl x) (.inl y)) :
    S.IsParallel k (.inl x) (.inl z) := by
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpy := (R.inl_mem_levelPts S.pts k).2 hy
  have hpz := (R.inl_mem_levelPts S.pts k).2 hz
  have hsz : site (Sum.inl z : Point n) = site (Sum.inl x : Point n) :=
    site_eq_inl_iff.2 ⟨z.2, by rw [← hz₁]⟩
  have hsy : site (Sum.inl y : Point n) = site (Sum.inl x : Point n) :=
    site_eq_inl_iff.2 ⟨y.2, by rw [← hy₁]⟩
  have kxz : R.key (.inl x) < R.key (.inl z) := (R.key_inl_lt_iff hz₁).2 hxz
  have kzy : R.key (.inl z) < R.key (.inl y) := (R.key_inl_lt_iff (by rw [hy₁, hz₁])).2 hzy
  have hzne := hS k z hz
  rw [hsz] at hzne
  have hxne := hS k x hx
  rcases hxne.lt_or_gt with h | h
  · -- the chords lead to an earlier site
    have kmy : R.key (S.mate k (.inl y)) < R.key (S.mate k (.inl x)) :=
      key_mate_lt_key_mate hpx hpy (kxz.trans kzy) hsy hxne hpar
    have kmx : R.key (S.mate k (.inl x)) < R.key (.inl x) := R.key_lt_key_of_site h
    have h₁ := (S.between_mate_iff (S.mate_mem k _ hpy) hpz).2
      ⟨kmy.trans (kmx.trans kxz), by rwa [S.mate_mate k _ hpy]⟩
    have h₂ : ¬ (R.key (S.mate k (.inl x)) < R.key (S.mate k (.inl z)) ∧
        R.key (S.mate k (.inl z)) < R.key (.inl x)) := fun hh => by
      have := (S.between_mate_iff (S.mate_mem k _ hpx) hpz).1
        ⟨hh.1, by rw [S.mate_mate k _ hpx]; exact hh.2⟩
      rw [S.mate_mate k _ hpx] at this
      exact this.2.not_gt kxz
    rw [S.mate_mate k _ hpy] at h₁
    have h₃ : R.key (S.mate k (.inl z)) ≤ R.key (S.mate k (.inl x)) := by
      by_contra hlt
      push Not at hlt
      have : ¬ R.key (S.mate k (.inl z)) < R.key (.inl x) := fun hh => h₂ ⟨hlt, hh⟩
      have ha := R.site_le_site_of_key (not_lt.1 this)
      have hb := R.site_le_site_of_key h₁.2.le
      rw [hsy] at hb
      exact hzne (le_antisymm hb ha)
    have ha := R.site_le_site_of_key h₃
    have hb := R.site_le_site_of_key h₁.1.le
    rw [← hpar] at hb
    exact (le_antisymm ha hb).symm
  · -- the chords lead to a later site
    have kxm : R.key (.inl z) < R.key (S.mate k (.inl x)) :=
      R.key_lt_key_of_site (hsz.symm ▸ h)
    have h₁ := S.noncrossing k _ hpx _ hpz kxz kxm
    have hz' : site (Sum.inl x : Point n) < site (S.mate k (.inl z)) :=
      lt_of_le_of_ne (R.site_le_site_of_key h₁.1.le) (Ne.symm hzne)
    have h₂ : R.key (S.mate k (.inl y)) ≤ R.key (S.mate k (.inl z)) := by
      refine ((S.noncrossing k _ hpz _ hpy kzy ?_).2).le
      exact R.key_lt_key_of_site (hsy.symm ▸ hz')
    have ha := R.site_le_site_of_key h₁.2.le
    have hb := R.site_le_site_of_key h₂
    rw [← hpar] at hb
    exact (le_antisymm ha hb).symm

/-- **A later point of the gap with a chord to the same site gives a parallel successor.** -/
theorem exists_parallel_succ (hS : S.NoGapChord) {k : ZMod n} {x y : Fin n × ℤ}
    (hx : x ∈ S.pts) (hy : y ∈ S.pts) (hy₁ : y.1 = x.1) (hxy : x.2 < y.2)
    (hpar : S.IsParallel k (.inl x) (.inl y)) :
    ∃ z, S.IsSucc x z ∧ S.IsParallel k (.inl x) (.inl z) := by
  classical
  obtain ⟨z, hz, hmin⟩ := exists_min_image
    (S.pts.filter fun z => z.1 = x.1 ∧ x.2 < z.2) (fun z => z.2)
    ⟨y, mem_filter.2 ⟨hy, hy₁, hxy⟩⟩
  simp only [mem_filter] at hz hmin
  refine ⟨z, ⟨hz.1, hz.2.1, hz.2.2, fun w hw hw₁ => ?_⟩, ?_⟩
  · exact (le_or_gt w.2 x.2).imp_right fun h => hmin w ⟨hw, hw₁, h⟩
  · rcases (hmin y ⟨hy, hy₁, hxy⟩).eq_or_lt with h | h
    · rwa [show z = y from Prod.ext (hz.2.1.trans hy₁.symm) h]
    · exact isParallel_of_between hS hx hy hz.1 hy₁ hz.2.1 hz.2.2 h hpar

/-- **An earlier point of the gap with a chord to the same site gives a parallel predecessor.** -/
theorem exists_parallel_pred (hS : S.NoGapChord) {k : ZMod n} {x y : Fin n × ℤ}
    (hx : x ∈ S.pts) (hy : y ∈ S.pts) (hy₁ : y.1 = x.1) (hxy : y.2 < x.2)
    (hpar : S.IsParallel k (.inl y) (.inl x)) :
    ∃ z, z ∈ S.pts ∧ S.IsSucc z x ∧ S.IsParallel k (.inl z) (.inl x) := by
  classical
  obtain ⟨z, hz, hmax⟩ := exists_max_image
    (S.pts.filter fun z => z.1 = x.1 ∧ z.2 < x.2) (fun z => z.2)
    ⟨y, mem_filter.2 ⟨hy, hy₁, hxy⟩⟩
  simp only [mem_filter] at hz hmax
  refine ⟨z, hz.1, ⟨hx, hz.2.1.symm, hz.2.2, fun w hw hw₁ => ?_⟩, ?_⟩
  · exact (lt_or_ge w.2 x.2).imp_left fun h => hmax w ⟨hw, hw₁.trans hz.2.1, h⟩
  · rcases (hmax y ⟨hy, hy₁, hxy⟩).eq_or_lt with h | h
    · rwa [show z = y from Prod.ext (hz.2.1.trans hy₁.symm) h.symm]
    · have := isParallel_of_between hS hy hx hz.1 hy₁.symm (hz.2.1.trans hy₁.symm) h hz.2.2 hpar
      exact this.symm.trans hpar

/-- **The far ends of parallel chords at neighbouring points are neighbours on their level**,
unless a chord between them returns to their site. -/
theorem IsSucc.mate_adjacent (hS : S.NoGapChord) {k : ZMod n} {x y : Fin n × ℤ}
    (h : S.IsSucc x y) (hx : x ∈ S.pts) (hpar : S.IsParallel k (.inl x) (.inl y))
    {r : Point n} (hr : r ∈ R.levelPts S.pts k) (h₁ : R.key (S.mate k (.inl y)) < R.key r)
    (h₂ : R.key r < R.key (S.mate k (.inl x))) :
    site r = site (S.mate k (.inl x)) ∧ site (S.mate k r) = site r := by
  obtain ⟨hy, hy₁, hxy, hmin⟩ := h
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpy := (R.inl_mem_levelPts S.pts k).2 hy
  have hsy : site (Sum.inl y : Point n) = site (Sum.inl x : Point n) :=
    site_eq_inl_iff.2 ⟨y.2, by rw [← hy₁]⟩
  have hr₁ : site r = site (S.mate k (.inl x)) := by
    refine le_antisymm (R.site_le_site_of_key h₂.le) ?_
    rw [show site (S.mate k (.inl x)) = site (S.mate k (.inl y)) from hpar]
    exact R.site_le_site_of_key h₁.le
  refine ⟨hr₁, hr₁ ▸ ?_⟩
  -- no interior point of the gap lies between `x` and `y`
  have hgap : ∀ q ∈ R.levelPts S.pts k, R.key (.inl x) < R.key q →
      R.key q < R.key (.inl y) → False := by
    intro q hq ha hb
    obtain ⟨i, rfl⟩ := site_eq_inl_iff.1
      (le_antisymm (hsy ▸ R.site_le_site_of_key hb.le) (R.site_le_site_of_key ha.le))
    rw [R.key_inl_lt_iff (x := x) (y := (x.1, i)) rfl] at ha
    rw [R.key_inl_lt_iff (x := (x.1, i)) (y := y) hy₁] at hb
    rcases hmin _ ((R.inl_mem_levelPts S.pts k).1 hq) rfl with h | h <;> simp at h <;> omega
  have hne := hS k x hx
  have hmem := S.mate_mem k r hr
  have hne₁ : S.mate k r ≠ S.mate k (.inl x) := fun e => by
    have := congrArg (S.mate k) e
    rw [S.mate_mate k r hr, S.mate_mate k _ hpx] at this
    exact hne (this ▸ hr₁).symm
  have hne₂ : S.mate k r ≠ S.mate k (.inl y) := fun e => by
    have := congrArg (S.mate k) e
    rw [S.mate_mate k r hr, S.mate_mate k _ hpy] at this
    exact hne ((hsy ▸ this ▸ hr₁ : site (Sum.inl x : Point n) = _).symm)
  rcases hne.lt_or_gt with hlt | hlt
  · -- the chords lead to an earlier site
    have kmx : R.key (S.mate k (.inl x)) < R.key (.inl x) := R.key_lt_key_of_site hlt
    have a₁ := (S.between_mate_iff (S.mate_mem k _ hpy) hr).2
      ⟨h₁, (h₂.trans kmx).trans (by
        rw [S.mate_mate k _ hpy]; exact (R.key_inl_lt_iff hy₁).2 hxy)⟩
    rw [S.mate_mate k _ hpy] at a₁
    have a₂ : R.key (S.mate k r) < R.key (S.mate k (.inl x)) := by
      by_contra hle
      push Not at hle
      have hgt := lt_of_le_of_ne hle fun e => hne₁ (R.key_injective e.symm)
      rcases lt_trichotomy (R.key (S.mate k r)) (R.key (.inl x)) with hc | hc | hc
      · have := (S.between_mate_iff (S.mate_mem k _ hpx) hr).1
          ⟨hgt, by rw [S.mate_mate k _ hpx]; exact hc⟩
        exact this.1.not_gt h₂
      · have e := congrArg (S.mate k) (R.key_injective hc)
        rw [S.mate_mate k r hr] at e
        exact h₂.ne (congrArg R.key e)
      · exact hgap _ hmem hc a₁.2
    refine le_antisymm (R.site_le_site_of_key a₂.le) ?_
    rw [show site (S.mate k (.inl x)) = site (S.mate k (.inl y)) from hpar]
    exact R.site_le_site_of_key a₁.1.le
  · -- the chords lead to a later site
    have kym : R.key (.inl y) < R.key (S.mate k (.inl y)) :=
      R.key_lt_key_of_site (by rw [hsy, ← show site (S.mate k (.inl x)) = _ from hpar]; exact hlt)
    have a₁ := (S.between_mate_iff hpx hr).2
      ⟨(((R.key_inl_lt_iff hy₁).2 hxy).trans kym).trans h₁, h₂⟩
    have a₂ : R.key (S.mate k (.inl y)) < R.key (S.mate k r) := by
      by_contra hle
      push Not at hle
      have hlt' := lt_of_le_of_ne hle fun e => hne₂ (R.key_injective e)
      rcases lt_trichotomy (R.key (.inl y)) (R.key (S.mate k r)) with hc | hc | hc
      · exact ((S.between_mate_iff hpy hr).1 ⟨hc, hlt'⟩).2.not_gt h₁
      · have e := congrArg (S.mate k) (R.key_injective hc)
        rw [S.mate_mate k r hr] at e
        exact h₁.ne (congrArg R.key e)
      · exact hgap _ hmem a₁.1 hc
    refine le_antisymm (R.site_le_site_of_key a₁.2.le) ?_
    rw [show site (S.mate k (.inl x)) = site (S.mate k (.inl y)) from hpar]
    exact R.site_le_site_of_key a₂.le

/-- If parallel chords lead to a gap, their far ends follow each other there in the other order. -/
theorem IsSucc.exists_isSucc_mate (hS : S.NoGapChord) {k : ZMod n} {x y x' : Fin n × ℤ}
    (h : S.IsSucc x y) (hx : x ∈ S.pts) (hpar : S.IsParallel k (.inl x) (.inl y))
    (hx' : S.mate k (.inl x) = .inl x') :
    ∃ y', S.mate k (.inl y) = .inl y' ∧ y' ∈ S.pts ∧ S.IsSucc y' x' := by
  obtain ⟨hy, hy₁, hxy, -⟩ := id h
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpy := (R.inl_mem_levelPts S.pts k).2 hy
  have hpar' : site (S.mate k (.inl y)) = site (Sum.inl x' : Point n) := hx' ▸ hpar.symm
  obtain ⟨i, hi⟩ := site_eq_inl_iff.1 hpar'
  have hx'mem : x' ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (hx' ▸ S.mate_mem k _ hpx)
  have hy'mem : (x'.1, i) ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (hi ▸ S.mate_mem k _ hpy)
  have hk : R.key (S.mate k (.inl y)) < R.key (S.mate k (.inl x)) :=
    key_mate_lt_key_mate hpx hpy ((R.key_inl_lt_iff hy₁).2 hxy)
      (site_eq_inl_iff.2 ⟨y.2, by rw [← hy₁]⟩) (hS k x hx) hpar
  rw [hi, hx', R.key_inl_lt_iff (x := (x'.1, i)) (y := x') rfl] at hk
  refine ⟨_, hi, hy'mem, hx'mem, rfl, hk, fun z hz hz₁ => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨-, hloop⟩ := h.mate_adjacent hS hx hpar ((R.inl_mem_levelPts S.pts k).2 hz)
    (by rw [hi]; exact (R.key_inl_lt_iff (x := (x'.1, i)) (y := z) hz₁).2 hcon.1)
    (by rw [hx']; exact (R.key_inl_lt_iff (x := z) (y := x') hz₁.symm).2 hcon.2)
  exact hS k z hz hloop

/-- Interior points of a level with chords to different pairs of sites are few. -/
theorem card_le_of_injOn_sites (hS : S.NoGapChord) {k : ZMod n} {T : Finset (Fin n × ℤ)}
    (hT : ∀ x ∈ T, x ∈ S.pts)
    (hinj : Set.InjOn (fun x => (site (Sum.inl x : Point n), site (S.mate k (.inl x))))
      (T : Set (Fin n × ℤ))) : T.card ≤ 8 * n := by
  classical
  have hmem : ∀ x ∈ T, Sum.inl x ∈ R.levelPts S.pts k := fun x hx =>
    (R.inl_mem_levelPts S.pts k).2 (hT x hx)
  have key : ∀ p ∈ R.levelPts S.pts k, ∀ q ∈ R.levelPts S.pts k, site p < site q →
      site q < site (S.mate k p) → site (S.mate k q) ≤ site (S.mate k p) :=
    fun p hp q hq ha hb => R.site_le_site_of_key (S.noncrossing k p hp q hq
      (R.key_lt_key_of_site ha) (R.key_lt_key_of_site hb)).2.le
  let A := T.filter fun x => site (Sum.inl x : Point n) < site (S.mate k (.inl x))
  let B := T.filter fun x => site (S.mate k (.inl x)) < site (Sum.inl x : Point n)
  have hAB : T ⊆ A ∪ B := fun x hx => by
    rcases (hS k x (hT x hx)).lt_or_gt with h | h
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
  have hA : A.card ≤ 2 * (2 * n) := by
    rw [← card_image_of_injOn (f := fun x => (site (Sum.inl x : Point n),
      site (S.mate k (.inl x)))) (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    refine card_le_two_mul_of_noncrossing (fun e he => ?_) fun e he f hf h₁ h₂ => ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 hx).2
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
      exact key _ (hmem x (mem_filter.1 hx).1) _ (hmem y (mem_filter.1 hy).1) h₁ h₂
  have hB : B.card ≤ 2 * (2 * n) := by
    rw [← card_image_of_injOn (f := fun x => (site (S.mate k (.inl x)),
      site (Sum.inl x : Point n))) (s := B) fun x hx y hy h => hinj (mem_filter.1 hx).1
        (mem_filter.1 hy).1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
    refine card_le_two_mul_of_noncrossing (fun e he => ?_) fun e he f hf h₁ h₂ => ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 hx).2
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
      have hx' := hmem x (mem_filter.1 hx).1
      have hy' := hmem y (mem_filter.1 hy).1
      have := key _ (S.mate_mem k _ hx') _ (S.mate_mem k _ hy')
      rw [S.mate_mate k _ hx', S.mate_mate k _ hy'] at this
      exact this h₁ h₂
  have := (card_le_card hAB).trans (card_union_le _ _)
  omega

open Classical in
/-- **At most `8 n` interior points of a level have no parallel successor.** -/
theorem card_no_parallel_succ_le (hS : S.NoGapChord) (k : ZMod n) :
    (S.pts.filter fun x =>
      ¬ ∃ z, S.IsSucc x z ∧ S.IsParallel k (.inl x) (.inl z)).card ≤ 8 * n := by
  refine card_le_of_injOn_sites hS (k := k) (fun x hx => (mem_filter.1 hx).1) fun x hx y hy he => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨i, hi⟩ := site_eq_inl_iff.1 he.1.symm
  have h₁ : y.1 = x.1 := by rw [Sum.inl_injective hi]
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact absurd (exists_parallel_succ hS hx.1 hy.1 h₁ h he.2) hx.2
  · exact Prod.ext h₁.symm h
  · exact absurd (exists_parallel_succ hS hy.1 hx.1 h₁.symm h he.2.symm) hy.2

open Classical in
open Classical in
/-- **At most `8 n²` interior points miss a parallel successor on some level.** -/
theorem card_no_parallel_succ_some_level_le [NeZero n] (hS : S.NoGapChord) :
    (S.pts.filter fun x => ∃ k,
      ¬ ∃ z, S.IsSucc x z ∧ S.IsParallel k (.inl x) (.inl z)).card ≤ 8 * n ^ 2 := by
  calc _ ≤ ((univ : Finset (ZMod n)).biUnion fun k => S.pts.filter fun x =>
          ¬ ∃ z, S.IsSucc x z ∧ S.IsParallel k (.inl x) (.inl z)).card :=
        card_le_card fun x hx => by
          obtain ⟨hx, k, hk⟩ := mem_filter.1 hx
          exact mem_biUnion.2 ⟨k, mem_univ k, mem_filter.2 ⟨hx, hk⟩⟩
    _ ≤ ∑ k : ZMod n, (S.pts.filter fun x =>
          ¬ ∃ z, S.IsSucc x z ∧ S.IsParallel k (.inl x) (.inl z)).card := card_biUnion_le
    _ ≤ ∑ _k : ZMod n, 8 * n := sum_le_sum fun k _ => card_no_parallel_succ_le hS k
    _ = 8 * n ^ 2 := by simp [sq, mul_left_comm]

end Sheet

end LowDimensionalTopology.Matching
