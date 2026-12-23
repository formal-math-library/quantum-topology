/-
Paths read through a level of a real function.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Paths through a level

Let a level of a continuous function have a neighbourhood which deforms into it without changing
the sides, and let the paths of either side with both ends in the level deform into the level with
fixed ends.  Cutting a path finely and tethering the cuts to the level, every path is a path of
the side of its start, a path in the level and a path of the side of its end.  So the level is
path connected and the paths from below to above are composites at any of its points.

## Main results

* `Path.isPathConnected_level`: the level is path connected;
* `Path.exists_homotopic_trans_through`: the composites.
-/

open Set Function unitInterval Topology

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- The two ways round the image of a square are homotopic. -/
theorem homotopic_of_square (g : C(ℝ × ℝ, X)) {x z x' z' : X} (γ : Path x z) (c : Path x x')
    (m : Path x' z') (d : Path z z') (hγ : ∀ t : I, g (0, t) = γ t)
    (hc : ∀ t : I, g (t, 0) = c t) (hm : ∀ t : I, g (1, t) = m t)
    (hd : ∀ t : I, g (t, 1) = d t) : γ.Homotopic ((c.trans m).trans d.symm) := by
  obtain rfl : g (0, 0) = x := by simpa using hγ 0
  obtain rfl : g (0, 1) = z := by simpa using hγ 1
  obtain rfl : g (1, 0) = x' := by simpa using hc 1
  obtain rfl : g (1, 1) = z' := by simpa using hd 1
  let qγ : Path ((0 : ℝ), (0 : ℝ)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, by simp, by simp⟩
  let qc : Path ((0 : ℝ), (0 : ℝ)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, by simp, by simp⟩
  let qm : Path ((1 : ℝ), (0 : ℝ)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, by simp, by simp⟩
  let qd : Path ((0 : ℝ), (1 : ℝ)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, by simp, by simp⟩
  have e1 : γ = qγ.map g.continuous := Path.ext (funext fun t => (hγ t).symm)
  have e2 : c = qc.map g.continuous := Path.ext (funext fun t => (hc t).symm)
  have e3 : m = qm.map g.continuous := Path.ext (funext fun t => (hm t).symm)
  have e4 : d = qd.map g.continuous := Path.ext (funext fun t => (hd t).symm)
  rw [e1, e2, e3, e4, Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map g

variable {f : X → ℝ} {v : ℝ} {x y z : X}

/-- The path stays on the side of the level on which it starts, the level counting as below. -/
private def InSide (f : X → ℝ) (v : ℝ) (p : Path x y) : Prop :=
  (f x ≤ v → ∀ t, f (p t) ≤ v) ∧ (v < f x → ∀ t, v ≤ f (p t))

/-- The path is, up to homotopy, a tether from its start, a path in the level and a tether from
its end backwards. -/
private def IsRead (f : X → ℝ) (v : ℝ) (γ : Path x z) : Prop :=
  ∃ (x' z' : X) (c : Path x x') (m : Path x' z') (d : Path z z'),
    InSide f v c ∧ InSide f v d ∧ (∀ t, f (m t) = v) ∧ γ.Homotopic ((c.trans m).trans d.symm)

private theorem IsRead.congr {γ γ' : Path x z} (h : IsRead f v γ) (e : γ'.Homotopic γ) :
    IsRead f v γ' :=
  let ⟨x', z', c, m, d, hc, hd, hm, hh⟩ := h
  ⟨x', z', c, m, d, hc, hd, hm, e.trans hh⟩

private theorem of_cast {γ : Path x z} {x₁ z₁ : X} (hx : x₁ = x) (hz : z₁ = z)
    (h : IsRead f v (γ.cast hx hz)) : IsRead f v γ := by
  subst hx hz
  exact h

/-- From every point a path of its side leads to the level. -/
private theorem exists_tether [PathConnectedSpace X] (hf : Continuous f) (hy : f y = v) (x : X) :
    ∃ (x' : X) (c : Path x x'), f x' = v ∧ InSide f v c := by
  set γ := PathConnectedSpace.somePath x y
  have hS : IsClosed {t : I | f (γ t) = v} := isClosed_eq (hf.comp γ.continuous) continuous_const
  obtain ⟨T, hT, hmin⟩ := hS.isCompact.exists_isLeast ⟨1, by simp [hy]⟩
  have hc : ContinuousOn (fun t => f (γ t)) univ := (hf.comp γ.continuous).continuousOn
  refine ⟨γ T, (γ.subpath 0 T).cast γ.source.symm rfl, hT, fun hx t => ?_, fun hx t => ?_⟩ <;>
  · obtain ⟨s, hs, hst⟩ : (γ.subpath 0 T) t ∈ γ '' Icc 0 T := by
      rw [← range_subpath_of_le γ 0 T T.2.1]
      exact mem_range_self t
    rw [Path.cast_coe, ← hst]
    by_contra hne
    rw [not_le] at hne
    obtain ⟨r, hr, hrv⟩ : v ∈ (fun t => f (γ t)) '' Icc 0 s := by
      first
      | exact isPreconnected_Icc.intermediate_value ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
          (hc.mono (subset_univ _)) ⟨by simpa using hx, hne.le⟩
      | exact isPreconnected_Icc.intermediate_value ⟨hs.1, le_rfl⟩ ⟨le_rfl, hs.1⟩
          (hc.mono (subset_univ _)) ⟨hne.le, by simpa using hx.le⟩
    obtain rfl : r = s := le_antisymm hr.2 (hs.2.trans (hmin hrv))
    exact hne.ne (by first | exact hrv | exact hrv.symm)

/-- A path inside one of the open sides is read. -/
private theorem isRead_of_side [PathConnectedSpace X] (hf : Continuous f) (hy : f y = v)
    (γ : Path x z) (h : (∀ t, f (γ t) < v) ∨ ∀ t, v < f (γ t)) : IsRead f v γ := by
  obtain ⟨x', c, hx', hc⟩ := exists_tether hf hy x
  refine ⟨x', x', c, Path.refl x', γ.symm.trans c, hc, ?_, fun t => hx', ?_⟩
  · have hmem : ∀ t, (γ.symm.trans c) t ∈ range γ ∪ range c := fun t => by
      rw [← Path.symm_range γ, ← Path.trans_range]
      exact mem_range_self t
    refine ⟨fun hz t => ?_, fun hz t => ?_⟩ <;> rcases hmem t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · rcases h with h | h
      · exact (h s).le
      · exact absurd hz (not_le.2 (γ.target ▸ h 1))
    · rcases h with h | h
      · exact hc.1 (γ.source ▸ h 0).le s
      · exact absurd hz (not_le.2 (γ.target ▸ h 1))
    · rcases h with h | h
      · exact absurd (γ.target ▸ h 1) hz.not_gt
      · exact (h s).le
    · rcases h with h | h
      · exact absurd (γ.target ▸ h 1) hz.not_gt
      · exact hc.2 (γ.source ▸ h 0) s
  · rw [Path.trans_symm, Path.symm_symm]
    refine Path.Homotopic.Quotient.exact ?_
    simp [← Path.Homotopic.Quotient.trans_assoc]

/-- A path inside the neighbourhood which deforms into the level is read. -/
private theorem isRead_of_band {O : Set X} {h : ℝ × X → X}
    (hc : ContinuousOn h (Icc 0 1 ×ˢ O)) (h0 : ∀ p ∈ O, h (0, p) = p)
    (h1 : ∀ p ∈ O, f (h (1, p)) = v)
    (hle : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, f p ≤ v → f (h (s, p)) ≤ v)
    (hge : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, v < f p → v ≤ f (h (s, p)))
    (γ : Path x z) (hγ : ∀ t, γ t ∈ O) : IsRead f v γ := by
  let g : C(ℝ × ℝ, X) := ⟨fun p => h (projIcc 0 1 zero_le_one p.1, γ.extend p.2),
    hc.comp_continuous (by fun_prop) fun p => ⟨Subtype.coe_prop _, hγ _⟩⟩
  have hg : ∀ (s t : I), g (s, t) = h (s, γ t) := fun s t => by
    simp [g, projIcc_val]
  have hγO : ∀ t, γ t ∈ O := hγ
  have e : ∀ t, g ((0 : ℝ), (t : I)) = γ t := fun t => by
    simpa [h0 _ (hγ t)] using hg 0 t
  let c : Path x (g (1, 0)) := ⟨⟨fun t => g (t, 0), by fun_prop⟩, by simpa using e 0, by simp⟩
  let m : Path (g (1, 0)) (g (1, 1)) := ⟨⟨fun t => g (1, t), by fun_prop⟩, by simp, by simp⟩
  let d : Path z (g (1, 1)) := ⟨⟨fun t => g (t, 1), by fun_prop⟩, by simpa using e 1, by simp⟩
  have hx : x ∈ O := by simpa using hγ 0
  have hz : z ∈ O := by simpa using hγ 1
  have hcv : ∀ t : I, c t = h (t, x) := fun t => (by simpa using hg t 0 : g ((t : ℝ), 0) = _)
  have hdv : ∀ t : I, d t = h (t, z) := fun t => (by simpa using hg t 1 : g ((t : ℝ), 1) = _)
  refine ⟨_, _, c, m, d, ⟨fun hh t => hcv t ▸ hle x hx t t.2 hh,
    fun hh t => hcv t ▸ hge x hx t t.2 hh⟩, ⟨fun hh t => hdv t ▸ hle z hz t t.2 hh,
    fun hh t => hdv t ▸ hge z hz t t.2 hh⟩, fun t => ?_,
    homotopic_of_square g γ c m d e (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
  have : g (1, (t : ℝ)) = h (1, γ t) := by simpa using hg 1 t
  exact this ▸ h1 _ (hγ t)

section Level

variable (hf : Continuous f)
  (hA : ∀ ⦃a b : X⦄ (p : Path a b), f a = v → f b = v → (∀ t, f (p t) ≤ v) →
    ∃ q : Path a b, (∀ t, f (q t) = v) ∧ p.Homotopic q)
  (hB : ∀ ⦃a b : X⦄ (p : Path a b), f a = v → f b = v → (∀ t, v ≤ f (p t)) →
    ∃ q : Path a b, (∀ t, f (q t) = v) ∧ p.Homotopic q)

include hA hB in
/-- A composite of read paths is read. -/
private theorem IsRead.trans {γ : Path x y} {γ' : Path y z} (h : IsRead f v γ)
    (h' : IsRead f v γ') : IsRead f v (γ.trans γ') := by
  obtain ⟨x', w, c, m, d, hc, hd, hm, hh⟩ := h
  obtain ⟨w', z', c', m', d', hc', hd', hm', hh'⟩ := h'
  have hw : f w = v := by simpa using hm 1
  have hw' : f w' = v := by simpa using hm' 0
  obtain ⟨k, hk, hkh⟩ : ∃ k : Path w w', (∀ t, f (k t) = v) ∧ (d.symm.trans c').Homotopic k := by
    have hmem : ∀ t, (d.symm.trans c') t ∈ range d ∪ range c' := fun t => by
      rw [← Path.symm_range d, ← Path.trans_range]
      exact mem_range_self t
    by_cases hy : f y ≤ v
    · exact hA _ hw hw' fun t => by
        rcases hmem t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
        exacts [hd.1 hy s, hc'.1 hy s]
    · exact hB _ hw hw' fun t => by
        rcases hmem t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
        exacts [hd.2 (not_le.1 hy) s, hc'.2 (not_le.1 hy) s]
  refine ⟨x', z', c, (m.trans k).trans m', d', hc, hd', fun t => ?_, ?_⟩
  · have : ((m.trans k).trans m') t ∈ range m ∪ range k ∪ range m' := by
      rw [← Path.trans_range, ← Path.trans_range]
      exact mem_range_self t
    rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
    exacts [hm s, hk s, hm' s]
  · refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hh,
      Path.Homotopic.Quotient.eq.2 hh']
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.eq.2 hkh, Path.Homotopic.Quotient.trans_assoc]

variable [PathConnectedSpace X] {O : Set X} (hO : IsOpen O) (hvO : ∀ p, f p = v → p ∈ O)
  {h : ℝ × X → X} (hc : ContinuousOn h (Icc 0 1 ×ˢ O)) (h0 : ∀ p ∈ O, h (0, p) = p)
  (h1 : ∀ p ∈ O, f (h (1, p)) = v)
  (hle : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, f p ≤ v → f (h (s, p)) ≤ v)
  (hge : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, v < f p → v ≤ f (h (s, p)))
  (hy : f y = v)

include hf hA hB hO hvO hc h0 h1 hle hge hy in
/-- Every path is read. -/
private theorem isRead (γ : Path x z) : IsRead f v γ := by
  have hcont : Continuous fun t => f (γ t) := hf.comp γ.continuous
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := ![{t : I | f (γ t) < v}, {t | v < f (γ t)}, γ ⁻¹' O])
      (fun i => by
        fin_cases i
        exacts [isOpen_lt hcont continuous_const, isOpen_lt continuous_const hcont,
          hO.preimage γ.continuous])
      (fun s _ => by
        rcases lt_trichotomy (f (γ s)) v with hs | hs | hs
        exacts [mem_iUnion.2 ⟨0, hs⟩, mem_iUnion.2 ⟨2, hvO _ hs⟩, mem_iUnion.2 ⟨1, hs⟩])
  have key : ∀ k, IsRead f v (γ.subpath 0 (t k)) := fun k => by
    induction k with
    | zero =>
      rw [ht0, subpath_self]
      obtain ⟨x', c, hx', hcs⟩ := exists_tether hf hy (γ 0)
      exact ⟨x', x', c, Path.refl x', c, hcs, hcs, fun _ => hx',
        Path.Homotopic.Quotient.exact (by simp)⟩
    | succ k ih =>
      refine (IsRead.trans hA hB ih ?_).congr
        ⟨(Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm⟩
      obtain ⟨i, hi⟩ := hcov k
      have hin : ∀ s, (γ.subpath (t k) (t (k + 1))) s ∈ γ '' Icc (t k) (t (k + 1)) := fun s => by
        rw [← range_subpath_of_le γ _ _ (htm k.le_succ)]
        exact mem_range_self s
      fin_cases i
      · exact isRead_of_side hf hy _ (.inl fun s => by
          obtain ⟨r, hr, e⟩ := hin s
          exact e ▸ hi hr)
      · exact isRead_of_side hf hy _ (.inr fun s => by
          obtain ⟨r, hr, e⟩ := hin s
          exact e ▸ hi hr)
      · exact isRead_of_band hc h0 h1 hle hge _ fun s => by
          obtain ⟨r, hr, e⟩ := hin s
          exact e ▸ hi hr
  have := key n
  rw [hn n le_rfl, subpath_zero_one] at this
  exact of_cast γ.source γ.target this

include hf hA hB hO hvO hc h0 h1 hle hge hy in
/-- **The level is path connected.** -/
theorem isPathConnected_level : IsPathConnected {p | f p = v} := by
  refine ⟨y, hy, fun {p} hp => ?_⟩
  obtain ⟨y', p', c, m, d, hcs, hds, hm, -⟩ :=
    isRead hf hA hB hO hvO hc h0 h1 hle hge hy (PathConnectedSpace.somePath y p)
  have hy' : f y' = v := by simpa using hm 0
  have hp' : f p' = v := by simpa using hm 1
  obtain ⟨c', hc', -⟩ := hA c hy hy' (hcs.1 hy.le)
  obtain ⟨d', hd', -⟩ := hA d hp hp' (hds.1 (le_of_eq hp))
  refine ⟨(c'.trans m).trans d'.symm, fun t => ?_⟩
  have : ((c'.trans m).trans d'.symm) t ∈ range c' ∪ range m ∪ range d' := by
    rw [← Path.symm_range d', ← Path.trans_range, ← Path.trans_range]
    exact mem_range_self t
  rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
  exacts [hc' s, hm s, hd' s]

include hf hA hB hO hvO hc h0 h1 hle hge hy in
/-- **Paths through a point of the level.**  A path from below the level to above it is a path
below, to the given point of the level, and a path above. -/
theorem exists_homotopic_trans_through (γ : Path x z) (hx : f x ≤ v) (hz : v < f z) :
    ∃ (a : Path x y) (b : Path y z),
      (∀ t, f (a t) ≤ v) ∧ (∀ t, v ≤ f (b t)) ∧ (a.trans b).Homotopic γ := by
  obtain ⟨x', z', c, m, d, hcs, hds, hm, hh⟩ := isRead hf hA hB hO hvO hc h0 h1 hle hge hy γ
  have hz' : f z' = v := by simpa using hm 1
  obtain ⟨p, hp⟩ := (isPathConnected_level hf hA hB hO hvO hc h0 h1 hle hge hy).joinedIn z' hz' y hy
  refine ⟨(c.trans m).trans p, p.symm.trans d.symm, fun t => ?_, fun t => ?_, ?_⟩
  · have : ((c.trans m).trans p) t ∈ range c ∪ range m ∪ range p := by
      rw [← Path.trans_range, ← Path.trans_range]
      exact mem_range_self t
    rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
    exacts [hcs.1 hx s, (hm s).le, le_of_eq (hp s)]
  · have : (p.symm.trans d.symm) t ∈ range p ∪ range d := by
      rw [← Path.symm_range p, ← Path.symm_range d, ← Path.trans_range]
      exact mem_range_self t
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    exacts [(hp s).ge, hds.2 hz s]
  · refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.eq.2 hh]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    simp [← Path.Homotopic.Quotient.trans_assoc]

end Level

end Path
