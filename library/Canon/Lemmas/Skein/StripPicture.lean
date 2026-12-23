/-
Links of arcs across a strip of the plane along given paths with given heights.
-/
import Canon.Lemmas.Skein.PlaneCrossing

/-!
# Links along paths across a strip

The two lines `re z = ± 3` are marked.  Finitely many paths which stay in the strip for
`|u| < 3`, end on the lines at `± 3`, and meet one another and themselves transversely, at most
two at a point and at different heights, are the arcs of a link, layered by the heights.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.StripModel

open HomotopicMulticurves CrossingModel

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-- The marked points. -/
def stripMarked : Set ℂ := {z | |z.re| = 3}

/-- Paths across the strip with heights, in general position. -/
structure StripPaths (n : ℕ) where
  /-- The paths. -/
  path : Fin n → ℝ → ℂ
  /-- The heights. -/
  height : Fin n → ℝ → ℝ
  /-- The paths are smooth. -/
  smooth : ∀ i, ContDiff ℝ ∞ (path i)
  /-- They are immersed. -/
  immersed : ∀ i u, deriv (path i) u ≠ 0
  /-- They are in the strip exactly for `|u| < 3`. -/
  strip : ∀ i u, |(path i u).re| < 3 ↔ |u| < 3
  /-- Their ends lie on the lines. -/
  ends : ∀ i u, |u| = 3 → |(path i u).re| = 3
  /-- Two passages through a point are inside, at different heights, and transverse. -/
  meet : ∀ i j t u, |t| ≤ 3 → |u| ≤ 3 → path i t = path j u → (i, t) ≠ (j, u) →
    |t| < 3 ∧ height i t ≠ height j u ∧
      (starRingEnd ℂ (deriv (path i) t) * deriv (path j) u).im ≠ 0
  /-- Of three passages through a point two are one. -/
  two : ∀ i j k t u v, |t| ≤ 3 → |u| ≤ 3 → |v| ≤ 3 → path i t = path j u →
    path j u = path k v → (i, t) = (j, u) ∨ (j, u) = (k, v) ∨ (i, t) = (k, v)

variable {n : ℕ} (P : StripPaths n)

/-- The parameters of the arcs run from `-3` to `3`. -/
theorem abs_param_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |param t| ≤ 3 :=
  abs_le.2 ⟨by simp [param]; linarith [ht.1], by simp [param]; linarith [ht.2]⟩

/-- Inside they are strictly between. -/
theorem abs_param_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |param t| < 3 :=
  abs_lt.2 ⟨by simp [param]; linarith [ht.1], by simp [param]; linarith [ht.2]⟩

namespace StripPaths

/-- The arc along a path. -/
def arc (i : Fin n) : MarkedCurve 𝓘(ℝ, ℂ) ℂ stripMarked :=
  PlaneMarkedCurve.arc stripMarked (fun t => P.path i (param t))
    ((P.smooth i).comp contDiff_param)
    (fun t _ => by
      rw [deriv_comp_param (P.smooth i)]
      exact smul_ne_zero (by norm_num) (P.immersed i _))
    (P.ends i _ (by norm_num [param])) (P.ends i _ (by norm_num [param]))
    (fun t ht h => absurd h ((P.strip i _).2 (abs_param_lt ht)).ne)

/-- The points of an arc. -/
theorem arc_apply (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.arc i).toFun t = P.path i (param t) :=
  PlaneMarkedCurve.comp_projIcc_of_mem (fun t => P.path i (param t)) ht

/-- The vector along which an arc leaves. -/
theorem outward_arc (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.arc i).outward t = (if t = 1 then (-6 : ℝ) else 6) • deriv (P.path i) (param t) :=
  outward_of_path rfl (fun _ => P.arc_apply i) (P.smooth i) ht

/-- Different paths give different arcs. -/
theorem arc_injective : Function.Injective P.arc := by
  intro i j h
  by_contra hne
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ stripMarked => c.toFun (1 / 2)) h
  have h2 := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ stripMarked => c.outward (1 / 2)) h
  simp only [P.arc_apply _ hh] at h1
  simp only [P.outward_arc _ hh] at h2
  rw [if_neg (by norm_num)] at h2
  obtain ⟨-, -, h3⟩ := P.meet i j _ _ (abs_param_le hh) (abs_param_le hh) h1
    fun e => hne (congrArg Prod.fst e)
  rw [smul_right_injective ℂ (by norm_num : (6 : ℝ) ≠ 0) h2] at h3
  simp [mul_comm] at h3

/-- The arcs. -/
def curves : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ stripMarked) :=
  Finset.univ.val.map P.arc

/-- Each arc is one of them. -/
theorem arc_mem (i : Fin n) : P.arc i ∈ P.curves :=
  Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩

/-- None occurs twice. -/
theorem nodup_curves : P.curves.Nodup :=
  Finset.univ.nodup.map P.arc_injective

open Classical in
/-- The path of a member. -/
def index (z : P.curves) : Fin n :=
  have h : ∀ c ∈ P.curves, ∃ i, P.arc i = c := fun _ hc =>
    let ⟨i, _, hi⟩ := Multiset.mem_map.1 hc
    ⟨i, hi⟩
  (h z.1 Multiset.coe_mem).choose

open Classical in
/-- A member is the arc of its path. -/
theorem arc_index (z : P.curves) : P.arc (P.index z) = z.1 :=
  Exists.choose_spec (p := fun i => P.arc i = z.1) _

open Classical in
/-- The strands at a point. -/
theorem mem_strands {p : ℂ} {a : P.curves × ℝ} (ha : a ∈ multicurveStrands P.curves p) :
    a.2 ∈ Icc (0 : ℝ) 1 ∧ P.path (P.index a.1) (param a.2) = p := by
  obtain ⟨h1, h2⟩ := ha
  rw [← P.arc_index a.1] at h1 h2
  have h1' : a.2 ∈ Icc (0 : ℝ) 1 := h1
  exact ⟨h1', (P.arc_apply _ h1').symm.trans h2⟩

open Classical in
/-- A strand is known by its path and parameter. -/
theorem ext_of_index {a b : P.curves × ℝ}
    (h : (P.index a.1, param a.2) = (P.index b.1, param b.2)) : a = b := by
  have h1 : a.1.1 = b.1.1 := by
    rw [← P.arc_index a.1, ← P.arc_index b.1]
    exact congrArg P.arc (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  simp [param] at h2
  exact Prod.ext (PlaneMarkedCurve.coe_injective_of_nodup P.nodup_curves h1) h2

open Classical in
/-- Two strands at a point. -/
theorem meet_strands {p : ℂ} {a b : P.curves × ℝ} (ha : a ∈ multicurveStrands P.curves p)
    (hb : b ∈ multicurveStrands P.curves p) (hab : a ≠ b) :
    |param a.2| < 3 ∧ p ∉ stripMarked ∧
      P.height (P.index a.1) (param a.2) ≠ P.height (P.index b.1) (param b.2) ∧
      Submodule.span ℝ {a.1.1.outward a.2} ≠ Submodule.span ℝ {b.1.1.outward b.2} := by
  obtain ⟨hta, hpa⟩ := P.mem_strands ha
  obtain ⟨htb, hpb⟩ := P.mem_strands hb
  obtain ⟨h1, h2, h3⟩ := P.meet _ _ _ _ (abs_param_le hta) (abs_param_le htb)
    (hpa.trans hpb.symm) fun e => hab (P.ext_of_index e)
  refine ⟨h1, fun hm => absurd (show |p.re| = 3 from hm) (hpa ▸ (P.strip _ _).2 h1).ne, h2,
    fun h => h3 ?_⟩
  rw [← P.arc_index a.1, ← P.arc_index b.1, P.outward_arc _ hta, P.outward_arc _ htb,
    Submodule.span_singleton_smul_eq (by split_ifs <;> simp),
    Submodule.span_singleton_smul_eq (by split_ifs <;> simp)] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (h ▸ Submodule.mem_span_singleton_self (deriv (P.path (P.index a.1)) (param a.2)))
  rw [← hc]
  simp
  ring

open Classical in
/-- The arcs form a transverse multicurve. -/
theorem transverse : IsTransverseMulticurve P.curves := by
  intro p
  refine ⟨fun a ha b hb hab => ?_, fun _ => ?_⟩
  · obtain ⟨-, hp, -, hs⟩ := P.meet_strands ha hb hab
    exact ⟨fun h => absurd h hp, fun _ => hs⟩
  · by_contra hlt
    obtain ⟨T, hTs, hT⟩ := exists_subset_encard_eq (k := 3)
      (show (3 : ℕ∞) ≤ (multicurveStrands P.curves p).encard from
        Order.add_one_le_of_lt (not_le.1 hlt))
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.1 hT
    have ha := hTs (mem_insert a _)
    have hb := hTs (mem_insert_of_mem a (mem_insert b _))
    have hc := hTs (mem_insert_of_mem a (mem_insert_of_mem b (mem_singleton c)))
    obtain ⟨hta, hpa⟩ := P.mem_strands ha
    obtain ⟨htb, hpb⟩ := P.mem_strands hb
    obtain ⟨htc, hpc⟩ := P.mem_strands hc
    rcases P.two _ _ _ _ _ _ (abs_param_le hta) (abs_param_le htb) (abs_param_le htc)
      (hpa.trans hpb.symm) (hpb.trans hpc.symm) with e | e | e
    exacts [hab (P.ext_of_index e), hbc (P.ext_of_index e), hac (P.ext_of_index e)]

open Classical in
/-- The link: of two strands at a point the one of greater height is above. -/
def link : MulticurveLink 𝓘(ℝ, ℂ) stripMarked where
  curves := P.curves
  transverse := P.transverse
  Over a b := (∃ p, a ∈ multicurveStrands P.curves p ∧ b ∈ multicurveStrands P.curves p) ∧
    P.height (P.index b.1) (param b.2) ≤ P.height (P.index a.1) (param a.2)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := (le_total (P.height (P.index b.1) (param b.2))
    (P.height (P.index a.1) (param a.2))).imp
      (fun h => ⟨⟨p, ha, hb⟩, h⟩) fun h => ⟨⟨p, hb, ha⟩, h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h₂.trans h₁⟩
  over_antisymm p _ a ha b hb h h' := by
    by_contra hab
    exact (P.meet_strands ha hb hab).2.2.1 (le_antisymm h'.2 h.2)

end StripPaths

end

end Skein.StripModel
