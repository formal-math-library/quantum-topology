/-
Top pairs of ends and their resolutions.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Models
import Canon.Lemmas.Skein.RogerYang.Quantum.Parity
import Canon.Lemmas.Skein.RogerYang.Quantum.TopPair

/-!
# Resolving the highest pair of ends

A link whose class has a standard highest pair at `v` is replaced by the combination of the two
resolutions of that pair; this lowers the number of arcs by one.

## Main definitions

* `Skein.RogerYang.Quantum.IsBallTriple`: a puncture triple with its ball.
* `Skein.RogerYang.Quantum.IsTopResolution`: the resolutions of a standard highest pair of an
  isotopic link.
* `Skein.RogerYang.Quantum.classArcs`, `stepRelators`: the degree of a class, and the relations
  of the induction, the classes with odd parities among them.
* `Skein.RogerYang.Quantum.IsResolutionChoice`: the combinations replacing the classes.

## Main results

* `Skein.RogerYang.Quantum.exists_isTopResolution`: they exist where two ends meet.
* `Skein.RogerYang.Quantum.exists_isResolutionChoice`: so the combinations exist.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]

/-- A puncture triple in the given ball. -/
def IsBallTriple (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (Lp Ll Lr : Link V) : Prop :=
  IsPunctureBall o V v φ ∧
    Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) ∧
    Ll.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall) ∧
    Lr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall) ∧
    Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
    Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall

/-- `Ll`, `Lr` are the resolutions of a standard highest pair at `v` of a link isotopic to `L`. -/
def IsTopResolution (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar) (L Ll Lr : Link V) : Prop :=
  ∃ φ L', LinkClass.mk L' = LinkClass.mk L ∧ IsBallTriple o v φ L' Ll Lr ∧ IsTop v φ L'

/-- A top resolution is one of every isotopic link. -/
theorem IsTopResolution.congr {v : Sbar} {L L' Ll Lr : Link V}
    (h : IsTopResolution o v L Ll Lr) (e : LinkClass.mk L = LinkClass.mk L') :
    IsTopResolution o v L' Ll Lr := by
  obtain ⟨φ, L₀, h₀, hT⟩ := h
  exact ⟨φ, L₀, h₀.trans e, hT⟩

/-- The resolutions have an arc less. -/
theorem IsTopResolution.hasArcsBelow {v : Sbar} {L Ll Lr : Link V} {N : ℕ}
    (h : IsTopResolution o v L Ll Lr) (hN : HasArcsBelow (N + 1) L) :
    HasArcsBelow N Ll ∧ HasArcsBelow N Lr := by
  obtain ⟨φ, L₀, h₀, hT, -⟩ := h
  have hc := arcCount_eq_of_mk_eq h₀
  obtain ⟨hl, hr, -⟩ := resolution_counts_of_isPunctureTriple ⟨φ, hT⟩
  rw [hasArcsBelow_iff] at hN ⊢
  rw [hasArcsBelow_iff]
  omega

/-- **Top resolutions exist** at a puncture with two ends. -/
theorem exists_isTopResolution (hV : V.Finite) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a) {L : Link V}
    (hL : L.1 = bandSystemSet c a) {v : Sbar} (hv : v ∈ V) {q q' : Fin m × Bool} (hne : q ≠ q')
    (hq : endPoint (a q.1) q.2 = v) (hq' : endPoint (a q'.1) q'.2 = v) :
    ∃ Ll Lr, IsTopResolution o v L Ll Lr := by
  obtain ⟨Ξ, L', Ll, Lr, φ, hΞ, -, hL', hball, -, htop, ⟨e1, e2, e3, e4, e5⟩, -⟩ :=
    exists_topTriple o hV hv hP hL hne hq hq' isCompact_empty fun _ => Set.notMem_empty _
  obtain ⟨L'', hL'', hmk, -⟩ := hΞ.exists_link L
  obtain rfl : L'' = L' := Subtype.ext (hL''.trans hL'.symm)
  exact ⟨Ll, Lr, φ, L'', hmk.symm, ⟨hball, e1, e2, e3, e4, e5⟩, htop⟩

/-- Two ends at a puncture are two connected parts over it. -/
theorem exists_ends_of_one_lt_endsIn {L : Link V} {v : Sbar} (hv : v ∈ V)
    (h : 1 < endsIn L {v}) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
      (q q' : Fin m × Bool), IsLinkParam V c a ∧ L.1 = bandSystemSet c a ∧ q ≠ q' ∧
        endPoint (a q.1) q.2 = v ∧ endPoint (a q'.1) q'.2 = v := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  rw [endsIn_eq hP hL (singleton_subset_iff.2 hv)] at h
  obtain ⟨k, k', hne⟩ := (Finite.one_lt_card_iff_nontrivial.1 h).exists_pair_ne
  exact ⟨n, m, c, a, k.1, k'.1, hP, hL, fun e => hne (Subtype.ext e), k.2, k'.2⟩

/-- The number of arcs of a class. -/
def classArcs : LinkClass V → ℕ :=
  Quot.lift arcCount fun _ _ h => arcCount_eq_of_mk_eq (Quot.sound h)

@[simp]
theorem classArcs_mk (L : Link V) : classArcs (LinkClass.mk L) = arcCount L :=
  rfl

/-- The four relations and the classes with an odd parity, for links with fewer than `N` arcs. -/
def stepRelators (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) (N : ℕ) : Set (LinkClass V →₀ R) :=
  relatorsBelow o R s u N ∪
    {x | ∃ L : Link V, parity L ≠ 0 ∧ HasArcsBelow N L ∧ x = Finsupp.single (LinkClass.mk L) 1}

/-- The classes with an odd parity are replaced by `0`, and each other one with arcs by the
combination of the resolutions of one of its top pairs, divided by the variable of the
puncture. -/
def IsResolutionChoice (o : Manifold.Orientation (𝓡 2) Sbar) (s : Rˣ) (u : V → Rˣ)
    (r : LinkClass V → LinkClass V →₀ R) : Prop :=
  (∀ L : Link V, parity L ≠ 0 → r (LinkClass.mk L) = 0) ∧
    ∀ L : Link V, parity L = 0 → arcCount L ≠ 0 → ∃ (v : V) (Ll Lr : Link V),
      IsTopResolution o v.1 L Ll Lr ∧
        r (LinkClass.mk L) = (((u v)⁻¹ : Rˣ) : R) • resolution s Ll Lr

open scoped _root_.Classical in
/-- **Resolution choices exist.** -/
theorem exists_isResolutionChoice (hV : V.Finite) (o : Manifold.Orientation (𝓡 2) Sbar) (s : Rˣ)
    (u : V → Rˣ) : ∃ r : LinkClass V → LinkClass V →₀ R, IsResolutionChoice o s u r := by
  have h : ∀ q : LinkClass V, ∃ x : LinkClass V →₀ R, ∀ L : Link V, LinkClass.mk L = q →
      (parity L ≠ 0 → x = 0) ∧ (parity L = 0 → arcCount L ≠ 0 → ∃ (v : V) (Ll Lr : Link V),
        IsTopResolution o v.1 L Ll Lr ∧ x = (((u v)⁻¹ : Rˣ) : R) • resolution s Ll Lr) := by
    intro q
    obtain ⟨L₀, rfl⟩ := Quot.exists_rep q
    by_cases h0 : parity L₀ = 0 ∧ arcCount L₀ ≠ 0
    · obtain ⟨n, m, c, a, hP, hL⟩ := L₀.2
      obtain ⟨k, k', hne, he⟩ := exists_two_ends hP hL
        (Nat.pos_of_ne_zero (arcCount_eq hP hL ▸ h0.2)) h0.1
      obtain ⟨Ll, Lr, hT⟩ := exists_isTopResolution (o := o) hV hP hL
        (fst_end hP k (s := 0) ⟨by norm_num, zero_le_one⟩).2 hne rfl he.symm
      exact ⟨_, fun L hL' => ⟨fun h => absurd ((parity_eq_of_mk_eq hV hL').trans h0.1) h,
        fun _ _ => ⟨⟨_, (fst_end hP k (s := 0) ⟨by norm_num, zero_le_one⟩).2⟩, Ll, Lr,
          hT.congr hL'.symm, rfl⟩⟩⟩
    · exact ⟨0, fun L hL' => ⟨fun _ => rfl, fun hp ha => absurd
        ⟨(parity_eq_of_mk_eq hV hL').symm.trans hp, arcCount_eq_of_mk_eq hL' ▸ ha⟩ h0⟩⟩
  choose r hr using h
  exact ⟨r, fun L hp => (hr _ L rfl).1 hp, fun L hp ha => (hr _ L rfl).2 hp ha⟩

end Skein.RogerYang.Quantum
