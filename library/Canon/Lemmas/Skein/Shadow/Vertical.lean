/-
Crossingless diagrams of the thickened torus are vertical links over links of the torus.
-/
import Canon.Lemmas.Skein.CoverGerm
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.RibbonGridLink
import Canon.Lemmas.Skein.Shadow.Basic

/-!
# Diagrams without crossings are vertical links

Let `b` be a diagram upstairs (`Skein.Shadow.IsDiagram`): a family of bands of `ℝ³` modulo the
lattice `ℤ² × 0`, nowhere vertical along its cores, whose cores project regularly.  If the shadow
of the cores has no double point, the cores have *simple shadows*: modulo `ℤ²` their shadows are
disjoint simple closed curves.  Then three isotopies join the framed link of `b` to a vertical
link over a link of the torus: the flat band is turned upright about its core; the heights of the
core are flattened to `0`; and the flattened upright band lies over the link of the torus under
the cores.

## Main definitions and results

* `Skein.Shadow.IsSimpleCores c`: the curves `c i` are closed modulo the lattice and their
  shadows are immersed, embedded and pairwise disjoint modulo `ℤ²`.
* `Skein.Shadow.uprightBand u c`: the upright band over the curve `c`, heights scaled by `u`.
* `Skein.Shadow.IsSimpleCores.isBandFamilyMod_uprightBand`: the upright bands over curves with
  simple shadows form a family of bands modulo the lattice.
* `Skein.Shadow.IsSimpleCores.bandIsotopic_uprightBand`: flattening the heights is an isotopy.
* `Skein.Shadow.IsDiagram.isotopic_uprightBand`: a diagram is isotopic to the upright band over
  its cores.
* `Skein.Shadow.shadowLink`: the link of the torus under curves with simple shadows.
* `Skein.Shadow.exists_link_mk_eq_curveClass`: the class of a diagram of the thickened torus
  without crossings is the class of a link of the torus.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace Shadow

variable {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Curves with simple shadows -/

/-- The curves `c i` of `ℝ³` are closed modulo the lattice `ℤ² × 0` and their shadows form a
system of disjoint simple closed curves of the torus: each `c i` is smooth, `c i (s + 1)` and
`c i s` differ by an element of the lattice, the shadow of the velocity vanishes nowhere, and two
points of the curves lie over the same point of the torus only if they lie on the same curve at
parameters differing by an integer. -/
structure IsSimpleCores {n : ℕ} (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  /-- The curves are closed modulo the lattice. -/
  closed : ∀ i s, c i (s + 1) - c i s ∈ gridLattice
  /-- The shadows of the curves are immersed. -/
  immersed : ∀ i s, shadow (deriv (c i) s) ≠ 0
  /-- The shadows of the curves are embedded and pairwise disjoint modulo `ℤ²`. -/
  simple : ∀ i j s s', SameShadow (c i s) (c j s') → i = j ∧ ∃ k : ℤ, s' = s + k

/-- A closed curve modulo the lattice moves by an element of the lattice when its parameter
moves by an integer. -/
theorem IsSimpleCores.sub_mem (hc : IsSimpleCores c) (i : Fin n) (s : ℝ) (k : ℤ) :
    c i (s + k) - c i s ∈ gridLattice := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h := hc.closed i (s + m)
    have e : c i (s + ((m : ℤ) + 1 : ℤ)) - c i s =
        (c i (s + m + 1) - c i (s + m)) + (c i (s + m) - c i s) := by
      push_cast
      rw [add_assoc]
      abel
    rw [e]
    exact gridLattice.add_mem h ih
  | pred m ih =>
    have h := hc.closed i (s + (-(m : ℤ) - 1 : ℤ))
    have e : c i (s + (-(m : ℤ) - 1 : ℤ)) - c i s =
        (c i (s + (-(m : ℤ) : ℤ)) - c i s) -
          (c i (s + (-(m : ℤ) - 1 : ℤ) + 1) - c i (s + (-(m : ℤ) - 1 : ℤ))) := by
      have e' : s + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(m : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [e']
      abel
    rw [e]
    exact gridLattice.sub_mem ih h

/-- The cores of a diagram whose shadow has no double point have simple shadows. -/
theorem IsDiagram.isSimpleCores {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsDiagram b) (h0 : (crossingSet fun i s => b i (s, 0)) = ∅) :
    IsSimpleCores fun i s => b i (s, 0) := by
  refine ⟨fun i => (hb.isBandFamilyMod.1 i).comp (contDiff_id.prodMk contDiff_const),
    fun i s => hb.isBandFamilyMod.2.1 i s 0, hb.regular.immersed, fun i j s s' h => ?_⟩
  have hz : b i (s, 0) 2 = b j (s', 0) 2 := by
    by_contra hne
    have hmem : (Int.fract (b i (s, 0) 0), Int.fract (b i (s, 0) 1)) ∈
        crossingSet fun i s => b i (s, 0) :=
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        i, j, s, s', ⟨⌊b i (s, 0) 0⌋, Int.self_sub_fract _⟩,
        ⟨⌊b i (s, 0) 1⌋, Int.self_sub_fract _⟩, h, hne⟩
    rw [h0] at hmem
    exact hmem
  obtain ⟨hij, -, hk⟩ := hb.isBandFamilyMod.2.2.2 i j s 0 s' 0 (by simp) (by simp)
    (sub_mem_gridLattice_iff.2 ⟨h, hz⟩)
  exact ⟨hij, hk⟩

/-! ### The period vector of a band -/

/-- A continuous real function all of whose values are integers is constant. -/
theorem eq_of_continuous_of_forall_int {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ t, ∃ a : ℤ, g t = a) (t t' : ℝ) : g t = g t' := by
  by_contra hne
  obtain ⟨a, ha⟩ := hint t
  obtain ⟨a', ha'⟩ := hint t'
  have hne' : a ≠ a' := fun h => hne (by rw [ha, ha', h])
  have hmem : min (a : ℝ) a' + 1 / 2 ∈ uIcc (g t) (g t') := by
    rw [ha, ha', mem_uIcc]
    rcases lt_or_gt_of_ne hne' with h | h
    · left
      have h1 : (a : ℝ) + 1 ≤ a' := by exact_mod_cast h
      rw [min_eq_left (by linarith)]
      constructor <;> linarith
    · right
      have h1 : (a' : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [min_eq_right (by linarith)]
      constructor <;> linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg.continuousOn hmem
  obtain ⟨m, hm⟩ := hint x
  rw [hm] at hx
  rcases min_choice (a : ℝ) a' with h | h
  · rw [h] at hx
    have h2 : (2 * m : ℤ) = 2 * a + 1 := by
      have h3 : (2 * (m : ℝ)) = 2 * a + 1 := by linarith
      exact_mod_cast h3
    omega
  · rw [h] at hx
    have h2 : (2 * m : ℤ) = 2 * a' + 1 := by
      have h3 : (2 * (m : ℝ)) = 2 * a' + 1 := by linarith
      exact_mod_cast h3
    omega

/-- The period vector of a band modulo the lattice `ℤ² × 0` does not depend on the transverse
parameter. -/
theorem sub_eq_of_isBandFamilyMod {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) (i : Fin n) (s t : ℝ) :
    b i (s + 1, t) - b i (s, t) = b i (s + 1, 0) - b i (s, 0) := by
  have hcont : ∀ k : Fin 3, Continuous fun t : ℝ => (b i (s + 1, t) - b i (s, t)) k := by
    intro k
    have h1 : Continuous fun t : ℝ => b i (s + 1, t) - b i (s, t) :=
      ((hb.1 i).continuous.comp (continuous_const.prodMk continuous_id)).sub
        ((hb.1 i).continuous.comp (continuous_const.prodMk continuous_id))
    exact (EuclideanSpace.proj k).continuous.comp h1
  have hmem := fun t => mem_gridLattice.1 (hb.2.1 i s t)
  ext k
  fin_cases k
  · exact eq_of_continuous_of_forall_int (hcont 0) (fun t => (hmem t).1) t 0
  · exact eq_of_continuous_of_forall_int (hcont 1) (fun t => (hmem t).2.1) t 0
  · exact (hmem t).2.2.trans (hmem 0).2.2.symm

/-! ### Upright bands -/

/-- The upright band over the curve `c` of `ℝ³`, with the heights of the curve scaled by `u`:
the point of parameter `(s, t)` has the shadow of `c s` and the height `u * (c s) 2 + t`.  For
`u = 1` it is the band of the vertical segments of half-length `1` centred at the points of the
curve; for `u = 0` the curve is flattened to height `0`. -/
def uprightBand (u : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[c p.1 0, c p.1 1, u * c p.1 2 + p.2]

/-- The core of the upright band with unscaled heights is the curve. -/
theorem uprightBand_one_apply_zero (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    uprightBand 1 c (s, 0) = c s := by
  ext k
  fin_cases k <;> simp [uprightBand]

/-- The upright bands depend smoothly on the scale and the parameters. -/
theorem contDiff_uprightBand {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => uprightBand q.1 c q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => c q.2.1 := hc.comp (contDiff_fst.comp contDiff_snd)
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => c q.2.1 k := fun k =>
    (contDiff_euclidean.1 h1) k
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [uprightBand] using hk 0
  · simpa [uprightBand] using hk 1
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 * c q.2.1 2 + q.2.2 :=
      (contDiff_fst.mul (hk 2)).add (contDiff_snd.comp contDiff_snd)
    simpa [uprightBand] using h2

/-- The differential of an upright band: the lengthwise derivative is the velocity of the curve
with its height scaled, the transverse derivative is the vertical unit vector. -/
theorem hasFDerivAt_uprightBand {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (u s t : ℝ) :
    HasFDerivAt (uprightBand u c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (!₂[deriv c s 0, deriv c s 1, u * deriv c s 2] : EuclideanSpace ℝ (Fin 3)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) (s, t) := by
  have hd : HasDerivAt c (deriv c s) s := (hc.differentiable (by simp) s).hasDerivAt
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => c s k) (deriv c s k) s := fun k => by
    have h5 : HasFDerivWithinAt c _ univ s := hd.hasFDerivAt.hasFDerivWithinAt
    have h6 := ((hasFDerivWithinAt_euclidean.1 h5 k).hasFDerivAt Filter.univ_mem).hasDerivAt
    simpa using h6
  have hfst : ∀ k : Fin 3, HasFDerivAt (fun q : ℝ × ℝ => c q.1 k)
      (deriv c s k • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := fun k =>
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s => c s k) (f := (Prod.fst : ℝ × ℝ → ℝ)) (s, t)
      (hk k) (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t))
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro k
  rw [hasFDerivWithinAt_univ]
  fin_cases k
  · refine (hfst 0).congr_fderiv ?_
    ext <;> simp
  · refine (hfst 1).congr_fderiv ?_
    ext <;> simp
  · have h5 : HasFDerivAt (fun q : ℝ × ℝ => u * c q.1 2 + q.2)
        (u • (deriv c s 2 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      ((hfst 2).const_mul u).add hasFDerivAt_snd
    refine h5.congr_fderiv ?_
    ext <;> simp

/-- The transverse derivative of an upright band is the vertical unit vector. -/
theorem fderiv_uprightBand_snd {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (u s t : ℝ) : fderiv ℝ (uprightBand u c) (s, t) (0, 1) = !₂[0, 0, 1] := by
  rw [(hasFDerivAt_uprightBand hc u s t).fderiv]
  simp

/-- The period vector of the upright band over a curve which is closed modulo the lattice is
the period vector of the curve. -/
theorem IsSimpleCores.uprightBand_sub (hc : IsSimpleCores c) (u : ℝ) (i : Fin n) (s t : ℝ) :
    uprightBand u (c i) (s + 1, t) - uprightBand u (c i) (s, t) = c i (s + 1) - c i s := by
  have h2 := (mem_gridLattice.1 (hc.closed i s)).2.2
  simp only [PiLp.sub_apply] at h2
  ext k
  fin_cases k
  · simp [uprightBand]
  · simp [uprightBand]
  · simp [uprightBand, sub_eq_zero.1 h2]

/-- **The upright bands of a crossingless diagram.**  Over curves of `ℝ³` whose shadows form a
system of disjoint simple closed curves of the torus, the upright bands, with the heights scaled
by any `u`, form a family of bands modulo the lattice `ℤ² × 0`. -/
theorem IsSimpleCores.isBandFamilyMod_uprightBand (hc : IsSimpleCores c) (u : ℝ) :
    IsBandFamilyMod gridLattice fun i => uprightBand u (c i) := by
  have hsm : ∀ i, ContDiff ℝ ∞ (uprightBand u (c i)) := fun i =>
    (contDiff_uprightBand (hc.contDiff i)).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hsm, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · rw [hc.uprightBand_sub]
    exact hc.closed i s
  · -- the differential
    rw [(hasFDerivAt_uprightBand (hc.contDiff i) u s t).fderiv]
    intro v v' hv
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hv
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hv
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv
    simp at e0 e1 e2
    have hne : deriv (c i) s 0 ≠ 0 ∨ deriv (c i) s 1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hc.immersed i s
      rw [shadow_apply, hcon.1, hcon.2]
      rfl
    have hv1 : v.1 = v'.1 := by
      rcases hne with h | h
      · rcases e0 with e | e
        · exact e
        · exact absurd e h
      · rcases e1 with e | e
        · exact e
        · exact absurd e h
    rw [hv1] at e2
    exact Prod.ext hv1 (by linarith)
  · -- injectivity modulo the lattice
    obtain ⟨hsh, hz⟩ := sub_mem_gridLattice_iff.1 h
    have hsh' : SameShadow (c i s) (c j s') := by
      simpa [SameShadow, uprightBand] using hsh
    obtain ⟨rfl, k, rfl⟩ := hc.simple i j s s' hsh'
    refine ⟨rfl, ?_, k, rfl⟩
    have hper := (mem_gridLattice.1 (hc.sub_mem i s k)).2.2
    simp only [PiLp.sub_apply] at hper
    simp [uprightBand] at hz
    rw [sub_eq_zero.1 hper] at hz
    linarith

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **Flattening a crossingless diagram.**  Let `π` be a map from `ℝ³` to a manifold whose fibres
are the cosets of the lattice `ℤ² × 0`.  The framed link of the upright bands over curves whose
shadows form a system of disjoint simple closed curves of the torus is joined by an isotopy of
bands to the framed link of the upright bands over the curves flattened to height `0`. -/
theorem IsSimpleCores.bandIsotopic_uprightBand [IsManifold I ∞ M] [T2Space M]
    (hπ : IsLatticeCover I π gridLattice)
    (hc : IsSimpleCores c) :
    (hπ.link (hc.isBandFamilyMod_uprightBand 1)).BandIsotopic
      (hπ.link (hc.isBandFamilyMod_uprightBand 0)) := by
  refine hπ.bandIsotopic (F := fun u i => uprightBand (1 - u) (c i))
    (fun i => ?_) (fun u _ => hc.isBandFamilyMod_uprightBand (1 - u)) ?_ ?_
  · exact (contDiff_uprightBand (hc.contDiff i)).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · rw [hπ.coe_link, sub_zero]
  · rw [hπ.coe_link, sub_self]

/-- **Turning a diagram upright.**  A diagram whose cores have simple shadows is isotopic,
downstairs, to the upright band over its cores: along the cores the velocity, the transverse
derivative of the diagram and the vertical direction are linearly independent, because the
diagram is nowhere vertical. -/
theorem IsDiagram.isotopic_uprightBand [IsManifold I ∞ M] [T2Space M]
    (hπ : IsLatticeCover I π gridLattice) {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsDiagram b) (hc : IsSimpleCores fun i s => b i (s, 0)) :
    (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link (hc.isBandFamilyMod_uprightBand 1)) := by
  refine hπ.isotopic_of_core_eq_of_linearIndependent hb.isBandFamilyMod
    (hc.isBandFamilyMod_uprightBand 1) (fun i s t => ?_)
    (fun i s => uprightBand_one_apply_zero _ s) (fun i s => ?_) (hπ.coe_link _) (hπ.coe_link _)
  · rw [sub_eq_of_isBandFamilyMod hb.isBandFamilyMod i s t]
    exact hc.uprightBand_sub 1 i s t
  · rw [fderiv_uprightBand_snd (hc.contDiff i), Fintype.linearIndependent_iff]
    intro g hg
    have hdet := hb.flat i s
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hg
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
    simp at e0 e1 e2
    simp only [det, shadow_apply] at hdet
    have hg0 : g 0 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination fderiv ℝ (b i) (s, 0) (0, 1) 1 * e0 -
        fderiv ℝ (b i) (s, 0) (0, 1) 0 * e1
    have hg1 : g 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination fderiv ℝ (b i) (s, 0) (1, 0) 0 * e1 -
        fderiv ℝ (b i) (s, 0) (1, 0) 1 * e0
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1] at e2
      simpa using e2
    intro k
    fin_cases k
    · exact hg0
    · exact hg1
    · exact hg2

end Cover

/-! ### The link of the torus under curves with simple shadows -/

/-- The curve of the torus under a curve `c` of `ℝ³`, run with period `2π` when `c` is closed
modulo the lattice with period `1`: the image of `c (θ / 2π)` in the torus. -/
def shadowCurve (c : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : Circle × Circle :=
  (RibbonGrid.torusCover (c (θ / (2 * Real.pi)))).1

/-- Two points of `ℝ³` lie over the same point of the torus exactly when they have the same
shadow modulo `ℤ²`. -/
theorem torusCover_fst_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    (RibbonGrid.torusCover p).1 = (RibbonGrid.torusCover q).1 ↔ SameShadow p q := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [RibbonGrid.torusCover_apply, RibbonGrid.torusCover_apply, Prod.ext_iff, SameShadow,
    Circle.exp_eq_exp, Circle.exp_eq_exp]
  have key : ∀ x y : ℝ, (∃ m : ℤ, 2 * Real.pi * x = 2 * Real.pi * y + m * (2 * Real.pi)) ↔
      ∃ a : ℤ, x - y = a := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : 2 * Real.pi * (x - y - m) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left hpi
      linarith
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha]
      ring
  exact and_congr (key _ _) (key _ _)

/-- The covering of the thickened torus maps the flattened upright band over a curve to the
points over the image of the curve in the torus. -/
theorem torusCover_uprightBand_zero (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    RibbonGrid.torusCover (uprightBand 0 c (s, t)) = ((RibbonGrid.torusCover (c s)).1, t) := by
  rw [RibbonGrid.torusCover_apply, RibbonGrid.torusCover_apply]
  simp [uprightBand]

/-- The curve of the torus under a smooth curve of `ℝ³` is smooth. -/
theorem contMDiff_shadowCurve {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (shadowCurve c) :=
  (contMDiff_fst.comp RibbonGrid.isLatticeCover_torusCover.1).comp
    (hc.comp (contDiff_id.div_const _)).contMDiff

/-- The curve of the torus under a smooth curve of `ℝ³` is immersed where the shadow of the
velocity of the curve does not vanish. -/
theorem mfderiv_shadowCurve_ne_zero {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    {θ : ℝ} (h : shadow (deriv c (θ / (2 * Real.pi))) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (shadowCurve c) θ ≠ 0 := by
  intro h0
  have hπ := RibbonGrid.isLatticeCover_torusCover
  set f₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => uprightBand 0 c (θ / (2 * Real.pi), 0)
    with hf₀
  have hcomp : (fun θ => RibbonGrid.torusCover (f₀ θ)) = fun θ => (shadowCurve c θ, (0 : ℝ)) :=
    funext fun θ => torusCover_uprightBand_zero c _ _
  have hline : HasDerivAt (fun θ : ℝ => ((θ / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ))
      ((2 * Real.pi)⁻¹, (0 : ℝ)) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => θ / (2 * Real.pi)) (2 * Real.pi)⁻¹ θ := by
      simpa using (hasDerivAt_id θ).div_const (2 * Real.pi)
    exact h1.prodMk (hasDerivAt_const θ (0 : ℝ))
  have hd : HasDerivAt f₀ ((2 * Real.pi)⁻¹ •
      (!₂[deriv c (θ / (2 * Real.pi)) 0, deriv c (θ / (2 * Real.pi)) 1, 0] :
        EuclideanSpace ℝ (Fin 3))) θ := by
    have h1 := (hasFDerivAt_uprightBand hc 0 (θ / (2 * Real.pi)) 0).comp_hasDerivAt θ hline
    have e : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (!₂[deriv c (θ / (2 * Real.pi)) 0, deriv c (θ / (2 * Real.pi)) 1,
            0 * deriv c (θ / (2 * Real.pi)) 2] : EuclideanSpace ℝ (Fin 3)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) ((2 * Real.pi)⁻¹, (0 : ℝ)) =
        (2 * Real.pi)⁻¹ • (!₂[deriv c (θ / (2 * Real.pi)) 0, deriv c (θ / (2 * Real.pi)) 1, 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      ext k
      fin_cases k <;> simp
    rw [e] at h1
    exact h1
  have h1 : mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun θ => RibbonGrid.torusCover (f₀ θ)) θ =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        RibbonGrid.torusCover (f₀ θ)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f₀ θ) :=
    mfderiv_comp θ (hπ.1.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun θ => (shadowCurve c θ, (0 : ℝ))) θ =
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (shadowCurve c) θ).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) θ) :=
    mfderiv_prodMk ((contMDiff_shadowCurve hc).mdifferentiableAt (by simp))
      mdifferentiableAt_const
  rw [hcomp, h2, h0, mfderiv_const] at h1
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      RibbonGrid.torusCover (f₀ θ) (fderiv ℝ f₀ θ 1) = 0 := by
    have h4 := congrArg (fun L : ℝ →L[ℝ] ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
      => L 1) h1
    rw [mfderiv_eq_fderiv] at h4
    exact h4.symm
  have h5 : fderiv ℝ f₀ θ 1 = 0 := hπ.2.1 (f₀ θ) (h3.trans (map_zero _).symm)
  rw [fderiv_apply_one_eq_deriv, hd.deriv] at h5
  apply h
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h5
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h5
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_eq_zero] at e0 e1
  rw [shadow_apply]
  have e0' := e0.resolve_left hpi
  have e1' := e1.resolve_left hpi
  simp at e0' e1'
  rw [e0', e1']
  rfl

/-- The link of the torus under curves of `ℝ³` with simple shadows: the `i`-th component is the
image of the curve `c i` in the torus, run with period `2π`. -/
def shadowLink (hc : IsSimpleCores c) : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n where
  toFun i := shadowCurve (c i)
  contMDiff' i := contMDiff_shadowCurve (hc.contDiff i)
  periodic' i θ := by
    have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp
    show (RibbonGrid.torusCover (c i ((θ + 2 * Real.pi) / (2 * Real.pi)))).1 =
      (RibbonGrid.torusCover (c i (θ / (2 * Real.pi)))).1
    rw [e, (RibbonGrid.isLatticeCover_torusCover.2.2.2 _ _).2 (hc.closed i _)]
  mfderiv_ne_zero' i θ := mfderiv_shadowCurve_ne_zero (hc.contDiff i) (hc.immersed i _)
  injective' i j s t h := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    obtain ⟨hij, k, hk⟩ := hc.simple i j _ _ (torusCover_fst_eq_iff.1 h)
    refine ⟨hij, -k, ?_⟩
    push_cast
    field_simp at hk
    linarith

/-- The covering of the thickened torus maps the flattened upright bands over curves with simple
shadows onto the vertical band over the link of the torus under the curves. -/
theorem image_torusCover_bandSet_uprightBand (hc : IsSimpleCores c) :
    RibbonGrid.torusCover '' bandSet (fun i => uprightBand 0 (c i)) =
      (shadowLink hc).carrier ×ˢ Icc (-1 : ℝ) 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  ext ⟨z, h⟩
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, hq⟩
    rw [torusCover_uprightBand_zero] at hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    refine ⟨mem_iUnion.2 ⟨i, 2 * Real.pi * s, ?_⟩, abs_le.1 ht⟩
    show (RibbonGrid.torusCover (c i (2 * Real.pi * s / (2 * Real.pi)))).1 = _
    rw [mul_div_cancel_left₀ _ hpi]
  · rintro ⟨hz, hh⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hz
    exact ⟨uprightBand 0 (c i) (θ / (2 * Real.pi), h), ⟨i, _, _, abs_le.2 hh, rfl⟩,
      torusCover_uprightBand_zero _ _ _⟩

/-! ### The class of a diagram without crossings -/

/-- (VERT) **A diagram of the thickened torus without crossings is the vertical band over a link
of the torus**: its class in the skein module is the class of the link of the torus under its
cores. -/
theorem exists_link_mk_eq_curveClass (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b)
    (h0 : (crossingSet fun i s => b i (s, 0)) = ∅) :
    ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n,
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
          (RibbonGrid.isLatticeCover_torusCover.link hb.isBandFamilyMod) =
        curveClass Surface.torusOrientation R A K.carrier := by
  have hc := hb.isSimpleCores h0
  have hπ := RibbonGrid.isLatticeCover_torusCover
  refine ⟨shadowLink hc, ?_⟩
  rw [SkeinModule.mk_eq_of_isotopic _ R A (hb.isotopic_uprightBand hπ hc),
    SkeinModule.mk_eq_of_isotopic _ R A (hc.bandIsotopic_uprightBand hπ).isotopic]
  rw [curveClass_of_boundaryless]
  refine (SkeinModule.mk_ofSet_carrier_prod_Icc _ R A (shadowLink hc)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (c := -1) (d := 1)
    (by norm_num) (by norm_num) ?_).symm
  rw [hπ.coe_link, image_torusCover_bandSet_uprightBand hc]

end Shadow

end Skein
