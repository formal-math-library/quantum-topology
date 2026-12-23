/-
The vectors of sign one in the kernel of a solution of index one make up one ray.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# Orientations of solutions of index one

The sign of a solution of index one along a positive multiple of a vector of its kernel is the
sign along that vector, and along a negative multiple it is minus that sign.  So the vectors of
sign one in the line of the kernel are positive multiples of each other: the solution is oriented.

* `FarTopology.InstantonClosed.IsIndexOneSign.smul`: signs along multiples.
* `FarTopology.InstantonClosed.exists_pos_eq_smul_of_isIndexOneSign`: the oriented ray.
* `FarTopology.InstantonClosed.isPositiveOn_of_isIndexOneSign`: positivity on all its vectors.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {fα fβ bA c : Border (PairPath M) (PairPath M)} {A : ℝ → Form M} {v w : PairPath M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The sections that decay at both ends are sections on which orientations are taken. -/
theorem sectionsSubmodule_le_orientationSubmodule :
    sectionsSubmodule e ≤ orientationSubmodule e := by
  rintro u ⟨hs, δ, hδ, hb⟩
  refine ⟨hs, ⟨δ, hδ, fun j w => ?_⟩, fun η hη j w => ?_⟩
  · obtain ⟨C, hC⟩ := hb j w
    exact ⟨C, fun t _ => hC t trivial⟩
  · obtain ⟨C, hC⟩ := hb j w
    refine ⟨|C|, fun t _ x => ?_⟩
    have hle : C * Real.exp (-δ * |t|) ≤ |C| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩

/-- The auxiliary borders along a positive multiple of a vector are those along the vector. -/
theorem IsIndexOnePair.smul (h : IsIndexOnePair H bA c A v) (hv : v ∈ orientationSections e)
    {r : ℝ} (hr : 0 < r) : IsIndexOnePair H bA c A (r • v) := by
  obtain ⟨hm, hn, hb, hpos, hc⟩ := h
  refine ⟨hm, hn, hb, fun i => ?_, hc⟩
  rw [hb.2.2.2.1 r v hv]
  exact mul_pos hr (hpos i)

/-- Reversing the equation gives auxiliary borders along the opposite vector. -/
theorem IsIndexOnePair.neg (h : IsIndexOnePair H bA c A v) (hv : v ∈ orientationSections e)
    (i : Fin bA.n) : IsIndexOnePair H (bA.negRow i) c A (-v) := by
  obtain ⟨hm, hn, hb, hpos, hc⟩ := h
  have hneg : ∀ q ∈ evalForms M, (fun u => -q u) ∈ evalForms M := by
    rintro q ⟨p, w, rfl⟩
    exact ⟨p, -w, funext fun u => by simp [Finset.sum_neg_distrib]; ring⟩
  refine ⟨hm, hn, hb.negRow hneg i, fun k => ?_, hc⟩
  have hk : k = i := Fin.ext (by
    have h1 : (k : ℕ) < bA.n := k.isLt
    have := i.isLt
    omega)
  rw [hk]
  change 0 < Function.update (bA.Q (-v)) i (-bA.Q (-v) i) i
  rw [Function.update_self, ← neg_one_smul ℝ v, hb.2.2.2.1 (-1) v hv]
  simpa using hpos i

/-- The sign along a positive multiple of a vector is the sign along it, and the sign along the
opposite vector is minus it. -/
theorem IsIndexOneSign.smul {σ : ℤ} (h : IsIndexOneSign H fα fβ A v σ)
    (hv : v ∈ orientationSections e) {r : ℝ} (hr : r ≠ 0) :
    IsIndexOneSign H fα fβ A (r • v) ((SignType.sign r : ℤ) * σ) := by
  obtain ⟨bA, c, hpair, T₀, hT⟩ := h
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hn := hpair.2.1
    let i : Fin bA.n := ⟨0, by omega⟩
    have hv' : -v ∈ orientationSections e := by
      rw [← coe_orientationSubmodule] at hv ⊢
      exact Submodule.neg_mem _ hv
    have hp := (hpair.neg hv i).smul hv' (neg_pos.2 hneg)
    rw [smul_neg, neg_smul, neg_neg] at hp
    refine ⟨bA.negRow i, c, hp, T₀, fun T hT₀ => ?_⟩
    have hts := hT T hT₀
    obtain ⟨k, hk⟩ := SingularInstanton.Border.negRow_append
      (bA.transport (shift T) (shift (-T))) (fα.transport (shift (-T)) (shift T)) i
    rw [sign_neg hneg, SignType.coe_neg_one, neg_one_mul]
    change TransportSign _ _ _ _
      (((bA.transport (shift T) (shift (-T))).negRow i).append
        (fα.transport (shift (-T)) (shift T))) _ _
    rw [hk, ← coe_orientationSubmodule] at *
    refine hts.negRow_left ?_ (zero_mem _) (fun _ hu _ hw => sub_mem hu hw) k
    rintro q ⟨p, w, rfl⟩
    exact ⟨p, -w, funext fun u => by simp [Finset.sum_neg_distrib]; ring⟩
  · rw [sign_pos hpos, SignType.coe_one, one_mul]
    exact ⟨bA, c, hpair.smul hv hpos, T₀, hT⟩

/-- **The oriented ray.**  Where there is one sign along each vector of the kernel, two vectors of
sign one on a line of the kernel differ by a positive factor. -/
theorem exists_pos_eq_smul_of_isIndexOneSign (hv : v ∈ orientationSections e)
    (hvs : IsIndexOneSign H fα fβ A v 1) (hws : IsIndexOneSign H fα fβ A w 1)
    (hline : ∃ r : ℝ, r ≠ 0 ∧ w = r • v)
    (huniq : ∃! σ, IsIndexOneSign H fα fβ A w σ ∧ IsUnit σ) : ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨r, hr, rfl⟩ := hline
  refine ⟨r, (lt_or_gt_of_ne hr).resolve_left fun hneg => ?_, rfl⟩
  have h := hvs.smul hv hr
  rw [sign_neg hneg, SignType.coe_neg_one, mul_one] at h
  exact absurd (huniq.unique ⟨hws, isUnit_one⟩ ⟨h, isUnit_one.neg⟩) (by decide)

/-- **One orientation of a solution of index one.**  A framing that is positive on one vector of
sign one of the kernel of a solution of index one is positive on all of them. -/
theorem isPositiveOn_of_isIndexOneSign {α γ : Form M} (hA : IsIndexOneSolution H α γ A)
    (hv : v ∈ InstantonFloer.Closed.sections e) (hv₀ : H.linearizedOperator A v = 0)
    (hw : w ∈ InstantonFloer.Closed.sections e) (hw₀ : H.linearizedOperator A w = 0) (hne : w ≠ 0)
    (hvne : v ≠ 0) (hvs : IsIndexOneSign H fα fβ A v 1) (hws : IsIndexOneSign H fα fβ A w 1)
    (huniq : ∃! σ, IsIndexOneSign H fα fβ A w σ ∧ IsUnit σ)
    {D : PairPath M → PairPath M}
    (hb : bA.IsFraming D (orientationSections e) (orientationSections e) (evalForms M))
    (hpos : IsPositiveOn bA v) :
    (∃ r : ℝ, 0 < r ∧ w = r • v) ∧ IsPositiveOn bA w := by
  obtain ⟨-, v₀, -, -, -, hline⟩ := hA
  obtain ⟨a, rfl⟩ := hline v hv hv₀
  obtain ⟨b, rfl⟩ := hline w hw hw₀
  have ha : a ≠ 0 := left_ne_zero_of_smul hvne
  have hv' : a • v₀ ∈ orientationSections e := by
    rw [← coe_orientationSubmodule]
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact hv
  obtain ⟨r, hr, hw'⟩ := exists_pos_eq_smul_of_isIndexOneSign hv' hvs hws
    ⟨b / a, div_ne_zero (left_ne_zero_of_smul hne) ha, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
    huniq
  refine ⟨⟨r, hr, hw'⟩, fun i => ?_⟩
  rw [hw', hb.2.2.2.1 r _ hv']
  exact mul_pos hr (hpos i)

end FarTopology.InstantonClosed

end
