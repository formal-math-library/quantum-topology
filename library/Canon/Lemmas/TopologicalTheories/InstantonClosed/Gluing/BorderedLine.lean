/-
A moving equation which is onto with one line of solutions, bordered by a functional.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingSolution

/-!
# Bordering a line of solutions

If every bounded right hand side has a bounded solution and a bounded functional parametrises the
homogeneous solutions, the equation bordered by it is uniquely solvable by a bounded operator: for
one line of solutions any functional not vanishing on it, for a plane two which separate it.

* `FarTopology.InstantonClosed.exists_borderedInverse_of_solutions`: the operator.
* `FarTopology.InstantonClosed.exists_borderedInverse_of_line`,
  `FarTopology.InstantonClosed.exists_borderedInverse_of_plane`: for a line, and for a plane.
-/

open Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The bordered inverse** of an equation which is onto and whose homogeneous solutions are
parametrised by a bounded functional. -/
theorem exists_borderedInverse_of_solutions {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hA : ∀ φ, Continuous fun t => A t φ) {B : ℝ →ᵇ (H →L[ℝ] H)}
    (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
    (hQ : ∀ y, ∃! v : ℝ →ᵇ H, IsWeakPath i A B 0 v ∧ Q v = y) :
    ∃ R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H),
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w := by
  have hex : ∀ w : (ℝ →ᵇ H) × Y, ∃! v : ℝ →ᵇ H, IsWeakPath i A B w.1 v ∧ Q v = w.2 := fun w => by
    obtain ⟨v, hv⟩ := honto w.1
    obtain ⟨k, ⟨hk, hkQ⟩, hkuniq⟩ := hQ (w.2 - Q v)
    refine ⟨v + k, ⟨by simpa using hv.add hk, by simp [hkQ]⟩, fun u hu => ?_⟩
    have h : u - v = k := hkuniq _ ⟨by simpa using hu.1.sub hv, by rw [map_sub, hu.2]⟩
    rw [← h]
    abel
  choose g hg huniq using hex
  set L : (ℝ →ᵇ H) × Y →ₗ[ℝ] (ℝ →ᵇ H) :=
    { toFun := g
      map_add' := fun w w' => (huniq _ _ ⟨(hg w).1.add (hg w').1, by
        rw [map_add, (hg w).2, (hg w').2]; rfl⟩).symm
      map_smul' := fun c w => (huniq _ _ ⟨(hg w).1.smul c, by
        rw [map_smul, (hg w).2]; rfl⟩).symm }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hu hy => ?_,
    fun w v => ⟨huniq w v, fun hv => hv ▸ hg w⟩⟩
  refine huniq x y ⟨mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
    (((continuous_fst.tendsto x).comp hu).prodMk_nhds hy)
    (Eventually.of_forall fun n => (hg (u n)).1)), ?_⟩
  exact tendsto_nhds_unique ((Q.continuous.tendsto y).comp hy)
    (((continuous_snd.tendsto x).comp hu).congr fun n => ((hg (u n)).2).symm)

/-- **The bordered inverse** of an equation which is onto with one line of solutions. -/
theorem exists_borderedInverse_of_line (hA : ∀ φ, Continuous fun t => A t φ)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v)
    {k : ℝ →ᵇ H} (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → ∃ c : ℝ, v = c • k)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (hQ : Q k ≠ 0) :
    ∃ R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H),
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w :=
  exists_borderedInverse_of_solutions hA honto Q fun y =>
    ⟨(y / Q k) • k, ⟨by simpa [Pi.smul_def] using hk.smul (y / Q k), by simp [hQ]⟩,
      fun u ⟨hu, huQ⟩ => by
        obtain ⟨c, rfl⟩ := hker u hu
        rw [← huQ, map_smul, smul_eq_mul, mul_div_assoc, div_self hQ, mul_one]⟩

/-- **The bordered inverse of a plane of solutions, on a slice**: where two functionals separate
the plane, the equation is uniquely solvable among the paths on which the first vanishes, with a
given value of the second. -/
theorem exists_borderedInverse_of_plane (hA : ∀ φ, Continuous fun t => A t φ)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v)
    {j k : ℝ →ᵇ H} (hj : IsWeakPath i A B 0 j) (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → ∃ a b : ℝ, v = a • j + b • k)
    (Q₀ Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (hdet : Q₀ j * Q k - Q₀ k * Q j ≠ 0) :
    ∃ R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H), ∀ w (v : ℝ →ᵇ H),
      (IsWeakPath i A B w.1 v ∧ v ∈ LinearMap.ker Q₀.toLinearMap ∧ Q v = w.2) ↔ v = R w := by
  set D := Q₀ j * Q k - Q₀ k * Q j with hD
  obtain ⟨R, hR⟩ := exists_borderedInverse_of_solutions hA honto (Q₀.prod Q) fun y => by
    refine ⟨((y.1 * Q k - y.2 * Q₀ k) / D) • j + ((Q₀ j * y.2 - Q j * y.1) / D) • k,
      ⟨by simpa [Pi.smul_def] using (hj.smul _).add (hk.smul _), Prod.ext ?_ ?_⟩,
      fun u ⟨hu, huQ⟩ => ?_⟩
    · simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.fst_add, Prod.smul_fst,
        smul_eq_mul]
      field_simp
      rw [hD]
      ring
    · simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul]
      field_simp
      rw [hD]
      ring
    · obtain ⟨a, b, rfl⟩ := hker u hu
      subst huQ
      simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      congr 2
      · rw [eq_div_iff hdet, hD]
        ring
      · rw [eq_div_iff hdet, hD]
        ring
  refine ⟨R ∘L (ContinuousLinearMap.fst ℝ _ ℝ).prod
    ((ContinuousLinearMap.inr ℝ ℝ ℝ) ∘L ContinuousLinearMap.snd ℝ _ ℝ), fun w v => ?_⟩
  simpa [Prod.ext_iff, and_assoc] using hR (w.1, (0, w.2)) v

end FarTopology.InstantonClosed

end
