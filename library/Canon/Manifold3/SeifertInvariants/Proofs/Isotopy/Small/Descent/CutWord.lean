/-
The windings of the pieces of a circle of a pair, as a word of the orbit.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TopWord
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.MeridianOrbit
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Step

/-!
# The word of a cut

Let the circle of `E` be cut at the dividing circle into pieces of the parts of a frame, over one
period. The powers of the two letters by the windings of the pieces multiply to the inverse of
its image in the free group of the top side, which kills the circle of `E'`. So if the latter does
not separate and that of `E` does, they multiply to a conjugate of the image of the commutator of
a power of one letter and the other; if it is the other way round, of a product of two powers.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.isConj_commutator_of_cut`
* `Manifold3.SeifertIsotopy.LevelBlocks.hasCommutatorWords`
* `Manifold3.SeifertIsotopy.LevelBlocks.isConj_powers_of_cut`
-/

open Set Function Topology Metric
open FreeGroup (of)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- The word of a cut is the inverse of the image of the loop of the period it cuts, under a
homomorphism onto the free group that kills the circle of a disc of the top side. -/
private theorem exists_hom_cut (X : LevelBlocks o L A A') (hfr : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hE' : IsSideDisc L A' E') {i : Fin 3} (hi : i ≠ 0)
    (W : Fin 3 → M → Circle) (hW : ∀ l, l ≠ 0 → Φ.IsPartTurn l (W l)) (γ : C(ℝ, L))
    (hper : Periodic γ 1) (hinj : InjOn γ (Ico 0 1)) {n : ℕ} {ν : ℕ → ℝ}
    (hν : ν n = ν 0 + 1) {τ : ℕ → Fin 3} {w : ℕ → ℤ}
    (hpiece : ∀ p < n, τ p ≠ 0 ∧ Φ.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1)) ∧
      HasWinding (W (τ p)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) :
    ∃ (g : ℝ → L) (q : Path (g 0) (g 0)) (ρ : FundamentalGroup L (g 0) →* FreeGroup (Fin 2)),
      Continuous g ∧ Periodic g 1 ∧ InjOn g (Ico 0 1) ∧ range g = range γ ∧
      (∀ t : I, q t = g t) ∧ Surjective ρ ∧ KillsCurve ρ (E' ∩ L) ∧
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
        (((List.range n).map fun p => of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod)⁻¹ := by
  have : ConnectedSpace L := X.isOfType.connectedSpace
  have : LocallyPathConnectedSpace L := X.hasPlaneCharts.locallyPathConnectedSpace
  have hpcL : IsPathConnected L :=
    isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hpcF : IsPathConnected (F ∩ L) := by
    obtain ⟨f, hf, hfr'⟩ := hfr.2.1.1.1.1.isSimpleClosedCurve_inter
    exact hfr' ▸ isPathConnected_range hf.continuous
  let g : ℝ → L := fun t => γ (t + ν 0)
  have hgp : Periodic g 1 := fun t => by
    simp only [g, show t + 1 + ν 0 = t + ν 0 + 1 by ring, hper (t + ν 0)]
  have hfract : ∀ t, γ (Int.fract t) = γ t := fun t => by
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one, Int.self_sub_floor] at this
  have hgi : InjOn g (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ((hfract _).trans (h.trans (hfract _).symm)))
    obtain rfl : z = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(z : ℝ)| < 1 by
        rw [← hz, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))
    simp only [Int.cast_zero, sub_eq_zero] at hz
    linarith
  obtain ⟨ρ, hρ, hkill, hread, -⟩ :=
    Φ.exists_topHom (fun l _ => X.blocks.isCoprime l) hpcL hpcF hi W hW (g 0)
  obtain ⟨eE'⟩ := hE'.1.1.nonempty_homeomorph
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace E' := eE'.contractibleSpace
  let q : Path (g 0) (g 0) :=
    { toFun := fun t => g t
      continuous_toFun := γ.continuous.comp (continuous_subtype_val.add continuous_const)
      source' := rfl
      target' := by simpa using hgp 0 }
  refine ⟨g, q, ρ, by fun_prop, hgp, hgi, ?_, fun t => rfl, hρ,
    fun y v r hr => hkill E' hE'.2 inferInstance y v r fun t => (hr t).1,
    hread γ γ.continuous q n ν τ w (fun t => ?_) hpiece⟩
  · exact (range_comp_subset_range _ γ).antisymm (range_subset_iff.2 fun t =>
      ⟨t - ν 0, by simp⟩)
  · show γ (t + ν 0) = _
    congr 1
    simp [AffineMap.lineMap_apply_module, hν]
    ring

/-- **The word of a cut of the separating circle of a pair** is in the orbit of a commutator. -/
theorem isConj_commutator_of_cut (X : LevelBlocks o L A A') (hfr : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hE' : IsSideDisc L A' E') (hv : IsVerticalPair L E' E)
    (hEE : (E ∩ E' ∩ L).ncard = 2) {i : Fin 3} (hi : i ≠ 0) (W : Fin 3 → M → Circle)
    (hW : ∀ l, l ≠ 0 → Φ.IsPartTurn l (W l)) (γ : C(ℝ, L)) (hper : Periodic γ 1)
    (hinj : InjOn γ (Ico 0 1)) (hrange : Subtype.val '' range γ = E ∩ L) {n : ℕ} {ν : ℕ → ℝ}
    (hν : ν n = ν 0 + 1) {τ : ℕ → Fin 3} {w : ℕ → ℤ}
    (hpiece : ∀ p < n, τ p ≠ 0 ∧ Φ.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1)) ∧
      HasWinding (W (τ p)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (m : ℤ),
      IsConj (((List.range n).map fun p => of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod)
        (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹)) := by
  obtain ⟨g, q, ρ, hgc, hgp, hgi, hgr, hq, hρ, hkill, hread⟩ :=
    X.exists_hom_cut hfr Φ hE' hi W hW γ hper hinj hν hpiece
  obtain ⟨φ, m, horb⟩ := exists_commutator_word X.isOfType hE' hv.1 hv.2.1 hEE hgc hgp hgi
    (hgr ▸ hrange) ρ hρ hkill q hq
  refine ⟨φ, -m, ?_⟩
  rw [hread] at horb
  obtain ⟨u, hu⟩ := isConj_iff.1 horb
  refine isConj_iff.2 ⟨φ (of 0 ^ (-m)) * u, ?_⟩
  set P := ((List.range n).map fun p => of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod
  have hP : P = u⁻¹ * (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹))⁻¹ * u := by
    rw [← hu]
    group
  rw [hP]
  simp only [map_mul, map_inv, map_zpow]
  group

/-- The words of the windings in turn of the separating circle of a pair are commutators up to
automorphisms. -/
theorem hasCommutatorWords (X : LevelBlocks o L A A') (hfr : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hE' : IsSideDisc L A' E') (hv : IsVerticalPair L E' E)
    (hEE : (E ∩ E' ∩ L).ncard = 2) {q r : Fin 3} (hq : q ≠ 0) (W : Fin 3 → M → Circle)
    (hW : ∀ l, l ≠ 0 → Φ.IsPartTurn l (W l)) (γ : C(ℝ, L)) (hper : Periodic γ 1)
    (hinj : InjOn γ (Ico 0 1)) (hrange : Subtype.val '' range γ = E ∩ L) :
    Φ.HasCommutatorWords γ q r W := fun _ _ _ _ hν hp =>
  X.isConj_commutator_of_cut hfr Φ hE' hv hEE hq W hW γ hper hinj hrange hν
    (τ := fun p => if Even p then q else r) fun p _ => hp p

/-- **The word of a cut of the circle that does not separate, of a pair**, is in the orbit of a
product of two powers. -/
theorem isConj_powers_of_cut (X : LevelBlocks o L A A') (hfr : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hE' : IsSideDisc L A' E') (hv : IsVerticalPair L E E')
    (hEE : (E ∩ E' ∩ L).ncard = 2) {i : Fin 3} (hi : i ≠ 0) (W : Fin 3 → M → Circle)
    (hW : ∀ l, l ≠ 0 → Φ.IsPartTurn l (W l)) (γ : C(ℝ, L)) (hper : Periodic γ 1)
    (hinj : InjOn γ (Ico 0 1)) (hrange : Subtype.val '' range γ = E ∩ L) {n : ℕ} {ν : ℕ → ℝ}
    (hν : ν n = ν 0 + 1) {τ : ℕ → Fin 3} {w : ℕ → ℤ}
    (hpiece : ∀ p < n, τ p ≠ 0 ∧ Φ.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1)) ∧
      HasWinding (W (τ p)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (A₀ B₀ : ℤ),
      IsConj (((List.range n).map fun p => of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod)
        (φ (of 0 ^ A₀ * of 1 ^ B₀)) := by
  obtain ⟨g, q, ρ, hgc, hgp, hgi, hgr, hq, hρ, hkill, hread⟩ :=
    X.exists_hom_cut hfr Φ hE' hi W hW γ hper hinj hν hpiece
  obtain ⟨φ, A₀, B₀, horb⟩ := exists_orbit_word X.isOfType hE' hv.2.1 hEE hgc hgp hgi
    (hgr ▸ hrange) rfl ρ hρ hkill q hq
  refine ⟨φ, -A₀, -B₀, ?_⟩
  rw [hread] at horb
  obtain ⟨u, hu⟩ := isConj_iff.1 horb
  refine isConj_iff.2 ⟨φ (of 0 ^ (-A₀)) * u, ?_⟩
  set P := ((List.range n).map fun p => of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod
  have hP : P = u⁻¹ * (φ (of 0 ^ A₀ * of 1 ^ B₀))⁻¹ * u := by
    rw [← hu]
    group
  rw [hP]
  simp only [map_mul, map_zpow]
  group

end Manifold3.SeifertIsotopy.LevelBlocks

end
