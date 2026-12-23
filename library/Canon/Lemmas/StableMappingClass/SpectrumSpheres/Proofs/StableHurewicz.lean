/-
Loops that are torsion in homology are torsion in stable homotopy.
-/
import Canon.Other.Proofs.Lemmas.StableHomotopy.StemExponent

/-!
# The stable Hurewicz map is injective modulo torsion

In a path connected space let a multiple of the chain of a loop of dimension `q ≥ 2` bound.  Cones
on all loops of the dimensions below `q` and then of dimension `q` and `q + 1` leave a space in
which the cycles of dimension `q + 1` bound, so the cell on the loop less the filling is a
combination of loops, and the boundary of their classes shows that a multiple of the stable class
of the loop vanishes in the cone stages.  The stems of positive degree bring it back to the space.

## Main results

* `StableMappingClass.exists_nsmul_suspensionClass_eq_zero`
-/

noncomputable section

namespace StableMappingClass

open Canon Canon.StableHomotopy Canon.StableHomotopy.Spectrum Canon.LinkHomology Canon.CubeLoop
open scoped unitInterval Topology Topology.Homotopy

variable {X : Type} [TopologicalSpace X]

/-- Cycles bound in the dimensions up to which the homotopy groups vanish. -/
theorem exists_boundary_eq_of_homotopy_trivial [PathConnectedSpace X] (x₀ : X) {m : ℕ}
    (hπ : ∀ p, 0 < p → p ≤ m + 1 → Subsingleton (π_ p X x₀)) {c : singularChains X (m + 1)}
    (hc : singularBoundary X m c = 0) :
    ∃ w, singularBoundary X (m + 1) w = c := by
  obtain ⟨D, hD, hDn⟩ := exists_skeletal_deformation x₀ (N := m + 2)
    (fun p hp hp' => hπ p hp (by omega)) (m + 1)
  let K : ∀ n, SingularSimplex X n := fun n => ContinuousMap.const _ x₀
  have hconst : ∀ p, p ≤ m + 1 → ∀ smp, endSimplex (D p smp) = K p := fun p hp smp =>
    ContinuousMap.ext fun t =>
      (hD p hp smp).2 t ((Set.ncard_le_card _).trans (by simp only [Nat.card_fin]; omega))
  let ε : ∀ p, singularChains X p →+ ℤ := fun p => evalChain fun _ => 1
  have hK : ∀ p, singularBoundary X p (K (p + 1)).toChain =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ)) • (K p).toChain := fun p => by
    rw [singularBoundary_toChain]
    simp only [show ∀ i, (K (p + 1)).face i = K p from fun i => rfl]
    exact (map_sum (zmultiplesHom (singularChains X p) (K p).toChain)
      (fun i : Fin (p + 2) => (-1 : ℤ) ^ (i : ℕ)) Finset.univ).symm
  have hval : ∀ p, p ≤ m + 1 → ∀ z : singularChains X p,
      evalChain (fun smp => (endSimplex (D p smp)).toChain) z = ε p z • (K p).toChain :=
    fun p hp z => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := evalChain fun smp => (endSimplex (D p smp)).toChain)
      (g := (zmultiplesHom _ (K p).toChain).comp (ε p)) fun smp => ?_) z
    simp [ε, hconst p hp smp]
  have hbd : ∀ p (z : singularChains X (p + 1)), ε p (singularBoundary X p z) =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ)) * ε (p + 1) z := fun p z => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (ε p).comp (singularBoundary X p))
      (g := (AddMonoidHom.mulLeft (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ))).comp (ε (p + 1)))
      fun smp => ?_) z
    simp [ε, singularBoundary_toChain]
  obtain ⟨w, hw⟩ := exists_boundary_eq_evalChain_end_sub (D (m + 1)) (D m)
    (fun smp => (hD (m + 1) le_rfl smp).1) (hDn m m.lt_succ_self) hc
  rw [hval (m + 1) le_rfl] at hw
  have h0 := hbd m c
  rw [hc, map_zero] at h0
  have hsign : ∀ n, (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ)) = if Even n then 0 else 1 := fun n => by
    rw [Fin.sum_univ_eq_sum_range fun i => (-1 : ℤ) ^ i, neg_one_geom_sum]
  rw [hsign] at h0
  rcases Nat.even_or_odd m with hm | hm
  · refine ⟨ε (m + 1) c • (K (m + 2)).toChain - w, ?_⟩
    rw [map_sub, map_zsmul, hw, hK, hsign, if_neg (by simp [parity_simps, hm]), one_smul,
      sub_sub_cancel]
  · rw [if_neg (by simp [parity_simps, hm]), one_mul] at h0
    exact ⟨-w, by rw [map_neg, hw, ← h0, zero_smul, zero_sub, neg_neg]⟩

variable (Y : TopCat.{0}) (y₀ : Y)

/-- The space, then each time the cone on all loops of the next dimension. -/
def killStage : ℕ → Σ Z : TopCat.{0}, Z
  | 0 => ⟨Y, y₀⟩
  | i + 1 => ⟨coneSpace (loopsAttach _ (killStage i).2 (i + 1)) SphereWedge.base _,
      coneBase (loopsAttach _ (killStage i).2 (i + 1)) SphereWedge.base (killStage i).2⟩

/-- The space in a stage. -/
def killInclusion : ∀ i, C(Y, (killStage Y y₀ i).1)
  | 0 => ContinuousMap.id _
  | i + 1 => (MappingCone.ofTarget (loopsAttach _ (killStage Y y₀ i).2 (i + 1)) SphereWedge.base
      (killStage Y y₀ i).2).comp (killInclusion i)

/-- The inclusions in the stages are based. -/
theorem killInclusion_base : ∀ i, killInclusion Y y₀ i y₀ = (killStage Y y₀ i).2
  | 0 => rfl
  | i + 1 => congrArg (MappingCone.ofTarget _ _ _) (killInclusion_base i)

/-- The stages are path connected. -/
theorem pathConnectedSpace_killStage [PathConnectedSpace Y] :
    ∀ i, PathConnectedSpace (killStage Y y₀ i).1
  | 0 => ‹_›
  | i + 1 =>
    have := pathConnectedSpace_killStage i
    MappingCone.pathConnectedSpace (g := loopsAttach _ (killStage Y y₀ i).2 (i + 1)) rfl

/-- The stage `i` has no homotopy in the dimensions from `1` to `i`. -/
theorem subsingleton_homotopyGroup_killStage :
    ∀ i p, 0 < p → p ≤ i → Subsingleton (π_ p (killStage Y y₀ i).1 (killStage Y y₀ i).2)
  | 0, p, hp, hp' => absurd hp' (by omega)
  | i + 1, p, hp, hp' => by
    rcases hp'.lt_or_eq with h | rfl
    · exact MappingCone.subsingleton_homotopyGroup
        (g := loopsAttach _ (killStage Y y₀ i).2 (i + 1)) rfl h.le
        (subsingleton_homotopyGroup_killStage i p hp (by omega))
    · exact MappingCone.subsingleton_homotopyGroup_of_attaches
        (g := loopsAttach _ (killStage Y y₀ i).2 (i + 1)) rfl fun l => ⟨l, fun _ => rfl⟩

/-- A class killed by a multiple in a stage below its degree is killed by a multiple. -/
theorem exists_nsmul_eq_zero_of_killStage {k : ℤ} :
    ∀ (i : ℕ), (i : ℤ) < k → ∀ {a : ℕ}, 0 < a →
      ∀ {c : (suspensionSpectrum Y y₀).StableHomotopyGroup k},
        a • stableHomotopyMap (suspensionMap (killInclusion Y y₀ i) (killInclusion_base Y y₀ i))
          k c = 0 → ∃ b, 0 < b ∧ b • c = 0
  | 0, _, a, ha, c, hc => ⟨a, ha, (congrArg (a • ·) ((congrArg (fun φ => stableHomotopyMap φ k c)
      (suspensionMap_id (Z := Y) (z₀ := y₀))).trans
        (congrFun (stableHomotopyMap_id _ k) c))).symm.trans hc⟩
  | i + 1, hi, a, ha, c, hc => by
    obtain ⟨e, he, hkill⟩ := exists_nsmul_stem_eq_zero
      (k := k - ((i + 1 : ℕ) : ℤ)) (by omega)
    have h : a • stableHomotopyMap (coneInclusion (loopsAttach _ (killStage Y y₀ i).2 (i + 1))
        SphereWedge.base (killStage Y y₀ i).2) k
          (stableHomotopyMap (suspensionMap (killInclusion Y y₀ i) (killInclusion_base Y y₀ i)) k
            c) = 0 :=
      (congrArg (a • ·) ((congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans
        (congrArg (fun φ => stableHomotopyMap φ k c) (suspensionMap_comp _ _ _ _)))).trans hc
    exact exists_nsmul_eq_zero_of_killStage i (by omega) (Nat.mul_pos he ha)
      (nsmul_eq_zero_of_cone _ rfl hkill h)

variable {Y y₀}

/-- A cell whose chain, taken `e` times, differs from a chain of the target by a spherical cycle
gives a relation for the class of its loop. -/
theorem nsmul_suspensionClass_eq_zero_of_fill {M e : ℕ} {S : Type}
    {φ : C(sphereWedge (M + 1) S, Y)} (hφ : φ SphereWedge.base = y₀) (α : S)
    (hd : ∃ d, singularBoundary Y (M + 1) d = e • MappingCone.attachChain φ y₀ α)
    {T : Type} {ψ : C(sphereWedge (M + 2) T, coneSpace φ SphereWedge.base y₀)}
    (hψ : ψ SphereWedge.base = coneBase φ SphereWedge.base y₀)
    (hkill : ∀ c, singularBoundary (coneSpace ψ SphereWedge.base
        (coneBase φ SphereWedge.base y₀)) (M + 1) c = 0 →
      ∃ w, singularBoundary _ (M + 2) w = c) :
    e • suspensionClass (k := ((M + 1 : ℕ) : ℤ)) (⟨φ.comp (wedgeCellLoop α).1,
      fun y hy => (congrArg φ ((wedgeCellLoop α).2 y hy)).trans hφ⟩ : Ω^ (Fin (M + 1)) Y y₀)
        rfl = 0 := by
  obtain ⟨d, hd⟩ := hd
  -- the cycle: the multiple of the cell, closed up in the target
  let z := e • MappingCone.cellChain φ y₀ α -
    pushChain (MappingCone.ofTarget φ SphereWedge.base y₀) (M + 2) d
  have hz : singularBoundary (coneSpace φ SphereWedge.base y₀) (M + 1) z = 0 := by
    rw [map_sub, map_nsmul, MappingCone.singularBoundary_cellChain, ← pushChain_singularBoundary,
      hd, map_nsmul, sub_self]
  obtain ⟨u, hu⟩ := MappingCone.exists_sub_boundary_mem_attachingChains hψ (c := z)
    (hkill _ (by rw [← pushChain_singularBoundary, hz, map_zero]))
  let comb := Finsupp.liftAddHom fun t : T => zmultiplesHom
    (singularChains (coneSpace φ SphereWedge.base y₀) (M + 2))
    (pushChain (extend (MappingCone.attachingLoop hψ t)) (M + 2) (cubeChain (M + 2)))
  obtain ⟨coeff, hcoeff⟩ := (AddSubgroup.closure_le (K := comb.range)).2
    (Set.range_subset_iff.2 fun t => ⟨Finsupp.single t 1, by simp [comb]⟩) hu
  -- read the relation at the centres of the cells
  let H : AddSubgroup (singularChains (SphereWedge (M + 2) Unit) (M + 2)) :=
    { carrier := {v | IsNullAway {centre (M + 2)} v}
      zero_mem' := isNullAway_of_mem (zero_mem _)
      add_mem' := IsNullAway.add
      neg_mem' := IsNullAway.neg }
  let G := fun t : T => MappingCone.attachingLoop hψ t
  let read := fun r : S => (QuotientAddGroup.mk' H).comp
    (pushChain (MappingCone.cellCollapse φ y₀ r) (M + 2))
  have hcol : ∀ r, (∑ t ∈ coeff.support, coeff t • QuotientAddGroup.mk' H
      (loopChain (MappingCone.cellCollapseLoop φ y₀ r (G t)))) =
        e • read r (MappingCone.cellChain φ y₀ α) := fun r => by
    have h₁ : read r (pushChain (MappingCone.ofTarget φ SphereWedge.base y₀) (M + 2) d) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (MappingCone.isNullAway_cellCollapse_target r d)
    have h₂ : read r (singularBoundary (coneSpace φ SphereWedge.base y₀) (M + 2) u) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨pushChain (MappingCone.cellCollapse φ y₀ r) (M + 3) u, by
        rw [pushChain_singularBoundary, sub_self]; exact zero_mem _⟩
    calc (∑ t ∈ coeff.support, coeff t • QuotientAddGroup.mk' H
          (loopChain (MappingCone.cellCollapseLoop φ y₀ r (G t))))
        = read r (coeff.sum fun t m =>
            m • pushChain (extend (G t)) (M + 2) (cubeChain (M + 2))) := by
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_zsmul]
          exact congrArg (coeff t • QuotientAddGroup.mk' H ·)
            (MappingCone.pushChain_cellCollapse_extend r _).symm
      _ = read r (z - singularBoundary _ (M + 2) u) := congrArg (read r) hcoeff
      _ = e • read r (MappingCone.cellChain φ y₀ α) := by
          rw [map_sub, h₂, sub_zero, map_sub, h₁, sub_zero, map_nsmul]
  rw [← natCast_zsmul]
  refine zsmul_attaching_eq_zero_of_degrees hφ α e coeff.support coeff G ?_ fun r hr => ?_
  · refine QuotientAddGroup.eq_iff_sub_mem.1
      (?_ : QuotientAddGroup.mk' H _ = QuotientAddGroup.mk' H _)
    rw [map_sum, natCast_zsmul, map_nsmul,
      ← MappingCone.pushChain_cellCollapse_cellChain (g := φ) (x₀ := y₀) α]
    simp only [map_zsmul]
    exact hcol α
  · refine (QuotientAddGroup.eq_zero_iff _).1 (?_ : QuotientAddGroup.mk' H _ = 0)
    rw [map_sum]
    simp only [map_zsmul]
    refine (hcol r).trans ?_
    rw [show read r (MappingCone.cellChain φ y₀ α) = 0 from (QuotientAddGroup.eq_zero_iff _).2
      (MappingCone.isNullAway_cellCollapse_cellChain hr.symm), nsmul_zero]

/-- **A loop whose chain is torsion in homology has a torsion stable class.** -/
theorem exists_nsmul_suspensionClass_eq_zero [PathConnectedSpace Y] {M : ℕ}
    (g : Ω^ (Fin (M + 2)) Y y₀) {e : ℕ} (he : 0 < e)
    (hg : ∃ d, singularBoundary Y (M + 2) d =
      e • pushChain (extend g) (M + 2) (cubeChain (M + 2))) :
    ∃ b, 0 < b ∧ b • suspensionClass (k := ((M + 2 : ℕ) : ℤ)) g rfl = 0 := by
  obtain ⟨d, hd⟩ := hg
  refine exists_nsmul_eq_zero_of_killStage Y y₀ (M + 1) (by push_cast; omega) he ?_
  rw [stableHomotopyMap_suspensionClass]
  have := pathConnectedSpace_killStage Y y₀ (M + 1)
  have hlow := subsingleton_homotopyGroup_killStage Y y₀ (M + 1)
  let ι := killInclusion Y y₀ (M + 1)
  let Z := killStage Y y₀ (M + 1)
  let g' : Ω^ (Fin (M + 2)) Z.1 Z.2 := ⟨ι.comp g.1,
    fun y hy => (congrArg ι (g.2 y hy)).trans (killInclusion_base Y y₀ (M + 1))⟩
  let φ := loopsAttach Z.1 Z.2 (M + 2)
  let ψ := loopsAttach (coneSpace φ SphereWedge.base Z.2) (coneBase φ SphereWedge.base Z.2) (M + 3)
  have hφ : φ SphereWedge.base = Z.2 := rfl
  have hψ : ψ SphereWedge.base = coneBase φ SphereWedge.base Z.2 := rfl
  have : PathConnectedSpace (coneSpace φ SphereWedge.base Z.2) :=
    MappingCone.pathConnectedSpace (g := φ) hφ
  have hmid : ∀ p, 0 < p → p ≤ M + 2 → Subsingleton
      (π_ p (coneSpace φ SphereWedge.base Z.2) (coneBase φ SphereWedge.base Z.2)) :=
    fun p hp hp' => by
    rcases hp'.lt_or_eq with h | rfl
    · exact MappingCone.subsingleton_homotopyGroup (g := φ) hφ h.le (hlow p hp (by omega))
    · exact MappingCone.subsingleton_homotopyGroup_of_attaches (g := φ) hφ
        fun l => ⟨l, fun _ => rfl⟩
  have : PathConnectedSpace (coneSpace ψ SphereWedge.base (coneBase φ SphereWedge.base Z.2)) :=
    MappingCone.pathConnectedSpace (g := ψ) hψ
  obtain ⟨w, hw⟩ := MappingCone.exists_boundary_eq_const (M := M + 1) Z.2
  refine nsmul_suspensionClass_eq_zero_of_fill (M := M + 1) hφ g'
    ⟨e • w - pushChain ι (M + 3) d, ?_⟩ hψ fun c hc =>
      exists_boundary_eq_of_homotopy_trivial (coneBase ψ SphereWedge.base _) (fun p hp hp' => ?_) hc
  · rw [map_sub, map_nsmul, hw, ← pushChain_singularBoundary, hd, map_nsmul, ← nsmul_sub,
      MappingCone.attachChain, ← pushChain_comp]
    rfl
  · rcases hp'.lt_or_eq with h | rfl
    · exact MappingCone.subsingleton_homotopyGroup (g := ψ) hψ h.le (hmid p hp (by omega))
    · exact MappingCone.subsingleton_homotopyGroup_of_attaches (g := ψ) hψ
        fun l => ⟨l, fun _ => rfl⟩

end StableMappingClass
