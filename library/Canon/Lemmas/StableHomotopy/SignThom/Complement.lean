import Canon.AlgebraicTopology.StableHomotopy.EquivariantThom
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity
import Canon.Lemmas.Topology.RealInfinityIncl

/-!
# The complement of a line

The vectors of `ℝ^{n+1}` orthogonal to a line form a plane of dimension `n`, a point of `BO(n)`.
Its image in `BO` does not depend on `n`, when a new coordinate is put before the others.  So the
lines of `ℝ^∞` have complements in `BO`.

## Main definitions

* `GSpectrum.SignThom.hyperplane`: the vectors orthogonal to a vector.
* `GSpectrum.SignThom.lineComplement`: the complement of a line, as a map from `BO(1)` to `BO`.

## Main results

* `GSpectrum.SignThom.lineComplement_eq`: its values.
-/

open Topology Grassmannian VirtualBundleTower Matrix RealInfty

noncomputable section

namespace GSpectrum.SignThom

variable {n : ℕ}

/-- The first unit vector. -/
theorem incl_single_zero (k : ℕ) :
    RealInfty.incl (k + 1) (Pi.single 0 1) = RealInfinity.unitVector 0 :=
  Finsupp.ext fun i => by
    refine (incl_apply_eq_dite _ _ i).trans (Eq.trans ?_ (Finsupp.single_apply (a := 0)).symm)
    rcases i with _ | i <;> simp [Fin.ext_iff]

/-- A new coordinate before the others. -/
theorem shiftUp_incl (k : ℕ) (v : Fin k → ℝ) :
    RealInfinity.shiftUp (RealInfty.incl k v) = RealInfty.incl (k + 1) (vecCons 0 v) :=
  Finsupp.ext fun i => by
    refine Eq.trans ?_ (incl_apply_eq_dite _ _ i).symm
    rcases i with _ | i
    · refine (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => Nat.succ_ne_zero i hi).trans ?_
      simp
    · refine (Finsupp.mapDomain_apply Nat.succ_injective _ i).trans
        ((incl_apply_eq_dite k v i).trans ?_)
      simp

/-- A plane inside another of the same dimension is equal to it. -/
theorem eq_of_le {X Y : BO n} (h : X.1 ≤ Y.1) : X = Y := by
  have := BO.finiteDimensional Y
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq h
    ((BO.finrank_eq X).trans (BO.finrank_eq Y).symm))

/-- The hyperplane of the vectors of `ℝ^{n+1} ⊂ ℝ^∞` orthogonal to `y ≠ 0`. -/
def hyperplane (y : {y : Fin (n + 1) → ℝ // y ≠ 0}) : BO n :=
  ⟨(LinearMap.ker (dotProductBilin ℝ ℝ y.1)).map (RealInfty.incl (n + 1)), by
    have h : dotProductBilin ℝ ℝ y.1 ≠ 0 := fun h => y.2 (dotProduct_self_eq_zero.1
      (DFunLike.congr_fun h y.1))
    have h' := Module.Dual.finrank_ker_add_one_of_ne_zero h
    rw [Module.finrank_fin_fun, Nat.add_right_cancel_iff] at h'
    exact (rank_map_eq (injective_incl _) _).trans (by rw [← Module.finrank_eq_rank, h'])⟩

/-- The vectors of the hyperplane. -/
theorem incl_mem_hyperplane {y : {y : Fin (n + 1) → ℝ // y ≠ 0}} {v : Fin (n + 1) → ℝ}
    (h : y.1 ⬝ᵥ v = 0) : RealInfty.incl (n + 1) v ∈ (hyperplane y).1 :=
  Submodule.mem_map_of_mem h

/-- A basis of the hyperplane of `y`, where the coordinate `y j` is not zero. -/
def hyperplaneFrame (j : Fin (n + 1)) (y : {y : Fin (n + 1) → ℝ // y ≠ 0}) :
    StiefelManifold ℝ RealInfinity n :=
  ⟨fun i => RealInfty.incl (n + 1)
      (Pi.single (j.succAbove i) 1 - (y.1 (j.succAbove i) / y.1 j) • Pi.single j 1), by
    have h : LinearMap.funLeft ℝ ℝ j.succAbove ∘ (fun i => Pi.single (j.succAbove i) 1 -
        (y.1 (j.succAbove i) / y.1 j) • Pi.single j 1) = Pi.basisFun ℝ (Fin n) := by
      ext i k
      simp [LinearMap.funLeft, Pi.single_apply]
    exact (LinearIndependent.of_comp _ (h ▸ (Pi.basisFun ℝ (Fin n)).linearIndependent)).map' _
      (LinearMap.ker_eq_bot.2 (injective_incl _))⟩

/-- The basis depends continuously on `y`. -/
theorem continuousAt_hyperplaneFrame (j : Fin (n + 1)) {y : {y : Fin (n + 1) → ℝ // y ≠ 0}}
    (hj : y.1 j ≠ 0) : ContinuousAt (hyperplaneFrame j) y := by
  have hc : ∀ i, ContinuousAt (fun y : {y : Fin (n + 1) → ℝ // y ≠ 0} => y.1 i) y := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).continuousAt
  refine IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_pi.2 fun i => ?_)
  refine (LinearMap.continuous_on_pi (RealInfty.incl (n + 1))).continuousAt.comp ?_
  exact continuousAt_const.sub (((hc _).div (hc j) hj).smul continuousAt_const)

/-- The basis spans the hyperplane. -/
theorem span_hyperplaneFrame (j : Fin (n + 1)) {y : {y : Fin (n + 1) → ℝ // y ≠ 0}}
    (hj : y.1 j ≠ 0) : (hyperplaneFrame j y).span = hyperplane y :=
  eq_of_le <| Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact incl_mem_hyperplane (by simp [dotProduct_sub, hj])

/-- The hyperplane depends continuously on `y`. -/
theorem continuous_hyperplane : Continuous (hyperplane (n := n)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y.2
  refine ContinuousAt.congr (f := StiefelManifold.span ∘ hyperplaneFrame j)
    (continuous_coinduced_rng.continuousAt.comp (continuousAt_hyperplaneFrame j hj)) ?_
  filter_upwards [((continuous_apply j).comp continuous_subtype_val).continuousAt.eventually_ne hj]
    with z hz using span_hyperplaneFrame j hz

/-- The hyperplane of `(0, y)` is that of `y` with a new dimension. -/
theorem stabilize_hyperplane (y : {y : Fin (n + 1) → ℝ // y ≠ 0}) :
    stabilize (hyperplane y) = hyperplane ⟨vecCons 0 y.1, fun h => y.2 (by
      ext i; simpa using congrFun h i.succ)⟩ := by
  refine eq_of_le (sup_le ?_ ?_)
  · rw [Submodule.span_singleton_le_iff_mem, ← incl_single_zero]
    exact incl_mem_hyperplane (by simp)
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [shiftUp_incl]
    exact incl_mem_hyperplane (by simpa using hv)

/-- The class of the hyperplane in `BO` does not change with a new coordinate. -/
theorem ofBO_hyperplane_vecCons (y : {y : Fin (n + 1) → ℝ // y ≠ 0}) (h : vecCons 0 y.1 ≠ 0) :
    ofBO (n + 1) (hyperplane ⟨vecCons 0 y.1, h⟩) = ofBO n (hyperplane y) := by
  rw [← stabilize_hyperplane]
  exact (Quot.sound ⟨n, _, rfl, rfl⟩).symm

/-- The class of the hyperplane in `BO` depends only on the line of the vector. -/
theorem ofBO_hyperplane_eq_of_le {m : ℕ} (hmn : m ≤ n) (y : {y : Fin (m + 1) → ℝ // y ≠ 0})
    (z : {y : Fin (n + 1) → ℝ // y ≠ 0}) {c : ℝ} (hc : c ≠ 0)
    (h : RealInfty.incl (n + 1) (z.1 ∘ Fin.rev) = c • RealInfty.incl (m + 1) (y.1 ∘ Fin.rev)) :
    ofBO n (hyperplane z) = ofBO m (hyperplane y) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [← map_smul] at h
    have h' : z.1 = c • y.1 := funext fun i => by
      simpa using congrFun (injective_incl _ h) i.rev
    congr 1
    refine eq_of_le ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : z.1 ⬝ᵥ v = 0 := hv
    exact incl_mem_hyperplane (by simpa [h', hc] using hv')
  | succ n hmn ih =>
    obtain ⟨z, hz⟩ := z
    have h0 : z 0 = 0 := by
      have h' := congrArg (fun x : RealInfty => x (n + 1)) h
      simp only [RealInfinity.smul_apply', incl_apply_eq_dite] at h'
      rw [dif_pos (by omega), dif_neg (by omega), mul_zero] at h'
      exact (congrArg z (Fin.rev_last _)).symm.trans h'
    obtain ⟨w, rfl⟩ : ∃ w, z = vecCons 0 w :=
      ⟨vecTail z, by rw [← h0]; exact (cons_head_tail z).symm⟩
    have hw : w ≠ 0 := fun hw => hz (by rw [hw]; simp)
    rw [ofBO_hyperplane_vecCons ⟨w, hw⟩ hz]
    refine ih ⟨w, hw⟩ (Eq.trans (RealInfinity.ext' fun i => ?_) h)
    rw [incl_apply_eq_dite, incl_apply_eq_dite]
    rcases lt_trichotomy i (n + 1) with hi | rfl | hi
    · rw [dif_pos hi, dif_pos (by omega)]
      exact (congrArg (vecCons 0 w) (Fin.rev_castSucc ⟨i, hi⟩)).symm
    · rw [dif_neg (by omega), dif_pos (by omega)]
      exact (congrArg (vecCons 0 w) (Fin.rev_last _)).symm
    · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The line of a frame with one vector. -/
theorem span_eq_singleton (v : StiefelManifold ℝ RealInfinity 1) : v.span.1 = ℝ ∙ v.1 0 :=
  congrArg (Submodule.span ℝ) (Set.range_unique (f := v.1))

/-- Every line has a complement in `BO`. -/
theorem exists_lineComplement (L : BO 1) : ∃ c : StableGrassmannian,
    ∀ (n : ℕ) (y : {y : Fin (n + 1) → ℝ // y ≠ 0}),
      L.1 = ℝ ∙ (RealInfty.incl (n + 1) (y.1 ∘ Fin.rev) : RealInfinity) →
        c = ofBO n (hyperplane y) := by
  obtain ⟨v, rfl⟩ := BO.span_surjective L
  obtain ⟨k, hk⟩ := RealInfinity.exists_mem_stage (v.1 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin (k + 1) → ℝ, RealInfty.incl (k + 1) x = v.1 0 :=
    ⟨fun i => v.1 0 i, RealInfinity.ext' fun i => by
      rw [incl_apply_eq_dite]
      split_ifs with h
      · rfl
      · exact (hk i (by omega)).symm⟩
  have hx0 : x ∘ Fin.rev ≠ 0 := fun h => v.2.ne_zero 0 (by
    rw [← hx, show x = 0 from funext fun i => by simpa using congrFun h i.rev, map_zero])
  have hxx : (x ∘ Fin.rev) ∘ Fin.rev = x := funext fun i => by simp
  refine ⟨ofBO k (hyperplane ⟨_, hx0⟩), fun n y hy => ?_⟩
  rw [span_eq_singleton, ← hx, Submodule.span_singleton_eq_span_singleton] at hy
  obtain ⟨a, ha⟩ := hy
  rcases le_total k n with h | h
  · exact (ofBO_hyperplane_eq_of_le h ⟨_, hx0⟩ y a.ne_zero (by rw [hxx, ← ha]; rfl)).symm
  · refine ofBO_hyperplane_eq_of_le h y ⟨_, hx0⟩ a⁻¹.ne_zero ?_
    rw [hxx, ← ha]
    exact (inv_smul_smul a _).symm

/-- The complements of the lines. -/
def lineComplement : C(BO 1, StableGrassmannian) where
  toFun L := (exists_lineComplement L).choose
  continuous_toFun := by
    refine continuous_coinduced_dom.2 (continuous_def.2 fun U hU => ?_)
    set T : Set (StiefelManifold ℝ RealInfinity 1) :=
      ((fun L => (exists_lineComplement L).choose) ∘ StiefelManifold.span) ⁻¹' U
    have hinj : Function.Injective fun v : StiefelManifold ℝ RealInfinity 1 => v.1 0 :=
      fun v w h => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    rw [← hinj.preimage_image T]
    refine IsOpen.preimage ((continuous_apply 0).comp continuous_subtype_val) ?_
    -- open in every `ℝᵏ`
    refine isOpen_iSup_iff.2 fun k => isOpen_coinduced.2 ?_
    rcases k with _ | n
    · exact isOpen_discrete _
    have hr : ∀ x : {x : Fin (n + 1) → ℝ // x ≠ 0}, x.1 ∘ Fin.rev ≠ 0 := fun x h =>
      x.2 (funext fun i => by simpa using congrFun h i.rev)
    have hc : Continuous fun x : {x : Fin (n + 1) → ℝ // x ≠ 0} =>
        ofBO n (hyperplane ⟨x.1 ∘ Fin.rev, hr x⟩) :=
      (ofBO n).continuous.comp (continuous_hyperplane.comp (Continuous.subtype_mk
        (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val) _))
    convert isOpen_ne.isOpenMap_subtype_val _ (hU.preimage hc)
    have key : ∀ (v : StiefelManifold ℝ RealInfinity 1) (x : {x : Fin (n + 1) → ℝ // x ≠ 0}),
        RealInfty.incl (n + 1) x.1 = v.1 0 →
          (exists_lineComplement v.span).choose = ofBO n (hyperplane ⟨x.1 ∘ Fin.rev, hr x⟩) :=
      fun v x hx => (exists_lineComplement v.span).choose_spec n _ (by
        rw [span_eq_singleton, ← hx]
        congr 3
        ext i
        simp)
    ext x
    constructor
    · rintro ⟨v, hv, hx⟩
      have hx0 : x ≠ 0 := fun h => v.2.ne_zero 0 (hx.trans (by rw [h]; exact map_zero _))
      exact ⟨⟨x, hx0⟩, by rw [Set.mem_preimage, ← key v ⟨x, hx0⟩ hx.symm]; exact hv, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx0 : (RealInfty.incl (n + 1) x.1 : RealInfinity) ≠ 0 := fun h =>
        x.2 (injective_incl _ (h.trans (map_zero _).symm))
      let v : StiefelManifold ℝ RealInfinity 1 :=
        ⟨fun _ => RealInfty.incl (n + 1) x.1, linearIndependent_unique_iff.2 hx0⟩
      exact ⟨v, by rw [Set.mem_preimage, ← key v x rfl] at hx; exact hx, rfl⟩

/-- The complement of the line of a vector of `ℝ^{n+1}` is the class of its hyperplane, with the
coordinates in reversed order. -/
theorem lineComplement_eq (y : {y : Fin (n + 1) → ℝ // y ≠ 0}) {L : BO 1}
    (hL : L.1 = ℝ ∙ (RealInfty.incl (n + 1) (y.1 ∘ Fin.rev) : RealInfinity)) :
    lineComplement L = ofBO n (hyperplane y) :=
  (exists_lineComplement L).choose_spec n y hL

end GSpectrum.SignThom
