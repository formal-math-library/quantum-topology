/-
The length metric near a point of a cube complex.
-/
import Canon.Lemmas.RefinedNotions.CubeMetric.LengthSpace
import Canon.Lemmas.Topology.CubeComplex.CATZero.Cocycle

/-!
# The length metric near a point

A point close to `x` in the length metric lies in a cube as far from a preimage of `x`.  So pushing
the points away from the centres of their cubes is continuous from the length metric to the topology
of the complex, which may be finer, and the complex is contractible as soon as it is so with the
length metric.

## Main results

* `RefinedNotions.CubeMetric.exists_near_of_chain`: short chains stay near a point.
* `RefinedNotions.CubeMetric.contractibleSpace_of_lengthSpace`
-/

open Set Metric CubeComplex

universe u

namespace RefinedNotions.CubeMetric

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- A property of a point near `x` and of the preimage of `x` next to it in a cube does not depend
on the cube if it agrees on the faces. -/
theorem exists_near_of_map_eq {x : X} {P : ∀ {n : ℕ}, K.cell n → Cube n → Cube n → Prop}
    (hface : ∀ {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} {q z : Cube m},
      K.IsFace e φ e' → (P e (φ.apply q) (φ.apply z) ↔ P e' q z))
    {m n : ℕ} {e : K.cell m} {e' : K.cell n} {q z : Cube m} {z' : Cube n} (h : K.Near x e z q)
    (hP : P e q z) (he : K.map e z = K.map e' z') : ∃ q', K.Near x e' z' q' ∧ P e' q' z' := by
  obtain ⟨f, hf⟩ := exists_function (K := K) (fun e z => ∃ q, K.Near x e z q ∧ P e q z)
    fun {m n e φ e'} hφ w => propext ⟨fun ⟨q, hq, hP⟩ => by
      obtain ⟨h₁, h₂⟩ := hq.pull hφ
      rw [← h₁] at hP
      exact ⟨_, h₂, (hface hφ).1 hP⟩,
    fun ⟨q, hq, hP⟩ => ⟨φ.apply q, hq.push hφ, (hface hφ).2 hP⟩⟩
  rw [← hf, ← he, hf]
  exact ⟨q, h, hP⟩

/-- **A short chain stays near a point.**  Let a property of a point near `x` and a number agree on
the faces, persist along a piece when the number grows by its length, and bound the distance
from `x`.  Then it persists along short chains. -/
theorem exists_near_of_chain {x : X} {r : ℝ}
    {P : ∀ {n : ℕ}, K.cell n → Cube n → Cube n → ℝ → Prop}
    (hface : ∀ {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} {q z : Cube m} {L : ℝ},
      K.IsFace e φ e' → (P e (φ.apply q) (φ.apply z) L ↔ P e' q z L))
    (hstep : ∀ {n : ℕ} {e : K.cell n} {q z z' : Cube n} {L : ℝ}, P e q z L →
      P e q z' (L + cubeDist z z'))
    (hrad : ∀ {n : ℕ} {e : K.cell n} {q z : Cube n} {L : ℝ}, P e q z L → cubeDist z q ≤ r + L)
    {y y' : X} {L : ℝ} (hL : Glued.Chain (cubeMap K) y y' L) (hr : r + L < K.mesh x) {n : ℕ}
    {e : K.cell n} {q z : Cube n} (hy : K.map e z = y) (hq : K.Near x e z q) (h₀ : P e q z 0)
    {m : ℕ} {e' : K.cell m} {z' : Cube m} (hy' : K.map e' z' = y') :
    ∃ q', K.Near x e' z' q' ∧ P e' q' z' L := by
  have key : ∀ {L : ℝ} {m n : ℕ} {e : K.cell m} {e' : K.cell n} {q z : Cube m} {z' : Cube n},
      K.Near x e z q → P e q z L → K.map e z = K.map e' z' →
        ∃ q', K.Near x e' z' q' ∧ P e' q' z' L := fun {L} =>
    exists_near_of_map_eq (P := fun e q z => P e q z L) hface
  induction hL generalizing m with
  | refl => exact key hq h₀ (hy.trans hy'.symm)
  | step i p p' h ih =>
    obtain ⟨q₁, hq₁, hP⟩ := ih (by linarith [dist_nonneg (x := p) (y := p')]) (e' := i.2)
      (z' := p.ofLp) rfl
    have hP' := hstep (z' := p'.ofLp) hP
    exact key (e := i.2) (q := q₁) ⟨hq₁.1, fun j =>
      (abs_sub_le_cubeDist _ _ j).trans_lt ((hrad hP').trans_lt hr)⟩ hP' hy'.symm

/-- A point close to `x` lies in a cube as far from a preimage of `x`. -/
theorem exists_near_of_edist_lt {x y : LengthSpace K} {r : ℝ} (h : edist x y < ENNReal.ofReal r)
    (hr : r ≤ K.mesh x) {n : ℕ} {e : K.cell n} {z : Cube n} (hy : K.map e z = y) :
    ∃ q, K.Near x e z q ∧ cubeDist z q < r := by
  obtain ⟨L, hL, hxy⟩ := exists_chain_of_edist_lt h
  obtain ⟨m, e₀, q₀, -, rfl⟩ := K.exists_interior x
  obtain ⟨q, hq, hd⟩ := exists_near_of_chain (r := 0) (P := fun e q z L => cubeDist z q ≤ L)
    (fun _ => by rw [cubeDist_apply]) (fun {n e q z z' L} h => by
      linarith [cubeDist_triangle z' z q, cubeDist_comm z z']) (fun h => by rwa [zero_add]) hxy
    (by linarith) rfl (Cocycle.near_self e₀ q₀) (cubeDist_self _).le hy
  exact ⟨q, hq, hd.trans_lt hL⟩

/-- A function on a complex is continuous when it is so on the cubes. -/
theorem continuous_of_cubes (K : CubeComplex X) {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (h : ∀ {n : ℕ} (e : K.cell n), Continuous fun z => f (K.map e z)) : Continuous f :=
  continuous_iff_isClosed.2 fun _ hs => K.isClosed_of_preimage _ fun _ e => hs.preimage (h e)

/-- The length metric is continuous. -/
theorem continuous_toLengthSpace (K : CubeComplex X) :
    Continuous (X := X) (Y := LengthSpace K) id :=
  continuous_of_cubes K fun {n} e => (LipschitzWith.continuous (K := 1) (f := cubeMap K ⟨n, e⟩)
    fun z w => by
      rw [ENNReal.coe_one, one_mul, edist_dist z]
      exact edist_map_le e z.ofLp w.ofLp).comp (PiLp.continuous_toLp 2 _)

/-- At time `t` the points of the interval have moved away from its middle; at time `1` those close
to an end have arrived there. -/
noncomputable def spread (t s : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one ((s : ℝ) + t * (s - 1 / 2))

theorem continuous_spread : Continuous fun p : unitInterval × unitInterval => spread p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem spread_turn (t s : unitInterval) (b : Bool) :
    spread t (turn b s) = turn b (spread t s) := by
  cases b
  · rfl
  · rw [turn, turn, if_pos rfl, if_pos rfl, spread, spread, unitInterval.symm_projIcc,
      unitInterval.coe_symm_eq]
    congr 1
    ring

theorem spread_endPoint (t : unitInterval) (b : Bool) : spread t (endPoint b) = endPoint b := by
  have h : spread t 0 = 0 := projIcc_eq_zero.2 (by
    rw [Icc.coe_zero]
    linarith [t.2.1])
  have := spread_turn t 0 b
  cases b
  · exact h
  · simpa [h, turn, endPoint] using this

theorem spread_one {s : unitInterval} {b : Bool} (h : |(s : ℝ) - endPoint b| < 1 / 4) :
    spread 1 s = endPoint b := by
  cases b
  · exact projIcc_eq_zero.2 (by
      simp [endPoint] at h
      rw [Icc.coe_one]
      linarith [le_abs_self (s : ℝ)])
  · exact projIcc_eq_one.2 (by
      simp [endPoint] at h
      rw [Icc.coe_one]
      linarith [neg_abs_le ((s : ℝ) - 1)])

theorem apply_spread {m n : ℕ} (φ : Subcube m n) (t : unitInterval) (w : Cube m) :
    φ.apply (fun i => spread t (w i)) = fun j => spread t (φ.apply w j) := by
  funext j
  by_cases hj : j ∈ range φ.free
  · obtain ⟨i, rfl⟩ := hj
    rw [φ.apply_free, φ.apply_free, spread_turn]
  · rw [φ.apply_fixed _ hj, φ.apply_fixed _ hj, spread_endPoint]

/-- **A complex that is contractible with the length metric** is contractible. -/
theorem contractibleSpace_of_lengthSpace [ContractibleSpace (LengthSpace K)] :
    ContractibleSpace X := by
  let G {n : ℕ} (e : K.cell n) : C(Cube n × unitInterval, X) :=
    ⟨fun p => K.map e fun i => spread p.2 (p.1 i), (K.map e).continuous.comp <|
      continuous_pi fun i => continuous_spread.comp <|
        continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)⟩
  obtain ⟨F, hF⟩ := exists_function (K := K) (fun e z => (G e).curry z)
    fun {m n e φ e'} hφ w => ContinuousMap.ext fun t => by
      change K.map e (fun j => spread t (φ.apply w j)) = K.map e' fun i => spread t (w i)
      rw [← hφ, apply_spread]
  have hFt : ∀ {n : ℕ} (e : K.cell n) (z : Cube n) (t : unitInterval),
      F (K.map e z) t = K.map e fun i => spread t (z i) := fun e z t => by rw [hF]; rfl
  have hFc : Continuous F := continuous_of_cubes K fun e => by
    simp only [hF]
    exact (G e).curry.continuous
  -- near a point everything is pushed into the cube of the point
  have hΘ : Continuous (X := LengthSpace K) (Y := X) fun x => F x 1 := by
    refine continuous_def.2 fun U hU => EMetric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨m, e₀, q₀, hq₀, rfl⟩ := K.exists_interior x
    have hV : IsOpen {w : Cube m | K.map e₀ (fun i => spread 1 (w i)) ∈ U} :=
      hU.preimage ((K.map e₀).continuous.comp (continuous_pi fun i => continuous_spread.comp <|
        continuous_const.prodMk (continuous_apply i)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV q₀ (by rwa [mem_ofPred_eq, ← hFt])
    refine ⟨ENNReal.ofReal (min (K.mesh (K.map e₀ q₀)) (min (1 / 4) ε)), ENNReal.ofReal_pos.2 <|
      lt_min (K.exists_mesh _).choose_spec.1 (lt_min (by norm_num) hε), fun y hy => ?_⟩
    obtain ⟨n, e, z, -, rfl⟩ := K.exists_interior y
    obtain ⟨q, hq, hd⟩ := exists_near_of_edist_lt (mem_eball'.1 hy) (min_le_left _ _) rfl
    have hzq : ∀ j, |(z j : ℝ) - q j| < min (1 / 4) ε := fun j =>
      ((abs_sub_le_cubeDist z q j).trans_lt hd).trans_le (min_le_right _ _)
    obtain ⟨k, φ, e₁, w, hw, rfl, hφ⟩ := K.exists_rep e q
    have h := K.eq_of_interior_eq hw hq₀ (by rw [← hφ, hq.1])
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hz : (fun j => spread 1 (z j)) = φ.apply fun i => spread 1 (φ.pull z i) := by
      rw [apply_spread]
      funext j
      by_cases hj : j ∈ range φ.free
      · obtain ⟨i, rfl⟩ := hj
        rw [φ.apply_free, Subcube.pull, turn_turn]
      · have := hzq j
        rw [φ.apply_fixed _ hj] at this
        rw [φ.apply_fixed _ hj, spread_endPoint, spread_one (this.trans_le (min_le_left _ _))]
    change F (K.map e z) 1 ∈ U
    rw [hFt, hz, hφ]
    refine hball ((dist_pi_lt_iff hε).2 fun i => ?_)
    have := hzq (φ.free i)
    rw [φ.apply_free, ← abs_turn_sub (φ.flip i), turn_turn] at this
    exact this.trans_le (min_le_right _ _)
  let Θ : C(LengthSpace K, X) := ⟨fun x => F x 1, hΘ⟩
  let ι : C(X, LengthSpace K) := ⟨id, continuous_toLengthSpace K⟩
  have hnull : (Θ.comp ι).Nullhomotopic :=
    ((id_nullhomotopic (LengthSpace K)).comp_left ι).comp_right Θ
  have hhom : (ContinuousMap.id X).Homotopic (Θ.comp ι) :=
    ⟨⟨⟨fun p => F p.2 p.1, by fun_prop⟩, fun x => ?_, fun x => rfl⟩⟩
  · exact (contractible_iff_id_nullhomotopic X).2 (hnull.imp fun y h => hhom.trans h)
  · obtain ⟨n, e, z, -, rfl⟩ := K.exists_interior x
    simp [hFt, spread]

end RefinedNotions.CubeMetric
