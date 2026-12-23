import Canon.CategoryTheory.Tricategory.ProgressiveDiagram
import Canon.Lemmas.Tricategory.CubeSlab
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Examples of progressive diagrams

* `ProgressiveModels.whole n`: the cube as a single stratum.
* `ProgressiveModels.split n c`: the cube cut by the hyperplane `x₀ = c`.
* `ProgressiveModels.puncture n c`: the cube with one interior vertex.
* `ProgressiveModels.trivial`, `ProgressiveModels.wall`, `ProgressiveModels.point`: the progressive
  3d diagrams they give.
-/

open CategoryTheory CubeSlab
open scoped ContDiff

noncomputable section

namespace ProgressiveModels

theorem eq_of_subsingleton {m : ℕ} (h : m = 0) (v w : Fin m → ℝ) : v = w := by
  subst h
  exact Subsingleton.elim _ _

/-- The inclusion of the cube in `ℝⁿ` reflects equality. -/
theorem coe_inj {n : ℕ} {p q : Fin n → unitInterval}
    (h : (fun k => (p k : ℝ)) = fun k => (q k : ℝ)) : p = q :=
  funext fun k => Subtype.ext (congrFun h k)

/-- An interior value of a coordinate is neither `0` nor `1`. -/
theorem ne_endpoints {c t : unitInterval} (h₀ : c ≠ 0) (h₁ : c ≠ 1) (ht : t = c) :
    ¬(t = 0 ∨ t = 1) :=
  fun h => h.elim (fun e => h₀ (ht.symm.trans e)) fun e => h₁ (ht.symm.trans e)

/-- An open subset of the cube is presented near each of its points by the empty system of
equations. -/
theorem openEquation {n : ℕ} {s : Set (Fin n → unitInterval)} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hs : ∀ q : Fin n → unitInterval, (fun k => (q k : ℝ)) ∈ U → q ∈ s)
    {p : Fin n → unitInterval} (hp : (fun k => (p k : ℝ)) ∈ U) :
    IsSubmanifoldEquation s n p U fun _ _ => 0 :=
  ⟨hU, hp, contDiffOn_const,
    fun _ _ w => ⟨0, eq_of_subsingleton (Nat.sub_self n) _ w, fun _ _ => rfl⟩,
    fun q hq => iff_of_true (hs q hq) rfl⟩

/-- The cube as a single stratum. -/
@[reducible] def whole (n : ℕ) : CubeStratification n where
  ι := Unit
  stratum _ := Set.univ
  dim _ := n
  dim_le _ := le_rfl
  isConnected _ := isConnected_univ
  pairwise_disjoint i j h := (h (Subsingleton.elim i j)).elim
  iUnion_eq := Set.iUnion_const _
  closure_eq i :=
    ⟨Set.univ, by simp [Set.iUnion_const], fun j _ h => (h (Subsingleton.elim j i)).elim⟩
  exists_equation _ _ _ :=
    ⟨Set.univ, _, openEquation isOpen_univ (fun _ _ => trivial) trivial⟩

theorem whole_isProgressive (n : ℕ) : (whole n).IsProgressive := by
  refine ⟨fun i p _ => ?_, fun i p _ =>
    ⟨Set.univ, _, openEquation isOpen_univ (fun _ _ => trivial) trivial,
      fun v _ hv => funext fun k => hv k (by simp)⟩⟩
  simp

theorem ofDim_whole (n j : ℕ) : (whole n).ofDim j = {_q | n = j} := by
  ext q
  simp [CubeStratification.ofDim, whole]

/-- The strata of the cube cut by the hyperplane `x₀ = c`. -/
def splitStratum (n : ℕ) (c : unitInterval) : Fin 3 → Set (Fin (n + 1) → unitInterval)
  | 0 => {p | p 0 ∈ Set.Iio c}
  | 1 => {p | p 0 ∈ ({c} : Set unitInterval)}
  | 2 => {p | p 0 ∈ Set.Ioi c}

/-- Their dimensions. -/
def splitDim (n : ℕ) : Fin 3 → ℕ
  | 0 => n + 1
  | 1 => n
  | 2 => n + 1

theorem fderiv_wallEquation (n : ℕ) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun v (_ : Fin (n + 1 - n)) => v 0 - c) x =
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0 :=
  HasFDerivAt.fderiv (hasFDerivAt_pi'' fun _ => (hasFDerivAt_apply 0 x).sub_const c)

/-- The hyperplane `x₀ = c` is presented by the equation `x₀ - c`. -/
theorem wallEquation {n : ℕ} {c : unitInterval} {p : Fin (n + 1) → unitInterval}
    (hp : ¬(p 0 = 0 ∨ p 0 = 1)) :
    IsSubmanifoldEquation (splitStratum n c 1) n p Set.univ fun v _ => v 0 - (c : ℝ) := by
  refine ⟨isOpen_univ, trivial,
    (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ 0).sub contDiff_const).contDiffOn,
    fun x _ w => ?_, fun q _ => ?_⟩
  · refine ⟨Pi.single 0 (w ⟨0, by omega⟩), ?_, fun k hk =>
      Pi.single_eq_of_ne (fun e => hp (by subst e; exact hk)) _⟩
    rw [fderiv_wallEquation]
    funext k
    exact (Pi.single_eq_same (M := fun _ : Fin (n + 1) => ℝ) 0 _).trans
      (congrArg w (Fin.ext (by omega)))
  · constructor
    · intro (h : q 0 = c)
      funext k
      simp [h]
    · intro h
      have := congrFun h ⟨0, by omega⟩
      exact Subtype.ext (sub_eq_zero.1 this)

/-- The cube cut by the hyperplane `x₀ = c`, for `0 < c < 1`. -/
@[reducible] def split (n : ℕ) (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    CubeStratification (n + 1) where
  ι := Fin 3
  stratum := splitStratum n c
  dim := splitDim n
  dim_le i := by fin_cases i <;> simp [splitDim]
  isConnected i := by
    fin_cases i
    · exact isConnected_slab 0 (isConnected_of_ordConnected Set.ordConnected_Iio
        ⟨0, unitInterval.pos_iff_ne_zero.2 h₀⟩)
    · exact isConnected_slab 0 isConnected_singleton
    · exact isConnected_slab 0 (isConnected_of_ordConnected Set.ordConnected_Ioi
        ⟨1, unitInterval.lt_one_iff_ne_one.2 h₁⟩)
  pairwise_disjoint i j h := by
    rw [Function.onFun, Set.disjoint_left]
    intro p hi hj
    fin_cases i <;> fin_cases j <;> simp_all [splitStratum] <;> exact lt_asymm hi hj
  iUnion_eq := by
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    rcases lt_trichotomy (p 0) c with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  closure_eq i := by
    fin_cases i
    · refine ⟨{0, 1}, ?_, fun j hj h => ?_⟩
      · show closure {p : Fin (n + 1) → unitInterval | p 0 ∈ Set.Iio c} = _
        rw [closure_slab, closure_Iio' (α := unitInterval) ⟨0, unitInterval.pos_iff_ne_zero.2 h₀⟩]
        ext p
        simp [splitStratum, le_iff_lt_or_eq]
      · rcases hj with rfl | rfl
        · exact (h rfl).elim
        · simp [splitDim]
    · refine ⟨{1}, ?_, fun j hj h => (h hj).elim⟩
      show closure {p : Fin (n + 1) → unitInterval | p 0 ∈ ({c} : Set unitInterval)} = _
      rw [closure_slab, closure_singleton]
      simp [splitStratum]
    · refine ⟨{2, 1}, ?_, fun j hj h => ?_⟩
      · show closure {p : Fin (n + 1) → unitInterval | p 0 ∈ Set.Ioi c} = _
        rw [closure_slab, closure_Ioi' (α := unitInterval) ⟨1, unitInterval.lt_one_iff_ne_one.2 h₁⟩]
        ext p
        simp [splitStratum, le_iff_lt_or_eq, eq_comm]
      · rcases hj with rfl | rfl
        · exact (h rfl).elim
        · simp [splitDim]
  exists_equation i p hp := by
    fin_cases i
    · exact ⟨{v | v 0 < (c : ℝ)}, _, openEquation
        (isOpen_lt (continuous_apply 0) continuous_const) (fun _ hq => hq) hp⟩
    · exact ⟨_, _, wallEquation (ne_endpoints h₀ h₁ hp)⟩
    · exact ⟨{v | (c : ℝ) < v 0}, _, openEquation
        (isOpen_lt continuous_const (continuous_apply 0)) (fun _ hq => hq) hp⟩

theorem split_wall_isRegularAt (n : ℕ) (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    (split n c h₀ h₁).IsRegularAt 1 := fun p hp => by
  refine ⟨_, _, wallEquation (ne_endpoints h₀ h₁ hp), fun v hv hlast => funext fun k => ?_⟩
  replace hv : ((ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0) :
      (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1 - n) → ℝ) v = 0 :=
    (congrArg (· v) (fderiv_wallEquation n c _)).symm.trans hv
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
  · exact congrFun hv (⟨0, by omega⟩ : Fin (n + 1 - n))
  · exact hlast _ (by simp [splitDim])

theorem split_hasProgressiveBoundary (n : ℕ) (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    (split n c h₀ h₁).HasProgressiveBoundary := by
  intro i p hp
  fin_cases i
  · simp [splitDim]
  · have hp0 : p 0 = c := hp
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun k' hk' => ?_, k, ?_, hk⟩
      · obtain rfl : k' = 0 := Fin.ext (by simp [splitDim] at hk'; omega)
        exact hp0 ▸ ⟨h₀, h₁⟩
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
        · rcases hk with hk | hk
          · exact absurd (hp0.symm.trans hk) h₀
          · exact absurd (hp0.symm.trans hk) h₁
        · simp [splitDim]
    · exact fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩
  · simp [splitDim]

theorem split_isProgressive (n : ℕ) (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    (split n c h₀ h₁).IsProgressive := by
  refine ⟨split_hasProgressiveBoundary n c h₀ h₁, fun i => ?_⟩
  fin_cases i
  · intro p hp
    obtain ⟨U, g, hg⟩ := (split n c h₀ h₁).exists_equation 0 p hp
    exact ⟨U, g, hg, fun v _ hv => funext fun k => hv k (by simp [splitDim])⟩
  · exact split_wall_isRegularAt n c h₀ h₁
  · intro p hp
    obtain ⟨U, g, hg⟩ := (split n c h₀ h₁).exists_equation 2 p hp
    exact ⟨U, g, hg, fun v _ hv => funext fun k => hv k (by simp [splitDim])⟩

/-- The cube with one interior point as a vertex. -/
@[reducible] def puncture (n : ℕ) (hn : 2 ≤ n) (c : Fin n → unitInterval)
    (hc : ∀ k, c k ≠ 0 ∧ c k ≠ 1) : CubeStratification n where
  ι := Bool
  stratum
    | true => {c}
    | false => {c}ᶜ
  dim
    | true => 0
    | false => n
  dim_le i := by cases i <;> simp
  isConnected i := by
    cases i
    · exact isConnected_compl_singleton hn hc
    · exact isConnected_singleton
  pairwise_disjoint i j h := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  iUnion_eq := by
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    by_cases hp : p = c
    · exact ⟨true, hp⟩
    · exact ⟨false, hp⟩
  closure_eq i := by
    cases i
    · refine ⟨Set.univ, ?_, fun j _ h => ?_⟩
      · have hd : closure ({c}ᶜ : Set (Fin n → unitInterval)) = Set.univ := by
          rw [closure_compl, Set.compl_univ_iff.2 ?_]
          rw [Set.eq_empty_iff_forall_notMem]
          intro p hp
          obtain rfl := interior_subset hp
          have k : Fin n := ⟨0, by omega⟩
          have hI : ({p k} : Set unitInterval) ∈ nhds (p k) := by
            have := (isOpenMap_eval (X := fun _ : Fin n => unitInterval) k).image_mem_nhds
              (mem_interior_iff_mem_nhds.1 hp)
            simpa using this
          exact not_isOpen_singleton (p k) (isOpen_iff_mem_nhds.2 fun q hq => by
            rw [Set.mem_singleton_iff.1 hq]
            exact hI)
        show closure ({c}ᶜ : Set (Fin n → unitInterval)) = _
        rw [hd]
        ext p
        by_cases hp : p = c
        · simp [hp]
        · simp [hp]
      · cases j
        · exact (h rfl).elim
        · simp only; omega
    · refine ⟨{true}, ?_, fun j hj h => (h hj).elim⟩
      show closure {c} = _
      rw [closure_singleton]
      simp
  exists_equation i p hp := by
    cases i
    · refine ⟨{fun k => (c k : ℝ)}ᶜ, _, openEquation isClosed_singleton.isOpen_compl
        (fun q hq (h : q ∈ ({c} : Set (Fin n → unitInterval))) => hq ?_) fun h => hp (coe_inj h)⟩
      rw [Set.mem_singleton_iff.1 h]
      rfl
    · refine ⟨Set.univ, fun v k => v k - (c k : ℝ), isOpen_univ, trivial,
        (contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ k).sub contDiff_const).contDiffOn,
        fun x _ w => ⟨w, ?_⟩, fun q _ => ?_⟩
      · have hd : HasFDerivAt (fun (v : Fin n → ℝ) (k : Fin n) => v k - (c k : ℝ))
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := (hasFDerivAt_id x).sub_const _
        refine ⟨congrArg (fun L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ => L w) hd.fderiv, fun k hk => ?_⟩
        rw [Set.mem_singleton_iff.1 hp] at hk
        exact (hk.elim (hc k).1 (hc k).2).elim
      · constructor
        · intro h
          rw [Set.mem_singleton_iff.1 h]
          funext k
          simp
        · exact fun h => funext fun k => Subtype.ext (sub_eq_zero.1 (congrFun h k))

/-- The cube as one 3-stratum. -/
def trivial : Progressive3dDiagram where
  toCubeStratification := whole 3
  boundary := (whole_isProgressive 3).1
  sideFace y _ := ⟨whole 2, whole_isProgressive 2, fun j => by
    ext q
    simp [ofDim_whole, eq_comm]⟩
  regular₂ i h := absurd h (by simp)
  regular₁ i h := absurd h (by simp)

/-- One surface, the plane `x = c`, between two 3-strata. -/
def wall (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) : Progressive3dDiagram where
  toCubeStratification := split 2 c h₀ h₁
  boundary := split_hasProgressiveBoundary 2 c h₀ h₁
  sideFace y _ := ⟨split 1 c h₀ h₁, split_isProgressive 1 c h₀ h₁, fun j => by
    ext q
    simp only [CubeStratification.ofDim, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine exists_congr fun i => ?_
    fin_cases i <;> simp [splitDim, splitStratum, eq_comm]⟩
  regular₂ i h := by
    fin_cases i
    · exact absurd h (by simp [splitDim])
    · exact split_wall_isRegularAt 2 c h₀ h₁
    · exact absurd h (by simp [splitDim])
  regular₁ i h := by fin_cases i <;> exact absurd h (by simp [splitDim])

/-- One vertex in the interior of the cube. -/
def point (c : Fin 3 → unitInterval) (hc : ∀ k, c k ≠ 0 ∧ c k ≠ 1) : Progressive3dDiagram where
  toCubeStratification := puncture 3 (by decide) c hc
  boundary i p hp := by
    cases i
    · simp
    · obtain rfl : p = c := hp
      refine iff_of_false (fun ⟨k, hk⟩ => hk.elim (hc k).1 (hc k).2) fun ⟨_, k, hk, _⟩ => ?_
      simp at hk
      omega
  sideFace y hy := ⟨whole 2, whole_isProgressive 2, fun j => by
    ext q
    have hne : ![q 0, y, q 1] ≠ c := fun h => by
      have h1 : y = c 1 := congrFun h 1
      rcases hy with rfl | rfl
      · exact (hc 1).1 h1.symm
      · exact (hc 1).2 h1.symm
    rw [ofDim_whole]
    simp [CubeStratification.ofDim, puncture, eq_comm]
    exact fun _ => Ne.symm hne⟩
  regular₂ i h := by cases i <;> simp at h
  regular₁ i h := by cases i <;> simp at h

/-- The strata of the plane `x = c` seamed along its middle line `y = c`: two regions, two half
planes and a line. -/
def seamStratum (c : unitInterval) : Fin 5 → Set (Fin 3 → unitInterval)
  | 0 => {p | p 0 ∈ Set.Iio c}
  | 1 => Set.univ.pi ![{c}, Set.Iio c, Set.univ]
  | 2 => Set.univ.pi ![{c}, {c}, Set.univ]
  | 3 => Set.univ.pi ![{c}, Set.Ioi c, Set.univ]
  | 4 => {p | p 0 ∈ Set.Ioi c}

/-- Their dimensions. -/
def seamDim : Fin 5 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 3

theorem mem_seam_pi {A B : Set unitInterval} {p : Fin 3 → unitInterval} :
    p ∈ Set.univ.pi ![A, B, Set.univ] ↔ p 0 ∈ A ∧ p 1 ∈ B := by
  simp [Fin.forall_fin_succ]

theorem isConnected_seam_pi {A B : Set unitInterval} (hA : IsConnected A) (hB : IsConnected B) :
    IsConnected (Set.univ.pi ![A, B, Set.univ]) :=
  isConnected_univ_pi.2 fun k => by
    fin_cases k
    · exact hA
    · exact hB
    · exact isConnected_univ

theorem closure_seam_pi (A B : Set unitInterval) :
    closure (Set.univ.pi ![A, B, Set.univ] : Set (Fin 3 → unitInterval)) =
      Set.univ.pi ![closure A, closure B, Set.univ] := by
  rw [closure_pi_set]
  congr 1
  funext k
  fin_cases k <;> simp

theorem fderiv_sheetEquation (c : ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun v (_ : Fin (3 - 2)) => v 0 - c) x =
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0 :=
  HasFDerivAt.fderiv (hasFDerivAt_pi'' fun _ => (hasFDerivAt_apply 0 x).sub_const c)

theorem fderiv_seamEquation (c : ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun v (k : Fin (3 - 1)) => v k.castSucc - c) x =
      ContinuousLinearMap.pi fun k : Fin (3 - 1) => ContinuousLinearMap.proj k.castSucc :=
  HasFDerivAt.fderiv (hasFDerivAt_pi'' fun k : Fin (3 - 1) =>
    (hasFDerivAt_apply k.castSucc x).sub_const c)

/-- A half of the plane, cut out by `x = c` on an open set. -/
theorem halfPlaneEquation {c : unitInterval} {B : Set unitInterval} {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (hB : ∀ q : Fin 3 → unitInterval, (fun k => (q k : ℝ)) ∈ U ↔ q 1 ∈ B)
    {p : Fin 3 → unitInterval} (hp : p 1 ∈ B) (hp0 : ¬(p 0 = 0 ∨ p 0 = 1)) :
    IsSubmanifoldEquation (Set.univ.pi ![{c}, B, Set.univ]) 2 p U fun v _ => v 0 - (c : ℝ) := by
  refine ⟨hU, (hB p).2 hp,
    (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ 0).sub contDiff_const).contDiffOn,
    fun x _ w => ⟨Pi.single 0 (w 0), ?_, fun k hk =>
      Pi.single_eq_of_ne (fun e => hp0 (by subst e; exact hk)) _⟩, fun q hq => ?_⟩
  · rw [fderiv_sheetEquation]
    funext k
    exact (Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) 0 _).trans
      (congrArg w (Fin.ext (show (0 : ℕ) = k by omega)))
  · rw [mem_seam_pi, and_iff_left ((hB q).1 hq)]
    exact ⟨fun h => funext fun _ => sub_eq_zero.2 (congrArg Subtype.val h),
      fun h => Subtype.ext (sub_eq_zero.1 (congrFun h 0))⟩

/-- The seam is cut out by `x = c` and `y = c`. -/
theorem seamEquation {c : unitInterval} {p : Fin 3 → unitInterval}
    (hp : ∀ k : Fin 3, p k = 0 ∨ p k = 1 → k = 2) :
    IsSubmanifoldEquation (seamStratum c 2) 1 p Set.univ
      fun v (k : Fin (3 - 1)) => v k.castSucc - (c : ℝ) := by
  refine ⟨isOpen_univ, Set.mem_univ _,
    (contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ _).sub contDiff_const).contDiffOn,
    fun x _ w => ⟨![w 0, w 1, 0], ?_, fun k hk => by obtain rfl := hp k hk; rfl⟩, fun q _ => ?_⟩
  · rw [fderiv_seamEquation]
    funext k
    fin_cases k <;> rfl
  · show q ∈ Set.univ.pi ![{c}, {c}, Set.univ] ↔ _
    rw [mem_seam_pi]
    refine ⟨fun ⟨h₀, h₁⟩ => funext fun k => ?_, fun h => ⟨?_, ?_⟩⟩
    · fin_cases k
      · exact sub_eq_zero.2 (congrArg Subtype.val h₀)
      · exact sub_eq_zero.2 (congrArg Subtype.val h₁)
    · exact Subtype.ext (sub_eq_zero.1 (congrFun h 0))
    · exact Subtype.ext (sub_eq_zero.1 (congrFun h 1))

/-- On the seam only the coordinate `z` reaches the boundary. -/
theorem seam_interior {c : unitInterval} (h₀ : c ≠ 0) (h₁ : c ≠ 1) {p : Fin 3 → unitInterval}
    (hp : p ∈ seamStratum c 2) : ∀ k : Fin 3, p k = 0 ∨ p k = 1 → k = 2 := by
  intro k hk
  fin_cases k
  · exact absurd hk (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).1)
  · exact absurd hk (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).2)
  · rfl

/-- The plane `x = c` seamed along the line `y = c`. -/
@[reducible] def seamCube (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) : CubeStratification 3 where
  ι := Fin 5
  stratum := seamStratum c
  dim := seamDim
  dim_le i := by fin_cases i <;> decide
  isConnected i := by
    have lo : IsConnected (Set.Iio c) := isConnected_of_ordConnected Set.ordConnected_Iio
      ⟨0, unitInterval.pos_iff_ne_zero.2 h₀⟩
    have hi : IsConnected (Set.Ioi c) := isConnected_of_ordConnected Set.ordConnected_Ioi
      ⟨1, unitInterval.lt_one_iff_ne_one.2 h₁⟩
    fin_cases i
    · exact isConnected_slab 0 lo
    · exact isConnected_seam_pi isConnected_singleton lo
    · exact isConnected_seam_pi isConnected_singleton isConnected_singleton
    · exact isConnected_seam_pi isConnected_singleton hi
    · exact isConnected_slab 0 hi
  pairwise_disjoint i j h := by
    rw [Function.onFun, Set.disjoint_left]
    intro p hi hj
    fin_cases i <;> fin_cases j <;> simp_all [seamStratum, Fin.forall_fin_succ] <;>
      grind
  iUnion_eq := by
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    rcases lt_trichotomy (p 0) c with h | h | h
    · exact ⟨0, h⟩
    · rcases lt_trichotomy (p 1) c with h' | h' | h'
      · exact ⟨1, mem_seam_pi.2 ⟨h, h'⟩⟩
      · exact ⟨2, mem_seam_pi.2 ⟨h, h'⟩⟩
      · exact ⟨3, mem_seam_pi.2 ⟨h, h'⟩⟩
    · exact ⟨4, h⟩
  closure_eq i := by
    have hlo : closure (Set.Iio c) = Set.Iic c :=
      closure_Iio' (α := unitInterval) ⟨0, unitInterval.pos_iff_ne_zero.2 h₀⟩
    have hhi : closure (Set.Ioi c) = Set.Ici c :=
      closure_Ioi' (α := unitInterval) ⟨1, unitInterval.lt_one_iff_ne_one.2 h₁⟩
    fin_cases i
    · refine ⟨{0, 1, 2, 3}, ?_, fun j hj h => ?_⟩
      · show closure {p : Fin 3 → unitInterval | p 0 ∈ Set.Iio c} = _
        rw [closure_slab, hlo]
        ext p
        rcases lt_trichotomy (p 1) c with h' | h' | h' <;>
          simp [seamStratum, Fin.forall_fin_succ, le_iff_lt_or_eq, h', lt_asymm, ne_of_gt] <;> tauto
      · rcases hj with rfl | rfl | rfl | rfl
        · exact (h rfl).elim
        all_goals decide
    · refine ⟨{1, 2}, ?_, fun j hj h => ?_⟩
      · show closure (Set.univ.pi ![{c}, Set.Iio c, Set.univ]) = _
        rw [closure_seam_pi, closure_singleton, hlo]
        ext p
        simp [seamStratum, Fin.forall_fin_succ, le_iff_lt_or_eq, and_or_left]
      · rcases hj with rfl | rfl
        · exact (h rfl).elim
        · decide
    · refine ⟨{2}, ?_, fun j hj h => (h hj).elim⟩
      show closure (Set.univ.pi ![{c}, {c}, Set.univ]) = _
      rw [closure_seam_pi, closure_singleton]
      simp [seamStratum]
    · refine ⟨{3, 2}, ?_, fun j hj h => ?_⟩
      · show closure (Set.univ.pi ![{c}, Set.Ioi c, Set.univ]) = _
        rw [closure_seam_pi, closure_singleton, hhi]
        ext p
        simp [seamStratum, Fin.forall_fin_succ, le_iff_lt_or_eq, and_or_left, eq_comm]
      · rcases hj with rfl | rfl
        · exact (h rfl).elim
        · decide
    · refine ⟨{4, 1, 2, 3}, ?_, fun j hj h => ?_⟩
      · show closure {p : Fin 3 → unitInterval | p 0 ∈ Set.Ioi c} = _
        rw [closure_slab, hhi]
        ext p
        rcases lt_trichotomy (p 1) c with h' | h' | h' <;>
          simp [seamStratum, Fin.forall_fin_succ, le_iff_lt_or_eq, h', lt_asymm, ne_of_gt,
            eq_comm]
      · rcases hj with rfl | rfl | rfl | rfl
        · exact (h rfl).elim
        all_goals decide
  exists_equation i p hp := by
    fin_cases i
    · exact ⟨{v | v 0 < (c : ℝ)}, _, openEquation
        (isOpen_lt (continuous_apply 0) continuous_const) (fun _ hq => hq) hp⟩
    · exact ⟨{v | v 1 < (c : ℝ)}, _, halfPlaneEquation
        (isOpen_lt (continuous_apply 1) continuous_const) (fun _ => Iff.rfl) (mem_seam_pi.1 hp).2
          (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).1)⟩
    · exact ⟨_, _, seamEquation (seam_interior h₀ h₁ hp)⟩
    · exact ⟨{v | (c : ℝ) < v 1}, _, halfPlaneEquation
        (isOpen_lt continuous_const (continuous_apply 1)) (fun _ => Iff.rfl) (mem_seam_pi.1 hp).2
          (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).1)⟩
    · exact ⟨{v | (c : ℝ) < v 0}, _, openEquation
        (isOpen_lt continuous_const (continuous_apply 0)) (fun _ hq => hq) hp⟩

theorem seam_halfPlane_regular (v : Fin 3 → ℝ) (c : ℝ) (x : Fin 3 → ℝ)
    (hv : fderiv ℝ (fun v (_ : Fin (3 - 2)) => v 0 - c) x v = 0)
    (h₁ : v 1 = 0) (h₂ : v 2 = 0) : v = 0 := by
  rw [fderiv_sheetEquation] at hv
  funext k
  fin_cases k
  · exact congrFun hv (0 : Fin (3 - 2))
  · exact h₁
  · exact h₂

/-- The plane `x = c` seamed along the line `y = c`: a line on which `z` is regular, two surfaces
and two regions. -/
def seam (c : unitInterval) (h₀ : c ≠ 0) (h₁ : c ≠ 1) : Progressive3dDiagram where
  toCubeStratification := seamCube c h₀ h₁
  boundary i p hp := by
    refine ⟨fun ⟨k, hk⟩ => ⟨fun k' hk' => ?_, k, ?_, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
    · fin_cases i <;> fin_cases k' <;>
        simp_all [seamStratum, seamDim, Fin.forall_fin_succ]
    · fin_cases i <;> fin_cases k <;>
        simp_all [seamStratum, seamDim, Fin.forall_fin_succ]
  sideFace y hy := ⟨split 1 c h₀ h₁, split_isProgressive 1 c h₀ h₁, fun j => by
    ext q
    have hy' : y ≠ c := by rcases hy with rfl | rfl <;> [exact h₀.symm; exact h₁.symm]
    simp only [CubeStratification.ofDim, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    rcases lt_or_gt_of_ne hy' with h | h <;>
      simp [seamStratum, seamDim, splitStratum, splitDim, Fin.forall_fin_succ, h,
        lt_asymm h, ne_of_lt, ne_of_gt, eq_comm]⟩
  regular₂ i h p hp := by
    have key : ∀ (v : Fin 3 → ℝ), (∀ k : Fin 3, 3 - seamDim i ≤ (k : ℕ) → v k = 0) →
        v 1 = 0 ∧ v 2 = 0 := fun v hv => by
      have h' : seamDim i = 2 := h
      exact ⟨hv 1 (by simp [h']), hv 2 (by simp [h'])⟩
    fin_cases i
    · simp [seamDim] at h
    · exact ⟨{v | v 1 < (c : ℝ)}, _, halfPlaneEquation
        (isOpen_lt (continuous_apply 1) continuous_const) (fun _ => Iff.rfl) (mem_seam_pi.1 hp).2
          (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).1),
        fun v hv hl => seam_halfPlane_regular v c _ hv (key v hl).1 (key v hl).2⟩
    · simp [seamDim] at h
    · exact ⟨{v | (c : ℝ) < v 1}, _, halfPlaneEquation
        (isOpen_lt continuous_const (continuous_apply 1)) (fun _ => Iff.rfl) (mem_seam_pi.1 hp).2
          (ne_endpoints h₀ h₁ (mem_seam_pi.1 hp).1),
        fun v hv hl => seam_halfPlane_regular v c _ hv (key v hl).1 (key v hl).2⟩
    · simp [seamDim] at h
  regular₁ i h p hp := by
    obtain rfl : i = (2 : Fin 5) := by
      revert h
      fin_cases i <;> simp [seamDim]
    refine ⟨_, _, seamEquation (seam_interior h₀ h₁ hp), fun v hv hl => funext fun k => ?_⟩
    replace hv : ((ContinuousLinearMap.pi fun k : Fin (3 - 1) =>
        ContinuousLinearMap.proj k.castSucc) : (Fin 3 → ℝ) →L[ℝ] Fin (3 - 1) → ℝ) v = 0 :=
      (congrArg (· v) (fderiv_seamEquation c _)).symm.trans hv
    fin_cases k
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact hl 2 (by simp [seamDim])

end ProgressiveModels
