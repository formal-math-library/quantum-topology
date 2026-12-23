/-
The smooth resolution of the triangle of lines in the projective plane.
-/
import Canon.Lemmas.FurtherTheory.CircleTurns
import Canon.Lemmas.Grassmannian.Triangle
import Canon.Models.FurtherTheory.SmoothCover

/-!
# The resolution of the triangle

The three sides of the triangle `x₀ x₁ x₂ = 0` are smooth, and two of them meet in a corner.  So the
sides over the corners form a semi-simplicial smooth projective variety over the triangle, with two
levels.

## Main definitions

* `FurtherTheory.side k`: the side of the triangle on which the `k`-th coordinate vanishes.
* `FurtherTheory.triangleResolution`.

## Main results

* `FurtherTheory.map_triangleResolution_ne_zero`: the class of the loop of the triangle does not
  vanish on its realisation.
-/

open Module MvPolynomial Module.Grassmannian Set Topology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

/-- The side of the triangle on which the `k`-th coordinate vanishes. -/
def side (k : Fin 3) : Set (Grassmannian ℂ (Fin 3 → ℂ) 2 × Grassmannian ℂ (Fin 3 → ℂ) 0) :=
  {W | ∀ φ, W.1.IsCoframe φ → pluckerCoord φ (basisPair k) = 0}

theorem mem_side_iff {k : Fin 3} {W : Grassmannian ℂ (Fin 3 → ℂ) 2 × Grassmannian ℂ (Fin 3 → ℂ) 0}
    {φ : Fin 2 → Dual ℂ (Fin 3 → ℂ)} (hφ : W.1.IsCoframe φ) :
    W ∈ side k ↔ pluckerCoord φ (basisPair k) = 0 := by
  refine ⟨fun hW => hW φ hφ, fun h χ hχ => ?_⟩
  obtain ⟨c, hc⟩ := hφ.pluckerCoord_proportional hχ
  rw [hc, h, mul_zero]

theorem isZariskiClosedPair_side (k : Fin 3) : IsZariskiClosedPair (side k) :=
  ⟨{X (Sum.inl (basisPair k))}, fun W φ ψ hφ _ => by
    rw [mem_side_iff hφ]
    simp [pairCoord]⟩

theorem iUnion_side : ⋃ k, side k = triangle := by
  ext W
  obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩ χ hχ
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hk χ hχ)
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 (h φ hφ)
    exact ⟨k, (mem_side_iff hφ).2 hk⟩

theorem side_subset_triangle (k : Fin 3) : side k ⊆ triangle :=
  iUnion_side ▸ subset_iUnion side k

/-- The coframes of the points of a side are the independent pairs of rows with a vanishing
minor. -/
theorem mem_coframeSpace_side_iff {k : Fin 3} {A : Fin 2 ⊕ Fin 0 → Fin 3 → ℂ} :
    A ∈ coframeSpace (side k) ↔ LinearIndependent ℂ (rowForm (A ∘ Sum.inl)) ∧
      A (Sum.inl 0) (k + 1) * A (Sum.inl 1) (k + 2) -
        A (Sum.inl 0) (k + 2) * A (Sum.inl 1) (k + 1) =
        0 := by
  have hp : pluckerCoord (rowForm (A ∘ Sum.inl)) (basisPair k) = A (Sum.inl 0) (k + 1) *
      A (Sum.inl 1) (k + 2) - A (Sum.inl 0) (k + 2) * A (Sum.inl 1) (k + 1) := by
    simp [pluckerCoord, Matrix.det_fin_two, basisPair, rowForm, Pi.single_apply]
  rw [← hp]
  constructor
  · rintro ⟨W, hW, h₁, -⟩
    exact ⟨h₁.linearIndependent, hW _ h₁⟩
  · rintro ⟨h, h0⟩
    obtain ⟨W, hW⟩ := exists_isCoframe_rowForm h
    obtain ⟨W', hW'⟩ := exists_isCoframe_rowForm (f := A ∘ Sum.inr) linearIndependent_empty_type
    exact ⟨(W, W'), (mem_side_iff hW).2 h0, hW, hW'⟩

/-- Independent pairs of rows do not vanish in two columns. -/
theorem exists_ne_zero_of_linearIndependent {f : Fin 2 → Fin 3 → ℂ}
    (hf : LinearIndependent ℂ (rowForm f)) (k : Fin 3) :
    ∃ i, f i (k + 1) ≠ 0 ∨ f i (k + 2) ≠ 0 := by
  by_contra! h
  rw [linearIndependent_rowForm_iff] at hf
  have hrow : ∀ i, f i = f i k • Pi.single k 1 := fun i => funext fun j => by
    have hj : j = k ∨ j = k + 1 ∨ j = k + 2 := by omega
    rcases hj with rfl | rfl | rfl <;> simp [h i]
  have := Fintype.linearIndependent_iff.1 hf ![f 1 k, -f 0 k] (by
    rw [Fin.sum_univ_two, hrow 0, hrow 1]
    simp [smul_smul, mul_comm])
  refine hf.ne_zero 0 ?_
  rw [hrow 0, show f 0 k = 0 by simpa using this 1, zero_smul]

/-- A side is nonsingular. -/
theorem isNonsingularPair_side (k : Fin 3) : IsNonsingularPair (side k) := by
  refine isNonsingularPair_of_equations fun A hA => ?_
  let e := fun (i : Fin 2) (j : Fin 3) =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ⊕ Fin 0 => Fin 3 → ℂ) (Sum.inl i))
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, _,
    fun B => e 0 (k + 1) B * e 1 (k + 2) B - e 0 (k + 2) B * e 1 (k + 1) B,
    isOpen_independentRows, ?_, ?_, fun B hB => ?_, ?_⟩
  · obtain ⟨W, -, h₁, h₂⟩ := hA
    exact ⟨h₁.linearIndependent, h₂.linearIndependent⟩
  · exact (((e 0 (k + 1)).contDiff.mul (e 1 (k + 2)).contDiff).sub
      ((e 0 (k + 2)).contDiff.mul (e 1 (k + 1)).contDiff)).contDiffOn
  · rw [(((e 0 (k + 1)).hasFDerivAt.fun_mul (e 1 (k + 2)).hasFDerivAt).fun_sub
      ((e 0 (k + 2)).hasFDerivAt.fun_mul (e 1 (k + 1)).hasFDerivAt)).fderiv]
    refine LinearMap.surjective (f := (_ : _ →L[ℂ] ℂ).toLinearMap) fun h => ?_
    have hv : ∀ v : Fin 2 → Fin 3 → ℂ, B (Sum.inl 0) (k + 1) * v 1 (k + 2) +
        B (Sum.inl 1) (k + 2) * v 0 (k + 1) - (B (Sum.inl 0) (k + 2) * v 1 (k + 1) +
          B (Sum.inl 1) (k + 1) * v 0 (k + 2)) = 0 := fun v =>
      LinearMap.congr_fun h (Sum.elim v fun i => i.elim0)
    have hk : k + 1 ≠ k + 2 := by simp
    obtain ⟨i, hi⟩ := exists_ne_zero_of_linearIndependent hB.1 k
    have h1 := hv ![Pi.single (k + 1) 1, 0]
    have h2 := hv ![Pi.single (k + 2) 1, 0]
    have h3 := hv ![0, Pi.single (k + 1) 1]
    have h4 := hv ![0, Pi.single (k + 2) 1]
    simp [hk, hk.symm] at h1 h2 h3 h4
    fin_cases i <;> simp [h1, h2, h3, h4] at hi
  · ext B
    rw [mem_inter_iff, mem_coframeSpace_side_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩

/-- Two sides meet in one point. -/
theorem subsingleton_side_inter {i j : Fin 3} (hij : i ≠ j) : (side i ∩ side j).Subsingleton := by
  rintro W ⟨hi, hj⟩ W' ⟨hi', hj'⟩
  obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
  obtain ⟨φ', hφ'⟩ := exists_isCoframe W'.1
  obtain ⟨l, hl⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ l, ∀ k, k = l ∨ k = i ∨ k = j) i j hij
  have hzero : ∀ {U : Grassmannian ℂ (Fin 3 → ℂ) 2 × Grassmannian ℂ (Fin 3 → ℂ) 0}
      {χ : Fin 2 → Dual ℂ (Fin 3 → ℂ)}, U ∈ side i → U ∈ side j → U.1.IsCoframe χ → ∀ k ≠ l,
        pluckerCoord χ (basisPair k) = 0 := fun hUi hUj hχ k hk => by
    rcases hl k with h | rfl | rfl
    · exact absurd h hk
    · exact hUi _ hχ
    · exact hUj _ hχ
  -- all coordinates are the same multiples of the remaining one
  have key : ∀ v, ∃ c : ℂ, pluckerCoord φ v = c * pluckerCoord φ (basisPair l) ∧
      pluckerCoord φ' v = c * pluckerCoord φ' (basisPair l) := fun v => by
    have h := Triangle.pluckerCoord_eq φ v
    have h' := Triangle.pluckerCoord_eq φ' v
    have hz := hzero hi hj hφ
    have hz' := hzero hi' hj' hφ'
    fin_cases l
    all_goals simp only [Fin.isValue, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
    · rw [hz 1 (by decide), hz 2 (by decide), mul_zero, mul_zero, add_zero, add_zero] at h
      rw [hz' 1 (by decide), hz' 2 (by decide), mul_zero, mul_zero, add_zero, add_zero] at h'
      exact ⟨_, h, h'⟩
    · rw [hz 0 (by decide), hz 2 (by decide), mul_zero, mul_zero, add_zero, zero_add] at h
      rw [hz' 0 (by decide), hz' 2 (by decide), mul_zero, mul_zero, add_zero, zero_add] at h'
      exact ⟨_, h, h'⟩
    · rw [hz 0 (by decide), hz 1 (by decide), mul_zero, mul_zero, zero_add, zero_add] at h
      rw [hz' 0 (by decide), hz' 1 (by decide), mul_zero, mul_zero, zero_add, zero_add] at h'
      exact ⟨_, h, h'⟩
  have hne : ∀ {U : Grassmannian ℂ (Fin 3 → ℂ) 2} {χ : Fin 2 → Dual ℂ (Fin 3 → ℂ)},
      U.IsCoframe χ → (∀ v, ∃ c : ℂ, pluckerCoord χ v = c * pluckerCoord χ (basisPair l)) →
        pluckerCoord χ (basisPair l) ≠ 0 := fun hχ h h0 => by
    obtain ⟨v, hv⟩ := hχ.exists_pluckerCoord_ne_zero
    obtain ⟨c, hc⟩ := h v
    exact hv (by rw [hc, h0, mul_zero])
  refine Prod.ext (Grassmannian.ext (Submodule.ext fun x => ?_))
    ((eq_wholeSpace _).trans (eq_wholeSpace _).symm)
  rw [PairVarietySanity.mem_iff_pluckerCoord_update hφ,
    PairVarietySanity.mem_iff_pluckerCoord_update hφ']
  refine forall₂_congr fun v k => ?_
  obtain ⟨c, hc, hc'⟩ := key (Function.update v k x)
  rw [hc, hc', mul_eq_zero, mul_eq_zero,
    or_iff_left (hne hφ fun v => (key v).imp fun _ h => h.1),
    or_iff_left (hne hφ' fun v => (key v).imp fun _ h => h.2)]

/-- Two sides do meet. -/
theorem nonempty_side_inter {i j : Fin 3} (hij : i ≠ j) : (side i ∩ side j).Nonempty := by
  let f : Fin 2 → Fin 3 → ℂ := ![Pi.single i 1, Pi.single j 1]
  obtain ⟨W, hW⟩ := exists_isCoframe_rowForm (f := f) (linearIndependent_rowForm_iff.2
    (LinearIndependent.pair_iff.2 fun s t h => ⟨by simpa [hij] using congrFun h i,
      by simpa [hij.symm] using congrFun h j⟩))
  have hzero : ∀ k (l : Fin 2), f l (k + 1) = 0 → f l (k + 2) = 0 → (W, wholeSpace 3) ∈ side k :=
    fun k l h1 h2 => (mem_side_iff hW).2 (Matrix.det_eq_zero_of_row_eq_zero l fun m => by
      fin_cases m <;> simp [rowForm, basisPair, Pi.single_apply, h1, h2])
  exact ⟨(W, wholeSpace 3), hzero i 0 (by simp [f]) (by simp [f]),
    hzero j 1 (by simp [f]) (by simp [f])⟩

/-- A set with at most one point is a nonsingular variety. -/
theorem isNonsingularPair_of_subsingleton {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (hS : S.Subsingleton) :
    IsNonsingularPair S := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨W, rfl⟩
  · exact fun _ ⟨_, hW, _⟩ => hW.elim
  · exact isNonsingularPair_singleton W

/-- The choices of different sides, in increasing order. -/
def sideChoices (p : ℕ) : Set (Fin (p + 1) → Fin 3) :=
  {I | StrictMono I}

theorem comp_succAbove_mem_sideChoices (p : ℕ) (i : Fin (p + 2)) :
    ∀ I ∈ sideChoices (p + 1), I ∘ i.succAbove ∈ sideChoices p :=
  fun _ hI => StrictMono.comp hI (Fin.strictMono_succAbove i)

/-- The intersections of different sides are nonsingular. -/
theorem isNonsingularPair_iInter_side (p : ℕ) :
    ∀ I ∈ sideChoices p, IsNonsingularPair (⋂ k, side (I k)) := by
  intro I hI
  rcases p with _ | p
  · have h : ⋂ k, side (I k) = side (I 0) := by
      ext W
      simp [Fin.forall_fin_one]
    rw [h]
    exact isNonsingularPair_side _
  · exact isNonsingularPair_of_subsingleton ((subsingleton_side_inter
      (StrictMono.injective hI |>.ne (Fin.zero_ne_one (n := p)))).anti fun W hW =>
        ⟨mem_iInter.1 hW 0, mem_iInter.1 hW 1⟩)

/-- The labels of the resolution. -/
theorem exists_sideLabels : ∃ lab : ∀ p : ℕ, (Fin (p + 1) → Fin 3) → Grassmannian ℂ (Fin 3 → ℂ) 1,
    ∀ p, Function.Injective (lab p) := by
  choose lab hlab using fun p : ℕ => exists_labels (n := 3) (by norm_num) (Fin (p + 1) → Fin 3)
  exact ⟨lab, hlab⟩

/-- **The resolution of the triangle** by its three sides and their intersections. -/
noncomputable def triangleResolution (r : ℕ) : SmoothTruncation triangle r :=
  coverTruncation isZariskiClosedPair_side isNonsingularPair_iInter_side
    comp_succAbove_mem_sideChoices exists_sideLabels.choose_spec side_subset_triangle r

/-- The triangle has three corners. -/
theorem card_triangleResolution_one : Nat.card ((triangleResolution 2).obj 1).points = 3 := by
  have hI : ∀ I : sideChoices 1, ∃! W, W ∈ ⋂ k, side (I.1 k) := fun ⟨I, hI⟩ => by
    have hij : I 0 ≠ I 1 := (StrictMono.injective hI).ne Fin.zero_ne_one
    have h : ⋂ k, side (I k) = side (I 0) ∩ side (I 1) := by
      ext W
      simp [Fin.forall_fin_two]
    show ∃! W, W ∈ ⋂ k, side (I k)
    rw [h]
    obtain ⟨W, hW⟩ := nonempty_side_inter hij
    exact ⟨W, hW, fun W' hW' => subsingleton_side_inter hij hW' hW⟩
  let _ : ∀ I : sideChoices 1, Unique ↥(⋂ k, side (I.1 k)) := fun I =>
    ⟨⟨⟨_, (hI I).choose_spec.1⟩⟩, fun W => Subtype.ext ((hI I).choose_spec.2 _ W.2)⟩
  refine (Nat.card_congr ((coverEquiv exists_sideLabels.choose_spec 1).trans
    (Equiv.sigmaUnique _ _))).trans ?_
  have h : Nat.card {I : Fin (1 + 1) → Fin 3 // ∀ i j, i < j → I i < I j} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact h

section Loop

open Triangle ComplexConjugate

/-- The projection of a point of the circle to a corner is the cosine of the angle between. -/
theorem proj_exp (θ : ℝ) (k : Fin 3) :
    proj (Circle.exp θ) k = Real.cos (θ - 2 * Real.pi * k / 3) := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc' : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    norm_num
  have hs' : Real.sin (2 * Real.pi * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Real.cos_sub]
  fin_cases k <;>
    simp [proj, corner, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hc, hs, hc', hs']
  ring

/-- A point far from the `k`-th corner has no mass there. -/
theorem mass_eq_zero {w : Circle} {k : Fin 3} (h : proj w k ≤ -1 / 2) : mass w k = 0 := by
  have hb : ∀ j, proj w j ≤ 1 := fun j => by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Circle.norm_coe, Complex.norm_conj, one_mul]
    exact (Circle.norm_coe (cornerCircle j)).le
  have hs := sum_proj w
  have hk : proj w k = minProj w := by
    refine le_antisymm (le_min ?_ (le_min ?_ ?_)) (minProj_le w k) <;> by_contra! hlt <;>
      have h0 := hb 0 <;> have h1 := hb 1 <;> have h2 := hb 2 <;>
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h hlt <;> linarith
  rw [mass, hk, div_self (minProj_neg w).ne, sub_self, zero_div]

/-- On the arc opposite to the `k`-th corner there is no mass at the corner. -/
theorem mass_exp_eq_zero {θ : ℝ} {k : Fin 3}
    (h : θ ∈ Icc (2 * Real.pi * (k + 1) / 3) (2 * Real.pi * (k + 2) / 3)) :
    mass (Circle.exp θ) k = 0 := by
  refine mass_eq_zero ?_
  have hθ : |θ - 2 * Real.pi * k / 3 - Real.pi| ≤ Real.pi / 3 := by
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_pi_div_three] at this
  rw [proj_exp]
  linarith

/-- The map of the realisation of the resolution to the circle. -/
noncomputable def resolutionToCircle : C((triangleResolution 2).Realisation, Circle) :=
  toCircle.comp (triangleResolution 2).realisationMap

theorem plane_mem_side {w : Circle} {k : Fin 3} (h : mass w k = 0)
    (Q : Grassmannian ℂ (Fin 3 → ℂ) 0) : (plane w, Q) ∈ side k :=
  weight_eq_zero_iff.1 ((weight_plane w k).trans h)

/-- The point of the `k`-th side in the direction `w`. -/
noncomputable def sidePoint (k : Fin 3) (w : {w : Circle // mass w k = 0}) :
    coverLevel side exists_sideLabels.choose sideChoices 0 :=
  ⟨(plane w, exists_sideLabels.choose 0 fun _ => k),
    mem_iUnion.2 ⟨⟨_, Subsingleton.strictMono fun _ : Fin 1 => k⟩, fun _ => plane_mem_side w.2 _,
      rfl⟩⟩

/-- This point in the realisation. -/
noncomputable def sideVertex (k : Fin 3) (w : {w : Circle // mass w k = 0}) :
    (triangleResolution 2).Realisation :=
  Quot.mk _ ⟨0, sidePoint k w, stdSimplex.vertex 0⟩

theorem continuous_sideVertex (k : Fin 3) : Continuous (sideVertex k) := by
  refine continuous_quot_mk.comp (continuous_sigmaMk.comp (Continuous.prodMk ?_ continuous_const))
  exact ((continuous_plane.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _

theorem resolutionToCircle_sideVertex (k : Fin 3) (w : {w : Circle // mass w k = 0}) :
    resolutionToCircle (sideVertex k w) = w :=
  DFunLike.congr_fun toCircle_comp_ofCircle w.1

/-- The arc of a side. -/
theorem turns_arc {k : Fin 3} {s t : ℝ}
    (hs : s ∈ Icc (2 * Real.pi * (k + 1) / 3) (2 * Real.pi * (k + 2) / 3))
    (ht : t ∈ Icc (2 * Real.pi * (k + 1) / 3) (2 * Real.pi * (k + 2) / 3)) :
    Turns resolutionToCircle (sideVertex k ⟨Circle.exp s, mass_exp_eq_zero hs⟩)
      (sideVertex k ⟨Circle.exp t, mass_exp_eq_zero ht⟩) s t := by
  have hj := ((convex_Icc (2 * Real.pi * (k + 1) / 3) (2 * Real.pi * (k + 2) / 3)).isPathConnected
    ⟨s, hs⟩).joinedIn s hs t ht
  refine ⟨⟨⟨fun τ => sideVertex k ⟨Circle.exp (hj.somePath τ),
    mass_exp_eq_zero (hj.somePath_mem τ)⟩, ?_⟩, ?_, ?_⟩, hj.somePath, fun τ => ?_⟩
  · exact (continuous_sideVertex k).comp
      ((Circle.exp.continuous.comp hj.somePath.continuous).subtype_mk _)
  · simp only [Path.source]
  · simp only [Path.target]
  · exact (resolutionToCircle_sideVertex k ⟨_, mass_exp_eq_zero (hj.somePath_mem τ)⟩).symm

theorem mem_sideChoices_one {i j : Fin 3} (h : i < j) : ![i, j] ∈ sideChoices 1 := fun a b hab => by
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact h

/-- The corner in the direction `w`, as a point of the level `1`. -/
noncomputable def cornerPoint {i j : Fin 3} (h : i < j) {w : Circle} (hi : mass w i = 0)
    (hj : mass w j = 0) : coverLevel side exists_sideLabels.choose sideChoices 1 :=
  ⟨(plane w, exists_sideLabels.choose 1 ![i, j]),
    mem_iUnion.2 ⟨⟨_, mem_sideChoices_one h⟩, fun k => by
      fin_cases k
      · exact plane_mem_side hi _
      · exact plane_mem_side hj _, rfl⟩⟩

theorem coverFace_cornerPoint {i j : Fin 3} (h : i < j) {w : Circle} (hi : mass w i = 0)
    (hj : mass w j = 0) :
    coverFace comp_succAbove_mem_sideChoices 0 0 (cornerPoint h hi hj) = sidePoint j ⟨w, hj⟩ ∧
      coverFace comp_succAbove_mem_sideChoices 0 1 (cornerPoint h hi hj) = sidePoint i ⟨w, hi⟩ := by
  have hI : (coverIndex (cornerPoint h hi hj)).1 = ![i, j] :=
    coverIndex_eq exists_sideLabels.choose_spec rfl
  constructor <;>
    refine Subtype.ext (Prod.ext rfl (congrArg (exists_sideLabels.choose 0) ?_)) <;>
    rw [hI] <;> refine funext fun a => ?_ <;> obtain rfl : a = 0 := by omega
  · rfl
  · rfl

/-- Two sides are joined at their corner, where the angle does not change. -/
theorem turns_corner {i j : Fin 3} (h : i < j) {s : ℝ} (hi : mass (Circle.exp s) i = 0)
    (hj : mass (Circle.exp s) j = 0) :
    Turns resolutionToCircle (sideVertex i ⟨_, hi⟩) (sideVertex j ⟨_, hj⟩) s s := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin (1 + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin (1 + 1))).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
  let γ : Path (stdSimplex.vertex (S := ℝ) (0 : Fin (1 + 1))) (stdSimplex.vertex 1) :=
    PathConnectedSpace.somePath _ _
  let g : stdSimplex ℝ (Fin (1 + 1)) → (triangleResolution 2).Realisation :=
    fun x => Quot.mk _ ⟨1, cornerPoint h hi hj, x⟩
  have hg : Continuous g := continuous_quot_mk.comp
    (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))
  have h0 : g (stdSimplex.vertex 0) = sideVertex i ⟨_, hi⟩ := by
    rw [sideVertex, ← (coverFace_cornerPoint h hi hj).2]
    exact Quot.sound ⟨0, one_lt_two, 1, cornerPoint h hi hj, stdSimplex.vertex 0,
      by rw [stdSimplex.map_vertex]; rfl, rfl⟩
  have h1 : g (stdSimplex.vertex 1) = sideVertex j ⟨_, hj⟩ := by
    rw [sideVertex, ← (coverFace_cornerPoint h hi hj).1]
    exact Quot.sound ⟨0, one_lt_two, 0, cornerPoint h hi hj, stdSimplex.vertex 0,
      by rw [stdSimplex.map_vertex]; rfl, rfl⟩
  refine ⟨(γ.map hg).cast h0.symm h1.symm, Path.refl s, fun τ => ?_⟩
  exact (DFunLike.congr_fun toCircle_comp_ofCircle (Circle.exp s)).symm

/-- The class of the loop of the triangle does not vanish on the realisation of its resolution. -/
theorem map_resolutionToCircle_ne_zero :
    AlgebraicTopology.singularCohomologyB.map ℚ ℚ 1 resolutionToCircle
      ((AlgebraicTopology.singularCohomologyOneCircle ℚ ℚ).symm 1) ≠ 0 := by
  have harc : ∀ (k : Fin 3) (x : ℝ), k + 1 ≤ x → x ≤ k + 2 → 2 * Real.pi * x / 3 ∈
      Icc (2 * Real.pi * (k + 1) / 3) (2 * Real.pi * (k + 2) / 3) := fun k x h h' => by
    constructor <;> gcongr
  have h0 := harc 0 1 (by norm_num) (by norm_num)
  have h0' := harc 0 2 (by norm_num) (by norm_num)
  have h1 := harc 1 2 (by norm_num) (by norm_num)
  have h1' := harc 1 3 (by norm_num) (by norm_num)
  have h2 := harc 2 3 (by norm_num) (by norm_num)
  have h2' := harc 2 4 (by norm_num) (by norm_num)
  have he : 2 * Real.pi * 4 / 3 = 2 * Real.pi * 1 / 3 + 2 * Real.pi := by ring
  have hw : Circle.exp (2 * Real.pi * 4 / 3) = Circle.exp (2 * Real.pi * 1 / 3) := by
    rw [he, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have h3 : mass (Circle.exp (2 * Real.pi * 4 / 3)) 0 = 0 := hw ▸ mass_exp_eq_zero h0
  have h := (turns_arc h0 h0').trans
    ((turns_corner Fin.zero_lt_one (mass_exp_eq_zero h0') (mass_exp_eq_zero h1)).trans
      ((turns_arc h1 h1').trans
        ((turns_corner (by decide) (mass_exp_eq_zero h1') (mass_exp_eq_zero h2)).trans
          ((turns_arc h2 h2').trans (turns_corner (by decide) h3 (mass_exp_eq_zero h2')).symm))))
  rw [show (⟨_, h3⟩ : {w : Circle // mass w 0 = 0}) = ⟨_, mass_exp_eq_zero h0⟩ from
    Subtype.ext hw, he] at h
  exact h.map_ne_zero

end Loop

end FurtherTheory
