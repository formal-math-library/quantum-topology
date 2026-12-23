/-
Explicit singular string links and complete resolutions: a string link as a singular string link
without double points, and the strand with a kink with the two string links that resolve its
double point and their plane diagrams.
-/
import Canon.Tangle.SingularStringLink
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.KinkCurves

open Set
open scoped ContDiff

namespace TangleB

/-! ### String links as singular string links without double points -/

/-- A string link as a singular string link without double points, with the same strings in a
box of the same height. -/
def IsStringLink.toSingular {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0} (hT : T.IsStringLink p) :
    SingularStringLink p 0 where
  height := T.height
  strand := T.arc
  branch := fun j _ => j.elim0
  height_pos := T.height_pos
  strand_zero := fun i => (hT.2 i).1
  strand_one := fun i => (hT.2 i).2
  point_mem := fun i => by
    have hmem := T.arc_zero_mem i
    rw [(hT.2 i).1, hT.1] at hmem
    exact ⟨hmem.1, hmem.2.1⟩
  strand_contDiff := T.arc_contDiff
  strand_deriv_ne_zero := T.arc_deriv_ne_zero
  strand_mem_openBox := fun i t ht => hT.1 ▸ T.arc_mem_openBox i t ht
  branch_mem := fun j => j.elim0
  strand_eq_iff := fun q q' hq hq' => by
    constructor
    · intro heq
      exact Or.inl (Prod.ext (T.arc_injective q.1 q'.1 q.2 hq q'.2 hq' heq).1
        (T.arc_injective q.1 q'.1 q.2 hq q'.2 hq' heq).2)
    · rintro (rfl | ⟨j, -⟩)
      · rfl
      · exact j.elim0
  branch_injective := fun j => j.elim0
  transversal := fun j => j.elim0

/-- The height of a string link seen as a singular string link. -/
@[simp] theorem IsStringLink.toSingular_height {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : hT.toSingular.height = T.height := rfl

/-- The strings of a string link seen as a singular string link. -/
@[simp] theorem IsStringLink.toSingular_strand {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : hT.toSingular.strand = T.arc := rfl

/-- A singular string link without double points is resolved by the string links with its
strings. -/
theorem SingularStringLink.isResolution_of_zero {n : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p 0) (T : (Fin 0 → Bool) → TangleB n 0)
    (hT : ∀ ε, (T ε).IsStringLink p ∧ (T ε).height = K.height ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T ε).arc i t = K.strand i t) : K.IsResolution T := by
  refine ⟨fun _ i t => K.strand i t, ⟨fun i => ?_, fun _ _ _ => rfl,
    fun _ i t ht => K.strand_deriv_ne_zero i t ht, fun _ i => ⟨K.strand_zero i, K.strand_one i⟩,
    fun _ i t ht => K.strand_mem_openBox i t ht, fun _ q q' hq hq' => ?_, fun _ j => j.elim0⟩,
    fun ε => ⟨(hT ε).1, (hT ε).2.1, (hT ε).2.2⟩⟩
  · exact (K.strand_contDiff i).comp contDiff_snd
  · rw [K.strand_eq_iff q q' hq hq']
    constructor
    · rintro (h | ⟨j, -⟩)
      · exact Or.inl h
      · exact j.elim0
    · rintro (h | ⟨j, -⟩)
      · exact Or.inl h
      · exact j.elim0

/-- A string link resolves itself, seen as a singular string link without double points. -/
theorem IsStringLink.isResolution_toSingular {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : hT.toSingular.IsResolution fun _ => T :=
  hT.toSingular.isResolution_of_zero _ fun _ => ⟨hT, rfl, fun _ _ _ => rfl⟩

/-! ### The strand with a kink -/

/-- The strand with a kink as a singular string link on one string with one double point: the
curve `TangleB.kinkStrand h`, which crosses itself at the parameters `1/4` and `3/4`. -/
noncomputable def kinkSingular (h : ℝ) (hh : 0 < h) : SingularStringLink ![3 / 4] 1 where
  height := h
  strand := fun _ => kinkStrand h
  branch := kinkBranch
  height_pos := hh
  strand_zero := fun i => by
    fin_cases i
    simp [kinkStrand_zero]
  strand_one := fun i => by
    fin_cases i
    simp [kinkStrand_one]
  point_mem := fun i => by
    fin_cases i
    constructor <;> norm_num
  strand_contDiff := fun _ => kinkStrand_contDiff h
  strand_deriv_ne_zero := fun _ t _ => deriv_kinkStrand_ne_zero t hh.ne'
  strand_mem_openBox := fun _ t ht => kinkStrand_mem_box hh ht
  branch_mem := kinkBranch_mem
  strand_eq_iff := fun q q' _ _ => kinkStrand_eq_iff_branch hh.ne' one_pos q q'
  branch_injective := kinkBranch_injective
  transversal := fun j => kinkBranch_transversal hh.ne' j

/-- The height of the singular string link with a kink. -/
@[simp] theorem kinkSingular_height (h : ℝ) (hh : 0 < h) : (kinkSingular h hh).height = h := rfl

/-- The string of the singular string link with a kink. -/
@[simp] theorem kinkSingular_strand (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (kinkSingular h hh).strand i = kinkStrand h := rfl

/-- The branches of the double point of the singular string link with a kink. -/
@[simp] theorem kinkSingular_branch (h : ℝ) (hh : 0 < h) :
    (kinkSingular h hh).branch = kinkBranch := rfl

/-- The family `TangleB.kinkUnfold h (1/8)`, which pushes the branch through the parameter `1/4`
towards negative `y` for positive values of the family parameter, unfolds every singular string
link whose string is the strand with a kink, with the branch through `1/4` listed first. -/
theorem SingularStringLink.isUnfolding_kinkUnfold {h : ℝ} (hh : 0 < h)
    (K : SingularStringLink ![3 / 4] 1) (hK : K.height = h)
    (hs : ∀ t, K.strand 0 t = kinkStrand h t)
    (h1 : K.branch 0 true = (0, 1 / 4)) (h2 : K.branch 0 false = (0, 3 / 4)) :
    K.IsUnfolding fun u _ t => kinkUnfold h (1 / 8) (u 0) t := by
  have hb : K.branch = kinkBranch := by
    funext j b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b
    · rw [h2, kinkBranch_false]
    · rw [h1, kinkBranch_true]
  have hs' : ∀ i, K.strand i = kinkStrand h := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact funext hs
  refine ⟨fun _ => ?_, fun i t _ => ?_, fun u _ t _ => deriv_kinkUnfold_ne_zero _ _ t hh.ne',
    fun u i => ?_, fun u _ t ht => ?_, fun u q q' _ _ => ?_, ?_⟩
  · exact (kinkUnfold_contDiff h (1 / 8)).comp
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : (Fin 1 → ℝ) × ℝ => (x.1 0, x.2))
  · simp [hs', kinkUnfold_zero]
  · fin_cases i
    simp [kinkUnfold_zero_right, kinkUnfold_one_right, hK]
  · rw [hK]
    exact kinkUnfold_mem_box hh (by norm_num [abs_of_pos]) ht
  · rw [hb]
    exact kinkUnfold_eq_iff_branch hh.ne' (by norm_num) u q q'
  · intro u j hu
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [h1, h2, Function.update_self, hu]
    rw [tripleProduct, det_kinkUnfold h (1 / 8) _ _ _ rfl rfl rfl]
    positivity

/-- The two string links that resolve the strand with a kink: for the index true the branch
through the parameter `1/4` is pushed towards negative `y`, for the index false towards
positive `y`. -/
noncomputable def kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) : TangleB 1 0 :=
  kinkResolution h hh (1 / 8) (by norm_num) (by norm_num [abs_of_pos]) (if ε 0 then 1 else -1)
    (by split_ifs <;> norm_num)

/-- The arcs of the two string links that resolve the strand with a kink. -/
theorem kinkResolutions_arc (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) (i : Fin 1) :
    (kinkResolutions h hh ε).arc i = kinkUnfold h (1 / 8) (if ε 0 then 1 else -1) := rfl

/-- The string links that resolve the strand with a kink have the height of the strand. -/
@[simp] theorem kinkResolutions_height (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (kinkResolutions h hh ε).height = h := rfl

/-- The two resolutions of the strand with a kink are string links over the point `3/4`. -/
theorem isStringLink_kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (kinkResolutions h hh ε).IsStringLink ![3 / 4] := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  simp [kinkResolutions_arc, kinkUnfold_zero_right, kinkUnfold_one_right]

/-- The two string links `TangleB.kinkResolutions` form a complete resolution of the strand with
a kink. -/
theorem isResolution_kinkSingular (h : ℝ) (hh : 0 < h) :
    (kinkSingular h hh).IsResolution (kinkResolutions h hh) :=
  ⟨_, (kinkSingular h hh).isUnfolding_kinkUnfold hh rfl (fun _ => rfl)
      (kinkBranch_true (0 : Fin 1)) (kinkBranch_false (0 : Fin 1)),
    fun ε => ⟨isStringLink_kinkResolutions h hh ε, rfl, fun _ _ _ => rfl⟩⟩

/-! ### The diagrams of the resolutions of the strand with a kink -/

/-- The projection of a curve of the unfolding family of the strand with a kink to the
`(x, z)`-plane does not depend on the family. -/
theorem proj_kinkUnfold (h c u t : ℝ) :
    proj (kinkUnfold h c u t) =
      (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12, h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1))) :=
  rfl

/-- Two parameters of curves of the unfolding family of the strand with a kink lie over the same
point of the `(x, z)`-plane exactly when they are equal or are the parameters `1/4` and `3/4`. -/
theorem proj_kinkUnfold_eq_iff {h : ℝ} (hh : h ≠ 0) (c u c' u' t t' : ℝ) :
    proj (kinkUnfold h c u t) = proj (kinkUnfold h c' u' t') ↔
      t = t' ∨ (t = 1 / 4 ∧ t' = 3 / 4) ∨ (t = 3 / 4 ∧ t' = 1 / 4) := by
  rw [← kinkStrand_eq_iff hh]
  simp [proj, kinkUnfold, kinkStrand]

/-- The points of the string links that resolve the strand with a kink. -/
theorem mem_carrier_kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) (p : ℝ × ℝ × ℝ) :
    p ∈ (kinkResolutions h hh ε).carrier ↔
      ∃ t ∈ Icc (0 : ℝ) 1, kinkUnfold h (1 / 8) (if ε 0 then 1 else -1) t = p := by
  simp [carrier, kinkResolutions_arc]

/-- The points with velocities of the string links that resolve the strand with a kink. -/
theorem mem_jets_kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool)
    (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    j ∈ (kinkResolutions h hh ε).jets ↔
      ∃ t ∈ Icc (0 : ℝ) 1, j = (kinkUnfold h (1 / 8) (if ε 0 then 1 else -1) t,
        deriv (kinkUnfold h (1 / 8) (if ε 0 then 1 else -1)) t) := by
  simp [jets, kinkResolutions_arc]

/-- The diagram of each of the two string links that resolve the strand with a kink has one
crossing, over the point `(1/2, h/2)`. -/
theorem crossings_kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (kinkResolutions h hh ε).crossings = {(1 / 2, h / 2)} := by
  ext c
  simp only [crossings, Set.mem_ofPred_eq, mem_singleton_iff, mem_carrier_kinkResolutions]
  constructor
  · rintro ⟨p, ⟨t, -, rfl⟩, q, ⟨t', -, rfl⟩, hne, rfl, hq⟩
    rcases (proj_kinkUnfold_eq_iff hh.ne' _ _ _ _ t t').mp hq.symm with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd rfl hne
    · rw [proj_kinkUnfold]
      refine Prod.ext ?_ ?_ <;> norm_num
    · rw [proj_kinkUnfold]
      refine Prod.ext ?_ ?_ <;> norm_num
  · rintro rfl
    refine ⟨_, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, _, ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩,
      ?_, ?_, ?_⟩
    · intro heq
      have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
      simp only [kinkUnfold] at hy
      cases hε : ε 0 <;> simp [hε] at hy <;> norm_num at hy
    · rw [proj_kinkUnfold]
      refine Prod.ext ?_ ?_ <;> norm_num
    · rw [proj_kinkUnfold]
      refine Prod.ext ?_ ?_ <;> norm_num

/-- The crossing of the diagram of a string link that resolves the strand with a kink is positive
exactly for the string link with index true. -/
theorem isPositiveCrossing_kinkResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (kinkResolutions h hh ε).IsPositiveCrossing (1 / 2, h / 2) ↔ ε 0 = true := by
  simp only [IsPositiveCrossing, mem_jets_kinkResolutions]
  constructor
  · rintro ⟨j, ⟨t, -, rfl⟩, j', ⟨t', -, rfl⟩, -, ⟨hproj, hlt⟩, hdet⟩
    simp only [deriv_kinkUnfold] at hdet
    rcases (proj_kinkUnfold_eq_iff hh.ne' _ _ _ _ t t').mp hproj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hlt (lt_irrefl _)
    · simp only [kinkUnfold] at hlt
      cases hε : ε 0
      · simp [hε] at hlt
        norm_num at hlt
      · rfl
    · exfalso
      simp only [det2, proj] at hdet
      norm_num at hdet
      nlinarith
  · intro hε
    refine ⟨_, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, _, ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩,
      ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [proj_kinkUnfold]
      refine Prod.ext ?_ ?_ <;> norm_num
    · exact (proj_kinkUnfold_eq_iff hh.ne' _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · simp only [kinkUnfold, hε]
      norm_num
    · simp only [deriv_kinkUnfold, det2, proj]
      norm_num
      nlinarith

end TangleB
