import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChainMoves
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Collapse chains under maps of algebras

An algebra map carries the collapsed solution of a family to that of the image family, and the
inverse of a collapsed solution is, in the opposite algebra, the collapsed solution of the negated
family. A point whose chords vanish on a left stable space is invisible there: on that space the
solution that collapses it first is the solution of the other points.

## Main results

* `Canon.NilpotentODE.IsCollapseChain.map`: images under algebra maps.
* `Canon.NilpotentODE.IsCollapseChain.unop_mul_eq_one`: the inverse in the opposite algebra.
* `Canon.NilpotentODE.IsCollapseChain.cons_of_forall_eq_zero`: a point without chords.
* `Canon.NilpotentODE.IsCollapseChain.map_eq_of_forall_map_eq_zero`: a point a map cannot see.
* `Canon.NilpotentODE.IsCollapseChain.mem_subalgebra`: values in a subalgebra.
* `Canon.NilpotentODE.IsCollapseChain.mul_eq_of_invisible`: a point invisible on a stable space.
-/

noncomputable section

open Set Filter Topology MulOpposite

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (map_merge merge merge_of_ne merge_mem
  merge_isInfinitesimalBraidFamily)

variable {n N M : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {𝔹 : Type*} [NormedRing 𝔹]
  [NormedAlgebra ℂ 𝔹]

/-- The KZ form commutes with linear maps. -/
theorem map_configForm {F : Type*} [FunLike F 𝔸 𝔹] [LinearMapClass F ℂ 𝔸 𝔹] (φ : F)
    (T : Fin N → Fin N → 𝔸) (x v : Fin N → ℝ) :
    φ (configForm T x v) = configForm (fun a b => φ (T a b)) x v := by
  simp only [configForm_apply, ← Complex.coe_smul, map_smul, map_sum]

variable [CompleteSpace 𝔸]

/-- A continuous algebra map carries powers to powers. -/
theorem map_logExp {φ : 𝔸 →ₐ[ℂ] 𝔹} (hφ : Continuous φ) (C : 𝔸) (t : ℝ) :
    φ (logExp C t) = logExp (φ C) t := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  let : Algebra ℚ 𝔹 := (NormedAlgebra.restrictScalars ℚ ℂ 𝔹).toAlgebra
  rw [logExp, logExp, NormedSpace.map_exp φ hφ, map_smul]

omit [CompleteSpace 𝔸] in
/-- A continuous algebra map carries joint solutions to joint solutions. -/
theorem isJointSolutionOn_map {φ : 𝔸 →ₐ[ℂ] 𝔹} (hφ : Continuous φ)
    {T : Fin N → Fin N → 𝔸} {G : (Fin N → ℝ) → 𝔸} {s : Set (Fin N → ℝ)}
    (hG : IsJointSolutionOn (configForm T) G s) :
    IsJointSolutionOn (configForm fun a b => φ (T a b)) (fun x => φ (G x)) s := by
  intro x hx
  set L : 𝔸 →L[ℝ] 𝔹 := ⟨(φ.toLinearMap.restrictScalars ℝ), hφ⟩
  refine (L.hasFDerivAt.comp x (hG x hx)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  show φ (configForm T x v * G x) = _
  rw [map_mul, map_configForm]

/-- A continuous algebra map carries collapsed solutions to collapsed solutions. -/
theorem IsCollapseChain.map {φ : 𝔸 →ₐ[ℂ] 𝔹} (hφ : Continuous φ) {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l) :
    IsCollapseChain (fun a b => φ (T a b)) (fun x => φ (G x)) l := by
  induction h with
  | base T G hN h => exact .base _ _ hN fun x hx => by simp [h x hx]
  | collapse i T G G' l hG hc _ ih =>
    refine .collapse i _ _ (fun x => φ (G' x)) l (isJointSolutionOn_map hφ hG) (fun p hp => ?_) ?_
    · refine ((hφ.tendsto _).comp (hc p hp)).congr fun w => ?_
      simp [pairChord, map_logExp hφ]
    · rwa [map_merge φ]

/-- In the opposite algebra the solution collapsed along a chain for the negated family is the
inverse of the collapsed solution. -/
theorem IsCollapseChain.unop_mul_eq_one {T : Fin N → Fin N → 𝔸} {G : (Fin N → ℝ) → 𝔸} {l : List ℕ}
    (h : IsCollapseChain T G l) {H : (Fin N → ℝ) → 𝔸ᵐᵒᵖ}
    (hH : IsCollapseChain (fun a b => op (-T a b)) H l) {x : Fin N → ℝ}
    (hx : x ∈ orderedConfigs N) : unop (H x) * G x = 1 := by
  induction h with
  | base T G hN h =>
    cases hH with
    | base _ _ _ h' => simp [h x hx, h' x hx]
  | @collapse N i T G G' l hG hc _ ih =>
    obtain ⟨H', hH₀, hcH, hH'⟩ := hH.uncons
    have hneg : merge i.predAbove (fun a b => op (-T a b)) =
        fun a b => op (-merge i.predAbove T a b) :=
      map_merge (opAddEquiv.toAddMonoidHom.comp (-AddMonoidHom.id 𝔸)) _ T
    rw [hneg] at hH'
    set P := fun y => unop (H y) * G y
    have hd : ∀ y ∈ orderedConfigs (N + 1), HasFDerivAt P (0 : (Fin (N + 1) → ℝ) →L[ℝ] 𝔸) y := by
      intro y hy
      set U : 𝔸ᵐᵒᵖ →L[ℝ] 𝔸 :=
        ((opContinuousLinearEquiv ℝ).symm : 𝔸ᵐᵒᵖ ≃L[ℝ] 𝔸).toContinuousLinearMap
      refine ((U.hasFDerivAt.comp y (hH₀ y hy)).mul' (hG y hy)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have hv : configForm (fun a b => op (-T a b)) y v = op (-configForm T y v) := by
        simp only [configForm_apply, ← op_smul, ← smul_neg, ← Finset.sum_neg_distrib]
        simp only [op_smul, Finset.op_sum]
      simp only [add_apply, smul_apply, 
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', hv, smul_eq_mul, zero_apply]
      show unop (H y) * (configForm T y v * G y) + U (op (-configForm T y v) * H y) * G y = 0
      show _ + unop (op (-configForm T y v) * H y) * G y = 0
      simp [mul_assoc]
    obtain ⟨p, hp⟩ : ∃ p : Fin N → ℝ, p ∈ orderedConfigs N := ⟨_, natCast_mem_orderedConfigs N⟩
    obtain ⟨b, hb, hbmem⟩ := exists_splitPair_interval i hp
    have hsmall : ∀ᶠ w in 𝓝[>] (0 : ℝ), splitPair i p w ∈ orderedConfigs (N + 1) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with w hw
      exact splitPair_mem_orderedConfigs i (hbmem w (Ioo_subset_Ico_self hw)) hw.1
    have hlim : Tendsto (fun w => P (splitPair i p w)) (𝓝[>] 0) (𝓝 1) := by
      rw [← ih hH' hp]
      refine (((continuous_unop.tendsto _).comp (hcH p hp)).mul (hc p hp)).congr fun w => ?_
      simp only [Function.comp_apply, MulOpposite.unop_mul]
      have hexp : unop (logExp (-pairChord i fun a b => op (-T a b)) w) =
          logExp (pairChord i T) w := by
        simp [logExp, pairChord, ← op_smul, NormedSpace.exp_op]
      rw [hexp, mul_assoc, ← mul_assoc (logExp (pairChord i T) w), logExp_mul_neg, one_mul]
    have hconst : ∀ y ∈ orderedConfigs (N + 1), P y = P x := fun y hy =>
      convex_orderedConfigs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen isOpen_orderedConfigs hz]
          exact (hd z hz).fderiv) hy hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
        (hsmall.mono fun w hw => (hconst _ hw).symm))
      hlim

omit [CompleteSpace 𝔸] in
/-- A point without chords may be collapsed first onto its right neighbour, and the solution is
that of the other points. -/
theorem IsCollapseChain.cons_of_forall_eq_zero {j : Fin n} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (h0 : ∀ b, T j.castSucc b = 0)
    {F : (Fin n → ℝ) → 𝔸} {l : List ℕ}
    (hF : IsCollapseChain (fun a b => T (j.castSucc.succAbove a) (j.castSucc.succAbove b)) F l) :
    IsCollapseChain T (fun x => F fun a => x (j.castSucc.succAbove a)) ((j : ℕ) :: l) := by
  have hcomp : ∀ a : Fin n, j.predAbove (j.castSucc.succAbove a) = a := fun a =>
    Fin.predAbove_succAbove j a
  have hmerge : merge j.predAbove T =
      fun a b => T (j.castSucc.succAbove a) (j.castSucc.succAbove b) := by
    funext a b
    rcases eq_or_ne a b with rfl | hab
    · simp [merge, hT.diag]
    have hfib : ∀ {a : Fin n} {k : Fin (n + 1)}, j.predAbove k = a →
        k ≠ j.castSucc.succAbove a → k = j.castSucc := fun {a k} hk hne => by
      by_contra hkj
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [hcomp] at hk
      exact hne (congrArg _ hk)
    rw [merge_of_ne _ _ hab, Finset.sum_eq_single (j.castSucc.succAbove a),
      Finset.sum_eq_single (j.castSucc.succAbove b)]
    · intro k hk hne
      rw [hfib (Finset.mem_filter.1 hk).2 hne, hT.symm, h0]
    · exact fun h => absurd (by simp [hcomp]) h
    · intro k hk hne
      rw [hfib (Finset.mem_filter.1 hk).2 hne]
      exact Finset.sum_eq_zero fun _ _ => h0 _
    · exact fun h => absurd (by simp [hcomp]) h
  set g : (Fin (n + 1) → ℝ) →L[ℝ] Fin n → ℝ := ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (j.castSucc.succAbove a)
  refine .collapse j T _ F l (fun x hx => ?_) (fun p hp => ?_) (hmerge ▸ hF)
  · have hgx : g x ∈ orderedConfigs n := fun a b hab =>
      hx ((Fin.strictMono_succAbove j.castSucc) hab)
    refine (((hF.isJointSolutionOn (g x) hgx).comp x g.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    congr 1
    simp only [configForm_apply, Fin.sum_univ_succAbove _ j.castSucc]
    simp [h0, hT.symm _ j.castSucc, dlogSub, g]
  · have hC : pairChord j T = 0 := h0 _
    have hc : Continuous fun w : ℝ => g (splitPair j p w) :=
      g.continuous.comp ((continuous_splitPair j).comp (Continuous.prodMk_right p))
    have he : g (splitPair j p 0) = p := by
      funext a
      simp [g, splitPair_zero, hcomp]
    have hFc : ContinuousAt F (g (splitPair j p 0)) := by
      rw [he]; exact (hF.isJointSolutionOn p hp).continuousAt
    have := (hFc.comp (f := fun w : ℝ => g (splitPair j p w)) hc.continuousAt).tendsto
    rw [Function.comp_apply, he] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr fun w => ?_
    simp [hC, logExp, g]

variable {I : Submodule ℂ 𝔸}

/-- A subfamily of an infinitesimal braid family. -/
theorem isInfinitesimalBraidFamily_comp {A : Type*} [Semiring A] {T : Fin N → Fin N → A}
    (hT : IsInfinitesimalBraidFamily T) {g : Fin n → Fin N} (hg : Function.Injective g) :
    IsInfinitesimalBraidFamily fun a b => T (g a) (g b) :=
  ⟨fun _ _ => hT.symm _ _, fun _ => hT.diag _,
    fun h₁ h₂ h₃ h₄ h₅ h₆ =>
      hT.disjoint (hg.ne h₁) (hg.ne h₂) (hg.ne h₃) (hg.ne h₄) (hg.ne h₅) (hg.ne h₆),
    fun h₁ h₂ h₃ => hT.fourTerm (hg.ne h₁) (hg.ne h₂) (hg.ne h₃)⟩

/-- An algebra map killing the chords at a point carries the solution collapsing that point first to
the image of the solution of the other points. -/
theorem IsCollapseChain.map_eq_of_forall_map_eq_zero [CompleteSpace 𝔹] (hM : IsNilpotentSpace I M)
    {φ : 𝔸 →ₐ[ℂ] 𝔹} (hφ : Continuous φ) {j : Fin n} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I)
    (h0 : ∀ b, φ (T j.castSucc b) = 0) {G : (Fin (n + 1) → ℝ) → 𝔸} {G₀ : (Fin n → ℝ) → 𝔸}
    {l : List ℕ} (hG : IsCollapseChain T G ((j : ℕ) :: l))
    (hG₀ : IsCollapseChain (fun a b => T (j.castSucc.succAbove a) (j.castSucc.succAbove b)) G₀ l)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ orderedConfigs (n + 1)) :
    φ (G x) = φ (G₀ fun a => x (j.castSucc.succAbove a)) := by
  have hJ : IsNilpotentSpace (I.map φ.toLinearMap) M :=
    ⟨(Submodule.map_mul I I φ).symm.le.trans (Submodule.map_mono hM.mul_le),
      (Submodule.map_pow I φ M).symm.trans (by rw [hM.pow_eq_bot, Submodule.map_bot])⟩
  have hφT : IsInfinitesimalBraidFamily fun a b => φ (T a b) :=
    ⟨fun a b => congrArg φ (hT.symm a b), fun a => by simp [hT.diag a],
      fun h₁ h₂ h₃ h₄ h₅ h₆ => (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆).map φ,
      fun h₁ h₂ h₃ => by simpa using (hT.fourTerm h₁ h₂ h₃).map φ⟩
  exact (hG.map hφ).eqOn hJ hφT (fun a b => Submodule.mem_map_of_mem (hI a b))
    ((hG₀.map hφ).cons_of_forall_eq_zero hφT h0) hx

omit [CompleteSpace 𝔸] in
open Submodule in
/-- A nilpotent space restricts to every subalgebra. -/
theorem IsNilpotentSpace.comap_subalgebra (hM : IsNilpotentSpace I M) (B : Subalgebra ℂ 𝔸) :
    IsNilpotentSpace (I.comap B.val.toLinearMap) M := by
  refine ⟨Submodule.mul_le.2 fun X hX Y hY => hM.mul_mem hX hY, le_bot_iff.1 fun X hX => ?_⟩
  refine (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 (hM.pow_eq_bot ▸ ?_)))
  exact pow_le_pow_left' (map_comap_le B.val.toLinearMap I) M
    (Submodule.map_pow (I.comap B.val.toLinearMap) B.val M ▸ mem_map_of_mem hX)

variable [FiniteDimensional ℂ 𝔸]

/-- A collapsed solution takes its values in every subalgebra that contains the family. -/
theorem IsCollapseChain.mem_subalgebra (hM : IsNilpotentSpace I M) {T : Fin N → Fin N → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) {B : Subalgebra ℂ 𝔸}
    (hB : ∀ a b, T a b ∈ B) {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (hl : IsFullChain N l)
    (hG : IsCollapseChain T G l) {x : Fin N → ℝ} (hx : x ∈ orderedConfigs N) : G x ∈ B := by
  have : CompleteSpace B := FiniteDimensional.complete ℂ B
  have hTB : IsInfinitesimalBraidFamily fun a b => (⟨T a b, hB a b⟩ : B) :=
    ⟨fun a b => Subtype.ext (hT.symm a b), fun a => Subtype.ext (hT.diag a),
      fun h₁ h₂ h₃ h₄ h₅ h₆ => Subtype.ext (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆).eq,
      fun h₁ h₂ h₃ => Subtype.ext (hT.fourTerm h₁ h₂ h₃).eq⟩
  obtain ⟨GB, hGB⟩ := exists_isCollapseChain (hM.comap_subalgebra B) hl hTB (fun a b => hI a b)
  rw [hG.eqOn hM hT hI (hGB.map (φ := B.val) continuous_subtype_val) hx]
  exact (GB x).2

open Submodule in
/-- If the chords at a point kill the space generated from `E` by those of the other points, then
on `E` the solution collapsing that point first is the solution of the other points. -/
theorem IsCollapseChain.mul_eq_of_invisible (hM : IsNilpotentSpace I M) {j : Fin n}
    {T : Fin (n + 1) → Fin (n + 1) → 𝔸} (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {G : (Fin (n + 1) → ℝ) → 𝔸} {G₀ : (Fin n → ℝ) → 𝔸} {l : List ℕ}
    (hl : IsFullChain n l) (hG : IsCollapseChain T G ((j : ℕ) :: l))
    (hG₀ : IsCollapseChain (fun a b => T (j.castSucc.succAbove a) (j.castSucc.succAbove b)) G₀ l)
    (E : 𝔸)
    (hkill : ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin n × Fin n =>
      T (j.castSucc.succAbove p.1) (j.castSucc.succAbove p.2)), ∀ b, T j.castSucc b * u * E = 0)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ orderedConfigs (n + 1)) :
    G x * E = G₀ (fun a => x (j.castSucc.succAbove a)) * E := by
  set A := Algebra.adjoin ℂ (range fun p : Fin n × Fin n =>
      T (j.castSucc.succAbove p.1) (j.castSucc.succAbove p.2))
  set V := (Subalgebra.toSubmodule A).map (LinearMap.mulRight ℂ E)
  have hstab : ∀ a b, ∀ y ∈ V, T a b * y ∈ V := by
    rintro a b _ ⟨u, hu, rfl⟩
    simp only [LinearMap.mulRight_apply, ← mul_assoc]
    by_cases ha : a = j.castSucc
    · rw [ha, hkill u hu b]; exact zero_mem _
    by_cases hb : b = j.castSucc
    · rw [hb, hT.symm, hkill u hu a]; exact zero_mem _
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
    exact ⟨_, A.mul_mem (Algebra.subset_adjoin ⟨(a, b), rfl⟩) hu, rfl⟩
  let B : Subalgebra ℂ 𝔸 :=
    { carrier := {X | ∀ y ∈ V, X * y ∈ V}
      one_mem' := fun y hy => by simpa using hy
      zero_mem' := fun y _ => by simp
      mul_mem' := fun hX hY y hy => by rw [mul_assoc]; exact hX _ (hY y hy)
      add_mem' := fun hX hY y hy => by rw [add_mul]; exact V.add_mem (hX y hy) (hY y hy)
      algebraMap_mem' := fun c y hy => by
        rw [← Algebra.smul_def]; exact V.smul_mem c hy }
  have : CompleteSpace B := FiniteDimensional.complete ℂ B
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  let f : B →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun := fun X => LinearMap.toContinuousLinearMap
        (((LinearMap.mulLeft ℂ (X : 𝔸)).comp V.subtype).codRestrict V fun y => X.2 _ y.2)
      map_add' := fun X Y => ContinuousLinearMap.ext fun y => Subtype.ext (add_mul (X : 𝔸) Y y)
      map_smul' := fun c X => ContinuousLinearMap.ext fun y => Subtype.ext
          (smul_mul_assoc c (X : 𝔸) y) }
  let ρ : B →ₐ[ℂ] (V →L[ℂ] V) :=
    AlgHom.ofLinearMap f (ContinuousLinearMap.ext fun y => Subtype.ext (one_mul (y : 𝔸)))
      fun X Y => ContinuousLinearMap.ext fun y => Subtype.ext (mul_assoc (X : 𝔸) Y y)
  set TB : Fin (n + 1) → Fin (n + 1) → B := fun a b => ⟨T a b, hstab a b⟩
  have hTB : IsInfinitesimalBraidFamily TB := ⟨fun a b => Subtype.ext (hT.symm a b),
    fun a => Subtype.ext (hT.diag a),
    fun h₁ h₂ h₃ h₄ h₅ h₆ => Subtype.ext (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆).eq,
    fun h₁ h₂ h₃ => Subtype.ext (hT.fourTerm h₁ h₂ h₃).eq⟩
  have hB := hM.comap_subalgebra B
  have hval : Continuous B.val := continuous_subtype_val
  have hρ : Continuous ρ := ρ.toLinearMap.continuous_of_finiteDimensional
  have hl' : IsFullChain (n + 1) ((j : ℕ) :: l) := ⟨Nat.succ_lt_succ j.isLt, hl⟩
  have hi := j.castSucc.succAbove_right_injective (n := n)
  obtain ⟨GB, hGB⟩ := exists_isCollapseChain hB hl' hTB (fun a b => hI a b)
  obtain ⟨FB, hFB⟩ := exists_isCollapseChain hB hl (isInfinitesimalBraidFamily_comp hTB hi)
    fun a b => hI _ _
  have hxs : (fun a => x (j.castSucc.succAbove a)) ∈ orderedConfigs n := fun a b hab =>
    hx ((Fin.strictMono_succAbove j.castSucc) hab)
  have hzero : ∀ b, ρ (TB j.castSucc b) = 0 := fun b =>
    ContinuousLinearMap.ext fun y => Subtype.ext (by
      obtain ⟨u, hu, he⟩ := y.2
      show T j.castSucc b * (y : 𝔸) = 0
      rw [← he, LinearMap.mulRight_apply, ← mul_assoc, hkill u hu b])
  have key := IsCollapseChain.map_eq_of_forall_map_eq_zero (𝔹 := V →L[ℂ] V) (φ := ρ) hB hρ hTB
    (fun a b => hI a b) hzero hGB hFB hx
  rw [hG.eqOn hM hT hI (hGB.map hval) hx, hG₀.eqOn hM (isInfinitesimalBraidFamily_comp hT hi)
    (fun a b => hI _ _) (hFB.map hval) hxs]
  exact congrArg Subtype.val (DFunLike.congr_fun key ⟨E, ⟨1, A.one_mem, one_mul E⟩⟩)

/-- The innermost cup is collapsed first, then the merged point onto its right neighbour, then the
outer cups. -/
theorem cupTreeChain_succ_succ : ∀ k : ℕ,
    cupTreeChain (k + 2) = (k + 1) :: (k + 1) :: cupTreeChain (k + 1)
  | 0 => rfl
  | k + 1 => by
    conv_lhs => rw [cupTreeChain, cupTreeChain_succ_succ k]
    rw [cupTreeChain]
    rfl

end Canon.NilpotentODE
