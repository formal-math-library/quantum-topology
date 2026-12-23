/-
An isotopy of the sphere between homeomorphisms fixing a point can be chosen to fix it.
-/
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Topology.DiscPush
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.MappingClassGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Isotopies of the sphere that fix the point at infinity

A homeomorphism of the sphere `OnePoint ℂ` that fixes `∞` and is isotopic to the identity is
isotopic to it through homeomorphisms fixing `∞`.  Along an isotopy `∞` describes a loop, which
is followed by a family of Möbius transformations, pieced together from translations and from
translations conjugated by the inversion; the last member fixes `∞`, so it is affine.

## Main definitions

* `Homeomorph.IsMoebius f`: `f` is a Möbius transformation.

## Main results

* `Homeomorph.exists_isMoebius_follows`: a path of the sphere that starts at `∞` is followed by a
  family of Möbius transformations that starts at the identity.
* `Homeomorph.isotopicThrough_fixing_infty`: the statement above.
-/

open OnePoint Set Filter Topology MarkedSurface
open scoped unitInterval MatrixGroups

namespace Homeomorph

/-- The homeomorphism `f` of the sphere is a Möbius transformation. -/
def IsMoebius (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  ∃ M : GL (Fin 2) ℂ, ∀ x, f x = M • x

/-- The identity is a Möbius transformation. -/
theorem isMoebius_one : IsMoebius 1 :=
  ⟨1, fun x => (one_smul _ x).symm⟩

/-- Composites of Möbius transformations are Möbius transformations. -/
theorem IsMoebius.mul {f g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hf : IsMoebius f) (hg : IsMoebius g) :
    IsMoebius (f * g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M * N, fun x => by rw [mul_smul, ← hN, ← hM]; rfl⟩

/-- The translation `z ↦ z + b` of the sphere is a Möbius transformation. -/
theorem isMoebius_translation (b : ℂ) :
    IsMoebius (MarkedSurface.affineHomeomorph 1 b one_ne_zero).onePointCongr := by
  refine ⟨Matrix.GeneralLinearGroup.upperRightHom b, fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite]
  | coe z => simp [smul_some_eq_ite, affineHomeomorph_apply]

/-- The inversion of the sphere is a Möbius transformation. -/
theorem isMoebius_sphereInv : IsMoebius sphereInv := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, sphereInv_infty, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [smul_some_eq_ite, sphereInv_zero, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [smul_some_eq_ite, sphereInv_coe hz, hz, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- A Möbius transformation fixing `∞` is affine. -/
theorem IsMoebius.exists_affine {f : OnePoint ℂ ≃ₜ OnePoint ℂ} (hf : IsMoebius f)
    (h : f ∞ = ∞) :
    ∃ (a b : ℂ) (ha : a ≠ 0), f = (MarkedSurface.affineHomeomorph a b ha).onePointCongr := by
  obtain ⟨M, hM⟩ := hf
  have h10 : M 1 0 = 0 := smul_infty_eq_self_iff.1 ((hM ∞).symm.trans h)
  have hdet : M 0 0 * M 1 1 ≠ 0 := by
    have h' := M.det_ne_zero
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h'
  refine ⟨M 0 0 / M 1 1, M 0 1 / M 1 1,
    div_ne_zero (left_ne_zero_of_mul hdet) (right_ne_zero_of_mul hdet), ?_⟩
  ext x
  induction x using OnePoint.rec with
  | infty => exact h
  | coe z =>
    rw [hM, smul_some_eq_ite]
    simp only [h10, zero_mul, zero_add, right_ne_zero_of_mul hdet, if_false]
    simp [affineHomeomorph_apply]
    ring

/-- An affine transformation of the sphere is isotopic to the identity fixing `∞`. -/
theorem isotopicThrough_fixing_affine (a b : ℂ) (ha : a ≠ 0) :
    IsotopicThrough (fixing {(∞ : OnePoint ℂ)}) 1 (MarkedSurface.affineHomeomorph a b ha).onePointCongr := by
  refine isotopicThrough_iff.2 ⟨⟨fun p => (MarkedSurface.affineHomeomorph
    (Complex.exp ((p.1 : ℝ) * Complex.log a)) ((p.1 : ℝ) * b)
    (Complex.exp_ne_zero _)).onePointCongr p.2, continuous_onePointCongr_affine
      (fun t : I => Complex.exp ((t : ℝ) * Complex.log a)) (fun t : I => ((t : ℝ) : ℂ) * b)
      (by fun_prop) (by fun_prop) fun _ => Complex.exp_ne_zero _⟩,
    fun x => ?_, fun x => ?_, fun t => ⟨(MarkedSurface.affineHomeomorph
      (Complex.exp ((t : ℝ) * Complex.log a)) ((t : ℝ) * b)
      (Complex.exp_ne_zero _)).onePointCongr, fun x hx => ?_, fun x => rfl⟩⟩
  · induction x using OnePoint.rec <;> simp [affineHomeomorph_apply]
  · induction x using OnePoint.rec <;> simp [affineHomeomorph_apply, Complex.exp_log ha]
  · rw [mem_singleton_iff.1 hx]
    rfl

/-- A path in the plane is followed from its starting point by translations of the sphere. -/
theorem exists_translation_follows {c : I → ℂ} (hc : Continuous c) (s : I) :
    ∃ A : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Continuous (fun p : I × OnePoint ℂ => A p.1 p.2) ∧
      (∀ t, IsMoebius (A t)) ∧ (∀ t, c t = c s → A t = 1) ∧
      ∀ t, A t (c s : OnePoint ℂ) = (c t : OnePoint ℂ) := by
  refine ⟨fun t => (MarkedSurface.affineHomeomorph 1 (c t - c s) one_ne_zero).onePointCongr,
    continuous_onePointCongr_affine (fun _ : I => (1 : ℂ)) (fun t => c t - c s) continuous_const
      (by fun_prop) fun _ => one_ne_zero,
    fun t => isMoebius_translation _, fun t ht => ?_, fun t => ?_⟩
  · ext x
    induction x using OnePoint.rec <;> simp [affineHomeomorph_apply, ht]
  · simp [affineHomeomorph_apply]

/-- A path of the sphere that avoids `∞`, or that avoids `0`, is followed by Möbius
transformations from any of its points. -/
theorem exists_step_follows {c : I → OnePoint ℂ} (hc : Continuous c) (s : I)
    (h : (∀ t, c t ≠ ∞) ∨ ∀ t, sphereInv (c t) ≠ ∞) :
    ∃ A : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Continuous (fun p : I × OnePoint ℂ => A p.1 p.2) ∧
      (∀ t, IsMoebius (A t)) ∧ (∀ t, c t = c s → A t = 1) ∧ ∀ t, A t (c s) = c t := by
  -- the case of a path in the plane
  have key : ∀ d : I → OnePoint ℂ, Continuous d → (∀ t, d t ≠ ∞) →
      ∃ A : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Continuous (fun p : I × OnePoint ℂ => A p.1 p.2) ∧
        (∀ t, IsMoebius (A t)) ∧ (∀ t, d t = d s → A t = 1) ∧ ∀ t, A t (d s) = d t := by
    intro d hd hne
    choose e he using fun t => ne_infty_iff_exists.1 (hne t)
    have hec : Continuous e :=
      isOpenEmbedding_coe.isInducing.continuous_iff.2 (hd.congr fun t => (he t).symm)
    obtain ⟨A, hA, hM, h1, hAs⟩ := exists_translation_follows hec s
    refine ⟨A, hA, hM, fun t ht => h1 t (coe_injective ?_), fun t => ?_⟩
    · rw [he t, he s, ht]
    · rw [← he s, ← he t]
      exact hAs t
  rcases h with h | h
  · exact key c hc h
  · obtain ⟨A, hA, hM, h1, hAs⟩ := key (fun t => sphereInv (c t))
      (sphereInv.continuous.comp hc) h
    refine ⟨fun t => sphereInv * A t * sphereInv,
      sphereInv.continuous.comp (hA.comp (continuous_fst.prodMk
        (sphereInv.continuous.comp continuous_snd))),
      fun t => (isMoebius_sphereInv.mul (hM t)).mul isMoebius_sphereInv, fun t ht => ?_,
      fun t => ?_⟩
    · dsimp only
      rw [h1 t (by rw [ht]), mul_one]
      ext x
      exact sphereInv_sphereInv x
    · show sphereInv (A t (sphereInv (c s))) = c t
      rw [hAs t, sphereInv_sphereInv]

/-- **Following a path of the sphere.**  A path that starts at `∞` is followed by a continuous
family of Möbius transformations that starts at the identity. -/
theorem exists_isMoebius_follows (c : I → OnePoint ℂ) (hc : Continuous c) (h0 : c 0 = ∞) :
    ∃ L : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Continuous (fun p : I × OnePoint ℂ => L p.1 p.2) ∧
      L 0 = 1 ∧ (∀ t, IsMoebius (L t)) ∧ ∀ t, L t ∞ = c t := by
  obtain ⟨τ, hτ0, hτmono, ⟨N, hN⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : Bool => {t : I | (bif i then sphereInv (c t) else c t) ≠ ∞})
      (fun i => isOpen_ne_fun (by cases i <;> simp <;> fun_prop) continuous_const)
      (fun t _ => mem_iUnion.2 <| by
        by_cases ht : c t = ∞
        · exact ⟨true, show sphereInv (c t) ≠ ∞ by
            rw [ht, sphereInv_infty]; exact coe_ne_infty 0⟩
        · exact ⟨false, ht⟩)
  have key : ∀ k, ∃ L : I → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun p : I × OnePoint ℂ => L p.1 p.2) ∧ L 0 = 1 ∧ (∀ t, IsMoebius (L t)) ∧
        ∀ t, L t ∞ = c (min t (τ k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1, continuous_snd, rfl, fun _ => isMoebius_one, fun t => ?_⟩
      rw [hτ0, min_eq_right unitInterval.nonneg', h0]
      rfl
    | succ k ih =>
      obtain ⟨L, hL, hL0, hLM, hLc⟩ := ih
      obtain ⟨i, hi⟩ := hcov k
      have hle : τ k ≤ τ (k + 1) := hτmono (Nat.le_succ k)
      let d : I → OnePoint ℂ := fun t => c (max (τ k) (min t (τ (k + 1))))
      have hd : Continuous d := hc.comp (by fun_prop)
      have hmem : ∀ t, max (τ k) (min t (τ (k + 1))) ∈ Icc (τ k) (τ (k + 1)) := fun t =>
        ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
      have hd0 : d 0 = c (τ k) := by
        simp only [d, min_eq_left (unitInterval.nonneg' (t := τ (k + 1))),
          max_eq_left (unitInterval.nonneg' (t := τ k))]
      obtain ⟨A, hA, hAM, hA1, hAd⟩ := exists_step_follows hd 0 (by
        cases i
        · exact Or.inl fun t => hi (hmem t)
        · exact Or.inr fun t => hi (hmem t))
      refine ⟨fun t => A t * L t, hA.comp (continuous_fst.prodMk hL), ?_,
        fun t => (hAM t).mul (hLM t), fun t => ?_⟩
      · show A 0 * L 0 = 1
        rw [hA1 0 rfl, hL0, one_mul]
      · show A t (L t ∞) = _
        rw [hLc]
        rcases le_total t (τ k) with ht | ht
        · have h1 : d t = d 0 := by
            rw [hd0]
            simp only [d, min_eq_left (ht.trans hle), max_eq_left ht]
          rw [hA1 t h1, min_eq_left ht, min_eq_left (ht.trans hle)]
          rfl
        · rw [min_eq_right ht, ← hd0, hAd t]
          simp only [d, max_eq_right (le_min ht hle)]
  obtain ⟨L, hL, hL0, hLM, hLc⟩ := key N
  exact ⟨L, hL, hL0, hLM, fun t => by rw [hLc, hN N le_rfl, min_eq_left unitInterval.le_one']⟩

/-- **Fixing `∞` along an isotopy.**  A homeomorphism of the sphere that fixes `∞` and is
isotopic to the identity is isotopic to it through homeomorphisms that fix `∞`. -/
theorem isotopicThrough_fixing_infty {g : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hg : g.IsotopicB (Homeomorph.refl _)) (h : g ∞ = ∞) :
    IsotopicThrough (fixing {(∞ : OnePoint ℂ)}) 1 g := by
  obtain ⟨F, hF0, hF1, hF⟩ := isotopic_iff.1 hg.symm
  obtain ⟨L, hL, hL0, hLM, hLc⟩ := exists_isMoebius_follows (fun t => F (t, ∞)) (by fun_prop)
    (hF0 ∞)
  obtain ⟨Li, hLi, hLi1, hLi2⟩ := DiscPush.exists_continuous_inverse hL fun t => (L t).bijective
  have hLis : ∀ t x, Li (t, x) = (L t).symm x := fun t x =>
    (L t).injective (by rw [apply_symm_apply]; exact hLi2 t x)
  -- the isotopy corrected by the Möbius transformations
  have h1 : IsotopicThrough (fixing {(∞ : OnePoint ℂ)}) 1 ((L 1).symm * g) := by
    refine isotopicThrough_iff.2 ⟨⟨fun p => Li (p.1, F p), hLi.comp (continuous_fst.prodMk
      F.continuous)⟩, fun x => ?_, fun x => ?_,
      fun t => ⟨(hF t).homeomorph.trans (L t).symm, fun x hx => ?_, fun x => ?_⟩⟩
    · show Li (0, F (0, x)) = x
      rw [hF0, hLis, hL0]
      rfl
    · show Li (1, F (1, x)) = _
      rw [hF1, hLis]
      rfl
    · rw [mem_singleton_iff.1 hx]
      show (L t).symm (F (t, ∞)) = ∞
      rw [← hLc t, symm_apply_apply]
    · show (L t).symm (F (t, x)) = Li (t, F (t, x))
      rw [hLis]
  have hfix : L 1 ∞ = ∞ := by rw [hLc 1, hF1, h]
  obtain ⟨a, b, ha, hab⟩ := (hLM 1).exists_affine hfix
  have h2 := (isotopicThrough_fixing_affine a b ha).mul h1
  rw [← hab, one_mul] at h2
  convert h2 using 1
  ext x
  exact ((L 1).apply_symm_apply (g x)).symm

end Homeomorph
