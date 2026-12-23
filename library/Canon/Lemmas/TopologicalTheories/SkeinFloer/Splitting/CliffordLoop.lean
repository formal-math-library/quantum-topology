/-
A loop on the Clifford torus which generates the group of one solid torus and dies in the other.
-/
import Canon.Lemmas.Casson.HandlebodyGroup
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Manifold3.Heegaard

/-!
# A meridian of the Clifford torus

In the genus one splitting of the three-sphere by the two solid tori `‖z₁‖ ≤ ‖z₂‖` and
`‖z₂‖ ≤ ‖z₁‖`, the circle `z ↦ (c, c z)` generates the fundamental group of the first solid torus
and is trivial in the second.

## Main results

* `FarTopology.SkeinFloer.Splitting.exists_clifford_meridian`
-/

open Set
open scoped unitInterval

namespace FarTopology.SkeinFloer.Splitting

/-- An element of the free group on one letter is a power of the letter. -/
theorem freeGroup_fin_one_eq_zpow (z : FreeGroup (Fin 1)) : ∃ k : ℤ, z = FreeGroup.of 0 ^ k := by
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨0, rfl⟩
  | of i => exact ⟨1, by rw [zpow_one, Subsingleton.elim i 0]⟩
  | inv_of i _ => exact ⟨-1, by rw [zpow_neg, zpow_one, Subsingleton.elim i 0]⟩
  | mul x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact ⟨i + j, (zpow_add _ _ _).symm⟩

/-- The Clifford torus carries a loop whose image is a free generator of the group of the first
solid torus and whose image in the second solid torus is trivial. -/
theorem exists_clifford_meridian :
    let A : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
      {p | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
    let B : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
      {p | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
    ∃ (x : ↥(A ∩ B)) (γ : FundamentalGroup ↥(A ∩ B) x),
      Function.Bijective (FreeGroup.lift fun _ : Fin 1 =>
        FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)) x γ) ∧
      FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)) x γ = 1 := by
  intro A B
  let S := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
  have hc : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < Real.sqrt (1 / 2) := by positivity
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  have hcn : ‖c‖ = Real.sqrt (1 / 2) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hmem : ∀ z : Circle, ((c, c * (z : ℂ)) : ℂ × ℂ) ∈ S := fun z => by
    show _ = (1 : ℝ)
    rw [norm_mul, Circle.norm_coe, mul_one, hcn, hc]
    norm_num
  have hAB : ∀ z : Circle, (⟨(c, c * (z : ℂ)), hmem z⟩ : S) ∈ A ∩ B := fun z => by
    constructor <;> simp [A, B, Circle.norm_coe]
  let f : C(Circle, ↥(A ∩ B)) := ⟨fun z => ⟨⟨(c, c * (z : ℂ)), hmem z⟩, hAB z⟩, by fun_prop⟩
  have hne : ∀ p : ↥A, ‖(p.1.1).2‖ ≠ 0 := fun p h0 => by
    have h1 : ‖(p.1.1).1‖ ≤ ‖(p.1.1).2‖ := p.2
    have h2 : ‖(p.1.1).1‖ ^ 2 + ‖(p.1.1).2‖ ^ 2 = 1 := p.1.2
    rw [h0] at h1 h2
    nlinarith [norm_nonneg (p.1.1).1]
  let q : C(↥A, Circle) := ⟨fun p => ⟨(p.1.1).2 / (‖(p.1.1).2‖ : ℂ), by
      simp [Submonoid.unitSphere, hne p]⟩, by
    exact Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
      fun p => Complex.ofReal_ne_zero.2 (hne p)) _⟩
  have hq : q.comp ((ContinuousMap.inclusion inter_subset_left).comp f) = ContinuousMap.id _ := by
    ext z
    show c * (z : ℂ) / (‖c * (z : ℂ)‖ : ℂ) = z
    rw [norm_mul, Circle.norm_coe, mul_one, hcn]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc0.ne')
  have hnull : ((ContinuousMap.inclusion inter_subset_right).comp f :
      C(Circle, ↥B)).Nullhomotopic := by
    have hd : ∀ r : unitInterval, 0 ≤ 1 - (1 - (r : ℝ)) ^ 2 / 2 := fun r => by
      nlinarith [r.2.1, r.2.2]
    have hsq : ∀ r : unitInterval, ∀ z : Circle,
        ‖((Real.sqrt (1 - (1 - (r : ℝ)) ^ 2 / 2) : ℝ) : ℂ)‖ ^ 2 +
          ‖((1 - (r : ℝ) : ℝ) : ℂ) * c * (z : ℂ)‖ ^ 2 = 1 := fun r z => by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, hcn, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (hd r), hc]
      ring
    have hle : ∀ r : unitInterval, ∀ z : Circle,
        ‖((1 - (r : ℝ) : ℝ) : ℂ) * c * (z : ℂ)‖ ≤
          ‖((Real.sqrt (1 - (1 - (r : ℝ)) ^ 2 / 2) : ℝ) : ℂ)‖ := fun r z => by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, hcn, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (hd r), hc]
      nlinarith [r.2.1, r.2.2]
    let G : C(unitInterval × Circle, ↥B) :=
      ⟨fun rz => ⟨⟨(((Real.sqrt (1 - (1 - (rz.1 : ℝ)) ^ 2 / 2) : ℝ) : ℂ),
        ((1 - (rz.1 : ℝ) : ℝ) : ℂ) * c * (rz.2 : ℂ)), hsq rz.1 rz.2⟩, hle rz.1 rz.2⟩, by fun_prop⟩
    exact ⟨G (1, 1), ⟨{
      toContinuousMap := G
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        show (((Real.sqrt (1 - (1 - (0 : ℝ)) ^ 2 / 2) : ℝ) : ℂ),
          ((1 - (0 : ℝ) : ℝ) : ℂ) * c * (z : ℂ)) = (c, c * (z : ℂ))
        norm_num [c]))
      map_one_left := fun z => Subtype.ext (Subtype.ext (by simp [G])) }⟩⟩
  let α : FundamentalGroup Circle 1 :=
    (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)
  refine ⟨f 1, FundamentalGroup.map f 1 α, ?_, ?_⟩
  swap
  · rw [← FundamentalGroup.map_comp_apply]
    exact FundamentalGroup.map_eq_one_of_nullhomotopic _ hnull 1 α
  set a := FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)) (f 1)
    (FundamentalGroup.map f 1 α)
  let L : FundamentalGroup ↥A ((ContinuousMap.inclusion inter_subset_left) (f 1)) →*
      Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv
      (q ((ContinuousMap.inclusion inter_subset_left) (f 1)))).toMonoidHom.comp
      (FundamentalGroup.map q ((ContinuousMap.inclusion inter_subset_left) (f 1)))
  have key : ∀ k : C(Circle, Circle), k = ContinuousMap.id _ →
      Circle.fundamentalGroupEquiv (k 1) (FundamentalGroup.map k 1 α) = Multiplicative.ofAdd 1 := by
    rintro k rfl
    rw [FundamentalGroup.map_id_apply]
    exact (Circle.fundamentalGroupEquiv 1).apply_symm_apply _
  have hL : L a = Multiplicative.ofAdd 1 := by
    have h := key _ hq
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
    exact h
  obtain ⟨e₀, -⟩ := Manifold3.isHeegaardSplitting_clifford.exists_homeomorph_fst
  obtain ⟨b⟩ := Manifold3.nonempty_freeGroupBasis_of_homeomorph_handlebody e₀
    ((ContinuousMap.inclusion inter_subset_left) (f 1) : ↥A)
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun δ => ?_⟩
  · obtain ⟨k, rfl⟩ := freeGroup_fin_one_eq_zpow z
    rw [map_zpow, FreeGroup.lift_apply_of] at hz
    have hk := congrArg L hz
    rw [map_zpow, map_one L, hL, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul, mul_one] at hk
    rw [hk, zpow_zero]
  obtain ⟨m, hm⟩ := freeGroup_fin_one_eq_zpow (b.repr a)
  obtain ⟨k, hk⟩ := freeGroup_fin_one_eq_zpow (b.repr δ)
  have hmm : m * Multiplicative.toAdd (L (b.repr.symm (FreeGroup.of 0))) = 1 := by
    have h := congrArg (fun z => Multiplicative.toAdd (L (b.repr.symm z))) hm
    simp only [MulEquiv.symm_apply_apply, hL, map_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h
    exact h.symm
  refine ⟨FreeGroup.of 0 ^ (m * k), b.repr.injective ?_⟩
  rw [map_zpow, FreeGroup.lift_apply_of, map_zpow, hm, hk, ← zpow_mul, ← mul_assoc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with rfl | rfl <;> norm_num

end FarTopology.SkeinFloer.Splitting
