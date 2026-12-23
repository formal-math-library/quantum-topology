/-
A straight line of the punctured torus that dies under a map with commutative image.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis
import Canon.Lemmas.FundamentalGroup.PuncturedTorusLoop
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.Surface.TorusSeparation
import Mathlib.RingTheory.Int.Basic

/-!
# A line in the kernel

The straight lines of coprime slope that miss the puncture are simple, do not separate the
punctured torus, and their classes have the slopes as their windings.  A map of the punctured
torus into a space with free groups whose image in the group is commutative factors through the
windings, so it kills one of the lines.

## Main results

* `Manifold3.SeifertIsotopy.exists_null_line_of_commute`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Surface FundamentalGroup
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A slope orthogonal to a vector, with coprime entries. -/
theorem exists_isCoprime_orthogonal (m n : ℤ) :
    ∃ p q : ℤ, IsCoprime p q ∧ m * p + n * q = 0 := by
  rcases Nat.eq_zero_or_pos (Int.gcd m n) with h | h
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨1, 0, isCoprime_one_left, by simp⟩
  · obtain ⟨m', n', hc, hm, hn⟩ := Int.exists_gcd_one h
    refine ⟨n', -m', (Int.isCoprime_iff_gcd_eq_one.2 hc).symm.neg_right, ?_⟩
    generalize (Int.gcd m n : ℤ) = g at hm hn
    subst hm hn
    ring

/-- The torus without one point whose second coordinate is not `1`, less the circle of the points
with second coordinate `1`, is connected. -/
theorem isPreconnected_circle_prod_diff_point (a : Circle × Circle) :
    IsPreconnected ({x : Circle × Circle | x.2 ≠ 1} \ {a}) := by
  have hπ := Real.pi_pos
  have h1 : Circle.exp π ≠ 1 := Surface.puncturedTorus.exp_ne_one_of_mem hπ (by linarith)
  have h2 : Circle.exp (π / 2) ≠ 1 :=
    Surface.puncturedTorus.exp_ne_one_of_mem (by linarith) (by linarith)
  have h12 : Circle.exp π ≠ Circle.exp (π / 2) := fun h => h2 (by
    have : Circle.exp (π / 2) * Circle.exp (π / 2) = Circle.exp (π / 2) := by
      rw [← Circle.exp_add, add_halves, h]
    exact mul_eq_left.1 this)
  obtain ⟨z', hz'⟩ : ∃ z : Circle, z ≠ a.1 := by
    rcases eq_or_ne a.1 1 with h | h
    exacts [⟨_, h ▸ h1⟩, ⟨1, h.symm⟩]
  obtain ⟨w', hw1, hwa⟩ : ∃ w : Circle, w ≠ 1 ∧ w ≠ a.2 := by
    rcases eq_or_ne a.2 (Circle.exp π) with h | h
    exacts [⟨_, h2, fun e => h12 (h.symm.trans e.symm)⟩, ⟨_, h1, h.symm⟩]
  set S := {x : Circle × Circle | x.2 ≠ 1} \ {a}
  have hcol : ∀ z, z ≠ a.1 → IsPreconnected ({z} ×ˢ {w : Circle | w ≠ 1}) ∧
      ({z} ×ˢ {w : Circle | w ≠ 1}) ⊆ S := fun z hz =>
    ⟨isPreconnected_singleton.prod isConnected_circle_ne_one.isPreconnected,
      fun x hx => ⟨hx.2, fun e => hz (by rw [← (mem_singleton_iff.1 e)]; exact hx.1.symm)⟩⟩
  have hrow : ∀ w, w ≠ 1 → w ≠ a.2 → IsPreconnected ((univ : Set Circle) ×ˢ {w}) ∧
      ((univ : Set Circle) ×ˢ {w}) ⊆ S := fun w hw hwa =>
    ⟨isPreconnected_univ.prod isPreconnected_singleton,
      fun x hx => ⟨fun e => hw ((mem_singleton_iff.1 hx.2).symm.trans e),
        fun e => hwa (by rw [← (mem_singleton_iff.1 e)]; exact hx.2.symm)⟩⟩
  obtain ⟨hR, hRS⟩ := hrow w' hw1 hwa
  obtain ⟨hC, hCS⟩ := hcol z' hz'
  have hbase : IsPreconnected ((univ : Set Circle) ×ˢ {w'} ∪ {z'} ×ˢ {w : Circle | w ≠ 1}) :=
    hR.union (z', w') ⟨trivial, rfl⟩ ⟨rfl, hw1⟩ hC
  refine isPreconnected_of_forall (z', w') fun y hy => ?_
  by_cases h : y.1 = a.1
  · have hya : y.2 ≠ a.2 := fun e => hy.2 (Prod.ext h e)
    obtain ⟨hY, hYS⟩ := hrow y.2 hy.1 hya
    exact ⟨_, union_subset (union_subset hRS hCS) hYS, Or.inl (Or.inl ⟨trivial, rfl⟩),
      Or.inr ⟨trivial, rfl⟩, hbase.union (z', y.2) (Or.inr ⟨rfl, hy.1⟩) ⟨trivial, rfl⟩ hY⟩
  · obtain ⟨hY, hYS⟩ := hcol y.1 h
    exact ⟨_, union_subset (union_subset hRS hCS) hYS, Or.inl (Or.inl ⟨trivial, rfl⟩),
      Or.inr ⟨rfl, hy.1⟩, hbase.union (y.1, w') (Or.inl ⟨trivial, rfl⟩) ⟨rfl, hw1⟩ hY⟩

/-- A line of coprime slope that misses the puncture. -/
theorem exists_puncturedTorus_line {p q : ℤ} (hpq : IsCoprime p q) :
    ∃ (ℓ : C(Circle, Surface.puncturedTorus)) (α β : ℝ), Injective ℓ ∧ IsPreconnected (range ℓ)ᶜ ∧
      ∀ z, (ℓ z : Circle × Circle) = (Circle.exp α * z ^ p, Circle.exp β * z ^ q) := by
  obtain ⟨a, b, hab⟩ := hpq
  set α : ℝ := π
  set β : ℝ := ((q : ℝ) - 1) * π / p
  set c := Circle.exp α
  set d := Circle.exp β
  have hoff : ∀ z : Circle, ¬(c * z ^ p = 1 ∧ d * z ^ q = 1) := by
    rintro z ⟨h1, h2⟩
    have h : c ^ q = d ^ p := by
      calc c ^ q = (c * z ^ p) ^ q * (z ^ (p * q))⁻¹ := by
            rw [mul_zpow, ← zpow_mul, mul_inv_cancel_right]
        _ = (d * z ^ q) ^ p * (z ^ (p * q))⁻¹ := by rw [h1, h2, one_zpow, one_zpow]
        _ = d ^ p := by rw [mul_zpow, ← zpow_mul, mul_comm q p, mul_inv_cancel_right]
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, Circle.exp_eq_exp] at h
    obtain ⟨k, hk⟩ := h
    simp only [zsmul_eq_mul, α, β] at hk
    rcases eq_or_ne p 0 with rfl | hp
    · simp at hk hab
      have e : (q : ℝ) = 2 * (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have e' : q = 2 * k := by exact_mod_cast e
      have : (2 : ℤ) ∣ 1 := ⟨b * k, by rw [← hab, e']; ring⟩
      omega
    · have e : ((q : ℝ) - (q - 1)) * π = (2 * k) * π := by
        field_simp at hk ⊢
        linarith
      have e' : (1 : ℝ) = 2 * (k : ℝ) := by
        have := mul_right_cancel₀ Real.pi_ne_zero e
        linarith
      have e'' : (1 : ℤ) = 2 * k := by exact_mod_cast e'
      omega
  let F : Circle × Circle → Circle × Circle := fun x =>
    (c * (x.1 ^ p * x.2 ^ (-b)), d * (x.1 ^ q * x.2 ^ a))
  let G : Circle × Circle → Circle × Circle := fun y =>
    ((y.1 / c) ^ a * (y.2 / d) ^ b, (y.1 / c) ^ (-q) * (y.2 / d) ^ p)
  have hlin : ∀ (x y : Circle) (i j k l : ℤ),
      (i + k = 1 → j + l = 0 → x ^ i * y ^ j * (x ^ k * y ^ l) = x) ∧
        (i + k = 0 → j + l = 1 → x ^ i * y ^ j * (x ^ k * y ^ l) = y) := fun x y i j k l => by
    constructor <;> intro h h' <;>
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, h, h'] <;> simp
  let Φ : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := F
      invFun := G
      left_inv := fun x => by
        simp only [F, G, mul_div_cancel_left, mul_zpow, ← zpow_mul]
        exact Prod.ext ((hlin _ _ _ _ _ _).1 (by linarith) (by ring))
          ((hlin _ _ _ _ _ _).2 (by ring) (by linarith))
      right_inv := fun y => by
        simp only [F, G, mul_zpow, ← zpow_mul]
        refine Prod.ext ?_ ?_
        · show c * _ = y.1
          rw [(hlin _ _ _ _ _ _).1 (by linarith) (by ring), mul_div_cancel]
        · show d * _ = y.2
          rw [(hlin _ _ _ _ _ _).2 (by ring) (by linarith), mul_div_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ : ∀ z : Circle, Φ (z, 1) = (c * z ^ p, d * z ^ q) := fun z => by
    show F (z, 1) = _
    simp [F]
  let ℓ : C(Circle, Surface.puncturedTorus) :=
    ⟨fun z => ⟨(c * z ^ p, d * z ^ q), fun h => hoff z (Prod.ext_iff.1 h)⟩, by fun_prop⟩
  refine ⟨ℓ, α, β, fun z w h => ?_, ?_, fun _ => rfl⟩
  · have h' : Φ (z, 1) = Φ (w, 1) := by
      rw [hΦ, hΦ]
      exact congrArg Subtype.val h
    exact congrArg Prod.fst (Φ.injective h')
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' (range ℓ)ᶜ =
        Φ '' ({x : Circle × Circle | x.2 ≠ 1} \ {Φ.symm 1}) := by
      ext y
      constructor
      · rintro ⟨⟨y, hy⟩, hyr, rfl⟩
        refine ⟨Φ.symm y, ⟨fun h2 => hyr ⟨(Φ.symm y).1, Subtype.ext ?_⟩, fun h1 => hy ?_⟩,
          Φ.apply_symm_apply y⟩
        · show (c * _ ^ p, d * _ ^ q) = y
          rw [← hΦ, ← h2, Φ.apply_symm_apply]
        · exact Φ.symm.injective (mem_singleton_iff.1 h1)
      · rintro ⟨x, ⟨hx2, hx1⟩, rfl⟩
        have hmem : Φ x ∈ Surface.puncturedTorus := fun h => hx1 (by
          rw [mem_singleton_iff, ← h, Φ.symm_apply_apply])
        refine ⟨⟨Φ x, hmem⟩, ?_, rfl⟩
        rintro ⟨z, hz⟩
        have hz' : Φ (z, 1) = Φ x := by
          rw [hΦ]
          exact congrArg Subtype.val hz
        exact hx2 (by rw [← Φ.injective hz'])
    exact Eq.subst (motive := IsPreconnected) e.symm
      ((isPreconnected_circle_prod_diff_point _).image _ Φ.continuous.continuousOn)

/-- The winding of a loop of the punctured torus under a coordinate. -/
def windingHom (F : C(Surface.puncturedTorus, Circle)) :
    FundamentalGroup Surface.puncturedTorus Surface.puncturedTorus.basePoint →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv _).toMonoidHom.comp
    (FundamentalGroup.map F Surface.puncturedTorus.basePoint)

/-- The winding is read off a lift of the coordinate of the loop. -/
theorem windingHom_eq {F : C(Surface.puncturedTorus, Circle)}
    {g : FundamentalGroup Surface.puncturedTorus Surface.puncturedTorus.basePoint}
    {γ : C(Circle, Surface.puncturedTorus)} (hg : RepresentsLoop g γ) (θ : ℝ) (k : ℤ)
    (h : ∀ z, F (γ z) = Circle.exp θ * z ^ k) : windingHom F g = Multiplicative.ofAdd k := by
  refine (Circle.fundamentalGroupEquiv_map_eq_of_representsLoop F hg).trans
    ((Circle.fundamentalGroupEquiv_apply_eq_iff ((circleLoop γ).map F.continuous)
      ⟨fun t => θ + k * (2 * π * t), by fun_prop⟩ (fun t => ?_) k).2 (by simp))
  show _ = F (γ (Circle.exp (2 * π * t)))
  rw [h, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add]
  rfl

/-- The windings of the first coordinate circle through the base point. -/
theorem windingHom_loopFst {fst' snd' : C(Surface.puncturedTorus, Circle)}
    (h₁ : ∀ x, fst' x = (x : Circle × Circle).1) (h₂ : ∀ x, snd' x = (x : Circle × Circle).2) :
    windingHom fst' (fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopFst)) =
        Multiplicative.ofAdd 1 ∧
      windingHom snd' (fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopFst)) =
        Multiplicative.ofAdd 0 := by
  refine ⟨(Circle.fundamentalGroupEquiv_apply_eq_iff
    (Surface.puncturedTorus.loopFst.map fst'.continuous)
    ⟨fun t => (1 - (t : ℝ)) * π + t * (3 * π), by fun_prop⟩ (fun t => ?_) 1).2 (by simp; ring),
    (Circle.fundamentalGroupEquiv_apply_eq_iff
      (Surface.puncturedTorus.loopFst.map snd'.continuous)
      ⟨fun t => (1 - (t : ℝ)) * π + t * π, by fun_prop⟩ (fun t => ?_) 0).2 (by simp)⟩
  · show _ = fst' (Surface.puncturedTorus.loopFst t)
    rw [h₁]
    show _ = (Surface.puncturedTorus.expPair (Path.segment _ _ t)).1
    rw [Surface.puncturedTorus.segment_coord]
    rfl
  · show _ = snd' (Surface.puncturedTorus.loopFst t)
    rw [h₂]
    show _ = (Surface.puncturedTorus.expPair (Path.segment _ _ t)).2
    rw [Surface.puncturedTorus.segment_coord]
    rfl

/-- The windings of the second coordinate circle through the base point. -/
theorem windingHom_loopSnd {fst' snd' : C(Surface.puncturedTorus, Circle)}
    (h₁ : ∀ x, fst' x = (x : Circle × Circle).1) (h₂ : ∀ x, snd' x = (x : Circle × Circle).2) :
    windingHom fst' (fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopSnd)) =
        Multiplicative.ofAdd 0 ∧
      windingHom snd' (fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopSnd)) =
        Multiplicative.ofAdd 1 := by
  refine ⟨(Circle.fundamentalGroupEquiv_apply_eq_iff
    (Surface.puncturedTorus.loopSnd.map fst'.continuous)
    ⟨fun t => (1 - (t : ℝ)) * π + t * π, by fun_prop⟩ (fun t => ?_) 0).2 (by simp),
    (Circle.fundamentalGroupEquiv_apply_eq_iff
      (Surface.puncturedTorus.loopSnd.map snd'.continuous)
      ⟨fun t => (1 - (t : ℝ)) * π + t * (3 * π), by fun_prop⟩ (fun t => ?_) 1).2 (by simp; ring)⟩
  · show _ = fst' (Surface.puncturedTorus.loopSnd t)
    rw [h₁]
    show _ = (Surface.puncturedTorus.expPair (Path.segment _ _ t)).1
    rw [Surface.puncturedTorus.segment_coord]
    rfl
  · show _ = snd' (Surface.puncturedTorus.loopSnd t)
    rw [h₂]
    show _ = (Surface.puncturedTorus.expPair (Path.segment _ _ t)).2
    rw [Surface.puncturedTorus.segment_coord]
    rfl

/-- **A null line.** A map of the punctured torus into a space whose group is free, with
commutative image, kills a straight line. -/
theorem exists_null_line_of_commute {A : Type*} [TopologicalSpace A]
    (ρ : C(Surface.puncturedTorus, A))
    [IsFreeGroup (FundamentalGroup A (ρ Surface.puncturedTorus.basePoint))]
    (hcomm : ∀ g h, Commute (FundamentalGroup.map ρ Surface.puncturedTorus.basePoint g)
      (FundamentalGroup.map ρ Surface.puncturedTorus.basePoint h)) :
    ∃ ℓ : C(Circle, Surface.puncturedTorus), Injective ℓ ∧ IsPreconnected (range ℓ)ᶜ ∧
      (ρ.comp ℓ).Nullhomotopic := by
  set φ := FundamentalGroup.map ρ Surface.puncturedTorus.basePoint with hφdef
  obtain ⟨u, -, hu⟩ := IsFreeGroup.exists_le_zpowers_of_isMulCommutative φ.range (by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact hcomm g h)
  obtain ⟨ψ, hψ0, hψ1⟩ := Surface.puncturedTorus.exists_mulEquiv_freeGroup
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (hu ⟨fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopFst), rfl⟩)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (hu ⟨fromPath (Path.Homotopic.Quotient.mk Surface.puncturedTorus.loopSnd), rfl⟩)
  obtain ⟨p, q, hpq, hzero⟩ := exists_isCoprime_orthogonal m n
  let fst' : C(Surface.puncturedTorus, Circle) := ⟨fun x => (x : Circle × Circle).1, by fun_prop⟩
  let snd' : C(Surface.puncturedTorus, Circle) := ⟨fun x => (x : Circle × Circle).2, by fun_prop⟩
  let χ := windingHom fst' ^ m * windingHom snd' ^ n
  have hχ : ∀ g i j, windingHom fst' g = Multiplicative.ofAdd i →
      windingHom snd' g = Multiplicative.ofAdd j →
      χ g = Multiplicative.ofAdd (m * i + n * j) := fun g i j h₁ h₂ => by
    show windingHom fst' g ^ m * windingHom snd' g ^ n = _
    rw [h₁, h₂, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, smul_eq_mul, smul_eq_mul]
  have hu' : ∀ k, zpowersHom _ u (Multiplicative.ofAdd k) = u ^ k := fun k => rfl
  have hφ : φ.comp ψ.symm.toMonoidHom = ((zpowersHom _ u).comp χ).comp ψ.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    obtain ⟨a1, a2⟩ := windingHom_loopFst (fst' := fst') (snd' := snd') (fun _ => rfl) fun _ => rfl
    obtain ⟨b1, b2⟩ := windingHom_loopSnd (fst' := fst') (snd' := snd') (fun _ => rfl) fun _ => rfl
    fin_cases i
    · show φ (ψ.symm (FreeGroup.of 0)) = zpowersHom _ u (χ (ψ.symm (FreeGroup.of 0)))
      rw [← hψ0, ψ.symm_apply_apply, hχ _ _ _ a1 a2, hu', ← hm]
      simp
    · show φ (ψ.symm (FreeGroup.of 1)) = zpowersHom _ u (χ (ψ.symm (FreeGroup.of 1)))
      rw [← hψ1, ψ.symm_apply_apply, hχ _ _ _ b1 b2, hu', ← hn]
      simp
  obtain ⟨ℓ, α, β, hinj, hcompl, hℓ⟩ := exists_puncturedTorus_line hpq
  refine ⟨ℓ, hinj, hcompl, ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop Surface.puncturedTorus.basePoint ℓ
  have w1 : windingHom fst' g = Multiplicative.ofAdd p :=
    windingHom_eq hg α p fun z => congrArg Prod.fst (hℓ z)
  have w2 : windingHom snd' g = Multiplicative.ofAdd q :=
    windingHom_eq hg β q fun z => congrArg Prod.snd (hℓ z)
  refine (hg.map ρ).eq_one_iff_nullhomotopic.1 ?_
  have e := DFunLike.congr_fun hφ (ψ g)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ψ.symm_apply_apply] at e
  rw [← hφdef, e, hχ _ _ _ w1 w2, hzero, hu', zpow_zero]

end Manifold3.SeifertIsotopy

end
