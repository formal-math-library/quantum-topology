/-
The fibre BV integral of a solution over two Lagrangian subspaces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.FrameChange
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Comparison
import Canon.Lemmas.Supplements.BVBFV.TransversalLagrangians

/-!
# The fibre BV integral and the choice of the Lagrangian subspace

Let `exp S` be a quadratic solution of the master equation with residual part `i Q / ħ`, and let the
residual fields that stay lie in the kernel of `Q`.  The kernel of `Q` in the orthogonal of these
fields is then a Lagrangian subspace, and a common complement of all those on which `Q` is
nondegenerate.  So the fibre integrals over two of them have the same Gaussian factor, and they are
equivalent states.

## Main results

* `Supplements.isLagrangianIn_kernelSubspace`: the kernel of `Q` is a Lagrangian subspace.
* `Supplements.areEquivalent_of_isBVPushforward`: the fibre integrals over two Lagrangian
  subspaces are equivalent.
-/

open Module BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L L' : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
  (h : IsSolution b ħ S)
  (hres : ∀ g k (x : V g) (y : V k),
    S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
      Complex.I / ħ * (Q g k x y : ℂ))
  (hker : ∀ g k (z : V₀ g) (y : V k),
    S [leftPoint (boundaryFields P) (Φ g z), leftPoint (boundaryFields P) y] = 0)
  (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, Q g k x y = 0) → x = 0)

/-- The kernel of the quadratic form in the orthogonal of the fields that stay. -/
def kernelSubspace (b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (g : ℤ) :
    Submodule ℝ (V g) :=
  orthogonal Q (fun _ => ⊤) g ⊓ orthogonal b (fun k => LinearMap.range (Φ k)) g

include hb hb₀ hΦ hL hħ h hres hker hnd in
/-- **The kernel of the quadratic form is a Lagrangian subspace.** -/
theorem isLagrangianIn_kernelSubspace :
    IsLagrangianIn b (kernelSubspace b Q Φ) (orthogonal b fun g => LinearMap.range (Φ g)) := by
  have hne : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hQS {g k : ℤ} {x : V g} {y : V k} : Q g k x y = 0 ↔
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] = 0 := by
    rw [hres, mul_eq_zero, or_iff_right hne, Complex.ofReal_eq_zero]
  have hswap {x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point}
      (hxy : S [x, y] = 0) : S [y, x] = 0 := by
    rw [show S [y, x] = _ from h.mem.2.2 [] [] _ _]
    exact mul_eq_zero_of_right _ hxy
  refine fun g => ⟨inf_le_right, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · refine ⟨mem_orthogonal_iff.2 fun k z _ => hQS.2 (hswap ?_), hx.2⟩
    obtain ⟨w, hw⟩ := hb.exists_representing h.degree hres z
    have hz := fun {j : ℤ} => h.apply_representing hb hħ (e := fun _ : Fin 1 => ⟨k, z⟩)
      (fun _ => w) (fun _ => hw) 0 (g := j)
    have hwK : w ∈ kernelSubspace b Q Φ (k - 1) := by
      refine ⟨mem_orthogonal_iff.2 fun j y _ => hQS.2 (hz y).1, mem_orthogonal_iff.2 ?_⟩
      rintro j _ ⟨y, rfl⟩
      have h0 := hw j (Φ j y)
      rw [hswap (hker j k y z), eq_comm, mul_eq_zero, or_iff_right hne, Complex.ofReal_eq_zero,
        hb.2.2.2.1] at h0
      exact h0
    rw [hw, mem_orthogonal_iff.1 hx.1 _ w hwK, Complex.ofReal_zero, mul_zero]
  · refine ⟨mem_orthogonal_iff.2 fun k y hy => ?_, hx.2⟩
    have hfd₀ : ∀ g, FiniteDimensional ℝ (V₀ g) := hb₀.1
    obtain ⟨m, e, f, v, had⟩ := hb.exists_adapted_basis hb₀ hΦ hL fun g => finBasis ℝ (V₀ g)
    have hdet := h.det_fibreMatrix_ne_zero hħ hres had hnd
    set q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
    choose w hw using fun r => hb.exists_representing h.degree hres (e r).2
    obtain ⟨z, α, hexp⟩ := had.exists_expansion hb hL hħ h.degree hdet
      (fun r s => hres _ _ _ _) w hw y
    have hα : α = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun t => ?_)
      have h0 := hexp fun j => entryRight h.mem (leftPoint (boundaryFields P) (e t).2) j
      change S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) y] =
        S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (Φ k z)] +
          ∑ r, (α r : ℂ) *
            S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (e r).2] +
          ∑ r, ((∑ s, b (e s).1 k (e s).2 y * q⁻¹ s r : ℝ) : ℂ) *
            S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (w r)] at h0
      simp only [hswap (hQS.1 (mem_orthogonal_iff.1 hy.1 _ (e t).2 trivial)),
        hswap (hker k _ z (e t).2), (h.apply_representing hb hħ w hw _ _).2, hres, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add] at h0
      refine Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 (Eq.trans ?_ h0.symm)).resolve_left hne)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      show Complex.I / ħ * ((Q (e t).1 (e r).1 (e t).2 (e r).2 * α r : ℝ) : ℂ) = _
      push_cast
      ring
    have h1 := hexp fun j => (Algebra.linearMap ℝ ℂ).comp (b g j x)
    have hw0 (r : Fin m) : b g ((e r).1 - 1) x (w r) = 0 := by
      have h2 := hw r g x
      rw [hswap (hQS.1 (mem_orthogonal_iff.1 hx.1 _ (e r).2 trivial)), eq_comm, mul_eq_zero,
        or_iff_right hne, Complex.ofReal_eq_zero] at h2
      exact h2
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hα, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, hw0, map_zero, mul_zero,
      mem_orthogonal_iff.1 hx.2 k _ ⟨z, rfl⟩] at h1
    exact Complex.ofReal_eq_zero.1 h1

include hb hb₀ hΦ hL h hres hker hnd in
/-- **The fibre integrals over two Lagrangian subspaces are equivalent.** -/
theorem areEquivalent_of_isBVPushforward (hħ : 0 < ħ)
    (hL' : IsLagrangianIn b L' (orthogonal b fun g => LinearMap.range (Φ g)))
    (hnd' : ∀ g, ∀ x ∈ L' g, (∀ k, ∀ y ∈ L' k, Q g k x y = 0) → x = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    {Ψ Ψ' : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ}
    (hΨ : IsBVPushforward b Φ L (fun g k x y => Q g k x y) (√ħ : ℂ) (fun v => T v • exp S) Ψ)
    (hΨ' : IsBVPushforward b Φ L' (fun g k x y => Q g k x y) (√ħ : ℂ) (fun v => T v • exp S) Ψ') :
    AreEquivalent b₀ ħ Ψ Ψ' := by
  have hfd₀ : ∀ g, FiniteDimensional ℝ (V₀ g) := hb₀.1
  have hK := isLagrangianIn_kernelSubspace hb hb₀ hΦ hL hħ.ne' h hres hker hnd
  have hLK {L : ∀ g, Submodule ℝ (V g)}
      (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, Q g k x y = 0) → x = 0) (g : ℤ) :
      Disjoint (L g) (kernelSubspace b Q Φ g) := Submodule.disjoint_def.2 fun x hx hxK =>
    hnd g x hx fun k y _ => mem_orthogonal_iff.1 hxK.1 k y trivial
  let u : GradedBasis V₀ := fun g => finBasis ℝ (V₀ g)
  obtain ⟨m, deg, e, e', f, v, v', had, had', hee, hber⟩ :=
    exists_isAdapted_pair hb hb₀ hΦ hL hL' hK (hLK hnd) (hLK hnd') u
  have hq (r s : Fin m) : Q _ _ (e' r) (e' s) = Q _ _ (e r) (e s) := by
    obtain ⟨Q', hQ', hQ⟩ := hΨ.2.2.2.2.1
    have hsymm (g k : ℤ) (x : V g) (y : V k) : Q g k x y = koszulSign ℝ g k * Q k g y x :=
      (hQ' g k x y).trans ((hQ g k x y).1.trans (congrArg _ (hQ' k g y x).symm))
    have h1 := mem_orthogonal_iff.1 (hee r).1 _ (e' s) trivial
    have h2 := mem_orthogonal_iff.1 (hee s).1 _ (e r) trivial
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
    rw [← h1, hsymm, ← h2, ← hsymm]
  have hval {L : ∀ g, Submodule ℝ (V g)}
      (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)))
      (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, Q g k x y = 0) → x = 0)
      {Ψ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ}
      (hΨ : IsBVPushforward b Φ L (fun g k x y => Q g k x y) (√ħ : ℂ) (fun v => T v • exp S) Ψ)
      {e f : Fin m → Σ g, V g} {v : GradedBasis V} (had : IsAdapted b Φ L u e f v) :
      Ψ u = (gaussianNormalisation (fun r => (e r).1)
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v) •
      exp (fibreExponent S Φ e (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
    obtain ⟨Ψ₁, h₁⟩ := exists_isPushforward_exp hb hb₀ hΦ hL hħ.ne' h.mem h.degree h.length
      (fun g k x _ y _ => hres g k x y) hnd hΨ.2.2.2.2.1 hΨ.2.2.2.2.2.1 T fun _ => rfl
    obtain rfl := (h₁.isBVPushforward hħ).unique hΨ
    exact h₁.apply_exp_fibreExponent hħ.ne' h.mem h.degree h.length
      (fun g k x _ y _ => hres g k x y) hnd T (fun _ => rfl) had
  have hΨd := FibreIntegral.isHalfDensity_of_isBVPushforward hΨ
  have hΨd' := FibreIntegral.isHalfDensity_of_isBVPushforward hΨ'
  set c := gaussianNormalisation deg (fun r s => Q _ _ (e r) (e s)) ħ * T v
  have hΨu := hval hL hnd hΨ had
  have hΨu' := (hval hL' hnd' hΨ' had').trans <| congrArg (· • _) <| show _ = c from congrArg₂ _
    (congrArg (gaussianNormalisation deg · ħ) (Matrix.ext hq)) (by rw [hT v v', hber, one_smul])
  have hfun {Ψ₁ : GradedBasis V₀ →
        List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ}
      (hd : IsHalfDensity Ψ₁)
      {F : List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ}
      (hu : Ψ₁ u = c • exp F) : (fun a => Ψ a [] • exp F) = Ψ₁ := funext fun a => by
    rw [hd u a, hu, hΨd u a, hΨu, Pi.smul_apply, Pi.smul_apply, exp_nil, smul_eq_mul, mul_one,
      smul_assoc]
  have hx := h.areCohomologous_fibreExponent hb hL hħ.ne' hres had hnd hb₀ hΦ hker hL' had' hnd'
    (T := fun a => Ψ a []) fun a a' => congrFun (hΨd a a') []
  exact hfun hΨd hΨu ▸ hfun hΨd' hΨu' ▸ hx.areEquivalent

end Supplements
