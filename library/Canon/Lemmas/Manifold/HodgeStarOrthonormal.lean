/-
Lemmas only: the Hodge star on an arbitrary orthonormal basis.
-/
import Canon.Manifold.HodgeStar
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The Hodge star on an orthonormal basis

The sum over tuples in the definition of the Hodge star is a contraction of two multilinear maps,
so it can be taken over any orthonormal basis `b`.  On such a basis only the orderings of the
first `k` vectors contribute to the value on the last ones, which is therefore the volume of `b`
times the value of the form on the first ones.

## Main results

* `OrthonormalBasis.sum_smul_comp_eq`: contractions do not depend on the orthonormal basis.
* `Orientation.hodgeStar_apply_natAdd`: the values on an orthonormal basis.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace OrthonormalBasis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- The contraction of two multilinear maps over an orthonormal basis does not depend on it. -/
theorem sum_smul_comp_eq {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℝ W) (e' : OrthonormalBasis ι' ℝ W)
    (F : MultilinearMap ℝ (fun _ : Fin k => W) ℝ) (G : MultilinearMap ℝ (fun _ : Fin k => W) V) :
    ∑ f : Fin k → ι, F (e ∘ f) • G (e ∘ f) = ∑ g : Fin k → ι', F (e' ∘ g) • G (e' ∘ g) := by
  classical
  set c : (Fin k → ι) → (Fin k → ι') → ℝ := fun f g => ∏ i, ⟪e' (g i), e (f i)⟫ with hc
  have hvec : ∀ f : Fin k → ι, (⇑e ∘ f) = fun i => ∑ j, ⟪e' j, e (f i)⟫ • e' j := fun f =>
    funext fun i => (e'.sum_repr' (e (f i))).symm
  have hF : ∀ f, F (e ∘ f) = ∑ g, c f g • F (e' ∘ g) := fun f => by
    rw [hvec f, F.map_sum]
    exact Finset.sum_congr rfl fun g _ => F.map_smul_univ _ _
  have hG : ∀ f, G (e ∘ f) = ∑ g, c f g • G (e' ∘ g) := fun f => by
    rw [hvec f, G.map_sum]
    exact Finset.sum_congr rfl fun g _ => G.map_smul_univ _ _
  have horth : ∀ g g' : Fin k → ι', ∑ f, c f g * c f g' = if g = g' then 1 else 0 := by
    intro g g'
    have h : ∀ i, ∑ j, ⟪e' (g i), e j⟫ * ⟪e' (g' i), e j⟫ = if g i = g' i then 1 else 0 :=
      fun i => by
        simp_rw [real_inner_comm (e _) (e' (g' i))]
        rw [e.sum_inner_mul_inner, e'.inner_eq_ite]
    simp only [hc, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun i j => ⟪e' (g i), e j⟫ * ⟪e' (g' i), e j⟫]
    simp only [h]
    rw [Fintype.prod_boole]
    simp only [funext_iff]
    congr 1
  simp_rw [hF, hG, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  refine (Finset.sum_congr rfl fun g' _ => ?_).trans (Fintype.sum_ite_eq g fun g' =>
    F (e' ∘ g) • G (e' ∘ g'))
  have h : ∑ f, c f g • F (e' ∘ g) * c f g' = (if g = g' then 1 else 0) * F (e' ∘ g) := by
    rw [← horth g g', Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by rw [smul_eq_mul]; ring
  rw [h]
  split_ifs with hg <;> simp [hg]

end OrthonormalBasis

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l k : ℕ}

/-- Fixing the first arguments evaluates the map on the joined family. -/
theorem iteratedCurryLeft_apply_append {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ {k : ℕ} (φ : W [⋀^Fin (l + k)]→L[ℝ] V) (u : Fin k → W) (v : Fin l → W),
      φ.iteratedCurryLeft u v = φ (Fin.append u v ∘ Fin.cast (Nat.add_comm l k))
  | 0, φ, u, v => by
    show φ v = _
    congr 1
    funext i
    simp [Fin.append, Fin.addCases]
  | k + 1, φ, u, v => by
    show (φ.curryLeft (u 0)).iteratedCurryLeft (Fin.tail u) v = _
    rw [iteratedCurryLeft_apply_append, ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.append, Fin.addCases]
      rfl
    · simp [Fin.append, Fin.addCases, Fin.tail]
      by_cases h : (j : ℕ) < k
      · simp [h]
        rfl
      · simp [h]
        congr 1
        ext
        simp

/-- **The Hodge star on the last vectors of an orthonormal basis** is the volume of the basis
times the form on the first vectors. -/
theorem hodgeStar_apply_natAdd (o : Orientation ℝ W (Fin n)) (hn : k + l = n)
    (b : OrthonormalBasis (Fin (k + l)) ℝ W) (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l α (b ∘ Fin.natAdd k) =
      o.volumeForm (b ∘ Fin.cast hn.symm) • α (b ∘ Fin.castAdd l) := by
  subst hn
  let F : MultilinearMap ℝ (fun _ : Fin k => W) ℝ :=
    ({ toFun := fun G => G (b ∘ Fin.natAdd k)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : MultilinearMap ℝ (fun _ : Fin l => W) ℝ →ₗ[ℝ] ℝ).compMultilinearMap
      (o.volumeForm.toMultilinearMap.domDomCongr finSumFinEquiv.symm).currySum
  have hF : ∀ u, F u = o.volumeForm (Fin.append u (b ∘ Fin.natAdd k)) := fun u => by
    show o.volumeForm (Sum.elim u (b ∘ Fin.natAdd k) ∘ finSumFinEquiv.symm) = _
    congr 1
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  have hexp : o.hodgeStar l α (b ∘ Fin.natAdd k) = (k.factorial : ℝ)⁻¹ •
      ∑ f : Fin k → Fin (finrank ℝ W),
        F (stdOrthonormalBasis ℝ W ∘ f) • α (stdOrthonormalBasis ℝ W ∘ f) := by
    rw [show o.hodgeStar l α = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ W),
        ((o.volumeFormL (Nat.add_comm l k)).iteratedCurryLeft
          (stdOrthonormalBasis ℝ W ∘ f)).smulRight (α (stdOrthonormalBasis ℝ W ∘ f))
      from dif_pos (Nat.add_comm l k)]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smulRight_apply, iteratedCurryLeft_apply_append, hF]
    rfl
  rw [hexp]
  show _ • ∑ f : Fin k → Fin (finrank ℝ W), F (stdOrthonormalBasis ℝ W ∘ f) •
    α.toAlternatingMap.toMultilinearMap (stdOrthonormalBasis ℝ W ∘ f) = _
  rw [(stdOrthonormalBasis ℝ W).sum_smul_comp_eq b F α.toAlternatingMap.toMultilinearMap]
  simp only [hF]
  have hcomp : ∀ f : Fin k → Fin (k + l),
      Fin.append (b ∘ f) (b ∘ Fin.natAdd k) = b ∘ Fin.append f (Fin.natAdd k) := fun f => by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  rw [← Fintype.sum_of_injective (fun τ : Equiv.Perm (Fin k) => Fin.castAdd l ∘ τ)
    (fun τ τ' h => Equiv.ext fun i => Fin.castAdd_injective k l (congr_fun h i))
    (fun _ => o.volumeForm b • α (b ∘ Fin.castAdd l))]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero),
      one_smul]
    rfl
  · intro f hf
    by_contra hne
    have hinj : Function.Injective (Fin.append f (Fin.natAdd k)) := by
      by_contra hni
      refine hne ?_
      rw [hcomp, AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun hc => hni (Function.Injective.of_comp hc)), zero_smul]
    obtain ⟨hf1, -, hf2⟩ := Fin.append_injective_iff.1 hinj
    have hlt : ∀ i, (f i : ℕ) < k := by
      intro i
      by_contra hge
      exact hf2 i ⟨f i - k, by omega⟩ (by ext; simp; omega)
    refine hf ⟨Equiv.ofBijective (fun i => ⟨f i, hlt i⟩)
      (Finite.injective_iff_bijective.1 fun i j hij => hf1 (Fin.ext (by simpa using hij))), ?_⟩
    ext i
    simp
  · intro τ
    have hext : Fin.append (Fin.castAdd l ∘ τ) (Fin.natAdd k) =
        τ.extendDomain (Fin.castLEOrderIso (Nat.le_add_right k l)).toEquiv := by
      ext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [Fin.append_left]
        exact congrArg Fin.val (τ.extendDomain_apply_image
          (Fin.castLEOrderIso (Nat.le_add_right k l)).toEquiv a).symm
      · rw [Fin.append_right, Equiv.Perm.extendDomain_apply_not_subtype]
        simp
    rw [hcomp, hext, AlternatingMap.map_perm, Equiv.Perm.sign_extendDomain]
    show _ = _ • α.toAlternatingMap ((⇑b ∘ Fin.castAdd l) ∘ τ)
    rw [α.toAlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
      simp [Function.comp_def]

end Orientation

end
