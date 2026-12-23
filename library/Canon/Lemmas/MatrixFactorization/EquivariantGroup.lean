import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.MatrixFactorization.Equivariant.Group

/-!
# The group `G × B^ℓ × T_sc` is algebraic

If `G` is an affine algebraic group, then so is `G × B^ℓ × T_sc` with its regular functions.

## Main results

* `MatrixFactorization.isAlgebraicMonoid_equivGroupRing`: the regular functions of `G × B^ℓ × T_sc`
  make it algebraic.
* `MatrixFactorization.IsAlgebraicMonoid.restrict`: a submonoid cut out by regular functions is
  algebraic.
-/

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The pullback of functions along a map. -/
abbrev pullFunctions {X Y : Type*} (φ : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (φ x)

/-- With the regular functions of an algebraic group `G`, the group `G × B^ℓ × T_sc` is
algebraic. -/
theorem isAlgebraicMonoid_equivGroupRing (hR : IsAlgebraicMonoid R₀) :
    IsAlgebraicMonoid (equivGroupRing R₀ n ℓ) := by
  set A := equivGroupRing R₀ n ℓ with hA
  have hG {a : G → ℂ} (ha : a ∈ R₀) : (fun h : EquivGroup G n ℓ => a h.1) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hB (k : Fin ℓ) (i j : Fin n) : (fun h : EquivGroup G n ℓ => (h.2.1 k).1.val i j) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))
  have hD (k : Fin ℓ) (i : Fin n) : (fun h : EquivGroup G n ℓ => ((h.2.1 k).1.val i i)⁻¹) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))
  have hl : (fun h : EquivGroup G n ℓ => (h.2.2.1 : ℂ)) ∈ A :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hl' : (fun h : EquivGroup G n ℓ => (h.2.2.1 : ℂ)⁻¹) ∈ A :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup G n ℓ => (h.2.2.2 : ℂ)) ∈ A :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm' : (fun h : EquivGroup G n ℓ => (h.2.2.2 : ℂ)⁻¹) ∈ A :=
    Algebra.subset_adjoin (Or.inr (by simp))
  refine ⟨fun a ha => ?_, ?_, fun g g' h => ?_, fun χ => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, ha, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
      · exact prodRing_comp_map (Prod.fst : EquivGroup G n ℓ → G) (Prod.fst : EquivGroup G n ℓ → G)
          (fun _ => hG) (fun _ => hG) (hR.1 a ha)
      · convert sum_mem (t := Finset.univ) fun l _ => mul_mem
          (fst_mem_prodRing (R' := A) (hB k i l)) (snd_mem_prodRing (R := A) (hB k l j)) using 1
        funext p
        simp [Matrix.mul_apply]
      · convert mul_mem (fst_mem_prodRing (R' := A) (hD k i)) (snd_mem_prodRing (R := A) (hD k i))
          using 1
        funext p
        exact (congrArg (·⁻¹) (borel_diag_mul (p.1.2.1 k) (p.2.2.1 k) i)).trans (mul_inv _ _)
      · have hmul {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ A) (h : ∀ g g', f (g * g') = f g * f g') :
            (fun p : EquivGroup G n ℓ × EquivGroup G n ℓ => f (p.1 * p.2)) ∈ prodRing A A := by
          simp_rw [h]
          exact mul_mem (fst_mem_prodRing hf) (snd_mem_prodRing hf)
        rcases hx with rfl | rfl | rfl | rfl
        · exact hmul hl fun _ _ => rfl
        · exact hmul hl' fun g g' => by simp [mul_comm]
        · exact hmul hm fun _ _ => rfl
        · exact hmul hm' fun g g' => by simp [mul_comm]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rw [hA, equivGroupRing, Algebra.adjoin_union, Algebra.adjoin_union, Algebra.adjoin_union]
    have hfin (s : Set (EquivGroup G n ℓ → ℂ)) (hs : s.Finite) : (Algebra.adjoin ℂ s).FG :=
      Subalgebra.fg_def.2 ⟨s, hs, rfl⟩
    refine (((?_ : Subalgebra.FG _).sup (hfin _ (Set.finite_range _))).sup
      (hfin _ (Set.finite_range _))).sup (hfin _ (by simp))
    have := hR.2.1.map (pullFunctions fun h : EquivGroup G n ℓ => h.1)
    rwa [← Algebra.adjoin_eq R₀, AlgHom.map_adjoin] at this
  · have e {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ A) : f g = f g' := DFunLike.congr_fun h ⟨f, hf⟩
    exact Prod.ext (hR.2.2.1 (AlgHom.ext fun a => e (hG a.2))) (Prod.ext (funext fun k =>
      Subtype.ext (Units.ext (Matrix.ext fun i j => e (hB k i j))))
        (Prod.ext (Units.ext (e hl)) (Units.ext (e hm))))
  · obtain ⟨g, hg⟩ := hR.2.2.2 (χ.comp (((pullFunctions fun h : EquivGroup G n ℓ => h.1).comp
      R₀.val).codRestrict A fun a => hG a.2))
    have hinv {f f' : EquivGroup G n ℓ → ℂ} (hf : f ∈ A) (hf' : f' ∈ A) (h : f * f' = 1) :
        χ ⟨f, hf⟩ * χ ⟨f', hf'⟩ = 1 :=
      (map_mul χ _ _).symm.trans ((congrArg χ (Subtype.ext h)).trans (map_one χ))
    let M (k : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => χ ⟨_, hB k i j⟩
    have hM (k : Fin ℓ) : (M k).BlockTriangular id := fun i j hij =>
      (congrArg χ (Subtype.ext (funext fun h => (h.2.1 k).2 hij))).trans (map_zero χ)
    have hi (k : Fin ℓ) (i : Fin n) : M k i i * χ ⟨_, hD k i⟩ = 1 :=
      hinv (hB k i i) (hD k i) (funext fun h => mul_inv_cancel₀
        (left_ne_zero_of_mul_eq_one (borel_diag_mul_inv (h.2.1 k) i)))
    have hdet (k : Fin ℓ) : (M k).det ≠ 0 := by
      rw [det_of_isUpperTriangular (hM k)]
      exact Finset.prod_ne_zero_iff.2 fun i _ => left_ne_zero_of_mul_eq_one (hi k i)
    have hll := hinv hl hl' (funext fun h => by simp)
    have hmm := hinv hm hm' (funext fun h => by simp)
    refine ⟨(g, fun k => ⟨GeneralLinearGroup.mkOfDetNeZero (M k) (hdet k), hM k⟩,
      Units.mkOfMulEqOne _ _ hll, Units.mkOfMulEqOne _ _ hmm), AlgHom.adjoin_ext ?_⟩
    rintro _ (((⟨a, ha, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | rfl | rfl | rfl | rfl)
    · exact DFunLike.congr_fun hg ⟨a, ha⟩
    · rfl
    · exact (eq_inv_of_mul_eq_one_right (hi k i)).symm
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hll).symm
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hmm).symm

/-- A monoid that embeds in an algebraic monoid as the common zeros of regular functions is
algebraic with the restrictions of the regular functions. -/
theorem IsAlgebraicMonoid.restrict {M N : Type*} [Monoid M] [Monoid N] {R : Subalgebra ℂ (N → ℂ)}
    (hR : IsAlgebraicMonoid R) {φ : M →* N} (hφ : Function.Injective φ)
    (hcl : ∀ g, (∀ a ∈ R, (∀ m, a (φ m) = 0) → a g = 0) → ∃ m, φ m = g) :
    IsAlgebraicMonoid (R.map (pullFunctions φ)) := by
  refine ⟨?_, hR.2.1.map _, fun m m' h => hφ (hR.2.2.1 (AlgHom.ext fun a =>
    DFunLike.congr_fun h ⟨_, a, a.2, rfl⟩)), fun χ => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have := prodRing_comp_map (R₁ := R.map (pullFunctions φ)) (R₁' := R.map (pullFunctions φ)) φ φ
      (fun a ha => ⟨a, ha, rfl⟩) (fun a ha => ⟨a, ha, rfl⟩) (hR.1 a ha)
    simpa using this
  · obtain ⟨g, hg⟩ := hR.2.2.2 (χ.comp (((pullFunctions φ).comp R.val).codRestrict _ fun a =>
      ⟨a.1, a.2, rfl⟩))
    obtain ⟨m, rfl⟩ := hcl g fun a ha h0 => (DFunLike.congr_fun hg ⟨a, ha⟩).trans
      ((congrArg χ (Subtype.ext (funext h0))).trans (map_zero χ))
    refine ⟨m, AlgHom.ext ?_⟩
    rintro ⟨_, a, ha, rfl⟩
    exact DFunLike.congr_fun hg ⟨a, ha⟩

end MatrixFactorization
