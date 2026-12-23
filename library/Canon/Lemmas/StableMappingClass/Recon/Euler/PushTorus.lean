/-
The value of a two-cocycle on a torus that contracts to a circle.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A torus that contracts to a circle

If a doubly periodic map of the plane is homotopic through doubly periodic maps to one that
depends on the second coordinate only, then a two-cocycle takes the same value on the two
triangles of the fundamental square, that is, its value on the torus is zero.

## Main results

* `StableMappingClass.Recon.apply_tri_eq_of_homotopy`: the two values are equal.
-/

open AlgebraicTopology SingularSimplex CategoryTheory Simplicial Opposite

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type} [TopologicalSpace Y] {A : Type} [AddCommGroup A] [Module ℂ A]

/-- A cocycle on a triangle with two consecutive equal vertices on a line, at its constant
value. -/
theorem apply_tri_degenerate (φ : singularCocyclesB ℂ Y A 2) (ℓ : C(ℝ, Y)) (p q : ℝ) :
    (φ : singularCochain Y A 2) (tri ℓ p p q) = (φ : singularCochain Y A 2) (tri ℓ p p p) ∧
      (φ : singularCochain Y A 2) (tri ℓ p q q) = (φ : singularCochain Y A 2) (tri ℓ q q q) := by
  have key : ∀ a b c d : ℝ,
      (φ : singularCochain Y A 2) (tri ℓ b c d) - (φ : singularCochain Y A 2) (tri ℓ a c d) +
        (φ : singularCochain Y A 2) (tri ℓ a b d) - (φ : singularCochain Y A 2) (tri ℓ a b c) =
          0 := fun a b c d => by
    have h := congrFun (mem_singularCocycles_iff.1 φ.2) (affineSimplex ℓ ![a, b, c, d])
    rw [singularCoboundary_apply_eq_sum] at h
    simp only [δ_affineSimplex] at h
    erw [Fin.sum_univ_four] at h
    rw [show ![a, b, c, d] ∘ Fin.succAbove (0 : Fin 4) = ![b, c, d] from
        funext fun i => by fin_cases i <;> rfl,
      show ![a, b, c, d] ∘ Fin.succAbove (1 : Fin 4) = ![a, c, d] from
        funext fun i => by fin_cases i <;> rfl,
      show ![a, b, c, d] ∘ Fin.succAbove (2 : Fin 4) = ![a, b, d] from
        funext fun i => by fin_cases i <;> rfl,
      show ![a, b, c, d] ∘ Fin.succAbove (3 : Fin 4) = ![a, b, c] from
        funext fun i => by fin_cases i <;> rfl] at h
    change _ = (0 : A) at h
    rw [← h, show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl,
      Fin.val_zero, Fin.val_one]
    simp only [pow_zero, one_smul, pow_one, even_two.neg_one_pow,
      (show Odd 3 from ⟨1, rfl⟩).neg_one_pow, neg_smul]
    simp only [tri]
    abel
  refine ⟨?_, ?_⟩
  · have h := key p p p q
    rwa [sub_self, zero_add, sub_eq_zero] at h
  · have h := key p q q q
    rw [sub_add_cancel, sub_eq_zero] at h
    exact h.symm

/-- The torus. -/
abbrev Torus : Type :=
  AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The covering of the torus by the plane. -/
def torusProj : C(ℝ × ℝ, Torus) :=
  ⟨Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (↑),
    (AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)⟩

/-- A doubly periodic family of maps of the plane is a family of maps of the torus. -/
theorem exists_torus_map {P : Type} [TopologicalSpace P] (H : C(P × (ℝ × ℝ), Y))
    (h₁ : ∀ σ t s, H (σ, (t + 1, s)) = H (σ, (t, s)))
    (h₂ : ∀ σ t s, H (σ, (t, s + 1)) = H (σ, (t, s))) :
    ∃ F : C(P × Torus, Y), ∀ σ p, F (σ, torusProj p) = H (σ, p) := by
  have hq : IsOpenQuotientMap ((ContinuousMap.id P).prodMap torusProj) :=
    IsOpenQuotientMap.id.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  have hper : ∀ {f : ℝ → Y}, (∀ x, f (x + 1) = f x) → ∀ a b : ℝ,
      (a : AddCircle (1 : ℝ)) = b → f a = f b := fun {f} hf a b h => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 h)
    rw [zsmul_eq_mul, mul_one] at hm
    rw [show b = a + m • (1 : ℝ) by rw [zsmul_eq_mul, mul_one]; linarith]
    exact (Function.Periodic.zsmul hf m a).symm
  have hfac : Function.FactorsThrough H ((ContinuousMap.id P).prodMap torusProj) := by
    rintro ⟨σ, t, s⟩ ⟨σ', t', s'⟩ h
    obtain rfl : σ = σ' := congrArg Prod.fst h
    have ht := congrArg (fun w => w.2.1) h
    have hs := congrArg (fun w => w.2.2) h
    exact (hper (f := fun a => H (σ, (a, s))) (fun a => h₁ σ a s) t t' ht).trans
      (hper (f := fun b => H (σ, (t', b))) (h₂ σ t') s s' hs)
  refine ⟨hq.isQuotientMap.lift H hfac, fun σ p => ?_⟩
  exact DFunLike.congr_fun (hq.isQuotientMap.lift_comp H hfac) (σ, p)

/-- **The value on a torus that contracts to a circle is zero.** -/
theorem apply_tri_eq_of_homotopy (φ : singularCocyclesB ℂ Y A 2) (H : C(ℝ × (ℝ × ℝ), Y))
    (h₁ : ∀ σ t s, H (σ, (t + 1, s)) = H (σ, (t, s)))
    (h₂ : ∀ σ t s, H (σ, (t, s + 1)) = H (σ, (t, s)))
    (ℓ : C(ℝ, Y)) (hℓ : ∀ t s, H (1, (t, s)) = ℓ s) :
    (φ : singularCochain Y A 2) (tri (H.comp ((ContinuousMap.const _ 0).prodMk (.id _)))
        (0, 0) (1, 0) (1, 1)) =
      (φ : singularCochain Y A 2) (tri (H.comp ((ContinuousMap.const _ 0).prodMk (.id _)))
        (0, 0) (0, 1) (1, 1)) := by
  obtain ⟨F, hF⟩ := exists_torus_map H h₁ h₂
  let f : ℝ → C(Torus, Y) := fun σ => F.comp ((ContinuousMap.const _ σ).prodMk (.id _))
  let K : (f 0).Homotopy (f 1) :=
    ⟨F.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (.id Torus)),
      fun _ => rfl, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCochainMap_sub_mem_singularCoboundaries ℂ A 2 K φ)
  have hg : H.comp ((ContinuousMap.const _ (0 : ℝ)).prodMk (.id _)) = (f 0).comp torusProj :=
    ContinuousMap.ext fun p => (hF 0 p).symm
  have htri : ∀ (σ : ℝ) (a b c : ℝ × ℝ),
      singularCochainMap ℂ A 2 (f σ) (φ : singularCochain Y A 2) (tri torusProj a b c) =
        (φ : singularCochain Y A 2) (tri ((f σ).comp torusProj) a b c) := fun _ _ _ _ => rfl
  have hseg : ∀ a b a' b' : ℝ × ℝ, (∀ t : ℝ, torusProj ((1 - t) • a + t • b) =
      torusProj ((1 - t) • a' + t • b')) → seg torusProj a b = seg torusProj a' b' := by
    intro a b a' b' h
    refine ext_toMap fun s => ?_
    simp only [seg, affineSimplex, toMap_ofMap, ContinuousMap.comp_apply, affine_pair]
    exact h _
  have e₁ := congrFun hψ (tri torusProj (0, 0) (1, 0) (1, 1))
  have e₂ := congrFun hψ (tri torusProj (0, 0) (0, 1) (1, 1))
  rw [singularCoboundary_one_apply, Pi.sub_apply, htri, htri, δ_zero_tri, δ_one_tri,
    δ_two_tri] at e₁ e₂
  have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
  have hv : seg torusProj ((1 : ℝ), (0 : ℝ)) (1, 1) = seg torusProj (0, 0) (0, 1) :=
    hseg _ _ _ _ fun t => Prod.ext
      (by change ((_ : ℝ) : AddCircle (1 : ℝ)) = ((_ : ℝ) : AddCircle (1 : ℝ)); simp [h10])
      (by change ((_ : ℝ) : AddCircle (1 : ℝ)) = ((_ : ℝ) : AddCircle (1 : ℝ)); simp)
  have hh : seg torusProj ((0 : ℝ), (1 : ℝ)) (1, 1) = seg torusProj (0, 0) (1, 0) :=
    hseg _ _ _ _ fun t => Prod.ext
      (by change ((_ : ℝ) : AddCircle (1 : ℝ)) = ((_ : ℝ) : AddCircle (1 : ℝ)); simp)
      (by change ((_ : ℝ) : AddCircle (1 : ℝ)) = ((_ : ℝ) : AddCircle (1 : ℝ)); simp [h10])
  rw [hv] at e₁
  rw [hh] at e₂
  have hl : ∀ (a b c : ℝ × ℝ),
      (φ : singularCochain Y A 2) (tri ((f 1).comp torusProj) a b c) =
        (φ : singularCochain Y A 2) (tri ℓ a.2 b.2 c.2) := fun a b c => by
    refine congrArg (φ : singularCochain Y A 2) (ext_toMap fun s => ?_)
    simp only [tri, affineSimplex, toMap_ofMap, ContinuousMap.comp_apply, affine_apply]
    refine (hF 1 _).trans (Eq.trans (hℓ _ _) (congrArg ℓ ?_))
    show (∑ i : Fin 3, s i • ![a, b, c] i).2 = ∑ i : Fin 3, s i • ![a.2, b.2, c.2] i
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rfl
  have hℓ1 : tri ℓ (1 : ℝ) 1 1 = tri ℓ 0 0 0 := ext_toMap fun s => by
    simp only [tri, affineSimplex, toMap_ofMap, ContinuousMap.comp_apply, affine_apply,
      smul_eq_mul]
    erw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero]
    have hs : s 0 + s 1 + s 2 = 1 := by
      have := s.2.2
      rwa [Fin.sum_univ_three] at this
    rw [hs, ← hℓ 0 1, ← hℓ 0 0]
    simpa using h₂ 1 0 0
  rw [hl] at e₁ e₂
  rw [hg]
  have d := (apply_tri_degenerate φ ℓ 0 1)
  simp only [d.1, d.2, hℓ1] at e₁ e₂
  exact sub_left_injective (e₁.symm.trans ((by abel : _ = _).trans e₂))

end StableMappingClass.Recon
