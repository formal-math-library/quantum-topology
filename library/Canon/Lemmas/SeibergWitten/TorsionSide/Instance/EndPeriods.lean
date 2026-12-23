/-
The angular forms of the coordinate maps on the ends and the values of a class on the tori.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes

/-!
# The periods of a class on the ends

In a basis of first homology modulo torsion a real class is given by its values.  Each coordinate
is that of a map to the circle which is a monomial in the two angles far out on each end, so the
same combination of their angular forms has constant coefficients there.  The coefficients are
not both zero when the class does not vanish on the torus of the end.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_circleMaps`: the maps and coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module AlgebraicTopology CircleLattice SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The angular form of a monomial in the angles of the thickened torus. -/
theorem angularForm_monomial (p : Torus × ℝ) (m n : ℤ) :
    angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ) ^ m * (q.1.2 : ℂ) ^ n) p =
      (m : ℝ) • angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) p +
        (n : ℝ) • angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) p := by
  have hc₁ : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have hc₂ : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)
  obtain ⟨hm, hma⟩ := angularForm_zpow hc₁ (fun q => Circle.norm_coe _) p m
  obtain ⟨hn, hna⟩ := angularForm_zpow hc₂ (fun q => Circle.norm_coe _) p n
  rw [angularForm_mul _ (hm.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp))
    (by simp [Circle.norm_coe]) (by simp [Circle.norm_coe]), hma, hna]

/-- The values on the first homology of the torus of a class whose map is a monomial. -/
theorem winding_monomial_eq {w p q : integralH1 Torus →+ ℤ} {m n : ℤ}
    (hw : IsWindingHom (fun z : Torus => (z.1 : ℂ) ^ m * (z.2 : ℂ) ^ n) w)
    (hp : IsWindingHom (fun z : Torus => (z.1 : ℂ)) p)
    (hq : IsWindingHom (fun z : Torus => (z.2 : ℂ)) q) (c : integralH1 Torus) :
    w c = m * p c + n * q c := by
  have h0 : w - (m • p + n • q) = 0 := eq_zero_of_forall_loop _ fun σ hσ => by
    obtain ⟨θ₁, h₁⟩ := exists_angle_stdSimplex
      ⟨fun s => ((σ s).1 : ℂ), by fun_prop⟩ fun s => Circle.norm_coe _
    obtain ⟨θ₂, h₂⟩ := exists_angle_stdSimplex
      ⟨fun s => ((σ s).2 : ℂ), by fun_prop⟩ fun s => Circle.norm_coe _
    have e1 := hp.2.2 σ θ₁ hσ h₁
    have e2 := hq.2.2 σ θ₂ hσ h₂
    have e := hw.2.2 σ ((m : ℝ) • θ₁ + (n : ℝ) • θ₂) hσ fun s => by
      have h1 : ((σ s).1 : ℂ) = Complex.exp (2 * Real.pi * θ₁ s * Complex.I) := h₁ s
      have h2 : ((σ s).2 : ℂ) = Complex.exp (2 * Real.pi * θ₂ s * Complex.I) := h₂ s
      show ((σ s).1 : ℂ) ^ m * ((σ s).2 : ℂ) ^ n = _
      rw [h1, h2, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at e
    refine (Int.cast_eq_zero (α := ℝ)).1 ?_
    show ((w _ - (m • p _ + n • q _) : ℤ) : ℝ) = 0
    simp only [smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    rw [e, e1, e2]
    ring
  have := DFunLike.congr_fun h0 c
  change w c - (m • p c + n • q c) = 0 at this
  simp only [smul_eq_mul] at this
  linarith

/-- The two circles of the torus: classes on which the windings of the angles are `1, 0` and
`0, 1`. -/
theorem exists_torus_classes : ∃ (p q : integralH1 Torus →+ ℤ) (c₁ c₂ : integralH1 Torus),
    IsWindingHom (fun z : Torus => (z.1 : ℂ)) p ∧ IsWindingHom (fun z : Torus => (z.2 : ℂ)) q ∧
      p c₁ = 1 ∧ q c₁ = 0 ∧ p c₂ = 0 ∧ q c₂ = 1 := by
  obtain ⟨γ, hγ⟩ := exists_addEquiv_isWindingHom_circle
  let inl : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩
  let inr : C(Circle, Torus) := ⟨fun z => (1, z), by fun_prop⟩
  have hcomp : ∀ (u : C(Torus, Circle)) (e : C(Circle, Torus)),
      γ (integralH1.map u (integralH1.map e (γ.symm 1))) =
        γ (integralH1.map (u.comp e) (γ.symm 1)) := fun u e => by
    rw [integralH1.map_comp_apply]
  refine ⟨_, _, integralH1.map inl (γ.symm 1), integralH1.map inr (γ.symm 1),
    hγ.comp_continuousMap (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)),
    hγ.comp_continuousMap (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)), ?_, ?_, ?_, ?_⟩
  · show γ (integralH1.map _ _) = 1
    rw [hcomp, show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp inl =
      ContinuousMap.id _ from rfl, integralH1.map_id]
    simp
  · show γ (integralH1.map _ _) = 0
    rw [hcomp, show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp inl =
      ContinuousMap.const _ 1 from rfl, integralH1.map_const]
    simp
  · show γ (integralH1.map _ _) = 0
    rw [hcomp, show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp inr =
      ContinuousMap.const _ 1 from rfl, integralH1.map_const]
    simp
  · show γ (integralH1.map _ _) = 1
    rw [hcomp, show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp inr =
      ContinuousMap.id _ from rfl, integralH1.map_id]
    simp

namespace TorusManifold

variable (E : TorusManifold)

/-- **The coordinate maps and the coefficients of a class on the ends.** -/
theorem exists_circleMaps {n : ℕ} (b : Basis (Fin n) ℤ E.H) (x : Fin n → ℝ) :
    ∃ (F : Fin n → E.carrier → ℂ) (a a' : Fin E.numEnds → ℝ),
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F j)) ∧
      (∀ j, IsWindingHom (F j) ((b.coord j).toAddMonoidHom.comp E.classMap)) ∧
      (∀ i (p q : integralH1 Torus →+ ℤ), IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
        IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c,
          b.constr ℤ x (E.classMap (integralH1.map (E.torus i) c)) = a i * p c + a' i * q c) ∧
      (∀ i j, ∃ m k : ℝ, ∀ (p : Torus × ℝ) (v : TangentSpace endModel p), 0 < p.2 →
        angularForm (𝓡 3) (F j) (E.torusEnd i p) ![mfderiv endModel (𝓡 3) (E.torusEnd i) p v] =
          m * angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) p ![v] +
            k * angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) p ![v]) ∧
      ∀ i (p : Torus × ℝ) (v : TangentSpace endModel p), 0 < p.2 →
        ∑ j, x j * angularForm (𝓡 3) (F j) (E.torusEnd i p)
            ![mfderiv endModel (𝓡 3) (E.torusEnd i) p v] =
          a i * angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) p ![v] +
            a' i * angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) p ![v] := by
  choose F hF hw m k hFmk using fun j => E.exists_isWindingHom_monomial (b.coord j).toAddMonoidHom
  have hang : ∀ i j (p : Torus × ℝ) (v : TangentSpace endModel p), 0 < p.2 →
      angularForm (𝓡 3) (F j) (E.torusEnd i p) ![mfderiv endModel (𝓡 3) (E.torusEnd i) p v] =
        (m j i : ℝ) * angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) p ![v] +
          (k j i : ℝ) * angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) p ![v] :=
      fun i j p v hp => by
    have hev : F j ∘ E.torusEnd i =ᶠ[𝓝 p]
        fun q => (q.1.1 : ℂ) ^ m j i * (q.1.2 : ℂ) ^ k j i := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
      exact hFmk j i q hq.le
    have hcongr : angularForm endModel (F j ∘ E.torusEnd i) p =
        angularForm endModel (fun q => (q.1.1 : ℂ) ^ m j i * (q.1.2 : ℂ) ^ k j i) p := by
      unfold angularForm
      rw [hev.mfderiv_eq, hev.eq_of_nhds]
    rw [angularForm_comp_mfderiv ((hF j).mdifferentiableAt (by simp))
      ((E.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp) p), hcongr,
      angularForm_monomial]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
  refine ⟨F, fun i => ∑ j, x j * (m j i : ℝ), fun i => ∑ j, x j * (k j i : ℝ), hF, hw,
    fun i p q hp hq c => ?_, fun i j => ⟨_, _, hang i j⟩, fun i p v hp => ?_⟩
  · let T₁ : C(Torus, E.carrier) := (E.torusEnd i).comp ⟨fun q => (q, 1), by fun_prop⟩
    have hT : T₁.Homotopic (E.torus i) :=
      (ContinuousMap.Homotopic.refl (E.torusEnd i)).comp (homotopic_zeroSection _)
    have hval : ∀ j', b.coord j' (E.classMap (integralH1.map (E.torus i) c)) =
        m j' i * p c + k j' i * q c := fun j' => by
      have h := (hw j').comp_continuousMap T₁
      have he : (fun z : Torus => F j' (T₁ z)) = fun z => (z.1 : ℂ) ^ m j' i * (z.2 : ℂ) ^ k j' i :=
        funext fun z => hFmk j' i (z, 1) zero_le_one
      rw [he] at h
      rw [← integralH1.map_eq_of_homotopic hT]
      exact winding_monomial_eq h hp hq c
    set g := E.classMap (integralH1.map (E.torus i) c)
    have hsum : b.constr ℤ x g = ∑ j, (b.coord j g : ℝ) * x j := by
      rw [Basis.constr_apply_fintype]
      simp [zsmul_eq_mul, Basis.equivFun_apply, Basis.coord_apply]
    rw [hsum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hval]
    push_cast
    ring
  · rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hang i j p v hp]
    ring

end TorusManifold

end SeibergWitten.TorsionSide
