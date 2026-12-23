/-
Slopes on the boundary of the fibred solid torus under its homeomorphisms.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses
import Canon.Lemmas.Topology.TorusLoop

/-!
# Slopes on the boundary of a fibred solid torus

A map of the torus homotopic to a monomial map carries the classes of the torus by its matrix.
The triangular matrices with units on the diagonal come from homeomorphisms of the solid torus,
which carry model fibres to the model fibres of the slope they give.

## Main results

* `Manifold3.map_torusClass_of_homotopic`
* `Manifold3.exists_solidTorusLinear`
-/

open Set Metric Topology NormalSurfaces.SeifertClass FundamentalGroup

noncomputable section

namespace Manifold3

/-- A map homotopic to a monomial map acts on the classes of the torus by the matrix. -/
theorem map_torusClass_of_homotopic {γ : C(Circle × Circle, Circle × Circle)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (h : γ.Homotopic (Torus.monomialMap A))
    (x : Circle × Circle) (a b : ℤ) :
    FundamentalGroup.map γ x (torusClass x a b) =
      torusClass (γ x) (A 0 0 * a + A 0 1 * b) (A 1 0 * a + A 1 1 * b) := by
  let c : C(Circle, Circle × Circle) := ⟨fun z => (x.1 * z ^ a, x.2 * z ^ b), by fun_prop⟩
  have hc : Torus.loopClass c = ![a, b] := by
    have h1 := (Torus.representsLoop_iff_torusEquiv c _).1
      (mk_slopePath x a b ▸ representsLoop_fromPath (slopePath x a b) c fun t => rfl)
    rw [torusEquiv_torusClass, Prod.ext_iff] at h1
    ext i
    fin_cases i
    · exact (Multiplicative.ofAdd.injective h1.1).symm
    · exact (Multiplicative.ofAdd.injective h1.2).symm
  have h2 : RepresentsLoop (FundamentalGroup.map γ x (torusClass x a b)) (γ.comp c) := by
    rw [← mk_slopePath]
    exact representsLoop_fromPath ((slopePath x a b).map γ.continuous) (γ.comp c) fun t => rfl
  refine (torusEquiv (γ x).1 (γ x).2).injective ?_
  refine ((Torus.representsLoop_iff_torusEquiv _ _).1 h2).trans
    (Eq.trans ?_ (torusEquiv_torusClass _ _ _).symm)
  rw [Torus.loopClass_comp_of_homotopic h, hc]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Opposite pairs give one model. -/
theorem fibredSolidTorus_neg_neg (p q : ℤ) : fibredSolidTorus (-p) (-q) = fibredSolidTorus p q :=
  Setoid.ext fun x y => by
    simp only [fibredSolidTorus_rel_iff]
    refine ⟨fun ⟨θ, h⟩ => ⟨θ⁻¹, ?_⟩, fun ⟨θ, h⟩ => ⟨θ⁻¹, ?_⟩⟩ <;> subst h <;>
      refine Prod.ext (Subtype.ext ?_) ?_ <;>
      simp [solidTorusAct_fst, solidTorusAct_snd, zpow_neg]

/-- The reversal of the circle carries the model of `(p, q)` to that of `(p, -q)`. -/
theorem comap_solidTorusFlip (p q : ℤ) :
    Setoid.comap ((Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr (Homeomorph.inv Circle))
      (fibredSolidTorus p (-q)) = fibredSolidTorus p q :=
  Setoid.ext fun x y => by
    rw [Setoid.comap_rel]
    refine ⟨fun ⟨θ, h1, h2⟩ => ⟨θ, h1, ?_⟩, fun ⟨θ, h1, h2⟩ => ⟨θ, h1, ?_⟩⟩
    · simpa [zpow_neg, mul_inv_rev, mul_comm] using congrArg (·⁻¹) h2
    · simp [h2, zpow_neg, mul_comm]

/-- **The linear homeomorphisms of the solid torus**: on the boundary the matrix
`(a, k; 0, d)`, on the models the action of that matrix on slopes, up to sign. -/
theorem exists_solidTorusLinear {a d : ℤ} (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) (k : ℤ)
    {p q p' q' : ℤ}
    (h : (a * p' + k * q' = p ∧ d * q' = q) ∨ (a * p' + k * q' = -p ∧ d * q' = -q)) :
    ∃ L : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      Setoid.comap L (fibredSolidTorus p q) = fibredSolidTorus p' q' ∧
      ∀ x u : Circle, ((L (⟨x, mem_closedBall_zero_iff.2 x.norm_coe.le⟩, u)).1 : ℂ) =
        ((x ^ a * u ^ k : Circle) : ℂ) ∧
        (L (⟨x, mem_closedBall_zero_iff.2 x.norm_coe.le⟩, u)).2 = u ^ d := by
  obtain ⟨C, hC, hC'⟩ : ∃ C : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ P Q, Setoid.comap C (fibredSolidTorus (a * P) Q) = fibredSolidTorus P Q) ∧
      ∀ x u : Circle, ((C (⟨x, mem_closedBall_zero_iff.2 x.norm_coe.le⟩, u)).1 : ℂ) =
          ((x ^ a : Circle) : ℂ) ∧ (C (⟨x, mem_closedBall_zero_iff.2 x.norm_coe.le⟩, u)).2 = u := by
    rcases ha with rfl | rfl
    · exact ⟨Homeomorph.refl _, fun P Q => by rw [one_mul]; rfl, fun x u => by simp⟩
    · refine ⟨solidTorusConj, fun P Q => by rw [neg_one_mul, comap_solidTorusConj],
        fun x u => ⟨?_, rfl⟩⟩
      rw [solidTorusConj_fst, zpow_neg_one, Circle.coe_inv_eq_conj]
  obtain ⟨F, hF, hF'⟩ : ∃ F : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ P Q, Setoid.comap F (fibredSolidTorus P (d * Q)) = fibredSolidTorus P Q) ∧
      ∀ z, (F z).1 = z.1 ∧ (F z).2 = z.2 ^ d := by
    rcases hd with rfl | rfl
    · exact ⟨Homeomorph.refl _, fun P Q => by rw [one_mul]; rfl, fun z => by simp⟩
    · exact ⟨(Homeomorph.refl _).prodCongr (Homeomorph.inv Circle),
        fun P Q => by rw [neg_one_mul, comap_solidTorusFlip], fun z => by simp⟩
  refine ⟨(C.trans (solidTorusTwist k)).trans F, ?_, fun x u => ?_⟩
  · have hm : fibredSolidTorus p q = fibredSolidTorus (a * p' + k * q') (d * q') := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact (fibredSolidTorus_neg_neg p q).symm
    rw [hm]
    ext x y
    simp only [Setoid.comap_rel, Homeomorph.trans_apply]
    rw [← Setoid.comap_rel (f := F), hF, ← Setoid.comap_rel (f := solidTorusTwist k),
      comap_solidTorusTwist, ← Setoid.comap_rel (f := C), hC]
  · obtain ⟨h1, h2⟩ := hC' x u
    simp only [Homeomorph.trans_apply, (hF' _).1, (hF' _).2, solidTorusTwist_fst,
      solidTorusTwist_snd, h1, h2]
    simp [mul_comm]

end Manifold3

end
