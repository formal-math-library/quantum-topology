/-
Homology classes of orbit sets.
-/
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold3.CurveClass
import Canon.Lemmas.Manifold3.ReebReturn
import Canon.Lemmas.Manifold3.SaddleTube

/-!
# Homology classes of orbit sets

Every set of closed orbits with multiplicities has a class, on a Hausdorff manifold only one, and
the class of a union of disjoint sets is the sum of the classes.  If a circle-valued function turns
once along every orbit, it turns along the class as many times as the orbits have multiplicities in
all.  On the solid tube with a saddle form this is the winding round the circle.

## Main results

* `Manifold3.exists_hasOrbitSetClass`
* `Manifold3.HasOrbitSetClass.unique`
* `Manifold3.HasOrbitSetClass.add`
* `Manifold3.hasOrbitSetClass_natCast_iff`
* `Manifold3.HasOrbitSetClass.winding_eq`
* `Manifold3.SaddleTube.winding_of_hasOrbitSetClass`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {R : Type*} [Semiring R]
  [Module R (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))]

/-- Finitely many closed orbits with multiplicities have a total homology class. -/
theorem exists_hasOrbitSetClass {m : Set M →₀ R}
    (hm : ∀ C ∈ m.support, ∃ γ T, IsKernelOrbit α η γ T ∧ range γ = C) :
    ∃ Γ, HasOrbitSetClass α m Γ η := by
  have h : ∀ C ∈ m.support, ∃ h, HasOrbitClass α C h η := fun C hC => by
    obtain ⟨γ, T, hγ, hr⟩ := hm C hC
    exact ⟨_, γ, T, ⟨fun s => γ (T * (s : Fin 2 → ℝ) 1), hγ.2.1.1.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩, hγ, hr,
      fun s => rfl, rfl⟩
  choose! f hf using h
  exact ⟨_, f, hf, rfl⟩

/-- On a Hausdorff manifold closed orbits with multiplicities have at most one class: it depends
neither on the parametrisations nor on the two-form. -/
theorem HasOrbitSetClass.unique [T2Space M]
    {η' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {m : Set M →₀ R} {Γ Γ'}
    (h : HasOrbitSetClass α m Γ η) (h' : HasOrbitSetClass α m Γ' η') : Γ = Γ' := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  refine Finsupp.sum_congr fun C hC => congrArg (m C • ·) ?_
  obtain ⟨γ, T, σ, ⟨hT, ⟨hd, hv⟩, hp, hi⟩, hr, hσ, hh⟩ := hf C hC
  obtain ⟨γ', T', σ', ⟨hT', ⟨hd', hv'⟩, hp', hi'⟩, hr', hσ', hh'⟩ := hf' C hC
  rw [← hh, ← hh']
  exact cycleClass_eq_of_range_eq hT hT' hd hd' (fun t => (hv t).1.symm ▸ one_pos)
    (fun t => (hv' t).1.symm ▸ one_pos) hp hp' hi hi' (hr.trans hr'.symm) hσ hσ'

/-- The class of two sets of orbits without a common orbit is the sum of the classes. -/
theorem HasOrbitSetClass.add {m m' : Set M →₀ R} {Γ Γ'} (h : HasOrbitSetClass α m Γ η)
    (h' : HasOrbitSetClass α m' Γ' η) (hd : Disjoint m.support m'.support) :
    HasOrbitSetClass α (m + m') (Γ + Γ') η := by
  classical
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  refine ⟨fun C => if C ∈ m.support then f C else f' C, fun C hC => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hf C h
    · exact hf' C ((Finset.mem_union.1 (Finsupp.support_add hC)).resolve_left h)
  · refine (Finsupp.sum_add_index_of_disjoint hd _).trans (congrArg₂ (· + ·)
      (Finsupp.sum_congr fun C hC => ?_) (Finsupp.sum_congr fun C hC => ?_))
    · exact congrArg (m C • ·) (if_pos hC)
    · exact congrArg (m' C • ·) (if_neg fun h => Finset.disjoint_left.1 hd h hC)

/-- Natural multiplicities may be taken as integers. -/
theorem hasOrbitSetClass_natCast_iff {m : Set M →₀ ℕ} {Γ} :
    HasOrbitSetClass α (m.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) Γ η ↔
      HasOrbitSetClass α m Γ η := by
  refine exists_congr fun f => and_congr ?_ ?_
  · rw [Finsupp.support_mapRange_of_injective _ _ Nat.cast_injective]
  · refine Eq.congr_left ((Finsupp.sum_mapRange_index fun C =>
      Module.zero_smul (R := ℤ) (f C)).trans
      (Finsupp.sum_congr fun C _ => Nat.cast_smul_eq_nsmul ℤ (m C) (f C)))

/-- If a circle-valued function turns once along every closed orbit, it turns along the class of a
set of orbits as many times as the orbits have multiplicities in all. -/
theorem HasOrbitSetClass.winding_eq {F : M → ℂ}
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom F w) (hF : ∀ {γ : ℝ → M} {T : ℝ}, IsKernelOrbit α η γ T →
      ∃ c : ℝ, ∀ t : ℝ, F (γ (T * t)) = Complex.exp (2 * Real.pi * (c + t : ℝ) * Complex.I))
    {m : Set M →₀ ℤ} {Γ} (h : HasOrbitSetClass α m Γ η) : w Γ = m.sum fun _ k => k := by
  obtain ⟨f, hf, rfl⟩ := h
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨γ, T, σ, hγ, -, hσ, hh⟩ := hf C hC
  obtain ⟨c, hc⟩ := hF hγ
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun x => c + (x : Fin 2 → ℝ) 1, continuous_const.add
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  have h1 := hw.2.2 σ θ (by rw [hσ, hσ]; simpa using (hγ.2.2.1 0).symm) fun x => by rw [hσ, hc]; rfl
  rw [hh] at h1
  have h2 : w (f C) = 1 := by
    have : ((w (f C) : ℤ) : ℝ) = 1 := h1.trans (by simp [θ])
    exact_mod_cast this
  refine (map_intCast_smul w ℤ ℤ (m C) (f C)).trans ?_
  rw [h2]
  simp

namespace SaddleTube

/-- The closed orbits of a saddle form are traversed in time one, along the circle. -/
theorem period_eq_one {s : ℝ} {γ : ℝ → SolidTube} {T : ℝ} (h : IsReebOrbit (saddleForm s) γ T) :
    T = 1 ∧ ∀ t, (γ t).2 = (γ 0).2 + (t : UnitAddCircle) := by
  have hφ : IsReebFlow (saddleForm s) (flow s) := by
    refine ⟨contMDiff_flow s, fun q => Prod.ext (Prod.ext ?_ ?_) ?_, fun q =>
      ⟨fun t => (hasMFDerivAt_flow s q t).mdifferentiableAt, fun t => ?_⟩⟩
    iterate 3 simp [flow]
    rw [(hasMFDerivAt_flow s q t).mfderiv]
    have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (reebVector s (flow s t q))) (1 : ℝ) =
        reebVector s (flow s t q) := one_smul ℝ _
    exact e.symm ▸ reebVector_spec s (flow s t q)
  have hflow : ∀ t, γ t = flow s t (γ 0) := fun t => by
    rw [Reeb.flow_trajectory (isContactForm_saddleForm s) hφ h.2.1, add_zero]
  have hback : flow s T (γ 0) = γ 0 := by rw [← hflow, ← h.2.2.1 0, zero_add]
  have hsnd : ∀ t, (γ t).2 = (γ 0).2 + (t : UnitAddCircle) := fun t => congrArg Prod.snd (hflow t)
  have hone : Function.Periodic γ 1 := fun t => by
    have key : ∀ {c x : ℝ}, Real.exp (c * T) * x = x →
        Real.exp (c * (t + 1)) * x = Real.exp (c * t) * x := fun {c x} he => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hc : c = 0 := by simpa [h.1.ne'] using (mul_eq_right₀ hx).1 he
        simp [hc]
    rw [hflow (t + 1), hflow t]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact key (congrArg (fun q : SolidTube => q.1.1) hback)
    · have := key (c := -s) (x := (γ 0).1.2)
        (by simpa [flow] using congrArg (fun q : SolidTube => q.1.2) hback)
      simpa [flow] using this
    · simp [flow]
  refine ⟨le_antisymm (Reeb.period_le h one_pos hone) ?_, hsnd⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
    (add_eq_left.1 ((hsnd T).symm.trans (congrArg Prod.snd (h.2.2.1.eq))))
  rw [← hn, zsmul_one]
  have := h.1
  rw [← hn, zsmul_one] at this
  exact_mod_cast this

/-- The class of closed orbits of a saddle form winds round the circle as many times as the orbits
have multiplicities in all. -/
theorem winding_of_hasOrbitSetClass (s : ℝ)
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q : SolidTube => (AddCircle.toCircle q.2 : ℂ)) w)
    {m : Set SolidTube →₀ ℤ} {Γ} (h : HasOrbitSetClass (saddleForm s) m Γ) :
    w Γ = m.sum fun _ k => k := by
  refine h.winding_eq hw fun {γ T} hγ => ?_
  obtain ⟨rfl, hγ'⟩ := period_eq_one hγ
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (γ 0).2
  refine ⟨c, fun t => ?_⟩
  rw [hγ', ← hc]
  show ((AddCircle.toCircle ((c + 1 * t : ℝ) : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp

end SaddleTube

end Manifold3

end
