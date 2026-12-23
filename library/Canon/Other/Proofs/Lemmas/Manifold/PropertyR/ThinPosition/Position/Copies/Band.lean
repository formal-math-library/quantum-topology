import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.MorseShift

/-!
# The band about a moving critical value

At a critical point of a height on a surface in a three-manifold, where the height itself is
regular, a velocity leaving the surface changes the height. So when a surface moves off itself its
critical values move strictly, and about each of them a band has regular ends for small times and
is regular, at some small time, beside the old value.

## Main results

* `Canon.mfderiv_apply_ne_zero_of_isCriticalPoint`
* `Canon.exists_regular_band_of_deriv_ne_zero`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- Two forms that vanish on a hyperplane, the second nonzero: where the first is nonzero, so is
the second. -/
theorem apply_ne_zero_of_comp_eq_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] {A : V →ₗ[ℝ] W} (hA : Injective A)
    (hdim : finrank ℝ W = finrank ℝ V + 1) {a b : W →ₗ[ℝ] ℝ} (ha : a ∘ₗ A = 0) (hb : b ∘ₗ A = 0)
    (hb0 : b ≠ 0) {v : W} (hv : a v ≠ 0) : b v ≠ 0 := by
  intro hbv
  have hA' : A.range ≤ b.ker := by
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun hb u
  have hlt : A.range < b.ker := lt_of_le_of_ne hA' fun h => by
    obtain ⟨u, rfl⟩ : v ∈ A.range := h ▸ LinearMap.mem_ker.2 hbv
    exact hv (DFunLike.congr_fun ha u)
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hA] at h
  refine hb0 (LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_))
  have := Submodule.finrank_le b.ker
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- At a critical point of a height on an immersed hypersurface at which the height is regular, the
height changes along every vector on which a form vanishing on the hypersurface does not vanish. -/
theorem mfderiv_apply_ne_zero_of_isCriticalPoint [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E' = finrank ℝ E + 1) {e : Y → M} {y : Y}
    (he : MDifferentiableAt I J e y) (hinj : Injective (mfderiv I J e y)) {h g : M → ℝ}
    (hh : MDifferentiableAt J 𝓘(ℝ, ℝ) h (e y)) (hh0 : mfderiv J 𝓘(ℝ, ℝ) h (e y) ≠ 0)
    (hcrit : IsCriticalPoint I (h ∘ e) y)
    (hg : (mfderiv J 𝓘(ℝ, ℝ) g (e y)).comp (mfderiv I J e y) = 0)
    {v : TangentSpace J (e y)} (hv : mfderiv J 𝓘(ℝ, ℝ) g (e y) v ≠ 0) :
    mfderiv J 𝓘(ℝ, ℝ) h (e y) v ≠ 0 := by
  let A : E →L[ℝ] E' := mfderiv I J e y
  let a : E' →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) g (e y)
  let b : E' →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) h (e y)
  have hb : b.comp A = 0 :=
    (mfderiv_comp y hh he).symm.trans hcrit.2
  exact apply_ne_zero_of_comp_eq_zero (A := A.toLinearMap) (a := a.toLinearMap)
    (b := b.toLinearMap) hinj hdim (congrArg ContinuousLinearMap.toLinearMap hg :)
    (congrArg ContinuousLinearMap.toLinearMap hb :)
    (fun h0 => hh0 (ContinuousLinearMap.coe_injective h0)) hv

/-- If the member at zero has in the band of half width `ε` about `c` a single critical point, a
non-degenerate one of value `c` at which the value moves with the parameter, then for some small
`η` the ends of the band are regular up to `η`, and at `η` so is the band on one side of some
level beside `c`. -/
theorem exists_regular_band_of_deriv_ne_zero [FiniteDimensional ℝ E] [IsManifold I ∞ Y]
    [T2Space Y] {F : ℝ → Y → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {C : Set Y} (hC : IsCompact C) (hCI : C ⊆ I.interior Y) {c ε : ℝ} (hε : 0 < ε) {p : Y}
    (hp : IsNondegenerateCriticalPoint I (F 0) p) (hpc : F 0 p = c)
    (hone : ∀ y ∈ C, IsCriticalPoint I (F 0) y → |F 0 y - c| ≤ ε → y = p)
    (hd : deriv (fun t => F t p) 0 ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η ∈ Ioc 0 η₀,
      (∀ t ∈ Icc 0 η, ∀ y ∈ C, IsCriticalPoint I (F t) y → F t y ≠ c - ε ∧ F t y ≠ c + ε) ∧
      ∃ r ∈ Ioo (c - ε) (c + ε),
        (r < c ∧ ∀ y ∈ C, IsCriticalPoint I (F η) y → F η y ∉ Icc r (c + ε)) ∨
          (c < r ∧ ∀ y ∈ C, IsCriticalPoint I (F η) y → F η y ∉ Icc (c - ε) r) := by
  rcases hd.lt_or_gt with hneg | hpos
  · obtain ⟨η, hη, hend, r, hr, hband⟩ := exists_regular_band hF hC hCI hε
      (fun y hy hyc hyb => by cases hone y hy hyc hyb; exact ⟨hpc, hp, hneg⟩) hη₀
    exact ⟨η, hη, hend, r, ⟨hr.1, by linarith [hr.2]⟩, .inl ⟨hr.2, hband⟩⟩
  · have hneg : ∀ t y, IsCriticalPoint I (F t) y → IsCriticalPoint I (fun z => -F t z) y :=
      fun t y h => isCriticalPoint_neg_iff.2 h
    obtain ⟨η, hη, hend, r, hr, hband⟩ := exists_regular_band (F := fun t y => -F t y) hF.neg hC
      hCI (c := -c) hε (fun y hy hyc hyb => by
        cases hone y hy (isCriticalPoint_neg_iff.1 hyc)
          (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub] at hyb)
        exact ⟨by rw [hpc], hp.neg, by simpa using hpos⟩) hη₀
    refine ⟨η, hη, fun t ht y hy hc => ?_, -r, ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      .inr ⟨by linarith [hr.2], fun y hy hc hm => hband y hy (hneg η y hc)
        ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩⟩
    obtain ⟨h1, h2⟩ := hend t ht y hy (hneg t y hc)
    exact ⟨fun h => h2 (by linarith), fun h => h1 (by linarith)⟩

end Canon

end
