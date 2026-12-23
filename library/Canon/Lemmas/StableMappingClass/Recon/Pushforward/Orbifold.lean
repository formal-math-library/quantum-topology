/-
Push-forward into a compact orbifold.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CocyclePullback
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Basic
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Finiteness
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# Push-forward into a compact orbifold

The cohomology of a compact orbifold is finite dimensional, vanishes above the top degree and
pairs perfectly with itself, so every functional on it is integration against exactly one class.
Hence every class has exactly one push-forward along every map into the orbifold, for any
integration on the source; its degree is shifted by the difference of the dimensions; and it
vanishes on an open set over which the pushed class vanishes.  In particular a push-forward
vanishes on an open set which misses the image of the map.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_forall_integral_mul_eq`: functionals.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.existsUnique_isPushforward`: push-forwards exist and
  are unique.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.isPushforward_apply_eq_zero`: degrees.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.pullback_restrict_isPushforward`: open restriction.
-/

open AlgebraicTopology DirectSum Set ModuliIntersectionData

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {d : ℕ} {weight : Y → ℕ} {chart : Y → OrbifoldChart d Y}

/-- Only the complementary component of a class meets a homogeneous class under the integral. -/
theorem IsOrbifoldAtlas.integral_mul_of_eq (h : IsOrbifoldAtlas weight chart) {k l : ℕ}
    (hkl : k + l = 2 * d) (β : ComplexCohomology Y) (a : singularCohomologyB ℂ Y ℂ l) :
    h.integral (β * ComplexCohomology.of l a) =
      h.integral (ComplexCohomology.of k (β k) * ComplexCohomology.of l a) := by
  classical
  induction β using DirectSum.induction_on with
  | zero => rw [DirectSum.zero_apply, map_zero]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, DirectSum.add_apply, map_add, add_mul, map_add]
  | of m b =>
    by_cases hm : m = k
    · subst hm
      rw [DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), map_zero, zero_mul, map_zero]
      exact (congrArg h.integral (of_mul_of_eq b a)).trans (h.integral_of_ne (by omega) _)

/-- **Every functional is integration against a class.** -/
theorem IsOrbifoldAtlas.exists_forall_integral_mul_eq (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) (L : ComplexCohomology Y →ₗ[ℂ] ℂ) :
    ∃ β : ComplexCohomology Y, ∀ γ, h.integral (β * γ) = L γ := by
  classical
  have hex : ∀ l : Fin (2 * d + 1), ∃ c : singularCohomologyB ℂ Y ℂ (2 * d - l),
      ∀ b : singularCohomologyB ℂ Y ℂ l,
        h.integral (ComplexCohomology.of _ c * ComplexCohomology.of _ b) =
          L (ComplexCohomology.of _ b) := by
    intro l
    have := h.finiteDimensional_cohomology hd l
    have := h.finiteDimensional_cohomology hd (2 * d - l)
    have hl : 2 * d - (l : ℕ) + l = 2 * d := by omega
    let A : singularCohomologyB ℂ Y ℂ (2 * d - l) →ₗ[ℂ]
        Module.Dual ℂ (singularCohomologyB ℂ Y ℂ l) :=
      ((LinearMap.mul ℂ (ComplexCohomology Y)).compl₁₂ (ComplexCohomology.of _)
        (ComplexCohomology.of _)).compr₂ h.integral
    have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun c hc =>
      h.eq_zero_of_forall_integral_mul_eq_zero' hd hl fun b => LinearMap.congr_fun hc b
    have hA' : Function.Injective A.flip := (injective_iff_map_eq_zero A.flip).2 fun b hb =>
      h.eq_zero_of_forall_integral_mul_eq_zero hd hl fun c => LinearMap.congr_fun hb c
    have hdim : Module.finrank ℂ (singularCohomologyB ℂ Y ℂ (2 * d - l)) =
        Module.finrank ℂ (Module.Dual ℂ (singularCohomologyB ℂ Y ℂ l)) := by
      rw [Subspace.dual_finrank_eq]
      refine le_antisymm ?_ ?_
      · exact (LinearMap.finrank_le_finrank_of_injective hA).trans_eq Subspace.dual_finrank_eq
      · exact (LinearMap.finrank_le_finrank_of_injective hA').trans_eq Subspace.dual_finrank_eq
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hA
      (L.comp (ComplexCohomology.of _))
    exact ⟨c, fun b => LinearMap.congr_fun hc b⟩
  choose c hc using hex
  refine ⟨∑ l : Fin (2 * d + 1), ComplexCohomology.of _ (c l), fun γ => ?_⟩
  induction γ using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | of m b =>
    by_cases hm : m < 2 * d + 1
    · rw [Finset.sum_mul, map_sum, Finset.sum_eq_single ⟨m, hm⟩]
      · exact hc ⟨m, hm⟩ b
      · intro l _ hl
        have hl' : (l : ℕ) ≠ m := fun h' => hl (Fin.ext h')
        exact (congrArg h.integral (of_mul_of_eq _ b)).trans (h.integral_of_ne (by omega) _)
      · exact fun hm' => absurd (Finset.mem_univ _) hm'
    · rw [h.eq_zero_of_degree_lt hd (by omega) b, map_zero, mul_zero, map_zero, map_zero]

/-- **The pairing has no kernel** on the whole cohomology. -/
theorem IsOrbifoldAtlas.eq_zero_of_forall_integral_mul (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {β : ComplexCohomology Y} (hβ : ∀ γ, h.integral (β * γ) = 0) : β = 0 := by
  classical
  refine DirectSum.ext_component ℂ fun k => ?_
  rw [map_zero, ← DirectSum.apply_eq_component]
  rcases le_or_gt k (2 * d) with hk | hk
  · refine h.eq_zero_of_forall_integral_mul_eq_zero' hd (Nat.add_sub_cancel' hk) fun a => ?_
    rw [← h.integral_mul_of_eq (Nat.add_sub_cancel' hk), hβ]
  · exact h.eq_zero_of_degree_lt hd hk _

/-- **Push-forwards exist and are unique**, for every class and every integration on the
source. -/
theorem IsOrbifoldAtlas.existsUnique_isPushforward (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    (f : C(X, Y)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X) :
    ∃! β, IsPushforward f I h.integral α β := by
  obtain ⟨β, hβ⟩ := h.exists_forall_integral_mul_eq hd
    ((I.comp (LinearMap.mulLeft ℂ α)).comp (ComplexCohomology.pullback f).toLinearMap)
  exact ⟨β, hβ, fun β' hβ' =>
    IsPushforward.unique (fun _ => h.eq_zero_of_forall_integral_mul hd) hβ' hβ⟩

/-- **Degrees**: the push-forward of a class of degree `k` for an integration of degree `n` lives
in the degree `k + 2 d - n`. -/
theorem IsOrbifoldAtlas.isPushforward_apply_eq_zero (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {n : ℕ}
    (hI : ∀ j ≠ n, ∀ a : singularCohomologyB ℂ X ℂ j, I (ComplexCohomology.of j a) = 0) {k : ℕ}
    {a : singularCohomologyB ℂ X ℂ k} {β : ComplexCohomology Y}
    (hβ : IsPushforward f I h.integral (ComplexCohomology.of k a) β) {m : ℕ}
    (hm : m + n ≠ k + 2 * d) : β m = 0 := by
  rcases le_or_gt m (2 * d) with hk | hk
  · refine h.eq_zero_of_forall_integral_mul_eq_zero' hd (Nat.add_sub_cancel' hk) fun b => ?_
    rw [← h.integral_mul_of_eq (Nat.add_sub_cancel' hk), hβ]
    refine (congrArg I ?_).trans (hI (k + (2 * d - m)) (by omega)
      (cupProductB (LinearMap.mul ℂ ℂ) a
        (singularCohomologyB.map ℂ ℂ (2 * d - m) f b)))
    rw [← of_mul_of_eq]
    exact congrArg (_ * ·) (singularCohomologyRingMap_of ℂ f _ b)
  · exact h.eq_zero_of_degree_lt hd hk _

/-- **Open restriction**: if the pushed class vanishes over an open set `U`, so does its
push-forward. -/
theorem IsOrbifoldAtlas.pullback_restrict_isPushforward (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {U : Set Y} (hU : IsOpen U) {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {α : ComplexCohomology X} {β : ComplexCohomology Y}
    (hα : ComplexCohomology.pullback ((ContinuousMap.id X).restrict (f ⁻¹' U)) α = 0)
    (hβ : IsPushforward f I h.integral α β) :
    ComplexCohomology.pullback ((ContinuousMap.id Y).restrict U) β = 0 := by
  classical
  refine DirectSum.ext_component ℂ fun l => ?_
  rw [map_zero, ← DirectSum.apply_eq_component, ComplexCohomology.pullback_apply]
  rcases le_or_gt l (2 * d) with hl | hl
  swap
  · rw [h.eq_zero_of_degree_lt hd hl (β l), map_zero]
  obtain ⟨γ, hγ⟩ := singularCohomologyB.exists_mk_eq (β l)
  rw [← hγ, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff]
  refine mem_singularCoboundariesB_of_forall fun w hw => ?_
  let i : C(U, Y) := (ContinuousMap.id Y).restrict U
  have hw' : singularChainBoundary Y l (singularChainPush l i w) = 0 :=
    singularChainBoundary_push_eq_zero i hw
  obtain ⟨ψ, ⟨V, hV, hUV, hψV⟩, hψ⟩ := h.exists_supported_integral_mul_eq hd
    (k := 2 * d - l) (l := l) (by omega) hU.isClosed_compl
    (singularChainPush_mem_singularChainsIn_of_forall _ i (fun x => by
      rw [compl_compl]; exact x.2) w) hw'
  refine (linearCombination_singularChainPush l i γ.1 w).symm.trans
    ((hψ γ).symm.trans ?_)
  refine (congrArg h.integral (of_mul_of_comm _ _)).trans ?_
  rw [map_zsmul, hγ]
  refine (congrArg (_ • ·) ((h.integral_mul_of_eq (show l + (2 * d - l) = 2 * d by omega) β
    (Submodule.Quotient.mk ψ)).symm.trans (hβ _))).trans ?_
  suffices hzero : α * ComplexCohomology.pullback f
      (ComplexCohomology.of (2 * d - l) (Submodule.Quotient.mk ψ)) = 0 by
    rw [hzero, map_zero, smul_zero]
  refine ComplexCohomology.mul_eq_zero_of_cover (hU.preimage f.continuous)
    (hV.preimage f.continuous) (eq_univ_of_forall fun x => (em (f x ∈ U)).imp_right
      fun hx => hUV hx) hα ?_
  exact (singularCohomologyRingMap_map ℂ f _ _).trans
    (StableMappingClass.Moduli.pullback_of_mk_eq_zero (A := V) hψV fun x => x.2)

/-- **A push-forward vanishes away from the image.** -/
theorem IsOrbifoldAtlas.pullback_restrict_isPushforward_of_disjoint
    (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) {U : Set Y} (hU : IsOpen U) {f : C(X, Y)}
    (hf : ∀ x, f x ∉ U) {I : ComplexCohomology X →ₗ[ℂ] ℂ} {α : ComplexCohomology X}
    {β : ComplexCohomology Y} (hβ : IsPushforward f I h.integral α β) :
    ComplexCohomology.pullback ((ContinuousMap.id Y).restrict U) β = 0 :=
  h.pullback_restrict_isPushforward hd hU
    (ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty
      (Set.eq_empty_of_forall_notMem hf) α) hβ

end StableMappingClass.Moduli
