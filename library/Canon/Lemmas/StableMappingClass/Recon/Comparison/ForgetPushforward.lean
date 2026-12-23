/-
Integration along the fibres of forgetting a point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmallCopy
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Basic

/-!
# Integration along the fibres of forgetting a point

Forgetting a point of curves with at least one point has a class of degree two pushing forward to
one.  On copies in `Type` of the spaces of Deligne–Mumford data the integral along a transfer of
value `r` of a class with push-forward `β` is therefore `r` times `β`, up to a coboundary, over
every open set where the fibres are path connected and form a surface fibration for that class.
This applies to the pull-backs of `ψ^(j+1)` and `κ_j` by forgetting many points.

## Main definitions

* `StableMappingClass.Recon.IsForgetCopy M h a b p e`: copies of forgetting with such a class.

## Main results

* `StableMappingClass.Recon.exists_isForgetCopy`: the copies.
* `StableMappingClass.Recon.IsForgetCopy.integral_sub_mem_coboundaries`: the comparison.
* `StableMappingClass.Recon.IsForgetCopy.integral_sub_mem_coboundaries_kappa`: its case of `κ_j`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass.FibreTransfer

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- A small copy in a given dimension. -/
theorem exists_smallCopy_of_eq (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n) {d : ℕ}
    (hd : 3 * g + n - 3 = d) (hd0 : d ≠ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (e : X ≃ₜ M.space g n) (weight : X → ℕ) (chart : X → OrbifoldChart d X)
      (h : IsOrbifoldAtlas weight chart),
        ∀ x, h.integral (cohomologyRingTransport ℂ (e : C(X, M.space g n)) x) =
          M.integral g n x := by
  subst hd
  obtain ⟨X, i₁, i₂, i₃, e, weight, chart, h, -, -, -, -, -, -, hint⟩ :=
    exists_smallCopy hM hs hd0
  exact ⟨X, i₁, i₂, i₃, e, weight, chart, h, hint⟩

/-- **Copies in `Type` of forgetting a point** with a class of degree two pushing forward to one,
for integrals of compact orbifolds. -/
structure IsForgetCopy (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (a : X ≃ₜ M.space g (n + 1)) (b : Y ≃ₜ M.space g n) (p : C(X, Y))
    (e : singularCocyclesB ℂ X ℂ 2) : Prop where
  /-- It is forgetting in the copies. -/
  comm : (M.forget h).comp (a : C(X, M.space g (n + 1))) = (b : C(Y, M.space g n)).comp p
  /-- The copies are orbifolds with the given integrals, and `e` pushes forward to one. -/
  exists_atlases : ∃ (d : ℕ) (weight : X → ℕ) (chart : X → OrbifoldChart (d + 1) X)
    (weight' : Y → ℕ) (chart' : Y → OrbifoldChart d Y) (h₁ : IsOrbifoldAtlas weight chart)
    (h₂ : IsOrbifoldAtlas weight' chart'), d ≠ 0 ∧
      (∀ x, h₁.integral (cohomologyRingTransport ℂ (a : C(X, M.space g (n + 1))) x) =
        M.integral g (n + 1) x) ∧
      (∀ y, h₂.integral (cohomologyRingTransport ℂ (b : C(Y, M.space g n)) y) =
        M.integral g n y) ∧
      IsPushforward p h₁.integral h₂.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e)) 1

/-- **Forgetting a point has copies in `Type`.** -/
theorem exists_isForgetCopy (hM : M.IsDeligneMumford) (hG : ForgetFacts M) {g m : ℕ}
    (h : 2 < 2 * g + (m + 1)) (hd : 3 * g + (m + 1) - 3 ≠ 0) :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (a : X ≃ₜ M.space g (m + 2)) (b : Y ≃ₜ M.space g (m + 1)) (p : C(X, Y))
      (e : singularCocyclesB ℂ X ℂ 2), IsForgetCopy M h a b p e := by
  obtain ⟨Y, _, _, _, b, weight', chart', h₂, hJ⟩ := exists_smallCopy_of_eq hM h rfl hd
  obtain ⟨X, _, _, _, a, weight, chart, h₁, hI⟩ := exists_smallCopy_of_eq hM (n := m + 2)
    (by omega) (show 3 * g + (m + 2) - 3 = 3 * g + (m + 1) - 3 + 1 by omega) (Nat.succ_ne_zero _)
  obtain ⟨e₀, he₀⟩ := exists_isPushforward_forget_unit hM hG h
  let p : C(X, Y) := (b.symm : C(M.space g (m + 1), Y)).comp
    ((M.forget h).comp (a : C(X, M.space g (m + 2))))
  have hp : (M.forget h).comp (a : C(X, M.space g (m + 2))) =
      (b : C(Y, M.space g (m + 1))).comp p :=
    ContinuousMap.ext fun x => (b.apply_symm_apply _).symm
  have he₁ := IsPushforward.transport a b hp hI hJ he₀
  obtain ⟨e, he⟩ := singularCohomologyB.exists_mk_eq
    (cohomologyTransport ℂ (a : C(X, M.space g (m + 2))) 2 e₀)
  rw [map_one, show cohomologyRingTransport ℂ (a : C(X, M.space g (m + 2)))
      (ComplexCohomology.of 2 e₀) = ComplexCohomology.of 2 (Submodule.Quotient.mk e) from
    (cohomologyRingTransport_of _ 2 e₀).trans (congrArg _ he.symm)] at he₁
  exact ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, b, p, e, hp, _, weight, chart, weight', chart', h₁, h₂, hd, hI, hJ,
    he₁⟩

variable {g n : ℕ} {h : 2 < 2 * g + n} {X Y : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {a : X ≃ₜ M.space g (n + 1)} {b : Y ≃ₜ M.space g n} {p : C(X, Y)}
  {e : singularCocyclesB ℂ X ℂ 2}

/-- **Integration along the fibres of forgetting is push-forward.** -/
theorem IsForgetCopy.integral_sub_mem_coboundaries (hc : IsForgetCopy M h a b p e) {U : Set Y}
    (hU : IsOpen U) (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1))
    {B' : SSet.{0}} {f : B' ⟶ TopCat.toSSet.obj (TopCat.of U)} {r : ℂ}
    {T : ∀ k, B' _⦋k⦌ →
      Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[k] : SSet.{0}) (k + 2)}
    (hT : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1) r f T)
    {k : ℕ} {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)}
    (hαβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    {φ : singularCocyclesB ℂ X ℂ (k + 2)} {ψ : singularCocyclesB ℂ Y ℂ k}
    (hφ : ComplexCohomology.of _ (Submodule.Quotient.mk φ) =
      cohomologyRingTransport ℂ (a : C(X, M.space g (n + 1))) α)
    (hψ : ComplexCohomology.of _ (Submodule.Quotient.mk ψ) =
      cohomologyRingTransport ℂ (b : C(Y, M.space g n)) β) :
    integral (T k) (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) φ.1) -
        r • SSet.pullCochain f (singularCochainMap ℂ ℂ k ((ContinuousMap.id Y).restrict U) ψ.1) ∈
      Classifying.coboundaries ℂ B' k := by
  obtain ⟨hcomm, d, weight, chart, weight', chart', h₁, h₂, hd, hI, hJ, he⟩ := hc
  have hab := IsPushforward.transport a b hcomm hI hJ hαβ
  rw [← hφ, ← hψ] at hab
  have key := smul_integral_sub_smul_mem_coboundaries (κ := 1) h₁ h₂ hd
    (by rwa [one_smul]) hU hfibre hp hT hab
  rwa [one_smul] at key

/-- **The case of the pull-backs of `ψ^(j+1)` and `κ_j`** by forgetting `m` points. -/
theorem IsForgetCopy.integral_sub_mem_coboundaries_kappa {m : ℕ} {hm : 2 < 2 * g + (n + m)}
    {a : X ≃ₜ M.space g (n + m + 1)} {b : Y ≃ₜ M.space g (n + m)} (hM : M.IsDeligneMumford)
    (hG : ForgetFacts M) (hc : IsForgetCopy M hm a b p e) (hn : 2 < 2 * g + n) {U : Set Y}
    (hU : IsOpen U) (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1))
    {B' : SSet.{0}} {f : B' ⟶ TopCat.toSSet.obj (TopCat.of U)} {r : ℂ}
    {T : ∀ k, B' _⦋k⦌ →
      Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[k] : SSet.{0}) (k + 2)}
    (hT : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1) r f T)
    (j : ℕ) {k : ℕ} {φ : singularCocyclesB ℂ X ℂ (k + 2)} {ψ : singularCocyclesB ℂ Y ℂ k}
    (hφ : ComplexCohomology.of _ (Submodule.Quotient.mk φ) = cohomologyRingTransport ℂ
      ((forgetMiddle M hn m).comp (a : C(X, M.space g (n + m + 1))))
      (M.psiClass (Fin.last n) ^ (j + 1)))
    (hψ : ComplexCohomology.of _ (Submodule.Quotient.mk ψ) = cohomologyRingTransport ℂ
      ((M.forgetMany hn m).comp (b : C(Y, M.space g (n + m)))) (kappaClass M j g n)) :
    integral (T k) (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) φ.1) -
        r • SSet.pullCochain f (singularCochainMap ℂ ℂ k ((ContinuousMap.id Y).restrict U) ψ.1) ∈
      Classifying.coboundaries ℂ B' k := by
  refine hc.integral_sub_mem_coboundaries hU hfibre hp hT
    (isPushforward_forgetMiddle_kappa hM hG hn j m hm) ?_ ?_
  · rw [hφ, ← cohomologyRingTransport_cohomologyRingTransport, cohomologyRingTransport_eq_map]
  · rw [hψ, ← cohomologyRingTransport_cohomologyRingTransport, cohomologyRingTransport_eq_map]

end StableMappingClass.Recon
