import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Canon.Lemmas.StatementNotions.GenusOne.FixesRegular

/-!
# Chambers with a weight that an element of the Weyl group fixes

## Main result

* `StatementNotions.GenusOne.FixesRegular.exists_dominant`
-/

open QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}

/-- Elements of the Weyl group of the Cartan datum come from elements of the Weyl group of the root
datum. -/
theorem exists_forall_coroot_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ G.cartan.weylGroup) :
    ∃ g ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
      ∀ x, (fun i ↦ G.coroot i (g x)) = w fun i ↦ G.coroot i x := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi⟩ := hw
    let k := FurtherNotions.QuantumGroup.CartanDatum.simpleIndex G.cartan i
    refine ⟨(rootDatum G).reflection k, Subgroup.subset_closure ⟨k, rfl⟩, fun x ↦ ?_⟩
    rw [hi, CartanDatum.simpleReflection]
    funext j
    rw [RootPairing.reflection_apply, rootDatum_root_simpleIndex, map_sub, map_zsmul]
    have h : (rootDatum G).coroot' k x = G.coroot i x :=
      congrArg (fun f : Module.Dual ℤ Λ ↦ f x) (rootDatum_coroot_simpleIndex G i)
    rw [h, G.coroot_root]
    rfl
  | one => exact ⟨1, one_mem _, fun x ↦ rfl⟩
  | mul w w' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨g * g', mul_mem hg hg', fun x ↦ (h (g' x)).trans (congrArg w (h' x))⟩
  | inv w _ h =>
    obtain ⟨g, hg, h⟩ := h
    refine ⟨g⁻¹, inv_mem hg, fun x ↦ w.injective ?_⟩
    rw [← h, show g (g⁻¹ x) = x from g.apply_symm_apply x]
    exact (w.apply_symm_apply _).symm

/-- **A fixed chamber.** The element fixes a weight in the closure of a chamber of the Weyl group,
which is orthogonal only to those roots to which all fixed weights are orthogonal. -/
theorem FixesRegular.exists_dominant (h : FixesRegular G s v) :
    ∃ g ∈ Subgroup.closure (Set.range (rootDatum G).reflection), ∃ l, v l = l ∧
      (∀ i, 0 ≤ G.coroot i (g l)) ∧
      (∀ β, s (.ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β l ≠ 0) ∧
      ∀ β, (rootDatum G).coroot' β l = 0 → ∀ m, v m = m → (rootDatum G).coroot' β m = 0 := by
  obtain ⟨l, hl, hl'⟩ : ∃ l, v l = l ∧ ∀ β, (∃ m, v m = m ∧ (rootDatum G).coroot' β m ≠ 0) →
      (rootDatum G).coroot' β l ≠ 0 := by
    have : Finite G.cartan.roots := G.isFiniteType.finite_roots
    let F : AddSubgroup Λ := (LinearMap.eqLocus v.toLinearMap LinearMap.id).toAddSubgroup
    let e : Λ →+ (Module.Dual ℤ Λ →+ ℤ) := AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun f ↦ f x)
      fun f f' ↦ rfl) fun x x' ↦ AddMonoidHom.ext fun f ↦ map_add f x x'
    obtain ⟨_, ⟨l, hl, rfl⟩, hl'⟩ := exists_mem_forall_apply_ne_zero (F.map e)
      (fun β : {β // ∃ m, v m = m ∧ (rootDatum G).coroot' β m ≠ 0} ↦ (rootDatum G).coroot' β)
      fun ⟨β, m, hm, hm'⟩ ↦ ⟨_, ⟨m, hm, rfl⟩, hm'⟩
    exact ⟨l, hl, fun β hβ ↦ hl' ⟨β, hβ⟩⟩
  obtain ⟨w, hw, h0⟩ := G.isFiniteType.exists_weylGroup_apply_nonneg fun j ↦ G.coroot j l
  obtain ⟨g, hg, hgw⟩ := exists_forall_coroot_apply hw
  refine ⟨g, hg, l, hl, fun i ↦ congrFun (hgw l) i ▸ h0 i, fun β hβ ↦ hl' β (h.exists_fixed β hβ),
    fun β hβ m hm ↦ ?_⟩
  by_contra hm'
  exact hl' β ⟨m, hm, hm'⟩ hβ

end StatementNotions.GenusOne
