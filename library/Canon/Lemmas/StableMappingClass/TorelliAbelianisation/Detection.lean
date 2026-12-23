/-
Detection of the classes with trivial Johnson value by homomorphisms to `ℤ/2`.
-/
import Canon.Lemmas.StableMappingClass.Johnson.Tau
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.KernelClasses
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneClass

/-!
# Detection of the kernel of `tau` in the abelianisation

An element of the word Torelli group with trivial value of `tau` has trivial class in the
abelianisation as soon as, for every quadratic refinement `q` of the form, some homomorphism to
`ℤ/2` kills it and has the value `q a * q b` at the separating twists of genus one.

## Main results

* `StableMappingClass.TorelliAbelianisation.cls_eq_one_of_forall_quadratic`
-/

open scoped commutatorElement
open Surface.Johnson (Homology wordStabilizer form)
open StableMappingClass.Johnson (tau wordTorelli homAction)
open StableMappingClass.Torelli (sepTwist bpMap kernel toKernel IsPairTransitive twistClass
  twist_firstHandles)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {g : ℕ}

/-- The twist about the first handle is the separating twist of genus one. -/
theorem twist_single_zero (hg : 1 ≤ g) :
    Handles.twist (Handles.single (⟨0, hg⟩ : Fin g)) =
      (sepTwist 0 1 hg : MulAut (FreeGroup (Fin g ⊕ Fin g))) := by
  rw [← twist_firstHandles hg]
  exact congrArg Handles.twist (RelEmbedding.ext fun j => by rw [Subsingleton.elim j 0]; rfl)

/-- The class of a product of conjugates of twists about the first handles is a product of
conjugate twist classes. -/
theorem cls_mem_closure_twistClass (α : wordTorelli g)
    (hα : (⟨α, α.2.1⟩ : wordStabilizer g) ∈ Subgroup.closure
      {y | ∃ (f : wordStabilizer g) (h : ℕ) (hh : h ≤ g), y = f * sepTwist 0 h hh * f⁻¹}) :
    Torelli.cls α.2 ∈ Subgroup.closure
      {v | ∃ (φ : wordStabilizer g) (j : ℕ) (hj : j ≤ g),
        Torelli.conj g φ (twistClass (Handles.firstHandles hj)) = v} := by
  set T := Subgroup.closure
    {v | ∃ (φ : wordStabilizer g) (j : ℕ) (hj : j ≤ g),
      Torelli.conj g φ (twistClass (Handles.firstHandles hj)) = v}
  suffices key : ∀ y ∈ Subgroup.closure
      {y | ∃ (f : wordStabilizer g) (h : ℕ) (hh : h ≤ g), y = f * sepTwist 0 h hh * f⁻¹},
      ∃ hy : y ∈ kernel g, Abelianization.of ⟨y, hy⟩ ∈ T by
    obtain ⟨hy, h⟩ := key _ hα
    exact h
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨f, j, hj, rfl⟩ := hy
    have hs := Johnson.conj_mem_wordTorelli f.2 (Handles.twist_mem_wordTorelli
      (Handles.firstHandles hj))
    rw [twist_firstHandles hj] at hs
    refine ⟨Torelli.mem_kernel_iff.2 hs, ?_⟩
    refine Subgroup.subset_closure ⟨f, j, hj, ?_⟩
    refine (Torelli.conj_cls f.2 _).trans ?_
    refine congrArg Abelianization.of (Subtype.ext (Subtype.ext ?_))
    change f.1 * Handles.twist (Handles.firstHandles hj) * f.1⁻¹ = _
    rw [twist_firstHandles hj]
    rfl
  | one => exact ⟨one_mem _, by rw [show (⟨1, one_mem _⟩ : kernel g) = 1 from rfl, map_one]
                                exact one_mem _⟩
  | mul u v _ _ hu hv =>
    obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨mul_mem hu hv, ?_⟩
    rw [show (⟨u * v, mul_mem hu hv⟩ : kernel g) = ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul]
    exact mul_mem hu' hv'
  | inv u _ hu =>
    obtain ⟨hu, hu'⟩ := hu
    refine ⟨inv_mem hu, ?_⟩
    rw [show (⟨u⁻¹, inv_mem hu⟩ : kernel g) = ⟨u, hu⟩⁻¹ from rfl, map_inv]
    exact inv_mem hu'

/-- **Detection.**  In genus at least three, given transitivity on pairs, normal generation of
the word Torelli group by `bpMap 0 1` and generation of the kernel of `tau` by conjugate
separating twists, the homomorphisms with the values `q a * q b` separate the classes with
trivial value of `tau`. -/
theorem cls_eq_one_of_forall_quadratic (hg : 3 ≤ g) (htr : ∀ j ≤ g, IsPairTransitive j)
    (hgen : (wordTorelli g).subgroupOf (wordStabilizer g) ≤
      Subgroup.normalClosure {bpMap 0 1 (by omega : 1 < g)})
    (hker : ∀ α : wordTorelli g, tau g α = 1 →
      (⟨α, α.2.1⟩ : wordStabilizer g) ∈ Subgroup.closure
        {y | ∃ (f : wordStabilizer g) (h : ℕ) (hh : h ≤ g), y = f * sepTwist 0 h hh * f⁻¹})
    (α : wordTorelli g) (hα : tau g α = 1)
    (hsep : ∀ q : Homology g → ZMod 2, (∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)) →
      ∃ β : kernel g →* Multiplicative (ZMod 2),
        (∀ (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (y : kernel g), σ ∈ wordStabilizer g →
          ((y : wordStabilizer g) : MulAut (FreeGroup (Fin g ⊕ Fin g))) =
            σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
          (β y).toAdd = q (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
            q (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1))) ∧
        β (toKernel α.2) = 1) : Torelli.cls α.2 = 1 := by
  have hg1 : 1 ≤ g := by omega
  have hsq : twistClass (Handles.single (⟨0, hg1⟩ : Fin g)) ^ 2 = 1 := by
    have hs : (sepTwist 0 1 hg1 : MulAut (FreeGroup (Fin g ⊕ Fin g))) ∈ wordTorelli g := by
      rw [← twist_single_zero hg1]
      exact Handles.twist_mem_wordTorelli _
    have h := cls_sq_eq_one_of_mem_closure (g := g) (by omega) hgen ⟨_, hs⟩
      (Subgroup.subset_closure ⟨1, 1, hg1, by simp⟩)
    rwa [twistClass, Torelli.cls_congr _ hs (twist_single_zero hg1)]
  refine Torelli.eq_one_of_forall_quadratic hg htr hsq
    (cls_mem_closure_twistClass α (hker α hα)) fun q hq => ?_
  obtain ⟨β, hβ, hβα⟩ := hsep q hq
  refine ⟨Abelianization.lift β, fun φ => ?_, hβα⟩
  refine Multiplicative.toAdd.injective ?_
  refine Eq.trans ?_ (hβ φ.1 (toKernel (Johnson.conj_mem_wordTorelli φ.2
    (Handles.twist_mem_wordTorelli (Handles.single (⟨0, hg1⟩ : Fin g))))) φ.2 ?_)
  · exact congrArg (fun z => Multiplicative.toAdd (Abelianization.lift β z))
      (Torelli.conj_cls φ.2 (Handles.twist_mem_wordTorelli (Handles.single (⟨0, hg1⟩ : Fin g))))
  · rw [← twist_single_zero hg1]
    rfl

end StableMappingClass.TorelliAbelianisation
