/-
π₁-injectivity descends along coverings.
-/
import Canon.Manifold3.Incompressible
import Mathlib.Topology.Homotopy.Lifting

/-!
# π₁-injectivity descends along coverings

A loop of `S` that is null-homotopic in the base of a covering lifts to a loop of the preimage of
`S` that is null-homotopic in the covering space.

## Main results

* `Manifold3.IsPi1Injective.of_isCoveringMap`
-/

open Set Topology unitInterval

namespace Manifold3

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- If the preimage of `S` under a covering is π₁-injective, then so is `S`, provided that `S`
lies in the image of the covering. -/
theorem IsPi1Injective.of_isCoveringMap {f : X → M} (hf : IsCoveringMap f) {S : Set M}
    (hs : S ⊆ range f) (h : IsPi1Injective (f ⁻¹' S)) : IsPi1Injective S := by
  intro x
  rw [injective_iff_map_eq_one]
  intro a ha
  induction a using Quotient.inductionOn with
  | h γ =>
    obtain ⟨x₀, hx₀⟩ := hs x.2
    let γ' : Path (x : M) x := γ.map continuous_subtype_val
    have hγ' : γ'.Homotopic (Path.refl (x : M)) := Path.Homotopic.Quotient.eq.1 ha
    let L := hf.liftPath γ'.toContinuousMap x₀ (γ'.source.trans hx₀.symm)
    have hL : ∀ t, f (L t) = γ' t := congr_fun (hf.liftPath_lifts ..)
    have hL1 : L 1 = x₀ := by
      refine (hf.liftPath_apply_one_eq_of_homotopicRel hγ' x₀ (γ'.source.trans hx₀.symm)
        hx₀.symm).trans ?_
      exact congrArg (fun q : C(I, X) => q 1) (hf.liftPath_const (e := x₀) hx₀.symm)
    have hmem : ∀ t, L t ∈ f ⁻¹' S := fun t => by
      rw [mem_preimage, hL t]
      exact (γ t).2
    let Γ : Path (⟨x₀, by rw [mem_preimage, hx₀]; exact x.2⟩ : ↥(f ⁻¹' S)) ⟨x₀, by
        rw [mem_preimage, hx₀]; exact x.2⟩ :=
      { toFun := fun t => ⟨L t, hmem t⟩
        continuous_toFun := L.continuous.subtype_mk _
        source' := Subtype.ext (hf.liftPath_zero ..)
        target' := Subtype.ext hL1 }
    have hΓ : (Γ.map continuous_subtype_val).Homotopic (Path.refl x₀) := by
      refine (hf.homotopicRel_iff_comp ⟨0, .inl rfl, (Γ.map continuous_subtype_val).source⟩).2 ?_
      have e1 : (⟨f, hf.continuous⟩ : C(X, M)).comp (Γ.map continuous_subtype_val).toContinuousMap
          = γ'.toContinuousMap := ContinuousMap.ext fun t => hL t
      have e2 : (⟨f, hf.continuous⟩ : C(X, M)).comp (Path.refl x₀).toContinuousMap
          = (Path.refl (x : M)).toContinuousMap := ContinuousMap.ext fun _ => hx₀
      rw [e1, e2]
      exact hγ'
    have h3 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(f ⁻¹' S), X))
        _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ)) = 1 :=
      Path.Homotopic.Quotient.eq.2 hΓ
    rw [← map_one (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(f ⁻¹' S), X)) _)] at h3
    have h0 : Γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 (h _ h3)
    let f' : C(↥(f ⁻¹' S), S) := ⟨S.restrictPreimage f, hf.continuous.restrictPreimage⟩
    have h2 := (h0.map f').pathCast (show x = f' ⟨x₀, by rw [mem_preimage, hx₀]; exact x.2⟩ from Subtype.ext hx₀.symm)
      (show x = f' ⟨x₀, by rw [mem_preimage, hx₀]; exact x.2⟩ from Subtype.ext hx₀.symm)
    refine Path.Homotopic.Quotient.eq.2 ?_
    convert h2 using 1
    · ext t
      exact (hL t).symm
    · ext t
      exact hx₀.symm

end Manifold3
