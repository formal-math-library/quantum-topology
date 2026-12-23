/-
Gluing on a surface with two boundary circles is adding handles at the back.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Gluing.Marking
import Canon.Lemmas.StableMappingClass.Tower.StandardChain

/-!
# Gluing on is adding handles

In markings adapted to the gluing the induced homomorphism of mapping class groups, read as
automorphisms of free groups, is the extension of automorphisms along the first handles.

## Main results

* `StableMappingClass.exists_markedAction_extension`: the compatibility.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) X}
  {e : S → X} {g k : ℕ}

/-- The first handles sit in `g + k` as in the extension along them. -/
theorem incl_castLE_eq_firstHandles (g k : ℕ) :
    Handles.incl (Fin.castLEOrderEmb (Nat.le_add_right g k)) = firstHandles g k :=
  FreeGroup.ext_hom _ _ fun y => by
    rw [Tower.incl_castLE_of]
    rcases y with i | i <;> simp [firstHandles] <;> rfl

/-- An automorphism that acts as `α` on the first `g` handles and fixes the last `k` is the
extension of `α` along the first handles. -/
theorem eq_ext_castLE {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    {β : MulAut (FreeGroup (Fin (g + k) ⊕ Fin (g + k)))}
    (hfirst : ∀ a, β (firstHandles g k a) = firstHandles g k (α a))
    (hlast : ∀ u, β (lastHandles g k u) = lastHandles g k u) :
    β = Handles.ext (Fin.castLEOrderEmb (Nat.le_add_right g k)) α := by
  refine Handles.eq_ext _ (fun y => ?_) fun x hx => ?_
  · rw [← Handles.incl_of, incl_castLE_eq_firstHandles, hfirst]
  · rcases x with i | i <;> revert hx <;> refine Fin.addCases (fun i hx => ?_) (fun i _ => ?_) i
    · exact absurd ⟨i, rfl⟩ hx
    · simpa [lastHandles] using hlast (FreeGroup.of (Sum.inl i))
    · exact absurd ⟨i, rfl⟩ hx
    · simpa [lastHandles] using hlast (FreeGroup.of (Sum.inr i))

/-- **Gluing on is adding handles.**  For parametrised boundary circles of `S` and `X`
there are markings sending them to the relators, up to inversion for `S`, in which the induced
homomorphism is the extension along the first handles. -/
theorem exists_markedAction_extension (hS : IsOfType S g 1 0) (hX : IsOfType X (g + k) 1 0)
    (he : IsGluingOn o o' e k 2) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) (c' : C(Circle, X)) (hci' : Injective c')
    (hc' : range c' = (𝓡∂ 2).boundary X) :
    ∃ (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
      (μ' : FundamentalGroup X (c' 1) ≃* FreeGroup (Fin (g + k) ⊕ Fin (g + k))) (ε : ℤˣ),
      μ (circleClass c) = surfaceRelator g ^ (ε : ℤ) ∧
      μ' (circleClass c') = surfaceRelator (g + k) ∧
      ∀ φ, IsExtensionHom o o' e φ → ∀ x,
        markedAction (hc'.subset (mem_range_self 1)) μ' (φ x) =
          Handles.ext (Fin.castLEOrderEmb (Nat.le_add_right g k))
            (markedAction (hc.subset (mem_range_self 1)) μ x) := by
  obtain ⟨μ, μ', ε, h₁, h₂, hact⟩ := exists_adaptedMarkings hS hX he c hci hc c' hci' hc'
  refine ⟨μ, μ', ε, h₁, h₂, fun φ hφ x => ?_⟩
  obtain ⟨f, f', hf, hf', -, hcomm, hoff⟩ := (hφ.2.2.2 x (φ x)).1 rfl
  obtain ⟨ha, hb⟩ := hact ((f : S ≃ₜ S) : C(S, S)) ((f' : X ≃ₜ X) : C(X, X))
    (f.2.1.2 _ (hc.subset (mem_range_self 1))) (f'.2.1.2 _ (hc'.subset (mem_range_self 1)))
    hcomm hoff
  rw [← hf', ← hf]
  refine eq_ext_castLE (fun a => ?_) fun u => ?_
  · obtain ⟨p, rfl⟩ := μ.surjective a
    rw [markedAction_mk_apply, ← ha p, ← μ'.apply_symm_apply (firstHandles g k (μ p)),
      markedAction_mk_apply, μ'.apply_symm_apply]
  · rw [← μ'.apply_symm_apply (lastHandles g k u), markedAction_mk_apply, hb u,
      μ'.apply_symm_apply]

end StableMappingClass
