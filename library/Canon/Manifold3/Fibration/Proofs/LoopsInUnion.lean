/-
Null-homotopic loops in a union of two open sets.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration

/-!
# Null-homotopic loops in a union of two open sets

If the loops in two open path-connected sets with path-connected intersection are null-homotopic
in the ambient space, so are the loops in their union.

## Main result

* `Path.homotopic_refl_of_forall_mem_union`
-/

open Set Topology

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- Loops in the union of two open path-connected sets with path-connected intersection are
null-homotopic in the space when those in either set are. -/
theorem homotopic_refl_of_forall_mem_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : IsPathConnected U) (hV0 : IsPathConnected V) (hUV : IsPathConnected (U ∩ V))
    (hUl : ∀ (x : X) (l : Path x x), (∀ t, l t ∈ U) → l.Homotopic (Path.refl x))
    (hVl : ∀ (x : X) (l : Path x x), (∀ t, l t ∈ V) → l.Homotopic (Path.refl x))
    {x : X} (l : Path x x) (hl : ∀ t, l t ∈ U ∪ V) : l.Homotopic (Path.refl x) := by
  obtain ⟨w, hw⟩ := hUV.nonempty
  let i : C(↥(U ∪ V), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let w' : ↥(U ∪ V) := ⟨w, .inl hw.1⟩
  have hi : ∀ {A : Set X}, A ⊆ U ∪ V → IsPathConnected A →
      IsPathConnected ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' A) := fun hA h => by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hA]
    exact h
  have htop := FundamentalGroup.eq_top_of_isOpen_union (X := ↥(U ∪ V))
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => y.2) (hi subset_union_left hU0) (hi subset_union_right hV0)
    (hi (inter_subset_left.trans subset_union_left) hUV) (w := w') hw
    (FundamentalGroup.map i w').ker
    (fun q hq => Path.Homotopic.Quotient.eq.2 (hUl w (q.map i.continuous) hq))
    (fun q hq => Path.Homotopic.Quotient.eq.2 (hVl w (q.map i.continuous) hq))
  have hx : x ∈ U ∪ V := by simpa using hl 0
  let l' : Path (⟨x, hx⟩ : ↥(U ∪ V)) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨l t, hl t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  obtain ⟨γ⟩ : Nonempty (Path w' ⟨x, hx⟩) :=
    (((hi subset_union_left hU0).union (hi subset_union_right hV0) ⟨w', hw⟩).joinedIn w'
      (show w' ∈ _ from .inl hw.1) ⟨x, hx⟩ hx).elim fun p _ => ⟨p⟩
  have h1 : ((γ.trans (l'.trans γ.symm)).map i.continuous).Homotopic (Path.refl w) :=
    Path.Homotopic.Quotient.eq.1 ((htop.symm ▸ Subgroup.mem_top
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans (l'.trans γ.symm)))) :
      _ ∈ (FundamentalGroup.map i w').ker))
  rw [Path.map_trans, Path.map_trans,
    show (γ.symm.map i.continuous) = (γ.map i.continuous).symm from rfl] at h1
  have h2 : (l'.map i.continuous) = l := by ext t; rfl
  rw [h2] at h1
  rw [← Path.Homotopic.Quotient.eq] at h1 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1
  set g := Path.Homotopic.Quotient.mk (γ.map i.continuous)
  calc Path.Homotopic.Quotient.mk l
      = g.symm.trans ((g.trans ((Path.Homotopic.Quotient.mk l).trans g.symm)).trans g) := by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = Path.Homotopic.Quotient.mk (Path.refl x) := by
        rw [h1]
        exact (congrArg g.symm.trans (Path.Homotopic.Quotient.refl_trans g)).trans
          (Path.Homotopic.Quotient.symm_trans g)

end Path
