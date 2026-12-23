import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cycles of a map on the sphere are boundaries of faces

A map on a closed surface is given by its half edges, a fixed point free involution `α` that
joins the two halves of each edge and a rotation `σ` round each vertex. The faces are the orbits
of `σ ∘ α`. When Euler's formula for the sphere holds, every cycle of edges modulo two is the
boundary of a set of faces.
-/

namespace Canon.SurfaceMap

open Module Finset

variable {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]

/-- The chains of edges modulo two, as functions of half edges. -/
def edgeChains (α : H → H) : Submodule (ZMod 2) (H → ZMod 2) where
  carrier := {g | ∀ x, g (α x) = g x}
  zero_mem' _ := rfl
  add_mem' hg hg' x := by simp [hg x, hg' x]
  smul_mem' c g hg x := by simp [hg x]

/-- The boundary of a chain: at each vertex the sum over its half edges. -/
def vertexSum (v : H → V) : (H → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun g w := ∑ x with v x = w, g x
  map_add' g g' := by ext w; simp [Finset.sum_add_distrib]
  map_smul' a g := by ext w; simp [Finset.mul_sum]

/-- The boundary of a set of faces: a half edge gets the sum of the faces at its two sides. -/
def faceBoundary (α σ : H → H) :
    (Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2) →ₗ[ZMod 2] (H → ZMod 2) where
  toFun f x := f (Quotient.mk'' x) + f (Quotient.mk'' (σ x))
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp [mul_add]

variable {α σ : H → H} {v : H → V}

theorem finrank_edgeChains (hα : α.Involutive) (hne : ∀ x, α x ≠ x) :
    2 * finrank (ZMod 2) (edgeChains α) = Fintype.card H := by
  classical
  let L : (H → ZMod 2) →ₗ[ZMod 2] H → ZMod 2 :=
    { toFun := fun g x => g x + g (α x)
      map_add' := fun g g' => by ext x; simp; ring
      map_smul' := fun c g => by ext x; simp [mul_add] }
  have hker : LinearMap.ker L = edgeChains α := by
    ext g
    rw [LinearMap.mem_ker]
    exact ⟨fun hg x => (CharTwo.add_eq_zero.1 (congrFun hg x)).symm,
      fun hg => funext fun x => CharTwo.add_eq_zero.2 (hg x).symm⟩
  let num := Fintype.equivFin H
  have hrange : LinearMap.range L = edgeChains α := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩ x
      simp [L, hα x, add_comm]
    · intro hg
      refine ⟨fun x => if num x < num (α x) then g x else 0, funext fun x => ?_⟩
      have h' : num x ≠ num (α x) := fun h => hne x (num.injective h).symm
      rcases lt_or_gt_of_ne h' with h | h
      · simp [L, hα x, h, h.not_gt]
      · simp [L, hα x, h, h.not_gt, hg x]
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, hrange, finrank_fintype_fun_eq_card] at h
  omega

/-- The vertices modulo boundaries have at most one generator for each piece. -/
theorem card_vertices_le (hα : α.Involutive) (hv : v.Surjective) (hvσ : ∀ x, v (σ x) = v x) :
    Fintype.card V ≤ Nat.card (Quotient (generatedSetoid α σ)) +
      finrank (ZMod 2) ((edgeChains α).map (vertexSum v)) := by
  classical
  set W := (edgeChains α).map (vertexSum v)
  let e : V → (V → ZMod 2) ⧸ W := fun w => Submodule.Quotient.mk (Pi.single w 1)
  have hstep : ∀ x, e (v x) = e (v (α x)) := by
    intro x
    let u : H → ZMod 2 := Pi.single x 1 + Pi.single (α x) 1
    have hu : u ∈ edgeChains α := fun y => by
      have h1 : α y = x ↔ y = α x := ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
      simp [u, Pi.single_apply, h1, hα.injective.eq_iff, add_comm]
    refine (Submodule.Quotient.eq W).2 ⟨u, hu, ?_⟩
    ext w
    have key : ∀ z, ∑ x with v x = w, (Pi.single z 1 : H → ZMod 2) x = (Pi.single (v z) 1 :
        V → ZMod 2) w := fun z => by
      simp [Pi.single_apply, eq_comm]
    simp [vertexSum, u, Finset.sum_add_distrib, key, CharTwo.sub_eq_add]
  have hconst : generatedSetoid α σ ≤ Setoid.ker fun x => e (v x) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact hstep x
    · exact (congrArg e (hvσ x)).symm
  let F : (Quotient (generatedSetoid α σ) → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) ⧸ W :=
    Fintype.linearCombination (ZMod 2) (Quotient.lift (fun x => e (v x)) fun _ _ h => hconst h)
  have hsurj : Function.Surjective F := by
    intro z
    induction z using Submodule.Quotient.induction_on with | _ f => ?_
    rw [← LinearMap.mem_range, pi_eq_sum_univ f]
    change W.mkQ (∑ w, f w • fun j => if w = j then (1 : ZMod 2) else 0) ∈ LinearMap.range F
    rw [map_sum]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [map_smul]
    obtain ⟨x, rfl⟩ := hv w
    refine Submodule.smul_mem _ _ ⟨Pi.single (Quotient.mk _ x) 1, ?_⟩
    simp only [F, Fintype.linearCombination_apply_single, one_smul, Quotient.lift_mk, e]
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  have h := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.dualMap F)
    (LinearMap.dualMap_injective_of_surjective hsurj)
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at h
  have h' := W.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card] at h'
  omega

omit [Fintype V] in
/-- The boundary of a set of faces is a cycle. -/
theorem faceBoundary_mem_cycles (hα : α.Involutive) (hσ : σ.Injective) (hvσ : ∀ x, v (σ x) = v x)
    (f : Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2) :
    faceBoundary α σ f ∈ edgeChains α ⊓ LinearMap.ker (vertexSum v) := by
  have hface : ∀ y, (Quotient.mk'' (σ y) : Quotient (generatedSetoid (σ ∘ α) id)) =
      Quotient.mk'' (α y) :=
    fun y => Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inl (show σ (α (α y)) = σ y by rw [hα y]))))
  refine ⟨fun x => ?_, funext fun w => ?_⟩
  · simp [faceBoundary, hface, hα x, add_comm]
  · simp only [vertexSum, faceBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Finset.sum_add_distrib]
    rw [CharTwo.add_eq_zero]
    have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ
    symm
    refine Finset.sum_nbij σ ?_ hσ.injOn ?_ fun x _ => rfl
    · intro x hx
      simpa [hvσ] using hx
    · intro y hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, by simpa [hvσ] using hy, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem numFaces_le :
    Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) ≤ Nat.card (Quotient (generatedSetoid α σ)) +
      finrank (ZMod 2) (LinearMap.range (faceBoundary α σ)) := by
  classical
  have hfp : generatedSetoid (σ ∘ α) id ≤ generatedSetoid α σ := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
    · exact .refl _
  let P : (Quotient (generatedSetoid α σ) → ZMod 2) →ₗ[ZMod 2]
      (Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id hfp)
  have hker : LinearMap.ker (faceBoundary α σ) ≤ LinearMap.range P := by
    intro f hf
    have hturn : ∀ x, f (Quotient.mk'' x) = f (Quotient.mk'' (σ x)) := fun x =>
      CharTwo.add_eq_zero.1 (congrFun hf x)
    have hpiece : generatedSetoid α σ ≤ Setoid.ker fun x => f (Quotient.mk'' x) := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · show f _ = f _
        rw [hturn (α x)]
        exact congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      · exact hturn x
    exact ⟨Quotient.lift (fun x => f (Quotient.mk'' x)) fun _ _ h => hpiece h,
      funext fun q => Quotient.inductionOn' q fun x => rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (faceBoundary α σ)
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
  have h' := (Submodule.finrank_mono hker).trans P.finrank_range_le
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h'
  omega

/-- When Euler's formula for spheres holds, every cycle is the boundary of a set of faces. -/
theorem exists_faceBoundary_eq (hα : α.Involutive) (hne : ∀ x, α x ≠ x) (hσ : σ.Injective)
    (hv : v.Surjective) (hvσ : ∀ x, v (σ x) = v x)
    (hEuler : 2 * Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) + 2 * Fintype.card V =
      Fintype.card H + 4 * Nat.card (Quotient (generatedSetoid α σ)))
    {g : H → ZMod 2} (hg : ∀ x, g (α x) = g x) (hcyc : ∀ w, ∑ x with v x = w, g x = 0) :
    ∃ f : Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2, ∀ x,
      f (Quotient.mk'' x) + f (Quotient.mk'' (σ x)) = g x := by
  classical
  set Z := edgeChains α ⊓ LinearMap.ker (vertexSum v)
  have hle : LinearMap.range (faceBoundary α σ) ≤ Z := by
    rintro _ ⟨f, rfl⟩
    exact faceBoundary_mem_cycles hα hσ hvσ f
  have hdim : finrank (ZMod 2) Z + finrank (ZMod 2) ((edgeChains α).map (vertexSum v)) ≤
      finrank (ZMod 2) (edgeChains α) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      ((vertexSum v).comp (edgeChains α).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
    have he : finrank (ZMod 2) ((LinearMap.ker (vertexSum v)).comap (edgeChains α).subtype) =
        finrank (ZMod 2) Z := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    omega
  have heq : LinearMap.range (faceBoundary α σ) = Z := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h₁ := finrank_edgeChains hα hne
    have h₂ := card_vertices_le hα hv hvσ
    have h₃ := numFaces_le (α := α) (σ := σ)
    omega
  have : g ∈ Z := ⟨hg, funext hcyc⟩
  rw [← heq] at this
  obtain ⟨f, hf⟩ := this
  exact ⟨f, fun x => congrFun hf x⟩

/-- When every cycle is the boundary of a set of faces, Euler's formula for spheres holds. -/
theorem euler_of_forall_exists_potential (hα : α.Involutive) (hne : ∀ x, α x ≠ x)
    (hσ : σ.Injective) (hv : v.Surjective) (hvσ : ∀ x, v (σ x) = v x)
    (hfib : ∀ x y, v x = v y → generatedSetoid α σ x y)
    (h : ∀ g : H → ZMod 2, (∀ x, g (α x) = g x) → (∀ w, ∑ x with v x = w, g x = 0) →
      ∃ F : H → ZMod 2, (∀ x, F (σ x) = F x + g x) ∧ ∀ x, F (α x) = F x + g x) :
    2 * Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) + 2 * Fintype.card V =
      Fintype.card H + 4 * Nat.card (Quotient (generatedSetoid α σ)) := by
  classical
  set Z := edgeChains α ⊓ LinearMap.ker (vertexSum v)
  set W := (edgeChains α).map (vertexSum v)
  have hWdef : finrank (ZMod 2) W =
      finrank (ZMod 2) ((edgeChains α).map (vertexSum v)) := rfl
  have heq : LinearMap.range (faceBoundary α σ) = Z := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact faceBoundary_mem_cycles hα hσ hvσ f
    · intro g hg
      obtain ⟨F, hturn, hedge⟩ := h g hg.1 (congrFun hg.2)
      have hF : generatedSetoid (σ ∘ α) id ≤ Setoid.ker F := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · show F x = F (σ (α x))
          rw [hturn, hedge, hg.1 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rfl
      refine ⟨Quotient.lift F fun _ _ h => hF h, funext fun x => ?_⟩
      show F x + F (σ x) = g x
      rw [hturn, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hfaces : Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) =
      Nat.card (Quotient (generatedSetoid α σ)) + finrank (ZMod 2) Z := by
    have hfp : generatedSetoid (σ ∘ α) id ≤ generatedSetoid α σ := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
      · exact .refl _
    let P : (Quotient (generatedSetoid α σ) → ZMod 2) →ₗ[ZMod 2]
        (Quotient (generatedSetoid (σ ∘ α) id) → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id hfp)
    have hP : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ fun q =>
      Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩
    have hle : LinearMap.range P ≤ LinearMap.ker (faceBoundary α σ) := by
      rintro _ ⟨f, rfl⟩
      refine funext fun x => ?_
      show f (Quotient.mk'' x) + f (Quotient.mk'' (σ x)) = 0
      exact CharTwo.add_eq_zero.2 (congrArg f (Quotient.sound' (.rel _ _ (Or.inr rfl))))
    have h₁ := LinearMap.finrank_range_add_finrank_ker (faceBoundary α σ)
    rw [heq, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁
    have h₂ := (LinearMap.finrank_range_of_inj hP).symm.le.trans (Submodule.finrank_mono hle)
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₂
    have h₃ := numFaces_le (α := α) (σ := σ)
    rw [heq] at h₃
    omega
  have hchains : finrank (ZMod 2) (edgeChains α) = finrank (ZMod 2) Z + finrank (ZMod 2) W := by
    have h := LinearMap.finrank_range_add_finrank_ker ((vertexSum v).comp (edgeChains α).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
    have he : finrank (ZMod 2) ((LinearMap.ker (vertexSum v)).comap (edgeChains α).subtype) =
        finrank (ZMod 2) Z := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    omega
  have hvertices : finrank (ZMod 2) W + Nat.card (Quotient (generatedSetoid α σ)) =
      Fintype.card V := by
    let piece : V → Quotient (generatedSetoid α σ) :=
      fun w => Quotient.mk _ (Function.surjInv hv w)
    have hpiece : ∀ x, piece (v x) = Quotient.mk _ x := fun x =>
      Quotient.sound (hfib _ _ (Function.surjInv_eq hv (v x)))
    have hS : Function.Surjective (vertexSum piece) := by
      intro f
      refine ⟨fun w => if v (piece w).out = w then f (piece w) else 0, funext fun q => ?_⟩
      have hq : piece (v q.out) = q := (hpiece _).trans q.out_eq
      show ∑ w with piece w = q, (if v (piece w).out = w then f (piece w) else 0) = f q
      rw [Finset.sum_eq_single (v q.out)]
      · rw [hq, if_pos rfl]
      · intro w hw hne'
        rw [if_neg]
        rw [(Finset.mem_filter.1 hw).2]
        exact Ne.symm hne'
      · simp [hq]
    have hW : W ≤ LinearMap.ker (vertexSum piece) := by
      rintro _ ⟨g, hg, rfl⟩
      refine funext fun q => ?_
      show ∑ w with piece w = q, ∑ x with v x = w, g x = 0
      rw [Finset.sum_fiberwise_eq_sum_filter]
      refine Finset.sum_involution (fun x _ => α x)
        (fun x _ => by rw [hg x]; exact CharTwo.add_self_eq_zero _) (fun x _ _ => hne x)
        (fun x hx => ?_) fun x _ => hα x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpiece] at hx ⊢
      refine Eq.trans ?_ hx
      exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have h₁ := LinearMap.finrank_range_add_finrank_ker (vertexSum piece)
    rw [LinearMap.range_eq_top.2 hS, finrank_top, finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁
    have h₂ := Submodule.finrank_mono hW
    have h₃ := card_vertices_le hα hv hvσ
    omega
  have := finrank_edgeChains hα hne
  omega

end Canon.SurfaceMap
