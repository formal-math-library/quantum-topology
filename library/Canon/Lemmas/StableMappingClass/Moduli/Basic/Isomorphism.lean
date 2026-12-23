/-
Isomorphisms and automorphisms of stable nodal curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford

/-!
# Isomorphisms of stable nodal curves

An isomorphism is a biholomorphism of normalisations that carries the unordered node pairs onto
those of the other curve and respects the marks; two curves have the same class exactly when one
exists.  The automorphisms form a group of permutations of the normalisation, of the order that
`StableNodalCurve.automorphismCount` gives for curves without nodes.

## Main definitions

* `IsNodalIso`, `Isomorphic`, `automorphisms`.

## Main results

* `mk_eq_mk_iff`, `automorphismCount_eq_card`.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

section Biholomorph

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]

variable (X) in
/-- The identity as a biholomorphism. -/
def biholRefl : RiemannSurface.Biholomorph X X where
  toEquiv := Equiv.refl X
  mdifferentiable_toFun := mdifferentiable_id
  mdifferentiable_invFun := mdifferentiable_id

/-- The inverse biholomorphism. -/
def biholSymm (e : RiemannSurface.Biholomorph X Y) : RiemannSurface.Biholomorph Y X where
  toEquiv := e.toEquiv.symm
  mdifferentiable_toFun := e.mdifferentiable_invFun
  mdifferentiable_invFun := e.mdifferentiable_toFun

/-- The composite biholomorphism, `e` first. -/
def biholTrans (e : RiemannSurface.Biholomorph X Y) (e' : RiemannSurface.Biholomorph Y Z) :
    RiemannSurface.Biholomorph X Z where
  toEquiv := e.toEquiv.trans e'.toEquiv
  mdifferentiable_toFun := e'.mdifferentiable_toFun.comp e.mdifferentiable_toFun
  mdifferentiable_invFun := e.mdifferentiable_invFun.comp e'.mdifferentiable_invFun

/-- A biholomorphism is determined by its bijection. -/
theorem biholomorph_toEquiv_injective :
    Injective (RiemannSurface.Biholomorph.toEquiv : RiemannSurface.Biholomorph X Y → X ≃ Y) := by
  rintro ⟨e, _, _⟩ ⟨e', _, _⟩ rfl
  rfl

/-- A biholomorphism as a homeomorphism. -/
def biholHomeomorph (e : RiemannSurface.Biholomorph X Y) : X ≃ₜ Y where
  toEquiv := e.toEquiv
  continuous_toFun := e.mdifferentiable_toFun.continuous
  continuous_invFun := e.mdifferentiable_invFun.continuous

end Biholomorph

variable {g n : ℕ} {C D E : StableNodalCurve g n}

/-- A biholomorphism of normalisations is an isomorphism of curves. -/
def IsNodalIso (C D : StableNodalCurve g n)
    (e : RiemannSurface.Biholomorph C.carrier D.carrier) : Prop :=
  Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs ∧ ∀ i, D.mark i = e.toEquiv (C.mark i)

/-- There is an isomorphism of curves. -/
def Isomorphic (C D : StableNodalCurve g n) : Prop :=
  ∃ e, IsNodalIso C D e

/-- Different nodes have different pairs of branches. -/
theorem nodePair_injective (C : StableNodalCurve g n) :
    Injective fun k => s((C.node k).1, (C.node k).2) := by
  intro k l h
  rcases Sym2.eq_iff.1 h with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, false)) h₁)
  · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, true)) h₁)

/-- An isomorphism matches the nodes. -/
theorem IsNodalIso.exists_equiv {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (h : IsNodalIso C D e) : ∃ σ : Fin C.nodes ≃ Fin D.nodes, ∀ k,
      D.node (σ k) = (e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∨
        D.node (σ k) = (e.toEquiv (C.node k).2, e.toEquiv (C.node k).1) := by
  have hex : ∀ k, ∃ l, s((D.node l).1, (D.node l).2) =
      s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) := fun k => by
    have := h.1.le ⟨_, ⟨k, rfl⟩, rfl⟩
    rwa [Sym2.map_mk] at this
  choose σ hσ using hex
  have hinj : Injective σ := fun k l hkl => nodePair_injective C
    (Sym2.map.injective e.toEquiv.injective (by
      simp only [Sym2.map_mk, ← hσ, hkl]))
  have hsurj : Surjective σ := fun l => by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h.1.ge ⟨l, rfl⟩
    exact ⟨k, nodePair_injective D ((hσ k).trans (by simpa using hk))⟩
  refine ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, fun k => ?_⟩
  rcases Sym2.eq_iff.1 (hσ k) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [Or.inl (Prod.ext h₁ h₂), Or.inr (Prod.ext h₁ h₂)]

/-- A matching of nodes makes a biholomorphism an isomorphism. -/
theorem isNodalIso_of_equiv {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (σ : Fin C.nodes ≃ Fin D.nodes)
    (hσ : ∀ k, D.node (σ k) = (e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∨
      D.node (σ k) = (e.toEquiv (C.node k).2, e.toEquiv (C.node k).1))
    (hm : ∀ i, D.mark i = e.toEquiv (C.mark i)) : IsNodalIso C D e := by
  have key : ∀ k, Sym2.map e.toEquiv s((C.node k).1, (C.node k).2) =
      s((D.node (σ k)).1, (D.node (σ k)).2) := fun k => by
    rcases hσ k with h | h <;> rw [h, Sym2.map_mk]
    exact Sym2.eq_swap
  refine ⟨?_, hm⟩
  rw [StableNodalCurve.nodePairs, StableNodalCurve.nodePairs, ← range_comp]
  exact (congrArg range (funext key)).trans (σ.surjective.range_comp
    fun l => s((D.node l).1, (D.node l).2))

/-- The identity is an automorphism. -/
theorem isNodalIso_refl (C : StableNodalCurve g n) : IsNodalIso C C (biholRefl C.carrier) :=
  ⟨by simp [biholRefl], fun _ => rfl⟩

/-- The inverse of an isomorphism is one. -/
theorem IsNodalIso.symm {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (h : IsNodalIso C D e) : IsNodalIso D C (biholSymm e) := by
  refine ⟨?_, fun i => (e.toEquiv.symm_apply_eq.2 (h.2 i)).symm⟩
  rw [← h.1, ← image_comp]
  simp [biholSymm, Sym2.map_map, comp_def]

/-- A composite of isomorphisms is one. -/
theorem IsNodalIso.trans {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    {e' : RiemannSurface.Biholomorph D.carrier E.carrier}
    (h : IsNodalIso C D e) (h' : IsNodalIso D E e') : IsNodalIso C E (biholTrans e e') := by
  refine ⟨?_, fun i => by rw [h'.2 i, h.2 i]; rfl⟩
  rw [← h'.1, ← h.1, ← image_comp]
  simp [biholTrans, Sym2.map_map, comp_def]

/-- Being isomorphic is an equivalence relation. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic (g := g) (n := n)) where
  refl C := ⟨_, isNodalIso_refl C⟩
  symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩

/-- **Two curves have the same class exactly when they are isomorphic.** -/
theorem mk_eq_mk_iff :
    StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D ↔ Isomorphic C D := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h =>
      obtain ⟨e, σ, hσ, hm⟩ := h
      exact ⟨e, isNodalIso_of_equiv σ hσ hm⟩
    | refl C => exact isomorphic_equivalence.refl C
    | symm _ _ _ ih => exact isomorphic_equivalence.symm ih
    | trans _ _ _ _ _ ih ih' => exact isomorphic_equivalence.trans ih ih'
  · rintro ⟨e, h⟩
    obtain ⟨σ, hσ⟩ := h.exists_equiv
    exact Quot.sound ⟨e, σ, hσ, h.2⟩

/-- Every class is that of a curve. -/
theorem exists_mk_eq (x : StableNodalCurve.Moduli g n) :
    ∃ C, StableNodalCurve.Moduli.mk C = x :=
  Quot.exists_rep x

/-- The automorphisms, as permutations of the normalisation. -/
def automorphisms (C : StableNodalCurve g n) : Subgroup (Equiv.Perm C.carrier) where
  carrier := {σ | ∃ e, IsNodalIso C C e ∧ e.toEquiv = σ}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    exact ⟨_, he'.trans he, rfl⟩
  one_mem' := ⟨_, isNodalIso_refl C, rfl⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨_, he.symm, rfl⟩

/-- Membership in the automorphism group. -/
theorem mem_automorphisms {σ : Equiv.Perm C.carrier} :
    σ ∈ automorphisms C ↔ ∃ e, IsNodalIso C C e ∧ e.toEquiv = σ :=
  Iff.rfl

/-- An automorphism fixes the marks. -/
theorem apply_mark_of_mem_automorphisms {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    (k : Fin n) : σ (C.mark k) = C.mark k := by
  obtain ⟨e, he, rfl⟩ := hσ
  exact (he.2 k).symm

/-- For a curve without nodes the group has the order `automorphismCount`. -/
theorem automorphismCount_eq_card (hC : C.nodes = 0) :
    C.automorphismCount = Nat.card (automorphisms C) := by
  have : IsEmpty (Fin C.nodes) := by
    rw [hC]
    infer_instance
  have hnil : C.nodePairs = ∅ := range_eq_empty _
  let F : {e : RiemannSurface.Biholomorph C.carrier C.carrier //
      ∀ i, e.toEquiv (C.mark i) = C.mark i} → automorphisms C := fun e =>
    ⟨e.1.toEquiv, e.1, ⟨by rw [hnil, image_empty], fun i => (e.2 i).symm⟩, rfl⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun e e' h => ?_, ?_⟩)
  · exact Subtype.ext (biholomorph_toEquiv_injective (congrArg Subtype.val h))
  · rintro ⟨_, e, he, rfl⟩
    exact ⟨⟨e, fun i => (he.2 i).symm⟩, rfl⟩

end StableMappingClass.Moduli
