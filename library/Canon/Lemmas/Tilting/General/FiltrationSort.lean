/-
Sorting the subquotients of a filtration of a module of type 1 of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.ExtensionSplitting

/-!
# Sorting a filtration

Let `U` be the restricted quantum group of a Cartan datum at a unit of a field `k`, let `W` be
a family of `U`-modules and `A` a set of indices such that the extensions of `W i` by `W j`
split whenever `i ∉ A` and `j ∈ A`.  Then a finite-dimensional module of type 1 with a
filtration with subquotients in `W` has a submodule with a filtration with subquotients `W i`,
`i ∉ A`, whose quotient has a filtration with subquotients `W j`, `j ∈ A`
(`Tilting.HasFiltration.exists_submodule_sorted`): the subquotients with index in `A` can be
moved to the top.
-/

namespace Tilting

open QuantumGroup

universe w

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)]
  [∀ j, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]

/-- One step of the sorting of a filtration.  Let `X → X' → W i` be a short exact sequence with
`X'` finite-dimensional of type 1, and let `X` have a submodule filtered by the `W j`, `j ∉ A`,
with quotient filtered by the `W j`, `j ∈ A`.  If the extensions of `W i` by `W j` split for
`j ∈ A` when `i ∉ A`, then `X'` has such a submodule. -/
theorem exists_submodule_hasFiltration_of_exact (A : ι → Prop) {X : Type*} [AddCommGroup X]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X] {X' : Type w} [AddCommGroup X']
    [Module k X'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X']
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X'] [Module.Finite k X']
    (hX' : RestrictedUq.IsTypeOne (Algebra.lsmul k k X' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X'))
    {i : ι} (hi : ¬A i → ∀ j, A j → ExtensionsSplit.{w} C ζ (W i) (W j))
    (f : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X')
    (g : X' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] W i) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h : ∃ X₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X,
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // ¬A j} => W j.1) X₁ ∧
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // A j} => W j.1) (X ⧸ X₁)) :
    ∃ X₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X',
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // ¬A j} => W j.1) X₁ ∧
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // A j} => W j.1) (X' ⧸ X₁) := by
  obtain ⟨X₁, h₁, h₂⟩ := h
  -- the extension of `W i` by `X / X₁`
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X' := X₁.map f
  let f' : X ⧸ X₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X' ⧸ D :=
    X₁.mapQ D f (Submodule.le_comap_map f X₁)
  let g' : X' ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] W i :=
    D.liftQ g (by
      rintro _ ⟨c, -, rfl⟩
      exact LinearMap.mem_ker.2 (hfg.apply_apply_eq_zero c))
  have hf' : Function.Injective f' := by
    refine (injective_iff_map_eq_zero f').2 fun y hy => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective X₁ y
    obtain ⟨c', hc', hcc⟩ : f c ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hy
    rw [hf hcc] at hc'
    exact (Submodule.Quotient.mk_eq_zero X₁).2 hc'
  have hg' : Function.Surjective g' := fun q => by
    obtain ⟨b, rfl⟩ := hg q
    exact ⟨D.mkQ b, rfl⟩
  have hfg' : Function.Exact f' g' := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro hb
      have h1 : g b = 0 := hb
      obtain ⟨c, rfl⟩ := (hfg b).1 h1
      exact ⟨X₁.mkQ c, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective X₁ y
      rw [← hy]
      change g (f c) = 0
      exact hfg.apply_apply_eq_zero c
  by_cases hA : A i
  · -- a new subquotient with index in `A` stays on top
    refine ⟨D, h₁.of_linearEquiv (X₁.equivMapOfInjective f hf), ?_⟩
    exact HasFiltration.of_exact f' g' hf' hg' hfg' h₂
      (hasFiltration_apply (fun j : {j // A j} => W j.1) ⟨i, hA⟩)
  · -- a new subquotient with index outside `A` is moved below the quotient
    have hfin : Module.Finite k (X' ⧸ D) :=
      Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
    have hE : RestrictedUq.IsTypeOne (Algebra.lsmul k k (X' ⧸ D) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (X' ⧸ D)) :=
      RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
        (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hX'
    obtain ⟨s, hs⟩ := (ExtensionsSplit.of_hasFiltration_right
      (W := fun j : {j // A j} => W j.1) h₂ fun j => hi hA j.1 j.2) (X' ⧸ D) hE f' g' hf' hg' hfg'
    have hs' : ∀ c, g' (s c) = c := fun c => LinearMap.congr_fun hs c
    let Y : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X' :=
      (LinearMap.range s).comap D.mkQ
    have hY : ∀ b : X', b ∈ Y ↔ ∃ c, s c = D.mkQ b := fun b => Iff.rfl
    have hY0 : ∀ b ∈ Y, g b = 0 → b ∈ D := fun b hb h0 => by
      obtain ⟨c, hc⟩ := (hY b).1 hb
      have h1 : c = 0 := by
        rw [← hs' c, hc]
        exact h0
      rw [h1, map_zero] at hc
      exact (Submodule.Quotient.mk_eq_zero D).1 hc.symm
    refine ⟨Y, ?_, ?_⟩
    · -- `Y` is an extension of `W i` by `X₁`
      let f₁ : X₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Y :=
        (f ∘ₗ X₁.subtype).codRestrict Y (fun c => (hY _).2 ⟨0, by
          rw [map_zero]
          exact ((Submodule.Quotient.mk_eq_zero D).2 ⟨c, c.2, rfl⟩).symm⟩)
      let g₁ : Y →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] W i := g ∘ₗ Y.subtype
      refine HasFiltration.of_exact f₁ g₁
        (fun c c' hcc => Subtype.ext (hf (congrArg Subtype.val hcc)))
        (fun c => ?_) (fun b => ?_) h₁ (hasFiltration_apply (fun j : {j // ¬A j} => W j.1) ⟨i, hA⟩)
      · obtain ⟨b, hb⟩ := Submodule.mkQ_surjective D (s c)
        refine ⟨⟨b, (hY b).2 ⟨c, hb.symm⟩⟩, ?_⟩
        change g' (D.mkQ b) = c
        rw [hb, hs']
      · constructor
        · intro hb
          obtain ⟨c, hc, hcb⟩ := hY0 b.1 b.2 hb
          exact ⟨⟨c, hc⟩, Subtype.ext hcb⟩
        · rintro ⟨c, rfl⟩
          exact hfg.apply_apply_eq_zero c.1
    · -- the quotient by `Y` is the quotient `X / X₁`
      let φ : X ⧸ X₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X' ⧸ Y :=
        X₁.mapQ Y f (fun c hc => (hY _).2 ⟨0, by
          rw [map_zero]
          exact ((Submodule.Quotient.mk_eq_zero D).2 ⟨c, hc, rfl⟩).symm⟩)
      have hφ : Function.Bijective φ := by
        constructor
        · refine (injective_iff_map_eq_zero φ).2 fun y hy => ?_
          obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective X₁ y
          have h1 : f c ∈ Y := (Submodule.Quotient.mk_eq_zero Y).1 hy
          obtain ⟨c', hc', hcc⟩ := hY0 (f c) h1 (hfg.apply_apply_eq_zero c)
          rw [hf hcc] at hc'
          exact (Submodule.Quotient.mk_eq_zero X₁).2 hc'
        · intro y
          obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective Y y
          obtain ⟨b', hb'⟩ := Submodule.mkQ_surjective D (s (g b))
          have h1 : g (b - b') = 0 := by
            have h2 : g b' = g b := by
              change g' (D.mkQ b') = g b
              rw [hb', hs']
            rw [map_sub, h2, sub_self]
          obtain ⟨c, hc⟩ := (hfg _).1 h1
          refine ⟨X₁.mkQ c, ?_⟩
          change Y.mkQ (f c) = Y.mkQ b
          rw [hc, map_sub, sub_eq_self]
          exact (Submodule.Quotient.mk_eq_zero Y).2 ((hY b').2 ⟨g b, hb'.symm⟩)
      exact h₂.of_linearEquiv (LinearEquiv.ofBijective φ hφ)

variable {V : Type w} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]

/-- **Sorting a filtration.**  Let `A` be a set of indices such that the extensions of `W i` by
`W j` split for `i ∉ A` and `j ∈ A`.  A finite-dimensional module of type 1 with a filtration
with subquotients in the family `W` has a submodule with a filtration with subquotients `W i`,
`i ∉ A`, whose quotient has a filtration with subquotients `W j`, `j ∈ A`. -/
theorem HasFiltration.exists_submodule_sorted (A : ι → Prop)
    (hA : ∀ i j, ¬A i → A j → ExtensionsSplit.{w} C ζ (W i) (W j))
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (h : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W V) :
    ∃ V₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V,
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // ¬A j} => W j.1) V₁ ∧
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun j : {j // A j} => W j.1) (V ⧸ V₁) := by
  have H := h.submodule_induction
    (P := fun N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V =>
      ∃ N₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) N,
        HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (fun j : {j // ¬A j} => W j.1) N₁ ∧
        HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (fun j : {j // A j} => W j.1) (N ⧸ N₁))
    ⟨⊥, hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩
    (fun N N' hle i g hg hfg hN => by
      have hfin : Module.Finite k N' := finite_submodule N'
      have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
        RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
          (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hV
      exact exists_submodule_hasFiltration_of_exact A hN' (fun hi j hj => hA i j hi hj)
        (Submodule.inclusion hle) g (Submodule.inclusion_injective hle) hg hfg hN)
  obtain ⟨N₁, h₁, h₂⟩ := H
  refine ⟨N₁.map (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V).subtype,
    h₁.of_linearEquiv (N₁.equivMapOfInjective _ (Submodule.injective_subtype _)), ?_⟩
  exact h₂.of_linearEquiv (Submodule.Quotient.equiv N₁ _ Submodule.topEquiv rfl)

end Tilting
