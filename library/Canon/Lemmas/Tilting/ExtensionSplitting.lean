/-
Splitting of extensions of modules of type 1 of the restricted quantum group: the two-out-of-
three property in each variable, and induction along filtrations.
-/
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.Tilting.FiltrationChain
import Mathlib.Algebra.Exact.Basic

/-!
# Splitting of extensions of modules of type 1

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field `k`.  For
`U`-modules `Q` and `S`, `Tilting.ExtensionsSplit C ζ Q S` says that every short exact sequence
`0 → S → B → Q → 0` of `U`-modules whose middle term is finite-dimensional of type 1 splits:
the first extension group of `Q` by `S` vanishes, in the category of finite-dimensional modules
of type 1.

* `Tilting.ExtensionsSplit.of_submodule_left`, `Tilting.ExtensionsSplit.of_submodule_right`: if
  the extensions by a submodule and by the quotient split, so do the extensions by the module,
  in each variable.  These are the consequences of the two long exact sequences that the
  argument uses, proved directly on extensions.
* `Tilting.ExtensionsSplit.of_hasFiltration_left`,
  `Tilting.ExtensionsSplit.of_hasFiltration_right`: induction along a filtration, in each
  variable.
-/

namespace Tilting

open QuantumGroup

universe w

section Splitting

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- Every extension of `Q` by `S` among the finite-dimensional modules of type 1 splits: for
every short exact sequence `0 → S → B → Q → 0` of modules over the restricted quantum group in
which `B` is finite-dimensional of type 1, the surjection `B → Q` has a section. -/
def ExtensionsSplit (Q S : Type*) [AddCommGroup Q]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S] : Prop :=
  ∀ (B : Type w) [AddCommGroup B] [Module k B]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B],
    RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) →
    ∀ (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
      (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q),
      Function.Injective i → Function.Surjective p → Function.Exact i p →
      ∃ s : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, p ∘ₗ s = LinearMap.id

variable {C ζ}
variable {Q Q' S S' : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup Q']
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q'] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [AddCommGroup S']
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S']

/-- Splitting of all extensions passes to an isomorphic quotient term. -/
theorem ExtensionsSplit.of_linearEquiv_left
    (e : Q ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q')
    (h : ExtensionsSplit.{w} C ζ Q S) : ExtensionsSplit.{w} C ζ Q' S := by
  intro B _ _ _ _ _ hB i p hi hp hip
  obtain ⟨s, hs⟩ := h B hB i (e.symm.toLinearMap ∘ₗ p) hi (e.symm.surjective.comp hp)
    (fun b => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
      exact hip b)
  refine ⟨s ∘ₗ e.symm.toLinearMap, LinearMap.ext fun q => e.symm.injective ?_⟩
  exact LinearMap.congr_fun hs (e.symm q)

/-- Splitting of all extensions passes to an isomorphic sub term. -/
theorem ExtensionsSplit.of_linearEquiv_right
    (e : S ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S')
    (h : ExtensionsSplit.{w} C ζ Q S) : ExtensionsSplit.{w} C ζ Q S' := by
  intro B _ _ _ _ _ hB i p hi hp hip
  refine h B hB (i ∘ₗ e.toLinearMap) p (hi.comp e.injective) hp (fun b => ?_)
  rw [hip b]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨e.symm c, by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨e c, rfl⟩

/-- Every extension of the zero module splits. -/
theorem extensionsSplit_of_subsingleton_left [Subsingleton Q] : ExtensionsSplit.{w} C ζ Q S :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Every extension by the zero module splits. -/
theorem extensionsSplit_of_subsingleton_right [Subsingleton S] :
    ExtensionsSplit.{w} C ζ Q S := by
  intro B _ _ _ _ _ _ i p _ hp hip
  have hinj : Function.Injective p := by
    refine (injective_iff_map_eq_zero p).2 fun b hb => ?_
    obtain ⟨c, rfl⟩ := (hip b).1 hb
    rw [Subsingleton.elim c 0, map_zero]
  refine ⟨(LinearEquiv.ofBijective p ⟨hinj, hp⟩).symm.toLinearMap, LinearMap.ext fun q => ?_⟩
  exact (LinearEquiv.ofBijective p ⟨hinj, hp⟩).apply_symm_apply q

/-- If the extensions of a submodule `N` of `Q` by `S` split, and those of the quotient `Q / N`
by `S` split, then the extensions of `Q` by `S` split. -/
theorem ExtensionsSplit.of_submodule_left
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) Q)
    (h₁ : ExtensionsSplit.{w} C ζ N S) (h₂ : ExtensionsSplit.{w} C ζ (Q ⧸ N) S) :
    ExtensionsSplit.{w} C ζ Q S := by
  intro B _ _ _ _ _ hB i p hi hp hip
  -- the extension of `N` by `S` inside `B`
  let B₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) B := N.comap p
  have hfin₁ : Module.Finite k B₁ := finite_submodule B₁
  have hB₁ : RestrictedUq.IsTypeOne (Algebra.lsmul k k B₁ :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B₁) :=
    RestrictedUq.IsTypeOne.of_injective (f := B₁.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) B₁.injective_subtype hB
  let i₁ : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B₁ :=
    i.codRestrict B₁ (fun c => by
      change p (i c) ∈ N
      rw [hip.apply_apply_eq_zero]
      exact N.zero_mem)
  let p₁ : B₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] N := p.restrict (fun b hb => hb)
  have hi₁ : Function.Injective i₁ := fun c c' h => hi (congrArg Subtype.val h)
  have hp₁ : Function.Surjective p₁ := by
    rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := hp a
    exact ⟨⟨b, ha⟩, rfl⟩
  have hip₁ : Function.Exact i₁ p₁ := by
    intro b
    constructor
    · intro hb
      have h0 : p b.1 = 0 := congrArg Subtype.val hb
      obtain ⟨c, hc⟩ := (hip b.1).1 h0
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩
      exact Subtype.ext (hip.apply_apply_eq_zero c)
  obtain ⟨s₁, hs₁⟩ := h₁ B₁ hB₁ i₁ p₁ hi₁ hp₁ hip₁
  -- the image of the section of `N`, and the extension of `Q / N` by `S` in the quotient by it
  let t₁ : N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B := B₁.subtype ∘ₗ s₁
  have ht₁ : ∀ a : N, p (t₁ a) = a := fun a =>
    congrArg Subtype.val (LinearMap.congr_fun hs₁ a)
  let S₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) B := LinearMap.range t₁
  have hfin₂ : Module.Finite k (B ⧸ S₁) :=
    Module.Finite.of_surjective (S₁.mkQ.restrictScalars k) (Submodule.mkQ_surjective S₁)
  have hB₂ : RestrictedUq.IsTypeOne (Algebra.lsmul k k (B ⧸ S₁) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (B ⧸ S₁)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := S₁.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective S₁) hB
  let i₂ : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B ⧸ S₁ := S₁.mkQ ∘ₗ i
  let p₂ : B ⧸ S₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q ⧸ N :=
    S₁.mapQ N p (by
      rintro _ ⟨a, rfl⟩
      change p (t₁ a) ∈ N
      rw [ht₁]
      exact a.2)
  have hi₂ : Function.Injective i₂ := by
    refine (injective_iff_map_eq_zero i₂).2 fun c hc => ?_
    obtain ⟨a, ha⟩ : i c ∈ S₁ := (Submodule.Quotient.mk_eq_zero S₁).1 hc
    have h2 : (a : Q) = 0 := by rw [← ht₁ a, ha, hip.apply_apply_eq_zero]
    have h3 : a = 0 := Subtype.ext h2
    rw [h3, map_zero] at ha
    exact hi (by rw [← ha, map_zero])
  have hp₂ : Function.Surjective p₂ := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N y
    obtain ⟨b, rfl⟩ := hp a
    exact ⟨S₁.mkQ b, rfl⟩
  have hip₂ : Function.Exact i₂ p₂ := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective S₁ y
    constructor
    · intro hb
      have hbN : p b ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hb
      have h1 : p (b - t₁ ⟨p b, hbN⟩) = 0 := by rw [map_sub, ht₁, sub_self]
      obtain ⟨c, hc⟩ := (hip _).1 h1
      refine ⟨c, ?_⟩
      change S₁.mkQ (i c) = S₁.mkQ b
      rw [hc, map_sub, sub_eq_self]
      exact (Submodule.Quotient.mk_eq_zero S₁).2 ⟨_, rfl⟩
    · rintro ⟨c, hc⟩
      rw [← hc]
      change N.mkQ (p (i c)) = 0
      rw [hip.apply_apply_eq_zero, map_zero]
  obtain ⟨s₂, hs₂⟩ := h₂ (B ⧸ S₁) hB₂ i₂ p₂ hi₂ hp₂ hip₂
  -- a retraction of `S → B / S₁` gives a retraction of `S → B`
  have hr : ∃ r₂ : B ⧸ S₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r₂ ∘ₗ i₂ = LinearMap.id :=
    ((hip₂.split_tfae hi₂ hp₂).out 0 1 rfl rfl).1 ⟨s₂, hs₂⟩
  obtain ⟨r₂, hr₂⟩ := hr
  have hr' : ∃ r : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r ∘ₗ i = LinearMap.id :=
    ⟨r₂ ∘ₗ S₁.mkQ, by
      rw [LinearMap.comp_assoc]
      exact hr₂⟩
  exact ((hip.split_tfae hi hp).out 1 0 rfl rfl).1 hr'

/-- If the extensions of `Q` by a submodule `N` of `S` split, and those of `Q` by the quotient
`S / N` split, then the extensions of `Q` by `S` split. -/
theorem ExtensionsSplit.of_submodule_right
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) S)
    (h₁ : ExtensionsSplit.{w} C ζ Q N) (h₂ : ExtensionsSplit.{w} C ζ Q (S ⧸ N)) :
    ExtensionsSplit.{w} C ζ Q S := by
  intro B _ _ _ _ _ hB i p hi hp hip
  -- the extension of `Q` by `S / N` on the quotient of `B` by the image of `N`
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) B := N.map i
  have hfin₂ : Module.Finite k (B ⧸ D) :=
    Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
  have hB₂ : RestrictedUq.IsTypeOne (Algebra.lsmul k k (B ⧸ D) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (B ⧸ D)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hB
  let i₂ : S ⧸ N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B ⧸ D :=
    N.mapQ D i (Submodule.le_comap_map i N)
  let p₂ : B ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q :=
    D.liftQ p (by
      rintro _ ⟨c, -, rfl⟩
      exact LinearMap.mem_ker.2 (hip.apply_apply_eq_zero c))
  have hi₂ : Function.Injective i₂ := by
    refine (injective_iff_map_eq_zero i₂).2 fun y hy => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective N y
    obtain ⟨c', hc', hcc⟩ : i c ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hy
    rw [hi hcc] at hc'
    exact (Submodule.Quotient.mk_eq_zero N).2 hc'
  have hp₂ : Function.Surjective p₂ := fun q => by
    obtain ⟨b, rfl⟩ := hp q
    exact ⟨D.mkQ b, rfl⟩
  have hip₂ : Function.Exact i₂ p₂ := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro hb
      have h1 : p b = 0 := hb
      obtain ⟨c, rfl⟩ := (hip b).1 h1
      exact ⟨N.mkQ c, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective N y
      rw [← hy]
      change p (i c) = 0
      exact hip.apply_apply_eq_zero c
  obtain ⟨s₂, hs₂⟩ := h₂ (B ⧸ D) hB₂ i₂ p₂ hi₂ hp₂ hip₂
  have hs₂' : ∀ q, p₂ (s₂ q) = q := fun q => LinearMap.congr_fun hs₂ q
  -- the extension of `Q` by `N` inside `B`: the preimage of the image of the section
  let B₁ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) B :=
    (LinearMap.range s₂).comap D.mkQ
  have hfin₁ : Module.Finite k B₁ := finite_submodule B₁
  have hB₁ : RestrictedUq.IsTypeOne (Algebra.lsmul k k B₁ :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B₁) :=
    RestrictedUq.IsTypeOne.of_injective (f := B₁.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) B₁.injective_subtype hB
  let i₁ : N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B₁ :=
    (i ∘ₗ N.subtype).codRestrict B₁ (fun c => by
      change D.mkQ (i c) ∈ LinearMap.range s₂
      have h0 : D.mkQ (i c) = 0 := (Submodule.Quotient.mk_eq_zero D).2 ⟨c, c.2, rfl⟩
      rw [h0]
      exact Submodule.zero_mem _)
  let p₁ : B₁ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q := p ∘ₗ B₁.subtype
  have hi₁ : Function.Injective i₁ := fun c c' h =>
    Subtype.ext (hi (congrArg Subtype.val h))
  have hp₁ : Function.Surjective p₁ := by
    intro q
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective D (s₂ q)
    refine ⟨⟨b, ⟨q, hb.symm⟩⟩, ?_⟩
    have h1 : p₂ (D.mkQ b) = p b := rfl
    change p b = q
    rw [← h1, hb, hs₂']
  have hip₁ : Function.Exact i₁ p₁ := by
    intro b
    constructor
    · intro hb
      have h0 : p b.1 = 0 := hb
      obtain ⟨q, hq⟩ := b.2
      have hq0 : q = 0 := by
        have h1 := hs₂' q
        rw [hq] at h1
        exact h1.symm.trans h0
      rw [hq0, map_zero] at hq
      obtain ⟨c, hc, hcb⟩ : b.1 ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hq.symm
      exact ⟨⟨c, hc⟩, Subtype.ext hcb⟩
    · rintro ⟨c, rfl⟩
      exact hip.apply_apply_eq_zero c.1
  obtain ⟨s₁, hs₁⟩ := h₁ B₁ hB₁ i₁ p₁ hi₁ hp₁ hip₁
  exact ⟨B₁.subtype ∘ₗ s₁, by
    rw [← LinearMap.comp_assoc]
    exact hs₁⟩

variable {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)]
  [∀ j, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]

/-- Induction along a filtration of the quotient term: if the extensions of every `W j` by `S`
split, then so do the extensions by `S` of every module with a filtration with subquotients in
the family `W`. -/
theorem ExtensionsSplit.of_hasFiltration_left
    (hQ : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W Q)
    (h : ∀ j, ExtensionsSplit.{w} C ζ (W j) S) : ExtensionsSplit.{w} C ζ Q S := by
  have H := hQ.submodule_induction
    (P := fun N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) Q =>
      ExtensionsSplit.{w} C ζ N S)
    extensionsSplit_of_subsingleton_left
    (fun N N' hle j g hg hfg hN => by
      refine ExtensionsSplit.of_submodule_left (LinearMap.ker g) ?_ ?_
      · exact hN.of_linearEquiv_left
          ((LinearEquiv.ofInjective _ (Submodule.inclusion_injective hle)).trans
            (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 hfg).symm))
      · exact (h j).of_linearEquiv_left (g.quotKerEquivOfSurjective hg).symm)
  exact H.of_linearEquiv_left Submodule.topEquiv

/-- Induction along a filtration of the sub term: if the extensions of `Q` by every `W j`
split, then so do the extensions of `Q` by every module with a filtration with subquotients in
the family `W`. -/
theorem ExtensionsSplit.of_hasFiltration_right
    (hS : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W S)
    (h : ∀ j, ExtensionsSplit.{w} C ζ Q (W j)) : ExtensionsSplit.{w} C ζ Q S := by
  have H := hS.submodule_induction
    (P := fun N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) S =>
      ExtensionsSplit.{w} C ζ Q N)
    extensionsSplit_of_subsingleton_right
    (fun N N' hle j g hg hfg hN => by
      refine ExtensionsSplit.of_submodule_right (LinearMap.ker g) ?_ ?_
      · exact hN.of_linearEquiv_right
          ((LinearEquiv.ofInjective _ (Submodule.inclusion_injective hle)).trans
            (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 hfg).symm))
      · exact (h j).of_linearEquiv_right (g.quotKerEquivOfSurjective hg).symm)
  exact H.of_linearEquiv_right Submodule.topEquiv

end Splitting

end Tilting
