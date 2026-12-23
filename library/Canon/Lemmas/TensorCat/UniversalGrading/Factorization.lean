import Canon.Lemmas.TensorCat.UniversalGrading

/-!
# Factorization of gradings through a grading whose trivial component is the adjoint part

Let `C` be a fusion category over an algebraically closed field. A faithful grading whose
component of degree `1` lies in the adjoint part is universal in every universe.

* `TensorCat.exists_unique_monoidHom_of_degree`: the factorization in terms of the degrees of
  the simple objects;
* `TensorCat.component_one_le_adjointPart_of_factors`: a grading through which the universal one
  factors has its component of degree `1` in the adjoint part;
* `TensorCat.existsUnique_component_le_and_surjective`: every faithful grading factors through
  such a grading by a unique homomorphism, which is surjective;
* `TensorCat.existsUnique_mulEquiv_component_iff`: two such gradings differ by a unique
  isomorphism of the groups.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w w₁ w₂ v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **Factorization of degrees.** A surjective multiplicative degree that takes the value `1`
only on adjoint classes is universal among multiplicative degrees, in every universe. -/
theorem exists_unique_monoidHom_of_degree {U : Type w₁} [Group U] {G : Type w₂} [Group G]
    (d : SimpleClass C → U) (hd : Function.Surjective d)
    (hmul : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y)
    (hker : ∀ a, d a = 1 → a ∈ adjointClasses k C) (d' : SimpleClass C → G)
    (hmul' : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d' z = d' x * d' y) :
    ∃! π : U →* G, ∀ a, π (d a) = d' a := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  have h := SimpleClass.isFusionSystem k (C := C)
  have hinv : ∀ {H : Type max w₁ w₂} [Group H] (f : SimpleClass C → H),
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → f z = f x * f y) →
      ∀ b, f b * f (SimpleClass.dual k b) = 1 := by
    intro H _ f hf b
    have h1 := hf b (SimpleClass.dual k b) (SimpleClass.unit k C) (by
      rw [h.dual_one]; simp)
    rw [← h1]
    exact FusionClosure.IsAdjointLabel.map_eq_one h hf h.isAdjointLabel_one
  have hd1 : ∀ b, d (SimpleClass.dual k b) = (d b)⁻¹ := fun b => by
    have := hinv (fun a => ULift.up.{w₂} (d a))
      (fun x y z hz => congrArg ULift.up (hmul x y z hz)) b
    exact eq_inv_of_mul_eq_one_right (congrArg ULift.down this)
  have hd'1 : ∀ b, d' (SimpleClass.dual k b) = (d' b)⁻¹ := fun b => by
    have := hinv (fun a => ULift.up.{w₁} (d' a))
      (fun x y z hz => congrArg ULift.up (hmul' x y z hz)) b
    exact eq_inv_of_mul_eq_one_right (congrArg ULift.down this)
  have hfib : ∀ a b, d a = d b → d' a = d' b := by
    intro a b hab
    obtain ⟨z, hz⟩ := FusionClosure.exists_ne_zero h a (SimpleClass.dual k b)
    have h1 : d z = 1 := by rw [hmul _ _ _ hz, hd1, hab, mul_inv_cancel]
    have h2 : d' z = 1 := FusionClosure.IsAdjointLabel.map_eq_one h hmul' (hker z h1)
    rw [hmul' _ _ _ hz, hd'1, mul_inv_eq_one] at h2
    exact h2
  choose s hs using hd
  refine ⟨MonoidHom.mk' (fun u => d' (s u)) fun u v => ?_,
    fun a => hfib _ _ (hs (d a)), fun π hπ => MonoidHom.ext fun u => ?_⟩
  · obtain ⟨z, hz⟩ := FusionClosure.exists_ne_zero h (s u) (s v)
    rw [← hmul' _ _ _ hz]
    exact hfib _ _ (by rw [hs, hmul _ _ _ hz, hs, hs])
  · have := hπ (s u)
    rwa [hs] at this

/-- A grading to which the universal grading maps has its component of degree `1` in the
adjoint part. -/
theorem component_one_le_adjointPart_of_factors {U : Type w₁} [Group U] (γ : Grading U C)
    (h : ∀ (G : Type u) [Group G] (δ : Grading G C), δ.IsFaithful →
      ∃ π : U →* G, ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X) :
    γ.component 1 ≤ adjointPart k C := by
  obtain ⟨V, hV, δ, hδ, hδ1, -⟩ := exists_universalGrading.{w, u} k (C := C)
  obtain ⟨π, hπ⟩ := h V δ hδ
  intro X hX
  have := hπ 1 X hX
  rwa [map_one, hδ1] at this

omit [IsAlgClosed k] in
include k in
/-- The factorization of a grading through another one on simple objects and on degrees. -/
theorem forall_simple_component_iff {U : Type w₁} [Group U] {G : Type w₂} [Group G]
    {γ : Grading U C} {δ : Grading G C} {d : SimpleClass C → U} {d' : SimpleClass C → G}
    (hd : ∀ g, γ.component g = ofSimpleClasses {a | d a = g})
    (hd' : ∀ g, δ.component g = ofSimpleClasses {a | d' a = g}) (π : U → G) :
    (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ↔
      ∀ a, π (d a) = d' a := by
  refine ⟨fun h a => ?_, fun h u X _ hu => ?_⟩
  · have h1 := h (d a) a.out inferInstance (by
      rw [hd]; exact (ofSimpleClasses_out_iff k _ a).2 rfl)
    rw [hd'] at h1
    exact ((ofSimpleClasses_out_iff k _ a).1 h1).symm
  · rw [hd'] at *
    rw [hd] at hu
    intro a ha
    have h1 : d a = u := hu a ha
    exact (h1 ▸ h a).symm

omit [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C] in
/-- A homomorphism that sends the degree of every simple object to its degree does so for every
homogeneous object. -/
theorem component_le_of_forall_simple {U : Type w₁} [Group U] {G : Type w₂} [Group G]
    {γ : Grading U C} {δ : Grading G C} {d : SimpleClass C → U} {d' : SimpleClass C → G}
    (hd : ∀ g, γ.component g = ofSimpleClasses {a | d a = g})
    (hd' : ∀ g, δ.component g = ofSimpleClasses {a | d' a = g}) (π : U → G)
    (h : ∀ a, π (d a) = d' a) (u : U) (X : C) (hu : γ.component u X) :
    δ.component (π u) X := by
  rw [hd'] at *
  rw [hd] at hu
  intro a ha
  have h1 : d a = u := hu a ha
  exact (h1 ▸ h a).symm

/-- **Universality in every universe.** A faithful grading whose component of degree `1` lies
in the adjoint part maps to every faithful grading by exactly one homomorphism, whether this is
asked of all homogeneous objects or of the simple ones only, and the homomorphism is
surjective. -/
theorem existsUnique_component_le_and_surjective {U : Type w₁} [Group U] {G : Type w₂} [Group G]
    (γ : Grading U C) (hγ : γ.IsFaithful) (hγ1 : γ.component 1 ≤ adjointPart k C)
    (δ : Grading G C) (hδ : δ.IsFaithful) :
    (∃! π : U →* G, ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X) ∧
    (∃! π : U →* G, ∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ∧
    ∀ π : U →* G, (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) →
      Function.Surjective π := by
  obtain ⟨d, hmul, hd, hfaith⟩ := γ.exists_simpleClassDegree k
  obtain ⟨d', hmul', hd', hfaith'⟩ := δ.exists_simpleClassDegree k
  have hker : ∀ a, d a = 1 → a ∈ adjointClasses k C := fun a ha =>
    (ofSimpleClasses_out_iff k _ a).1 (hγ1 _ (by
      rw [hd]; exact (ofSimpleClasses_out_iff k _ a).2 ha))
  obtain ⟨π, hπ, huniq⟩ :=
    exists_unique_monoidHom_of_degree k d (hfaith.1 hγ) hmul hker d' hmul'
  have hiff := fun π' : U →* G => forall_simple_component_iff k hd hd' π'
  refine ⟨⟨π, component_le_of_forall_simple hd hd' π hπ,
      fun π' h => huniq π' ((hiff π').1 fun u X _ hu => h u X hu)⟩,
    ⟨π, (hiff π).2 hπ, fun π' h => huniq π' ((hiff π').1 h)⟩, fun π' h g => ?_⟩
  obtain ⟨a, ha⟩ := hfaith'.1 hδ g
  exact ⟨d a, ((hiff π').1 h a).trans ha⟩

/-- **Uniqueness of the universal grading.** Two faithful gradings whose components of degree
`1` lie in the adjoint part differ by exactly one isomorphism of the groups that respects the
components. -/
theorem existsUnique_mulEquiv_component_iff {U : Type w₁} [Group U] {U' : Type w₂} [Group U']
    (γ : Grading U C) (hγ : γ.IsFaithful) (hγ1 : γ.component 1 ≤ adjointPart k C)
    (γ' : Grading U' C) (hγ' : γ'.IsFaithful) (hγ'1 : γ'.component 1 ≤ adjointPart k C) :
    ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X := by
  obtain ⟨⟨π, hπ, huniq⟩, -⟩ :=
    existsUnique_component_le_and_surjective k γ hγ hγ1 γ' hγ'
  obtain ⟨⟨ρ, hρ, -⟩, -⟩ := existsUnique_component_le_and_surjective k γ' hγ' hγ'1 γ hγ
  obtain ⟨⟨_, -, hid⟩, -⟩ := existsUnique_component_le_and_surjective k γ hγ hγ1 γ hγ
  obtain ⟨⟨_, -, hid'⟩, -⟩ := existsUnique_component_le_and_surjective k γ' hγ' hγ'1 γ' hγ'
  have h1 : ρ.comp π = MonoidHom.id U :=
    (hid _ fun u X hu => hρ _ X (hπ u X hu)).trans (hid (MonoidHom.id U) fun _ _ hu => hu).symm
  have h2 : π.comp ρ = MonoidHom.id U' :=
    (hid' _ fun u X hu => hπ _ X (hρ u X hu)).trans
      (hid' (MonoidHom.id U') fun _ _ hu => hu).symm
  refine ⟨MonoidHom.toMulEquiv π ρ h1 h2, fun u X => ⟨hπ u X, fun hu => ?_⟩, fun e he => ?_⟩
  · have := hρ _ X hu
    rwa [show ρ ((MonoidHom.toMulEquiv π ρ h1 h2) u) = u from DFunLike.congr_fun h1 u] at this
  · apply MulEquiv.ext
    exact fun u => DFunLike.congr_fun (huniq e.toMonoidHom fun u X hu => (he u X).1 hu) u

end TensorCat
