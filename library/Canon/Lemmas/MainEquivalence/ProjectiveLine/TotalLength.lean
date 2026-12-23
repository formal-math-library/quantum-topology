import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic
import Canon.Lemmas.MainEquivalence.ProjectiveLine.EndomorphismLength

/-!
# The total complex of a square at a prime

The lengths at a prime of the cohomology of the total complex of a commutative square are bounded by
those of the kernels and cokernels of two opposite sides.

## Main result

* `Module.lengthAt_total_le`
-/

noncomputable section

namespace Module

variable {S : Type*} [CommRing S] (p : Ideal S) [p.IsPrime]

/-- The lengths at a prime of the cohomology of the total complex of a square. -/
theorem lengthAt_total_le {A B M : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B]
    [Module S B] [AddCommGroup M] [Module S M] (E : M ≃ₗ[S] A × B) {X : End S A} {Y : End S B}
    {δ δ' : A →ₗ[S] B} {d : A →ₗ[S] M} {e : M →ₗ[S] B} (hX : ∀ a, δ' (X a) = Y (δ a))
    (hd : ∀ a, E (d a) = (X a, δ a)) (he : ∀ m, e m = δ' (E m).1 - Y (E m).2) :
    lengthAt p (LinearMap.ker d) + lengthAt p (A ⧸ LinearMap.range X) +
        lengthAt p (LinearMap.ker Y) ≤
      lengthAt p (LinearMap.ker X) + lengthAt p (d.Homology e) +
        lengthAt p (B ⧸ LinearMap.range Y) := by
  let α : LinearMap.ker X →ₗ[S] LinearMap.ker Y := δ.restrict fun a ha => by
    rw [LinearMap.mem_ker, ← hX, LinearMap.mem_ker.1 ha, map_zero]
  let κ : LinearMap.ker Y →ₗ[S] d.Homology e := Submodule.mkQ _ ∘ₗ
    (E.symm.toLinearMap ∘ₗ LinearMap.inr S A B).restrict fun b hb => by
      simpa [he] using hb
  let β : d.Homology e →ₗ[S] A ⧸ LinearMap.range X := Submodule.liftQ _
    ((LinearMap.range X).mkQ ∘ₗ LinearMap.fst S A B ∘ₗ E.toLinearMap ∘ₗ
      (LinearMap.ker e).subtype) (by
    rintro ⟨_, hm⟩ ⟨a, rfl⟩
    simp [hd])
  let γ : A ⧸ LinearMap.range X →ₗ[S] B ⧸ LinearMap.range Y := Submodule.mapQ _ _ δ' (by
    rintro _ ⟨a, rfl⟩
    exact ⟨δ a, (hX a).symm⟩)
  have hκ : ∀ b, κ b = Submodule.Quotient.mk ⟨E.symm (0, b), by simp [he]⟩ := fun _ => rfl
  have hβ : ∀ m, β (Submodule.Quotient.mk m) = Submodule.Quotient.mk (E m).1 := fun _ => rfl
  have hk : ∀ a, d a = 0 → X a = 0 ∧ δ a = 0 := fun a ha => by
    have := hd a
    rwa [ha, map_zero, eq_comm, Prod.mk_eq_zero] at this
  have h1 : lengthAt p (LinearMap.ker d) ≤ lengthAt p (LinearMap.ker α) :=
    lengthAt_le_of_injective p
      { toFun := fun a => ⟨⟨a, (hk a a.2).1⟩, Subtype.ext (hk a a.2).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun a b h =>
          Subtype.ext (congrArg (fun z : LinearMap.ker α => (z.1 : A)) h)
  have h2 : LinearMap.ker κ = LinearMap.range α := by
    ext b
    rw [LinearMap.mem_ker, hκ, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      have h : (X a, δ a) = (0, (b : B)) := by rw [← hd, ha]; exact E.apply_symm_apply _
      exact ⟨⟨a, congrArg Prod.fst h⟩, Subtype.ext (congrArg Prod.snd h)⟩
    · rintro ⟨a, rfl⟩
      refine ⟨a, E.injective ?_⟩
      rw [hd, LinearMap.mem_ker.1 a.2]
      exact (E.apply_symm_apply _).symm
  have h3 : LinearMap.ker β = LinearMap.range κ := by
    ext m
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, hβ, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      have hm := he m
      rw [m.2, ← ha, hX, ← map_sub, eq_comm, ← LinearMap.mem_ker] at hm
      refine ⟨-⟨_, hm⟩, (Submodule.Quotient.eq _).2 ⟨-a, E.injective ?_⟩⟩
      rw [hd, Submodule.subtype_apply, Submodule.coe_sub, map_sub]
      refine Prod.ext ?_ ?_
      · simp [ha]
      · simp
    · rintro ⟨b, hb⟩
      rw [hκ, Submodule.Quotient.eq] at hb
      obtain ⟨a, ha⟩ := hb
      have h := hd a
      rw [ha, Submodule.subtype_apply, Submodule.coe_sub, map_sub] at h
      exact ⟨-a, by simpa [neg_eq_iff_eq_neg] using (congrArg Prod.fst h).symm⟩
  have h4 : LinearMap.ker γ = LinearMap.range β := by
    ext a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨Submodule.Quotient.mk ⟨E.symm (a, b), by simp [he, hb]⟩, by simp [hβ]⟩
    · rintro ⟨m, hm⟩
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [Submodule.mkQ_apply, hβ, Submodule.Quotient.eq] at hm
      obtain ⟨a', ha'⟩ := hm
      refine ⟨(E m).2 - δ a', ?_⟩
      rw [map_sub, ← hX, ha', map_sub, ← sub_eq_zero.1 ((he m).symm.trans m.2)]
      abel
  have h5 := lengthAt_le_of_injective p _ (LinearMap.range γ).subtype_injective
  rw [lengthAt_eq_ker_add_range p α, lengthAt_eq_ker_add_range p κ, lengthAt_eq_ker_add_range p β,
    lengthAt_eq_ker_add_range p γ, h2, h3, h4]
  calc _ ≤ lengthAt p (LinearMap.ker α) + (lengthAt p (LinearMap.range β) +
        lengthAt p (B ⧸ LinearMap.range Y)) +
          (lengthAt p (LinearMap.range α) + lengthAt p (LinearMap.range κ)) := by gcongr
    _ = _ := by ring

end Module
