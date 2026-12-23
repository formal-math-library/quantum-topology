import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The relations of the extension by the Cartan factor

The algebra maps that respect the relations are the maps of the completion together with an
invertible element that conjugates `D_n ⊗ D_n` as the Cartan factor does.

## Main result

* `QuantumGroup.ClusterRealisation.forall_cartanRel_iff`: the maps that respect the relations.
-/

namespace QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- **The relations of the extension by the Cartan factor** hold for a map `φ` exactly when `φ` is
made of an algebra map `f` of the completion and an invertible element `u` that conjugates the
images of the elements of `D_n ⊗ D_n` by `adCartan`. -/
theorem forall_cartanRel_iff {A : Type*} [Ring A] [Algebra k A] (φ : CartanFree k v n →ₐ[k] A) :
    (∀ x y, CartanRel v x y → φ x = φ y) ↔
      ∃ (f : Completion k v n →ₐ[k] A) (u : Aˣ),
        (∀ x, φ (FreeAlgebra.ι k (Sum.inl x)) = f x) ∧
        (φ (FreeAlgebra.ι k (Sum.inr true)) = u ∧ φ (FreeAlgebra.ι k (Sum.inr false)) = u⁻¹.val) ∧
        ∀ x, u * f (toCompletion v x) = f (toCompletion v (adCartan v x)) * u := by
  refine ⟨fun h => ?_, fun ⟨f, u, hf, ⟨hu, hu'⟩, h⟩ x y hxy => ?_⟩
  · have hc (c : k) : φ (FreeAlgebra.ι k (Sum.inl (algebraMap k _ c))) = algebraMap k A c :=
      (h _ _ (.scalar c)).trans (φ.commutes c)
    let f : Completion k v n →+* A := RingHom.mk'
      ⟨⟨fun x => φ (FreeAlgebra.ι k (Sum.inl x)), by simpa using hc 1⟩,
        fun x y => (h _ _ (.mul x y)).trans (map_mul φ _ _)⟩
      fun x y => (h _ _ (.add x y)).trans (map_add φ _ _)
    exact ⟨⟨f, hc⟩, ⟨φ (FreeAlgebra.ι k (Sum.inr true)), φ (FreeAlgebra.ι k (Sum.inr false)),
      by simpa using h _ _ .mul_inv, by simpa using h _ _ .inv_mul⟩, fun x => rfl, ⟨rfl, rfl⟩,
      fun x => (map_mul φ _ _).symm.trans ((h _ _ (.conj x)).trans (map_mul φ _ _))⟩
  · cases hxy <;> simp [hf, hu, hu', h]

end QuantumGroup.ClusterRealisation
