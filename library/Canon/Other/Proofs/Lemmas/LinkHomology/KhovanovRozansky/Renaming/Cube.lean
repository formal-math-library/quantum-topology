import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Renaming a cube of Koszul chains

A bijection of the vertices' coordinates, one of the rows and an isomorphism of the rings rename
the chains of a cube of Koszul factorizations, with the signs by which the two bijections reorder
sets. A map at each vertex that commutes with relabelling commutes with the renaming, and so does
a map along an edge with the sign of the edge.

## Main definitions

* `renameCube`: the renaming.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {N N' m m' : ℕ} {A A' : Type*} [CommRing A] [CommRing A'] [Algebra ℚ A] [Algebra ℚ A']
  (σ : Fin N ≃ Fin N') (φ : A ≃ₐ[ℚ] A') (e : Fin m ≃ Fin m')

/-- The chains of a cube renamed along `σ`, `φ` and `e`. -/
def renameCube : (Finset (Fin N) → Finset (Fin m) → A) ≃ₗ[ℚ]
    (Finset (Fin N') → Finset (Fin m') → A') :=
  (LinearEquiv.piCongrRight fun s => (relabel φ e).trans
      (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℚ).toMonoidHom (orderUnit σ s)))).trans
    (LinearEquiv.piCongrLeft' ℚ (fun _ => Finset (Fin m') → A') σ.finsetCongr)

variable {σ φ e}

lemma exists_map_eq (t : Finset (Fin N')) : ∃ s : Finset (Fin N), t = s.map σ.toEmbedding :=
  ⟨t.map σ.symm.toEmbedding, by ext c; simp⟩

lemma renameCube_apply_map (v : Finset (Fin N) → Finset (Fin m) → A) (s : Finset (Fin N)) :
    renameCube σ φ e v (s.map σ.toEmbedding) =
      ((orderUnit σ s : ℤ) : ℚ) • relabel φ e (v s) := by
  have h : σ.finsetCongr.symm (s.map σ.toEmbedding) = s := σ.finsetCongr.symm_apply_apply s
  show ((orderUnit σ _ : ℤ) : ℚ) • relabel φ e (v _) = _
  rw [h]

/-- A map at each vertex that commutes with relabelling commutes with the renaming. -/
lemma renameCube_pi {F : Finset (Fin N) → (Finset (Fin m) → A) →ₗ[ℚ] (Finset (Fin m) → A)}
    {F' : Finset (Fin N') → (Finset (Fin m') → A') →ₗ[ℚ] (Finset (Fin m') → A')}
    (hF : ∀ s x, F' (s.map σ.toEmbedding) (relabel φ e x) = relabel φ e (F s x))
    (v : Finset (Fin N) → Finset (Fin m) → A) :
    (fun t => F' t (renameCube σ φ e v t)) = renameCube σ φ e fun s => F s (v s) := by
  funext t
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := σ) t
  rw [renameCube_apply_map, renameCube_apply_map, map_smul, hF]

/-- A map along the edge in the direction `c` that commutes with relabelling commutes with the
renaming, with the signs of the edges. -/
lemma renameCube_edge {s : Finset (Fin N)} {c : Fin N}
    {F : (Finset (Fin m) → A) →ₗ[ℚ] (Finset (Fin m) → A)}
    {F' : (Finset (Fin m') → A') →ₗ[ℚ] (Finset (Fin m') → A')}
    (hF : ∀ x, F' (relabel φ e x) = relabel φ e (F x)) {u u' : ℚ}
    (hu : u = ((koszulSign s c : ℤ) : ℚ))
    (hu' : u' = ((koszulSign (s.map σ.toEmbedding) (σ c) : ℤ) : ℚ))
    (v : Finset (Fin N) → Finset (Fin m) → A) :
    u' • F' (renameCube σ φ e v (symmDiff (s.map σ.toEmbedding) {σ c})) =
      ((orderUnit σ s : ℤ) : ℚ) • relabel φ e (u • F (v (symmDiff s {c}))) := by
  rw [symmDiff_map, renameCube_apply_map, map_smul, hF, map_smul, smul_smul, smul_smul, hu, hu',
    ← Int.cast_mul, ← Int.cast_mul]
  simp only [orderUnit, IsUnit.unit_spec]
  rw [orderSign_symmDiff]

/-- A coefficient of a renamed chain is one of the chain up to a sign. -/
lemma renameCube_apply_map_map (v : Finset (Fin N) → Finset (Fin m) → A) (s : Finset (Fin N))
    (S : Finset (Fin m)) :
    renameCube σ φ e v (s.map σ.toEmbedding) (S.map e.toEmbedding) =
      (((orderUnit σ s * orderUnit e S : ℤˣ) : ℤ) : ℚ) • φ (v s S) := by
  rw [renameCube_apply_map, Pi.smul_apply, relabel_apply, Units.val_mul, Int.cast_mul, mul_smul]
  refine congrArg _ ?_
  rw [orderUnit, IsUnit.unit_spec, Int.cast_smul_eq_zsmul, zsmul_eq_mul, intCast_orderSign]

end Canon.LinkHomology.KhovanovRozansky
