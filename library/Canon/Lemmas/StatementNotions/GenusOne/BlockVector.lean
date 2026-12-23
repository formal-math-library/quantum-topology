/-
The blocks over a point of a torus act by scalars at common eigenvectors.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusBlocks

/-!
# Eigenvectors of the blocks over a point of a torus

The germs on the blocks over a point of a torus act on a module. A common eigenvector of the germs
at the point and of the invariant functions is an eigenvector of all of them.

## Main result

* `StatementNotions.GenusOne.exists_ringHom_smul_eq`
-/

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {s : Multiplicative Λ →* kˣ}
  {l m : ℕ}

/-- **A common eigenvector** of the germs at the point and of the invariant functions is an
eigenvector of the germs on all blocks. -/
theorem exists_ringHom_smul_eq (hl : l ≠ 0) (hm : m ≠ 0) {ι : Type*}
    {c : ι → Multiplicative Λ →* kˣ} (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) {B E Z : Type*} [Ring B]
    [CommRing E] [AddCommGroup Z] [Module B Z] [Module E Z] [SMulCommClass B E Z] {v : Z}
    (hv : ∀ a : E, a • v = 0 → a = 0) (γ : (∀ i, stableGerms W (c i)) →+* B)
    (hκ : ∀ y, ∃ a : E, γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) • v = a • v)
    (hh : ∀ f, ∃ a : E, γ (fun i => expandInvariants W (c i) m f) • v = a • v) :
    ∃ φ : (∀ i, stableGerms W (c i)) →+* E, ∀ z, γ z • v = φ z • v := by
  let T : Subring (∀ i, stableGerms W (c i)) :=
    { carrier := {z | ∃ a : E, γ z • v = a • v}
      mul_mem' := by
        rintro z z' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a' * a, by rw [map_mul, mul_smul, ha', smul_comm, ha, mul_smul]⟩
      one_mem' := ⟨1, by rw [map_one, one_smul, one_smul]⟩
      add_mem' := by
        rintro z z' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, add_smul, ha, ha', add_smul]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_smul, zero_smul]⟩
      neg_mem' := by
        rintro z ⟨a, ha⟩
        exact ⟨-a, by rw [map_neg, neg_smul, ha, neg_smul]⟩ }
  let κ₀ : stableGerms W s →+* ∀ i, stableGerms W (c i) :=
    RingHom.pi fun i => (Subalgebra.inclusion (stableGerms_le W (hc i))).toRingHom
  let h₀ : torusInvariants k W →+* ∀ i, stableGerms W (c i) :=
    RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom
  have h1 (f) : κ₀ (expandInvariants W s (l * m) f) = h₀ (powerInvariants W l f) := by
    refine funext fun i => Subtype.ext ?_
    change torusGerm.expand s (l * m) f.1 = torusGerm.expand (c i) m (torusPower k Λ l f.1)
    rw [torusGerm.expand_torusPower, hc]
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_ringHom_pi hl hm hc hinj hsurj
    (κ₀.codRestrict T fun y => hκ y) (h₀.codRestrict T fun f => hh f)
    fun f => Subtype.ext (h1 f)
  obtain ⟨_, -, hu⟩ := existsUnique_ringHom_pi hl hm hc hinj hsurj κ₀ h₀ h1
  have h2 : T.subtype.comp g = RingHom.id _ :=
    (hu _ ⟨fun y => congrArg Subtype.val (hg y), fun f => congrArg Subtype.val (hg' f)⟩).trans
      (hu _ ⟨fun _ => rfl, fun _ => rfl⟩).symm
  have h3 (z) : ∃ a : E, γ z • v = a • v := by
    have h := (g z).2
    rwa [show (g z : ∀ i, stableGerms W (c i)) = z from DFunLike.congr_fun h2 z] at h
  choose φ hφ using h3
  have h4 {a b : E} (h : a • v = b • v) : a = b :=
    sub_eq_zero.1 (hv _ (by rw [sub_smul, h, sub_self]))
  refine ⟨{ toFun := φ, map_one' := h4 ?_, map_mul' := fun z z' => h4 ?_, map_zero' := h4 ?_,
            map_add' := fun z z' => h4 ?_ }, hφ⟩
  · rw [← hφ, map_one, one_smul, one_smul]
  · rw [← hφ, map_mul, mul_smul, hφ, smul_comm, hφ, ← mul_smul, mul_comm]
  · rw [← hφ, map_zero, zero_smul, zero_smul]
  · rw [← hφ, map_add, add_smul, hφ, hφ, add_smul]

end StatementNotions.GenusOne
