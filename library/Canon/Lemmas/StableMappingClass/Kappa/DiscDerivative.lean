/-
The free derivative at the loop round the second disc.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonInvariance
import Canon.Lemmas.StableMappingClass.Kappa.Pushes

/-!
# The derivative at the second disc

For a pair `(u, φ)` of the group of two discs with pushing element `w`, the free derivative at
`c` of the image under `φ` of a loop of the surface is given by the linking numbers of the chord
from `1` to `w` with the translates of the image chord: both are derivations with the same value
on the relator.  So the coefficient at `1` of the derivative of `u` has the linking number of
`1, w` and `w, w φ w'` as defect.

## Main definitions and results

* `StableMappingClass.Kappa.discDeriv`: the derivative, with values in the group ring of `F`.
* `StableMappingClass.Kappa.coeff_discDeriv_right`: the derivative of an image.
* `StableMappingClass.Kappa.linkingCochain`, `StableMappingClass.Kappa.discWinding_mul`: the
  coefficient at `1` and its defect.
-/

open Surface Surface.Johnson MonoidAlgebra StableMappingClass.FreeModel

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The affine action that defines the derivative. -/
def derivAction (g : ℕ) :
    DiscFree g →* Equiv.Perm (MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g))) :=
  FreeGroup.lift fun o => o.elim (Equiv.addLeft 1) fun s =>
    Units.mulLeft (Units.map (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g)))
      (toUnits (FreeGroup.of s)))

/-- The free derivative at the loop round the second disc, after forgetting it. -/
def discDeriv (y : DiscFree g) : MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  derivAction g y 0

/-- The affine action in terms of the derivative. -/
theorem derivAction_apply (y : DiscFree g) (d : MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g))) :
    derivAction g y d = discDeriv y + single (forget y) 1 * d := by
  induction y using FreeGroup.induction_on generalizing d with
  | C1 => simp [discDeriv, ← MonoidAlgebra.one_def]
  | of o =>
    cases o with
    | none => simp [derivAction, discDeriv, forget, ← MonoidAlgebra.one_def]
    | some s => simp [derivAction, discDeriv, forget, MonoidAlgebra.of_apply]
  | inv_of o ih =>
    rw [discDeriv, map_inv (derivAction g), map_inv forget, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq, ih, mul_add, ← mul_assoc, single_mul_single, mul_inv_cancel, mul_one,
      ← MonoidAlgebra.one_def, one_mul, ← add_assoc, ← ih, Equiv.apply_symm_apply, zero_add]
  | mul u v hu hv =>
    have e : discDeriv (u * v) = discDeriv u + single (forget u) 1 * discDeriv v := by
      rw [discDeriv, map_mul, Equiv.Perm.mul_apply, hv, mul_zero, add_zero, hu]
    rw [map_mul, Equiv.Perm.mul_apply, hv, hu, e, map_mul forget, mul_add, ← mul_assoc,
      single_mul_single, one_mul, add_assoc]

/-- The product rule. -/
theorem discDeriv_mul (y z : DiscFree g) :
    discDeriv (y * z) = discDeriv y + single (forget y) 1 * discDeriv z := by
  rw [discDeriv, map_mul, Equiv.Perm.mul_apply, derivAction_apply]
  rfl

@[simp] theorem discDeriv_one : discDeriv (1 : DiscFree g) = 0 := by
  simp [discDeriv]

/-- The derivative of an inverse. -/
theorem discDeriv_inv (y : DiscFree g) :
    discDeriv y⁻¹ = -(single (forget y)⁻¹ 1 * discDeriv y) := by
  have h := discDeriv_mul y⁻¹ y
  rw [inv_mul_cancel, discDeriv_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The derivative is the Fox derivative at the second disc, read after forgetting it. -/
theorem discDeriv_eq_foxRow (y : DiscFree g) :
    discDeriv y = Alexander.foxRow (forget (g := g)) y none := by
  induction y using FreeGroup.induction_on with
  | C1 => simp [Alexander.foxRow_one]
  | of o => cases o <;> simp [Alexander.foxRow_of, discDeriv, derivAction]
  | inv_of o h => rw [discDeriv_inv, Alexander.foxRow_inv]; simp [h]
  | mul u v hu hv => rw [discDeriv_mul, Alexander.foxRow_mul]; simp [hu, hv]

@[simp] theorem discDeriv_disc : discDeriv (disc : DiscFree g) = 1 := by
  simp [discDeriv, derivAction, disc]

/-- Loops of the surface have derivative zero. -/
@[simp] theorem discDeriv_incl (v : FreeGroup (Fin g ⊕ Fin g)) :
    discDeriv (incl v : DiscFree g) = 0 := by
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of s => simp [discDeriv, derivAction]
  | inv_of s ih => rw [map_inv, discDeriv_inv, ih, mul_zero, neg_zero]
  | mul a b ha hb => rw [map_mul, discDeriv_mul, ha, hb, mul_zero, add_zero]

/-- The linking numbers of the chord from `1` to `w` with the translates of the chord of `v`. -/
def linkingVector (w v : FreeGroup (Fin g ⊕ Fin g)) :
    MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun m => -linking 1 w m⁻¹ (m⁻¹ * v))
    (((finite_linking w v).preimage inv_injective.injOn).subset fun m hm => by
      simpa using hm))

theorem coeff_linkingVector (w v m : FreeGroup (Fin g ⊕ Fin g)) :
    (linkingVector w v).coeff m = -linking 1 w m⁻¹ (m⁻¹ * v) := rfl

/-- The linking numbers form a derivation in the chord. -/
theorem linkingVector_mul (w u v : FreeGroup (Fin g ⊕ Fin g)) :
    linkingVector w (u * v) = linkingVector w u + single u 1 * linkingVector w v := by
  ext m
  have := linking_add_right 1 w m⁻¹ (m⁻¹ * u) (m⁻¹ * u * v)
  simp only [coeff_linkingVector, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_single_mul_apply, one_mul, mul_inv_rev, inv_inv, mul_assoc] at this ⊢
  omega

/-- The relator meets the translates of a chord at its ends. -/
theorem linkingVector_surfaceRelator (w : FreeGroup (Fin g ⊕ Fin g)) :
    linkingVector w (surfaceRelator g) =
      single (surfaceRelator g) 1 - single (surfaceRelator g * w⁻¹) 1 := by
  ext m
  have hR : ∀ q : FreeGroup (Fin g ⊕ Fin g), keyLe q (surfaceRelator g) =
      if q = surfaceRelator g then 1 else 0 := fun q => by
    have h := ribbonKey_surfaceRelator_le q
    simp only [keyLe]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact absurd (ribbonKey_injective (le_antisymm h₁ h)) h₂
    · exact absurd (by rw [h₃]) h₁
    · rfl
  have h1 : ∀ q : FreeGroup (Fin g ⊕ Fin g), keyLe q 1 = 1 := fun q => by
    rcases eq_or_ne q 1 with rfl | hq
    · simp [keyLe]
    · exact if_pos (ribbonKey_lt_one hq).le
  have hL : linking 1 w m⁻¹ (m⁻¹ * surfaceRelator g) = linking m (m * w) 1 (surfaceRelator g) := by
    have := linking_mul_left m 1 w m⁻¹ (m⁻¹ * surfaceRelator g)
    simpa using this.symm
  rw [coeff_linkingVector, hL, linking, hR, hR, h1, h1]
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, eq_comm (a := surfaceRelator g), eq_comm (a := surfaceRelator g * w⁻¹),
    eq_mul_inv_iff_mul_eq]
  ring

/-- **The derivative of an image** under the automorphism of a pair of two discs. -/
theorem discDeriv_right {x : DiscPair g} (hx : x ∈ discGroup g)
    (v : FreeGroup (Fin g ⊕ Fin g)) :
    discDeriv (x.right (incl v)) = linkingVector (pushPart x) (forgetEnd x v) := by
  let φ := forgetAut ⟨x, hx⟩
  have hφ : ∀ v, φ v = forgetEnd x v := forgetAut_apply _
  let d : FreeGroup (Fin g ⊕ Fin g) → MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) := fun v =>
    discDeriv (x.right (incl (φ.symm v))) - linkingVector (pushPart x) v
  have hd : ∀ u v, d (u * v) = d u + single u 1 * d v := fun u v => by
    simp only [d, map_mul, discDeriv_mul, linkingVector_mul, forget_right hx, forget_incl,
      ← hφ, MulEquiv.apply_symm_apply, mul_sub]
    abel
  have hR : φ (surfaceRelator g) = surfaceRelator g := by
    have := forgetAut_mem ⟨x, hx⟩
    rwa [MulAction.mem_stabilizer_iff, MulAut.smul_def] at this
  have h0 : d (surfaceRelator g) = 0 := by
    have e : x.right (incl (surfaceRelator g)) =
        incl (surfaceRelator g) * disc * (x.left⁻¹ * disc * x.left)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← hx.2, ← map_mul, hx.1]
    have es : φ.symm (surfaceRelator g) = surfaceRelator g := by
      rw [MulEquiv.symm_apply_eq, hR]
    simp only [d, es, e, linkingVector_surfaceRelator, discDeriv_mul, discDeriv_inv,
      discDeriv_incl, discDeriv_disc, map_mul, map_inv, forget_incl, forget_disc, pushPart,
      mul_neg, ← mul_assoc, single_mul_single, mul_one, mul_inv_rev, inv_inv, inv_one, zero_add]
    abel
  have h := eq_zero_of_map_surfaceRelator d hd h0 (φ v)
  rw [sub_eq_zero, MulEquiv.symm_apply_apply, hφ] at h
  exact h

/-- The coefficient at `w⁻¹` of the derivative of an image. -/
theorem coeff_discDeriv_right {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscFree g) :
    (discDeriv (x.right y)).coeff (pushPart x)⁻¹ =
      (linkingVector (pushPart x) (forgetEnd x (forget y))).coeff (pushPart x)⁻¹ +
        (discDeriv y).coeff 1 := by
  let φ := forgetAut ⟨x, hx⟩
  have hφ : ∀ v, φ v = forgetEnd x v := forgetAut_apply _
  suffices h : ∀ m, (discDeriv (x.right y)).coeff (φ m * (pushPart x)⁻¹) =
      (linkingVector (pushPart x) (forgetEnd x (forget y))).coeff (φ m * (pushPart x)⁻¹) +
        (discDeriv y).coeff m by
    have := h 1
    rwa [map_one, one_mul] at this
  have hl1 : ∀ w : FreeGroup (Fin g ⊕ Fin g), linkingVector w 1 = 0 := fun w => by
    ext m
    simp [coeff_linkingVector, linking]
  induction y using FreeGroup.induction_on with
  | C1 => intro m; simp [hl1]
  | of o =>
    intro m
    cases o with
    | none =>
      change (discDeriv (x.right disc)).coeff _ =
        (linkingVector _ (forgetEnd x (forget disc))).coeff _ + (discDeriv disc).coeff m
      have hm : φ m = 1 ↔ m = 1 :=
        ⟨fun h => φ.injective (h.trans (map_one φ).symm), fun h => h.symm ▸ map_one φ⟩
      rcases eq_or_ne m 1 with rfl | h
      · simp [hx.2, discDeriv_mul, discDeriv_inv, pushPart, single_mul_single, hl1,
          MonoidAlgebra.one_def]
      · simp [hx.2, discDeriv_mul, discDeriv_inv, pushPart, single_mul_single, hl1,
          MonoidAlgebra.one_def, hm, eq_comm, h]
    | some s =>
      simp [← incl_of, discDeriv_right hx]
  | inv_of o ih =>
    intro m
    have h := ih (forget (FreeGroup.of o) * m)
    have hv := congrArg (fun z => z.coeff (φ (forget (FreeGroup.of o) * m) * (pushPart x)⁻¹))
      (linkingVector_mul (pushPart x) (forgetEnd x (forget (FreeGroup.of o)))
        (forgetEnd x (forget (FreeGroup.of o)))⁻¹)
    simp only [mul_inv_cancel, hl1, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul, hφ, map_mul,
      mul_assoc, inv_mul_cancel_left] at h hv
    simp only [map_inv, discDeriv_inv, forget_right hx, MonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, coeff_single_mul_apply, inv_inv, one_mul, hφ]
    rw [h]
    omega
  | mul a b ha hb =>
    intro m
    have h := hb ((forget a)⁻¹ * m)
    simp only [map_mul, map_inv, hφ, mul_assoc] at h
    simp only [map_mul, discDeriv_mul, linkingVector_mul, forget_right hx,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul, ha m]
    simp only [hφ] at h ⊢
    rw [h]
    ring

/-- The linking cochain of the semidirect product: the linking number of the chord from `1` to
`w` with the chord from `w` to `w φ w'`. -/
def linkingCochain (y z : FreeBundle g) : ℤ :=
  -linking 1 y.left y.left (y.left * (y.right : MulAut _) z.left)

/-- The coefficient at `1` of the derivative of the pushed element. -/
def discWinding (x : DiscPair g) : ℤ := (discDeriv x.left).coeff 1

/-- **The defect of the winding.** -/
theorem discWinding_mul {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscPair g) :
    discWinding (x * y) = discWinding x + discWinding y +
      -linking 1 (pushPart x) (pushPart x) (pushPart x * forgetEnd x (pushPart y)) := by
  simp only [discWinding, SemidirectProduct.mul_left, MonoidHom.id_apply, discDeriv_mul,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul, mul_one]
  rw [show (forget x.left)⁻¹ = (pushPart x)⁻¹ from rfl, coeff_discDeriv_right hx,
    coeff_linkingVector, inv_inv]
  simp only [pushPart]
  ring

end StableMappingClass.Kappa
