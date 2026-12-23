/-
The mapping classes of a surface with two discs, as automorphisms of a free group.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Two discs on a surface

Let `F` be free on `a i`, `b i` with the surface word `R`, and `F' = F * ⟨c⟩`: the fundamental
group of the surface less two discs, based on the first one, with `c` the loop round the second
and `(R c)⁻¹` round the first.  The group of the two discs consists of the pairs `(u, φ)` with
`φ (R c) = R c` and `φ c = u⁻¹ c u`, so that `conj u ∘ φ` fixes `c`.  It maps to the stabiliser
of `R` in two ways, by forgetting the second disc, or the first.

## Main definitions

* `StableMappingClass.Kappa.discGroup g`: the pairs.
* `StableMappingClass.Kappa.forgetHom`, `StableMappingClass.Kappa.mergeHom`: the two maps.
* `StableMappingClass.Kappa.formGroup g`: the pairs for which the exponent of `c` in the image of
  a loop `v` is the intersection number of the image with the path of the second disc.
-/

open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer form expo)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The free group on the generators of the surface and one more, the loop round a disc. -/
abbrev DiscFree (g : ℕ) : Type := FreeGroup (Option (Fin g ⊕ Fin g))

/-- The pairs of an element and an automorphism, composed as transformations. -/
abbrev DiscPair (g : ℕ) : Type :=
  SemidirectProduct (DiscFree g) (MulAut (DiscFree g)) (MonoidHom.id _)

/-- The inclusion of the generators of the surface. -/
def incl : FreeGroup (Fin g ⊕ Fin g) →* DiscFree g := FreeGroup.map some

/-- The loop round the second disc. -/
def disc : DiscFree g := FreeGroup.of none

/-- Forgetting the second disc. -/
def forget : DiscFree g →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift fun o => o.elim 1 FreeGroup.of

/-- Forgetting the first disc: the loop round the second becomes the inverse of the word. -/
def merge : DiscFree g →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift fun o => o.elim (surfaceRelator g)⁻¹ FreeGroup.of

/-- The exponent of the loop round the second disc. -/
def discExp : DiscFree g →* Multiplicative ℤ :=
  FreeGroup.lift fun o => o.elim (Multiplicative.ofAdd 1) fun _ => 1

@[simp] theorem forget_disc : forget (disc : DiscFree g) = 1 := by simp [forget, disc]

@[simp] theorem merge_disc : merge (disc : DiscFree g) = (surfaceRelator g)⁻¹ := by
  simp [merge, disc]

@[simp] theorem discExp_disc : discExp (disc : DiscFree g) = Multiplicative.ofAdd 1 := by
  simp [discExp, disc]

@[simp] theorem incl_of (x : Fin g ⊕ Fin g) :
    incl (FreeGroup.of x) = (FreeGroup.of (some x) : DiscFree g) := by
  simp [incl]

@[simp] theorem forget_incl (v : FreeGroup (Fin g ⊕ Fin g)) : forget (incl v) = v := by
  have h : forget.comp incl = MonoidHom.id (FreeGroup (Fin g ⊕ Fin g)) :=
    FreeGroup.ext_hom _ _ fun x => by simp [forget]
  exact DFunLike.congr_fun h v

@[simp] theorem merge_incl (v : FreeGroup (Fin g ⊕ Fin g)) : merge (incl v) = v := by
  have h : merge.comp incl = MonoidHom.id (FreeGroup (Fin g ⊕ Fin g)) :=
    FreeGroup.ext_hom _ _ fun x => by simp [merge]
  exact DFunLike.congr_fun h v

@[simp] theorem discExp_incl (v : FreeGroup (Fin g ⊕ Fin g)) : discExp (incl v) = 1 := by
  have h : discExp.comp incl = (1 : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ) :=
    FreeGroup.ext_hom _ _ fun x => by simp [discExp]
  exact DFunLike.congr_fun h v

/-- Homomorphisms out of the free group with a disc agree when they agree on the surface and on
the loop round the disc. -/
theorem hom_ext {G : Type*} [Monoid G] {f f' : DiscFree g →* G}
    (h : ∀ v, f (incl v) = f' (incl v)) (h₀ : f disc = f' disc) : f = f' :=
  FreeGroup.ext_hom _ _ fun o => by
    cases o with
    | none => exact h₀
    | some x => simpa using h (FreeGroup.of x)

variable (g) in
/-- The group of the pairs `(u, φ)` with `φ (R c) = R c` and `φ c = u⁻¹ c u`. -/
def discGroup : Subgroup (DiscPair g) where
  carrier := {x | x.right (incl (surfaceRelator g) * disc) = incl (surfaceRelator g) * disc ∧
    x.right disc = x.left⁻¹ * disc * x.left}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [SemidirectProduct.mul_right, MulAut.mul_apply, hy.1, hx.1]
    · rw [SemidirectProduct.mul_right, MulAut.mul_apply, hy.2, map_mul, map_mul, map_inv, hx.2,
        SemidirectProduct.mul_left, MonoidHom.id_apply]
      group
  inv_mem' {x} hx := by
    refine ⟨?_, ?_⟩
    · rw [SemidirectProduct.inv_right, MulAut.inv_apply, MulEquiv.symm_apply_eq, hx.1]
    · rw [SemidirectProduct.inv_right, MulAut.inv_apply, MulEquiv.symm_apply_eq,
        SemidirectProduct.inv_left, MonoidHom.id_apply, map_mul, map_mul, map_inv,
        MulAut.apply_inv_self, hx.2]
      group

/-- The endomorphism induced by forgetting the second disc. -/
def forgetEnd (x : DiscPair g) : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  forget.comp (x.right.toMonoidHom.comp incl)

theorem forgetEnd_apply (x : DiscPair g) (v : FreeGroup (Fin g ⊕ Fin g)) :
    forgetEnd x v = forget (x.right (incl v)) := rfl

/-- Forgetting the second disc intertwines a pair with its endomorphism. -/
theorem forget_right {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscFree g) :
    forget (x.right y) = forgetEnd x (forget y) := by
  have h : forget.comp x.right.toMonoidHom = (forgetEnd x).comp forget := by
    refine hom_ext (fun v => ?_) ?_
    · simp [forgetEnd_apply]
    · simp [hx.2]
  exact DFunLike.congr_fun h y

/-- The endomorphism of a product of pairs, after forgetting the second disc. -/
theorem forgetEnd_mul {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscPair g)
    (v : FreeGroup (Fin g ⊕ Fin g)) : forgetEnd (x * y) v = forgetEnd x (forgetEnd y v) := by
  rw [forgetEnd_apply, SemidirectProduct.mul_right, MulAut.mul_apply, forget_right hx]
  rfl

@[simp] theorem forgetEnd_one (v : FreeGroup (Fin g ⊕ Fin g)) :
    forgetEnd (1 : DiscPair g) v = v := by
  simp [forgetEnd_apply]

/-- The automorphism induced by forgetting the second disc. -/
def forgetAut (x : discGroup g) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  (forgetEnd (x : DiscPair g)).toMulEquiv (forgetEnd ((x⁻¹ : discGroup g) : DiscPair g))
    (MonoidHom.ext fun v => by
      rw [MonoidHom.comp_apply, ← forgetEnd_mul (x⁻¹).2, Subgroup.coe_inv, inv_mul_cancel,
        forgetEnd_one, MonoidHom.id_apply])
    (MonoidHom.ext fun v => by
      rw [MonoidHom.comp_apply, ← forgetEnd_mul x.2, Subgroup.coe_inv, mul_inv_cancel,
        forgetEnd_one, MonoidHom.id_apply])

@[simp] theorem forgetAut_apply (x : discGroup g) (v : FreeGroup (Fin g ⊕ Fin g)) :
    forgetAut x v = forgetEnd (x : DiscPair g) v := rfl

/-- Forgetting the second disc lands in the stabiliser of the word. -/
theorem forgetAut_mem (x : discGroup g) : forgetAut x ∈ wordStabilizer g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, forgetAut_apply]
  have h := congrArg forget x.2.1
  rw [forget_right x.2] at h
  simpa using h

variable (g) in
/-- Forgetting the second disc, to the stabiliser of the word. -/
def forgetHom : discGroup g →* wordStabilizer g where
  toFun x := ⟨forgetAut x, forgetAut_mem x⟩
  map_one' := Subtype.ext (MulEquiv.ext fun v => by simp)
  map_mul' x y := Subtype.ext (MulEquiv.ext fun v => by simp [forgetEnd_mul x.2])

@[simp] theorem forgetHom_apply (x : discGroup g) (v : FreeGroup (Fin g ⊕ Fin g)) :
    (forgetHom g x : MulAut _) v = forgetEnd (x : DiscPair g) v := rfl

/-- A pair as a transformation: `y ↦ u φ(y) u⁻¹`. -/
def discAction : DiscPair g →* MulAut (DiscFree g) where
  toFun x := MulAut.conj x.left * x.right
  map_one' := by simp
  map_mul' x y := MulEquiv.ext fun v => by simp [mul_assoc]

theorem discAction_apply (x : DiscPair g) (y : DiscFree g) :
    discAction x y = x.left * x.right y * x.left⁻¹ := rfl

/-- The transformation of a pair of the group fixes the loop round the second disc. -/
theorem discAction_disc {x : DiscPair g} (hx : x ∈ discGroup g) : discAction x disc = disc := by
  rw [discAction_apply, hx.2]; group

/-- The endomorphism induced by forgetting the first disc. -/
def mergeEnd (x : DiscPair g) : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  merge.comp ((discAction x).toMonoidHom.comp incl)

theorem mergeEnd_apply (x : DiscPair g) (v : FreeGroup (Fin g ⊕ Fin g)) :
    mergeEnd x v = merge (discAction x (incl v)) := rfl

/-- The endomorphism after forgetting the first disc fixes the word. -/
theorem mergeEnd_relator {x : DiscPair g} (hx : x ∈ discGroup g) :
    mergeEnd x (surfaceRelator g) = surfaceRelator g := by
  have h : x.right (incl (surfaceRelator g)) =
      incl (surfaceRelator g) * disc * (x.left⁻¹ * disc * x.left)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hx.2, ← map_mul, hx.1]
  rw [mergeEnd_apply, discAction_apply, h]
  simp only [map_mul, map_inv, merge_incl, merge_disc]
  group

/-- Forgetting the first disc intertwines a pair with its endomorphism. -/
theorem merge_discAction {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscFree g) :
    merge (discAction x y) = mergeEnd x (merge y) := by
  have h : merge.comp (discAction x).toMonoidHom = (mergeEnd x).comp merge := by
    refine hom_ext (fun v => ?_) ?_
    · simp [mergeEnd_apply]
    · simp [discAction_disc hx, mergeEnd_relator hx]
  exact DFunLike.congr_fun h y

/-- The endomorphism of a product of pairs, after forgetting the first disc. -/
theorem mergeEnd_mul {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscPair g)
    (v : FreeGroup (Fin g ⊕ Fin g)) : mergeEnd (x * y) v = mergeEnd x (mergeEnd y v) := by
  rw [mergeEnd_apply, map_mul, MulAut.mul_apply, merge_discAction hx]
  rfl

@[simp] theorem mergeEnd_one (v : FreeGroup (Fin g ⊕ Fin g)) :
    mergeEnd (1 : DiscPair g) v = v := by
  simp [mergeEnd_apply]

/-- The automorphism induced by forgetting the first disc. -/
def mergeAut (x : discGroup g) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  (mergeEnd (x : DiscPair g)).toMulEquiv (mergeEnd ((x⁻¹ : discGroup g) : DiscPair g))
    (MonoidHom.ext fun v => by
      rw [MonoidHom.comp_apply, ← mergeEnd_mul (x⁻¹).2, Subgroup.coe_inv, inv_mul_cancel,
        mergeEnd_one, MonoidHom.id_apply])
    (MonoidHom.ext fun v => by
      rw [MonoidHom.comp_apply, ← mergeEnd_mul x.2, Subgroup.coe_inv, mul_inv_cancel,
        mergeEnd_one, MonoidHom.id_apply])

variable (g) in
/-- Forgetting the first disc, to the stabiliser of the word. -/
def mergeHom : discGroup g →* wordStabilizer g where
  toFun x := ⟨mergeAut x, mergeEnd_relator x.2⟩
  map_one' := Subtype.ext (MulEquiv.ext fun v => mergeEnd_one v)
  map_mul' x _ := Subtype.ext (MulEquiv.ext fun v => mergeEnd_mul x.2 _ v)

@[simp] theorem mergeHom_apply (x : discGroup g) (v : FreeGroup (Fin g ⊕ Fin g)) :
    (mergeHom g x : MulAut _) v = mergeEnd (x : DiscPair g) v := rfl

/-- Forgetting either disc gives the same element of the closed surface group. -/
theorem mk_merge (y : DiscFree g) :
    (QuotientGroup.mk (merge y) : FreeGroup (Fin g ⊕ Fin g) ⧸
        Subgroup.normalClosure {surfaceRelator g}) = QuotientGroup.mk (forget y) := by
  have h : (QuotientGroup.mk' (Subgroup.normalClosure {surfaceRelator g})).comp merge =
      (QuotientGroup.mk' (Subgroup.normalClosure {surfaceRelator g})).comp forget := by
    refine hom_ext (fun v => by simp) ?_
    simp only [MonoidHom.comp_apply, merge_disc, forget_disc, map_one, map_inv,
      QuotientGroup.mk'_apply]
    rw [inv_eq_one, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure rfl
  exact DFunLike.congr_fun h y

/-- The element of the surface group by which a pair pushes. -/
def pushPart (x : DiscPair g) : FreeGroup (Fin g ⊕ Fin g) := forget x.left

/-- The exponent of a pair. -/
def discIndex (x : DiscPair g) : ℤ := (discExp x.left).toAdd

/-- The action on exponent vectors, after forgetting the second disc, keeps the form. -/
theorem form_forgetEnd {x : DiscPair g} (hx : x ∈ discGroup g)
    (v w : FreeGroup (Fin g ⊕ Fin g)) :
    form (expo (forgetEnd x v)) (expo (forgetEnd x w)) = form (expo v) (expo w) := by
  rw [Surface.Johnson.expo_map (forgetEnd x) v, Surface.Johnson.expo_map (forgetEnd x) w]
  exact Johnson.form_linMap (forgetEnd x) (forgetAut_mem ⟨x, hx⟩) _ _

/-- The pushing element of a product. -/
theorem pushPart_mul {x : DiscPair g} (hx : x ∈ discGroup g) (y : DiscPair g) :
    pushPart (x * y) = pushPart x * forgetEnd x (pushPart y) := by
  simp [pushPart, forget_right hx]

/-- The condition that the exponent of the loop round the second disc in the image of a loop is
the intersection number of the image with the pushing element. -/
def HasFormExponent (x : DiscPair g) : Prop :=
  ∀ v, (discExp (x.right (incl v))).toAdd = form (expo (forgetEnd x v)) (expo (pushPart x))

/-- The exponent of the image of any element, under that condition. -/
theorem discExp_right {x : DiscPair g} (hx : x ∈ discGroup g) (hx' : HasFormExponent x)
    (y : DiscFree g) : (discExp (x.right y)).toAdd =
      (discExp y).toAdd + form (expo (forgetEnd x (forget y))) (expo (pushPart x)) := by
  induction y using FreeGroup.induction_on with
  | C1 => simp
  | of o =>
    cases o with
    | none =>
      change (discExp (x.right disc)).toAdd = (discExp disc).toAdd +
        form (expo (forgetEnd x (forget disc))) _
      simp [hx.2]
    | some v =>
      rw [← incl_of, hx', forget_incl, discExp_incl]
      simp
  | inv_of o ih =>
    simp only [map_inv, toAdd_inv, Surface.Johnson.expo_inv, map_neg, LinearMap.neg_apply] at ih ⊢
    rw [ih]; ring
  | mul a b ha hb =>
    simp only [map_mul, toAdd_mul, Surface.Johnson.expo_mul, map_add, LinearMap.add_apply]
    rw [ha, hb]; ring

/-- The exponent of a product. -/
theorem discIndex_mul {x : DiscPair g} (hx : x ∈ discGroup g) (hx' : HasFormExponent x)
    (y : DiscPair g) : discIndex (x * y) = discIndex x + discIndex y +
      form (expo (forgetEnd x (pushPart y))) (expo (pushPart x)) := by
  simp only [discIndex, SemidirectProduct.mul_left, MonoidHom.id_apply, map_mul, toAdd_mul,
    discExp_right hx hx', pushPart]
  ring

variable (g) in
/-- The pairs of two discs whose exponents are given by the form. -/
def formGroup : Subgroup (DiscPair g) where
  carrier := {x | x ∈ discGroup g ∧ HasFormExponent x}
  one_mem' := ⟨one_mem _, fun v => by simp [pushPart]⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, fun v => by
    rw [SemidirectProduct.mul_right, MulAut.mul_apply, discExp_right hx.1 hx.2, hy.2 v,
      forget_right hy.1, forget_incl, forgetEnd_mul hx.1, pushPart_mul hx.1,
      Surface.Johnson.expo_mul, map_add, form_forgetEnd hx.1]
    ring⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, fun v => by
    have h := discExp_right hx.1 hx.2 (x⁻¹.right (incl v))
    rw [← forgetEnd_apply, ← forgetEnd_mul hx.1, mul_inv_cancel, forgetEnd_one,
      SemidirectProduct.inv_right, MulAut.apply_inv_self, discExp_incl, toAdd_one] at h
    have hp := pushPart_mul hx.1 x⁻¹
    rw [mul_inv_cancel] at hp
    have hp' : expo (pushPart x) + expo (forgetEnd x (pushPart x⁻¹)) = 0 := by
      rw [← Surface.Johnson.expo_mul, ← hp]; simp [pushPart]
    have hv : form (expo v) (expo (pushPart x)) =
        -form (expo (forgetEnd x⁻¹ v)) (expo (pushPart x⁻¹)) := by
      rw [← form_forgetEnd hx.1 (forgetEnd x⁻¹ v) (pushPart x⁻¹), ← forgetEnd_mul hx.1,
        mul_inv_cancel, forgetEnd_one, eq_neg_of_add_eq_zero_left hp', map_neg]
    rw [hv] at h
    rw [SemidirectProduct.inv_right]
    linarith⟩

end StableMappingClass.Kappa
