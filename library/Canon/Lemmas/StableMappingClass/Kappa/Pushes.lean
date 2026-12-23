/-
Pushes of a disc along the loops of a surface, as automorphisms of a free group.
-/
import Canon.Lemmas.StableMappingClass.Kappa.TwoDisc

/-!
# Pushing a disc along loops

The pairs of two discs whose exponents are given by the form map onto the semidirect product of
`F` by the stabiliser of the surface word: the stabiliser lifts by fixing the second disc, and
two explicit pairs push that disc along loops generating the last handle, which the exchanges of
neighbouring handles carry to all the others.

## Main results

* `StableMappingClass.Kappa.bundleHom`: the map to the semidirect product.
* `StableMappingClass.Kappa.surjective_bundleHom`: it is onto.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer form expo genA genB)

noncomputable section

namespace StableMappingClass.Kappa

variable {g n : ℕ}

/-- An automorphism of the surface group as one that fixes the loop round the second disc. -/
def extendEnd (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) : DiscFree g →* DiscFree g :=
  FreeGroup.lift fun o => o.elim disc fun v => incl (θ (FreeGroup.of v))

theorem extendEnd_incl (θ : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (v : FreeGroup (Fin g ⊕ Fin g)) : extendEnd θ (incl v) = incl (θ v) := by
  have h : (extendEnd θ).comp incl = incl.comp θ.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun x => by simp [extendEnd]
  exact DFunLike.congr_fun h v

theorem extendEnd_disc (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    extendEnd θ disc = disc := by
  simp [extendEnd, disc]

variable (g) in
/-- Extending automorphisms of the surface group by fixing the loop round the second disc. -/
def extendAut : MulAut (FreeGroup (Fin g ⊕ Fin g)) →* MulAut (DiscFree g) where
  toFun θ := (extendEnd θ).toMulEquiv (extendEnd θ⁻¹)
    (hom_ext (fun v => by simp [extendEnd_incl]) (by simp [extendEnd_disc]))
    (hom_ext (fun v => by simp [extendEnd_incl]) (by simp [extendEnd_disc]))
  map_one' := MulEquiv.toMonoidHom_injective
    (hom_ext (fun v => extendEnd_incl 1 v) (extendEnd_disc 1))
  map_mul' θ η := MulEquiv.toMonoidHom_injective
    (hom_ext (fun v => by
      change extendEnd (θ * η) (incl v) = extendEnd θ (extendEnd η (incl v))
      simp [extendEnd_incl])
      (by
        change extendEnd (θ * η) disc = extendEnd θ (extendEnd η disc)
        simp [extendEnd_disc]))

@[simp] theorem extendAut_incl (θ : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (v : FreeGroup (Fin g ⊕ Fin g)) : extendAut g θ (incl v) = incl (θ v) :=
  extendEnd_incl θ v

@[simp] theorem extendAut_disc (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    extendAut g θ disc = disc :=
  extendEnd_disc θ

/-- A pair that extends an automorphism of the word lies in the form group. -/
theorem inr_extendAut_mem (θ : wordStabilizer g) :
    (SemidirectProduct.inr (extendAut g θ) : DiscPair g) ∈ formGroup g := by
  have h : (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) = surfaceRelator g := θ.2
  exact ⟨⟨by simp [h], by simp⟩, fun v => by simp [pushPart]⟩

/-- The section of forgetting the second disc on the stabiliser of the word. -/
def extendHom (g : ℕ) : wordStabilizer g →* formGroup g where
  toFun θ := ⟨SemidirectProduct.inr (extendAut g θ), inr_extendAut_mem θ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' θ η := Subtype.ext (by simp)

/-- It is enough to test the exponent condition on generators. -/
theorem hasFormExponent_of_generators {x : DiscPair g}
    (h : ∀ v, (discExp (x.right (FreeGroup.of (some v)))).toAdd =
      form (expo (forgetEnd x (FreeGroup.of v))) (expo (pushPart x))) : HasFormExponent x := by
  intro v
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of v => simpa using h v
  | inv_of v ih =>
    simp only [map_inv, toAdd_inv, Surface.Johnson.expo_inv, map_neg, LinearMap.neg_apply] at ih ⊢
    rw [ih]
  | mul a b ha hb =>
    simp only [map_mul, toAdd_mul, Surface.Johnson.expo_mul, map_add, LinearMap.add_apply]
    rw [ha, hb]

/-- The semidirect product of the surface group with boundary by the stabiliser of the word. -/
abbrev FreeBundle (g : ℕ) : Type :=
  SemidirectProduct (FreeGroup (Fin g ⊕ Fin g)) (wordStabilizer g) (wordStabilizer g).subtype

/-- The inclusion of the pairs with exponents given by the form in the group of two discs. -/
def toDisc (g : ℕ) : formGroup g →* discGroup g := Subgroup.inclusion fun _ hx => hx.1

@[simp] theorem coe_toDisc (x : formGroup g) : (toDisc g x : DiscPair g) = x := rfl

variable (g) in
/-- The map of the form group to the semidirect product: the pushing element and the
automorphism. -/
def bundleHom : formGroup g →* FreeBundle g where
  toFun x := ⟨pushPart (x : DiscPair g), forgetHom g (toDisc g x)⟩
  map_one' := by ext : 1 <;> simp [pushPart]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ ?_
    · simp only [SemidirectProduct.mul_left, Subgroup.coe_mul]
      rw [pushPart_mul x.2.1]
      rfl
    · simp [map_mul]

@[simp] theorem bundleHom_left (x : formGroup g) :
    (bundleHom g x).left = pushPart (x : DiscPair g) := rfl

@[simp] theorem bundleHom_right (x : formGroup g) :
    (bundleHom g x).right = forgetHom g (toDisc g x) := rfl

/-- The section over the stabiliser. -/
theorem bundleHom_extendHom (θ : wordStabilizer g) :
    bundleHom g (extendHom g θ) = SemidirectProduct.inr θ := by
  refine SemidirectProduct.ext ?_ (Subtype.ext (MulEquiv.ext fun v => ?_))
  · simp [extendHom, pushPart]
  · simp [extendHom, forgetEnd_apply]

/-- The images that push the second disc along the inverse of the last `b`. -/
def pushImageB : Option (Fin (n + 1) ⊕ Fin (n + 1)) → DiscFree (n + 1)
  | none => ((incl (genB (Fin.last n)))⁻¹ * disc)⁻¹ * disc *
      ((incl (genB (Fin.last n)))⁻¹ * disc)
  | some (.inl i) => if i = Fin.last n then incl (genA i) * disc else incl (genA i)
  | some (.inr i) => if i = Fin.last n then disc⁻¹ * incl (genB i) * disc else incl (genB i)

/-- The images that undo the push along the inverse of the last `b`. -/
def unpushImageB : Option (Fin (n + 1) ⊕ Fin (n + 1)) → DiscFree (n + 1)
  | none => (incl (genB (Fin.last n)))⁻¹ * disc * incl (genB (Fin.last n))
  | some (.inl i) => if i = Fin.last n then
      incl (genA i) * (incl (genB i))⁻¹ * disc⁻¹ * incl (genB i) else incl (genA i)
  | some (.inr i) => if i = Fin.last n then
      (incl (genB i))⁻¹ * disc * incl (genB i) * disc⁻¹ * incl (genB i) else incl (genB i)

/-- The images that push the second disc along the inverse of the product of the last `b`, `a`. -/
def pushImageAB : Option (Fin (n + 1) ⊕ Fin (n + 1)) → DiscFree (n + 1)
  | none => ((incl (genA (Fin.last n)))⁻¹ * (incl (genB (Fin.last n)))⁻¹ * disc)⁻¹ * disc *
      ((incl (genA (Fin.last n)))⁻¹ * (incl (genB (Fin.last n)))⁻¹ * disc)
  | some (.inl i) => if i = Fin.last n then incl (genA i) * disc else incl (genA i)
  | some (.inr i) => if i = Fin.last n then disc⁻¹ * incl (genB i) else incl (genB i)

/-- The images that undo the push along the inverse of the product of the last `b`, `a`. -/
def unpushImageAB : Option (Fin (n + 1) ⊕ Fin (n + 1)) → DiscFree (n + 1)
  | none => (incl (genA (Fin.last n)))⁻¹ * (incl (genB (Fin.last n)))⁻¹ * disc *
      incl (genB (Fin.last n)) * incl (genA (Fin.last n))
  | some (.inl i) => if i = Fin.last n then
      (incl (genB i))⁻¹ * disc⁻¹ * incl (genB i) * incl (genA i) else incl (genA i)
  | some (.inr i) => if i = Fin.last n then
      (incl (genA i))⁻¹ * (incl (genB i))⁻¹ * disc * incl (genB i) * incl (genA i) *
        incl (genB i) else incl (genB i)

/-- The push along the inverse of the last `b`. -/
def pushAutB (n : ℕ) : MulAut (DiscFree (n + 1)) :=
  (FreeGroup.lift pushImageB).toMulEquiv (FreeGroup.lift unpushImageB)
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with _ | i | i
      · simp [pushImageB, unpushImageB, disc, incl_of, mul_assoc]
      all_goals by_cases h : i = Fin.last n <;>
        simp [pushImageB, unpushImageB, disc, incl_of, mul_assoc, h])
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with _ | i | i
      · simp [pushImageB, unpushImageB, disc, incl_of, mul_assoc]
      all_goals by_cases h : i = Fin.last n <;>
        simp [pushImageB, unpushImageB, disc, incl_of, mul_assoc, h])

/-- The push along the inverse of the product of the last `b` and `a`. -/
def pushAutAB (n : ℕ) : MulAut (DiscFree (n + 1)) :=
  (FreeGroup.lift pushImageAB).toMulEquiv (FreeGroup.lift unpushImageAB)
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with _ | i | i
      · simp [pushImageAB, unpushImageAB, disc, incl_of, mul_assoc]
      all_goals by_cases h : i = Fin.last n <;>
        simp [pushImageAB, unpushImageAB, disc, incl_of, mul_assoc, h])
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with _ | i | i
      · simp [pushImageAB, unpushImageAB, disc, incl_of, mul_assoc]
      all_goals by_cases h : i = Fin.last n <;>
        simp [pushImageAB, unpushImageAB, disc, incl_of, mul_assoc, h])

@[simp] theorem pushAutB_of (o : Option (Fin (n + 1) ⊕ Fin (n + 1))) :
    pushAutB n (FreeGroup.of o) = pushImageB o :=
  FreeGroup.lift_apply_of

@[simp] theorem pushAutAB_of (o : Option (Fin (n + 1) ⊕ Fin (n + 1))) :
    pushAutAB n (FreeGroup.of o) = pushImageAB o :=
  FreeGroup.lift_apply_of

/-- The word of a surface of genus `n + 1` ends with the commutator of the last handle. -/
theorem surfaceRelator_last (n : ℕ) : surfaceRelator (n + 1) =
    (List.ofFn fun i : Fin n => ⁅genA (g := n + 1) i.castSucc, genB i.castSucc⁆).prod *
      ⁅genA (Fin.last n), genB (Fin.last n)⁆ := by
  rw [surfaceRelator]
  simp only [← commutatorElement_def]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

/-- An endomorphism that fixes the handles before the last one and keeps the commutator of the
last handle times the disc fixes the word times the disc. -/
theorem map_relator_disc (f : DiscFree (n + 1) →* DiscFree (n + 1))
    (hA : ∀ i, i ≠ Fin.last n → f (incl (genA i)) = incl (genA i))
    (hB : ∀ i, i ≠ Fin.last n → f (incl (genB i)) = incl (genB i))
    (h : f (incl ⁅genA (Fin.last n), genB (Fin.last n)⁆ * disc) =
      incl ⁅genA (Fin.last n), genB (Fin.last n)⁆ * disc) :
    f (incl (surfaceRelator (n + 1)) * disc) = incl (surfaceRelator (n + 1)) * disc := by
  have hP : f (incl (List.ofFn fun i : Fin n =>
      ⁅genA (g := n + 1) i.castSucc, genB i.castSucc⁆).prod) =
      incl (List.ofFn fun i : Fin n =>
        ⁅genA (g := n + 1) i.castSucc, genB i.castSucc⁆).prod := by
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
      hA _ (Fin.castSucc_ne_last _), hB _ (Fin.castSucc_ne_last _)]
  rw [surfaceRelator_last, map_mul incl, mul_assoc, map_mul f, hP, h]

/-- The pair that pushes along the inverse of the last `b`. -/
def pushPairB (n : ℕ) : DiscPair (n + 1) :=
  ⟨(incl (genB (Fin.last n)))⁻¹ * disc, pushAutB n⟩

/-- The pair that pushes along the inverse of the product of the last `b` and `a`. -/
def pushPairAB (n : ℕ) : DiscPair (n + 1) :=
  ⟨(incl (genA (Fin.last n)))⁻¹ * (incl (genB (Fin.last n)))⁻¹ * disc, pushAutAB n⟩

/-- The first push lies in the form group. -/
theorem pushPairB_mem (n : ℕ) : pushPairB n ∈ formGroup (n + 1) := by
  refine ⟨⟨map_relator_disc (pushAutB n).toMonoidHom
    (fun i hi => by simp [pushImageB, hi]) (fun i hi => by simp [pushImageB, hi])
    (by simp [pushImageB, commutatorElement_def, disc, incl_of, mul_assoc]), ?_⟩,
    hasFormExponent_of_generators fun v => ?_⟩
  · change pushAutB n (FreeGroup.of none) = _
    rw [pushAutB_of]; rfl
  · rcases v with i | i <;> by_cases h : i = Fin.last n <;>
      simp [pushPairB, pushImageB, forgetEnd_apply, forget, pushPart, disc, discExp, incl_of,
        Surface.Johnson.form_single, Surface.Johnson.J_entries, h]

/-- The second push lies in the form group. -/
theorem pushPairAB_mem (n : ℕ) : pushPairAB n ∈ formGroup (n + 1) := by
  refine ⟨⟨map_relator_disc (pushAutAB n).toMonoidHom
    (fun i hi => by simp [pushImageAB, hi]) (fun i hi => by simp [pushImageAB, hi])
    (by simp [pushImageAB, commutatorElement_def, disc, incl_of, mul_assoc]), ?_⟩,
    hasFormExponent_of_generators fun v => ?_⟩
  · change pushAutAB n (FreeGroup.of none) = _
    rw [pushAutAB_of]; rfl
  · rcases v with i | i <;> by_cases h : i = Fin.last n <;>
      simp [pushPairAB, pushImageAB, forgetEnd_apply, forget, pushPart, disc, discExp, incl_of,
        Surface.Johnson.form_single, Surface.Johnson.J_entries, h]

/-- The first push is a pure translation of the semidirect product. -/
theorem bundleHom_pushPairB (n : ℕ) : bundleHom (n + 1) ⟨_, pushPairB_mem n⟩ =
    SemidirectProduct.inl (genB (Fin.last n))⁻¹ := by
  refine SemidirectProduct.ext ?_ (Subtype.ext (MulEquiv.toMonoidHom_injective
    (FreeGroup.ext_hom _ _ fun v => ?_)))
  · simp [pushPairB, pushPart, forget, incl_of, disc]
  · rcases v with i | i <;> by_cases h : i = Fin.last n <;>
      simp [pushPairB, pushImageB, forgetEnd_apply, forget, disc, h]

/-- The second push is a pure translation of the semidirect product. -/
theorem bundleHom_pushPairAB (n : ℕ) : bundleHom (n + 1) ⟨_, pushPairAB_mem n⟩ =
    SemidirectProduct.inl ((genA (Fin.last n))⁻¹ * (genB (Fin.last n))⁻¹) := by
  refine SemidirectProduct.ext ?_ (Subtype.ext (MulEquiv.toMonoidHom_injective
    (FreeGroup.ext_hom _ _ fun v => ?_)))
  · simp [pushPairAB, pushPart, forget, incl_of, disc]
  · rcases v with i | i <;> by_cases h : i = Fin.last n <;>
      simp [pushPairAB, pushImageAB, forgetEnd_apply, forget, disc, h]

/-- **Surjectivity**: the form group maps onto the semidirect product. -/
theorem surjective_bundleHom (g : ℕ) : Function.Surjective (bundleHom g) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  let K : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    (bundleHom g).range.comap
      (SemidirectProduct.inl : FreeGroup (Fin g ⊕ Fin g) →* FreeBundle g)
  have hinr : ∀ θ : wordStabilizer g,
      (SemidirectProduct.inr θ : FreeBundle g) ∈ (bundleHom g).range := fun θ =>
    ⟨extendHom g θ, bundleHom_extendHom θ⟩
  have hK : ∀ v ∈ K, ∀ θ : wordStabilizer g, (θ : MulAut _) v ∈ K := by
    intro v hv θ
    change (SemidirectProduct.inl ((wordStabilizer g).subtype θ v) : FreeBundle g) ∈
      (bundleHom g).range
    rw [SemidirectProduct.inl_aut]
    exact mul_mem (mul_mem (hinr θ) hv) (hinr θ⁻¹)
  suffices hall : ∀ x : Fin g ⊕ Fin g, FreeGroup.of x ∈ K by
    have hK' : K = ⊤ := top_le_iff.1
      (FreeGroup.closure_range_of (Fin g ⊕ Fin g) ▸ (Subgroup.closure_le K).2
        (Set.range_subset_iff.2 hall))
    intro y _
    rw [← SemidirectProduct.inl_left_mul_inr_right y]
    exact mul_mem (show y.left ∈ K from hK' ▸ Subgroup.mem_top _) (hinr _)
  cases g with
  | zero => rintro (i | i) <;> exact i.elim0
  | succ n =>
    have hB : genB (Fin.last n) ∈ K := inv_mem_iff.1
      (show (genB (Fin.last n))⁻¹ ∈ K from ⟨_, bundleHom_pushPairB n⟩)
    have hA : genA (Fin.last n) ∈ K := by
      have h : (genA (Fin.last n))⁻¹ * (genB (Fin.last n))⁻¹ ∈ K := ⟨_, bundleHom_pushPairAB n⟩
      exact inv_mem_iff.1 ((mul_mem_cancel_right (inv_mem hB)).1 h)
    have hboth : ∀ i : Fin (n + 1), genA i ∈ K ∧ genB i ∈ K := by
      intro i
      induction i using Fin.reverseInduction with
      | last => exact ⟨hA, hB⟩
      | cast i ih =>
        obtain ⟨β, hAp, hBp, hAq, hBq, hne⟩ :=
          Surface.Johnson.exists_exchange (Fin.castSucc_lt_succ (i := i)).ne
        have hβ : β ∈ wordStabilizer (n + 1) := by
          refine Surface.Johnson.mem_wordStabilizer_of_adjacent i hne ?_
          rw [hAp, hBp, hAq, hBq]
          simp [commutatorElement_def, mul_assoc]
        exact ⟨hAq ▸ hK _ ih.1 ⟨β, hβ⟩, hBq ▸ hK _ ih.2 ⟨β, hβ⟩⟩
    rintro (i | i)
    · exact (hboth i).1
    · exact (hboth i).2

end StableMappingClass.Kappa
