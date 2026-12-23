/-
The Johnson homomorphism of the word Torelli group of a free group.
-/
import Canon.Lemmas.GroupTheory.JohnsonGenerators
import Canon.Lemmas.StableMappingClass.Johnson.ValueMap
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.Surface.JohnsonValue

/-!
# The Johnson homomorphism on the word Torelli group

For the standard form on exponent vectors, every element of the word Torelli group has one
Johnson value in `Λ³H`.  The value is the displacement of the automorphism modulo the term `2` of
the lower central series, read by `displacementOf`; so it is additive, equivariant under the
stabiliser of the word, surjective, and vanishes on the automorphisms that are trivial on the
generators modulo that term.

## Main definitions and results

* `StableMappingClass.Johnson.tau`: the homomorphism.
* `StableMappingClass.Johnson.displacementOf`: the displacement belonging to a value.
* `StableMappingClass.Johnson.tau_eq_ofAdd_iff`: the value read on the generators.
* `StableMappingClass.Johnson.mem_ker_tau_of_generators`: membership in the kernel.
* `StableMappingClass.Johnson.tau_conj`: equivariance.
* `StableMappingClass.Johnson.tau_surjective`: surjectivity.
-/

open scoped commutatorElement IsMulCommutative
open Surface (surfaceRelator IsJohnsonValue)
open Surface.Johnson (Homology SecondQuotient Values wordStabilizer form trilinear bracket val
  expo cls cls_commutator val_zero val_add val_zsmul val_comm form_single IsDisplacement)

noncomputable section

namespace StableMappingClass.Johnson

variable {g : ℕ}

/-- Every vector is the exponent vector of an element. -/
theorem exists_expo_eq (a : Homology g) : ∃ f : FreeGroup (Fin g ⊕ Fin g), expo f = a := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨1, Surface.Johnson.expo_one⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x * y, Surface.Johnson.expo_mul x y⟩
  | single x n =>
    refine ⟨FreeGroup.of x ^ n, ?_⟩
    simp [expo, map_zpow, toAdd_zpow, FreeGroup.exponentVector]

/-- The value group of the displacements determines a value by its group element. -/
theorem val_injective : Function.Injective (val (g := g)) := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext h)

/-- The bracket of a vector with itself vanishes. -/
theorem bracket_self (a : Homology g) : bracket a a = 0 := by
  obtain ⟨f, rfl⟩ := exists_expo_eq a
  exact val_injective ((cls_commutator f f).symm.trans
    (by rw [commutatorElement_self, map_one, val_zero]))

variable (g) in
/-- The bracket as a linear map on the exterior square. -/
def bracketTwo : ⋀[ℤ]^2 (Homology g) →ₗ[ℤ] Values g :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => bracket (v 0) (v 1)
      map_update_add' := fun v i a b => by fin_cases i <;> simp
      map_update_smul' := fun v i r a => by fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j hv hne => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | skip
        · simp only [Fin.zero_eta, Fin.mk_one] at hv ⊢
          rw [hv, bracket_self]
        · simp only [Fin.zero_eta, Fin.mk_one] at hv ⊢
          rw [hv, bracket_self] }

/-- A product of two vectors lies in the exterior square. -/
theorem ι_mul_ι_mem {M : Type*} [AddCommGroup M] [Module ℤ M] (a b : M) :
    ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b ∈ ⋀[ℤ]^2 M := by
  rw [ExteriorAlgebra.exteriorPower, pow_two]
  exact Submodule.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩

/-- The bracket of two vectors from their product. -/
@[simp] theorem bracketTwo_ι_mul_ι (a b : Homology g) :
    bracketTwo g ⟨_, ι_mul_ι_mem a b⟩ = bracket a b := by
  have h : (⟨_, ι_mul_ι_mem a b⟩ : ⋀[ℤ]^2 (Homology g)) =
      exteriorPower.ιMulti ℤ 2 ![a, b] := Subtype.ext (by
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply])
  rw [h, bracketTwo, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Contraction with a functional, from the exterior cube to the exterior square. -/
def contractThree (d : Module.Dual ℤ (Homology g)) :
    ⋀[ℤ]^3 (Homology g) →ₗ[ℤ] ⋀[ℤ]^2 (Homology g) :=
  ((CliffordAlgebra.contractLeft d).comp (⋀[ℤ]^3 (Homology g)).subtype).codRestrict _
    fun t => ExteriorAlgebra.contractLeft_mem d t.2

variable (g) in
/-- The displacement belonging to a value `t`: a class `y` goes to the bracket class of the
contraction of `t` with `ω(·, y)`. -/
def displacementOf : ⋀[ℤ]^3 (Homology g) →ₗ[ℤ] (Homology g →ₗ[ℤ] Values g) :=
  LinearMap.mk₂ ℤ (fun t y => bracketTwo g (contractThree (LinearMap.flip form y) t))
    (fun t t' y => by simp)
    (fun r t y => by simp)
    (fun t y y' => by
      rw [← map_add]
      refine congrArg _ (Subtype.ext ?_)
      simp [contractThree])
    (fun r t y => by
      rw [← map_smul]
      refine congrArg _ (Subtype.ext ?_)
      simp [contractThree])

/-- The displacement of a decomposable value is the trilinear map. -/
theorem displacementOf_ιMulti (u v w : Homology g) :
    displacementOf g (exteriorPower.ιMulti ℤ 3 ![u, v, w]) = trilinear u v w := by
  refine LinearMap.ext fun y => ?_
  have h : contractThree (LinearMap.flip form y) (exteriorPower.ιMulti ℤ 3 ![u, v, w]) =
      form u y • ⟨_, ι_mul_ι_mem v w⟩ + form v y • ⟨_, ι_mul_ι_mem w u⟩ +
        form w y • ⟨_, ι_mul_ι_mem u v⟩ := Subtype.ext (by
    simp only [contractThree, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe, Submodule.coe_add,
      SetLike.val_smul]
    rw [show ExteriorAlgebra.ιMulti ℤ 3 ![u, v, w] =
        ExteriorAlgebra.ι ℤ u * ExteriorAlgebra.ι ℤ v * ExteriorAlgebra.ι ℤ w by
      simp [ExteriorAlgebra.ιMulti_apply, mul_assoc], ExteriorAlgebra.contractLeft_ι_mul_ι_mul_ι]
    rfl)
  rw [displacementOf, LinearMap.mk₂_apply, h]
  simp only [map_add, map_zsmul, bracketTwo_ι_mul_ι, trilinear, LinearMap.add_apply,
    LinearMap.smulRight_apply]

/-- The class of a product of commutators is the bracket class of the sum of the wedges. -/
theorem cls_prod_commutator {n : ℕ} (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)) :
    cls (List.ofFn fun i => ⁅y i, z i⁆).prod =
      val (bracketTwo g (∑ i, ⟨_, ι_mul_ι_mem (expo (y i)) (expo (z i))⟩)) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil, map_one, Finset.univ_eq_empty, Finset.sum_empty,
      map_zero, val_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, map_mul, Fin.sum_univ_succ, map_add, val_add, ih,
      cls_commutator, bracketTwo_ι_mul_ι]

/-- An element of the exterior square is a sum of wedges of exponent vectors. -/
theorem exists_sum_wedge_expo (c : ⋀[ℤ]^2 (Homology g)) :
    ∃ (n : ℕ) (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)),
      ∑ i, (⟨_, ι_mul_ι_mem (expo (y i)) (expo (z i))⟩ : ⋀[ℤ]^2 (Homology g)) = c := by
  obtain ⟨c, hc⟩ := c
  suffices ∃ (n : ℕ) (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)),
      ∑ i, ExteriorAlgebra.ι ℤ (expo (y i)) * ExteriorAlgebra.ι ℤ (expo (z i)) = c by
    obtain ⟨n, y, z, h⟩ := this
    exact ⟨n, y, z, Subtype.ext (by simpa using h)⟩
  rw [ExteriorAlgebra.exteriorPower, pow_two] at hc
  induction hc using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨x, rfl⟩ := exists_expo_eq a
    obtain ⟨y, rfl⟩ := exists_expo_eq b
    exact ⟨1, ![x], ![y], by simp⟩
  | add a _ b _ ha hb =>
    obtain ⟨n, y, z, rfl⟩ := ha
    obtain ⟨m, y', z', rfl⟩ := hb
    refine ⟨n + m, Fin.append y y', Fin.append z z', ?_⟩
    rw [Fin.sum_univ_add]
    simp

/-- An automorphism has the value `t` for the standard form exactly when its displacement is that
of `t`. -/
theorem isJohnsonValue_iff {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    {t : ⋀[ℤ]^3 (Homology g)} :
    IsJohnsonValue expo form α t ↔ IsDisplacement α (displacementOf g t) := by
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨n, y, z, hy, hsum⟩ := h f
    have hc : cls (α f * f⁻¹) = val (displacementOf g t (expo f)) := by
      have h1 : cls (α f * f⁻¹) = cls (List.ofFn fun i => ⁅y i, z i⁆).prod := by
        refine mul_inv_eq_one.1 ?_
        rw [← map_inv, ← map_mul]
        exact (QuotientGroup.eq_one_iff _).2 hy
      rw [h1, cls_prod_commutator]
      refine congrArg val (congrArg (bracketTwo g) (Subtype.ext ?_))
      simp only [Submodule.coe_sum, contractThree, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.subtype_apply]
      exact hsum
    refine ⟨?_, by rw [← hc, map_mul, map_inv, inv_mul_cancel_right]⟩
    have hmem : α f * f⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
      have hp : (List.ofFn fun i => ⁅y i, z i⁆).prod ∈
          (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
        refine list_prod_mem fun b hb => ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have h1 := mul_mem (Subgroup.lowerCentralSeries_antitone _ one_le_two hy) hp
      rwa [inv_mul_cancel_right] at h1
    have h0 : expo (α f * f⁻¹) = 0 := (Surface.mem_lowerCentralSeries_one_iff
      (hF := FreeGroup.exponentVector (Fin g ⊕ Fin g)) Finsupp.basisSingleOne
      (fun x => by simp [FreeGroup.exponentVector]) _).1 hmem
    rwa [Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, ← sub_eq_add_neg, sub_eq_zero] at h0
  · obtain ⟨n, y, z, hsum⟩ := exists_sum_wedge_expo (contractThree (LinearMap.flip form (expo f)) t)
    refine ⟨n, y, z, (QuotientGroup.eq_one_iff _).1 ?_, ?_⟩
    · change cls (α f * f⁻¹ * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, map_inv, (h f).2, mul_inv_cancel_right, cls_prod_commutator,
        hsum]
      exact mul_inv_cancel _
    · have h' := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, contractThree, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.subtype_apply] at h'
      exact h'

/-- The standard form on basis vectors is the negative of the symplectic product. -/
theorem form_basis (p q : Fin g ⊕ Fin g) :
    form (Finsupp.basisSingleOne p) (Finsupp.basisSingleOne q) =
      (-1) * Surface.symplecticSum (Pi.single p 1) (Pi.single q 1) := by
  classical
  simp only [Finsupp.coe_basisSingleOne, form_single]
  rcases p with p | p <;> rcases q with q | q <;> rcases eq_or_ne q p with rfl | hne <;>
    simp [Matrix.J, Matrix.one_apply, Surface.symplecticSum, Pi.single_apply, *] <;> aesop

/-- Values are unique. -/
theorem isJohnsonValue_unique {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    {t t' : ⋀[ℤ]^3 (Homology g)} (h : IsJohnsonValue expo form α t)
    (h' : IsJohnsonValue expo form α t') : t = t' :=
  Surface.IsJohnsonValue.eq (hF := FreeGroup.exponentVector (Fin g ⊕ Fin g))
    Finsupp.basisSingleOne (fun x => by simp [FreeGroup.exponentVector]) (k := -1) rfl form_basis
    h h'

/-- Every element of the word Torelli group has a value. -/
theorem exists_isJohnsonValue (α : wordTorelli g) :
    ∃ t : ⋀[ℤ]^3 (Homology g),
      IsJohnsonValue expo form (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) t :=
  Surface.exists_isJohnsonValue (hF := FreeGroup.exponentVector (Fin g ⊕ Fin g))
    (θ := (α : MulAut (FreeGroup (Fin g ⊕ Fin g))).toMonoidHom)
    Finsupp.basisSingleOne (fun x => by simp [FreeGroup.exponentVector]) (k := -1) rfl form_basis
    (mem_wordTorelli_iff.1 α.2).2 (mem_wordTorelli_iff.1 α.2).1

variable (g) in
/-- **The Johnson homomorphism of the word Torelli group**, for the standard form. -/
def tau : wordTorelli g →* Multiplicative (⋀[ℤ]^3 (Homology g)) :=
  MonoidHom.mk' (fun α => Multiplicative.ofAdd (exists_isJohnsonValue α).choose) fun α β => by
    refine congrArg Multiplicative.ofAdd (isJohnsonValue_unique
      (exists_isJohnsonValue (α * β)).choose_spec (isJohnsonValue_iff.2 ?_))
    rw [map_add]
    exact (isJohnsonValue_iff.1 (exists_isJohnsonValue α).choose_spec).mul
      (isJohnsonValue_iff.1 (exists_isJohnsonValue β).choose_spec)

/-- The homomorphism gives the value. -/
theorem isJohnsonValue_tau (α : wordTorelli g) :
    IsJohnsonValue expo form (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (tau g α).toAdd :=
  (exists_isJohnsonValue α).choose_spec

/-- The homomorphism takes the value `t` exactly when the displacement is that of `t`. -/
theorem tau_eq_ofAdd_iff (α : wordTorelli g) (t : ⋀[ℤ]^3 (Homology g)) :
    tau g α = Multiplicative.ofAdd t ↔
      IsDisplacement (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (displacementOf g t) := by
  rw [← isJohnsonValue_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using isJohnsonValue_tau α
  · exact congrArg Multiplicative.ofAdd (isJohnsonValue_unique (isJohnsonValue_tau α) h)

/-- The value is read on the generators. -/
theorem tau_eq_ofAdd_of_generators (α : wordTorelli g) (t : ⋀[ℤ]^3 (Homology g))
    (h : ∀ x, cls ((α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (FreeGroup.of x)) =
      val (displacementOf g t (Finsupp.single x 1)) * cls (FreeGroup.of x)) :
    tau g α = Multiplicative.ofAdd t :=
  (tau_eq_ofAdd_iff α t).2 (Surface.Johnson.isDisplacement_of_generators fun x =>
    ⟨((mem_wordTorelli_iff.1 α.2).2 _).trans (Surface.Johnson.expo_of x), h x⟩)

/-- An automorphism whose displacement is a trilinear map has the wedge as its value. -/
theorem tau_eq_ofAdd_ιMulti (α : wordTorelli g) {u v w : Homology g}
    (h : IsDisplacement (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (trilinear u v w)) :
    tau g α = Multiplicative.ofAdd (exteriorPower.ιMulti ℤ 3 ![u, v, w]) :=
  (tau_eq_ofAdd_iff α _).2 (by rwa [displacementOf_ιMulti])

/-- It is enough to look at the generators for the kernel. -/
theorem mem_ker_tau_of_generators (α : wordTorelli g)
    (h : ∀ x, cls ((α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (FreeGroup.of x)) =
      cls (FreeGroup.of x)) : α ∈ (tau g).ker :=
  tau_eq_ofAdd_of_generators α 0 fun x =>
    (h x).trans (by rw [map_zero, LinearMap.zero_apply, val_zero, one_mul])

/-- The conjugate of an element of the word Torelli group by a stabiliser of the word. -/
abbrev conjTorelli (β : wordStabilizer g) (α : wordTorelli g) : wordTorelli g :=
  ⟨(β : MulAut (FreeGroup (Fin g ⊕ Fin g))) * α * (β : MulAut (FreeGroup (Fin g ⊕ Fin g)))⁻¹,
    conj_mem_wordTorelli β.2 α.2⟩

/-- **Equivariance.** -/
theorem tau_conj (β : wordStabilizer g) (α : wordTorelli g) :
    tau g (conjTorelli β α) = Multiplicative.ofAdd
      (exteriorPower.map 3 (homAction g β).toLinearMap (tau g α).toAdd) := by
  refine congrArg Multiplicative.ofAdd (isJohnsonValue_unique (isJohnsonValue_tau _) ?_)
  have h := isJohnsonValue_map (homAction g β).toLinearMap (k := 1) (Q' := form) rfl
    (fun a b => by
      rw [one_mul]
      exact form_linMap (β : MulAut (FreeGroup (Fin g ⊕ Fin g))).toMonoidHom β.2 a b)
    (isJohnsonValue_tau α)
  rw [one_smul] at h
  refine (Surface.isJohnsonValue_iff_of_mulEquiv (β : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (fun f => ?_) fun f => ?_).1 h
  · exact (homAction_expo _ f).symm
  · simp [MulAut.mul_apply]

/-- The kernel is preserved by conjugation with stabilisers of the word. -/
theorem conjTorelli_mem_ker_tau (β : wordStabilizer g) {α : wordTorelli g}
    (h : α ∈ (tau g).ker) : conjTorelli β α ∈ (tau g).ker := by
  rw [MonoidHom.mem_ker] at h ⊢
  rw [tau_conj, h, toAdd_one, map_zero, ofAdd_zero]

/-- **Surjectivity.** -/
theorem tau_surjective : Function.Surjective (tau g) := by
  classical
  let : LinearOrder (Fin g ⊕ Fin g) := linearOrderOfSTO WellOrderingRel
  suffices h : ∀ t, Multiplicative.ofAdd t ∈ (tau g).range from fun t => h t.toAdd
  intro t
  have ht : t ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti_family ℤ 3
      (Finsupp.basisSingleOne : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g)))) :=
    (exteriorPower.ιMulti_family_span_of_span ℤ (Module.Basis.span_eq _)).ge trivial
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i : Fin 3 → Fin g ⊕ Fin g, exteriorPower.ιMulti_family ℤ 3
        (Finsupp.basisSingleOne : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g)) s =
        exteriorPower.ιMulti ℤ 3 (fun j => Finsupp.single (i j) 1) := ⟨_, by
      rw [exteriorPower.ιMulti_family, Finsupp.coe_basisSingleOne]; rfl⟩
    have hr : Surface.Johnson.Reached (i 0) (i 1) (i 2) := Surface.Johnson.reached _ _ _
    obtain ⟨α, hα, hd⟩ := hr
    have hmem : α ∈ wordTorelli g := mem_wordTorelli_iff.2
      ⟨Subgroup.commutator_le_self _ hα, fun f => (hd f).1⟩
    refine ⟨⟨α, hmem⟩, ?_⟩
    rw [tau_eq_ofAdd_ιMulti ⟨α, hmem⟩ hd, hi]
    refine congrArg (fun v => Multiplicative.ofAdd (exteriorPower.ιMulti ℤ 3 v)) (funext fun j => ?_)
    fin_cases j <;> rfl
  | zero => exact one_mem _
  | add x y _ _ hx hy => exact mul_mem hx hy
  | smul n x _ hx => rw [ofAdd_zsmul]; exact zpow_mem hx n

end StableMappingClass.Johnson
