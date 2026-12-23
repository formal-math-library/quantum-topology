/-
The resolution of length two of a presented group with injective relation map.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.GroupHomology.FreeAction
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Presentations whose relation map is injective

A function on the generators of a presentation extends to the free group by the rule
`D (v w) = D v + v • D w`, and to the group as soon as it vanishes on the relators.  This gives
the exactness of the Fox sequence `k[G]^α → k[G]^ι → k[G] → k → 0` with no further argument.  If
the first map is injective, the sequence is a free resolution, so the homology vanishes above
degree two, and for relators among the commutators the second homology is free on the relators.
-/

universe u

open CategoryTheory Finsupp Rep

noncomputable section

namespace StableMappingClass.Fox

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {ι : Type u} (x : ι → G)

section Derivative

variable {A : Rep k G} (f : ι → A)

/-- The translation by a value followed by the action of a generator. -/
def genPerm (i : ι) : Equiv.Perm A where
  toFun v := A.ρ (x i) v + f i
  invFun v := A.ρ (x i)⁻¹ (v - f i)
  left_inv v := by simp
  right_inv v := by simp

/-- The affine action of the free group attached to values on the generators. -/
def affineAction : FreeGroup ι →* Equiv.Perm A := FreeGroup.lift (genPerm x f)

/-- The derivative of a word: the image of zero under the affine action. -/
def deriv (w : FreeGroup ι) : A := affineAction x f w 0

/-- The affine action has the action of the group as linear part and the derivative as
translation part. -/
theorem affineAction_apply (w : FreeGroup ι) (v : A) :
    affineAction x f w v = A.ρ (FreeGroup.lift x w) v + deriv x f w := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => simp [deriv]
  | of i => simp [deriv, affineAction, genPerm]
  | inv_of i _ =>
    have h : ∀ v, affineAction x f (FreeGroup.of i)⁻¹ v = A.ρ (x i)⁻¹ (v - f i) := fun v => by
      rw [map_inv, affineAction, FreeGroup.lift_apply_of]
      rfl
    rw [h, deriv, h, map_inv (FreeGroup.lift x), FreeGroup.lift_apply_of, ← map_add, zero_sub,
      sub_eq_add_neg]
  | mul a b ha hb =>
    have h : ∀ v, affineAction x f (a * b) v = affineAction x f a (affineAction x f b v) :=
      fun v => by rw [map_mul]; rfl
    have h0 : deriv x f (a * b) = A.ρ (FreeGroup.lift x a) (deriv x f b) + deriv x f a :=
      (h 0).trans (ha _)
    rw [h, hb, ha, h0, map_add, map_mul (FreeGroup.lift x), map_mul A.ρ, add_assoc]
    rfl

/-- The derivative of one. -/
@[simp]
theorem deriv_one : deriv x f 1 = 0 := by simp [deriv]

/-- The derivative of a generator. -/
@[simp]
theorem deriv_of (i : ι) : deriv x f (FreeGroup.of i) = f i := by
  simp [deriv, affineAction, genPerm]

/-- The rule for products. -/
theorem deriv_mul (a b : FreeGroup ι) :
    deriv x f (a * b) = deriv x f a + A.ρ (FreeGroup.lift x a) (deriv x f b) := by
  show affineAction x f (a * b) 0 = _
  rw [map_mul, Equiv.Perm.mul_apply, affineAction_apply x f a, add_comm]
  rfl

/-- The rule for inverses. -/
theorem deriv_inv (a : FreeGroup ι) :
    deriv x f a⁻¹ = -A.ρ (FreeGroup.lift x a)⁻¹ (deriv x f a) := by
  have h := deriv_mul x f a⁻¹ a
  rw [inv_mul_cancel, deriv_one, map_inv] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

/-- The derivative commutes with equivariant maps. -/
theorem hom_deriv {B : Rep k G} (φ : A ⟶ B) (w : FreeGroup ι) :
    φ.hom (deriv x f w) = deriv x (fun i => φ.hom (f i)) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i h => rw [deriv_inv, deriv_inv, map_neg, hom_comm_apply, h]
  | mul a b ha hb => rw [deriv_mul, deriv_mul, map_add, hom_comm_apply, ha, hb]

variable {α : Type u} (r : α → FreeGroup ι) (hx : Function.Surjective (FreeGroup.lift x))
  (hker : (FreeGroup.lift x).ker = Subgroup.normalClosure (Set.range r))

include hker hx in
/-- **Values that kill the relators extend to a crossed homomorphism of the group.** -/
theorem exists_crossedHom (hr : ∀ a, deriv x f (r a) = 0) :
    ∃ d : G → A, (∀ g h, d (g * h) = d g + A.ρ g (d h)) ∧ ∀ i, d (x i) = f i := by
  have hle : (FreeGroup.lift x).ker ≤ (affineAction x f).ker := by
    rw [hker]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨a, rfl⟩
    refine MonoidHom.mem_ker.2 (Equiv.ext fun v => ?_)
    have h1 : FreeGroup.lift x (r a) = 1 := by
      rw [← MonoidHom.mem_ker, hker]
      exact Subgroup.subset_normalClosure ⟨a, rfl⟩
    rw [affineAction_apply, hr, h1]
    simp
  have hwell : ∀ a b, FreeGroup.lift x a = FreeGroup.lift x b → deriv x f a = deriv x f b := by
    intro a b h
    have h1 : a⁻¹ * b ∈ (affineAction x f).ker := hle (by simp [MonoidHom.mem_ker, h])
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
    exact congrArg (fun σ => σ 0) h1
  obtain ⟨s, hs⟩ := hx.hasRightInverse
  refine ⟨fun g => deriv x f (s g), fun g h => ?_, fun i => ?_⟩
  · dsimp only
    rw [hwell (s (g * h)) (s g * s h) (by rw [map_mul, hs, hs, hs]), deriv_mul, hs]
  · refine (hwell _ (FreeGroup.of i) ?_).trans (deriv_of x f i)
    rw [hs, FreeGroup.lift_apply_of]

end Derivative

/-- The value of a map out of a free representation with given values on the points. -/
theorem freeLift_single {β γ : Type u} (f : β → (γ →₀ MonoidAlgebra k G)) (b : β) (g : G)
    (r : k) : (Rep.freeLift k G (Rep.free k G γ) f).hom (single b (.single g r)) =
      r • (Representation.free k G γ) g (f b) :=
  Representation.freeLift_single_single (Representation.free k G γ) b g r f

/-- A point of a free representation. -/
abbrev gen {β : Type u} (b : β) : β →₀ MonoidAlgebra k G := single b (.single 1 1)

/-- Over the integers the derivatives with the free generators as values form the free
differential of the Fox calculus. -/
theorem deriv_gen_apply {G ι : Type} [Group G] [DecidableEq ι] (x : ι → G) (w : FreeGroup ι)
    (j : ι) :
    (deriv (A := Rep.free ℤ G ι) x (fun i => gen i) w : ι →₀ MonoidAlgebra ℤ G) j =
      Alexander.foxRow (FreeGroup.lift x) w j := by
  have hρ : ∀ (g : G) (v : ι →₀ MonoidAlgebra ℤ G),
      (Representation.free ℤ G ι g v) j = MonoidAlgebra.single g 1 * v j := fun g v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, mul_add]
    | single i c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [Finsupp.single_add, map_add, Finsupp.add_apply, ha, hb, mul_add]
      | single h r => by_cases hij : i = j <;> simp [hij]
  induction w using FreeGroup.induction_on with
  | C1 => simp [Alexander.foxRow_one]
  | of i =>
    by_cases hij : i = j <;> simp [Alexander.foxRow_of, hij, MonoidAlgebra.one_def, Ne.symm]
  | inv_of i h => rw [deriv_inv, Alexander.foxRow_inv]; by_cases hij : i = j <;> simp [Alexander.foxRow_of, hij, Ne.symm]
  | mul a b ha hb => rw [deriv_mul, Alexander.foxRow_mul]; simp [← ha, ← hb, hρ]

variable (k) in
/-- The map from the generators: a generator goes to itself minus one. -/
def d₁ : Rep.free k G ι ⟶ Rep.free k G PUnit.{u + 1} :=
  Rep.freeLift k G _ fun i => single PUnit.unit (.single (x i) 1) - gen PUnit.unit

variable {α : Type u} (r : α → FreeGroup ι)

variable (k) in
/-- The map from the relators: a relator goes to its derivatives. -/
def d₂ : Rep.free k G α ⟶ Rep.free k G ι :=
  Rep.freeLift k G _ fun a => deriv (A := Rep.free k G ι) x (fun i => gen i) (r a)

/-- The map from the generators on a point. -/
theorem d₁_gen (i : ι) :
    (d₁ k x).hom (gen i) = single PUnit.unit (.single (x i) 1) - gen PUnit.unit := by
  rw [d₁, gen, freeLift_single]
  simp

/-- The map from the relators on a point. -/
theorem d₂_gen (a : α) :
    (d₂ k x r).hom (gen a) = deriv (A := Rep.free k G ι) x (fun i => gen i) (r a) := by
  rw [d₂, gen, freeLift_single]
  simp

/-- The image of the derivatives of a word is the word minus one. -/
theorem d₁_deriv (w : FreeGroup ι) :
    (d₁ k x).hom (deriv (A := Rep.free k G ι) x (fun i => gen i) w) =
      single PUnit.unit (.single (FreeGroup.lift x w) 1) - gen PUnit.unit := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => rw [deriv_of, d₁_gen, FreeGroup.lift_apply_of]
  | inv_of i h =>
    rw [deriv_inv, map_neg, hom_comm_apply, h, map_inv (FreeGroup.lift x),
      FreeGroup.lift_apply_of, map_sub]
    simp
  | mul a b ha hb =>
    rw [deriv_mul, map_add, hom_comm_apply, ha, hb, map_mul (FreeGroup.lift x), map_sub]
    simp

variable (hx : Function.Surjective (FreeGroup.lift x))
  (hker : (FreeGroup.lift x).ker = Subgroup.normalClosure (Set.range r))

include hker in
/-- The composite vanishes. -/
theorem d₂_d₁ : d₂ k x r ≫ d₁ k x = 0 := by
  refine free_ext k G _ _ _ fun a => ?_
  change (d₁ k x).hom ((d₂ k x r).hom (gen a)) = 0
  have h : FreeGroup.lift x (r a) = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.subset_normalClosure ⟨a, rfl⟩
  rw [d₂_gen, d₁_deriv, h, sub_self]

include hx hker in
/-- **Exactness at the generators.** -/
theorem exists_d₂_eq {v : ι →₀ MonoidAlgebra k G} (hv : (d₁ k x).hom v = 0) :
    ∃ b, (d₂ k x r).hom b = v := by
  let W : Submodule k (ι →₀ MonoidAlgebra k G) := LinearMap.range (d₂ k x r).hom.toLinearMap
  have hW : ∀ g, W ≤ W.comap ((Rep.free k G ι).ρ g) := by
    rintro g _ ⟨b, rfl⟩
    exact ⟨(Rep.free k G α).ρ g b, hom_comm_apply _ g b⟩
  let Q := Rep.quotient (Rep.free k G ι) W hW
  obtain ⟨d, hd, hdx⟩ := exists_crossedHom x (A := Q) (fun i => W.mkQ (gen i)) r hx hker fun a => by
    have h := hom_deriv x (A := Rep.free k G ι) (fun i => gen i) (B := Q)
      (Rep.ofHom ⟨W.mkQ, fun _ => rfl⟩) (r a)
    refine h.symm.trans ((Submodule.Quotient.mk_eq_zero W).2 ?_)
    exact ⟨gen a, d₂_gen x r a⟩
  let L : (PUnit.{u + 1} →₀ MonoidAlgebra k G) →ₗ[k] Q :=
    Finsupp.lsum k fun _ => (Finsupp.linearCombination k d) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hL : ∀ g, L (single PUnit.unit (.single g 1)) = d g := fun g => by simp [L]
  have key : L ∘ₗ (d₁ k x).hom.toLinearMap = W.mkQ := by
    refine Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    change L ((d₁ k x).hom (single i (.single g 1))) = W.mkQ (single i (.single g 1))
    have hg : (single i (.single g 1) : ι →₀ MonoidAlgebra k G) =
        (Rep.free k G ι).ρ g (gen i) := by simp
    rw [hg, hom_comm_apply, d₁_gen, map_sub, map_sub]
    have e1 : (Rep.free k G PUnit.{u + 1}).ρ g (single PUnit.unit (.single (x i) 1)) =
        single PUnit.unit (.single (g * x i) (1 : k)) := by simp
    have e2 : (Rep.free k G PUnit.{u + 1}).ρ g (gen PUnit.unit) =
        single PUnit.unit (.single g (1 : k)) := by simp
    rw [e1, e2, hL, hL, hd, hdx, add_sub_cancel_left]
    rfl
  have h := LinearMap.congr_fun key v
  rw [LinearMap.comp_apply] at h
  change L ((d₁ k x).hom v) = _ at h
  rw [hv, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero W).1 h.symm

include hx in
/-- **Exactness at the group ring.** -/
theorem exists_d₁_eq {v : PUnit.{u + 1} →₀ MonoidAlgebra k G}
    (hv : (Rep.freeLift k G (Rep.trivial k G k) fun _ : PUnit.{u + 1} => (1 : k)).hom v = 0) :
    ∃ b, (d₁ k x).hom b = v := by
  suffices h : ∀ v : PUnit.{u + 1} →₀ MonoidAlgebra k G, ∃ b, (d₁ k x).hom b = v -
      single PUnit.unit (.single 1
        ((Representation.freeLift (Representation.trivial k G k) fun _ : PUnit.{u + 1} =>
          (1 : k)) v)) by
    obtain ⟨b, hb⟩ := h v
    refine ⟨b, hb.trans ?_⟩
    rw [show (Representation.freeLift (Representation.trivial k G k)
      fun _ : PUnit.{u + 1} => (1 : k)) v = 0 from hv]
    simp
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, ha', hb', map_add, MonoidAlgebra.single_add, single_add]; abel⟩
  | single i c =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by
        rw [map_add, ha', hb', single_add, map_add, MonoidAlgebra.single_add, single_add]; abel⟩
    | single g c =>
      obtain ⟨w, rfl⟩ := hx g
      refine ⟨c • deriv (A := Rep.free k G ι) x (fun i => gen i) w, ?_⟩
      rw [map_smul, d₁_deriv, Representation.freeLift_single_single, smul_sub]
      simp

end StableMappingClass.Fox
