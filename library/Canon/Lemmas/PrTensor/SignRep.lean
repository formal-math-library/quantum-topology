/-
Representations of the group with two elements on vector spaces: a fusion category in the
presentable setting with two simple objects.
-/
import Mathlib.Algebra.Category.ModuleCat.Simple
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.GeneratorDuals

/-!
# Vector spaces with an involution

The group `ℤˣ` of units of the integers has the two elements `1` and `-1`. Its representations
on vector spaces over a field `k` (Mathlib's `Action (ModuleCat k) ℤˣ`) are the vector spaces
with an involution, the action of `-1`; the tensor product is the tensor product of vector
spaces with the tensor product of the involutions.

When `2 ≠ 0` in `k`, every representation is the direct sum of the eigenspaces of `-1` for the
eigenvalues `1` and `-1`. The category is then generated under small colimits by the two lines
`PrTensorLemmas.signLine` on which `-1` acts by the identity and by `-1`, the trivial and the
sign representation. The two lines are simple and not isomorphic, their linear Hom functors
preserve small colimits, and each of them is its own dual, so every compact projective object
has duals.

## Main results

* `PrTensorLemmas.preservesColimits_tensorLeft_action`,
  `PrTensorLemmas.preservesColimits_tensorRight_action`: the tensor product of representations
  of a monoid preserves small colimits in each variable.
* `PrTensorLemmas.simple_action_of_simple`, `PrTensorLemmas.bijective_algebraMap_end_unit_action`:
  a representation of a monoid on a simple vector space is simple, and the endomorphisms of the
  unit representation are the scalars.
* `PrTensorLemmas.isCompactProjective_action_of_retraction`: the linear Hom functor of a
  finite-dimensional representation of a monoid preserves small colimits when it is a retract,
  by a natural family of maps, of the Hom functor of the underlying vector space.
* `PrTensorLemmas.simple_signLine`, `PrTensorLemmas.isEmpty_iso_signLine`,
  `PrTensorLemmas.exists_iso_signLine_of_simple`: the two lines are, up to isomorphism, the
  simple representations of `ℤˣ`, and they are not isomorphic.
* `PrTensorLemmas.isCompactProjective_signLine`: the two lines have cocontinuous linear Hom
  functors.
* `PrTensorLemmas.nonempty_isColimit_cofan_signLine`: every representation is a coproduct of
  copies of the two lines.
* `PrTensorLemmas.hasEnoughCompactProjectives_action_units_int`,
  `PrTensorLemmas.isLocallyPresentable_action_units_int`.
* `PrTensorLemmas.nonempty_iso_signLine_tensor_signLine`: the tensor product of two lines is the
  trivial line when they are equal and the sign line otherwise; the tensor square of the sign
  representation is the trivial representation.
* `PrTensorLemmas.nonempty_hasRightDual_of_isCompactProjective_action_units_int`,
  `PrTensorLemmas.nonempty_hasLeftDual_of_isCompactProjective_action_units_int`: every compact
  projective representation of `ℤˣ` has a right dual and a left dual.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

/-! ### Representations of a monoid on vector spaces -/

section Monoid

variable (k : Type u) [Field k] (M : Type) [Monoid M]

/-- Tensoring on the left with a representation of a monoid preserves small colimits. -/
theorem preservesColimits_tensorLeft_action (X : Action (ModuleCat.{u} k) M) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) := by
  have h1 : PreservesColimitsOfSize.{u, u} (tensorLeft X.V) := inferInstance
  have h2 : PreservesColimitsOfSize.{u, u}
      (Action.forget (ModuleCat.{u} k) M ⋙ tensorLeft X.V) := inferInstance
  exact Action.preservesColimitsOfSize_of_preserves _ h2

/-- Tensoring on the right with a representation of a monoid preserves small colimits. -/
theorem preservesColimits_tensorRight_action (X : Action (ModuleCat.{u} k) M) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) := by
  have := preservesColimits_tensorLeft_action k M X
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- A representation of a monoid on a one-dimensional (more generally: simple) vector space is
a simple object. -/
theorem simple_action_of_simple (X : Action (ModuleCat.{u} k) M) [Simple X.V] : Simple X := by
  refine ⟨fun {Y} f _ => ?_⟩
  have hmono : Mono f.hom := (Action.forget (ModuleCat.{u} k) M).map_mono f
  have h1 : IsIso f ↔ IsIso f.hom :=
    ⟨fun h => (Action.forget (ModuleCat.{u} k) M).map_isIso f,
      fun h => Action.isIso_of_hom_isIso f⟩
  have h2 : f ≠ 0 ↔ f.hom ≠ 0 :=
    not_congr ⟨fun h => by rw [h]; rfl, fun h => Action.Hom.ext h⟩
  rw [h1, h2]
  exact Simple.mono_isIso_iff_nonzero f.hom

/-- The endomorphisms of the unit object of the category of representations of a monoid on
vector spaces are the scalars. -/
theorem bijective_algebraMap_end_unit_action :
    Function.Bijective (algebraMap k (End (𝟙_ (Action (ModuleCat.{u} k) M)))) := by
  have key : ∀ a : k, (algebraMap k (End (𝟙_ (Action (ModuleCat.{u} k) M))) a).hom.hom (1 : k)
      = a := fun a => by
    change (a • 𝟙 (𝟙_ (Action (ModuleCat.{u} k) M))).hom.hom (1 : k) = a
    simp
  refine ⟨fun a b hab => ?_, fun f => ⟨f.hom.hom (1 : k), ?_⟩⟩
  · rw [← key a, ← key b, hab]
  · apply Action.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact key _

variable {k M} in
/-- The linear Hom functor out of a finite-dimensional representation `X` of a monoid preserves
small colimits, if there is a natural family `q` of endomorphisms of the underlying vector
spaces such that `g ≫ q` is a morphism of representations for every linear map `g` out of
`X`, and `q` does not change the morphisms of representations out of `X`: the Hom functor of
`X` is then a retract of the Hom functor of the underlying vector space. -/
theorem isCompactProjective_action_of_retraction (X : Action (ModuleCat.{u} k) M)
    [Module.Finite k X.V] (q : ∀ Y : Action (ModuleCat.{u} k) M, Y.V ⟶ Y.V)
    (hqn : ∀ {Y Y' : Action (ModuleCat.{u} k) M} (φ : Y ⟶ Y'), φ.hom ≫ q Y' = q Y ≫ φ.hom)
    (hq : ∀ (Y : Action (ModuleCat.{u} k) M) (g : X.V ⟶ Y.V) (m : M),
      X.ρ m ≫ g ≫ q Y = (g ≫ q Y) ≫ Y.ρ m)
    (hq' : ∀ (Y : Action (ModuleCat.{u} k) M) (f : X ⟶ Y), f.hom ≫ q Y = f.hom) :
    PrTensor.IsCompactProjective k X := by
  have hG : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V)) :=
    preservesColimits_linearCoyoneda_of_finite k X.V
  have hG' : PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) M ⋙
      (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V)) := inferInstance
  let i : (linearCoyoneda k (Action (ModuleCat.{u} k) M)).obj (op X) ⟶
      Action.forget (ModuleCat.{u} k) M ⋙ (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V) :=
    { app := fun Y => ModuleCat.ofHom
        ((Action.forget (ModuleCat.{u} k) M).mapLinearMap k (X := X) (Y := Y))
      naturality := fun Y Y' φ => by
        ext f
        rfl }
  let r : Action.forget (ModuleCat.{u} k) M ⋙ (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V) ⟶
      (linearCoyoneda k (Action (ModuleCat.{u} k) M)).obj (op X) :=
    { app := fun Y => ModuleCat.ofHom
        { toFun := fun g => ⟨g ≫ q Y, hq Y g⟩
          map_add' := fun g g' => by
            apply Action.Hom.ext
            exact Preadditive.add_comp _ _ _ g g' (q Y)
          map_smul' := fun a g => by
            apply Action.Hom.ext
            exact Linear.smul_comp _ _ _ a g (q Y) }
      naturality := fun Y Y' φ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (g : X.V ⟶ Y.V)
        apply Action.Hom.ext
        change (g ≫ φ.hom) ≫ q Y' = (g ≫ q Y) ≫ φ.hom
        rw [Category.assoc, Category.assoc, hqn φ] }
  have hir : i ≫ r = 𝟙 _ := by
    ext Y : 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (f : X ⟶ Y)
    apply Action.Hom.ext
    exact hq' Y f
  exact preservesColimitsOfSize_of_retract i r hir

end Monoid

/-! ### The two lines -/

section Sign

variable (k : Type u) [Field k]

/-- The one-dimensional representation of the group `ℤˣ = {1, -1}` on which `-1` acts by the
identity (`b = true`, the trivial representation) or by `-1` (`b = false`, the sign
representation). -/
def signLine (b : Bool) : Action (ModuleCat.{u} k) ℤˣ where
  V := ModuleCat.of k k
  ρ :=
    { toFun := fun m => if m = 1 ∨ b = true then 𝟙 _ else -𝟙 _
      map_one' := if_pos (Or.inl rfl)
      map_mul' := by
        intro x y
        rcases Int.units_eq_one_or x with rfl | rfl <;>
          rcases Int.units_eq_one_or y with rfl | rfl <;> cases b <;> simp [End.mul_def] }

theorem signLine_V (b : Bool) : (signLine k b).V = ModuleCat.of k k := rfl

/-- The action of `-1` on the two lines. -/
theorem signLine_ρ_neg_one (b : Bool) :
    (signLine k b).ρ (-1) = if b then 𝟙 (signLine k b).V else -𝟙 (signLine k b).V := by
  have h : (signLine k b).ρ (-1) = if (-1 : ℤˣ) = 1 ∨ b = true then 𝟙 (signLine k b).V
      else -𝟙 (signLine k b).V := rfl
  rw [h]
  cases b
  · rw [if_neg (by decide), if_neg Bool.false_ne_true]
  · rw [if_pos (Or.inr rfl), if_pos rfl]

/-- The two lines are simple objects. -/
theorem simple_signLine (b : Bool) : Simple (signLine k b) := by
  have : Simple (signLine k b).V := simple_of_finrank_eq_one (Module.finrank_self k)
  exact simple_action_of_simple k ℤˣ (signLine k b)

/-- The two lines are not isomorphic when `2 ≠ 0` in `k`. -/
theorem isEmpty_iso_signLine [NeZero (2 : k)] :
    IsEmpty (signLine k true ≅ signLine k false) := by
  refine ⟨fun e => ?_⟩
  have h1 := e.hom.comm (-1)
  rw [signLine_ρ_neg_one, signLine_ρ_neg_one, if_pos rfl, if_neg Bool.false_ne_true,
    Category.id_comp, Preadditive.comp_neg, Category.comp_id] at h1
  let φ : k →ₗ[k] k := e.hom.hom.hom
  let ψ : k →ₗ[k] k := e.inv.hom.hom
  have h2 : φ 1 = -φ 1 :=
    congrArg (fun f : (signLine k true).V ⟶ (signLine k false).V => (f.hom (1 : k) : k)) h1
  have h3 : φ 1 = 0 := by
    have h4 : (2 : k) * φ 1 = 0 := by
      rw [two_mul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (mul_eq_zero.mp h4).resolve_left (NeZero.ne 2)
  have h5 : ψ (φ 1) = 1 :=
    congrArg (fun f : signLine k true ⟶ signLine k true => (f.hom.hom (1 : k) : k))
      e.hom_inv_id
  rw [h3, map_zero] at h5
  exact zero_ne_one h5

/-- The action of `-1` on a representation of `ℤˣ`, as an endomorphism of the underlying
vector space. -/
abbrev ρNeg (Y : Action (ModuleCat.{u} k) ℤˣ) : Y.V ⟶ Y.V :=
  Y.ρ (-1)

variable {k}

/-- The action of `-1` on a representation of `ℤˣ` is an involution. -/
theorem ρNeg_comp_ρNeg (Y : Action (ModuleCat.{u} k) ℤˣ) : ρNeg k Y ≫ ρNeg k Y = 𝟙 Y.V := by
  have h := Y.ρ.map_mul (-1) (-1)
  rw [neg_mul_neg, one_mul, map_one] at h
  exact h.symm

/-- A linear map that commutes with the actions of `-1` is a morphism of representations of
`ℤˣ`. -/
def signHomMk {X Y : Action (ModuleCat.{u} k) ℤˣ} (g : X.V ⟶ Y.V)
    (hg : X.ρ (-1) ≫ g = g ≫ Y.ρ (-1)) : X ⟶ Y where
  hom := g
  comm m := by
    rcases Int.units_eq_one_or m with rfl | rfl
    · simp
    · exact hg

variable (k) in
/-- Half the sum (`b = true`) or half the difference (`b = false`) of the identity and the
action of `-1` on a representation of `ℤˣ`: when `2 ≠ 0` in `k`, the projection onto the
eigenspace of `-1` for the eigenvalue `1` or `-1`. -/
def signProj (b : Bool) (Y : Action (ModuleCat.{u} k) ℤˣ) : Y.V ⟶ Y.V :=
  (2 : k)⁻¹ • (𝟙 Y.V + if b then ρNeg k Y else -ρNeg k Y)

/-- The maps `signProj` are natural. -/
theorem comp_signProj (b : Bool) {Y Y' : Action (ModuleCat.{u} k) ℤˣ} (φ : Y ⟶ Y') :
    φ.hom ≫ signProj k b Y' = signProj k b Y ≫ φ.hom := by
  have h : φ.hom ≫ ρNeg k Y' = ρNeg k Y ≫ φ.hom := (φ.comm (-1)).symm
  cases b <;>
    simp [signProj, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add,
      Preadditive.add_comp, h]

/-- The map `signProj k b Y` takes values in the eigenspace of `-1` for the eigenvalue `1`
(`b = true`) or `-1` (`b = false`). -/
theorem signProj_comp_ρNeg (b : Bool) (Y : Action (ModuleCat.{u} k) ℤˣ) :
    signProj k b Y ≫ ρNeg k Y = if b then signProj k b Y else -signProj k b Y := by
  cases b
  · simp [signProj, Linear.smul_comp, Preadditive.add_comp, ρNeg_comp_ρNeg, ← smul_neg]
  · simp [signProj, Linear.smul_comp, Preadditive.add_comp, ρNeg_comp_ρNeg, add_comm]

/-- When `2 ≠ 0` in `k`, the map `signProj k b Y` does not change the morphisms to `Y` from a
representation on which `-1` acts by `1` (`b = true`) or by `-1` (`b = false`). -/
theorem comp_signProj_of_ρ_neg_one [NeZero (2 : k)] (b : Bool)
    {X Y : Action (ModuleCat.{u} k) ℤˣ} (h : X.ρ (-1) = if b then 𝟙 X.V else -𝟙 X.V)
    (f : X ⟶ Y) : f.hom ≫ signProj k b Y = f.hom := by
  have h1 : f.hom ≫ ρNeg k Y = X.ρ (-1) ≫ f.hom := (f.comm (-1)).symm
  have h2 : (2 : k)⁻¹ • (f.hom + f.hom) = f.hom := by
    rw [← two_smul k f.hom, smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul]
  rw [h] at h1
  cases b
  · simpa [signProj, Linear.comp_smul, Preadditive.comp_add, h1] using h2
  · simpa [signProj, Linear.comp_smul, Preadditive.comp_add, h1] using h2

/-- When `2 ≠ 0` in `k`, a finite-dimensional representation of `ℤˣ` on which `-1` acts by `1`
(`b = true`) or by `-1` (`b = false`) has a cocontinuous linear Hom functor. -/
theorem isCompactProjective_of_ρ_neg_one [NeZero (2 : k)] (b : Bool)
    (X : Action (ModuleCat.{u} k) ℤˣ) [Module.Finite k X.V]
    (h : X.ρ (-1) = if b then 𝟙 X.V else -𝟙 X.V) : PrTensor.IsCompactProjective k X := by
  refine isCompactProjective_action_of_retraction X (signProj k b) (comp_signProj b)
    (fun Y g m => ?_) (fun Y f => comp_signProj_of_ρ_neg_one b h f)
  rcases Int.units_eq_one_or m with rfl | rfl
  · simp
  · change X.ρ (-1) ≫ g ≫ signProj k b Y = (g ≫ signProj k b Y) ≫ ρNeg k Y
    rw [h, Category.assoc, signProj_comp_ρNeg]
    cases b <;> simp

/-- When `2 ≠ 0` in `k`, the maps `signProj k b Y` are idempotent. -/
theorem signProj_comp_signProj [NeZero (2 : k)] (b : Bool) (Y : Action (ModuleCat.{u} k) ℤˣ) :
    signProj k b Y ≫ signProj k b Y = signProj k b Y := by
  have h := signProj_comp_ρNeg b Y
  have h2 : (2 : k)⁻¹ • (signProj k b Y + signProj k b Y) = signProj k b Y := by
    rw [← two_smul k (signProj k b Y), smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul]
  have h3 : signProj k b Y ≫ signProj k b Y =
      (2 : k)⁻¹ • (signProj k b Y + signProj k b Y ≫ if b then ρNeg k Y else -ρNeg k Y) := by
    nth_rewrite 2 [signProj]
    rw [Linear.comp_smul, Preadditive.comp_add, Category.comp_id]
  rw [h3]
  cases b
  · simpa [h] using h2
  · simpa [h] using h2

variable (k)

/-- The two lines have cocontinuous linear Hom functors when `2 ≠ 0` in `k`. -/
theorem isCompactProjective_signLine [NeZero (2 : k)] (b : Bool) :
    PrTensor.IsCompactProjective k (signLine k b) := by
  have : Module.Finite k (signLine k b).V := Module.Finite.self k
  exact isCompactProjective_of_ρ_neg_one b _ (signLine_ρ_neg_one k b)

variable {k} in
/-- A vector `v` of a representation `Y` of `ℤˣ` that `-1` fixes (`b = true`) or negates
(`b = false`) gives the morphism `1 ↦ v` from the corresponding line to `Y`. -/
def signLineHom (b : Bool) (Y : Action (ModuleCat.{u} k) ℤˣ) (v : Y.V)
    (hv : (ρNeg k Y).hom v = if b then v else -v) : signLine k b ⟶ Y :=
  signHomMk (X := signLine k b) (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v)) (by
    set g : (signLine k b).V ⟶ Y.V := ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v)
    have h1 : g ≫ Y.ρ (-1) = if b then g else -g := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a : k => ?_
      change (ρNeg k Y).hom (a • v) = (ModuleCat.Hom.hom (if b then g else -g)) a
      rw [map_smul, hv]
      cases b
      · exact smul_neg a v
      · rfl
    rw [h1, signLine_ρ_neg_one]
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Preadditive.neg_comp,
        Category.id_comp]
    · rw [if_pos rfl, if_pos rfl, Category.id_comp])

/-- When `2 ≠ 0` in `k`, every representation of `ℤˣ` is a coproduct of copies of the two
lines: the eigenspaces of `-1` for the eigenvalues `1` and `-1` span the space. -/
theorem nonempty_isColimit_cofan_signLine [NeZero (2 : k)] (Y : Action (ModuleCat.{u} k) ℤˣ) :
    ∃ (ι : Type u) (b : ι → Bool) (c : Cofan (fun x : ι => signLine k (b x))),
      Nonempty (IsColimit c) ∧ c.pt = Y := by
  set s : Y.V →ₗ[k] Y.V := (ρNeg k Y).hom
  set p : Y.V →ₗ[k] Y.V := (signProj k true Y).hom
  have hp : IsIdempotentElem p := by
    have h1 := congrArg ModuleCat.Hom.hom (signProj_comp_signProj true Y)
    rw [ModuleCat.hom_comp] at h1
    exact h1
  have hps : ∀ v, s (p v) = p v := fun v =>
    congrArg (fun f : Y.V ⟶ Y.V => f.hom v) (signProj_comp_ρNeg true Y)
  have hker : ∀ v, p v = 0 → s v = -v := fun v hv => by
    have h1 : p v = (2 : k)⁻¹ • (v + s v) := rfl
    rw [h1, smul_eq_zero] at hv
    exact eq_neg_of_add_eq_zero_right (hv.resolve_left (inv_ne_zero (NeZero.ne 2)))
  let B : Module.Basis (Module.Free.ChooseBasisIndex k (LinearMap.range p) ⊕
      Module.Free.ChooseBasisIndex k (LinearMap.ker p)) k Y.V :=
    ((Module.Free.chooseBasis k (LinearMap.range p)).prod
      (Module.Free.chooseBasis k (LinearMap.ker p))).map
      (Submodule.prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hp))
  have hB : ∀ x, s (B x) = if x.isLeft then B x else -B x := by
    rintro (i | j)
    · have h1 : B (Sum.inl i) = (Module.Free.chooseBasis k (LinearMap.range p) i : Y.V) := by
        simp [B]
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
        (Subtype.prop (Module.Free.chooseBasis k (LinearMap.range p) i))
      rw [Sum.isLeft_inl, if_pos rfl, h1, ← hw]
      exact hps w
    · have h1 : B (Sum.inr j) = (Module.Free.chooseBasis k (LinearMap.ker p) j : Y.V) := by
        simp [B]
      rw [Sum.isLeft_inr, if_neg Bool.false_ne_true, h1]
      exact hker _ (LinearMap.mem_ker.mp (Subtype.prop _))
  refine ⟨_, fun x => x.isLeft, Cofan.mk Y fun x => signLineHom x.isLeft Y (B x) (hB x),
    ⟨?_⟩, rfl⟩
  refine isColimitOfReflects (Action.forget (ModuleCat.{u} k) ℤˣ) ?_
  exact isColimitOfBasis _ (fun _ => (1 : k)) (fun _ (v : k) => ⟨v, (mul_one v).symm⟩) B
    (fun x => one_smul k (B x))

/-- The smallest class of representations that contains the two lines and is closed under
isomorphisms and small colimits contains every representation. -/
theorem colimitsClosure_ofObj_signLine_eq_top [NeZero (2 : k)] :
    (ObjectProperty.ofObj (fun b : ULift.{u} Bool => signLine k b.down)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  refine top_unique (fun Y _ => ?_)
  obtain ⟨ι, b, c, ⟨hc⟩, rfl⟩ := nonempty_isColimit_cofan_signLine k Y
  refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete ι))
    { diag := Discrete.functor (fun x : ι => signLine k (b x))
      ι := c.ι
      isColimit := hc } (fun j => ?_)
  exact ObjectProperty.colimitsClosure.of_mem _
    (ObjectProperty.ofObj_apply _ (ULift.up (b j.as)))

/-- The representations of `ℤˣ` on vector spaces have enough compact projectives. -/
theorem hasEnoughCompactProjectives_action_units_int [NeZero (2 : k)] :
    PrTensor.HasEnoughCompactProjectives k (Action (ModuleCat.{u} k) ℤˣ) :=
  ⟨inferInstance, ULift.{u} Bool, fun b => signLine k b.down,
    fun b => isCompactProjective_signLine k b.down, colimitsClosure_ofObj_signLine_eq_top k⟩

/-- The representations of `ℤˣ` on vector spaces form a locally presentable category. -/
theorem isLocallyPresentable_action_units_int [NeZero (2 : k)] :
    IsLocallyPresentable.{u} (Action (ModuleCat.{u} k) ℤˣ) := by
  have := isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k
    (fun b : ULift.{u} Bool => signLine k b.down)
    (fun b => isCompactProjective_signLine k b.down) (colimitsClosure_ofObj_signLine_eq_top k)
  exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, this⟩

/-- When `2 ≠ 0` in `k`, every simple representation of `ℤˣ` is isomorphic to one of the two
lines. -/
theorem exists_iso_signLine_of_simple [NeZero (2 : k)] (Y : Action (ModuleCat.{u} k) ℤˣ)
    [Simple Y] : ∃ b : Bool, Nonempty (Y ≅ signLine k b) := by
  -- a non-zero vector
  obtain ⟨v, hv⟩ : ∃ v : Y.V, v ≠ 0 := by
    by_contra hcon
    have h0 : ∀ v : Y.V, v = 0 := fun v => by_contra fun h => hcon ⟨v, h⟩
    refine id_nonzero Y ?_
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    exact (h0 _).trans (h0 _).symm
  -- a non-zero eigenvector of `-1`
  obtain ⟨b, w, hw, hsw⟩ : ∃ (b : Bool) (w : Y.V), w ≠ 0 ∧
      (ρNeg k Y).hom w = if b then w else -w := by
    by_cases h : (signProj k true Y).hom v = 0
    · refine ⟨false, v, hv, ?_⟩
      have h1 : (signProj k true Y).hom v = (2 : k)⁻¹ • (v + (ρNeg k Y).hom v) := rfl
      rw [h1, smul_eq_zero] at h
      exact eq_neg_of_add_eq_zero_right (h.resolve_left (inv_ne_zero (NeZero.ne 2)))
    · exact ⟨true, (signProj k true Y).hom v, h,
        congrArg (fun f : Y.V ⟶ Y.V => f.hom v) (signProj_comp_ρNeg true Y)⟩
  -- the map from the corresponding line is a monomorphism and not zero
  let f : signLine k b ⟶ Y := signLineHom b Y w hsw
  have hf1 : ∀ a : k, f.hom.hom a = a • w := fun a => rfl
  have hf : f ≠ 0 := fun h0 => hw (by
    have h1 := hf1 1
    rw [one_smul, h0] at h1
    exact h1.symm)
  have hmono : Mono f.hom := by
    rw [ModuleCat.mono_iff_injective]
    intro (a : k) (a' : k) haa
    exact smul_left_injective k hw ((hf1 a).symm.trans (haa.trans (hf1 a')))
  have : Mono f := (Action.forget (ModuleCat.{u} k) ℤˣ).mono_of_mono_map hmono
  have : IsIso f := isIso_of_mono_of_nonzero hf
  exact ⟨b, ⟨(asIso f).symm⟩⟩

/-- The action of `-1` on the tensor product of two lines: the identity when the two lines are
equal, and `-1` otherwise. -/
theorem signLine_tensor_signLine_ρ_neg_one (b b' : Bool) :
    (signLine k b ⊗ signLine k b').ρ (-1) =
      if (b == b') = true then 𝟙 (signLine k b ⊗ signLine k b').V
      else -𝟙 (signLine k b ⊗ signLine k b').V := by
  have h1 : ∀ c c' : Bool, (-𝟙 (signLine k c).V) ▷ (signLine k c').V =
      -𝟙 ((signLine k c).V ⊗ (signLine k c').V) := fun c c' => by
    rw [← id_whiskerRight]
    exact (tensorRight (signLine k c').V).map_neg
  have h2 : ∀ c c' : Bool, (signLine k c).V ◁ (-𝟙 (signLine k c').V) =
      -𝟙 ((signLine k c).V ⊗ (signLine k c').V) := fun c c' => by
    rw [← whiskerLeft_id]
    exact (tensorLeft (signLine k c).V).map_neg
  rw [Action.tensor_ρ, signLine_ρ_neg_one, signLine_ρ_neg_one, tensorHom_def]
  cases b <;> cases b'
  · rw [if_neg Bool.false_ne_true, h1, h2, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
      Category.id_comp]
    rfl
  · rw [if_neg Bool.false_ne_true, if_pos rfl, h1, whiskerLeft_id, Category.comp_id]
    rfl
  · rw [if_pos rfl, if_neg Bool.false_ne_true, h2, id_whiskerRight, Category.id_comp]
    rfl
  · rw [if_pos rfl, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rfl

/-- Every element of `ℤˣ` acts by the identity on the tensor square of each line. -/
theorem signLine_tensor_signLine_ρ (b : Bool) (g : ℤˣ) :
    (signLine k b ⊗ signLine k b).ρ g = 𝟙 (signLine k b ⊗ signLine k b).V := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact map_one _
  · rw [signLine_tensor_signLine_ρ_neg_one, if_pos (beq_self_eq_true b)]

/-- The tensor product of two lines is a line: the trivial line when the two lines are equal,
and the sign line otherwise.  In particular the tensor square of the sign representation is
the trivial representation. -/
theorem nonempty_iso_signLine_tensor_signLine (b b' : Bool) :
    Nonempty (signLine k b ⊗ signLine k b' ≅ signLine k (b == b')) := by
  refine ⟨Action.mkIso (ρ_ (𝟙_ (ModuleCat.{u} k))) fun g => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [signLine_tensor_signLine_ρ_neg_one, signLine_ρ_neg_one]
    by_cases h : (b == b') = true
    · rw [if_pos h, if_pos h]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [if_neg h, if_neg h, Preadditive.neg_comp, Preadditive.comp_neg]
      exact congrArg (fun f => -f) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Each of the two lines is dual to itself: the pairing is that of the unit object of the
category of vector spaces with itself. -/
theorem nonempty_exactPairing_signLine (b : Bool) :
    Nonempty (ExactPairing (signLine k b) (signLine k b)) :=
  ⟨{  coevaluation' :=
        { hom := (ρ_ (𝟙_ (ModuleCat.{u} k))).inv
          comm := fun g => by
            rw [signLine_tensor_signLine_ρ, Action.tensorUnit_ρ]
            exact (Category.id_comp _).trans (Category.comp_id _).symm }
      evaluation' :=
        { hom := (ρ_ (𝟙_ (ModuleCat.{u} k))).hom
          comm := fun g => by
            rw [signLine_tensor_signLine_ρ, Action.tensorUnit_ρ]
            exact (Category.id_comp _).trans (Category.comp_id _).symm }
      coevaluation_evaluation' := by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
          Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom]
        exact ExactPairing.coevaluation_evaluation (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
      evaluation_coevaluation' := by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
          Action.associator_hom_hom, Action.rightUnitor_inv_hom, Action.leftUnitor_hom_hom]
        exact ExactPairing.evaluation_coevaluation (𝟙_ (ModuleCat.{u} k))
          (𝟙_ (ModuleCat.{u} k)) }⟩

/-- The two lines have right duals: each is its own dual. -/
theorem nonempty_hasRightDual_signLine (b : Bool) : Nonempty (HasRightDual (signLine k b)) :=
  (nonempty_exactPairing_signLine k b).map fun e => @HasRightDual.mk _ _ _ _ (signLine k b) e

/-- The two lines have left duals: each is its own dual. -/
theorem nonempty_hasLeftDual_signLine (b : Bool) : Nonempty (HasLeftDual (signLine k b)) :=
  (nonempty_exactPairing_signLine k b).map fun e => @HasLeftDual.mk _ _ _ _ (signLine k b) e

/-- When `2 ≠ 0` in `k`, every compact projective representation of `ℤˣ` has a right dual. -/
theorem nonempty_hasRightDual_of_isCompactProjective_action_units_int [NeZero (2 : k)]
    (X : Action (ModuleCat.{u} k) ℤˣ) (hX : PrTensor.IsCompactProjective k X) :
    Nonempty (HasRightDual X) :=
  nonempty_hasRightDual_of_colimitsClosure_eq_top k
    (fun b : ULift.{u} Bool => signLine k b.down) (colimitsClosure_ofObj_signLine_eq_top k)
    (fun b => nonempty_hasRightDual_signLine k b.down) X hX

/-- When `2 ≠ 0` in `k`, every compact projective representation of `ℤˣ` has a left dual. -/
theorem nonempty_hasLeftDual_of_isCompactProjective_action_units_int [NeZero (2 : k)]
    (X : Action (ModuleCat.{u} k) ℤˣ) (hX : PrTensor.IsCompactProjective k X) :
    Nonempty (HasLeftDual X) :=
  nonempty_hasLeftDual_of_colimitsClosure_eq_top k
    (fun b : ULift.{u} Bool => signLine k b.down) (colimitsClosure_ofObj_signLine_eq_top k)
    (fun b => nonempty_hasLeftDual_signLine k b.down) X hX

end Sign

end PrTensorLemmas
