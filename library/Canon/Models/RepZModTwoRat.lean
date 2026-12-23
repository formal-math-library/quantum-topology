import Mathlib.RepresentationTheory.FDRep
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Field.ZMod
import Canon.CategoryTheory.Linear.FiniteAbelian

namespace Canon.Models.RepZModTwoRat

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

section General

variable {k : Type} [Field k] {G : Type} [Group G]

/-- An equivariant linear map between representations, as a morphism of `FDRep k G`. -/
noncomputable def homOfLinear {X Y : FDRep k G} (l : X.V.obj →ₗ[k] Y.V.obj)
    (hl : ∀ h : G, l ∘ₗ X.ρ h = Y.ρ h ∘ₗ l) : X ⟶ Y :=
  ⟨InducedCategory.homMk (ModuleCat.ofHom l), fun h => by
    ext x
    change l (X.ρ h x) = Y.ρ h (l x)
    exact LinearMap.congr_fun (hl h) x⟩

/-- A morphism of representations commutes with the action. -/
lemma hom_apply_rho {X Y : FDRep k G} (f : X ⟶ Y) (h : G) (x : X.V.obj) :
    f.hom.hom.hom (X.ρ h x) = Y.ρ h (f.hom.hom.hom x) :=
  LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (f.comm h)) x

/-- Acting by `h` and then by `h⁻¹` is the identity. -/
lemma rho_inv_mul_apply (X : FDRep k G) (h : G) (x : X.V.obj) : X.ρ h⁻¹ (X.ρ h x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- Acting by `h⁻¹` and then by `h` is the identity. -/
lemma rho_mul_inv_apply (X : FDRep k G) (h : G) (x : X.V.obj) : X.ρ h (X.ρ h⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- A monomorphism of representations is injective. -/
lemma injective_of_mono {X Y : FDRep k G} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom.hom := by
  have : Mono f.hom := inferInstanceAs (Mono ((Action.forget (FGModuleCat k) G).map f))
  have : Mono ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- An epimorphism of representations is surjective. -/
lemma surjective_of_epi {X Y : FDRep k G} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom.hom := by
  have : Epi f.hom := inferInstanceAs (Epi ((Action.forget (FGModuleCat k) G).map f))
  have : Epi ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- An injective morphism of representations is a monomorphism. -/
lemma mono_of_injective {X Y : FDRep k G} (f : X ⟶ Y) (hf : Function.Injective f.hom.hom.hom) :
    Mono f := by
  have : Mono ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) :=
    (ModuleCat.mono_iff_injective _).2 hf
  have : Mono f.hom := (forget₂ (FGModuleCat k) (ModuleCat k)).mono_of_mono_map this
  exact (Action.forget (FGModuleCat k) G).mono_of_mono_map this

/-- A surjective morphism of representations is an epimorphism. -/
lemma epi_of_surjective {X Y : FDRep k G} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom.hom) :
    Epi f := by
  have : Epi ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) :=
    (ModuleCat.epi_iff_surjective _).2 hf
  have : Epi f.hom := (forget₂ (FGModuleCat k) (ModuleCat k)).epi_of_epi_map this
  exact (Action.forget (FGModuleCat k) G).epi_of_epi_map this

/-- A bijective morphism of representations is an isomorphism. -/
lemma isIso_of_bijective {X Y : FDRep k G} (f : X ⟶ Y) (hf : Function.Bijective f.hom.hom.hom) :
    IsIso f := by
  have : IsIso ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  have : IsIso f.hom := isIso_of_reflects_iso f.hom (forget₂ (FGModuleCat k) (ModuleCat k))
  infer_instance

/-- The dimension of a subobject is strictly monotone in the subobject. -/
lemma finrank_strictMono (X : FDRep k G) :
    StrictMono fun S : Subobject X => Module.finrank k (S : FDRep k G).V.obj := by
  intro S T hST
  have : Module.Finite k (T : FDRep k G).V.obj := (T : FDRep k G).V.property
  have : Module.Finite k (S : FDRep k G).V.obj := (S : FDRep k G).V.property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom.hom := injective_of_mono g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso g := isIso_of_bijective g
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- Every finite-dimensional representation has finite length. -/
theorem isFiniteLengthObject (X : FDRep k G) : IsFiniteLengthObject X := by
  have : Module.Finite k X.V.obj := X.V.property
  let d : Subobject X → Fin (Module.finrank k X.V.obj + 1) := fun S =>
    ⟨Module.finrank k (S : FDRep k G).V.obj, by
      have : Module.Finite k (S : FDRep k G).V.obj := (S : FDRep k G).V.property
      exact Nat.lt_succ_of_le
        (LinearMap.finrank_le_finrank_of_injective (injective_of_mono S.arrow))⟩
  have hd : StrictMono d := fun S T h => by
    change Module.finrank k _ < Module.finrank k _
    exact finrank_strictMono X h
  exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- Maschke: over `ℚ` every finite-dimensional representation of a finite group is projective.
A linear lift is averaged over the group into an equivariant one. -/
theorem projective [Fintype G] (P : FDRep ℚ G) : Projective P :=
  ⟨fun {E Y} f e _ => by
    obtain ⟨l, hl⟩ := Module.projective_lifting_property e.hom.hom.hom f.hom.hom.hom
      (surjective_of_epi e)
    let a : P.V.obj →ₗ[ℚ] E.V.obj :=
      (Fintype.card G : ℚ)⁻¹ • ∑ k : G, E.ρ k⁻¹ ∘ₗ l ∘ₗ P.ρ k
    refine ⟨homOfLinear a fun h => ?_, ?_⟩
    · ext x
      simp only [a, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
        map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => ?_
      simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul,
        Module.End.mul_apply, rho_mul_inv_apply]
    · ext x
      have key : ∀ k : G, e.hom.hom.hom (E.ρ k⁻¹ (l (P.ρ k x))) = f.hom.hom.hom x := fun k => by
        rw [hom_apply_rho, ← LinearMap.comp_apply e.hom.hom.hom l, hl, hom_apply_rho,
          rho_inv_mul_apply]
      change e.hom.hom.hom (a x) = _
      simp only [a, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, map_smul, map_sum, key, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]⟩

/-- A right adjoint mate of a scalar multiple of an identity is the same scalar multiple of the
identity. -/
lemma rightAdjointMate_smul_id {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) [HasRightDual X]
    (c : k) : (c • 𝟙 X)ᘁ = c • 𝟙 Xᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact rightAdjointMate_id

end General

/-- The group of order two, written multiplicatively. -/
abbrev G2 : Type := Multiplicative (ZMod 2)

/-- The generator of the group of order two. -/
def gen : G2 := Multiplicative.ofAdd 1

/-- The group of order two has the two elements `1` and `gen`. -/
lemma eq_one_or_eq_gen (h : G2) : h = 1 ∨ h = gen := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = h := ⟨h.toAdd, rfl⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The generator squares to the identity. -/
lemma gen_mul_gen : gen * gen = 1 := by decide

/-- The generator is not the identity. -/
lemma gen_ne_one : gen ≠ 1 := by decide

/-- The generator is its own inverse. -/
lemma gen_inv : gen⁻¹ = gen := by decide

/-- The sign representation of the group of order two on `ℚ`: the generator acts by `-1`. -/
noncomputable def sgnRep : Representation ℚ G2 ℚ where
  toFun h := if h = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases eq_one_or_eq_gen a with rfl | rfl <;> rcases eq_one_or_eq_gen b with rfl | rfl <;>
      simp [gen_mul_gen, gen_ne_one]

/-- The trivial one-dimensional representation `ℚ` of the group of order two. -/
noncomputable abbrev triv : FDRep ℚ G2 := FDRep.of (Representation.trivial ℚ G2 ℚ)

/-- The sign representation `ℚ_-` of the group of order two. -/
noncomputable abbrev sign : FDRep ℚ G2 := FDRep.of sgnRep

/-- The generator acts on the sign representation by `-1`. -/
lemma sign_rho_gen (c : ℚ) : sign.ρ gen c = -c := by
  change sgnRep gen c = -c
  simp [sgnRep, gen_ne_one]

/-- Every simple representation of the group of order two over `ℚ` is trivial or sign: a
nonzero vector `v` gives the fixed vector `v + gen • v`, and if that is zero then `v` is an
eigenvector for `-1`; the line it spans is a subrepresentation, hence everything. -/
theorem nonempty_iso_of_simple (X : FDRep ℚ G2) [Simple X] :
    Nonempty (X ≅ triv) ∨ Nonempty (X ≅ sign) := by
  obtain ⟨v, hv⟩ : ∃ v : X.V.obj, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply id_nonzero X
    ext x
    exact (hcon _).trans (hcon _).symm
  have ht : ∀ x, X.ρ gen (X.ρ gen x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, gen_mul_gen, map_one, Module.End.one_apply]
  by_cases hw : v + X.ρ gen v = 0
  ·
    have hneg : X.ρ gen v = -v := eq_neg_of_add_eq_zero_right hw
    let l : ℚ →ₗ[ℚ] X.V.obj := LinearMap.toSpanSingleton ℚ X.V.obj v
    have hl : ∀ h : G2, l ∘ₗ sign.ρ h = X.ρ h ∘ₗ l := fun h => by
      apply LinearMap.ext_ring
      rcases eq_one_or_eq_gen h with rfl | rfl
      · simp only [FGModuleCat.obj_carrier, FGModuleCat.of_carrier, FDRep.of_ρ', map_one,
          LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply]
      · simp [l, hneg, sgnRep, gen_ne_one]
    let f : sign ⟶ X := homOfLinear l hl
    have hinj : Function.Injective f.hom.hom.hom := fun a b hab => by
      have : (a - b) • v = 0 := by
        rw [sub_smul]; exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv)
    have : Mono f := mono_of_injective f hinj
    have hf : f ≠ 0 := fun h0 => hv (by
      have := congrArg (fun φ : sign ⟶ X => φ.hom.hom.hom 1) h0
      simpa [f, homOfLinear, l] using this)
    have : IsIso f := isIso_of_mono_of_nonzero hf
    exact Or.inr ⟨(asIso f).symm⟩
  ·
    set w := v + X.ρ gen v with hwdef
    have hfix : X.ρ gen w = w := by
      rw [hwdef, map_add, ht, add_comm]
    let l : ℚ →ₗ[ℚ] X.V.obj := LinearMap.toSpanSingleton ℚ X.V.obj w
    have hl : ∀ h : G2, l ∘ₗ triv.ρ h = X.ρ h ∘ₗ l := fun h => by
      apply LinearMap.ext_ring
      rcases eq_one_or_eq_gen h with rfl | rfl
      · simp only [FGModuleCat.obj_carrier, FGModuleCat.of_carrier, FDRep.of_ρ', map_one,
          LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply]
      · change l (Representation.trivial ℚ G2 ℚ gen 1) = X.ρ gen (l 1)
        simp [l, hfix]
    let f : triv ⟶ X := homOfLinear l hl
    have hinj : Function.Injective f.hom.hom.hom := fun a b hab => by
      have : (a - b) • w = 0 := by
        rw [sub_smul]; exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hw)
    have : Mono f := mono_of_injective f hinj
    have hf : f ≠ 0 := fun h0 => hw (by
      have := congrArg (fun φ : triv ⟶ X => φ.hom.hom.hom 1) h0
      simpa [f, homOfLinear, l] using this)
    have : IsIso f := isIso_of_mono_of_nonzero hf
    exact Or.inl ⟨(asIso f).symm⟩

/-- `Rep_ℚ(ℤ/2)` is a finite abelian `ℚ`-linear category: finite-dimensional hom-spaces,
objects of finite length, every object projective, and the simple objects among the trivial and
the sign representation. -/
theorem isFiniteAbelian : IsFiniteAbelian ℚ (FDRep ℚ G2) :=
  { finiteDimensional_hom := fun _ _ => inferInstance
    isFiniteLengthObject := isFiniteLengthObject
    enoughProjectives := ⟨fun X => ⟨{ p := X, projective := projective X, f := 𝟙 X }⟩⟩
    exists_finset_simple := by
      classical
      refine ⟨{triv, sign}, fun X hX => ?_⟩
      rcases nonempty_iso_of_simple X with h | h
      · exact ⟨triv, by simp, h⟩
      · exact ⟨sign, by simp, h⟩ }

/-- Every finite-dimensional representation of the group of order two over a field has a right
dual (Mathlib's right-rigid instance on `FDRep`). -/
theorem nonempty_hasRightDual {k : Type} [Field k] (X : FDRep k G2) :
    Nonempty (HasRightDual X) := ⟨inferInstance⟩

/-- Every finite-dimensional representation of the group of order two over a field has a left
dual, obtained from the right dual through the symmetric braiding. -/
theorem nonempty_hasLeftDual {k : Type} [Field k] (X : FDRep k G2) :
    Nonempty (HasLeftDual X) :=
  ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩

/-- The sign representation is one-dimensional. -/
theorem finrank_sign : Module.finrank ℚ sign.V.obj = 1 := Module.finrank_self ℚ

/-- The sign representation is not isomorphic to a representation on which the generator acts
trivially: an isomorphism would intertwine `-1` with `1`. -/
theorem not_nonempty_iso_sign_of_fixed (X : FDRep ℚ G2) (hX : ∀ x, X.ρ gen x = x) :
    ¬ Nonempty (sign ≅ X) := by
  rintro ⟨i⟩
  have h1 := hom_apply_rho i.hom gen (1 : ℚ)
  rw [sign_rho_gen, hX, map_neg] at h1
  set c := i.hom.hom.hom (1 : ℚ) with hc
  have h2 : (2 : ℚ) • c = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel c
  have hc0 : c = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have : i.hom.hom.hom (1 : ℚ) = i.hom.hom.hom 0 := by rw [← hc, hc0, map_zero]
  exact one_ne_zero (injective_of_mono i.hom this)

/-- The sign representation is not isomorphic to the unit (the trivial representation). -/
theorem not_nonempty_iso_sign_unit : ¬ Nonempty (sign ≅ 𝟙_ (FDRep ℚ G2)) :=
  not_nonempty_iso_sign_of_fixed _ fun _ => rfl

/-- The sign representation is not isomorphic to the trivial representation `triv`. -/
theorem not_nonempty_iso_sign_triv : ¬ Nonempty (sign ≅ triv) :=
  not_nonempty_iso_sign_of_fixed _ fun _ => rfl

/-- A representation of the group of order two on the line `ℚ` is simple: a nonzero
monomorphism into it is injective, and nonzero into a line, hence bijective. -/
theorem simple_of (ρ : Representation ℚ G2 ℚ) : Simple (FDRep.of ρ) :=
  ⟨fun {Y} f _ => by
    constructor
    · intro hiso h0
      subst h0
      have h1 : (𝟙 (FDRep.of ρ) : FDRep.of ρ ⟶ FDRep.of ρ) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ FDRep.of ρ), Limits.comp_zero]
      have := congrArg (fun φ : FDRep.of ρ ⟶ FDRep.of ρ => φ.hom.hom.hom (1 : ℚ)) h1
      simp only [Action.id_hom, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id,
        LinearMap.id_coe, id_eq, Action.zero_hom, ObjectProperty.zero_hom, ModuleCat.hom_zero,
        LinearMap.zero_apply, one_ne_zero] at this
    · intro hf
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom.hom y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hf (by ext y; simpa using hcon y)
      refine isIso_of_bijective f ⟨injective_of_mono f, fun t => ⟨(t / f.hom.hom.hom y) • y, ?_⟩⟩
      rw [map_smul]
      exact div_mul_cancel₀ t hy⟩

/-- As a morphism of the underlying space, the generator acts on the sign representation by the
scalar `-1`. -/
lemma action_rho_sign_gen : Action.ρ sign gen = (-1 : ℚ) • 𝟙 sign.V := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change sgnRep gen x = _
  simp [sgnRep, gen_ne_one]
  rfl

/-- The group acts trivially on `sign ⊗ sign`: the generator acts by `(-1) * (-1) = 1`. -/
lemma action_rho_sign_tensor_sign (h : G2) : Action.ρ (sign ⊗ sign) h = 𝟙 _ := by
  rcases eq_one_or_eq_gen h with rfl | rfl
  · exact map_one _
  · rw [Action.tensor_ρ, action_rho_sign_gen, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, whiskerLeft_id, Category.comp_id]
    norm_num
    rfl

/-- The generator acts on the right dual of the sign representation by the scalar `-1`. -/
lemma action_rho_signDual_gen : Action.ρ signᘁ gen = (-1 : ℚ) • 𝟙 signᘁ.V := by
  rw [Action.rightDual_ρ, gen_inv, action_rho_sign_gen, rightAdjointMate_smul_id]
  rfl

/-- The sign representation is its own inverse: `sign ⊗ sign` is isomorphic to the unit, through
the left unitor of the underlying line `ℚ ⊗ ℚ ≅ ℚ`. -/
noncomputable def signTensorSignIso : sign ⊗ sign ≅ 𝟙_ (FDRep ℚ G2) :=
  Action.mkIso (λ_ (𝟙_ (FGModuleCat ℚ))) fun h => by
    rw [action_rho_sign_tensor_sign]
    simp only [Action.tensorObj_V, Action.tensorUnit_V, ObjectProperty.leftUnitor_def,
      ObjectProperty.tensorUnit_obj, ObjectProperty.isoMk_hom, ObjectProperty.tensorObj_obj,
      Category.id_comp, Action.tensorUnit_ρ, Category.comp_id]

/-- The sign representation is its own right dual: on the dual line `Hom(ℚ, ℚ) ≅ ℚ` the
generator acts by `-1` as well. -/
noncomputable def signDualIso : signᘁ ≅ sign :=
  Action.mkIso (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).toFGModuleCatIso fun h => by
    rcases eq_one_or_eq_gen h with rfl | rfl
    · rw [map_one, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [action_rho_signDual_gen, action_rho_sign_gen]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Every one-dimensional rational vector space is isomorphic to the unit `ℚ` of
`FGModuleCat ℚ`. -/
theorem nonempty_iso_unit_of_finrank_eq_one (X : FGModuleCat.{0} ℚ)
    (h : Module.finrank ℚ X.obj = 1) : Nonempty (X ≅ 𝟙_ (FGModuleCat.{0} ℚ)) := by
  have : Module.Finite ℚ X.obj := X.property
  exact ⟨(LinearEquiv.ofFinrankEq X.obj ℚ (by rw [h, Module.finrank_self])).toFGModuleCatIso⟩

/-- In `ModuleCat ℚ` an object `X` with a right dual `Y` is finite-dimensional: the zigzag
identity writes every `x` through the finite tensor `η(1) ∈ X ⊗ Y`, so `x` lies in the
finitely generated submodule spanned by its left legs. -/
theorem finite_of_exactPairing (X Y : ModuleCat.{0} ℚ) [ExactPairing X Y] :
    Module.Finite ℚ X := by
  let t : X ⊗[ℚ] Y := (η_ X Y) (1 : ℚ)
  obtain ⟨M', hM', ht⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    ({t} : Set (X ⊗[ℚ] Y)) (Set.finite_singleton t)
  obtain ⟨u, hu⟩ := ht (Set.mem_singleton t)
  have hΨ : ∀ (x : X) (v : M' ⊗[ℚ] Y), TensorProduct.rid ℚ X ((X ◁ ε_ X Y)
      ((α_ X Y X).hom ((M'.subtype.rTensor Y v) ⊗ₜ[ℚ] x))) ∈ M' := by
    intro x v
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, zero_mem]
    | tmul m y =>
      show TensorProduct.rid ℚ X ((m : X) ⊗ₜ[ℚ] (ε_ X Y) (y ⊗ₜ[ℚ] x)) ∈ M'
      rw [TensorProduct.rid_tmul]
      exact M'.smul_mem _ m.2
    | add a b ha hb => simpa [TensorProduct.add_tmul, map_add] using M'.add_mem ha hb
  have key : ∀ x : X, x ∈ M' := by
    intro x
    have hz := congrArg (fun f => f ((1 : ℚ) ⊗ₜ[ℚ] x))
      (ExactPairing.evaluation_coevaluation X Y)
    simp only [ConcreteCategory.comp_apply] at hz
    have := hΨ x u
    rw [hu] at this
    change TensorProduct.rid ℚ X ((X ◁ ε_ X Y) ((α_ X Y X).hom ((η_ X Y ▷ X) (1 ⊗ₜ[ℚ] x))))
      ∈ M' at this
    rw [hz] at this
    simpa using this
  exact Module.Finite.of_surjective M'.subtype fun x => ⟨⟨x, key x⟩, rfl⟩

/-- The space `ℚ^(ℕ)` of finitely supported rational sequences is not finite-dimensional. -/
theorem not_finite_finsupp : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := fun _ =>
  (Infinite.not_finite (α := ℕ))
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- The infinite-dimensional object `ℚ^(ℕ)` of `ModuleCat ℚ` has no right dual. -/
theorem not_nonempty_hasRightDual_finsupp :
    ¬ Nonempty (HasRightDual (ModuleCat.of ℚ (ℕ →₀ ℚ))) := fun ⟨h⟩ =>
  not_finite_finsupp (finite_of_exactPairing (ModuleCat.of ℚ (ℕ →₀ ℚ)) h.rightDual)

section Cover

variable {k : Type} [Field k]

/-- The representation of the group of order two on `V × V` in which the generator swaps the two
factors: the induced representation `k[G] ⊗ V` of the underlying space `V`. -/
noncomputable def swapRep (V : Type) [AddCommGroup V] [Module k V] :
    Representation k G2 (V × V) where
  toFun h := if h = 1 then 1 else (LinearEquiv.prodComm k V V).toLinearMap
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases eq_one_or_eq_gen a with rfl | rfl <;> rcases eq_one_or_eq_gen b with rfl | rfl <;>
      ext <;> simp [gen_mul_gen, gen_ne_one]

/-- The generator swaps the two factors of `V × V`. -/
lemma swapRep_gen (V : Type) [AddCommGroup V] [Module k V] (p : V × V) :
    swapRep (k := k) V gen p = (p.2, p.1) := by
  simp [swapRep, gen_ne_one]
  rfl

/-- The free cover of a representation `X`: the space `X × X` with the swap action. -/
noncomputable def cover (X : FDRep k G2) : FDRep k G2 :=
  haveI : Module.Finite k X.V.obj := X.V.property
  FDRep.of (swapRep (k := k) X.V.obj)

/-- The generator swaps the two factors of the cover. -/
lemma cover_rho_gen (X : FDRep k G2) (p : X.V.obj × X.V.obj) :
    (cover X).ρ gen p = (p.2, p.1) :=
  swapRep_gen X.V.obj p

/-- The generator acts on any representation of the group of order two as an involution. -/
lemma rho_gen_gen (X : FDRep k G2) (x : X.V.obj) : X.ρ gen (X.ρ gen x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, gen_mul_gen, map_one, Module.End.one_apply]

/-- The action of the group of order two is determined by the action of the generator. -/
lemma linearMap_ext_of_gen {X Y : FDRep k G2} (l : X.V.obj →ₗ[k] Y.V.obj)
    (hl : ∀ x, l (X.ρ gen x) = Y.ρ gen (l x)) : ∀ h : G2, l ∘ₗ X.ρ h = Y.ρ h ∘ₗ l := by
  intro h
  rcases eq_one_or_eq_gen h with rfl | rfl
  · rw [map_one, map_one]
    rfl
  · exact LinearMap.ext hl

/-- The covering map `X × X → X`, `(v, w) ↦ v + gen • w`, is equivariant. -/
noncomputable def coverπ (X : FDRep k G2) : cover X ⟶ X :=
  homOfLinear (X := cover X) (Y := X)
    (LinearMap.fst k X.V.obj X.V.obj + X.ρ gen ∘ₗ LinearMap.snd k X.V.obj X.V.obj)
    (linearMap_ext_of_gen _ fun p => by
      change _ + _ = X.ρ gen (p.1 + X.ρ gen p.2)
      erw [cover_rho_gen]
      rw [map_add, rho_gen_gen]
      exact add_comm _ _)

/-- The covering map sends `(v, w)` to `v + gen • w`. -/
lemma coverπ_apply (X : FDRep k G2) (p : X.V.obj × X.V.obj) :
    (coverπ X).hom.hom.hom p = p.1 + X.ρ gen p.2 := rfl

/-- The covering map is an epimorphism: `(v, 0) ↦ v`. -/
theorem epi_coverπ (X : FDRep k G2) : Epi (coverπ X) :=
  epi_of_surjective _ fun v => ⟨(v, 0), by simp [coverπ_apply]⟩

/-- The free cover is projective: a morphism out of `X × X` is determined by its restriction to
the first factor, whose linear lift `l` gives the equivariant lift `(v, w) ↦ l v + gen • l w`. -/
theorem projective_cover (X : FDRep k G2) : Projective (cover X) :=
  ⟨fun {E Y} f e _ => by
    let f₀ : X.V.obj →ₗ[k] Y.V.obj := f.hom.hom.hom ∘ₗ LinearMap.inl k X.V.obj X.V.obj
    obtain ⟨l, hl⟩ := Module.projective_lifting_property e.hom.hom.hom f₀ (surjective_of_epi e)
    let a : (cover X).V.obj →ₗ[k] E.V.obj :=
      l ∘ₗ LinearMap.fst k X.V.obj X.V.obj + E.ρ gen ∘ₗ l ∘ₗ LinearMap.snd k X.V.obj X.V.obj
    refine ⟨homOfLinear a (linearMap_ext_of_gen _ fun p => ?_), ?_⟩
    · change a ((cover X).ρ gen p) = E.ρ gen (l p.1 + E.ρ gen (l p.2))
      erw [cover_rho_gen]
      rw [map_add, rho_gen_gen]
      exact add_comm _ _
    · ext p
      change e.hom.hom.hom (l p.1 + E.ρ gen (l p.2)) = f.hom.hom.hom p
      have hl' : ∀ v, e.hom.hom.hom (l v) = f.hom.hom.hom (v, 0) := fun v =>
        LinearMap.congr_fun hl v
      have hsw : f.hom.hom.hom (0, p.2) = Y.ρ gen (f.hom.hom.hom (p.2, 0)) := by
        have h := hom_apply_rho f gen ((p.2, 0) : X.V.obj × X.V.obj)
        erw [cover_rho_gen] at h
        exact h
      rw [map_add, hom_apply_rho, hl', hl', ← hsw]
      exact (map_add f.hom.hom.hom _ _).symm.trans
        (congrArg f.hom.hom.hom (Prod.ext (add_zero p.1) (zero_add p.2)))⟩

end Cover

section FTwo

/-- In a vector space over `ZMod 2` every vector is its own negative: `v + v = 0`. -/
lemma add_self_eq_zero_two {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- The trivial one-dimensional representation `ZMod 2` of the group of order two. -/
noncomputable abbrev trivTwo : FDRep (ZMod 2) G2 :=
  FDRep.of (Representation.trivial (ZMod 2) G2 (ZMod 2))

/-- A representation of the group of order two over `ZMod 2` on which the generator acts
trivially and which has a nonzero vector is not projective: a section of the free cover would
send that vector to a swap-fixed pair `(u, u)`, whose image `u + u` is zero. -/
theorem not_projective_of_fixed (X : FDRep (ZMod 2) G2) (hX : ∀ x, X.ρ gen x = x)
    (x : X.V.obj) (hx : x ≠ 0) : ¬ Projective X := by
  intro hP
  have := epi_coverπ X
  let s : X ⟶ cover X := Projective.factorThru (𝟙 X) (coverπ X)
  have hs : s ≫ coverπ X = 𝟙 X := Projective.factorThru_comp _ _
  have hfix : (cover X).ρ gen (s.hom.hom.hom x) = s.hom.hom.hom x := by
    rw [← hom_apply_rho, hX]
  erw [cover_rho_gen] at hfix
  have h1 : (s.hom.hom.hom x : X.V.obj × X.V.obj).2 = (s.hom.hom.hom x : X.V.obj × X.V.obj).1 :=
    congrArg (fun q : X.V.obj × X.V.obj => q.1) hfix
  have h2 : x = (s.hom.hom.hom x : X.V.obj × X.V.obj).1 +
      X.ρ gen (s.hom.hom.hom x : X.V.obj × X.V.obj).2 :=
    (congrArg (fun φ : X ⟶ X => φ.hom.hom.hom x) hs).symm
  rw [hX, h1, add_self_eq_zero_two] at h2
  exact hx h2

/-- Every simple representation of the group of order two over `ZMod 2` is trivial: for a
nonzero vector `v`, either `v + gen • v` is a nonzero fixed vector or it is zero and `v` itself
is fixed; the line it spans is a subrepresentation, hence everything. -/
theorem nonempty_iso_trivTwo_of_simple (X : FDRep (ZMod 2) G2) [Simple X] :
    Nonempty (X ≅ trivTwo) := by
  obtain ⟨v, hv⟩ : ∃ v : X.V.obj, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply id_nonzero X
    ext x
    exact (hcon _).trans (hcon _).symm
  obtain ⟨u, hu, hfix⟩ : ∃ u : X.V.obj, u ≠ 0 ∧ X.ρ gen u = u := by
    by_cases hw : v + X.ρ gen v = 0
    · refine ⟨v, hv, ?_⟩
      rw [← add_left_cancel_iff (a := v), hw, add_self_eq_zero_two]
    · refine ⟨_, hw, ?_⟩
      rw [map_add, add_comm]
      congr 1
      exact rho_gen_gen X v
  let l : ZMod 2 →ₗ[ZMod 2] X.V.obj := LinearMap.toSpanSingleton (ZMod 2) X.V.obj u
  let f : trivTwo ⟶ X := homOfLinear l (linearMap_ext_of_gen _ fun c => by
    change l c = X.ρ gen (l c)
    simp [l, hfix])
  have hinj : Function.Injective f.hom.hom.hom := fun a b hab => by
    have : (a - b) • u = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hu)
  have : Mono f := mono_of_injective f hinj
  have hf : f ≠ 0 := fun h0 => hu (by
    have := congrArg (fun φ : trivTwo ⟶ X => φ.hom.hom.hom 1) h0
    simpa [f, homOfLinear, l] using this)
  have : IsIso f := isIso_of_mono_of_nonzero hf
  exact ⟨(asIso f).symm⟩

/-- `FDRep (ZMod 2) (ℤ/2)` is a finite abelian category over `ZMod 2`: finite-dimensional
hom-spaces, objects of finite length, every object covered by its projective free cover, and a
finite set of simple objects accounting for all simples, namely the trivial representation. -/
theorem isFiniteAbelian_two : IsFiniteAbelian (ZMod 2) (FDRep (ZMod 2) G2) :=
  { finiteDimensional_hom := fun _ _ => inferInstance
    isFiniteLengthObject := isFiniteLengthObject
    enoughProjectives := ⟨fun X =>
      have := epi_coverπ X
      ⟨{ p := cover X, projective := projective_cover X, f := coverπ X }⟩⟩
    exists_finset_simple := ⟨{trivTwo}, fun X _ =>
      ⟨trivTwo, Finset.mem_singleton_self _, nonempty_iso_trivTwo_of_simple X⟩⟩ }

/-- The unit of `FDRep (ZMod 2) (ℤ/2)` is not projective. -/
theorem not_projective_unit_two : ¬ Projective (𝟙_ (FDRep (ZMod 2) G2)) :=
  not_projective_of_fixed _ (fun _ => rfl) (id (1 : ZMod 2) : _)
    (one_ne_zero : (1 : ZMod 2) ≠ 0)

/-- The trivial representation `ZMod 2` of the group of order two is not projective. -/
theorem not_projective_trivTwo : ¬ Projective trivTwo :=
  not_projective_of_fixed _ (fun _ => rfl) (1 : ZMod 2) one_ne_zero

end FTwo

end Canon.Models.RepZModTwoRat
