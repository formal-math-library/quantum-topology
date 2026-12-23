/-
Extensions of the unit object of a rigid abelian monoidal category.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.DualProjective
import Canon.Lemmas.TensorCat.SemisimpleSplitting
import Canon.TensorCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Semisimplicity from self-extensions

Let `C` be a rigid abelian monoidal category whose objects have finite length.  Suppose that
for every simple object `V` either the extensions of the unit by `V` split or `V` is a direct
summand of an internal endomorphism object `ᘁW ⊗ W` for some `W` without non-trivial
self-extensions.  Then `C` is semisimple.

An extension of the unit by `V` goes, after tensoring with `W` and pushing out along the map
`W ⊗ V ⟶ W` adjoint to the inclusion, to a self-extension of `W`; a retraction of the latter
gives back a retraction of the former.  So the unit is projective, hence so is every object.

The criterion is meant for the Satake category, where a simple object has no self-extensions
because it is the intermediate extension of the trivial connection of its orbit, and where the
first alternative covers the simple objects outside the component of the base point.

## Main results

* `SatakeCategory.exists_retraction_of_selfExtensionsSplit`: the transfer of splittings.
* `SatakeCategory.nonempty_retract_internalEnd`: where the retractions come from.
* `SatakeCategory.projective_tensorUnit`: a unit whose extensions by simple objects split is
  projective when all objects have finite length.
* `SatakeCategory.isSemisimpleCategory_of_projective`: an abelian category of objects of finite
  length in which all objects are projective is semisimple.
* `SatakeCategory.isSemisimpleCategory_of_internalEnd`: the criterion.
-/

namespace SatakeCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category the pushout of a short exact sequence along a map out of its first
term is a short exact sequence with the same last term. -/
theorem exists_shortExact_pushout {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (ψ : S.X₁ ⟶ Y) :
    ∃ (P : C) (i : Y ⟶ P) (q : P ⟶ S.X₃) (w : i ≫ q = 0) (a : S.X₂ ⟶ P),
      (ShortComplex.mk i q w).ShortExact ∧ S.f ≫ a = ψ ≫ i ∧ a ≫ q = S.g := by
  have := hS.mono_f
  have := hS.epi_g
  let q : pushout S.f ψ ⟶ S.X₃ := pushout.desc S.g 0 (by simp)
  have hw : pushout.inr S.f ψ ≫ q = 0 := pushout.inr_desc _ _ _
  have hq : pushout.inl S.f ψ ≫ q = S.g := pushout.inl_desc _ _ _
  have : Epi q := epi_of_epi_fac hq
  refine ⟨_, pushout.inr S.f ψ, q, hw, pushout.inl S.f ψ, ?_, pushout.condition, hq⟩
  have hc : IsColimit (CokernelCofork.ofπ q hw) := by
    refine CokernelCofork.IsColimit.ofπ' q hw fun {Z} g hg => ?_
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel (pushout.inl S.f ψ ≫ g) (by
      rw [pushout.condition_assoc, hg, comp_zero])
    refine ⟨l, pushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hq]
      exact hl
    · rw [← Category.assoc, hw, zero_comp, hg]
  exact
    { exact := ShortComplex.exact_of_g_is_cokernel _ hc
      mono_f := inferInstanceAs (Mono (pushout.inr S.f ψ))
      epi_g := inferInstanceAs (Epi q) }

/-- In an abelian category the pullback of a short exact sequence along a map into its last
term is a short exact sequence with the same first term. -/
theorem exists_shortExact_pullback {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (ψ : Y ⟶ S.X₃) :
    ∃ (P : C) (i : S.X₁ ⟶ P) (q : P ⟶ Y) (w : i ≫ q = 0) (b : P ⟶ S.X₂),
      (ShortComplex.mk i q w).ShortExact ∧ i ≫ b = S.f ∧ b ≫ S.g = q ≫ ψ := by
  have := hS.mono_f
  have := hS.epi_g
  let i : S.X₁ ⟶ pullback S.g ψ := pullback.lift S.f 0 (by simp)
  have hw : i ≫ pullback.snd S.g ψ = 0 := pullback.lift_snd _ _ _
  have hi : i ≫ pullback.fst S.g ψ = S.f := pullback.lift_fst _ _ _
  have : Mono i := mono_of_mono_fac hi
  refine ⟨_, i, pullback.snd S.g ψ, hw, pullback.fst S.g ψ, ?_, hi, pullback.condition⟩
  have hk : IsLimit (KernelFork.ofι i hw) := by
    refine KernelFork.IsLimit.ofι' i hw fun {W} g hg => ?_
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (g ≫ pullback.fst S.g ψ) (by
      rw [Category.assoc, pullback.condition, reassoc_of% hg, zero_comp])
    refine ⟨l, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hi]
      exact hl
    · rw [Category.assoc, hw, comp_zero, hg]
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ hk
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (pullback.snd S.g ψ)) }

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- If every self-extension of `W` splits and `V` is a retract of `ᘁW ⊗ W`, then every
extension of the unit object by `V` splits. -/
theorem exists_retraction_of_selfExtensionsSplit {V W : C}
    (hW : ∀ (P : C) (i : W ⟶ P) (q : P ⟶ W) (w : i ≫ q = 0),
      (ShortComplex.mk i q w).ShortExact → ∃ r : P ⟶ W, i ≫ r = 𝟙 W)
    (h : Retract V ((ᘁW : C) ⊗ W)) {E : C} {f : V ⟶ E} {g : E ⟶ 𝟙_ C} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    ∃ r : E ⟶ V, f ≫ r = 𝟙 V := by
  have := MonoidalCategory.preservesFiniteLimits_tensorLeft_of_hasRightDual W
  have := MonoidalCategory.preservesFiniteColimits_tensorLeft_of_hasLeftDual W
  let adj := fun X : C => tensorLeftHomEquiv X (ᘁW : C) W W
  let ψ : W ⊗ V ⟶ W := (adj V).symm h.i
  have hex : (ShortComplex.mk (W ◁ f) (W ◁ g ≫ (ρ_ W).hom) (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, w, MonoidalPreadditive.whiskerLeft_zero, zero_comp])).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := (ShortComplex.mk f g w).map (tensorLeft W))
        (Iso.refl _) (Iso.refl _) (ρ_ W)
        ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _))
      (hS.map_of_exact (tensorLeft W))
  obtain ⟨P, i, q, wP, a, hP, ha, -⟩ := exists_shortExact_pushout hex ψ
  obtain ⟨r, hr⟩ := hW P i q wP hP
  have hg : W ◁ f ≫ a ≫ r = ψ := by
    rw [reassoc_of% ha, hr, Category.comp_id]
  refine ⟨adj E (a ≫ r) ≫ h.r, ?_⟩
  have hnat : f ≫ adj E (a ≫ r) = h.i := by
    apply (adj V).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    exact hg
  rw [reassoc_of% hnat, h.retract]

/-- A simple object `V` is a retract of `ᘁW ⊗ W` as soon as `W ⊗ V` has a non-zero morphism to
`W` and simple subobjects of `ᘁW ⊗ W` are direct summands. -/
theorem nonempty_retract_internalEnd {V W : C} [Simple V]
    (hsplit : ∀ (f : V ⟶ (ᘁW : C) ⊗ W), Mono f → ∃ r, f ≫ r = 𝟙 V)
    {ψ : W ⊗ V ⟶ W} (hψ : ψ ≠ 0) : Nonempty (Retract V ((ᘁW : C) ⊗ W)) := by
  have h0 : tensorLeftHomEquiv V (ᘁW : C) W W ψ ≠ 0 := by
    intro h
    apply hψ
    rw [← (tensorLeftHomEquiv V (ᘁW : C) W W).symm_apply_apply ψ, h]
    simp [tensorLeftHomEquiv]
  obtain ⟨r, hr⟩ := hsplit _ (mono_of_nonzero_from_simple h0)
  exact ⟨⟨_, r, hr⟩⟩

omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] in
/-- An object all of whose subobjects are direct summands maps non-trivially to each of its
non-zero subquotients. -/
theorem exists_ne_zero_of_subquotient {P A W : C} (hsplit : ∀ (i : A ⟶ P), Mono i →
      ∃ r, i ≫ r = 𝟙 A) (i : A ⟶ P) [Mono i] {p : A ⟶ W} (hp : p ≠ 0) :
    ∃ ψ : P ⟶ W, ψ ≠ 0 := by
  obtain ⟨r, hr⟩ := hsplit i inferInstance
  exact ⟨r ≫ p, fun h => hp (by rw [← Category.id_comp p, ← hr, Category.assoc, h, comp_zero])⟩

end Monoidal

/-- If every extension of `P` by a simple object splits, then every extension of `P` by an
object of finite length splits. -/
theorem exists_section_of_hasFiniteLength {P : C}
    (hP : ∀ (Z E : C) (f : Z ⟶ E) (g : E ⟶ P) (w : f ≫ g = 0), Simple Z →
      (ShortComplex.mk f g w).ShortExact → ∃ s : P ⟶ E, s ≫ g = 𝟙 P)
    {K : C} (hK : TensorCat.HasFiniteLength K) {E : C} {f : K ⟶ E} {g : E ⟶ P}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    ∃ s : P ⟶ E, s ≫ g = 𝟙 P := by
  induction hK generalizing E with
  | zero X hX =>
    have := hS.isIso_g_iff.2 hX
    exact ⟨inv g, IsIso.inv_hom_id g⟩
  | @step X Y Z i p w' hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have : Mono f := hS.mono_f
    obtain ⟨E', f', g', wE', a, hE', ha, hag⟩ := exists_shortExact_pushout hS p
    obtain ⟨s, hs⟩ := hP Z E' f' g' wE' hZ hE'
    dsimp at f' g' ha hag a
    -- `E ⟶ E'` has kernel `X`; its pullback along the section is an extension by `X`
    have hwa : (i ≫ f) ≫ a = 0 := by
      rw [Category.assoc, ha, reassoc_of% w', zero_comp]
    have : Mono f' := hE'.mono_f
    have hka : IsLimit (KernelFork.ofι (i ≫ f) hwa) := by
      refine KernelFork.IsLimit.ofι' _ _ fun {V} l hl => ?_
      obtain ⟨l', hl'⟩ := KernelFork.IsLimit.lift' hS.fIsKernel l (by
        change l ≫ g = 0
        rw [← hag, reassoc_of% hl, zero_comp])
      have h0 : l' ≫ p = 0 := by
        rw [← cancel_mono f', Category.assoc, ← ha, ← Category.assoc, zero_comp]
        exact (congrArg (· ≫ a) hl').trans hl
      obtain ⟨l'', hl''⟩ := KernelFork.IsLimit.lift'
        (Abelian.monoIsKernelOfCokernel _ hp) l' h0
      exact ⟨l'', (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hl'').trans hl')⟩
    have hmono : Mono (i ≫ f) := mono_comp i f
    have hmid : (ShortComplex.mk (i ≫ f) a hwa).Exact :=
      ShortComplex.exact_of_f_is_kernel _ hka
    have : Epi p := epi_of_isColimit_cofork hp
    have hepi : Epi a := by
      refine Preadditive.epi_of_cancel_zero _ fun {W} m hm => ?_
      have hf : f' ≫ m = 0 := by
        rw [← cancel_epi p, ← Category.assoc, ← ha, Category.assoc, hm, comp_zero, comp_zero]
      obtain ⟨m', hm'⟩ := CokernelCofork.IsColimit.desc' hE'.gIsCokernel m hf
      change g' ≫ m' = m at hm'
      have : Epi g := hS.epi_g
      have : m' = 0 := by
        rw [← cancel_epi g, comp_zero, ← hag, Category.assoc, hm', hm]
      rw [← hm', this, comp_zero]
    have hsub : (ShortComplex.mk (i ≫ f) a hwa).ShortExact :=
      { exact := hmid, mono_f := hmono, epi_g := hepi }
    obtain ⟨Q, j, q, wQ, b, hQ, -, hb⟩ := exists_shortExact_pullback hsub s
    obtain ⟨t, ht⟩ := ih hQ
    refine ⟨t ≫ b, ?_⟩
    calc (t ≫ b) ≫ g = t ≫ (b ≫ a) ≫ g' := by simp [Category.assoc, hag]
      _ = t ≫ (q ≫ s) ≫ g' := congrArg (fun x => t ≫ x ≫ g') hb
      _ = 𝟙 P := by rw [Category.assoc, hs, Category.comp_id, ht]

/-- An object is projective when all objects have finite length and every extension of it by a
simple object splits. -/
theorem projective_of_simple_extensions_split {P : C} (hfl : ∀ X : C, TensorCat.HasFiniteLength X)
    (hP : ∀ (Z E : C) (f : Z ⟶ E) (g : E ⟶ P) (w : f ≫ g = 0), Simple Z →
      (ShortComplex.mk f g w).ShortExact → ∃ s : P ⟶ E, s ≫ g = 𝟙 P) : Projective P where
  factors {A B} u e _ := by
    have hex : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e) }
    obtain ⟨Q, j, q, wQ, b, hQ, -, hb⟩ := exists_shortExact_pullback hex u
    obtain ⟨t, ht⟩ := exists_section_of_hasFiniteLength hP (hfl _) hQ
    exact ⟨t ≫ b, (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hb).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) ht).trans (Category.id_comp u))))⟩

/-- An abelian category of objects of finite length in which every object is projective is
semisimple. -/
theorem isSemisimpleCategory_of_projective (hfl : ∀ X : C, TensorCat.HasFiniteLength X)
    (hproj : ∀ X : C, Projective X) : IsSemisimpleCategory C where
  isSemisimpleObject X := by
    suffices TensorCat.IsSemisimpleObject X by
      obtain ⟨n, T, c, hT, hc, ⟨e⟩⟩ := this
      exact ⟨n, T, c, hT, hc, ⟨e.symm⟩⟩
    induction hfl X with
    | zero X h => exact TensorCat.isSemisimpleObject_of_isZero h
    | @step X Y Z i p w hi hp _ hZ ih =>
      obtain ⟨hp⟩ := hp
      have : Epi p := epi_of_isColimit_cofork hp
      have hex : (ShortComplex.mk i p w).ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ hp
          mono_f := hi
          epi_g := inferInstanceAs (Epi p) }
      have : Projective (ShortComplex.mk i p w).X₃ := hproj Z
      let σ := hex.splittingOfProjective
      exact TensorCat.isSemisimpleObject_of_binaryBicone
        (A := Z) (B := X)
        { pt := Y, fst := p, snd := σ.r, inl := σ.s, inr := i
          inl_fst := σ.s_g, inl_snd := σ.s_r, inr_fst := w, inr_snd := σ.f_r }
        (isBinaryBilimitOfTotal _ ((add_comm _ _).trans σ.id)) hZ ih
  comp_ne_zero {X Y Z} _ _ _ {f g} hf hg := by
    have := isIso_of_hom_simple hf
    simpa [Preadditive.IsIso.comp_left_eq_zero] using hg
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- In a rigid monoidal category whose objects have finite length the tensor unit is projective
when, for every simple object `V`, its extensions by `V` split or `V` is a retract of `ᘁW ⊗ W`
for some `W` without non-trivial self-extensions. -/
theorem projective_tensorUnit (hfl : ∀ X : C, TensorCat.HasFiniteLength X)
    (h : ∀ V : C, Simple V →
      (∀ (E : C) (f : V ⟶ E) (g : E ⟶ 𝟙_ C) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact → ∃ r : E ⟶ V, f ≫ r = 𝟙 V) ∨
      ∃ W : C, (∀ (P : C) (i : W ⟶ P) (q : P ⟶ W) (w : i ≫ q = 0),
        (ShortComplex.mk i q w).ShortExact → ∃ r : P ⟶ W, i ≫ r = 𝟙 W) ∧
      Nonempty (Retract V ((ᘁW : C) ⊗ W))) : Projective (𝟙_ C) := by
  refine projective_of_simple_extensions_split hfl fun Z E f g w hZ hS => ?_
  obtain ⟨r, hr⟩ := (h Z hZ).elim (fun hsplit => hsplit E f g w hS)
    fun ⟨W, hW, ⟨hret⟩⟩ => exists_retraction_of_selfExtensionsSplit hW hret hS
  have σ := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact r hr hS.epi_g
  exact ⟨σ.s, σ.s_g⟩

/-- **The criterion.** A rigid abelian monoidal category of objects of finite length is
semisimple when, for every simple object `V`, the extensions of the unit by `V` split or `V` is
a retract of `ᘁW ⊗ W` for some `W` without non-trivial self-extensions. -/
theorem isSemisimpleCategory_of_internalEnd (hfl : ∀ X : C, TensorCat.HasFiniteLength X)
    (h : ∀ V : C, Simple V →
      (∀ (E : C) (f : V ⟶ E) (g : E ⟶ 𝟙_ C) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact → ∃ r : E ⟶ V, f ≫ r = 𝟙 V) ∨
      ∃ W : C, (∀ (P : C) (i : W ⟶ P) (q : P ⟶ W) (w : i ≫ q = 0),
        (ShortComplex.mk i q w).ShortExact → ∃ r : P ⟶ W, i ≫ r = 𝟙 W) ∧
      Nonempty (Retract V ((ᘁW : C) ⊗ W))) : IsSemisimpleCategory C := by
  have hu := projective_tensorUnit hfl h
  refine isSemisimpleCategory_of_projective hfl fun X => ?_
  have := TensorCat.projective_tensor_of_exactPairing (𝟙_ C) X (HasRightDual.rightDual X)
    (HasRightDual.rightDual (HasRightDual.rightDual X))
  exact Projective.of_iso (λ_ X) this

end Monoidal

end SatakeCategory
