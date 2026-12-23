import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# Finite filtrations with quotients of a given property

Let `Q` be a property of the objects of an abelian category. We study the objects with a finite
filtration by subobjects, such that the successive quotients have the property `Q`. If `Q` is
closed under subobjects, then these objects are closed under subobjects and extensions.

## Main definitions

* `HasFiniteFiltration`: the objects with a finite filtration, such that the quotients have the
  property `Q`.

## Main results

* `HasFiniteFiltration.induction`: induction along the filtration
* `hasFiniteFiltration_of_prop`: the objects with the property `Q` have a finite filtration
* `HasFiniteFiltration.map_functor`: finite filtrations and exact functors
-/

open CategoryTheory Limits Relation ZeroObject

namespace StatementNotions.WebsterWilliamson

variable {C : Type*} [Category* C] [Abelian C] (Q : ObjectProperty C)

/-- The subobject `A` is contained in `B`, and the quotient has the property `Q`. -/
def IsFiltrationStep (X : C) (A B : Subobject X) : Prop :=
  ∃ h : A ≤ B, Q (cokernel (A.ofLE B h))

/-- The objects with a finite filtration, such that the quotients have the property `Q`. -/
def HasFiniteFiltration : ObjectProperty C :=
  fun X ↦ ReflTransGen (IsFiltrationStep Q X) ⊥ ⊤

variable {Q}

/-- A property which holds for the zero objects, and passes from `X₁` to `X₂` in a short exact
sequence whose third object has the property `Q`, holds for every object with a finite filtration
with quotients of property `Q`. -/
theorem HasFiniteFiltration.induction {R : ObjectProperty C} [R.IsClosedUnderIsomorphisms]
    (h₀ : ∀ X, IsZero X → R X)
    (h : ∀ {T : ShortComplex C}, T.ShortExact → R T.X₁ → Q T.X₃ → R T.X₂) {X : C}
    (hX : HasFiniteFiltration Q X) : R X := by
  suffices ∀ B : Subobject X, ReflTransGen (IsFiltrationStep Q X) ⊥ B → R (B : C) from
    R.prop_of_iso (asIso (⊤ : Subobject X).arrow) (this ⊤ hX)
  intro B hB
  induction hB with
  | refl => exact h₀ _ ((isZero_zero C).of_iso Subobject.botCoeIsoZero)
  | @tail A B _ hAB hA =>
    obtain ⟨hle, hQ⟩ := hAB
    exact h (T := .mk (A.ofLE B hle) (cokernel.π _) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ } hA hQ

/-- A step between two subobjects which are given by monomorphisms. -/
private lemma isFiltrationStep_mk [Q.IsClosedUnderIsomorphisms] {X A B : C} (a : A ⟶ X)
    (b : B ⟶ X) [Mono a] [Mono b] (i : A ⟶ B) (h : i ≫ b = a) (hQ : Q (cokernel i)) :
    IsFiltrationStep Q X (Subobject.mk a) (Subobject.mk b) := by
  refine ⟨Subobject.mk_le_mk_of_comm i h, Q.prop_of_iso (cokernel.mapIso i _
    (Subobject.underlyingIso a).symm (Subobject.underlyingIso b).symm ?_) hQ⟩
  rw [← cancel_mono (Subobject.mk b).arrow]
  simp [h]

/-- A monomorphism `f` carries a step between subobjects of `X` to a step between their images. -/
private lemma IsFiltrationStep.map [Q.IsClosedUnderIsomorphisms] {X Y : C} (f : X ⟶ Y) [Mono f]
    {A B : Subobject X} (h : IsFiltrationStep Q X A B) :
    IsFiltrationStep Q Y ((Subobject.map f).obj A) ((Subobject.map f).obj B) := by
  obtain ⟨h, hQ⟩ := h
  rw [← Subobject.mk_arrow A, ← Subobject.mk_arrow B, Subobject.map_mk, Subobject.map_mk]
  exact isFiltrationStep_mk _ _ (A.ofLE B h) (by simp) hQ

/-- A finite filtration of the first object of a short exact sequence, whose third object has the
property `Q`, is prolonged to one of the second object. -/
private lemma hasFiniteFiltration_X₂ [Q.IsClosedUnderIsomorphisms] {T : ShortComplex C}
    (hT : T.ShortExact) (h₁ : HasFiniteFiltration Q T.X₁) (h₃ : Q T.X₃) :
    HasFiniteFiltration Q T.X₂ := by
  have := hT.mono_f
  have := hT.epi_g
  have h := ReflTransGen.lift (Subobject.map T.f).obj (fun _ _ ↦ IsFiltrationStep.map T.f) _ _ h₁
  rw [Function.onFun, Subobject.map_bot, Subobject.map_top] at h
  refine h.tail ?_
  rw [Subobject.top_eq_id]
  exact isFiltrationStep_mk T.f (𝟙 _) T.f (Category.comp_id _) (Q.prop_of_iso
    (hT.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)) h₃)

/-- A zero object has a finite filtration. -/
theorem hasFiniteFiltration_of_isZero {X : C} (hX : IsZero X) : HasFiniteFiltration Q X := by
  have := Subobject.subsingleton_of_isZero hX
  rw [HasFiniteFiltration, Subsingleton.elim (⊤ : Subobject X) ⊥]

/-- An object with the property `Q` has a finite filtration, of one step. -/
theorem hasFiniteFiltration_of_prop [Q.IsClosedUnderIsomorphisms] {X : C} (hX : Q X) :
    HasFiniteFiltration Q X :=
  hasFiniteFiltration_X₂ (T := .mk (0 : 0 ⟶ X) (𝟙 X) zero_comp)
    { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance }
    (hasFiniteFiltration_of_isZero (isZero_zero C)) hX

/-- If `Q` is closed under subobjects, then so is the property of having a finite filtration. -/
instance [Q.IsClosedUnderSubobjects] : (HasFiniteFiltration Q).IsClosedUnderSubobjects where
  prop_of_mono {Y X} i _ hX := by
    let R : ObjectProperty C := fun X ↦ ∀ (Y : C) (i : Y ⟶ X), Mono i → HasFiniteFiltration Q Y
    have : R.IsClosedUnderIsomorphisms := ⟨fun e h Y i _ ↦ h Y (i ≫ e.inv) inferInstance⟩
    refine hX.induction (R := R) (fun X hX Y i _ ↦ hasFiniteFiltration_of_isZero (hX.of_mono i))
      (fun {T} hT h₁ h₃ Y i _ ↦ ?_) Y i inferInstance
    have := hT.mono_f
    have h : (kernel.ι (i ≫ T.g) ≫ i) ≫ T.g = 0 := by simp
    have : Mono (hT.exact.lift _ h ≫ T.f) := by
      rw [hT.exact.lift_f]
      infer_instance
    exact hasFiniteFiltration_X₂
      (T := .mk (kernel.ι (i ≫ T.g)) (cokernel.π _) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ } (h₁ _ (hT.exact.lift _ h) (mono_of_mono _ T.f))
      (Q.prop_of_mono (Abelian.factorThruCoimage (i ≫ T.g)) h₃)

/-- If `Q` is closed under subobjects, then the property of having a finite filtration is closed
under extensions. -/
instance [Q.IsClosedUnderSubobjects] : (HasFiniteFiltration Q).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    let R : ObjectProperty C := fun X ↦ ∀ (Y : C) (g : Y ⟶ X), Epi g →
      HasFiniteFiltration Q (kernel g) → HasFiniteFiltration Q Y
    have : R.IsClosedUnderIsomorphisms := ⟨fun e h Y g _ hg ↦ h Y (g ≫ e.inv) inferInstance
      ((HasFiniteFiltration Q).prop_of_iso (kernelCompMono g e.inv).symm hg)⟩
    have := hS.mono_f
    refine h₃.induction (R := R) (fun X hX Y g _ hg ↦ (HasFiniteFiltration Q).prop_of_mono
      (kernel.lift g (𝟙 Y) (hX.eq_of_tgt _ _)) hg) (fun {T} hT h₁ h₃ Y g _ hg ↦ ?_) S.X₂ S.g
      hS.epi_g ((HasFiniteFiltration Q).prop_of_iso
        (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)) h₁)
    have := hT.mono_f
    have := hT.epi_g
    have h : pullback.fst g T.f ≫ g ≫ T.g = 0 := by
      rw [pullback.condition_assoc, T.zero, comp_zero]
    refine hasFiniteFiltration_X₂ (T := .mk (pullback.fst g T.f) (g ≫ T.g) h)
      { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦
          ⟨pullback.lift k (hT.exact.lift (k ≫ g) (by simpa using hk)) (by simp),
            pullback.lift_fst _ _ _⟩) }
      (h₁ _ (pullback.snd g T.f) inferInstance ((HasFiniteFiltration Q).prop_of_mono
        (kernel.lift g (kernel.ι (pullback.snd g T.f) ≫ pullback.fst g T.f) ?_) hg)) h₃
    rw [Category.assoc, pullback.condition, kernel.condition_assoc, zero_comp]

/-- An exact functor preserves the objects with a finite filtration, if it carries the property of
the quotients to the property of the quotients. -/
theorem HasFiniteFiltration.map_functor [Q.IsClosedUnderSubobjects] {D : Type*} [Category* D]
    [Abelian D] {Q' : ObjectProperty D} {G : D ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (hG : ∀ X, Q' X → Q (G.obj X)) {X : D}
    (h : HasFiniteFiltration Q' X) : HasFiniteFiltration Q (G.obj X) :=
  h.induction (R := (HasFiniteFiltration Q).inverseImage G)
    (fun _ hX ↦ hasFiniteFiltration_of_isZero (G.map_isZero hX))
    fun hT h₁ h₃ ↦ hasFiniteFiltration_X₂ (hT.map_of_exact G) h₁ (hG _ h₃)

end StatementNotions.WebsterWilliamson
