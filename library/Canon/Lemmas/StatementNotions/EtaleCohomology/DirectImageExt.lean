import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Extensions and direct images

Let `L ⊣ F` be an adjunction of abelian categories with `L` exact, such as inverse and direct image
for a morphism of sites. An object `M` has no higher direct images if its classes in positive
degrees on the objects `L T` vanish after a cover of `T`, for enough objects `T`. Then the
extensions of `F M` by `T` are those of `M` by `L T`.

## Main definitions

* `EtaleCohomology.IsPushAcyclic`: the higher direct images vanish.

## Main results

* `EtaleCohomology.bijective_pullExt`: extensions of a direct image.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C]

/-- A morphism is an epimorphism if the morphisms from enough objects to its target lift after a
cover. -/
theorem epi_of_isSeparating {G : ObjectProperty C} (hG : G.IsSeparating) {X Y : C} (g : X ⟶ Y)
    (h : ∀ T, G T → ∀ h : T ⟶ Y, ∃ (T' : C) (p : T' ⟶ T) (l : T' ⟶ X), Epi p ∧ l ≫ g = p ≫ h) :
    Epi g where
  left_cancellation u v huv := hG _ _ fun T hT f => by
    obtain ⟨T', p, l, hp, hl⟩ := h T hT f
    rw [← cancel_epi p, ← Category.assoc, ← hl, Category.assoc, huv, ← Category.assoc, hl,
      Category.assoc]

variable {D : Type u'} [Category.{v'} D] [Abelian D] (L : C ⥤ D) {F : D ⥤ C} [HasExt.{w'} D]
  (G : ObjectProperty C)

/-- The classes of `M` in the degrees after `d` on the objects of `G` vanish after a cover. -/
def IsPushAcyclic (d : ℕ) (M : D) : Prop :=
  ∀ T, G T → ∀ (n : ℕ) (x : Ext (L.obj T) M (n + d + 1)), ∃ (T' : C) (p : T' ⟶ T), G T' ∧ Epi p ∧
    (Ext.mk₀ (L.map p)).comp x (zero_add _) = 0

variable {L G} {d : ℕ}

theorem IsPushAcyclic.of_eq_zero {M : D}
    (h : ∀ T, G T → ∀ (n : ℕ) (x : Ext (L.obj T) M (n + 1)), x = 0) : IsPushAcyclic L G d M :=
  fun T hT n x => ⟨T, 𝟙 T, hT, inferInstance, by rw [h T hT (n + d) x, Ext.comp_zero]⟩

theorem IsPushAcyclic.of_injective (M : D) [Injective M] : IsPushAcyclic L G d M :=
  .of_eq_zero fun _ _ _ x => x.eq_zero_of_injective

theorem IsPushAcyclic.of_iso {M M' : D} (h : IsPushAcyclic L G d M) (e : M ≅ M') :
    IsPushAcyclic L G d M' := fun T hT n x => by
  obtain ⟨T', p, hT', hp, h⟩ := h T hT n (x.comp (Ext.mk₀ e.inv) (add_zero _))
  refine ⟨T', p, hT', hp, ?_⟩
  have := congrArg (fun y => Ext.comp y (Ext.mk₀ e.hom) (add_zero _)) h
  simpa using this

/-- The cokernel of an embedding in an acyclic object. -/
theorem IsPushAcyclic.of_shortExact_of_eq_zero {S : ShortComplex D} (hS : S.ShortExact)
    (hS₂ : ∀ T, G T → ∀ (n : ℕ) (x : Ext (L.obj T) S.X₂ (n + 1)), x = 0) {e : ℕ} (he : d ≤ e + 1)
    (h : IsPushAcyclic L G d S.X₁) : IsPushAcyclic L G e S.X₃ := by
  intro T hT n x
  obtain ⟨c, hc⟩ : ∃ c, c + d + 1 = n + e + 2 := ⟨n + e + 1 - d, by lia⟩
  obtain ⟨T', p, hT', hp, h⟩ := h T hT c (x.comp hS.extClass hc.symm)
  refine ⟨T', p, hT', hp, ?_⟩
  rw [← Ext.comp_assoc (a₁₂ := n + e + 1) _ _ _ (zero_add _) hc.symm (by lia)] at h
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS _ hc.symm h
  rw [← hy, hS₂ T' hT' (n + e) y, Ext.zero_comp]

theorem IsPushAcyclic.of_shortExact {S : ShortComplex D} (hS : S.ShortExact) [Injective S.X₂]
    {e : ℕ} (he : d ≤ e + 1) (h : IsPushAcyclic L G d S.X₁) : IsPushAcyclic L G e S.X₃ :=
  h.of_shortExact_of_eq_zero hS (fun _ _ _ x => x.eq_zero_of_injective) he

variable (adj : L ⊣ F) (hG : G.IsSeparating)

include adj hG

/-- Direct image keeps an epimorphism whose kernel has no higher direct images. -/
theorem IsPushAcyclic.epi_map {S : ShortComplex D} (hS : S.ShortExact)
    (h : IsPushAcyclic L G 0 S.X₁) : Epi (F.map S.g) := by
  refine epi_of_isSeparating hG _ fun T hT f => ?_
  obtain ⟨T', p, -, hp, h⟩ := h T hT 0
    ((Ext.mk₀ ((adj.homEquiv _ _).symm f)).comp hS.extClass (zero_add 1))
  rw [Ext.mk₀_comp_mk₀_assoc] at h
  obtain ⟨ℓ₀, hℓ⟩ := Ext.covariant_sequence_exact₃ _ hS _ rfl h
  obtain ⟨ℓ, rfl⟩ := (Ext.mk₀_bijective _ _).2 ℓ₀
  rw [Ext.mk₀_comp_mk₀] at hℓ
  refine ⟨T', p, adj.homEquiv _ _ ℓ, hp, ?_⟩
  rw [← adj.homEquiv_naturality_right, (Ext.mk₀_bijective _ _).1 hℓ, adj.homEquiv_naturality_left,
    Equiv.apply_symm_apply]

/-- Direct image keeps short exact sequences that begin with an object without higher direct
images. -/
theorem IsPushAcyclic.map_shortExact [Abelian C] [L.Additive] {S : ShortComplex D}
    (hS : S.ShortExact) (h : IsPushAcyclic L G 0 S.X₁) (hz : F.map S.f ≫ F.map S.g = 0) :
    (ShortComplex.mk (F.map S.f) (F.map S.g) hz).ShortExact := by
  have := adj.rightAdjoint_preservesLimits
  have := adj.right_adjoint_additive
  have := hS.mono_f
  have : Mono (F.map S.f) := inferInstance
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (isLimitForkMapOfIsLimit' F S.zero hS.fIsKernel)
      epi_g := h.epi_map adj hG hS }

omit hG

variable [Abelian C] [HasExt.{w} C] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

/-- The extensions of `M` by `L T` that come from the extensions of `F M` by `T`. -/
noncomputable def pullExt (T : C) (M : D) (n : ℕ) : Ext T (F.obj M) n →+ Ext (L.obj T) M n :=
  ((Ext.mk₀ (adj.counit.app M)).postcomp (L.obj T) (add_zero n)).comp
    (L.mapExtAddHom T (F.obj M) n)

theorem pullExt_apply (T : C) (M : D) (n : ℕ) (x : Ext T (F.obj M) n) :
    pullExt adj T M n x =
      (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app M)) (add_zero n) :=
  rfl

theorem pullExt_mk₀ (T : C) (M : D) (f : T ⟶ F.obj M) :
    pullExt adj T M 0 (Ext.mk₀ f) = Ext.mk₀ ((adj.homEquiv _ _).symm f) := by
  rw [pullExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, adj.homEquiv_counit]

theorem bijective_pullExt_zero (T : C) (M : D) : Function.Bijective (pullExt adj T M 0) := by
  rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective T (F.obj M))]
  have : pullExt adj T M 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ (adj.homEquiv _ _).symm :=
    funext (pullExt_mk₀ adj T M)
  exact this ▸ (Ext.mk₀_bijective _ M).comp (adj.homEquiv _ _).symm.bijective

theorem pullExt_comp_mk₀ {M N : D} (f : M ⟶ N) (T : C) (n : ℕ) (x : Ext T (F.obj M) n) :
    pullExt adj T N n (x.comp (Ext.mk₀ (F.map f)) (add_zero n)) =
      (pullExt adj T M n x).comp (Ext.mk₀ f) (add_zero n) := by
  rw [pullExt_apply, pullExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀]
  exact congrArg (fun g => (x.mapExactFunctor L).comp (Ext.mk₀ g) (add_zero n))
    (adj.counit.naturality f)

/-- A map from a short exact sequence to the direct image of another, and the classes of the two
sequences. -/
theorem pullExt_comp_extClass {S : ShortComplex D} (hS : S.ShortExact) {S' : ShortComplex C}
    (hS' : S'.ShortExact) {a : S'.X₁ ⟶ F.obj S.X₁} {b : S'.X₂ ⟶ F.obj S.X₂} {c : S'.X₃ ⟶ F.obj S.X₃}
    (hab : S'.f ≫ b = a ≫ F.map S.f) (hbc : S'.g ≫ c = b ≫ F.map S.g) (T : C) {n m : ℕ}
    (hn : n + 1 = m) (x : Ext T S'.X₃ n) :
    pullExt adj T S.X₁ m ((x.comp hS'.extClass hn).comp (Ext.mk₀ a) (add_zero _)) =
      (pullExt adj T S.X₃ n (x.comp (Ext.mk₀ c) (add_zero n))).comp hS.extClass hn := by
  let τ : S'.map L ⟶ S :=
    { τ₁ := (adj.homEquiv _ _).symm a
      τ₂ := (adj.homEquiv _ _).symm b
      τ₃ := (adj.homEquiv _ _).symm c
      comm₁₂ := (adj.homEquiv_naturality_right_symm a S.f).symm.trans
        ((congrArg _ hab.symm).trans (adj.homEquiv_naturality_left_symm S'.f b))
      comm₂₃ := (adj.homEquiv_naturality_right_symm b S.g).symm.trans
        ((congrArg _ hbc.symm).trans (adj.homEquiv_naturality_left_symm S'.g c)) }
  have h := ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact L) hS τ
  have key : ∀ {M : D} {K : C} {m : ℕ} (y : Ext T K m) (f : K ⟶ F.obj M),
      pullExt adj T M m (y.comp (Ext.mk₀ f) (add_zero m)) =
        (y.mapExactFunctor L).comp (Ext.mk₀ ((adj.homEquiv _ _).symm f)) (add_zero m) := by
    intro M K m y f
    rw [pullExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, adj.homEquiv_counit]
  rw [key, key, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  exact (congrArg (Ext.comp (x.mapExactFunctor L) · hn) h).trans
    (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

variable {adj} in
/-- **Extensions of a direct image.** If `M` has no higher direct images, the extensions of `F M` by
`T` are those of `M` by `L T`. -/
theorem bijective_pullExt [EnoughInjectives D] (hG : G.IsSeparating) {M : D}
    (h : IsPushAcyclic L G 0 M) (T : C) (n : ℕ) : Function.Bijective (pullExt adj T M n) := by
  induction n generalizing M with
  | zero => exact bijective_pullExt_zero adj T M
  | succ n ih =>
    have := adj.right_adjoint_additive
    let I : InjectivePresentation M := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have : Injective (F.obj S.X₂) := Injective.injective_of_adjoint adj _
    have hS' := h.map_shortExact adj hG hS (by rw [← F.map_comp, S.zero, F.map_zero])
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ (F.map S.g)).postcomp T (add_zero n)) (hS'.extClass.postcomp T rfl)
      ((Ext.mk₀ S.g).postcomp (L.obj T) (add_zero n)) (hS.extClass.postcomp (L.obj T) rfl)
      (pullExt adj T S.X₂ n) (pullExt adj T S.X₃ n) (pullExt adj T S.X₁ (n + 1))
      (by ext x; exact (pullExt_comp_mk₀ adj S.g T n x).symm)
      (by
        ext x
        have h := pullExt_comp_extClass adj hS hS' (a := 𝟙 _) (b := 𝟙 _) (c := 𝟙 _) (by simp)
          (by simp) T rfl x
        simpa using h.symm)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' T hS' n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' (L.obj T) hS n (n + 1) rfl))
      (ih (.of_injective _)).surjective (ih (h.of_shortExact hS (Nat.zero_le _)))
      (fun x => Ext.covariant_sequence_exact₁ _ hS' x (Ext.eq_zero_of_injective _) rfl)
      (fun x => Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl)

end StatementNotions.EtaleCohomology
