import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt

/-!
# The Gysin sequence of a direct image

Let `L ⊣ F` be inverse and direct image. The direct image of a short exact sequence
`0 ⟶ M ⟶ X ⟶ Y ⟶ 0` and the cokernel of its second map form a sequence of four terms. If `X` has no
classes of degree one locally and `M` has no direct images after the first one, the class of this
sequence is the connecting map in the Gysin sequence of `M`.

## Main definitions

* `EtaleCohomology.TwoExtension.direct`: the sequence of four terms.
* `EtaleCohomology.TwoExtension.ofIso`, `EtaleCohomology.TwoExtension.map`: its functoriality.

## Main results

* `EtaleCohomology.isGysin_direct`: the Gysin sequence.
* `EtaleCohomology.IsGysin.map_eq_zero_iff`: the classes whose inverse image vanishes.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {F : D ⥤ C} (adj : L ⊣ F) {S : ShortComplex D} (hS : S.ShortExact)

/-- The direct image of a short exact sequence and the cokernel of its second map. -/
def TwoExtension.direct [F.PreservesZeroMorphisms] :
    TwoExtension (cokernel (F.map S.g)) (F.obj S.X₁) :=
  have := adj.rightAdjoint_preservesLimits
  have := hS.mono_f
  have : Mono (F.map S.f) := inferInstance
  .ofExact (ShortComplex.exact_of_f_is_kernel
    (.mk (F.map S.f) (F.map S.g) (by rw [← F.map_comp, S.zero, F.map_zero]))
      (isLimitForkMapOfIsLimit' F S.zero hS.fIsKernel))

variable {adj} [HasExt.{w'} D] [HasExt.{w} C] {G : ObjectProperty C} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- **The Gysin sequence.** -/
theorem isGysin_direct [F.PreservesZeroMorphisms] [EnoughInjectives D] (hG : G.IsSeparating)
    (hG' : LiftsLocally G) (h : IsPushAcyclic L G 1 S.X₁)
    (hX : ∀ T, G T → ∀ x : Ext (L.obj T) S.X₂ 1, x = 0) :
    IsGysin adj S.X₁ (.direct adj hS) (𝟙 _) := by
  have := adj.right_adjoint_additive
  let E := TwoExtension.direct adj hS
  refine isGysin hG hG' hS h (E := E) (a := 𝟙 (F.obj S.X₂)) (b := 𝟙 (F.obj S.X₃))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (E.p ≫ ·) (Category.comp_id E.j)).trans
      ((Abelian.image.fac _).trans (Category.id_comp _).symm)) (fun T hT x ↦ ?_) fun T hT y hy ↦ ?_
  · obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (hX T hT _) (zero_add 1)
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    refine ⟨T, 𝟙 T, adj.homEquiv _ _ y, hT, inferInstance, ?_⟩
    change boundary adj hS (adj.homEquiv _ _ y ≫ 𝟙 (F.obj S.X₃)) = _
    rw [L.map_id, Ext.mk₀_id_comp, boundary, Category.comp_id, Equiv.symm_apply_apply, hy]
  · let y' : T ⟶ F.obj S.X₃ := y
    have h₀ : boundary adj hS (0 : T ⟶ F.obj S.X₃) = 0 := by
      rw [boundary, adj.homAddEquiv_symm_zero, Ext.mk₀_zero, Ext.zero_comp]
    obtain ⟨v, hv⟩ := (boundary_eq_iff hS (y := y') (z := 0)).1
      (((congrArg _ (Category.comp_id y').symm).trans hy).trans h₀.symm)
    rw [sub_zero] at hv
    change y' ≫ cokernel.π (F.map S.g) = 0
    rw [← hv, Category.assoc, cokernel.condition, comp_zero]

section Map

variable {R K R' K' : C} (E : TwoExtension R K)

namespace TwoExtension

omit [HasExt.{w} C] in
/-- A sequence of four terms with isomorphic terms at the ends. -/
@[simps]
def ofIso (r : R' ≅ R) (e : K' ≅ K) : TwoExtension R' K' where
  A := E.A
  Q := E.Q
  B := E.B
  i := e.hom ≫ E.i
  p := E.p
  j := E.j
  q := E.q ≫ r.inv
  i_p := by rw [Category.assoc, E.i_p, comp_zero]
  j_q := by rw [← Category.assoc, E.j_q, zero_comp]
  shortExact_left := ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := .mk E.i E.p E.i_p) (S₂ := .mk (e.hom ≫ E.i) E.p _) e.symm (.refl _) (.refl _) (by simp)
    (by simp)) E.shortExact_left
  shortExact_right := ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := .mk E.j E.q E.j_q) (S₂ := .mk E.j (E.q ≫ r.inv) _) (.refl _) (.refl _) r.symm (by simp)
    (by simp)) E.shortExact_right

theorem extClass_ofIso (r : R' ≅ R) (e : K' ≅ K) :
    (E.ofIso r e).extClass.comp (Ext.mk₀ e.hom) (add_zero 2) =
      (Ext.mk₀ r.hom).comp E.extClass (zero_add 2) :=
  extClass_comp (E := E.ofIso r e) (E' := E) (a := 𝟙 E.A) (b := 𝟙 E.B) (Category.comp_id _)
    ((congrArg (E.p ≫ ·) (Category.comp_id E.j)).trans (Category.id_comp _).symm)
    ((Category.assoc _ _ _).trans ((congrArg (E.q ≫ ·) r.inv_hom_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The image of a sequence of four terms under an exact functor. -/
@[simps]
def map (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] :
    TwoExtension (L.obj R) (L.obj K) where
  A := L.obj E.A
  Q := L.obj E.Q
  B := L.obj E.B
  i := L.map E.i
  p := L.map E.p
  j := L.map E.j
  q := L.map E.q
  i_p := by rw [← L.map_comp, E.i_p, L.map_zero]
  j_q := by rw [← L.map_comp, E.j_q, L.map_zero]
  shortExact_left := E.shortExact_left.map_of_exact L
  shortExact_right := E.shortExact_right.map_of_exact L

theorem extClass_map : (E.map L).extClass = E.extClass.mapExactFunctor L := by
  rw [extClass, extClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.mapExactFunctor_extClass]
  rfl

end TwoExtension

variable {E} {M : D} {k : K ⟶ F.obj M} (h : IsGysin adj M E k)

theorem pullExt_comp_mk₀_eq {T : C} {n : ℕ} (x : Ext T K n) :
    pullExt adj T M n (x.comp (Ext.mk₀ k) (add_zero n)) =
      (x.mapExactFunctor L).comp (Ext.mk₀ ((adj.homEquiv _ _).symm k)) (add_zero n) := by
  rw [pullExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, adj.homEquiv_counit]

namespace IsGysin

include h

theorem map_eq_zero_iff [IsIso ((adj.homEquiv _ _).symm k)] {T : C} {n : ℕ} (x : Ext T K (n + 2)) :
    x.mapExactFunctor L = 0 ↔ ∃ r : Ext T R n, r.comp E.extClass rfl = x := by
  rw [← h.pullExt_eq_zero_iff, pullExt_comp_mk₀_eq,
    (bijective_comp_mk₀ _ _ ((adj.homEquiv _ _).symm k)).1.eq_iff' (Ext.zero_comp ..)]

variable [IsIso k] (T : C)

theorem injective_map_one : Function.Injective fun x : Ext T K 1 ↦ x.mapExactFunctor L := by
  have h₁ := (h.injective_pullExt T).comp (bijective_comp_mk₀ T 1 k).1
  have h₂ : (pullExt adj T M 1 ∘ fun x : Ext T K 1 ↦ x.comp (Ext.mk₀ k) (add_zero 1)) =
      (fun y ↦ y.comp (Ext.mk₀ ((adj.homEquiv _ _).symm k)) (add_zero 1)) ∘
        fun x ↦ x.mapExactFunctor L := funext fun x ↦ pullExt_comp_mk₀_eq x
  rw [h₂] at h₁
  exact h₁.of_comp

theorem surjective_map_iff [IsIso ((adj.homEquiv _ _).symm k)] (n : ℕ) :
    (Function.Surjective fun x : Ext T K (n + 1) ↦ x.mapExactFunctor L) ↔
      ∀ r : Ext T R n, r.comp E.extClass rfl = 0 → r = 0 := by
  have h₂ : (pullExt adj T M (n + 1) ∘ fun x : Ext T K (n + 1) ↦
      x.comp (Ext.mk₀ k) (add_zero (n + 1))) =
        (fun y ↦ y.comp (Ext.mk₀ ((adj.homEquiv _ _).symm k)) (add_zero (n + 1))) ∘
          fun x ↦ x.mapExactFunctor L := funext fun x ↦ pullExt_comp_mk₀_eq x
  rw [← h.surjective_pullExt_iff, ← Function.Surjective.of_comp_iff _
    (bijective_comp_mk₀ T (n + 1) k).2, h₂, Function.Surjective.of_comp_iff'
      (bijective_comp_mk₀ (L.obj T) (n + 1) ((adj.homEquiv _ _).symm k))]

end IsGysin

omit [Abelian C] [Abelian D] [HasExt.{w'} D] [HasExt.{w} C] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] in
/-- Maps to an object that is the direct image of its inverse image. -/
theorem bijective_map_of_isIso (k : K ⟶ F.obj M) [IsIso k] [IsIso ((adj.homEquiv _ _).symm k)]
    (T : C) : Function.Bijective fun f : T ⟶ K ↦ L.map f := by
  have h : (fun g ↦ g ≫ (adj.homEquiv _ _).symm k) ∘ (fun f : T ⟶ K ↦ L.map f) =
      (adj.homEquiv _ _).symm ∘ fun f ↦ f ≫ k :=
    funext fun f ↦ (adj.homEquiv_naturality_left_symm f k).symm
  have h' := (isIso_iff_yoneda_map_bijective ((adj.homEquiv _ _).symm k)).1 inferInstance (L.obj T)
  rw [← Function.Bijective.of_comp_iff' h', h]
  exact (adj.homEquiv _ _).symm.bijective.comp
    ((isIso_iff_yoneda_map_bijective k).1 inferInstance T)

end Map

end StatementNotions.EtaleCohomology
