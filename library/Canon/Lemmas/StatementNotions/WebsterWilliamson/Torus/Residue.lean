import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinDirect

/-!
# The residue

Let `L ⊣ F` be inverse and direct image, and let `0 ⟶ M ⟶ X ⟶ Y ⟶ 0` be a short exact sequence whose
second term has no cohomology. If `T` has no cohomology in positive degrees, then the classes of
degree one of `M` on `L T` are the maps from `T` to the first direct image of `M`.

## Main results

* `EtaleCohomology.exists_residue`
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (R : Type*) [CommRing R]
  [Linear R C]

/-- Isomorphisms of extensions that are compatible with endomorphisms of the first objects. -/
theorem extCongr_mk₀_comp {X X' Y Y' : C} {e : X ≅ X'} (f : Y ≅ Y') {n : ℕ} {u : X ⟶ X}
    {u' : X' ⟶ X'} (h : e.inv ≫ u = u' ≫ e.inv) (x : Ext X Y n) :
    extCongr R e f n ((Ext.mk₀ u).comp x (zero_add n)) =
      (Ext.mk₀ u').comp (extCongr R e f n x) (zero_add n) := by
  change ((Ext.mk₀ e.inv).comp ((Ext.mk₀ u).comp x (zero_add n)) (zero_add n)).comp (Ext.mk₀ f.hom)
    (add_zero n) = (Ext.mk₀ u').comp (((Ext.mk₀ e.inv).comp x (zero_add n)).comp (Ext.mk₀ f.hom)
      (add_zero n)) (zero_add n)
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]

variable {R} in
/-- The extensions of degree zero, if every map is a multiple of an eigenvector. -/
theorem ext_zero_of_bijective {X Y : C} {u : X ⟶ Y} (hu : Function.Bijective fun c : R ↦ c • u)
    {f : X ⟶ X} {r : R} (hf : f ≫ u = r • u) : Nonempty (Ext X Y 0 ≃ₗ[R] R) ∧
      ∀ x : Ext X Y 0, (Ext.mk₀ f).comp x (zero_add 0) = r • x := by
  refine ⟨⟨Ext.linearEquiv₀.trans
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ u) hu).symm⟩, fun x ↦ ?_⟩
  obtain ⟨f', rfl⟩ := Ext.homEquiv₀.symm.surjective x
  obtain ⟨c, rfl⟩ := hu.2 f'
  simp [hf, smul_comm c, Ext.mk₀_smul]

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [Linear R D] {L : C ⥤ D}
  [L.Additive] [L.Linear R] {F : D ⥤ C} [F.PreservesZeroMorphisms] {adj : L ⊣ F}
  {S : ShortComplex D} (hS : S.ShortExact) {T : C}

/-- **The residue.** If `T` has no cohomology in positive degrees, then the classes of degree one on
`L T` are the maps from `T` to the first direct image. -/
theorem exists_residue (h₂ : ∀ x : Ext (L.obj T) S.X₂ 1, x = 0)
    (h₁ : ∀ x : Ext T (F.obj S.X₁) 1, x = 0)
    (h : ∀ x : Ext T (TwoExtension.direct adj hS).Q 1, x = 0) :
    ∃ e : Ext (L.obj T) S.X₁ 1 ≃ₗ[R] (T ⟶ cokernel (F.map S.g)),
      ∀ (f : T ⟶ T) x, e ((Ext.mk₀ (L.map f)).comp x (zero_add 1)) = f ≫ e x := by
  have := adj.right_adjoint_additive
  let E := TwoExtension.direct adj hS
  have hl := E.shortExact_left
  have hr := E.shortExact_right
  have hpj : E.p ≫ E.j = F.map S.g := Abelian.image.fac _
  let φ : (T ⟶ F.obj S.X₃) →ₗ[R] Ext (L.obj T) S.X₁ 1 :=
    { toFun := boundary adj hS
      map_add' y z := by
        rw [boundary, ← adj.homAddEquiv_symm_apply, map_add, Ext.mk₀_add, Ext.add_comp]
        rfl
      map_smul' r y := by
        rw [boundary, boundary, adj.homEquiv_counit, adj.homEquiv_counit, L.map_smul,
          Linear.smul_comp, Ext.mk₀_smul, Ext.smul_comp, RingHom.id_apply] }
  let ψ : (T ⟶ F.obj S.X₃) →ₗ[R] (T ⟶ cokernel (F.map S.g)) := Linear.rightComp R T (cokernel.π _)
  have hφ : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (h₂ _) (zero_add 1)
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    exact ⟨adj.homEquiv _ _ y, by
      change boundary adj hS _ = _
      rw [boundary, Equiv.symm_apply_apply]⟩
  have hψ : Function.Surjective ψ := fun f ↦ by
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hr (Ext.mk₀ f) (zero_add 1) (h _)
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    exact ⟨y, (Ext.mk₀_bijective _ _).1 hy⟩
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext y
    have h₀ : φ y = 0 ↔ ∃ v : T ⟶ F.obj S.X₂, v ≫ F.map S.g = y := by
      rw [← φ.map_zero]
      exact (boundary_eq_iff hS).trans (by rw [sub_zero])
    refine h₀.trans ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨v, rfl⟩
      exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (cokernel.condition _)).trans comp_zero)
    · obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₂ _ hr (Ext.mk₀ y)
        ((Ext.mk₀_comp_mk₀ _ _).trans ((congrArg Ext.mk₀ hy).trans (Ext.mk₀_zero _ _)))
      obtain ⟨v, rfl⟩ := Ext.covariant_sequence_exact₃ _ hl w (zero_add 1) (h₁ _)
      obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective _ _).2 v
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.assoc] at hw
      exact ⟨v, (congrArg (v ≫ ·) hpj.symm).trans ((Ext.mk₀_bijective _ _).1 hw)⟩
  let e : Ext (L.obj T) S.X₁ 1 ≃ₗ[R] (T ⟶ cokernel (F.map S.g)) :=
    (φ.quotKerEquivOfSurjective hφ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
      ψ.quotKerEquivOfSurjective hψ
  have he (y : T ⟶ F.obj S.X₃) : e (φ y) = ψ y :=
    congrArg (fun z ↦ ψ.quotKerEquivOfSurjective hψ (Submodule.quotEquivOfEq _ _ hker z))
      ((LinearEquiv.symm_apply_eq _).2 rfl : (φ.quotKerEquivOfSurjective hφ).symm (φ y) =
        Submodule.Quotient.mk y)
  refine ⟨e, fun f x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hφ x
  exact (congrArg e (boundary_comp hS f y).symm).trans ((he _).trans ((Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) (he y).symm)))

end StatementNotions.EtaleCohomology
