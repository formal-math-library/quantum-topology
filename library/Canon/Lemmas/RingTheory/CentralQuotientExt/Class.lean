import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce

/-!
# The degree two class of a quotient by a central regular element

Let `π : A → B` present `B` as `A/fA` with `f` central and regular, and `g : B → X` an
epimorphism onto a cyclic `B`-module, with kernel `L`; write `m` for the kernel of `A → X`.  The
sequences `0 → X → m/fm → L → 0` and `0 → L → B → X → 0` splice to a class in `Ext²_B(X, X)`,
and a class of `Ext^n_B(X, V)` restricts to zero on `A` exactly when it is a multiple of it.

## Main results

* `IsCentralQuotient.classTwo`: the class.
* `IsCentralQuotient.eq_classTwo_comp_of_map_eq_zero`: the kernel of restriction.
* `IsCentralQuotient.map_classTwo`: naturality in the quotient.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace IsCentralQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)
variable {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X)

/-- The map `A → X`. -/
abbrev cover (_ : IsCentralQuotient π f) :
    ModuleCat.of A A ⟶ (ModuleCat.restrictScalars π).obj X :=
  ModuleCat.ringMap π ≫ (ModuleCat.restrictScalars π).map g

/-- The kernel `m` of `A → X`. -/
abbrev coverKer : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.ker (h.cover g).hom)

/-- The kernel `L` of `B → X`. -/
abbrev baseKer (_ : IsCentralQuotient π f) : ModuleCat.{u} B :=
  ModuleCat.of B (LinearMap.ker g.hom)

/-- The element lies in `m`. -/
theorem mem_coverKer : f ∈ LinearMap.ker (h.cover g).hom := by
  show g (π f) = 0
  rw [h.map_eq_zero, map_zero]

/-- `f` is injective on `m`. -/
theorem coverKer_torsionFree (x : h.coverKer g) (hx : f • x = 0) : x = 0 :=
  Subtype.ext (h.regular _ (congrArg Subtype.val hx))

/-- The map `B → m/fm` sending `1` to the class of `f`. -/
def mulClass : B →ₗ[B] h.reduce.obj (h.coverKer g) :=
  LinearMap.toSpanSingleton B _ (h.mkClass (h.coverKer g) ⟨f, h.mem_coverKer g⟩)

theorem mulClass_map (a : A) :
    h.mulClass g (π a) = h.mkClass (h.coverKer g) (a • ⟨f, h.mem_coverKer g⟩) :=
  h.smul_mkClass a _

theorem ker_le_ker_mulClass :
    LinearMap.ker g.hom ≤ LinearMap.ker (h.mulClass g) := fun b hb => by
  obtain ⟨a, rfl⟩ := h.surjective b
  refine LinearMap.mem_ker.2 ((h.mulClass_map g a).trans (h.mkClass_eq_zero_iff.2 ?_))
  exact ⟨⟨a, hb⟩, Subtype.ext (h.commute a)⟩

variable [Epi g]

/-- The isomorphism `B/L ≅ X`. -/
def baseEquiv (_ : IsCentralQuotient π f) : (B ⧸ LinearMap.ker g.hom) ≃ₗ[B] X :=
  LinearMap.quotKerEquivOfSurjective g.hom ((ModuleCat.epi_iff_surjective g).1 inferInstance)

/-- The map `X → m/fm`, `a ↦ f a`. -/
def inflate : X ⟶ h.reduce.obj (h.coverKer g) :=
  ModuleCat.ofHom (((LinearMap.ker g.hom).liftQ (h.mulClass g) (h.ker_le_ker_mulClass g)) ∘ₗ
    (h.baseEquiv g).symm.toLinearMap)

@[simp]
theorem inflate_apply (b : B) : h.inflate g (g b) = h.mulClass g b := by
  show (LinearMap.ker g.hom).liftQ (h.mulClass g) (h.ker_le_ker_mulClass g)
    ((h.baseEquiv g).symm (g b)) = h.mulClass g b
  rw [show (h.baseEquiv g).symm (g b) = Submodule.Quotient.mk b from
    (h.baseEquiv g).symm_apply_apply (Submodule.Quotient.mk b)]
  rfl

/-- The map `m → L`. -/
def toBaseKer : h.coverKer g ⟶ (ModuleCat.restrictScalars π).obj (h.baseKer g) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (h.baseKer g))
    { toFun := fun x => (⟨π x.1, x.2⟩ : LinearMap.ker g.hom)
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun a x => Subtype.ext (map_mul π a x.1) }

/-- The map `m/fm → L`. -/
def project : h.reduce.obj (h.coverKer g) ⟶ h.baseKer g :=
  h.reduceDesc (h.toBaseKer g)

omit [Epi g] in
@[simp]
theorem project_apply (x : h.coverKer g) :
    h.project g (h.mkClass (h.coverKer g) x) = (⟨π x.1, x.2⟩ : LinearMap.ker g.hom) :=
  rfl

/-- The sequence `0 → X → m/fm → L → 0`. -/
def kerSequence : ShortComplex (ModuleCat.{u} B) :=
  ShortComplex.mk (h.inflate g) (h.project g) (by
    ext y
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance y
    obtain ⟨a, rfl⟩ := h.surjective b
    show (h.project g (h.inflate g (g (π a)))).1 = 0
    rw [inflate_apply, mulClass_map, project_apply]
    show π (a * f) = 0
    rw [map_mul, h.map_eq_zero, mul_zero])

theorem shortExact_kerSequence : (h.kerSequence g).ShortExact := by
  have hg := (ModuleCat.epi_iff_surjective g).1 inferInstance
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ?_
    obtain ⟨x, rfl⟩ := h.mkClass_surjective _ y
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (h.ker_iff x.1).1 (congrArg Subtype.val hx)
      refine ⟨g (π a), ?_⟩
      show h.inflate g (g (π a)) = _
      rw [inflate_apply, mulClass_map]
      exact congrArg (h.mkClass _) (Subtype.ext ((h.commute a).symm.trans ha.symm))
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact ConcreteCategory.congr_hom (h.kerSequence g).zero w
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    obtain ⟨b, rfl⟩ := hg y
    obtain ⟨a, rfl⟩ := h.surjective b
    change h.inflate g (g (π a)) = 0 at hy
    rw [inflate_apply, mulClass_map] at hy
    obtain ⟨z, hz⟩ := h.mkClass_eq_zero_iff.1 hy
    have hza : z.1 = a := sub_eq_zero.1 (h.regular _ (by
      rw [mul_sub, h.commute a]
      exact sub_eq_zero.2 (congrArg Subtype.val hz)))
    rw [← hza]
    exact z.2
  · refine (ModuleCat.epi_iff_surjective _).2 fun l => ?_
    obtain ⟨a, ha⟩ := h.surjective l.1
    refine ⟨h.mkClass (h.coverKer g) ⟨a, ?_⟩, Subtype.ext ha⟩
    show g (π a) = 0
    rw [ha]
    exact l.2

theorem shortExact_base (_ : IsCentralQuotient π f) : g.hom.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer ((ModuleCat.epi_iff_surjective g).1 inferInstance)

/-- The class in `Ext²_B(X, X)` of the quotient `B = A/fA`. -/
def classTwo : Ext.{u} X X 2 :=
  Ext.comp (Y := h.baseKer g) (h.shortExact_base g).extClass
    (h.shortExact_kerSequence g).extClass (by omega)

theorem shortExact_cover : (h.cover g).hom.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer fun y => by
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance y
    obtain ⟨a, rfl⟩ := h.surjective b
    exact ⟨a, rfl⟩

/-- Restriction of a class through `L` computed on `A`. -/
theorem map_extClass_comp {V : ModuleCat.{u} B} {n m : ℕ} (hm : 1 + n = m)
    (y : Ext.{u} (h.baseKer g) V n) :
    (Ext.comp (Y := h.baseKer g) (h.shortExact_base g).extClass y hm).mapExactFunctor
        (ModuleCat.restrictScalars π) =
      Ext.comp (Y := h.coverKer g) (h.shortExact_cover g).extClass
        (h.reduceExt V (h.coverKer g) n ((Ext.mk₀ (h.project g)).comp y (zero_add n))) hm := by
  let φ : (h.cover g).hom.shortComplexKer ⟶
      g.hom.shortComplexKer.map (ModuleCat.restrictScalars π) :=
    { τ₁ := h.toBaseKer g
      τ₂ := ModuleCat.ringMap π
      τ₃ := 𝟙 _
      comm₁₂ := rfl
      comm₂₃ := rfl }
  have e := ShortComplex.ShortExact.extClass_naturality (h.shortExact_cover g)
    ((h.shortExact_base g).map_of_exact (ModuleCat.restrictScalars π)) φ
  have e' : (h.shortExact_cover g).extClass.comp (Ext.mk₀ (h.toBaseKer g)) (add_zero 1) =
      (h.shortExact_base g).extClass.mapExactFunctor (ModuleCat.restrictScalars π) :=
    e.trans ((Ext.mk₀_id_comp _).trans (Ext.mapExactFunctor_extClass _ _).symm)
  have e'' : h.reduceExt V (h.coverKer g) n ((Ext.mk₀ (h.project g)).comp y (zero_add n)) =
      (Ext.mk₀ (h.toBaseKer g)).comp (y.mapExactFunctor (ModuleCat.restrictScalars π))
        (zero_add n) := by
    rw [reduceExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀_assoc]
    rfl
  rw [e'']
  refine (Ext.mapExactFunctor_comp _ _ _ _).trans ?_
  exact (congrArg (fun t => Ext.comp t (y.mapExactFunctor (ModuleCat.restrictScalars π)) hm)
    e'.symm).trans (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega))

omit [Epi g] in
/-- Restriction to `A` is injective in degree zero. -/
theorem eq_zero_of_map_eq_zero₀ {Y V : ModuleCat.{u} B} (x : Ext.{u} Y V 0)
    (hx : x.mapExactFunctor (ModuleCat.restrictScalars π) = 0) : x = 0 := by
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mapExactFunctor_mk₀] at hx
  have hq := (Ext.mk₀_bijective _ _).1 (hx.trans (Ext.mk₀_zero _ _).symm)
  rw [(ModuleCat.restrictScalars π).map_injective
    (hq.trans ((ModuleCat.restrictScalars π).map_zero Y V).symm), Ext.mk₀_zero]

/-- Every class of positive degree comes from `L`. -/
theorem exists_eq_extClass_comp {V : ModuleCat.{u} B} {n m : ℕ} (hm : 1 + n = m)
    (x : Ext.{u} X V m) :
    ∃ y : Ext.{u} (h.baseKer g) V n,
      x = Ext.comp (Y := h.baseKer g) (h.shortExact_base g).extClass y hm := by
  subst hm
  have : Projective (ModuleCat.of B B) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B B)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (h.shortExact_base g) V x
    (by
      revert x
      rw [show (1 + n : ℕ) = n + 1 from add_comm 1 n]
      exact fun x => Ext.eq_zero_of_projective _) rfl
  exact ⟨y, hy.symm⟩

include h g in
/-- Restriction to `A` is injective in degree one. -/
theorem eq_zero_of_map_eq_zero₁ {V : ModuleCat.{u} B} (x : Ext.{u} X V 1)
    (hx : x.mapExactFunctor (ModuleCat.restrictScalars π) = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := h.exists_eq_extClass_comp g (add_zero 1) x
  rw [h.map_extClass_comp g] at hx
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_cover g) _ _ _ hx
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  have hproj : Epi (h.project g) := (h.shortExact_kerSequence g).epi_g
  let q₀ : h.baseKer g ⟶ V := ModuleCat.ofHom
    ((LinearMap.toSpanSingleton B V (show V from q (1 : A))) ∘ₗ (LinearMap.ker g.hom).subtype)
  have hy : y = Ext.mk₀ q₀ := by
    apply Ext.precomp_mk₀_injective_of_epi V (h.project g)
    apply (h.reduceExt_bijective V _ (h.coverKer_torsionFree g) 0).1
    refine hz.symm.trans ?_
    show (Ext.mk₀ (h.cover g).hom.shortComplexKer.f).comp (Ext.mk₀ q) _ =
      h.reduceExt V _ 0 ((Ext.mk₀ (h.project g)).comp (Ext.mk₀ q₀) (zero_add 0))
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, reduceExt_mk₀]
    congr 1
    ext a
    show q a.1 = (π a.1) • (show V from q (1 : A))
    rw [show q a.1 = q (a.1 • (1 : A)) by rw [smul_eq_mul, mul_one], map_smul]
    rfl
  rw [hy, show q₀ = g.hom.shortComplexKer.f ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton B V (show V from q (1 : A))) from rfl,
    ← Ext.mk₀_comp_mk₀]
  exact (h.shortExact_base g).extClass_comp_assoc _

/-- **The kernel of restriction:** a class of degree at least two killed on `A` is a multiple of
the class of the quotient. -/
theorem eq_classTwo_comp_of_map_eq_zero {V : ModuleCat.{u} B} {n m : ℕ} (hm : 2 + n = m)
    (x : Ext.{u} X V m) (hx : x.mapExactFunctor (ModuleCat.restrictScalars π) = 0) :
    ∃ w : Ext.{u} X V n, x = (h.classTwo g).comp w hm := by
  obtain ⟨y, rfl⟩ := h.exists_eq_extClass_comp g (show 1 + (n + 1) = m by omega) x
  rw [h.map_extClass_comp g] at hx
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_cover g) _ _ _ hx
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A A)
  rw [Ext.eq_zero_of_projective z, Ext.comp_zero] at hz
  have hy : (Ext.mk₀ (h.project g)).comp y (zero_add _) = 0 :=
    (h.reduceExt_bijective V _ (h.coverKer_torsionFree g) _).1 (hz.symm.trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ (h.shortExact_kerSequence g) V y hy
    (add_comm 1 n)
  refine ⟨w, ?_⟩
  rw [← hw]
  exact (Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)).symm

section Naturality

variable {A' B' : Type u} [Ring A'] [Ring B'] {π' : A' →+* B'} {f' : A'}
  (h' : IsCentralQuotient π' f') (φ : A →+* A') (ψ : B →+* B')
  (hsq : ∀ a, π' (φ a) = ψ (π a)) (hf : φ f = f')
  {X' : ModuleCat.{u} B'} (g' : ModuleCat.of B' B' ⟶ X') [Epi g']
  [Epi (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g')]

include hsq hf in
/-- **Naturality of the class** in the quotient. -/
theorem map_classTwo :
    h.classTwo (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g') = (h'.classTwo g').mapExactFunctor (ModuleCat.restrictScalars ψ) := by
  let G : ModuleCat.of B B ⟶ (ModuleCat.restrictScalars ψ).obj X' :=
    ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g'
  have : Epi G := inferInstanceAs
    (Epi (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g'))
  let kerMap : h.baseKer G ⟶ (ModuleCat.restrictScalars ψ).obj (h'.baseKer g') :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ψ).obj (h'.baseKer g'))
      { toFun := fun x => (⟨ψ x.1, x.2⟩ : LinearMap.ker g'.hom)
        map_add' := fun x y => Subtype.ext (map_add ψ _ _)
        map_smul' := fun b x => Subtype.ext (map_mul ψ b x.1) }
  have hmem : ∀ x : h.coverKer G, φ x.1 ∈ LinearMap.ker (h'.cover g').hom := fun x => by
    show g' (π' (φ x.1)) = 0
    rw [hsq]
    exact x.2
  let coverMap : h.coverKer G ⟶ (ModuleCat.restrictScalars π).obj
      ((ModuleCat.restrictScalars ψ).obj (h'.reduce.obj (h'.coverKer g'))) :=
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars π).obj
        ((ModuleCat.restrictScalars ψ).obj (h'.reduce.obj (h'.coverKer g'))))
      { toFun := fun x => h'.mkClass (h'.coverKer g') ⟨φ x.1, hmem x⟩
        map_add' := fun x y => (congrArg (h'.mkClass (h'.coverKer g'))
            (Subtype.ext (map_add φ _ _))).trans (map_add (h'.multiples _).mkQ _ _)
        map_smul' := fun a x => by
          show h'.mkClass (h'.coverKer g') _ =
            ψ (π a) • h'.mkClass (h'.coverKer g') ⟨φ x.1, hmem x⟩
          rw [← hsq, smul_mkClass]
          exact congrArg (h'.mkClass _) (Subtype.ext (map_mul φ a x.1)) }
  let φ₂ : LinearMap.shortComplexKer (ModuleCat.Hom.hom G) ⟶
      g'.hom.shortComplexKer.map (ModuleCat.restrictScalars ψ) :=
    { τ₁ := kerMap
      τ₂ := ModuleCat.ringMap ψ
      τ₃ := 𝟙 _
      comm₁₂ := rfl
      comm₂₃ := rfl }
  let φ₁ : h.kerSequence G ⟶ (h'.kerSequence g').map (ModuleCat.restrictScalars ψ) :=
    { τ₁ := 𝟙 _
      τ₂ := h.reduceDesc coverMap
      τ₃ := kerMap
      comm₁₂ := by
        ext y
        obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective G).1 inferInstance y
        obtain ⟨a, rfl⟩ := h.surjective b
        show h'.inflate g' (g' (ψ (π a))) = h.reduceDesc coverMap (h.inflate G (G (π a)))
        rw [inflate_apply h G, mulClass_map, reduceDesc_mkClass, ← hsq,
          inflate_apply h' g', mulClass_map]
        exact congrArg (h'.mkClass (h'.coverKer g')) (Subtype.ext
          ((congrArg (φ a * ·) hf.symm).trans (map_mul φ a f).symm))
      comm₂₃ := h.reduce_hom_ext fun x => Subtype.ext (hsq x.1) }
  have e₂ := ShortComplex.ShortExact.extClass_naturality (h.shortExact_base G)
    ((h'.shortExact_base g').map_of_exact (ModuleCat.restrictScalars ψ)) φ₂
  have e₁ := ShortComplex.ShortExact.extClass_naturality (h.shortExact_kerSequence G)
    ((h'.shortExact_kerSequence g').map_of_exact (ModuleCat.restrictScalars ψ)) φ₁
  have e₂' : (h.shortExact_base G).extClass.comp (Ext.mk₀ kerMap) (add_zero 1) =
      (h'.shortExact_base g').extClass.mapExactFunctor (ModuleCat.restrictScalars ψ) :=
    e₂.trans ((Ext.mk₀_id_comp _).trans (Ext.mapExactFunctor_extClass _ _).symm)
  have e₁' : (h.shortExact_kerSequence G).extClass =
      (Ext.mk₀ kerMap).comp ((h'.shortExact_kerSequence g').extClass.mapExactFunctor
        (ModuleCat.restrictScalars ψ)) (zero_add 1) := by
    rw [Ext.mapExactFunctor_extClass]
    exact ((Ext.comp_mk₀_id _).symm.trans e₁)
  refine (?_ : h.classTwo G = _)
  unfold classTwo
  rw [e₁']
  refine Eq.trans ?_ (Ext.mapExactFunctor_comp _ _ _ _).symm
  exact (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega)).symm.trans
    (congrArg (fun t => Ext.comp t _ (by omega)) e₂')

end Naturality

end IsCentralQuotient
