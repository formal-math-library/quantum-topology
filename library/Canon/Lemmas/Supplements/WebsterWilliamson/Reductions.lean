import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation

/-!
# The reductions of a system of modules

The quotients of the members `V (m + 1)` of a system by `ℓ ^ m` form a system of modules over the
rings `O / ℓ ^ m`. This functor is left adjoint to the delay of the systems. So a system consists of
flat modules, if it has no extensions by the delayed injective systems.

## Main definitions

* `Supplements.ModuleSystem.reduction S F E`: the system of the quotients.
* `Supplements.ModuleSystem.reductionAdjunction S F E`: the adjunction.

## Main results

* `Supplements.ModuleSystem.exact_reductionπ`: the members of the system of the quotients.
* `Supplements.ModuleSystem.flatModule_of_ext_eq_zero`: the flat modules.
* `Supplements.ModuleSystem.hasRoots_member`: the members of a system of flat modules.
-/

open CategoryTheory Abelian Limits Opposite WebsterWilliamson QuotientStack
open FurtherNotions.WebsterWilliamson

universe w

noncomputable section

namespace Supplements

section Roots

variable {C : Type*} [Category* C] [Abelian C] {c i j m : ℕ}

theorem hasRoots_of_iso {V W : C} (h : HasRoots c i j V) (e : V ≅ W) : HasRoots c i j W :=
  fun X x hx ↦ by
    obtain ⟨Y, q, hq, y, hy⟩ := h (x ≫ e.inv) (by rw [← Preadditive.nsmul_comp, hx, zero_comp])
    exact ⟨Y, q, hq, y ≫ e.hom, by rw [← Preadditive.nsmul_comp, ← hy]; simp⟩

/-- The image of a sum under an additive functor. -/
theorem hasRoots_map_biprod {A : Type*} [Category* A] [Preadditive A] (M : A ⥤ C) [M.Additive]
    {V W : A} [HasBinaryBiproduct V W] (h₁ : HasRoots c i j (M.obj V))
    (h₂ : HasRoots c i j (M.obj W)) : HasRoots c i j (M.obj (V ⊞ W)) := fun X x hx ↦ by
  obtain ⟨Y, q, hq, y, hy⟩ :=
    h₁ (x ≫ M.map biprod.fst) (by rw [← Preadditive.nsmul_comp, hx, zero_comp])
  obtain ⟨Z, r, hr, z, hz⟩ := h₂ (q ≫ x ≫ M.map biprod.snd) (by
    rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, hx, zero_comp, comp_zero])
  refine ⟨Z, r ≫ q, inferInstance, r ≫ y ≫ M.map biprod.inl + z ≫ M.map biprod.inr, ?_⟩
  have h : x = x ≫ M.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
    rw [biprod.total, M.map_id, Category.comp_id]
  rw [h, M.map_add, M.map_comp, M.map_comp, Preadditive.comp_add, Preadditive.comp_add, smul_add,
    ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← Preadditive.nsmul_comp, ← hy, ← hz]
  simp only [Category.assoc]

/-- If the elements that `c ^ m` kills are multiples of `c`, then those that `c` kills are multiples
of `c ^ m`. -/
theorem hasRoots_one_of_hasRoots {V : C} (h : HasRoots c m 1 V) : HasRoots c 1 m V := by
  suffices ∀ j ≤ m, HasRoots c 1 j V from this m le_rfl
  intro j hj
  induction j with
  | zero => exact fun X x _ ↦ ⟨X, 𝟙 X, inferInstance, x, by simp⟩
  | succ j ih =>
    intro X x hx
    obtain ⟨Y, q, hq, y, hy⟩ := ih (by lia) x hx
    have h₀ : c ^ (j + 1) • y = 0 := by
      rw [pow_succ', mul_smul, ← hy, ← Preadditive.comp_nsmul, ← pow_one c, hx, comp_zero]
    obtain ⟨Z, r, hr, z, hz⟩ := h y (by
      rw [← Nat.sub_add_cancel hj, pow_add, mul_smul, h₀, smul_zero])
    exact ⟨Z, r ≫ q, inferInstance, z, by
      rw [Category.assoc, hy, Preadditive.comp_nsmul, hz, smul_smul, ← pow_add]⟩

/-- The elements that `c ^ i` kills are the multiples of `c ^ j`, as an exact sequence. -/
theorem hasRoots_iff_exact {V : C} (h : c ^ (i + j) • 𝟙 V = 0) :
    HasRoots c i j V ↔ ∃ h, (ShortComplex.mk (c ^ j • 𝟙 V) (c ^ i • 𝟙 V) h).Exact := by
  have h₀ : (c ^ j • 𝟙 V) ≫ (c ^ i • 𝟙 V) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add, h]
  rw [exists_prop_of_true h₀, ShortComplex.exact_iff_exact_up_to_refinements]
  refine forall_congr' fun X ↦ forall_congr' fun x ↦ ?_
  simp

end Roots

section Extensions

variable {A B : Type*} [Category* A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A] [Category* B]
  [Abelian B] {R D : A ⥤ A} (adj : R ⊣ D)

include adj

/-- A left adjoint takes a short exact sequence to a monomorphism, if the last object has no
extensions by the images of the injective objects. -/
theorem mono_map_of_ext_eq_zero {S : ShortComplex A} (hS : S.ShortExact)
    (h : ∀ (J : A) [Injective J] (x : Ext S.X₃ (D.obj J) 1), x = 0) : Mono (R.map S.f) := by
  let g := adj.homEquiv _ _ (Injective.ι (R.obj S.X₁))
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS _ (Ext.mk₀ g) (add_zero 1) (h _ _)
  obtain ⟨g', rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have hg : S.f ≫ g' = g := (Ext.mk₀_bijective _ _).1 (by rw [← Ext.mk₀_comp_mk₀, hx])
  have h : R.map S.f ≫ (adj.homEquiv _ _).symm g' = Injective.ι _ := by
    rw [← adj.homEquiv_naturality_left_symm, hg, Equiv.symm_apply_apply]
  exact mono_of_mono_fac h

/-- Let `R` be a left adjoint of `D`, and let a member of `R V` be the quotient by `c ^ m` of
another member of `V`. The elements of this member that `c` kills are multiples of `c ^ m`, if `V`
has no extensions by the images of the injective objects under `D`. -/
theorem hasRoots_of_ext_eq_zero {c m : ℕ} {M M' : A ⥤ B} [M.Additive] [PreservesFiniteLimits M]
    [PreservesFiniteColimits M] [PreservesFiniteLimits M'] (π : M ⟶ R ⋙ M')
    (hπ : ∀ V, ∃ h, (ShortComplex.mk (c ^ m • 𝟙 (M.obj V)) (π.app V) h).Exact) {V Q : A}
    (hV : ∀ (J : A) [Injective J] (x : Ext V (D.obj J) 1), x = 0) (p : Q ⟶ V) [Epi p]
    (hQ : HasRoots c m 1 (M.obj Q)) : HasRoots c 1 m (M.obj V) := by
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have : Mono (R.map (kernel.ι p)) := mono_map_of_ext_eq_zero adj hS hV
  refine hasRoots_one_of_hasRoots fun X x hx ↦ ?_
  have hM := hS.map_of_exact M
  have := hM.mono_f
  obtain ⟨Y, q, hq, y, hy⟩ := surjective_up_to_refinements_of_epi (M.map p) x
  have h₀ : (c ^ m • y) ≫ M.map p = 0 := by
    rw [Preadditive.nsmul_comp, ← hy, ← Preadditive.comp_nsmul, hx, comp_zero]
  obtain ⟨w, hw⟩ : ∃ w : Y ⟶ M.obj (kernel p), w ≫ M.map (kernel.ι p) = c ^ m • y :=
    ⟨_, hM.exact.lift_f _ h₀⟩
  have hw' : w ≫ π.app (kernel p) = 0 := by
    rw [← cancel_mono (M'.map (R.map (kernel.ι p))), Category.assoc]
    refine (congrArg (w ≫ ·) (π.naturality (kernel.ι p)).symm).trans ?_
    rw [reassoc_of% hw, zero_comp, ← Category.comp_id y, ← Preadditive.comp_nsmul, Category.assoc,
      (hπ Q).choose, comp_zero]
  obtain ⟨Z, r, hr, (z : Z ⟶ M.obj (kernel p)), hz⟩ :=
    (hπ _).choose_spec.exact_up_to_refinements w hw'
  have hz' : r ≫ w = c ^ m • z :=
    hz.trans ((Preadditive.comp_nsmul ..).trans (congrArg (c ^ m • ·) (Category.comp_id z)))
  obtain ⟨T, s, hs, t, ht⟩ := hQ (r ≫ y - z ≫ M.map (kernel.ι p)) (by
    rw [smul_sub, ← Preadditive.comp_nsmul, ← hw, ← Preadditive.nsmul_comp, ← hz', Category.assoc,
      sub_self])
  refine ⟨T, s ≫ r ≫ q, inferInstance, t ≫ M.map p, ?_⟩
  rw [← Preadditive.nsmul_comp, ← ht, Category.assoc, Category.assoc, hy, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← M.map_comp, kernel.condition, M.map_zero, comp_zero, comp_zero, sub_zero]

end Extensions

namespace ModuleSystem

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A map to a delayed system, as a map from the later members. -/
def ofDelay {V W : WeilSystem S F R} (f : V ⟶ (delaySystem S F R).obj W) :
    (laterMembers S F R 1).obj V ⟶ W :=
  ObjectProperty.homMk
    { f := .ofOpSequence (fun m ↦ f.hom.f.app (op (m + 1))) fun m ↦
        (f.hom.f.naturality (homOfLE (m + 1).le_succ).op).trans
          (congrArg (f.hom.f.app (op (m + 2)) ≫ ·) (delay.map_succ m))
      h := NatTrans.ext (funext fun m ↦ congr(($(f.hom.h)).app (op (m.unop + 1)))) }

variable (S F R) in
/-- The later members are left adjoint to the delay. -/
def delayAdjunction : laterMembers S F R 1 ⊣ delaySystem S F R :=
  .mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun := toDelay
          invFun := ofDelay
          left_inv _ := rfl
          right_inv _ := ObjectProperty.hom_ext _
            (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl)) }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := ObjectProperty.hom_ext _
        (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl)) }

end

section

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

theorem isModule_cokernel (V : WeilSystem S F (IntegerRing E)) :
    Adic.IsModule ℓ ((cokernel (scaledSystemMap S F (IntegerRing E) ℓ)).obj V) := by
  let η := scaledSystemMap S F (IntegerRing E) ℓ
  have : Epi ((cokernel.π η).app V) := epi_of_isColimit_cofork (isColimitCokernelApp η V)
  refine scaledSystemMap_app_eq_zero_iff.1 ?_
  rw [← cancel_epi ((scaledSystem S F (IntegerRing E) ℓ).map ((cokernel.π η).app V)), comp_zero]
  exact (η.naturality _).trans (cokernel_condition_app η V)

/-- The quotients by `ℓ ^ m` of the members of a system. -/
def moduleQuotient : WeilSystem S F (IntegerRing E) ⥤ Adic.ModuleSystem S F E :=
  ObjectProperty.lift _ (cokernel (scaledSystemMap S F (IntegerRing E) ℓ)) (isModule_cokernel S F E)

/-- The quotients are left adjoint to the inclusion of the systems of modules. -/
def moduleAdjunction : moduleQuotient S F E ⊣ ObjectProperty.ι _ :=
  let η := scaledSystemMap S F (IntegerRing E) ℓ
  .mkOfHomEquiv
    { homEquiv V W :=
        { toFun f := (cokernel.π η).app V ≫ f.hom
          invFun f := ObjectProperty.homMk ((isColimitCokernelApp η V).desc
            (CokernelCofork.ofπ f ((η.naturality f).symm.trans
              ((congrArg (_ ≫ ·) (scaledSystemMap_app_eq_zero W)).trans comp_zero))))
          left_inv f := ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext
            (isColimitCokernelApp η V) ((isColimitCokernelApp η V).fac _ .one))
          right_inv f := (isColimitCokernelApp η V).fac _ .one }
      homEquiv_naturality_left_symm {V V' W} f g := by
        refine ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext (isColimitCokernelApp η V) ?_)
        refine ((isColimitCokernelApp η V).fac _ .one).trans (Eq.symm ?_)
        refine ((cokernel.π η).naturality_assoc f _).symm.trans (congrArg (f ≫ ·) ?_)
        exact (isColimitCokernelApp η V').fac _ .one
      homEquiv_naturality_right f g :=
        (Category.assoc ((cokernel.π η).app _) f.hom g.hom).symm }

/-- The system of the quotients by `ℓ ^ m` of the next members. -/
def reduction : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem S F E :=
  ObjectProperty.ι _ ⋙ laterMembers S F _ 1 ⋙ moduleQuotient S F E

/-- The quotients of the next members are left adjoint to the delay. -/
def reductionAdjunction : reduction S F E ⊣ delayModule S F E :=
  ((delayAdjunction S F _).comp (moduleAdjunction S F E)).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (.id _) (.refl _) (.refl _)

instance : (reduction S F E).Additive := (reductionAdjunction S F E).left_adjoint_additive

/-- The projection of the next member to its quotient by `ℓ ^ m`. -/
def reductionπ (m : ℕ) : member S F E (m + 1) ⟶ reduction S F E ⋙ member S F E m :=
  Functor.whiskerLeft (ObjectProperty.ι _ ⋙ laterMembers S F _ 1)
    (Functor.whiskerRight (cokernel.π (scaledSystemMap S F (IntegerRing E) ℓ))
      (forgetSystem S F _ ⋙ (evaluation _ _).obj (op m)))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

theorem reductionπ_comp (m : ℕ) {V W : Adic.ModuleSystem S F E} (f : (reduction S F E).obj V ⟶ W) :
    (reductionπ S F E m).app V ≫ (member S F E m).map f =
      (member S F E (m + 1)).map ((reductionAdjunction S F E).homEquiv V W f) :=
  rfl

/-- The members of the system of the quotients are the quotients by `ℓ ^ m`. -/
theorem exact_reductionπ (m : ℕ) (V : Adic.ModuleSystem S F E) :
    Epi ((reductionπ S F E m).app V) ∧
      ∃ h, (ShortComplex.mk (ℓ ^ m • 𝟙 _) ((reductionπ S F E m).app V) h).Exact := by
  let η := scaledSystemMap S F (IntegerRing E) ℓ
  let W := (laterMembers S F _ 1).obj V.obj
  let M := forgetSystem S F (IntegerRing E) ⋙ (evaluation _ _).obj (op m)
  have : Epi ((cokernel.π η).app W) := epi_of_isColimit_cofork (isColimitCokernelApp η W)
  exact ⟨inferInstanceAs (Epi (M.map ((cokernel.π η).app W))), _,
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (cokernel_condition_app η W))
      (isColimitCokernelApp η W)).map M⟩

instance : (flatModule S F E).IsClosedUnderIsomorphisms where
  of_iso e h m := hasRoots_of_iso (h m) ((moduleMember S F E (op (m + 1))).mapIso e)

instance : (flatModule S F E).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, fun m X _ _ ↦ ⟨X, 𝟙 X, inferInstance, 0,
    ((moduleMember S F E (op (m + 1))).map_isZero (isZero_zero _)).eq_of_tgt _ _⟩⟩

theorem flatModule_biprod {V W : Adic.ModuleSystem S F E} (hV : flatModule S F E V)
    (hW : flatModule S F E W) : flatModule S F E (V ⊞ W) := fun m ↦
  hasRoots_map_biprod (moduleMember S F E (op (m + 1))) (hV m) (hW m)

/-- In the members of a system of flat modules, the elements that `ℓ ^ i` kills are the multiples of
`ℓ ^ j`. -/
theorem hasRoots_member {V : Adic.ModuleSystem S F E} (hV : flatModule S F E V) (i j : ℕ) :
    HasRoots ℓ i j ((member S F E (i + j)).obj V) := by
  obtain hn | ⟨n, hn⟩ : i + j = 0 ∨ ∃ n, i + j = n + 1 :=
    (i + j).eq_zero_or_eq_succ_pred.imp_right fun h ↦ ⟨_, h⟩
  · have h₀ := V.property (i + j)
    rw [hn, pow_zero, one_smul] at h₀
    rw [hn]
    exact fun X x _ ↦ ⟨X, 𝟙 X, inferInstance, 0, ((IsZero.iff_id_eq_zero _).2 h₀).eq_of_tgt _ _⟩
  · rw [hn]
    exact hasRoots_of_add_eq (hV n) hn

instance : HasExt.{1} (Adic.ModuleSystem S F E) := hasExt_of_enoughInjectives _

/-- The delayed injective systems have no higher extensions of the systems of flat modules. -/
theorem extAcyclic_delayModule (J : Adic.ModuleSystem S F E) [Injective J] :
    extAcyclic (flatModule S F E) ((delayModule S F E).obj J) :=
  extAcyclic_of_splits exists_epi_flatModule flatModule_kernel fun hT h e ↦ exists_retraction hT h e

/-- A system without extensions by the delayed injective systems consists of flat modules. -/
theorem flatModule_of_ext_eq_zero {V : Adic.ModuleSystem S F E}
    (hV : ∀ (J : Adic.ModuleSystem S F E) [Injective J] (x : Ext V ((delayModule S F E).obj J) 1),
      x = 0) : flatModule S F E V := fun m ↦ by
  obtain ⟨Q, p, _, hQ⟩ := exists_epi_flatModule V
  exact hasRoots_of_ext_eq_zero (reductionAdjunction S F E) (reductionπ S F E m)
    (fun V ↦ (exact_reductionπ m V).2) hV p (hasRoots_of_add_eq (hQ m) rfl)

end ModuleSystem

end Supplements
