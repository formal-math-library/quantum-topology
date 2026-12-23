import Canon.NumberTheory.PAdicHodge.Period

universe u v w

open CategoryTheory AlgebraicGeometry MonoidalCategory TensorProduct

namespace Representation

variable {E : Type*} {G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

/-- The one-dimensional representation of `G` on `E` through a character `χ : G → E`. -/
def periodCharRep (χ : G →* E) : Representation E G E :=
  (Algebra.lsmul E E E).toMonoidHom.comp χ

/-- The periods of the unit representation `E` are the invariants `F = B^G`.
Catalogue: nt-def-p-adic-period. -/
theorem periods_trivial : periods B (trivial E G E) = {b | ∀ g : G, g • b = b} := by
  ext b
  constructor
  · rintro ⟨d, v, rfl⟩ g
    have h := d.2 g v
    rw [trivial_apply] at h
    exact h.symm
  · intro hb
    refine ⟨⟨LinearMap.toSpanSingleton E B b, by
      intro g c
      show c • b = g • (c • b)
      rw [smul_comm g c b, hb g]⟩, 1, ?_⟩
    show (1 : E) • b = b
    exact one_smul E b

/-- Characterisation: the periods of a character `χ` are the `b` with `g • b = χ(g) • b` (the
equivariance is `d(ρ(g) v) = g • d(v)`, not `g⁻¹ • d(v)`).
Catalogue: nt-def-p-adic-period. -/
theorem periods_charRep (χ : G →* E) :
    periods B (periodCharRep χ) = {b | ∀ g : G, g • b = χ g • b} := by
  ext b
  constructor
  · rintro ⟨d, v, rfl⟩ g
    have h := d.2 g v
    rw [show periodCharRep χ g v = χ g • v from rfl, map_smul] at h
    exact h.symm
  · intro hb
    refine ⟨⟨LinearMap.toSpanSingleton E B b, by
      intro g c
      show (χ g * c) • b = g • (c • b)
      rw [smul_comm g c b, hb g, smul_smul, mul_comm c]⟩, 1, ?_⟩
    show (1 : E) • b = b
    exact one_smul E b

/-- Degenerate: the zero representation has the single period `0`.
Catalogue: nt-def-p-adic-period. -/
theorem periods_of_subsingleton {V : Type*} [AddCommGroup V] [Module E V] [Subsingleton V]
    (ρ : Representation E G V) : periods B ρ = {0} := by
  ext b
  constructor
  · rintro ⟨d, v, rfl⟩
    rw [Subsingleton.elim v 0, map_zero]
    rfl
  · rintro rfl
    exact ⟨0, 0, map_zero _⟩

end Representation

namespace FDRep

open Representation

variable {E : Type u} [Field E] {G : Type v} [Group G] (B : Type w) [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- Characterisation: every period of `V` lies in `B_V`.
Catalogue: nt-def-periods-algebra-b-v. -/
theorem periods_subset_periodAlgebra (V : FDRep E G) : periods B V.ρ ⊆ periodAlgebra B V :=
  fun _ hb => Algebra.subset_adjoin ⟨V, by first | rfl | trivial | exact fun _ _ h => h, hb⟩

/-- Characterisation: every period of the dual `V*` lies in `B_V` (`Rep_V(G)` contains `V*`;
the periods of `V` alone would generate only a polynomial algebra in them).
Catalogue: nt-def-periods-algebra-b-v. -/
theorem periods_dual_subset_periodAlgebra (V : FDRep E G) :
    periods B (Vᘁ : FDRep E G).ρ ⊆ periodAlgebra B V :=
  fun _ hb => Algebra.subset_adjoin
    ⟨Vᘁ, by first | trivial | exact fun _ hP h => hP.dual_mem V h, hb⟩

/-- Characterisation: `B_V` is stable under `G`.
Catalogue: nt-def-periods-algebra-b-v. -/
theorem smul_mem_periodAlgebra (V : FDRep E G) (g : G) {b : B} (hb : b ∈ periodAlgebra B V) :
    g • b ∈ periodAlgebra B V := by
  let φ : B →ₐ[𝔽] B := { MulSemiringAction.toRingHom G B g with commutes' := fun c => c.2 g }
  have hle : periodAlgebra B V ≤ (periodAlgebra B V).comap φ := by
    refine Algebra.adjoin_le fun b' hb' => Algebra.subset_adjoin ?_
    obtain ⟨W, hW, d, w, rfl⟩ := hb'
    exact ⟨W, hW, d, W.ρ g w, d.2 g w⟩
  exact hle hb

/-- Agreement: `g` acts on `B_V` as it acts on `B`, by `b ↦ g • b`.
Catalogue: nt-def-periods-algebra-b-v. -/
theorem coe_smulAlgHom (V : FDRep E G) (g : G) (x : periodAlgebra B V) :
    (periodAlgebra.smulAlgHom B V g x : B) = g • (x : B) :=
  rfl

/-- The representations on which a given `h : G` acts trivially form a Tannakian subcategory. -/
theorem isTannakianSubcategory_ρ_eq_id (h : G) :
    ObjectProperty.IsTannakianSubcategory (C := FDRep E G) fun W => Action.ρ W h = 𝟙 _ := by
  have hsub : ObjectProperty.IsClosedUnderSubobjects (C := FDRep E G)
      fun W => Action.ρ W h = 𝟙 _ := ⟨fun {X Y} f _ hY => by
    have : Mono f.hom := (Action.forget (FGModuleCat E) G).map_mono f
    refine (cancel_mono f.hom).1 ?_
    rw [f.comm h, hY, Category.id_comp, Category.comp_id]⟩
  exact {
    isClosedUnderIsomorphisms := inferInstance
    isMonoidal :=
      { prop_unit := Action.tensorUnit_ρ
        prop_tensor := fun X Y hX hY => by
          rw [Action.tensor_ρ, hX, hY, tensorHom_id, id_whiskerRight]
          rfl }
    isClosedUnderSubobjects := hsub
    isClosedUnderQuotients := ⟨fun {X Y} f _ hX => by
      have : Epi f.hom := (Action.forget (FGModuleCat E) G).map_epi f
      refine (cancel_epi f.hom).1 ?_
      rw [← f.comm h, hX, Category.id_comp, Category.comp_id]⟩
    dual_mem := fun X hX => by
      have hinv : Action.ρ X h⁻¹ = 𝟙 _ := by
        have := (Action.ρ X).map_mul h⁻¹ h
        rw [inv_mul_cancel, map_one, hX] at this
        exact ((mul_one _).symm.trans this).symm
      rw [Action.rightDual_ρ, hinv, rightAdjointMate_id]
      rfl
    isClosedUnderBinaryProducts := ObjectProperty.IsClosedUnderLimitsOfShape.mk' <| by
      rintro _ ⟨F, hF⟩
      refine (Limits.isLimitOfPreserves (Action.forget (FGModuleCat E) G)
        (Limits.limit.isLimit F)).hom_ext fun j => ?_
      change _ ≫ (Limits.limit.π F j).hom = 𝟙 _ ≫ (Limits.limit.π F j).hom
      rw [(Limits.limit.π F j).comm h, hF j, Category.id_comp, Category.comp_id] }

/-- Characterisation (upper bound on `B_V`): an `h ∈ G` acting trivially on `V` fixes every
element of `B_V`, since it acts trivially on every `W` in `Rep_V(G)` (the generators of `B_V` are
periods of `Rep_V(G)` only, not of every representation).
Catalogue: nt-def-periods-algebra-b-v. -/
theorem smul_eq_self_of_mem_periodAlgebra (V : FDRep E G) {h : G} (hh : ∀ v : V, V.ρ h v = v)
    {b : B} (hb : b ∈ periodAlgebra B V) : h • b = b := by
  have hV : Action.ρ V h = 𝟙 _ := by
    apply InducedCategory.endEquiv.injective
    apply (ModuleCat.endRingEquiv _).injective
    change V.ρ h = ModuleCat.endRingEquiv _ (InducedCategory.endEquiv 1)
    rw [map_one, map_one]
    exact LinearMap.ext hh
  let φ : B →ₐ[𝔽] B := { MulSemiringAction.toRingHom G B h with commutes' := fun c => c.2 h }
  have hle : periodAlgebra B V ≤ AlgHom.equalizer φ (AlgHom.id 𝔽 B) := by
    refine Algebra.adjoin_le fun b' hb' => ?_
    obtain ⟨W, hW, d, w, rfl⟩ := hb'
    have hWh : Action.ρ W h = 𝟙 _ := hW _ (isTannakianSubcategory_ρ_eq_id h) hV
    have hw : W.ρ h w = w := by
      show (ModuleCat.endRingEquiv _) (InducedCategory.endEquiv (Action.ρ W h)) w = w
      rw [hWh]
      rfl
    change h • (d : W →ₗ[E] B) w = (d : W →ₗ[E] B) w
    rw [← d.2 h w, hw]
  exact hle hb

/-- Degenerate: the algebra of periods of the zero representation is `B_0 = F`.
Catalogue: nt-def-periods-algebra-b-v. -/
theorem periodAlgebra_eq_bot_of_subsingleton (V : FDRep E G) [Subsingleton V] :
    periodAlgebra B V = ⊥ :=
  eq_bot_iff.2 fun b hb => Algebra.mem_bot.2
    ⟨⟨b, fun _ => smul_eq_self_of_mem_periodAlgebra B V (fun _ => Subsingleton.elim _ _) hb⟩,
      rfl⟩

/-- Characterisation: `ω` is faithful.
Catalogue: nt-not-forgetful-functor-omega-and-restriction-functor-eta. -/
theorem faithful_forgetAction (R : AmbientSubcategory E G) : R.forgetAction.Faithful := by
  unfold AmbientSubcategory.forgetAction
  infer_instance

/-- Characterisation: `ω` reflects isomorphisms: a `G`-map that is bijective is an isomorphism.
Catalogue: nt-not-forgetful-functor-omega-and-restriction-functor-eta. -/
theorem isIso_of_isIso_forgetAction_map (R : AmbientSubcategory E G)
    {X Y : R.property.FullSubcategory} (f : X ⟶ Y) [h : IsIso (R.forgetAction.map f)] :
    IsIso f := by
  have : IsIso f.hom.hom := h
  have : IsIso (R.property.ι.map f) := (inferInstance : IsIso f.hom)
  exact R.property.fullyFaithfulι.isIso_of_isIso_map f

/-- The unit representation lies in `Rep_V(G)`. -/
theorem unit_mem_tannakianClosure (V : FDRep E G) :
    ObjectProperty.tannakianClosure V (𝟙_ (FDRep E G)) :=
  fun P hP _ => by have := hP.isMonoidal; exact P.prop_unit

/-- Degenerate: `η` sends a zero representation in `Rep_V(G)` to the zero `F`-module.
Catalogue: nt-not-forgetful-functor-omega-and-restriction-functor-eta. -/
theorem subsingleton_periodFunctor_obj (V : FDRep E G)
    (W : (ObjectProperty.tannakianClosure V).FullSubcategory) [Subsingleton W.obj] :
    Subsingleton ((periodFunctor B V).obj W) := by
  change Subsingleton (periodModule B W.obj.ρ)
  have h : ∀ z : B ⊗[E] W.obj, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul b w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
    | add y z hy hz => rw [hy, hz, add_zero]
  exact ⟨fun x y => Subtype.ext ((h x.1).trans (h y.1).symm)⟩

/-- `η(𝟙) = D_B(E) = (B ⊗_E E)^G ≅ F`, as a fibre functor must send the unit to the unit.
Catalogue: nt-not-forgetful-functor-omega-and-restriction-functor-eta. -/
theorem nonempty_periodFunctor_obj_unit (V : FDRep E G) :
    Nonempty ((periodFunctor B V).obj ⟨𝟙_ (FDRep E G), unit_mem_tannakianClosure V⟩ ≃ₗ[𝔽] 𝔽) := by
  change Nonempty (periodModule B (trivial E G E) ≃ₗ[𝔽] 𝔽)
  let r : B ⊗[E] E ≃ₗ[𝔽] B := (AlgebraTensorModule.rid E B B).restrictScalars 𝔽
  have hinv : ∀ (g : G) (x : B ⊗[E] E),
      r ((ofDistribMulAction E G B).tprod (trivial E G E) g x) = g • r x := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul b c =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, ofDistribMulAction_apply_apply,
        trivial_apply]
      exact (smul_comm g c b).symm
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  exact ⟨{
    toFun := fun x => ⟨r x.1, fun g => (hinv g x.1).symm.trans (congrArg r (x.2 g))⟩
    invFun := fun c => ⟨r.symm c, fun g => r.injective ((hinv g _).trans (by
      rw [r.apply_symm_apply]; exact c.2 g))⟩
    map_add' := fun x y => Subtype.ext (map_add r x.1 y.1)
    map_smul' := fun c x => Subtype.ext (map_smul r c x.1)
    left_inv := fun x => Subtype.ext (r.symm_apply_apply x.1)
    right_inv := fun c => Subtype.ext (r.apply_symm_apply c) }⟩

/-- Characterisation: the action is unital, `act 1 = 𝟙`.
Catalogue: nt-con-torsor-scheme-t-b-v-spec-b-v. -/
theorem periodTorsorAct_one (V : FDRep E G) : periodTorsorAct B V 1 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [Over.id_left]
  change Spec.map _ = 𝟙 (Spec _)
  rw [← Spec.map_id]
  congr 1
  ext x
  exact one_smul G (x : B)

/-- Characterisation: the action is a RIGHT action, `x · (gh) = (x · g) · h`, i.e.
`act (g * h) = act g ≫ act h` (a left action, or `g⁻¹` in place of `g`, fails this).
Catalogue: nt-con-torsor-scheme-t-b-v-spec-b-v. -/
theorem periodTorsorAct_mul (V : FDRep E G) (g h : G) :
    periodTorsorAct B V (g * h) = periodTorsorAct B V g ≫ periodTorsorAct B V h := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact mul_smul g h (x : B)

/-- Agreement: the ring of global functions of `T_{B,V}` is `B_V`.
Catalogue: nt-con-torsor-scheme-t-b-v-spec-b-v. -/
theorem nonempty_Γ_periodTorsor (V : FDRep E G) :
    Nonempty (Γ((periodTorsor B V).left, ⊤) ≅ CommRingCat.of (periodAlgebra B V)) :=
  ⟨Scheme.ΓSpecIso _⟩

end FDRep
