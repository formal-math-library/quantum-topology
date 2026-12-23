import Canon.Lemmas.StatementNotions.WebsterWilliamson.EigenspaceHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Weights

/-!
# The cohomology of the weight parts

Let `Φ` be an endofunctor of a triangulated category and `η` a transformation from a functor `N` to
complexes to its composite with `Φ`. If `Φ` acts on a Koszul tower and `η` acts on the shifts of its
object `E` by powers of the square root of two, the operator of `η` on the first object of the tower
has powers of the square root of two as its eigenvalues, and its weight parts compute triply graded
homology.

## Main results

* `StatementNotions.WebsterWilliamson.nonempty_weightPart_homology_equiv`
* `StatementNotions.WebsterWilliamson.isZero_weightPart_homology`
-/

open CategoryTheory Limits Pretriangulated
open _root_.WebsterWilliamson

namespace StatementNotions.WebsterWilliamson

universe v u w w'

/-- The inclusion of the part of weight `i`. -/
noncomputable def weightInclusion (i : ℤ) :
    weightPart i ⟶ Endofunctor.Coalgebra.forget (𝟭 (ModuleCat.{0} ℂ)) where
  app V := ModuleCat.ofHom (weightSpace i V).subtype

/-- The operator that a transformation and a map define on the values of a functor, in degree zero
for an isomorphic object. -/
theorem start_pullOperator {C : Type*} [Category* C] [HasShift C ℤ] {k : Type w} [Ring k]
    {F : C ⥤ ModuleCat.{w'} k} [F.ShiftSequence ℤ] {Φ : C ⥤ C} [Φ.CommShift ℤ] (θ : F ⟶ Φ ⋙ F)
    {X U : C} (e : X ≅ U) {a : Φ.obj X ⟶ X} {b : Φ.obj U ⟶ U} (h : a ≫ e.hom = Φ.map e.hom ≫ b)
    (x : F.obj U) : start F e (F.map b (θ.app U x)) = pullOperator θ a 0 (start F e x) := by
  have h1 : Φ.map e.inv ≫ a = b ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, h, ← Φ.map_comp_assoc]
    simp
  have h2 : (F.isoShiftZero ℤ).inv.app X ≫ (pullTrans θ (0 : ℤ)).app X =
      θ.app X ≫ (F.isoShiftZero ℤ).inv.app (Φ.obj X) :=
    (isoShiftZero_comp_shiftTrans θ X).trans (congrArg (θ.app X ≫ ·) (Category.id_comp _))
  have h3 := (F.isoShiftZero ℤ).inv.naturality a
  have h4 := θ.naturality e.inv
  have h5 : (θ.app U ≫ F.map b) ≫ F.map e.inv ≫ (F.isoShiftZero ℤ).inv.app X =
      (F.map e.inv ≫ (F.isoShiftZero ℤ).inv.app X) ≫ pullOperator θ a 0 := by
    dsimp at h3 h4
    rw [pullOperator, Category.assoc, Category.assoc, reassoc_of% h2, ← h3, reassoc_of% h4,
      ← F.map_comp_assoc, ← F.map_comp_assoc, h1]
  exact ConcreteCategory.congr_hom h5 x

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {E : C} {n : ℕ}
  {N : C ⥤ CochainComplex (ModuleCat.{0} ℂ) ℤ} [∀ c, (position N c).IsHomological]
  [∀ c, (position N c).ShiftSequence ℤ] {Φ : C ⥤ C} [Φ.CommShift ℤ] {η : N ⟶ Φ ⋙ N}
  {b₀ : Φ.obj E ⟶ E} {r : ℂ} (hr : r ^ 2 = 2) {m : ℤ}
  (hη : ∀ s c, (η.app (E⟦s⟧)).f c ≫ (position N c).map (shiftBack b₀ s) = r ^ (s - m) • 𝟙 _)

section Tower

variable {d : ∀ j, koszulObj E n (j + 1) ⟶ koszulObj E n j} {T : TriangleTower d} (S : T.SelfMap Φ)
  (hS : ∀ j J, S.P j ≫ koszulπ J = (2 : ℤ) ^ j •
    (ShiftedHom.map (koszulπ J : ShiftedHom _ E ((-2 : ℤ) * j)) Φ ≫ (shiftFunctor C _).map b₀))
  {U : C} (e : T.N 0 ≅ U) {b : Φ.obj U ⟶ U} (hb : S.N 0 ≫ e.hom = Φ.map e.hom ≫ b)

include hr hη hS hb

/-- The operators of a transformation separate the degrees of the tower. -/
theorem exists_operator : ∃ O : ∀ c, T.Operator (position N c),
    (∀ c a, (O c).μ a = r ^ (a - m)) ∧ ∀ c x, start (position N c) e
      ((position N c).map b ((η.app U).f c x)) = (O c).op 0 0 (start (position N c) e x) := by
  have h0 : r ≠ 0 := fun h => by simp [h] at hr
  let θ (c : ℤ) : position N c ⟶ Φ ⋙ position N c :=
    Functor.whiskerRight η (HomologicalComplex.eval _ _ c)
  have h1 (c s : ℤ) (x : ((position N c).shift s).obj E) :
      pullOperator (θ c) b₀ s x = r ^ (s - m) • x := by
    obtain ⟨x, rfl⟩ := (((position N c).isoShift s).app E).toLinearEquiv.surjective x
    refine (ConcreteCategory.congr_hom (isoShift_comp_pullOperator (θ c) b₀ s) x).trans ?_
    refine (congrArg (((position N c).isoShift s).hom.app E)
      (ConcreteCategory.congr_hom (hη s c) x)).trans ?_
    exact map_smul (((position N c).isoShift s).hom.app E).hom _ _
  refine ⟨fun c => S.operator (θ c) (fun a => r ^ (a - m))
    ((injective_zpow hr).comp sub_left_injective) fun j a x => ?_, fun _ _ => rfl,
      fun c x => start_pullOperator (θ c) e hb x⟩
  rw [pullOperator_koszulObj b₀ (hS j) rfl (h1 c _)]
  congr 1
  push_cast
  rw [← hr, ← pow_mul, ← zpow_natCast, ← zpow_add₀ h0]
  congr 1
  push_cast
  ring

end Tower

variable {K : ClassFamily E n} {U : C} {b : Φ.obj U ⟶ U}
  (hb : HasKoszulTower b₀ (koszulD (K.xl - K.xr)) b)
  {H : CochainComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) ℤ}
  (i : ((Endofunctor.Coalgebra.forget _).mapHomologicalComplex _).obj H ≅ N.obj U)
  (hi : ∀ c, (H.X c).str ≫ i.hom.f c = i.hom.f c ≫ (η.app U).f c ≫ (position N c).map b)

include hr hη hb hi

/-- The operator has no eigenvalues but the powers of the square root of two from a certain one
on. -/
theorem maxGenEigenspace_eq_bot_of_forall_ne (c : ℤ) {α : ℂ} (hα : ∀ j : ℕ, α ≠ r ^ (j - m)) :
    (operator (H.X c)).maxGenEigenspace α = ⊥ := by
  obtain ⟨T, hT, e, S, hb, hS⟩ := hb
  obtain ⟨O, hO, hF⟩ := exists_operator hr hη S hS e hb
  let L := (O c).layered hT
  let φ : (H.X c).V →ₗ[ℂ] L.N 0 (0 : ℕ) := start (position N c) e ∘ₗ (i.hom.f c).hom
  have h1 (x) : φ (operator (H.X c) x) = L.op 0 (0 : ℕ) (φ x) :=
    (congrArg (start (position N c) e) (ConcreteCategory.congr_hom (hi c) x)).trans (hF c _)
  have h2 : (L.op 0 (0 : ℕ)).maxGenEigenspace α = ⊥ := L.maxGenEigenspace_eq_bot (fun i => i)
    (fun i => (Nat.cast_succ i).symm) fun j h => hα j (h.trans (hO c j))
  have h3 : Function.Injective φ := (start_bijective e).1.comp
    ((HomologicalComplex.eval _ _ c).mapIso i).toLinearEquiv.injective
  refine (Submodule.eq_bot_iff _).2 fun x hx => h3 ?_
  exact ((Submodule.mem_bot ℂ).1 (h2 ▸ map_mem_maxGenEigenspace φ h1 hx)).trans (map_zero φ).symm

/-- The part of a weight that belongs to no number of Koszul generators has no cohomology. -/
theorem isZero_weightPart_homology {t : ℤ} (ht : t < -m) (c : ℤ) :
    IsZero ((((weightPart t).mapHomologicalComplex _).obj H).homology c) := by
  have h1 : weightSpace t (H.X c) = ⊥ := iSup_eq_bot.2 fun α =>
    maxGenEigenspace_eq_bot_of_forall_ne hr hη hb i hi c fun j h => by
      have := eq_of_norm_zpow_sq hr (h ▸ α.2)
      omega
  have h2 : Subsingleton (weightSpace t (H.X c)) := Submodule.subsingleton_iff_eq_bot.2 h1
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ (weightSpace t (H.X c)))))

theorem weightSpace_eq (c : ℤ) (j : ℕ) :
    weightSpace (j - m) (H.X c) = (operator (H.X c)).maxGenEigenspace (r ^ (j - m)) :=
  weightSpace_eq_maxGenEigenspace (norm_zpow_sq hr _) fun _ hβ hβ' =>
    maxGenEigenspace_eq_bot_of_forall_ne hr hη hb i hi c fun _ h =>
      hβ' (h.trans (congrArg (r ^ ·) (eq_of_norm_zpow_sq hr (h ▸ hβ))))

/-- **The cohomology of the weight parts.** The part of the weight that belongs to `j` Koszul
generators has the triply graded homology with `j` Koszul generators as its cohomology. -/
theorem nonempty_weightPart_homology_equiv {B : Soergel.BimoduleComplex ℂ n} {p : ℤ}
    (M : OuterComplex.Model ((K.operators m).outer N) B p) (j : ℕ) {s : ℤ} (hs : s + m = -j)
    (c : ℤ) : Nonempty ((((weightPart (j - m)).mapHomologicalComplex _).obj H).homology c ≃ₗ[ℂ]
      Soergel.tripleHomology B j (s + p) c) := by
  have h1 (c : ℤ) := weightSpace_eq hr hη hb i hi c j
  obtain ⟨T, hT, e, S, hb, hS⟩ := hb
  obtain ⟨O, hO, hF⟩ := exists_operator hr hη S hS e hb
  let ι : ((weightPart (j - m)).mapHomologicalComplex _).obj H ⟶ N.obj U :=
    (NatTrans.mapHomologicalComplex (weightInclusion (j - m)) _).app H ≫ i.hom
  let F (c : ℤ) : Module.End ℂ ((N.obj U).X c) := ((η.app U).f c ≫ (position N c).map b).hom
  have hi' (c : ℤ) (x) : (i.hom.f c).hom (operator (H.X c) x) = F c ((i.hom.f c).hom x) :=
    ConcreteCategory.congr_hom (hi c) x
  let i' (c : ℤ) := ((HomologicalComplex.eval _ _ c).mapIso i).toLinearEquiv
  refine nonempty_layer_homology_equiv hT O e F hF M hs ι
    (fun c => (i' c).injective.comp Subtype.val_injective) (fun c => ?_) c
  rw [hO]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    exact map_mem_maxGenEigenspace (i.hom.f c).hom (hi' c) (h1 c ▸ x.2)
  · have h2 := map_mem_maxGenEigenspace (i' c).symm.toLinearMap (g := operator (H.X c)) (fun x =>
      (i' c).symm_apply_eq.2 (((congrArg (F c) ((i' c).apply_symm_apply x)).symm.trans
        (hi' c _).symm))) hx
    exact ⟨⟨_, h1 c ▸ h2⟩, (i' c).apply_symm_apply x⟩

end StatementNotions.WebsterWilliamson
