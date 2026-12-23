/-
The dual category of an exact module category over graded vector spaces of a non-trivial
group is not the category of vector spaces.
-/
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# The dual category of a module category over `Vec_G` is not `Vec`

Let `M` be an exact module category over `VecG k 1`, `k` algebraically closed, that is not
zero, and let `E = ModuleEnd k (VecG k 1) M` be its dual category. If every object of `E` is a
finite direct sum of copies of the unit object, as in the category of vector spaces, then `G`
is trivial (`subsingleton_of_forall_iso_unit_biproduct`).

Indeed `M` is semisimple and not zero; let `X` be a simple object. The module endofunctor
`adEnd`, the sum of the functors `δ_y ⊙ₗ -`, is a sum of copies of the identity functor, so
the identity of `δ_y ⊙ₗ X` is a sum of morphisms that factor through `X`; hence a natural
endomorphism of the identity functor of `M` is the same scalar on `X` and on `δ_y ⊙ₗ X`. A
morphism of module functors from the unit to `regEnd`, the sum of copies of the identity
functor indexed by `G`, has scalar components on `X`, and the module structure of `regEnd`
makes them equal to each other. As `regEnd` is a sum of copies of the unit, all the
projections of `regObj ⊙ₗ X` to `X` are therefore equal, which for two different elements of
`G` contradicts the orthogonality of the summands.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe u v₂ u₂

namespace TensorCat

namespace VecGModule

open groupCohomology VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type} [Group G] [Fintype G]
  [DecidableEq G] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (VecG k (1 : mulCocycles₃ G kˣ)) M]
  [IsExactModuleCategory k (VecG k (1 : mulCocycles₃ G kˣ)) M]

section Abstract

variable {A : Type*} [Category A] [Preadditive A] {ι : Type*} [Fintype ι]

/-- A retract `Y` of an object `Z` whose identity is a sum of morphisms through `X`: the
identity of `Y` is a sum of morphisms through `X`. -/
private theorem sum_comp_comp_eq_id_of_retract {X Y Z : A} (J : Y ⟶ Z) (R : Z ⟶ Y)
    (hJR : J ≫ R = 𝟙 Y) (P : ι → (Z ⟶ X)) (Q : ι → (X ⟶ Z)) (h : ∑ i, P i ≫ Q i = 𝟙 Z) :
    ∑ i, (J ≫ P i) ≫ Q i ≫ R = 𝟙 Y := by
  calc ∑ i, (J ≫ P i) ≫ Q i ≫ R = J ≫ (∑ i, P i ≫ Q i) ≫ R := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 Y := by rw [h, Category.id_comp, hJR]

/-- Two morphisms out of an object whose identity is a sum of morphisms through `X` are
equal as soon as they agree after each of the morphisms from `X`. -/
private theorem eq_of_sum_comp_eq_id {X Z W : A} (P : ι → (Z ⟶ X)) (Q : ι → (X ⟶ Z))
    (h : ∑ i, P i ≫ Q i = 𝟙 Z) {R R' : Z ⟶ W} (hQ : ∀ i, Q i ≫ R = Q i ≫ R') : R = R' := by
  calc R = (∑ i, P i ≫ Q i) ≫ R := by rw [h, Category.id_comp]
    _ = (∑ i, P i ≫ Q i) ≫ R' := by simp only [Preadditive.sum_comp, Category.assoc, hQ]
    _ = R' := by rw [h, Category.id_comp]

/-- If the identity of `Y` is a sum of morphisms through `X`, an endomorphism of `Y` that is
intertwined by the morphisms from `X` with a scalar endomorphism of `X` is that scalar. -/
private theorem eq_smul_id_of_sum_comp_eq_id {k : Type*} [Semiring k] [Linear k A] {X Y : A}
    (p : ι → (Y ⟶ X)) (q : ι → (X ⟶ Y)) (h : ∑ i, p i ≫ q i = 𝟙 Y) (φX : X ⟶ X) (φY : Y ⟶ Y)
    (hφ : ∀ i, q i ≫ φY = φX ≫ q i) (c : k) (hc : φX = c • 𝟙 X) : φY = c • 𝟙 Y := by
  calc φY = (∑ i, p i ≫ q i) ≫ φY := by rw [h, Category.id_comp]
    _ = ∑ i, c • (p i ≫ q i) := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Category.assoc, hφ i, hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    _ = c • 𝟙 Y := by rw [← Finset.smul_sum, h]

end Abstract

/-- The law of a morphism of module functors followed by a projection: if `F` commutes with
the module structure `D` at `a`, if `D` carries the projection `Q` to `Q'`, and if the
component `F₀ ≫ Q` at `X` is the scalar `c`, then so is the component `F₁ ≫ Q'` at
`a ⊙ₗ X`. -/
private theorem comp_eq_smul_id_of_law {k : Type*} [Semiring k] {C : Type*} [Category C]
    [MonoidalCategory C] {A : Type*} [Category A] [Preadditive A] [Linear k A]
    [MonoidalLeftAction C A] (a : C) {X RX RX' : A} {F₀ : X ⟶ RX} {F₁ : a ⊙ₗ X ⟶ RX'}
    {D : RX' ⟶ a ⊙ₗ RX} {Q : RX ⟶ X} {Q' : RX' ⟶ a ⊙ₗ X} (h1 : a ⊴ₗ F₀ = F₁ ≫ D)
    (h2 : D ≫ a ⊴ₗ Q = Q') (c : k) (hc : F₀ ≫ Q = c • 𝟙 X)
    (hlin : a ⊴ₗ (c • 𝟙 X) = c • 𝟙 (a ⊙ₗ X)) : F₁ ≫ Q' = c • 𝟙 (a ⊙ₗ X) := by
  rw [← h2, ← Category.assoc, ← h1, ← actionHomRight_comp, hc, hlin]

omit [IsAlgClosed k] [Fintype G] [DecidableEq G] in
/-- An object of the dual category that is a finite direct sum of copies of the unit: the
identity of its value at an object `m` is a finite sum of morphisms that factor through `m`,
the components of morphisms of module endofunctors to and from the unit. -/
private theorem exists_sum_app_comp_eq_id
    {F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (h : ∃ (n : ℕ) (b : Bicone (fun _ : Fin n =>
        𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M))),
      Nonempty b.IsBilimit ∧ Nonempty (F ≅ b.pt)) :
    ∃ (n : ℕ) (π : Fin n → (F ⟶ 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)))
      (ι : Fin n → (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ F)),
      ∀ m : M, ∑ i, (ModuleEnd.natTrans (π i)).app m ≫ (ModuleEnd.natTrans (ι i)).app m =
        𝟙 (F.toFunctor.obj m) := by
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h
  refine ⟨n, fun i => e.hom ≫ b.π i, fun i => b.ι i ≫ e.inv, fun m => ?_⟩
  have ht : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 𝟙 F := by
    have h1 : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [h1, Limits.IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  let ev : (F ⟶ F) →+ (F.toFunctor.obj m ⟶ F.toFunctor.obj m) :=
    { toFun := fun f => (ModuleEnd.natTrans f).app m
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 := congrArg ev ht
  rw [map_sum] at h2
  exact h2

omit [IsAlgClosed k] [DecidableEq G] in
/-- If the identity of the unit of the dual category of an exact module category over
`VecG k 1` is not zero, the module category has a simple object. -/
private theorem exists_simple
    (hM : 𝟙 (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) ≠ 0) :
    ∃ X : M, Simple X := by
  by_contra hno
  refine hM (ModuleEnd.hom_ext fun m => ?_)
  have hm := (isSemisimple_of_isExactModuleCategory k G (M := M)).isSemisimpleObject m
  exact (IsZero.iff_id_eq_zero m).mp (hm.isZero_of_forall_not_simple fun S hS => hno ⟨S, hS⟩)

/-- If every module endofunctor of an exact module category `M ≠ 0` over `VecG k 1` is a
finite direct sum of copies of the unit of the dual category, then the group `G` is
trivial. -/
theorem subsingleton_of_forall_iso_unit_biproduct
    (hM : 𝟙 (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) ≠ 0)
    (h : ∀ F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M,
      ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M))),
        Nonempty b.IsBilimit ∧ Nonempty (F ≅ b.pt)) :
    Subsingleton G := by
  have : IsLocallyFinite k M :=
    IsModuleCategory.toIsLocallyFinite (C := VecG k (1 : mulCocycles₃ G kˣ))
  -- a simple object, with scalar endomorphisms by Schur's lemma
  obtain ⟨X, hX⟩ := exists_simple (k := k) (G := G) (M := M) hM
  have := hX
  have hS := IsLocallyFinite.bijective_algebraMap_end k X
  have hX0 : 𝟙 X ≠ 0 := id_nonzero X
  -- acting by `δ_x` is faithful
  have hδ : ∀ x : G, 𝟙 (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ X) ≠ 0 := by
    intro x h0
    apply hX0
    apply (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).map_injective
    exact ((actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).map_id X).trans
      (h0.trans (ActionLinear.actionHomRight_zero k _ _ _).symm)
  -- the identity of `δ_x ⊙ X` factors through copies of `X`
  have hP : ∀ x : G, ∃ (n : ℕ) (p : Fin n → (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ X ⟶ X))
      (q : Fin n → (X ⟶ single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ X)),
      ∑ i, p i ≫ q i = 𝟙 (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ X) := by
    intro x
    obtain ⟨n, π, ι, hπι⟩ := exists_sum_app_comp_eq_id (h (adEnd k G M))
    exact ⟨n, _, _, sum_comp_comp_eq_id_of_retract ((adJ (k := k) x).app X)
      ((adQ (k := k) x).app X) (congrArg (fun t => t.app X) (adJ_adQ (k := k) (M := M) x))
      (fun i => (ModuleEnd.natTrans (π i)).app X) (fun i => (ModuleEnd.natTrans (ι i)).app X)
      (hπι X)⟩
  -- a morphism from the unit to `regEnd` has the same component at every `g`
  have hB : ∀ (f : 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ regEnd k G M) (g : G),
      (ModuleEnd.natTrans f).app X ≫ (regQ (k := k) g).app X =
        (ModuleEnd.natTrans f).app X ≫ (regQ (k := k) 1).app X := by
    intro f g
    obtain ⟨cg, hcg⟩ := exists_smul_id_eq hS
      ((ModuleEnd.natTrans f).app X ≫ (regQ (k := k) g).app X)
    obtain ⟨c1, hc1⟩ := exists_smul_id_eq hS
      ((ModuleEnd.natTrans f).app X ≫ (regQ (k := k) 1).app X)
    -- the component at `1` on `δ_g ⊙ X`, by the law of a morphism of module functors
    have h1 : (ModuleEnd.natTrans f).app (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) ≫
        (regQ (k := k) 1).app (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) =
        cg • 𝟙 (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) :=
      comp_eq_smul_id_of_law (single k (1 : mulCocycles₃ G kˣ) g)
        ((Category.id_comp _).symm.trans
          (ModuleEnd.δₗ_natTrans f (single k (1 : mulCocycles₃ G kˣ) g) X))
        ((δₗ_regQ_app (k := k) (M := M) g g X).trans (by rw [mul_inv_cancel])) cg hcg.symm
        (by rw [ActionLinear.actionHomRight_smul, actionHomRight_id])
    -- the same component, by naturality along the morphisms from `X`
    obtain ⟨n, p, q, hpq⟩ := hP g
    have h2 : (ModuleEnd.natTrans f).app (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) ≫
        (regQ (k := k) 1).app (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) =
        c1 • 𝟙 (single k (1 : mulCocycles₃ G kˣ) g ⊙ₗ X) :=
      eq_smul_id_of_sum_comp_eq_id p q hpq
        ((ModuleEnd.natTrans f).app X ≫ (regQ (k := k) 1).app X) _
        (fun i => (ModuleEnd.natTrans f ≫ regQ (k := k) 1).naturality (q i)) c1 hc1.symm
    have hcc : cg = c1 := smul_id_injective k (hδ g) (h1.symm.trans h2)
    exact hcg.symm.trans ((congrArg (fun c => c • 𝟙 X) hcc).trans hc1)
  -- so all the projections of `regObj ⊙ X` agree: it is a sum of copies of the unit
  obtain ⟨nK, πK, ιK, hK⟩ := exists_sum_app_comp_eq_id (h (regEnd k G M))
  have hR : ∀ g : G, (regQ (k := k) g).app X = (regQ (k := k) 1).app X := fun g =>
    eq_of_sum_comp_eq_id (fun i => (ModuleEnd.natTrans (πK i)).app X)
      (fun i => (ModuleEnd.natTrans (ιK i)).app X) (hK X) (fun i => hB (ιK i) g)
  refine ⟨fun g g' => ?_⟩
  by_contra hne
  have e1 : (regJ (k := k) g).app X ≫ (regQ (k := k) g').app X = 0 :=
    congrArg (fun t => t.app X) ((regJ_regQ (k := k) (M := M) g g').trans (if_neg hne))
  have e2 : (regJ (k := k) g).app X ≫ (regQ (k := k) g).app X = 𝟙 X :=
    congrArg (fun t => t.app X) ((regJ_regQ (k := k) (M := M) g g).trans (if_pos rfl))
  rw [hR g'] at e1
  rw [hR g, e1] at e2
  exact hX0 e2.symm

end VecGModule

end TensorCat
