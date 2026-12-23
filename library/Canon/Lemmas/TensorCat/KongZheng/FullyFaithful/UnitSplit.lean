/-
The counits of the induction on the summands of the components of the unit object.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.MoritaCentre.InductionExistence
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSummands
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Grothendieck.BasedRing

/-!
# Induction when the unit object is a sum of simple objects

Let `X` be a finite split semisimple family of a rigid linear monoidal category and `D` a
decomposition of the unit object over it, with idempotents `e j = D.π j ≫ D.ι j`.

* `TensorCat.MoritaCentre.summandCounit X' i p q V`: the morphism `ind V ⟶ V` that is given by
  `p` and `q` on the summand of `i` and vanishes on the others; it is natural and commutes with
  tensoring by objects of the centre.
* `TensorCat.MoritaCentre.diagCounit X' D V`: its sum over the summands of the unit object; after
  the unit of the induction it is the projection `∑ j, e j · V · e j` on the diagonal components
  (`TensorCat.MoritaCentre.inductionUnit_diagCounit`).
* `TensorCat.MoritaCentre.loop_mem_closure`: the loop formed at the unit object is a sum of
  morphisms through the unit object.
* `TensorCat.MoritaCentre.isSplitSemisimple_out_of_isMultifusion`: the representatives of the
  simple classes of a multifusion category.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

noncomputable section

namespace TensorCat.MoritaCentre

open CenterInduction
open DrinfeldCenter (forget halfBraiding)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of an endomorphism of the unit object is that endomorphism. -/
theorem rightMate_tensorUnit (e : 𝟙_ C ⟶ 𝟙_ C) :
    rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) e = e := by
  symm
  apply eq_rightMate_of_evaluation
  change e ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ e ≫ (ρ_ (𝟙_ C)).hom
  rw [rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality]

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable [HasFiniteBiproducts C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X)

/-- The morphism `ind V ⟶ V` given by `p` and `q` on the summand of `i`. -/
def summandCounit (i : ι) (p : X' i ⟶ 𝟙_ C) (q : X i ⟶ 𝟙_ C) (V : C) : indObj X X' V ⟶ V :=
  prj X X' V i ≫ dmap V p q ≫ (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom

omit [MonoidalPreadditive C] [∀ i, ExactPairing (X i) (X' i)] in
/-- It vanishes on the other summands. -/
theorem inj_summandCounit_of_ne {a i : ι} (hai : a ≠ i) (p : X' i ⟶ 𝟙_ C) (q : X i ⟶ 𝟙_ C)
    (V : C) : inj X X' V a ≫ summandCounit X' i p q V = 0 := by
  classical
  rw [summandCounit, ← Category.assoc, biproduct.ι_π_ne _ hai, zero_comp]

omit [MonoidalPreadditive C] [∀ i, ExactPairing (X i) (X' i)] in
/-- Its value on its summand. -/
theorem inj_summandCounit (i : ι) (p : X' i ⟶ 𝟙_ C) (q : X i ⟶ 𝟙_ C) (V : C) :
    inj X X' V i ≫ summandCounit X' i p q V =
      dmap V p q ≫ (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom := by
  classical
  rw [summandCounit, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]

/-- It is natural. -/
theorem summandCounit_naturality [RigidCategory C] (i : ι) (p : X' i ⟶ 𝟙_ C)
    (q : X i ⟶ 𝟙_ C) {V V' : C} (f : V ⟶ V') :
    adjHom (X := X) X' V (CenterInduction.halfBraiding X' V' h) (f ≫ inductionUnit X' V' h) ≫
      summandCounit X' i p q V' = summandCounit X' i p q V ≫ f := by
  refine map_indObj_hom_ext X' V (𝟭 C) fun a => ?_
  change inj X X' V a ≫ _ = inj X X' V a ≫ _
  rw [← Category.assoc, ← iota_family X' V h a, iota_adjHom_comp_inductionUnit X' h f,
    iota_family X' V' h a, iota_family X' V h a, Category.assoc,
    ← Category.assoc (inj X X' V a)]
  by_cases ha : a = i
  · subst ha
    rw [inj_summandCounit X' a p q V', inj_summandCounit X' a p q V, dmap_unit_natural]
    simp only [Category.assoc]
  · rw [inj_summandCounit_of_ne X' ha p q V', inj_summandCounit_of_ne X' ha p q V, comp_zero,
      zero_comp]

/-- It commutes with tensoring by an object of the centre. -/
theorem adjHom_whiskerLeft_summandCounit (i : ι) (p : X' i ⟶ 𝟙_ C) (q : X i ⟶ 𝟙_ C) (V : C)
    {T : C} (b : HalfBraiding T) (b' : HalfBraiding (T ⊗ indObj X X' V))
    (hb' : ∀ a, (b'.β (X a)).hom = (α_ _ _ _).hom ≫ T ◁ sigma X' V h (X a) (X' a) ≫
      (α_ _ _ _).inv ≫ (b.β (X a)).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom) :
    adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h) ≫ T ◁ summandCounit X' i p q V =
      summandCounit X' i p q (T ⊗ V) := by
  refine map_indObj_hom_ext X' _ (𝟭 C) fun a => ?_
  change inj X X' _ a ≫ _ ≫ _ = inj X X' _ a ≫ _
  rw [← Category.assoc, ← iota_family X' (T ⊗ V) h a,
    iota_adjHom_whiskerLeft_inductionUnit X' h V b b' (X a) (X' a) (hb' a), iota_family,
    iota_family, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  by_cases ha : a = i
  · subst ha
    rw [inj_summandCounit X' a p q V, inj_summandCounit X' a p q]
    have hp : (b.β (X' a)).inv ≫ T ◁ p = p ▷ T ≫ (b.β (𝟙_ C)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, HalfBraiding.naturality]
    have hu : (b.β (𝟙_ C)).inv = (λ_ T).hom ≫ (ρ_ T).inv := by
      rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, HalfBraiding.β_unit_hom]
      simp
    dsimp only [summandShift, dmap]
    calc
      _ = 𝟙 _ ⊗≫ ((b.β (X' a)).inv ≫ T ◁ p) ▷ (V ⊗ X a) ⊗≫ T ◁ V ◁ q ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [hp, hu]; monoidal
  · rw [inj_summandCounit_of_ne X' ha p q V, inj_summandCounit_of_ne X' ha p q,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero]

variable (D : Decomposition X (𝟙_ C))

omit [Fintype ι] [∀ i, ExactPairing (X i) (X' i)] [MonoidalPreadditive C]
  [HasFiniteBiproducts C] in
/-- Two summands of the unit object with the same index vanish: the endomorphisms of the unit
object commute. -/
theorem Decomposition.ι_eq_zero_of_idx_eq {j l : Fin D.n} (hjl : j ≠ l)
    (hidx : D.idx j = D.idx l) : D.ι j = 0 := by
  have hπ := D.ι_π_ne j l hjl
  have hπ' := D.ι_π_ne l j hjl.symm
  have h1 := D.ι_π j
  have h2 := D.ι_π l
  have key : ∀ {A B : C} (hAB : A = B) (a : A ⟶ 𝟙_ C) (b : B ⟶ 𝟙_ C) (a' : 𝟙_ C ⟶ A)
      (b' : 𝟙_ C ⟶ B), a ≫ a' = 𝟙 A → b ≫ b' = 𝟙 B → a ≫ b' = 0 → b ≫ a' = 0 → a = 0 := by
    rintro A _ rfl a b a' b' haa hbb hab hba
    -- the morphism through the first projection and the second inclusion
    have ht : a' ≫ b = 0 := by
      have hcomm := unit_end_comm (a' ≫ b) (b' ≫ b)
      simp only [Category.assoc] at hcomm
      rw [reassoc_of% hba, reassoc_of% hbb, zero_comp, comp_zero] at hcomm
      exact hcomm
    have hid : 𝟙 A = 0 := by
      calc 𝟙 A = (a ≫ a') ≫ (b ≫ b') := by rw [haa, hbb, Category.id_comp]
        _ = a ≫ (a' ≫ b) ≫ b' := by simp only [Category.assoc]
        _ = 0 := by rw [ht, zero_comp, comp_zero]
    rw [← Category.id_comp a, hid, zero_comp]
  exact key (congrArg X hidx) (D.ι j) (D.ι l) (D.π j) (D.π l) h1 h2 hπ hπ'

/-- The sum of the counits of the summands of the unit object. -/
def diagCounit (V : C) : indObj X X' V ⟶ V :=
  ∑ j, summandCounit X' (D.idx j)
    (rightMate (𝟙_ C) (𝟙_ C) (X (D.idx j)) (X' (D.idx j)) (D.π j)) (D.ι j) V

/-- The counit is natural. -/
theorem diagCounit_naturality [RigidCategory C] {V V' : C} (f : V ⟶ V') :
    adjHom (X := X) X' V (CenterInduction.halfBraiding X' V' h) (f ≫ inductionUnit X' V' h) ≫
      diagCounit X' D V' = diagCounit X' D V ≫ f := by
  simp only [diagCounit, Preadditive.comp_sum, Preadditive.sum_comp,
    summandCounit_naturality X' h]

/-- The counit commutes with tensoring by an object of the centre. -/
theorem adjHom_whiskerLeft_diagCounit (V : C) {T : C} (b : HalfBraiding T)
    (b' : HalfBraiding (T ⊗ indObj X X' V))
    (hb' : ∀ a, (b'.β (X a)).hom = (α_ _ _ _).hom ≫ T ◁ sigma X' V h (X a) (X' a) ≫
      (α_ _ _ _).inv ≫ (b.β (X a)).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom) :
    adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h) ≫ T ◁ diagCounit X' D V =
      diagCounit X' D (T ⊗ V) := by
  simp only [diagCounit, whiskerLeft_sum, Preadditive.comp_sum,
    adjHom_whiskerLeft_summandCounit X' h _ _ _ V b b' hb']

/-- The unit of the induction followed by the counit is the projection on the diagonal
components. -/
theorem inductionUnit_diagCounit (V : C) :
    inductionUnit X' V h ≫ diagCounit X' D V =
      ∑ j, unitLeftMul (D.π j ≫ D.ι j) V ≫ unitRightMul (D.π j ≫ D.ι j) V := by
  rw [diagCounit, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inductionUnit, iota_eq_iotaOf X' V h D, iotaOf]
  simp only [Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single j]
  · rw [inj_summandCounit, dmap_comp_assoc, ← rightMate_comp (Y' := X' (D.idx j)),
      rightMate_tensorUnit]
    dsimp only [unitLeftMul, unitRightMul, dmap]
    monoidal
  · intro l _ hl
    by_cases hidx : D.idx l = D.idx j
    · rw [Decomposition.ι_eq_zero_of_idx_eq D hl hidx, rightMate_zero, dmap_zero_left, zero_comp,
        comp_zero, comp_zero]
    · rw [inj_summandCounit_of_ne X' hidx, comp_zero, comp_zero, comp_zero]
  · exact fun hj => absurd (Finset.mem_univ j) hj

omit [Fintype ι] [HasFiniteBiproducts C] in
/-- An object on which the endomorphisms of the unit object act in the same way from both sides
is fixed by the projection on the diagonal components. -/
theorem sum_unitLeftMul_unitRightMul_eq_id {V : C}
    (hV : ∀ e : 𝟙_ C ⟶ 𝟙_ C, unitLeftMul e V = unitRightMul e V) :
    ∑ j, unitLeftMul (D.π j ≫ D.ι j) V ≫ unitRightMul (D.π j ≫ D.ι j) V = 𝟙 V := by
  have h2 : ∀ j, unitLeftMul (D.π j ≫ D.ι j) V ≫ unitRightMul (D.π j ≫ D.ι j) V =
      unitLeftMul (D.π j ≫ D.ι j) V := by
    intro j
    rw [← hV]
    simp only [unitLeftMul, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% D.ι_π j]
  simp only [h2]
  simp only [unitLeftMul, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← sum_whiskerRight, D.total]
  simp

/-- The loop of `d` formed by the unit, the half-braiding of the induction of `𝟙` and the counit
is a sum of morphisms through the unit object. -/
theorem loop_mem_closure (d d' : C) [ExactPairing d d'] :
    (λ_ d).inv ≫ inductionUnit X' (𝟙_ C) h ▷ d ≫ sigma X' (𝟙_ C) h d d' ≫
        d ◁ diagCounit X' D (𝟙_ C) ≫ (ρ_ d).hom ∈
      AddSubmonoid.closure {f : d ⟶ d | ∃ (a : d ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ d), f = a ≫ b} := by
  obtain ⟨E⟩ := h.decomp d
  rw [← Category.assoc (inductionUnit X' (𝟙_ C) h ▷ d), inductionUnit_whiskerRight_sigma]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, iota_eq_iotaOf X' (𝟙_ C) h E, iotaOf,
    diagCounit]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]
  refine AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.sum_mem _ fun j _ => ?_
  rw [Category.assoc]
  by_cases hidx : E.idx j = D.idx l
  · have key : ∀ {i : ι} (hi : i = D.idx l) (p : d' ⟶ X' i) (q : d ⟶ X i),
        (λ_ d).inv ≫ unitPush (𝟙_ C) d d' ≫ d ◁ (dmap (𝟙_ C) p q ≫ inj X X' (𝟙_ C) i ≫
          summandCounit X' (D.idx l)
            (rightMate (𝟙_ C) (𝟙_ C) (X (D.idx l)) (X' (D.idx l)) (D.π l)) (D.ι l) (𝟙_ C)) ≫
              (ρ_ d).hom ∈
          AddSubmonoid.closure {f : d ⟶ d | ∃ (a : d ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ d), f = a ≫ b} := by
      rintro _ rfl p q
      rw [inj_summandCounit, dmap_comp_assoc, unitPush_comp_dmap]
      exact AddSubmonoid.subset_closure ⟨_, _, rfl⟩
    exact key hidx _ _
  · rw [inj_summandCounit_of_ne X' hidx, comp_zero, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero, comp_zero]
    exact AddSubmonoid.zero_mem _

end TensorCat.MoritaCentre

namespace TensorCat.MoritaCentre

open CenterInduction

variable (k : Type w') [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- The representatives of the classes of simple objects of a multifusion category form a split
semisimple family. -/
theorem isSplitSemisimple_out_of_isMultifusion [IsMultifusion k C] :
    IsSplitSemisimple k (fun a : SimpleClass C => a.out) := by
  have hscalar : ∀ (S : C) [Simple S] (f : S ⟶ S), ∃ c : k, f = c • 𝟙 S := fun S _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k S).2 f
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  exact ⟨SimpleClass.homOrthogonal_out, fun i f => hscalar _ f,
    fun Z => nonempty_decomposition_out k Z⟩

end TensorCat.MoritaCentre
