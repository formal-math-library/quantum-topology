/-
Three triangles at one vertex contracted to one triangle.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTree
import Canon.Lemmas.StateSum.CornerPairing
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.ThreadCompose

/-!
# Three triangles at one vertex

In the places of a tetrahedron let the triangles `0 1 2`, `1 2 3` and `0 1 3` meet at the
corner `1`.  Contracted along their three common sides they give the sum over the states of the
triangle `0 2 3` of the weight of the tetrahedron times the vertex of that triangle.  This is the
flip with the states of the triangle `0 1 2` contracted against a given one.

## Main results

* `scalarTraceForm_modelState_comp`: the trace of two states of one triangle.
* `sum_weightAt_smul_cornerVertex`: the contraction.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum TensorNetwork StringNet
open ShortProofs.TuraevViroRelative (StateIndex extendStates_of_labels_ne)
open TuraevViro (label modelBasis modelDualBasis)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- The trace of a vector of the model against a covector, on recorded states. -/
theorem scalarTraceForm_stateVec_comp {a b c : SimpleClass C} (q : StateIndex k C)
    {σ : StateIndex k C} (hσ : σ.labels = (a, b, c)) :
    scalarTraceForm k b.out (stateVec k a b c q ≫ stateCovec k a b c σ) =
      if q = σ then 1 else 0 := by
  obtain ⟨A, B, Cc, i⟩ := σ
  obtain ⟨rfl, rfl, rfl⟩ : A = a ∧ B = b ∧ Cc = c := by
    simpa [ShortProofs.TuraevViroRelative.StateIndex.labels, Prod.ext_iff] using hσ
  by_cases hq : q.labels = (A, B, Cc)
  · obtain ⟨A', B', C', l⟩ := q
    obtain ⟨rfl, rfl, rfl⟩ : A' = A ∧ B' = B ∧ C' = Cc := by
      simpa [ShortProofs.TuraevViroRelative.StateIndex.labels, Prod.ext_iff] using hq
    rw [stateVec_mk, stateCovec_mk]
    have h := tracePairing_modelDualBasis k (label k A') (label k B') (label k C')
      (modelBasis k (label k A') (label k B') (label k C') l) i
    rw [Module.Basis.repr_self, Finsupp.single_apply] at h
    refine Eq.trans (Eq.trans (tracePairing_apply ..).symm h) ?_
    simp
  · rw [show stateVec k A B Cc q = 0 from extendStates_of_labels_ne k _ hq, Limits.zero_comp,
      map_zero, if_neg fun h => hq (by rw [h])]

open Classical in
/-- The trace of two states of one triangle, in any order of its corners. -/
theorem scalarTraceForm_modelState_comp {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C)
    {s s' : V → V → V → StateIndex k C} (q σ : StateIndex k C) {x y z : V} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      s a b c = q ∧ s' a b c = σ ∧ σ.labels = (χ b c, χ a c, χ a b)) :
    scalarTraceForm k _ ((modelState k χ s x y z hxy hxz hyz).1 ≫
        (modelState k χ s' x y z hxy hxz hyz).2) = if q = σ then 1 else 0 := by
  refine EdgeObjects.tr_toOrder_comp _ (scalarTraceForm_cyclic k) _ _ hxy hxz hyz
    fun a b c ha hb hset => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hs a b c ha hb hset
  by_cases hq : q.labels = σ.labels
  · refine ⟨?_, ?_⟩
    · simp only [increasingState, h₁, h₂]
      exact (tr_eqToHom_comp (tr := scalarTraceForm k) _ _ _ _ _).trans
        (scalarTraceForm_stateVec_comp k q h₃)
    · simp only [increasingState, h₁, h₂]
      refine (tr_eqToHom_comp (tr := scalarTraceForm k) _ _ _ _ _).trans
        ((scalarTraceForm_stateVec_comp k σ (hq.trans h₃)).trans ?_)
      simp only [eq_comm]
  · have hne : q.labels ≠ (χ b c, χ a c, χ a b) := h₃ ▸ hq
    simp only [increasingState, h₁, h₂, show stateVec k _ _ _ q = 0 from
      extendStates_of_labels_ne k _ hne, show stateCovec k _ _ _ q = 0 from
      extendStates_of_labels_ne k _ hne]
    simp [if_neg fun h : q = σ => hq (by rw [h])]

/-- The states of a triangle in any order depend on the state of its increasing order alone. -/
theorem modelState_congr_of_increasing {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C)
    {s s' : V → V → V → StateIndex k C} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} → s a b c = s' a b c) :
    modelState k χ s x y z hxy hxz hyz = modelState k χ s' x y z hxy hxz hyz := by
  show EdgeObjects.toOrder _ _ x y z _ _ _ = EdgeObjects.toOrder _ _ x y z _ _ _
  have hs : ∀ (a b c : V) (ha : a < b) (hb : b < c), ({a, b, c} : Set V) = {x, y, z} →
      increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c ha hb
          (s a b c) =
        increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c ha hb
          (s' a b c) :=
    fun a b c ha hb hset => by rw [h a b c ha hb hset]
  unfold EdgeObjects.toOrder
  split_ifs
  · exact hs _ _ _ _ _ rfl
  all_goals first
    | exact congrArg _ (hs _ _ _ _ _ (by ext; simp; tauto))
    | exact congrArg _ (congrArg _ (hs _ _ _ _ _ (by ext; simp; tauto)))
    | exact congrArg _ (congrArg _ (congrArg _ (hs _ _ _ _ _ (by ext; simp; tauto))))

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Turning two legs is inserting the reversed vertex of their triangle, before that triangle's
covector. -/
theorem turnEquiv_comp_whiskerLeft_covector {V : Type*} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
    {O : EdgeObjects tr V} {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z}
    (hT : O.IsEquivariant T) (hO : HasPivotalTurns O) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {R : C} (ψ : 𝟙_ C ⟶ (O.obj y z ⊗ O.obj x y) ⊗ R) :
    turnEquiv (O.obj y z ⊗ O.obj x y) R ψ ≫ R ◁ (T x y z hxy hxz hyz).2 =
      cornerVertex O hxz.symm (T z y x hyz.symm hxz.symm hxy.symm) ≫ (α_ _ _ _).inv ≫
        contractLeg (nestEval (O.dual x y hxy).ε (O.dual y z hyz).ε) ψ ▷ (O.obj x z ⊗ 𝟙_ C) ≫
        R ◁ (ρ_ _).hom := by
  rw [turnEquiv_tensor, hO y z hyz, hO x y hxy, cornerVertex_reverse hT hxy hxz hyz]
  simp only [contractLeg, nestEval]
  calc
    _ = 𝟙 _ ⊗≫ (O.dual x y hxy).η' ⊗≫ O.obj y x ◁ (O.dual y z hyz).η' ▷ O.obj x y ⊗≫
        (O.obj y x ⊗ O.obj z y) ◁ ψ ▷ (O.obj y z ⊗ O.obj x y) ⊗≫
        O.obj y x ◁ ((O.dual y z hyz).ε ▷ (O.obj x y ⊗ R ⊗ O.obj y z ⊗ O.obj x y)) ⊗≫
        (((O.dual x y hxy).ε ▷ R) ▷ (O.obj y z ⊗ O.obj x y) ≫
          (𝟙_ C ⊗ R) ◁ (T x y z hxy hxz hyz).2) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (O.dual x y hxy).η' ⊗≫ O.obj y x ◁ (O.dual y z hyz).η' ▷ O.obj x y ⊗≫
        (O.obj y x ⊗ O.obj z y) ◁ ψ ▷ (O.obj y z ⊗ O.obj x y) ⊗≫
        ((O.obj y x ◁ (O.dual y z hyz).ε ▷ (O.obj x y ⊗ R)) ▷ (O.obj y z ⊗ O.obj x y) ≫
          (O.obj y x ⊗ (𝟙_ C ⊗ (O.obj x y ⊗ R))) ◁ (T x y z hxy hxz hyz).2) ⊗≫
        (O.dual x y hxy).ε ▷ R ▷ O.obj x z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (O.dual x y hxy).η' ⊗≫ O.obj y x ◁ (O.dual y z hyz).η' ▷ O.obj x y ⊗≫
        (O.obj y x ⊗ O.obj z y) ◁ (ψ ▷ (O.obj y z ⊗ O.obj x y) ≫
          ((O.obj y z ⊗ O.obj x y) ⊗ R) ◁ (T x y z hxy hxz hyz).2) ⊗≫
        O.obj y x ◁ ((O.dual y z hyz).ε ▷ (O.obj x y ⊗ R ⊗ O.obj x z)) ⊗≫
        (O.dual x y hxy).ε ▷ (R ⊗ O.obj x z) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

section Places

variable [L₀ : LinearOrder (Fin 4)] [Fintype (SimpleClass C)]
  (e01 e12 e23 e03 x j : SimpleClass C) (σ₀ σ₂ σ p₀ : StateIndex k C)

open Classical in
/-- The flip with the states of the triangle `0 1 2` contracted against `σ`. -/
theorem oldCut_comp_covector
    (hσ : ∀ a b c : Fin 4, L₀.lt a b → L₀.lt b c → ({a, b, c} : Set (Fin 4)) = {0, 1, 2} →
      σ.labels = (quadLabels e01 e12 e23 e03 x j b c, quadLabels e01 e12 e23 e03 x j a c,
        quadLabels e01 e12 e23 e03 x j a b)) :
    oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ ≫ (α_ _ _ _).inv ≫
        (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p₀ σ) 0 1 2
          (by decide) (by decide) (by decide)).2 ▷ _ =
      ∑ z : StateIndex k C,
        (modelEdges k (quadLabels e01 e12 e23 e03 x j)).weightAt
            (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ z σ))
            false (id : Fin 4 → Fin 4) Function.injective_id •
          cornerVertex (modelEdges k (quadLabels e01 e12 e23 e03 x j)) (by decide)
            (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ z σ) 3 0 2
              (by decide) (by decide) (by decide)) := by
  let O := fun j => modelEdges k (quadLabels e01 e12 e23 e03 x j)
  let T := fun j (p q : StateIndex k C) =>
    modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  have hT := fun j p q =>
    isEquivariant_modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  have hs : IsSplittingFamily k fun i => (O i).obj 0 2 := by
    rcases (show (0 : Fin 4) ≠ 2 by decide).lt_or_gt with h | h
    · rw [show (fun i => (O i).obj 0 2) = fun i : SimpleClass C => i.out from
        funext fun i => modelObj_of_lt k _ h]
      exact isSplittingFamily_out k
    · rw [show (fun i => (O i).obj 0 2) = fun i : SimpleClass C => (i.outᘁ : C) from
        funext fun i => modelObj_of_gt k _ h]
      exact isSplittingFamily_rightDual_out k
  -- the triangle `0 1 2` does not see the state of `0 2 3`
  have hcov : ∀ p, (T j p σ 0 1 2 (by decide) (by decide) (by decide)).2 =
      (T j p₀ σ 0 1 2 (by decide) (by decide) (by decide)).2 := fun p => by
    refine congrArg Prod.snd (modelState_congr_of_increasing k _ _ _ _ fun a b c hab hbc hset => ?_)
    rw [quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
        (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset,
      quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
        (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset]
    rfl
  have hlin : ∀ {X Y Z : C} (g : Y ⟶ Z) (a : SimpleClass C → k)
      (c : SimpleClass C → StateIndex k C → StateIndex k C → k)
      (f : SimpleClass C → StateIndex k C → StateIndex k C → (X ⟶ Y)),
      (∑ i, a i • ∑ q, ∑ p, c i q p • f i q p) ≫ g =
        ∑ i, a i • ∑ q, ∑ p, c i q p • (f i q p ≫ g) := fun g a c f => by
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine ((congrArg (· ≫ _) (oldCut_eq_sum_newCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ)).trans
    (hlin _ _ _ _)).trans ?_
  have hnew : ∀ i q p, newCut k e01 e12 e23 e03 x σ₀ σ₂ i p q ≫ (α_ _ _ _).inv ≫
      (T j p₀ σ 0 1 2 (by decide) (by decide) (by decide)).2 ▷ _ =
      cornerVertex (O i) (by decide) (T i p q 3 0 2 (by decide) (by decide) (by decide)) ≫
        ((T i p q 0 1 2 (by decide) (by decide) (by decide)).1 ≫
          (T j p₀ σ 0 1 2 (by decide) (by decide) (by decide)).2) ▷ _ := by
    intro i q p
    have hZ := contractLeg_cornerVertex (hT i p q) (x := 1) (y := 2) (z := 0) (by decide)
      (by decide) (by decide)
    simp only [newCut]
    rw [hZ]
    monoidal
  rw [Finset.sum_eq_single j ?_ fun h => absurd (Finset.mem_univ j) h]
  · rw [Finset.sum_eq_single σ ?_ fun h => absurd (Finset.mem_univ σ) h, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      erw [hnew j σ p]
      obtain ⟨c, hc⟩ := hs.exists_smul_id_eq j
        ((T j p σ 0 1 2 (by decide) (by decide) (by decide)).1 ≫
          (T j p₀ σ 0 1 2 (by decide) (by decide) (by decide)).2)
      have htr := congrArg (scalarTraceForm k ((O j).obj 0 2)) hc
      rw [map_smul, scalarTraceForm_id_modelObj k _ (show (0 : Fin 4) ≠ 2 by decide)] at htr
      have e := scalarTraceForm_modelState_comp k (quadLabels e01 e12 e23 e03 x j)
        (s := quadStates k σ₀ σ₂ p σ) (s' := quadStates k σ₀ σ₂ p σ) σ σ
        (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
        fun a b c' hab hbc hset =>
          ⟨quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
            (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset,
          quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
            (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset,
          hσ a b c' hab hbc hset⟩
      rw [if_pos rfl] at e
      rw [smul_eq_mul] at htr
      replace htr : c * PivotalCategoryB.scalarDim k j.out = 1 :=
        ((congrArg (c * ·) (ite_self _).symm).trans htr).trans
          ((congrArg (scalarTraceForm k _) (congrArg (_ ≫ ·) (hcov p).symm)).trans e)
      rw [← hc]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_smul]
      refine congrArg₂ (· • ·) ?_
        ((congrArg (_ ≫ ·) (id_whiskerRight ..)).trans (Category.comp_id _))
      rw [mul_left_comm, mul_comm _ c, htr, mul_one]
    · intro q _ hq
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hnew]
      obtain ⟨c, hc⟩ := hs.exists_smul_id_eq j
        ((T j p q 0 1 2 (by decide) (by decide) (by decide)).1 ≫
          (T j p₀ σ 0 1 2 (by decide) (by decide) (by decide)).2)
      have htr := congrArg (scalarTraceForm k ((O j).obj 0 2)) hc
      rw [map_smul, scalarTraceForm_modelState_comp k _ q σ _ _ _ fun a b c' hab hbc hset =>
        ⟨quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
          (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset,
        quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
          (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset,
        hσ a b c' hab hbc hset⟩, if_neg hq, scalarTraceForm_id_modelObj k _
          (show (0 : Fin 4) ≠ 2 by decide), smul_eq_mul] at htr
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 htr with h | h
        · exact h
        · exact absurd ((ite_self _).symm.trans h)
            (scalarDim_ne_zero_of_simple k ‹IsFusion k C› j.out)
      rw [← hc, hc0, zero_smul]
      simp
  · intro i _ hi
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_)
    erw [hnew i q p]
    refine smul_eq_zero_of_right _
      ((congrArg (fun g => _ ≫ g ▷ _) (hs.eq_zero_of_ne hi _)).trans ?_)
    simp only [MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
    rfl

/-- **Three triangles at the corner `1` contracted** give the sum over the states of the triangle
`0 2 3` of the weight times its vertex. -/
theorem sum_weightAt_smul_cornerVertex
    (hσ : ∀ a b c : Fin 4, L₀.lt a b → L₀.lt b c → ({a, b, c} : Set (Fin 4)) = {0, 1, 2} →
      σ.labels = (quadLabels e01 e12 e23 e03 x j b c, quadLabels e01 e12 e23 e03 x j a c,
        quadLabels e01 e12 e23 e03 x j a b)) :
    ∑ z : StateIndex k C,
        (modelEdges k (quadLabels e01 e12 e23 e03 x j)).weightAt
            (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ z σ))
            false (id : Fin 4 → Fin 4) Function.injective_id •
          cornerVertex (modelEdges k (quadLabels e01 e12 e23 e03 x j)) (by decide)
            (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ z σ) 2 3 0
              (by decide) (by decide) (by decide)) =
      cornerVertex (modelEdges k (quadLabels e01 e12 e23 e03 x j)) (by decide)
          (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p₀ σ) 2 1 0
            (by decide) (by decide) (by decide)) ≫ (α_ _ _ _).inv ≫
        contractLeg (nestEval
            ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).dual 0 1 (by decide)).ε
            ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).dual 1 2 (by decide)).ε)
          (oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ ≫ (α_ _ _ _).inv) ▷ _ ≫
        (α_ _ _ _).hom ≫
          (modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 3 0 ◁ ((ρ_ _).hom ▷ _) := by
  let χ := quadLabels e01 e12 e23 e03 x j
  let O := modelEdges k χ
  have hO := hasPivotalTurns_modelEdges k χ
  have h := oldCut_comp_covector k e01 e12 e23 e03 x j σ₀ σ₂ σ p₀ hσ
  have hswap := turnEquiv_comp_whiskerLeft_covector k (R := O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C))
    (isEquivariant_modelState k χ (quadStates k σ₀ σ₂ p₀ σ)) hO (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide)
    (oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ ≫ (α_ _ _ _).inv)
  let τ : (𝟙_ C ⟶ O.obj 0 2 ⊗ (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C))) →ₗ[k]
      (𝟙_ C ⟶ (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C)) ⊗ O.obj 0 2) :=
    { toFun := turnEquiv _ _
      map_add' := turnEquiv_add _ _
      map_smul' := turnEquiv_smul _ _ }
  have hturn := congrArg τ h
  rw [map_sum] at hturn
  simp only [map_smul] at hturn
  have hcorner : ∀ s, τ (cornerVertex O (by decide)
      (modelState k χ s 3 0 2 (by decide) (by decide) (by decide))) ≫
        (α_ _ _ _).hom ≫ O.obj 3 0 ◁ ((ρ_ _).hom ▷ _ ≫ O.obj 2 3 ◁ (ρ_ _).inv) =
      cornerVertex O (by decide) (modelState k χ s 2 3 0 (by decide) (by decide) (by decide)) :=
    fun s => turnEquiv_cornerVertex (isEquivariant_modelState k χ s) hO (x := 3) (y := 0) (z := 2)
      (by decide) (by decide) (by decide)
  refine (Finset.sum_congr rfl fun z _ =>
    congrArg _ (hcorner (quadStates k σ₀ σ₂ z σ)).symm).trans ?_
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp]
  rw [← hturn]
  show turnEquiv (O.obj 0 2) _ _ ≫ _ = _
  have hβ : ∀ β : O.obj 1 2 ⊗ O.obj 0 1 ⟶ O.obj 0 2,
      turnEquiv (O.obj 0 2) _ (oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ ≫ (α_ _ _ _).inv ≫
          β ▷ (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C))) =
        turnEquiv (O.obj 1 2 ⊗ O.obj 0 1) _
            (oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p₀ σ ≫ (α_ _ _ _).inv) ≫
          (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C)) ◁ β := fun β => by
    rw [← id_tensorHom, ← turnEquiv_comp_tensorHom, tensorHom_id, Category.assoc]
  rw [hβ, hswap]
  simp only [Category.assoc]
  monoidal

end Places

end ShortProofs.TuraevViroExtended
