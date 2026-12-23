import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeLoops
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Component
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Stage
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Concatenation on an infinite loop space

After two suspensions two loops are concatenated in the last or in the last but one coordinate.
The two multiplications of the infinite loop space so obtained interchange strictly and have the
constant loop as a unit up to homotopy, so that either is a commutative monoid up to homotopy.

## Main definitions

* `StableMappingClass.concatMul`: the multiplication of a choice of coordinates.
* `StableMappingClass.infiniteLoopMonoid`: the monoid, concatenating in the last coordinate.
* `StableMappingClass.componentMonoid`: the monoid of the component of the constant loop.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  CobordismProgram CobordismProgram.SphereGamma StableMappingClass.RationalLoop
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableMappingClass

section Cube

variable {Z : Type} [TopologicalSpace Z] {z : Z} {m : ℕ}

/-- The values of a concatenation, on the lower half. -/
theorem transAt_apply_of_le (i : Fin m) (f g : Ω^ (Fin m) Z z) {t : Fin m → I}
    (h : (t i : ℝ) ≤ 1 / 2) : GenLoop.transAt i f g t =
      f (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy, if_pos h]

/-- The values of a concatenation, on the upper half. -/
theorem transAt_apply_of_not_le (i : Fin m) (f g : Ω^ (Fin m) Z z) {t : Fin m → I}
    (h : ¬(t i : ℝ) ≤ 1 / 2) : GenLoop.transAt i f g t =
      g (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy, if_neg h]

/-- Concatenation is continuous in both loops. -/
theorem continuous_transAt (i : Fin m) :
    Continuous fun p : Ω^ (Fin m) Z z × Ω^ (Fin m) Z z => GenLoop.transAt i p.1 p.2 := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  change Continuous fun p : (Ω^ (Fin m) Z z × Ω^ (Fin m) Z z) × (Fin m → I) =>
    if (p.2 i : ℝ) ≤ 1 / 2
      then p.1.1 (Function.update p.2 i (Set.projIcc 0 1 zero_le_one (2 * p.2 i)))
      else p.1.2 (Function.update p.2 i (Set.projIcc 0 1 zero_le_one (2 * p.2 i - 1)))
  have hi : Continuous fun p : (Ω^ (Fin m) Z z × Ω^ (Fin m) Z z) × (Fin m → I) => (p.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  refine Continuous.if_le ?_ ?_ hi continuous_const fun p hp => ?_
  · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.update i (continuous_projIcc.comp (hi.const_mul 2))))
  · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.update i (continuous_projIcc.comp ((hi.const_mul 2).sub continuous_const))))
  · refine (p.1.1.2 _ ⟨i, Or.inr ?_⟩).trans (p.1.2.2 _ ⟨i, Or.inl ?_⟩).symm
    · rw [Function.update_self, hp]
      norm_num
    · rw [Function.update_self, hp]
      norm_num

/-- Loops read at a moving time in one coordinate. -/
def reparamAt (i : Fin m) (τ : C(I × I, I)) (h₀ : ∀ s, τ (s, 0) = 0) (h₁ : ∀ s, τ (s, 1) = 1) :
    C(I × Ω^ (Fin m) Z z, Ω^ (Fin m) Z z) :=
  ⟨fun r => ⟨⟨fun y => r.2 (Function.update y i (τ (r.1, y i))), r.2.1.continuous.comp
      (continuous_id.update i (τ.continuous.comp
        (continuous_const.prodMk (continuous_apply i))))⟩,
    fun y ⟨j, hj⟩ => r.2.2 _ ⟨j, by
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]
        rcases hj with h | h <;> rw [h]
        exacts [Or.inl (h₀ _), Or.inr (h₁ _)]
      · rwa [Function.update_of_ne hji]⟩⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.update i (τ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd))))))).subtype_mk _⟩

/-- The values of a loop read at a moving time. -/
theorem reparamAt_apply (i : Fin m) (τ : C(I × I, I)) (h₀ h₁) (s : I) (γ : Ω^ (Fin m) Z z)
    (y : Fin m → I) :
    reparamAt i τ h₀ h₁ (s, γ) y = γ (Function.update y i (τ (s, y i))) := rfl

/-- Without moving the time the loop is not changed. -/
theorem reparamAt_zero (i : Fin m) (τ : C(I × I, I)) (h₀ h₁) (h : ∀ t, τ (0, t) = t)
    (γ : Ω^ (Fin m) Z z) : reparamAt i τ h₀ h₁ (0, γ) = γ :=
  GenLoop.ext _ _ fun y => by rw [reparamAt_apply, h, Function.update_eq_self]

/-- Read at the right time the loop follows a constant one. -/
theorem reparamAt_rightTime (i : Fin m) (γ : Ω^ (Fin m) Z z) :
    reparamAt i rightTime rightTime_start rightTime_end (1, γ) =
      GenLoop.transAt i GenLoop.const γ := by
  refine GenLoop.ext _ _ fun y => ?_
  rw [reparamAt_apply]
  by_cases h : (y i : ℝ) ≤ 1 / 2
  · rw [transAt_apply_of_le i _ _ h, rightTime_one_of_le_half h]
    exact γ.2 _ ⟨i, Or.inl (Function.update_self _ _ _)⟩
  · rw [transAt_apply_of_not_le i _ _ h]
    congr 2
    simp [rightTime, max_eq_right (show (0 : ℝ) ≤ 2 * y i - 1 by linarith [not_le.1 h])]

/-- Read at the left time the loop is followed by a constant one. -/
theorem reparamAt_leftTime (i : Fin m) (γ : Ω^ (Fin m) Z z) :
    reparamAt i leftTime leftTime_start leftTime_end (1, γ) =
      GenLoop.transAt i γ GenLoop.const := by
  refine GenLoop.ext _ _ fun y => ?_
  rw [reparamAt_apply]
  by_cases h : (y i : ℝ) ≤ 1 / 2
  · rw [transAt_apply_of_le i _ _ h]
    congr 2
    simp [leftTime, min_eq_right (show 2 * (y i : ℝ) ≤ 1 by linarith)]
  · rw [transAt_apply_of_not_le i _ _ h, leftTime_one_of_half_le (not_le.1 h).le]
    exact γ.2 _ ⟨i, Or.inr (Function.update_self _ _ _)⟩

/-- Constant loops concatenate to the constant loop. -/
theorem transAt_const (i : Fin m) :
    GenLoop.transAt i (GenLoop.const : Ω^ (Fin m) Z z) GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun y => by
    by_cases h : (y i : ℝ) ≤ 1 / 2
    · rw [transAt_apply_of_le i _ _ h]; rfl
    · rw [transAt_apply_of_not_le i _ _ h]; rfl

/-- Suspension commutes with reading at a moving time. -/
theorem suspendLoop_reparamAt (E : SequentialSpectrum.{0}) (k m : ℕ) (i : Fin m) (τ : C(I × I, I))
    (h₀ h₁) (s : I) (γ : Ω^ (Fin m) (E.space k) (E.base k)) :
    E.suspendLoop k m (reparamAt i τ h₀ h₁ (s, γ)) =
      reparamAt i.succ τ h₀ h₁ (s, E.suspendLoop k m γ) := by
  refine GenLoop.ext _ _ fun y => ?_
  rw [SequentialSpectrum.suspendLoop_apply, reparamAt_apply, reparamAt_apply,
    SequentialSpectrum.suspendLoop_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  congr 3
  funext j
  simp only [Function.update_apply, Fin.succ_inj]

end Cube

variable (E : SequentialSpectrum.{0})

/-- A choice of coordinates of the stages from the second on, compatible with suspension. -/
structure CoordinateChoice where
  /-- The coordinate. -/
  index : ∀ q, Fin (q + 2)
  index_succ : ∀ q, index (q + 1) = (index q).succ

/-- The last coordinates. -/
def lastCoordinate : CoordinateChoice where
  index q := Fin.last (q + 1)
  index_succ _ := Fin.succ_last _ |>.symm

/-- The last but one coordinates. -/
def secondCoordinate : CoordinateChoice where
  index q := (Fin.last q).castSucc
  index_succ q := by rw [Fin.succ_castSucc, Fin.succ_last]

variable {E} (c : CoordinateChoice)

/-- The coordinate two stages up. -/
theorem CoordinateChoice.index_add_two (q : ℕ) : c.index (q + 2) = (c.index q).succ.succ := by
  rw [c.index_succ, c.index_succ]

/-- Two loops concatenated two stages up. -/
def concatTwice (q : ℕ) : C(pairStage E E q, loopStage E (q + 2)) :=
  (⟨fun p => GenLoop.transAt (c.index q) p.1 p.2,
    continuous_transAt (Z := E.space (q + 2)) (z := E.base (q + 2)) (c.index q)⟩ :
      C(loopStage E (q + 2) × loopStage E (q + 2), loopStage E (q + 2))).comp
    ((suspendTwice E q).prodMap (suspendTwice E q))

/-- Two suspensions of a concatenation. -/
theorem suspendTwice_transAt (q : ℕ) (i : Fin q) (a b : loopStage E q) :
    suspendTwice E q (GenLoop.transAt i a b) =
      GenLoop.transAt i.succ.succ (suspendTwice E q a) (suspendTwice E q b) :=
  (congrArg (E.suspendLoop (q + 1) (q + 1)) (E.suspendLoop_transAt q q i a b)).trans
    (E.suspendLoop_transAt (q + 1) (q + 1) i.succ _ _)

/-- The concatenations as maps to the infinite loop space from the sequence of pairs. -/
def concatCocone : Cocone (pairSequence (loopStageSucc E) (loopStageSucc E)) where
  pt := infiniteLoop.obj E
  ι := NatTrans.ofSequence
    (fun q => TopCat.toSSet.map (TopCat.ofHom (concatTwice c q)) ≫
      colimit.ι (loopSystem E) (q + 2)) fun q => by
    simp only [pairSequence, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (TopCat.toSSet.map_comp _ _).symm).trans ?_
    have e : pairSuspension (loopStageSucc E) (loopStageSucc E) q ≫
        TopCat.ofHom (concatTwice c (q + 1)) =
        TopCat.ofHom (concatTwice c q) ≫ loopStageSucc E (q + 2) := by
      refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
      show GenLoop.transAt (c.index (q + 1)) _ _ =
        E.suspendLoop (q + 2) (q + 2) (GenLoop.transAt (c.index q) _ _)
      rw [c.index_succ, SequentialSpectrum.suspendLoop_transAt]
      rfl
    refine (congrArg (fun u => TopCat.toSSet.map u ≫ colimit.ι (loopSystem E) (q + 1 + 2))
      e).trans ?_
    refine (congrArg (· ≫ _) (TopCat.toSSet.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    rw [← SphereGamma.loopSystem_map_succ]
    exact (congrArg _ (colimit.w (loopSystem E) (homOfLE (q + 2).le_succ))).trans
      (Category.comp_id _).symm

variable (E) in
/-- The infinite loop space of pairs is the square of the infinite loop space. -/
def pairIso : colimit (pairSequence (loopStageSucc E) (loopStageSucc E)) ≅
    infiniteLoop.obj E ⊗ infiniteLoop.obj E :=
  @asIso _ _ _ _ (pairComparison (loopStageSucc E) (loopStageSucc E))
    (isIso_pairComparison (loopStageSucc E) (loopStageSucc E))

/-- Concatenation on the infinite loop space. -/
def concatMul : infiniteLoop.obj E ⊗ infiniteLoop.obj E ⟶ infiniteLoop.obj E :=
  (pairIso E).inv ≫ colimit.desc _ (concatCocone c)

/-- The product of two families of loops of one stage. -/
theorem concatMul_stageSimplex {q n : ℕ} (f g : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    (concatMul c).app (op ⦋n⦌) (stageSimplex f, stageSimplex g) =
      stageSimplex ((concatTwice c q).comp (f.prodMk g)) := by
  let P := pairSequence (loopStageSucc E) (loopStageSucc E)
  let x : (P.obj q).obj (op ⦋n⦌) :=
    ((pairStage E E q).toSSetObjEquiv (op ⦋n⦌)).symm (f.prodMk g)
  let F := pairFst (loopStageSucc E) (loopStageSucc E)
  let G := pairSnd (loopStageSucc E) (loopStageSucc E)
  have hpair : (pairIso E).hom.app _
      ((colimit.ι P q).app (op ⦋n⦌) x) = (stageSimplex f, stageSimplex g) := by
    refine Prod.ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (congrArg (fun φ : P.obj q ⟶ infiniteLoop.obj E =>
        φ.app (op ⦋n⦌)) (ι_colimMap F q)) x).trans ?_
      exact congrArg ((colimit.ι (loopSystem E) q).app (op ⦋n⦌))
        (toSSet_map_symm (TopCat.ofHom ContinuousMap.fst) (f.prodMk g))
    · refine (ConcreteCategory.congr_hom (congrArg (fun φ : P.obj q ⟶ infiniteLoop.obj E =>
        φ.app (op ⦋n⦌)) (ι_colimMap G q)) x).trans ?_
      exact congrArg ((colimit.ι (loopSystem E) q).app (op ⦋n⦌))
        (toSSet_map_symm (TopCat.ofHom ContinuousMap.snd) (f.prodMk g))
  rw [← hpair]
  refine (ConcreteCategory.congr_hom (congrArg (fun φ : P.obj q ⟶ infiniteLoop.obj E =>
    φ.app (op ⦋n⦌)) (show colimit.ι P q ≫ (pairIso E).hom ≫
      concatMul c = (concatCocone c).ι.app q from
        (congrArg (colimit.ι P q ≫ ·) (Iso.hom_inv_id_assoc (pairIso E) _)).trans
          (colimit.ι_desc (concatCocone c) q))) x).trans ?_
  exact congrArg ((colimit.ι (loopSystem E) (q + 2)).app (op ⦋n⦌))
    (toSSet_map_symm (TopCat.ofHom (concatTwice c q)) (f.prodMk g))

/-- The constant loop is idempotent. -/
theorem concatMul_baseVertex :
    (concatMul c).app (op ⦋0⦌) (baseVertex E, baseVertex E) = baseVertex E := by
  refine (concatMul_stageSimplex c _ _).trans ?_
  refine Eq.trans ?_ (stageSimplex_const 2 0)
  refine congrArg stageSimplex (ContinuousMap.ext fun t => ?_)
  show GenLoop.transAt (c.index 0) (suspendTwice E 0 GenLoop.const)
    (suspendTwice E 0 GenLoop.const) = GenLoop.const
  rw [show suspendTwice E 0 GenLoop.const = (GenLoop.const : loopStage E 2) from
    (congrArg (E.suspendLoop 1 1) (E.suspendLoop_const 0 0)).trans (E.suspendLoop_const 1 1),
    transAt_const]

/-- Maps out of a cylinder on the infinite loop space are given stage by stage. -/
theorem exists_cylinder_desc {W : SSet.{0}}
    (h : ∀ q, (loopSystem E).obj q ⊗ Δ[1] ⟶ W)
    (hh : ∀ q, (loopSystem E).map (homOfLE q.le_succ) ▷ Δ[1] ≫ h (q + 1) = h q) :
    ∃ H : infiniteLoop.obj E ⊗ Δ[1] ⟶ W, ∀ q, colimit.ι (loopSystem E) q ▷ Δ[1] ≫ H = h q := by
  let k : Cocone (loopSystem E) :=
    { pt := (ihom (Δ[1] : SSet.{0})).obj W
      ι := NatTrans.ofSequence (fun q => MonoidalClosed.curry ((β_ _ _).hom ≫ h q)) fun q => by
        rw [Functor.const_obj_map, ← MonoidalClosed.curry_natural_left]
        refine ((congrArg MonoidalClosed.curry ?_).trans (Category.comp_id _).symm)
        exact (BraidedCategory.braiding_naturality_right_assoc Δ[1]
          ((loopSystem E).map (homOfLE q.le_succ)) (h (q + 1))).trans
            (congrArg ((β_ _ _).hom ≫ ·) (hh q)) }
  refine ⟨(β_ _ _).hom ≫ MonoidalClosed.uncurry (colimit.desc _ k), fun q => ?_⟩
  refine (BraidedCategory.braiding_naturality_left_assoc (colimit.ι (loopSystem E) q) Δ[1]
    (MonoidalClosed.uncurry (colimit.desc _ k))).trans ?_
  refine ((congrArg ((β_ _ _).hom ≫ ·) ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
    (congrArg MonoidalClosed.uncurry (colimit.ι_desc k q))))).trans ?_
  show (β_ _ _).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ _ _).hom ≫ h q)) = h q
  rw [MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- A family of loops that moves at the times of a compatible family of coordinates is a homotopy
from the identity of the infinite loop space to a map known on stages. -/
theorem homotopic_id_of_reparam (τ : C(I × I, I)) (h₀ : ∀ s, τ (s, 0) = 0)
    (h₁ : ∀ s, τ (s, 1) = 1) (hτ : ∀ t, τ (0, t) = t)
    (φ : infiniteLoop.obj E ⟶ infiniteLoop.obj E)
    (hφ : ∀ (q n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)),
      φ.app (op ⦋n⦌) (stageSimplex f) = stageSimplex (⟨fun t =>
        reparamAt (c.index q) τ h₀ h₁ (1, suspendTwice E q (f t)), by fun_prop⟩ :
          C(stdSimplex ℝ (Fin (n + 1)), loopStage E (q + 2)))) :
    Homotopic φ (𝟙 _) := by
  let F : ∀ q, C(I × loopStage E q, loopStage E (q + 2)) := fun q =>
    (reparamAt (c.index q) τ h₀ h₁).comp
      ((ContinuousMap.id I).prodMap (suspendTwice E q))
  obtain ⟨H, hH⟩ := exists_cylinder_desc (W := infiniteLoop.obj E)
    (fun q => singFamily (F q) ≫ colimit.ι (loopSystem E) (q + 2)) fun q => by
      have hn := singFamily_naturality (F q) (F (q + 1)) (loopStageSucc E q)
        (loopStageSucc E (q + 2)) fun t γ => by
          show reparamAt (c.index (q + 1)) τ h₀ h₁ (t, _) =
            E.suspendLoop (q + 2) (q + 2) (reparamAt (c.index q) τ h₀ h₁ (t, _))
          rw [c.index_succ, suspendLoop_reparamAt]
          rfl
      rw [SphereGamma.loopSystem_map_succ]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
        ((Category.assoc _ _ _).trans (congrArg (singFamily (F q) ≫ ·) ?_)))
      rw [← SphereGamma.loopSystem_map_succ]
      exact colimit.w (loopSystem E) (homOfLE (q + 2).le_succ)
  refine (Homotopic.of_map H ?_ ?_).symm
  · refine colimit.hom_ext fun q => ?_
    refine (SSet.ι₀_comp_assoc _ _).symm.trans ((congrArg (SSet.ι₀ ≫ ·) (hH q)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (ι₀_singFamily (F q) (TopCat.ofHom (suspendTwice E q))
          fun γ => reparamAt_zero _ _ h₀ h₁ hτ _)).trans ?_)))
    refine Eq.trans ?_ (Category.comp_id _).symm
    show TopCat.toSSet.map (loopStageSucc E q ≫ loopStageSucc E (q + 1)) ≫ _ = _
    rw [Functor.map_comp, ← SphereGamma.loopSystem_map_succ, ← SphereGamma.loopSystem_map_succ]
    exact (Category.assoc _ _ _).trans ((congrArg _ (colimit.w (loopSystem E)
      (homOfLE (q + 1).le_succ))).trans (colimit.w (loopSystem E) (homOfLE q.le_succ)))
  · refine colimit.hom_ext fun q => ?_
    refine (SSet.ι₁_comp_assoc _ _).symm.trans ((congrArg (SSet.ι₁ ≫ ·) (hH q)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (ι₁_singFamily (F q)
          (TopCat.ofHom ((F q).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))))
          fun γ => rfl)).trans ?_)))
    refine SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨f, rfl⟩ := ((loopStage E q).toSSetObjEquiv (op ⦋n⦌)).symm.surjective x
    exact (congrArg ((colimit.ι (loopSystem E) (q + 2)).app (op ⦋n⦌)) (toSSet_map_symm _ f)).trans
      (hφ q n f).symm

/-- Following the constant loop is homotopic to the identity. -/
theorem concatMul_left_unit :
    Homotopic (lift (SSet.const (baseVertex E)) (𝟙 _) ≫ concatMul c) (𝟙 _) := by
  refine homotopic_id_of_reparam c rightTime rightTime_start rightTime_end rightTime_zero _
    fun q n f => ?_
  refine ((congrArg ((concatMul c).app (op ⦋n⦌)) (Prod.ext (map_baseVertex q n) rfl :
    ((infiniteLoop.obj E).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (baseVertex E),
      stageSimplex f) = (stageSimplex (ContinuousMap.const _ GenLoop.const),
        stageSimplex f)))).trans
        ((concatMul_stageSimplex c _ _).trans
            (congrArg stageSimplex (ContinuousMap.ext fun t => ?_)))
  refine Eq.trans ?_ (reparamAt_rightTime (c.index q) _).symm
  exact congrArg (fun a => GenLoop.transAt (c.index q) a _)
    ((congrArg (E.suspendLoop (q + 1) (q + 1)) (E.suspendLoop_const q q)).trans
      (E.suspendLoop_const (q + 1) (q + 1)))

/-- Being followed by the constant loop is homotopic to the identity. -/
theorem concatMul_right_unit :
    Homotopic (lift (𝟙 _) (SSet.const (baseVertex E)) ≫ concatMul c) (𝟙 _) := by
  refine homotopic_id_of_reparam c leftTime leftTime_start leftTime_end leftTime_zero _
    fun q n f => ?_
  refine ((congrArg ((concatMul c).app (op ⦋n⦌)) (Prod.ext rfl (map_baseVertex q n) :
    (stageSimplex f, (infiniteLoop.obj E).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (baseVertex E)) = (stageSimplex f,
        stageSimplex (ContinuousMap.const _ GenLoop.const))))).trans
        ((concatMul_stageSimplex c _ _).trans
            (congrArg stageSimplex (ContinuousMap.ext fun t => ?_)))
  refine Eq.trans ?_ (reparamAt_leftTime (c.index q) _).symm
  exact congrArg (GenLoop.transAt (c.index q) _)
    ((congrArg (E.suspendLoop (q + 1) (q + 1)) (E.suspendLoop_const q q)).trans
      (E.suspendLoop_const (q + 1) (q + 1)))

/-- Concatenations two and four stages up interchange. -/
theorem concatTwice_interchange (q : ℕ) (a b a' b' : loopStage E q) :
    concatTwice lastCoordinate (q + 2)
        (concatTwice secondCoordinate q (a, b), concatTwice secondCoordinate q (a', b')) =
      concatTwice secondCoordinate (q + 2)
        (concatTwice lastCoordinate q (a, a'), concatTwice lastCoordinate q (b, b')) := by
  let T := suspendTwice E (q + 2)
  let S := suspendTwice E q
  change GenLoop.transAt (lastCoordinate.index (q + 2))
      (T (GenLoop.transAt (secondCoordinate.index q) (S a) (S b)))
      (T (GenLoop.transAt (secondCoordinate.index q) (S a') (S b'))) =
    GenLoop.transAt (secondCoordinate.index (q + 2))
      (T (GenLoop.transAt (lastCoordinate.index q) (S a) (S a')))
      (T (GenLoop.transAt (lastCoordinate.index q) (S b) (S b')))
  rw [suspendTwice_transAt (q + 2) (secondCoordinate.index q) (S a) (S b),
    suspendTwice_transAt (q + 2) (secondCoordinate.index q) (S a') (S b'),
    suspendTwice_transAt (q + 2) (lastCoordinate.index q) (S a) (S a'),
    suspendTwice_transAt (q + 2) (lastCoordinate.index q) (S b) (S b'),
    ← secondCoordinate.index_add_two, ← lastCoordinate.index_add_two]
  exact GenLoop.transAt_distrib (fun h => (Fin.castSucc_lt_last _).ne h.symm) _ _ _ _

variable (E) in
/-- Concatenations in the two coordinates interchange. -/
theorem concatMul_interchange {L : SSet.{0}} (a b a' b' : L ⟶ infiniteLoop.obj E) :
    lift (lift a b ≫ concatMul secondCoordinate) (lift a' b' ≫ concatMul secondCoordinate) ≫
        concatMul lastCoordinate =
      lift (lift a a' ≫ concatMul lastCoordinate) (lift b b' ≫ concatMul lastCoordinate) ≫
        concatMul secondCoordinate := by
  refine SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun l => ?_
  suffices key : ∀ x y x' y' : (infiniteLoop.obj E) _⦋n⦌,
      (concatMul lastCoordinate).app (op ⦋n⦌)
          ((concatMul secondCoordinate).app (op ⦋n⦌) (x, y),
            (concatMul secondCoordinate).app (op ⦋n⦌) (x', y')) =
        (concatMul secondCoordinate).app (op ⦋n⦌)
          ((concatMul lastCoordinate).app (op ⦋n⦌) (x, x'),
            (concatMul lastCoordinate).app (op ⦋n⦌) (y, y')) from
    key (a.app (op ⦋n⦌) l) (b.app (op ⦋n⦌) l) (a'.app (op ⦋n⦌) l) (b'.app (op ⦋n⦌) l)
  intro x y x' y'
  obtain ⟨q₁, f₁, rfl⟩ := exists_stageSimplex_eq x
  obtain ⟨q₂, f₂, rfl⟩ := exists_stageSimplex_eq y
  obtain ⟨q₃, f₃, rfl⟩ := exists_stageSimplex_eq x'
  obtain ⟨q₄, f₄, rfl⟩ := exists_stageSimplex_eq y'
  let q := max (max q₁ q₂) (max q₃ q₄)
  obtain ⟨g₁, h₁⟩ := exists_stageSimplex_eq_of_le (show q₁ ≤ q by omega) f₁
  obtain ⟨g₂, h₂⟩ := exists_stageSimplex_eq_of_le (show q₂ ≤ q by omega) f₂
  obtain ⟨g₃, h₃⟩ := exists_stageSimplex_eq_of_le (show q₃ ≤ q by omega) f₃
  obtain ⟨g₄, h₄⟩ := exists_stageSimplex_eq_of_le (show q₄ ≤ q by omega) f₄
  rw [← h₁, ← h₂, ← h₃, ← h₄, concatMul_stageSimplex, concatMul_stageSimplex,
    concatMul_stageSimplex, concatMul_stageSimplex, concatMul_stageSimplex,
    concatMul_stageSimplex]
  exact congrArg stageSimplex (ContinuousMap.ext fun t =>
    concatTwice_interchange q (g₁ t) (g₂ t) (g₃ t) (g₄ t))

variable (E) in
/-- The infinite loop space as a monoid up to homotopy. -/
def infiniteLoopMonoid : HMonoid (infiniteLoop.obj E) :=
  hMonoidOfInterchange (concatMul_left_unit lastCoordinate) (concatMul_right_unit lastCoordinate)
    (concatMul_left_unit secondCoordinate) (concatMul_right_unit secondCoordinate)
    (concatMul_interchange E)

variable (E) in
/-- The component of the constant loop as a monoid up to homotopy. -/
def componentMonoid : HMonoid (vertexComponent (infiniteLoop.obj E) (baseVertex E) : SSet.{0}) :=
  (infiniteLoopMonoid E).component (concatMul_baseVertex lastCoordinate)

end StableMappingClass
