import Canon.Bridge.Proofs.StableHomotopy.Spectrum
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Concat
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.Slant

/-!
# The stable class of a family of loops

A simplex of a stage with frontier at the constant loop has a class in the stable homotopy of the
spectrum, which suspension keeps and concatenation adds.  It is torsion when a multiple of the
slant chain of the simplex is null away from the other points.

## Main definitions

* `StableMappingClass.familyClass`: the class.

## Main results

* `StableMappingClass.exists_nsmul_familyClass_eq_zero`: torsion from the slant chain.
* `StableMappingClass.exists_homotopic_const_of_familyClass_eq_zero`: null homotopy at a stage.
-/

noncomputable section

namespace StableMappingClass

open CategoryTheory Canon Canon.CubeLoop Canon.LinkHomology Canon.StableHomotopy
  Canon.StableHomotopy.Spectrum CobordismProgram Set
open scoped unitInterval Topology Topology.Homotopy

section Point

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- The boundary of the chain of a loop vanishes. -/
theorem singularBoundary_pushChain_extend {n : ℕ} (g : Ω^ (Fin (n + 1)) X x₀) :
    singularBoundary X n (pushChain (extend g) (n + 1) (cubeChain (n + 1))) = 0 := by
  rw [← pushChain_singularBoundary, singularBoundary_cubeChain, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∀ t : ℝ, t = 0 ∨ t = 1 → (extend g).comp (facetMap n i t) = ContinuousMap.const _ x₀ :=
    fun t ht => ContinuousMap.ext fun y => g.2 _ ⟨i, ht.imp
      (fun h0 => projIcc_of_le_left zero_le_one ((facetMap_apply_same n i t y).trans h0).le)
      (fun h1 => projIcc_of_right_le zero_le_one ((facetMap_apply_same n i t y).trans h1).ge)⟩
  rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp, h 1 (.inr rfl), h 0 (.inl rfl),
    sub_self]
  exact zsmul_zero _

/-- A cycle of positive degree that is null away from the other points bounds. -/
theorem exists_boundary_eq_of_isNullAway {n : ℕ} {z : singularChains X (n + 1)}
    (hz : singularBoundary X n z = 0) (h : IsNullAway ({x₀}ᶜ) z) :
    ∃ d, singularBoundary X (n + 1) d = z := by
  obtain ⟨a, ha⟩ := h
  rw [compl_compl] at ha
  let p : C(({x₀} : Set X), X) := subtypeInclusion _
  obtain ⟨c, hc⟩ := exists_pushChain_eq ha
  have : Subsingleton ({x₀} : Set X) :=
    ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  have : PathConnectedSpace ({x₀} : Set X) :=
    { nonempty := ⟨⟨x₀, rfl⟩⟩
      joined := fun a b => Subsingleton.elim a b ▸ Joined.refl a }
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_homotopy_trivial (X := ({x₀} : Set X)) (m := n) ⟨x₀, rfl⟩
    (fun q _ _ => ⟨fun u v => Quotient.inductionOn₂ u v fun f g => congrArg _
      (GenLoop.ext f g fun y => Subsingleton.elim _ _)⟩)
    (c := c) (pushChain_subtypeInclusion_injective _ (by
      rw [pushChain_singularBoundary, hc, map_sub, hz, singularBoundary_boundary, sub_self,
        map_zero]))
  exact ⟨pushChain p (n + 2) w + a, by
    rw [map_add, ← pushChain_singularBoundary, hw, hc, sub_add_cancel]⟩

/-- The stable Hurewicz theorem in any dimension from two on. -/
theorem exists_nsmul_suspensionClass_eq_zero_of_two_le {Y : TopCat.{0}} {y₀ : Y}
    [PathConnectedSpace Y] {D : ℕ} (hD : 2 ≤ D) (g : Ω^ (Fin D) Y y₀) {e : ℕ} (he : 0 < e)
    (h : IsNullAway ({y₀}ᶜ) (e • pushChain (extend g) D (cubeChain D))) :
    ∃ b, 0 < b ∧ b • suspensionClass (k := (D : ℤ)) g rfl = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact exists_nsmul_suspensionClass_eq_zero g he (exists_boundary_eq_of_isNullAway
    (by rw [map_nsmul, singularBoundary_pushChain_extend, nsmul_zero]) h)

end Point

variable {E : SequentialSpectrum.{0}} {r : ℕ} {N : ℕ}

/-- The map from the suspensions of a space of a spectrum. -/
def levelFun (E : SequentialSpectrum.{0}) (r : ℕ) :
    ∀ j, C((Fin j → I) × E.space r, E.space (r + j))
  | 0 => ContinuousMap.snd
  | j + 1 => (E.structMap (r + j)).comp
      (((ContinuousMap.eval 0).comp ContinuousMap.fst).prodMk ((levelFun E r j).comp
        ((⟨fun u i => u i.succ, by fun_prop⟩ : C(Fin (j + 1) → I, Fin j → I)).prodMap
          (ContinuousMap.id _))))

/-- The map from the suspensions kills what they collapse. -/
theorem levelFun_collapsed : ∀ (j : ℕ) (a : (Fin j → I) × E.space r),
    IsCollapsed (TopCat.of (E.space r)) (E.base r) j a → levelFun E r j a = E.base (r + j)
  | 0, a, .inl ⟨i, _⟩ => i.elim0
  | 0, a, .inr h => h
  | j + 1, a, h => by
    show E.structMap (r + j) (a.1 0, levelFun E r j (_, a.2)) = E.base (r + j + 1)
    have hrest (h' : IsCollapsed (TopCat.of (E.space r)) (E.base r) j
        (fun i => a.1 i.succ, a.2)) :
        E.structMap (r + j) (a.1 0, levelFun E r j (fun i => a.1 i.succ, a.2)) =
          E.base (r + j + 1) := by
      rw [levelFun_collapsed j _ h']
      exact E.structMap_base _ _
    rcases h with ⟨i, hi⟩ | h
    · cases i using Fin.cases with
      | zero =>
        rcases hi with hi | hi <;> rw [hi]
        exacts [E.structMap_zero _ _, E.structMap_one _ _]
      | succ i => exact hrest (.inl ⟨i, hi⟩)
    · exact hrest (.inr h)

/-- The map on representatives from the suspension spectrum of a space of a spectrum. -/
def levelRep (E : SequentialSpectrum.{0}) (r : ℕ) {k k' : ℤ} (hk : k = k' + r)
    (a : (suspensionSpectrum (TopCat.of (E.space r)) (E.base r)).Representative k) :
    (SequentialSpectrum.toOther.obj E).Representative k' :=
  ⟨r + a.index, a.dim, by have := a.dim_eq; push_cast; omega,
    ⟨(⟨Quot.lift (levelFun E r a.index) fun _ _ h =>
      (levelFun_collapsed _ _ h.1).trans (levelFun_collapsed _ _ h.2).symm,
      continuous_quot_lift _ (levelFun E r a.index).continuous⟩ :
        C(SuspensionSpace (TopCat.of (E.space r)) (E.base r) a.index,
          E.space (r + a.index))).comp a.loop.1,
      fun y hy => (congrArg (Quot.lift (levelFun E r a.index) _) (a.loop.2 y hy)).trans
        (levelFun_collapsed _ _ (.inr rfl))⟩⟩

/-- The map on representatives commutes with suspension. -/
theorem levelRep_suspend {k k' : ℤ} (hk : k = k' + r)
    (a : (suspensionSpectrum (TopCat.of (E.space r)) (E.base r)).Representative k) :
    levelRep E r hk a.suspend = (levelRep E r hk a).suspend := by
  obtain ⟨n, m, h, f⟩ := a
  refine congrArg (fun l => (⟨r + n + 1, m + 1, by push_cast; omega, l⟩ :
    (SequentialSpectrum.toOther.obj E).Representative k'))
        (GenLoop.ext _ _ fun (y : Fin (m + 1) → I) => ?_)
  show Quot.lift (levelFun E r (n + 1)) _ (suspendPoint _ _ n (y 0, f (Fin.tail y))) =
    E.structMap (r + n) (y 0, Quot.lift (levelFun E r n) _ (f (Fin.tail y)))
  induction f (Fin.tail y) using Quot.ind with
  | mk x => rfl

/-- The stable homotopy of a space of a spectrum, read in that of the spectrum. -/
def levelHom (E : SequentialSpectrum.{0}) (r : ℕ) {k k' : ℤ} (hk : k = k' + r) :
    (suspensionSpectrum (TopCat.of (E.space r)) (E.base r)).StableHomotopyGroup k →+
      (SequentialSpectrum.toOther.obj E).StableHomotopyGroup k' :=
  AddMonoidHom.mk' (Quot.lift (fun a => StableHomotopyGroup.mk (levelRep E r hk a)) (by
    rintro a b (⟨n, m, h, f, g, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (Step.homotopic _ (H.map fun K => K.compContinuousMap _))
    · rw [levelRep_suspend]
      exact Quot.sound (Step.suspend _))) fun a b => by
    obtain ⟨c, n, m, h, f, g, rfl, rfl, -⟩ := exists_concatenation a b
    rw [mk_add_mk]
    show StableHomotopyGroup.mk (levelRep E r hk _) =
      StableHomotopyGroup.mk (levelRep E r hk _) + StableHomotopyGroup.mk (levelRep E r hk _)
    refine Eq.trans ?_ (mk_add_mk (n := r + n) (m := m) _ _ _).symm
    refine congrArg (fun l => StableHomotopyGroup.mk
        (⟨r + n, m + 1, by push_cast at h ⊢; omega, l⟩ :
      (SequentialSpectrum.toOther.obj E).Representative k')) (GenLoop.ext _ _ fun y => ?_)
    exact apply_ite (Quot.lift (levelFun E r n) _) _ _ _

/-- The class of a simplex of loops with frontier at the constant loop. -/
def familyClass {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) :
    (SequentialSpectrum.toOther.obj E).StableHomotopyGroup (N : ℤ) :=
  .mk ⟨r, N + r, by push_cast; ring, adjointLoop hτ⟩

/-- The class depends only on the simplex. -/
theorem familyClass_congr {τ τ' : SingularSimplex (loopStage E r) N} (h : τ = τ')
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) :
    familyClass hτ = familyClass (τ := τ') (h ▸ hτ) := by
  subst h
  rfl

/-- A simplex of loops whose slant chain is torsion away from the other points has a torsion
class. -/
theorem exists_nsmul_familyClass_eq_zero {M : ℕ} [PathConnectedSpace (E.space (r + 1))]
    {τ : SingularSimplex (loopStage E (r + 1)) (M + 1)}
    (hτ : ∀ t ∈ simplexFrontier (M + 1), τ t = GenLoop.const) {e : ℕ} (he : 0 < e)
    (h : IsNullAway ({E.base (r + 1)}ᶜ) (e • slantChain E (r + 1) (M + 1) τ.toChain)) :
    ∃ b, 0 < b ∧ b • familyClass hτ = 0 := by
  obtain ⟨u, hu⟩ := exists_isNullAway_adjointLoop_sub (E := E) (r := r + 1) M
  obtain ⟨a, ha⟩ := hu τ hτ
  obtain ⟨a', ha'⟩ := h
  have hnull : IsNullAway ({E.base (r + 1)}ᶜ)
      (e • pushChain (extend (adjointLoop hτ)) (M + 1 + (r + 1)) (cubeChain _)) :=
    ⟨e • a + (u : ℤ) • a', by
      convert add_mem (nsmul_mem ha e) (zsmul_mem ha' (u : ℤ)) using 1
      rw [map_add, map_nsmul, map_zsmul, nsmul_sub, nsmul_sub, zsmul_sub, smul_comm]
      abel⟩
  obtain ⟨b, hb, hb0⟩ := exists_nsmul_suspensionClass_eq_zero_of_two_le
    (Y := TopCat.of (E.space (r + 1))) (by omega) (adjointLoop hτ) he hnull
  refine ⟨b, hb, ?_⟩
  have := congrArg (levelHom E (r + 1) (k' := ((M + 1 : ℕ) : ℤ)) (by push_cast; ring)) hb0
  rw [map_nsmul, map_zero] at this
  exact this

/-- The adjoint loop of a suspended simplex is the suspended adjoint loop. -/
theorem adjointLoop_succ {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const)
    (hτ' : ∀ t ∈ simplexFrontier N, ((loopStageSucc E r).hom.comp τ) t = GenLoop.const) :
    adjointLoop hτ' = E.suspendLoop r (N + r) (adjointLoop hτ) := by
  refine GenLoop.ext _ _ fun y => ?_
  show E.structMap r (y (highIndex N (r + 1) 0), _) = E.structMap r (y 0, _)
  refine congrArg (E.structMap r) (Prod.ext (congrArg y (Fin.ext rfl)) ?_)
  show simplexLoop hτ _ _ = simplexLoop hτ _ _
  exact congrArg₂ (fun a b => simplexLoop hτ a b)
    (funext fun i => congrArg y (Fin.ext (show r + 1 + (i : ℕ) = r + i + 1 by omega)))
    (funext fun i => congrArg y (Fin.ext rfl))

/-- The frontier stays at the constant loop in the later stages. -/
theorem frontier_stageUp {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) (j : ℕ) :
    ∀ t ∈ simplexFrontier N, ((stageUp E r j).comp τ) t = GenLoop.const := fun t ht =>
  (congrArg (stageUp E r j) (hτ t ht)).trans (stageUp_const r j)

/-- The representatives of the class at the later stages. -/
theorem suspendIter_adjointLoop {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) :
    ∀ j, Representative.suspendIter j (⟨r, N + r, by push_cast; ring, adjointLoop hτ⟩ :
        (SequentialSpectrum.toOther.obj E).Representative (N : ℤ)) =
      ⟨r + j, N + (r + j), by push_cast; ring, adjointLoop (frontier_stageUp hτ j)⟩
  | 0 => rfl
  | j + 1 => (congrArg Representative.suspend (suspendIter_adjointLoop hτ j)).trans
      (congrArg (fun l => (⟨r + j + 1, N + (r + j) + 1, by push_cast; ring, l⟩ :
        (SequentialSpectrum.toOther.obj E).Representative (N : ℤ)))
        (adjointLoop_succ (frontier_stageUp hτ j) (frontier_stageUp hτ (j + 1))).symm)

/-- Later stages have the same class. -/
theorem familyClass_stageUp {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) (j : ℕ) :
    familyClass (frontier_stageUp hτ j) = familyClass hτ :=
  (congrArg StableHomotopyGroup.mk (suspendIter_adjointLoop hτ j).symm).trans
    (StableHomotopyGroup.mk_suspendIter j _)

/-- Two suspensions keep the class. -/
theorem familyClass_suspendTwice {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const)
    (hτ' : ∀ t ∈ simplexFrontier N, ((suspendTwice E r).comp τ) t = GenLoop.const) :
    familyClass hτ' = familyClass hτ :=
  (familyClass_congr (τ' := (stageUp E r 2).comp τ) (ContinuousMap.ext fun _ => rfl) hτ').trans
    (familyClass_stageUp hτ 2)

/-- A concatenation in a coordinate gives the sum of the classes. -/
theorem familyClass_transAt {q : ℕ} (i : Fin (q + 2))
    {τ τ' ρ : SingularSimplex (loopStage E (q + 2)) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const)
    (hτ' : ∀ t ∈ simplexFrontier N, τ' t = GenLoop.const)
    (hρ : ∀ t ∈ simplexFrontier N, ρ t = GenLoop.const)
    (h : ∀ t, ρ t = GenLoop.transAt i (τ t) (τ' t)) :
    familyClass hρ = familyClass hτ + familyClass hτ' := by
  have e : adjointLoop hρ =
      GenLoop.transAt (highIndex N (q + 2) i) (adjointLoop hτ) (adjointLoop hτ') := by
    refine GenLoop.ext _ _ fun y => ?_
    let low : Fin N → I := fun a => y (lowIndex N (q + 2) a)
    let high : Fin (q + 2) → I := fun a => y (highIndex N (q + 2) a)
    show ρ ((simplexUnitCube N).symm low) high = _
    rw [h]
    have hlow : ∀ (v : I) (a : Fin N),
        Function.update y (highIndex N (q + 2) i) v (lowIndex N (q + 2) a) = low a := fun v a =>
      Function.update_of_ne (show lowIndex N (q + 2) a ≠ highIndex N (q + 2) i from fun he => by
        simp only [lowIndex, highIndex, Fin.ext_iff] at he
        omega) v y
    have hhigh : ∀ (v : I) (a : Fin (q + 2)),
        Function.update y (highIndex N (q + 2) i) v (highIndex N (q + 2) a) =
          Function.update high i v a := fun v a => by
      simp only [Function.update_apply, high]
      exact if_congr ⟨fun he => Fin.ext (congrArg Fin.val he :), fun he => he ▸ rfl⟩ rfl rfl
    by_cases hy : (high i : ℝ) ≤ 1 / 2
    · rw [transAt_apply_of_le i _ _ hy, transAt_apply_of_le (highIndex N (q + 2) i) _ _ hy]
      exact (congrArg₂ (fun a b => simplexLoop hτ a b) (funext (hlow _)) (funext (hhigh _))).symm
    · rw [transAt_apply_of_not_le i _ _ hy,
        transAt_apply_of_not_le (highIndex N (q + 2) i) _ _ hy]
      exact (congrArg₂ (fun a b => simplexLoop hτ' a b) (funext (hlow _)) (funext (hhigh _))).symm
  have hmk := mk_add_mk (E := SequentialSpectrum.toOther.obj E) (k := (N : ℤ)) (n := q + 2)
    (m := N + q + 1) (by push_cast; ring) (adjointLoop hτ) (adjointLoop hτ')
  refine Eq.trans ?_ hmk.symm
  refine Quot.sound (Step.homotopic _ ?_)
  rw [e]
  exact Quotient.exact (HomotopyGroup.transAt_indep (i := highIndex N (q + 2) i) 0 _ _)

/-- The class of the constant simplex vanishes. -/
theorem familyClass_const : familyClass (E := E) (r := r) (N := N)
    (τ := ContinuousMap.const _ GenLoop.const) (fun _ _ => rfl) = 0 :=
  (congrArg (fun l => StableHomotopyGroup.mk (⟨r, N + r, by push_cast; ring, l⟩ :
    (SequentialSpectrum.toOther.obj E).Representative (N : ℤ)))
      (GenLoop.ext (adjointLoop (τ := ContinuousMap.const _ GenLoop.const) fun _ _ => rfl)
        GenLoop.const fun _ => rfl)).trans (mk_const_eq _ _)

/-- A vanishing class gives a null homotopy at a later stage. -/
theorem exists_homotopic_const_of_familyClass_eq_zero {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) (h : familyClass hτ = 0) :
    ∃ j, GenLoop.Homotopic (adjointLoop (frontier_stageUp hτ j)) GenLoop.const := by
  obtain ⟨j, hj⟩ := (congrArg isNullClass h).mpr ⟨0, GenLoop.Homotopic.refl _⟩
  rw [suspendIter_adjointLoop hτ j] at hj
  exact ⟨j, hj⟩

end StableMappingClass
