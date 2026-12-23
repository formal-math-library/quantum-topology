import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull
import Mathlib.Tactic.Module

/-!
# Isomorphisms of the complexes of marked tangle diagrams as linear maps

An isomorphism of `C(D)` with the shift `⟨p⟩` of `C(D')` in the homotopy category is given by maps
of the chains both ways whose composites differ from the identities by null-homotopic maps.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- Shifting a parity twice changes nothing. -/
lemma shift_self_self (M : MatrixFactorization n w) (p : ZMod 2) :
    (M.shift p (-0)).shift p (-0) = M := by
  rw [shift_shift_add, CharTwo.add_self_eq_zero, neg_zero, add_zero, shift_zero]

variable (n w) in
/-- The shift of a parity is an involution. -/
def shiftFunctorSelf (p : ZMod 2) :
    shiftFunctor n w p (-0) ⋙ shiftFunctor n w p (-0) ≅ 𝟭 (HMF n w) :=
  NatIso.ofComponents (fun X => HMF.isoOfEq (shift_self_self X.toFactorization p))
    fun {X Y} f => by
      obtain ⟨⟨M⟩, hM⟩ := X
      obtain ⟨⟨N⟩, hN⟩ := Y
      obtain ⟨f⟩ := f
      obtain ⟨g, rfl⟩ := Quot.exists_rep f
      exact HMF.homMk_comp_isoOfEq _ _ _ _ (shift_self_self M p) (shift_self_self N p) _ _ HEq.rfl

variable (n w) in
/-- The shift of a parity is an involution of the complexes over `hmf_w`. -/
def shiftComplexSelf (p : ZMod 2) :
    (shiftFunctor n w p (-0)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      (shiftFunctor n w p (-0)).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      𝟭 (CochainComplex (HMF n w) ℤ) :=
  Functor.mapHomologicalComplexCompIso (shiftFunctorSelf n w p) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

lemma shiftComplexSelf_app_f (p : ZMod 2) (K : CochainComplex (HMF n w) ℤ) (i : ℤ) :
    ((shiftComplexSelf n w p).hom.app K).f i =
      (HMF.isoOfEq (shift_self_self (K.X i).toFactorization p)).hom := by
  simp [shiftComplexSelf, shiftFunctorSelf]
  exact Category.comp_id _

/-- The involution commutes with the shift. -/
lemma map_shiftComplexSelf (p : ZMod 2) (K : CochainComplex (HMF n w) ℤ) :
    ((shiftFunctor n w p (-0)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((shiftComplexSelf n w p).hom.app K) =
      (shiftComplexSelf n w p).hom.app
        (((shiftFunctor n w p (-0)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  refine HomologicalComplex.Hom.ext (funext fun i => ?_)
  rw [Functor.mapHomologicalComplex_map_f, shiftComplexSelf_app_f, shiftComplexSelf_app_f]
  simp only [HMF.isoOfEq, eqToIso.hom, eqToHom_map]
  rfl

end MatrixFactorization

namespace Marking

variable {b : ℕ} {D D' D'' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'}
  {μ'' : Marking D''} {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}
  {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}

/-- Maps of complexes up to homotopy compose. -/
lemma IsStateMorphism.comp [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle]
    {h : μ'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ''.StateChain}
    (hh : μ'.IsStateMorphism μ'' n p' q' h) (hg : μ.IsStateMorphism μ' n p q g) :
    μ.IsStateMorphism μ'' n (p + p') (q + q') (h ∘ₗ g) := by
  obtain ⟨g₁, g₂, K, k₁, k₂⟩ := hg
  obtain ⟨h₁, h₂, K', k₁', k₂'⟩ := hh
  have hs : ((-1 : ℤ) ^ (p + p').val) = (-1 : ℤ) ^ p'.val * (-1) ^ p.val := by
    have key : ∀ p p' : ZMod 2, ((p + p').val : ℕ) % 2 = (p'.val + p.val) % 2 := by decide
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, key p p', ← neg_one_pow_eq_pow_mod_two]
  refine ⟨h₁.comp g₁ rfl (add_zero 0) rfl, LinearMap.ext fun v => ?_,
    (-1 : ℤ) ^ p'.val • h ∘ₗ K + K' ∘ₗ g,
    ((h₁.comp k₁ (by ring) (add_zero 1) (by ring)).zsmul _).add
      (k₁'.comp g₁ (by ring) (zero_add 1) (by ring)), LinearMap.ext fun v => ?_⟩
  · have e₁ := LinearMap.congr_fun g₂ v
    have e₂ := LinearMap.congr_fun h₂ (g v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e₁ e₂ ⊢
    rw [e₂, e₁, map_zsmul, smul_smul, hs]
  · have e₁ := LinearMap.congr_fun k₂ v
    have e₂ := LinearMap.congr_fun k₂' (g v)
    have e₃ := LinearMap.congr_fun g₂ v
    have e₄ := LinearMap.congr_fun h₂ (K v)
    have e₅ := congrArg h e₁
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, map_sub, map_add, map_zsmul] at e₁ e₂ e₃ e₄ e₅ ⊢
    rw [e₃, map_zsmul] at e₂
    rw [← sub_add_sub_cancel _ (h (μ'.stateEdgeSum n (g v))) _, e₂, e₅, e₄, hs]
    rcases neg_one_pow_eq_or ℤ p.val with u | u <;>
      rcases neg_one_pow_eq_or ℤ p'.val with u' | u' <;> rw [u, u'] <;> module

variable {ε : Fin b → Bool} (hε : D.isInward = ε) (hε' : D'.isInward = ε)
  [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle]

/-- The identity as a morphism to the shift by zero. -/
lemma stateComplexHom_id :
    stateComplexHom hε hε (μ.isStateMorphism_id n) ≫
        (NatIso.mapHomologicalComplex (shiftFunctorZero n (boundaryPotential n ε)) _ ≪≫
          Functor.mapHomologicalComplexIdIso _ _).hom.app (μ.cubeComplex n hε) =
      𝟙 (μ.cubeComplex n hε) := by
  refine HomologicalComplex.Hom.ext (funext fun i => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  refine Eq.trans ?_ ((HMF.homMk_comp_isoOfEq
    (M := μ.chains n hε i) (N := (μ.chains n hε i).shift 0 (-0))
    (μ.chains_hasFiniteCohomology n hε i) (μ.chains_hasFiniteCohomology n hε i)
    (hasFiniteCohomology_shift (μ.chains_hasFiniteCohomology n hε i) 0 (-0))
    (μ.chains_hasFiniteCohomology n hε i) rfl (MatrixFactorization.shift_zero _)
    (componentHom hε hε (μ.isStateMorphism_id n).1 (μ.isStateMorphism_id n).2.1 i i (add_zero i))
    (𝟙 _) (heq_of_eq (LinearMap.ext fun v => μ.takeLevel_putLevel n hε i v))).trans ?_)
  · simp [MatrixFactorization.shiftFunctorZero]
    exact congrArg _ (Category.comp_id _)
  · simp [HMF.isoOfEq]
    rfl

/-- A composite as a morphism to the shift by zero. -/
lemma stateComplexHom_comp (hg : μ.IsStateMorphism μ' n p 0 g)
    {h : μ'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain}
    (hh : μ'.IsStateMorphism μ n p 0 h) (hgh : μ.IsStateMorphism μ n 0 0 (h ∘ₗ g)) :
    stateComplexHom hε hε' hg ≫
        ((shiftFunctor n (boundaryPotential n ε) p (-0)).mapHomologicalComplex _).map
          (stateComplexHom hε' hε hh) ≫
          (shiftComplexSelf n (boundaryPotential n ε) p).hom.app (μ.cubeComplex n hε) =
      stateComplexHom hε hε hgh ≫
        (NatIso.mapHomologicalComplex (shiftFunctorZero n (boundaryPotential n ε)) _ ≪≫
          Functor.mapHomologicalComplexIdIso _ _).hom.app (μ.cubeComplex n hε) := by
  refine HomologicalComplex.Hom.ext (funext fun i => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, shiftComplexSelf_app_f]
  let x := componentHom hε hε' hg.1 hg.2.1 i i (add_zero i)
  let z := componentHom hε' hε hh.1 hh.2.1 i i (add_zero i)
  let y : μ.chains n hε i ⟶ μ.chains n hε i :=
    ⟨μ.levelComponent μ n hε hε (h ∘ₗ g) i i,
      hgh.1.isHomogeneousMap_levelComponent μ μ n hε hε i i (add_zero i), by
      refine (differential_comp_levelComponent hε hε hgh.2.1 i i).trans ?_
      rw [ZMod.val_zero, pow_zero, one_smul]⟩
  let z' : shiftedTerm μ' n hε' p 0 i ⟶ ((μ.chains n hε i).shift p (-0)).shift p (-0) :=
    ⟨z.1, MatrixFactorization.isHomogeneousMap_shift z.2.1 p (-0),
      MatrixFactorization.shift_comp z.2.2 p (-0)⟩
  have hxz : (x ≫ z').1 = μ.levelComponent μ n hε hε (h ∘ₗ g) i i := LinearMap.ext fun v => by
    show μ.takeLevel n hε i (h (μ'.putLevel n hε' i (μ'.takeLevel n hε' i _))) = _
    rw [μ'.putLevel_takeLevel n hε' fun s hs => ?_]
    · rfl
    rw [← hg.1.assemble_levelComponent μ μ' n hε hε']
    show μ.levelComponent μ' n hε hε' g (height D' s - 0) _
      (μ.takeLevel n hε (height D' s - 0) (μ.putLevel n hε i _)) _ = _
    rw [show μ.takeLevel n hε (height D' s - 0) (μ.putLevel n hε i _) = 0 from funext fun u =>
      μ.putLevel_apply_eq_zero n hε i _ fun h0 => hs (by
        have := u.1.2
        omega), map_zero]
    rfl
  have hM := μ.chains_hasFiniteCohomology n hε i
  have hS := hasFiniteCohomology_shift hM p (-0)
  refine Eq.trans ?_ ((HMF.homMk_comp_isoOfEq hM hM (hasFiniteCohomology_shift hS p (-0)) hM rfl
    (shift_self_self _ p) (x ≫ z') y (heq_of_eq hxz)).trans
      ((HMF.homMk_comp_isoOfEq hM hM (hasFiniteCohomology_shift hM 0 (-0)) hM rfl
        (MatrixFactorization.shift_zero _)
        (componentHom hε hε hgh.1 hgh.2.1 i i (add_zero i)) y HEq.rfl).symm.trans ?_))
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ObjectProperty.hom_ext _ ?_))
    exact ((CategoryTheory.Quotient.functor _).map_comp x z').symm
  · simp [MatrixFactorization.shiftFunctorZero]
    exact (congrArg _ (Category.comp_id _)).symm

/-- Maps with the same morphism differ by a null-homotopic map. -/
lemma isStateNull_sub_of_stateHom_eq {g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (hg' : μ.IsStateMorphism μ' n p q g')
    (e : stateHom hε hε' hg = stateHom hε hε' hg') : μ.IsStateNull μ' n p q (g - g') := by
  have hneg := hg'.smul (-1)
  have h0 : g' + (-1 : ℚ) • g' = 0 := by module
  have hnull : μ.IsStateNull μ' n p q (g' + (-1 : ℚ) • g') := by
    rw [h0]
    have hz : ∀ {p k l}, μ.IsStateMap μ' n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
    exact ⟨0, 0, hz, by simp, hz, LinearMap.ext fun v => by simp⟩
  have key : stateHom hε hε' hg' + stateHom hε hε' hneg = 0 :=
    (stateHom_add hε hε' hg' hneg).symm.trans (stateHom_eq_zero hε hε' (hg'.add hneg) hnull)
  have := isStateNull_of_stateHom_eq_zero hε hε' (hg.add hneg)
    (by rw [stateHom_add hε hε' hg hneg, e, key])
  rwa [show g + (-1 : ℚ) • g' = g - g' by module] at this

/-- An isomorphism up to a shift of parity is a pair of maps of the chains, inverse to each other up
to null-homotopic maps. -/
theorem exists_stateInverse (i : μ.tangleComplex n hε ≅
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p 0).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε')) :
    ∃ g h, μ.IsStateMorphism μ' n p 0 g ∧ μ'.IsStateMorphism μ n p 0 h ∧
      μ.IsStateNull μ n 0 0 (h ∘ₗ g - LinearMap.id) ∧
      μ'.IsStateNull μ' n 0 0 (g ∘ₗ h - LinearMap.id) := by
  let w := boundaryPotential n ε
  let F := (MatrixFactorization.shiftFunctor n w p (-0)).mapHomotopyCategory (ComplexShape.up ℤ)
  let Q := HomotopyCategory.quotient (HMF n w) (ComplexShape.up ℤ)
  let R : ∀ K, F.obj (F.obj (Q.obj K)) ≅ Q.obj K := fun K =>
    Q.mapIso ((shiftComplexSelf n w p).app K)
  let A := μ.cubeComplex n hε
  let B := μ'.cubeComplex n hε'
  let FB := ((MatrixFactorization.shiftFunctor n w p (-0)).mapHomologicalComplex _).obj B
  let u : Q.obj A ⟶ F.obj (Q.obj B) := i.hom
  let u' : F.obj (Q.obj B) ⟶ Q.obj A := i.inv
  have hu : u ≫ u' = 𝟙 _ := i.hom_inv_id
  have hu' : u' ≫ u = 𝟙 _ := i.inv_hom_id
  obtain ⟨g, hg, eg⟩ := exists_stateHom_eq hε hε' (p := p) (q := 0) u
  obtain ⟨h, hh, eh⟩ := exists_stateHom_eq hε' hε (p := p) (q := 0) ((R B).inv ≫ F.map u')
  have hnull : ∀ {E E' : VirtualTangleDiagram b} {ν : Marking E} {ν' : Marking E'}
      [IsEmpty ν.MarklessCircle] [IsEmpty ν'.MarklessCircle] (hE : E.isInward = ε)
      (hE' : E'.isInward = ε) {x : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
      {y : ν'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν.StateChain}
      (hx : ν.IsStateMorphism ν' n p 0 x) (hy : ν'.IsStateMorphism ν n p 0 y),
      stateHom hE hE' hx ≫ F.map (stateHom hE' hE hy) ≫ (R (ν.cubeComplex n hE)).hom = 𝟙 _ →
      ν.IsStateNull ν n 0 0 (y ∘ₗ x - LinearMap.id) := by
    intro E E' ν ν' _ _ hE hE' x y hx hy e
    have hyx : ν.IsStateMorphism ν n 0 0 (y ∘ₗ x) := by
      have := hy.comp hx
      rwa [CharTwo.add_self_eq_zero p, add_zero] at this
    refine isStateNull_sub_of_stateHom_eq hE hE hyx (ν.isStateMorphism_id n)
      ((cancel_mono (Q.mapIso ((NatIso.mapHomologicalComplex
        (MatrixFactorization.shiftFunctorZero n w) _ ≪≫
          Functor.mapHomologicalComplexIdIso _ _).app (ν.cubeComplex n hE))).hom).1 ?_)
    refine Eq.trans ?_ (e.trans ?_)
    · exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
        (stateComplexHom_comp hE hE' hx hy hyx).symm).trans
          ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))))
    · exact ((congrArg Q.map (stateComplexHom_id hE)).trans (Q.map_id _)).symm.trans
        (Q.map_comp _ _)
  refine ⟨g, h, hg, hh, hnull hε hε' hg hh ?_, hnull hε' hε hh hg ?_⟩
  · obtain ⟨x, hx⟩ := Q.map_surjective (X := FB) (Y := A) u'
    have nat : F.map (F.map u') ≫ (R A).hom = (R FB).hom ≫ u' := by
      rw [← hx]
      exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
        ((shiftComplexSelf n w p).hom.naturality x)).trans (Q.map_comp _ _))
    have coh : F.map (R B).hom = (R FB).hom :=
      congrArg Q.map (map_shiftComplexSelf p B)
    rw [eg, eh]
    refine (congrArg (fun t => u ≫ t ≫ (R A).hom) (F.map_comp (R B).inv (F.map u'))).trans ?_
    refine (congrArg (u ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (F.map (R B).inv ≫ ·) nat))).trans ?_
    refine (congrArg (u ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u')
      ((congrArg (F.map (R B).inv ≫ ·) coh.symm).trans ((F.map_comp _ _).symm.trans
        ((congrArg F.map (R B).inv_hom_id).trans (F.map_id _))))))).trans ?_
    exact (congrArg (u ≫ ·) (Category.id_comp u')).trans hu
  · rw [eh, eg]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((R B).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (R B).hom) ((F.map_comp u' u).symm.trans
        ((congrArg F.map hu').trans (F.map_id _)))))).trans ?_
    exact (congrArg ((R B).inv ≫ ·) (Category.id_comp _)).trans (R B).inv_hom_id

end Marking

end Canon.LinkHomology.KhovanovRozansky

end
