import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull

/-!
# Equivalences carry generators between the insides

The components without marks outside of an equivalence of a replacement and of one back are
inverse up to null maps, so the complexes of the two tangles inside are isomorphic up to a shift
of parity. So a generator from the first tangle to itself gives one from the first to the second.

## Main results

* `Marking.nonempty_iso_of_stateInverse`;
* `InnerTangle.hasGenerator_of_isHomotopyEquivalence`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

variable {b n : ℕ} {p : ZMod 2}

/-- A map with an inverse on either side, read through an involution, is an isomorphism. -/
private lemma isIso_of_involution {C : Type*} [Category C] (F : C ⥤ C) [F.Faithful] {A B : C}
    (u : A ⟶ F.obj B) (v : B ⟶ F.obj A) (rA : F.obj (F.obj A) ≅ A) (rB : F.obj (F.obj B) ≅ B)
    (e₁ : u ≫ F.map v ≫ rA.hom = 𝟙 A) (e₂ : v ≫ F.map u ≫ rB.hom = 𝟙 B) : IsIso u := by
  have : IsSplitMono u := IsSplitMono.mk' ⟨_, e₁⟩
  have : Epi (F.map u) := by
    have : Epi (F.map u ≫ rB.hom) := epi_of_epi_fac e₂
    rw [show F.map u = (F.map u ≫ rB.hom) ≫ rB.inv by simp]
    exact epi_comp _ _
  have : Epi u := F.epi_of_epi_map this
  exact isIso_of_epi_of_isSplitMono u

namespace Marking

/-- Maps inverse to each other up to null maps give an isomorphism up to a shift of parity. -/
theorem nonempty_iso_of_stateInverse {E E' : VirtualTangleDiagram b} {μ : Marking E}
    {μ' : Marking E'} [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] {ε : Fin b → Bool}
    (hε : E.isInward = ε) (hε' : E'.isInward = ε)
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    {h : μ'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain}
    (hg : μ.IsStateMorphism μ' n p 0 g) (hh : μ'.IsStateMorphism μ n p 0 h)
    (h₁ : μ.IsStateNull μ n 0 0 (h ∘ₗ g - LinearMap.id))
    (h₂ : μ'.IsStateNull μ' n 0 0 (g ∘ₗ h - LinearMap.id)) :
    Nonempty (μ.tangleComplex n hε ≅
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p 0).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε')) := by
  let w := boundaryPotential n ε
  let F := (MatrixFactorization.shiftFunctor n w p (-0)).mapHomotopyCategory (ComplexShape.up ℤ)
  let Q := HomotopyCategory.quotient (HMF n w) (ComplexShape.up ℤ)
  let R : ∀ K, F.obj (F.obj (Q.obj K)) ≅ Q.obj K := fun K =>
    Q.mapIso ((shiftComplexSelf n w p).app K)
  have hid : ∀ {C C' : VirtualTangleDiagram b} {ν : Marking C} {ν' : Marking C'}
      [IsEmpty ν.MarklessCircle] [IsEmpty ν'.MarklessCircle] (hC : C.isInward = ε)
      (hC' : C'.isInward = ε) {x : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
      {y : ν'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν.StateChain}
      (hx : ν.IsStateMorphism ν' n p 0 x) (hy : ν'.IsStateMorphism ν n p 0 y),
      ν.IsStateNull ν n 0 0 (y ∘ₗ x - LinearMap.id) →
      stateHom hC hC' hx ≫ F.map (stateHom hC' hC hy) ≫ (R (ν.cubeComplex n hC)).hom = 𝟙 _ := by
    intro C C' ν ν' _ _ hC hC' x y hx hy hnull
    have hyx : ν.IsStateMorphism ν n 0 0 (y ∘ₗ x) := by
      have := hy.comp hx
      rwa [CharTwo.add_self_eq_zero p, add_zero] at this
    have hd : ν.IsStateMorphism ν n 0 0 (y ∘ₗ x - LinearMap.id) := by
      rw [show y ∘ₗ x - LinearMap.id = y ∘ₗ x + (-1 : ℚ) • LinearMap.id from
        LinearMap.ext fun v => (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℚ v).symm)]
      exact hyx.add ((ν.isStateMorphism_id n).smul (-1))
    have heq : stateHom hC hC hyx = stateHom hC hC (ν.isStateMorphism_id n) := by
      rw [stateHom_congr hC hC hyx ((ν.isStateMorphism_id n).add hd)
          (LinearMap.ext fun v => (add_sub_cancel v (y (x v))).symm),
        stateHom_add hC hC (ν.isStateMorphism_id n) hd, stateHom_eq_zero hC hC hd hnull, add_zero]
    let u := (NatIso.mapHomologicalComplex (MatrixFactorization.shiftFunctorZero n w)
      (ComplexShape.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso _ _).hom.app (ν.cubeComplex n hC)
    have hcomp : stateHom hC hC' hx ≫ F.map (stateHom hC' hC hy) ≫
        (R (ν.cubeComplex n hC)).hom = stateHom hC hC hyx ≫ Q.map u :=
      ((congrArg Q.map (stateComplexHom_comp hC hC' hx hy hyx).symm).trans
        ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _)))).symm.trans (Q.map_comp _ _)
    rw [hcomp, heq]
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (stateComplexHom_id hC)).trans (Q.map_id _))
  let u : μ.tangleComplex n hε ⟶ F.obj (μ'.tangleComplex n hε') := stateHom hε hε' hg
  have : IsIso u := isIso_of_involution F u (stateHom hε' hε hh) (R (μ.cubeComplex n hε))
    (R (μ'.cubeComplex n hε')) (hid hε hε' hg hh h₁) (hid hε' hε hh hg h₂)
  exact ⟨asIso u⟩

end Marking

namespace InnerTangle

open MvPolynomial

variable {D D' : LinkDiagram} {T T' : VirtualTangleDiagram b} {L : DiagramMatching D D'}
  {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')

/-- The component without marks outside of a map there and back is the composite of these
components. -/
lemma coefficient_zero_comp {p' h h' : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} (hf : L.IsOutsideLinear p h f)
    (hg : L.symm.IsOutsideLinear p' h' g) (w : ν.StateChain) :
    I.source.coefficient 0 (g (f (I.source.extend w))) =
      I.symm.component hg 0 (I.component hf 0 w) := by
  classical
  rw [I.component_apply]
  refine I.target.induction_supported
    (P := fun v => I.source.coefficient 0 (g v) =
      I.symm.component hg 0 (I.target.coefficient 0 v)) ?_ ?_ ?_
    (I.isSupported_apply hf (I.source.isSupported_extend w))
  · simp
  · intro v v' hv hv'
    simp only [map_add, hv, hv']
  intro c z
  rw [show g (I.target.outerMonomial c • I.target.extend z) =
      I.source.outerMonomial (c.mapDomain I.symm.markImage) • g (I.target.extend z) from
      I.symm.apply_outerMonomial_smul hg c (I.target.extend z),
    I.target.coefficient_outerMonomial_smul_extend]
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    erw [Finsupp.mapDomain_zero, TangleEmbedding.outerMonomial_zero, one_smul]
    rfl
  · rw [if_neg hc, map_zero]
    refine I.source.coefficient_zero_outerMonomial_smul (fun he => hc ?_)
      (I.symm.isSupported_apply hg (I.target.isSupported_extend z))
    have t := congrArg Finsupp.degree he
    erw [Finsupp.degree_mapDomain, map_zero] at t
    exact (Finsupp.degree_eq_zero_iff c).1 t

include I in
/-- A map inverse up to null maps gives the component of an equivalence an inverse up to null
maps. -/
theorem exists_stateInverse_component {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {f' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}
    (hf : L.IsChainMap n p 0 f) (hf' : L.symm.IsChainMap n p 0 f')
    (h₁ : L.source.IsNullHomotopic n 0 0 (f' ∘ₗ f - LinearMap.id))
    (h₂ : L.symm.source.IsNullHomotopic n 0 0 (f ∘ₗ f' - LinearMap.id)) :
    ∃ h, ν'.IsStateMorphism ν n p 0 h ∧
      ν.IsStateNull ν n 0 0 (h ∘ₗ I.component hf.1 0 - LinearMap.id) ∧
      ν'.IsStateNull ν' n 0 0 (I.component hf.1 0 ∘ₗ h - LinearMap.id) := by
  have key : ∀ {E E' : LinkDiagram} {C C' : VirtualTangleDiagram b} {M : DiagramMatching E E'}
      {μ : Marking C} {μ' : Marking C'} (J : InnerTangle M μ μ')
      {x : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} {y : M.marking'.Chain →ₗ[ℚ] M.marking.Chain}
      (hx : M.IsOutsideLinear p 0 x) (hy : M.symm.IsOutsideLinear p 0 y),
      M.source.IsNullHomotopic n 0 0 (y ∘ₗ x - LinearMap.id) →
        μ.IsStateNull μ n 0 0 (J.symm.component hy 0 ∘ₗ J.component hx 0 - LinearMap.id) := by
    intro E E' C C' M μ μ' J x y hx hy hn
    have hl : M.source.IsOutsideLinear 0 0 (y ∘ₗ x - LinearMap.id) := by
      have t := hy.comp (L := M) (L' := M.symm) rfl hx
      rw [CharTwo.add_self_eq_zero p, add_zero] at t
      have t' : M.source.IsOutsideLinear 0 0 (y ∘ₗ x) := t
      have e : y ∘ₗ x - LinearMap.id =
          y ∘ₗ x + (-1 : ℚ) • (LinearMap.id : M.marking.Chain →ₗ[ℚ] M.marking.Chain) :=
        LinearMap.ext fun v : M.marking.Chain => by
          show y (x v) - v = y (x v) + (-1 : ℚ) • v
          rw [neg_one_smul ℚ v, sub_eq_add_neg]
      exact e ▸ t'.add (DiagramMatching.isOutsideLinear_source_id.smul (-1))
    have e : J.self.component hl 0 =
        J.symm.component hy 0 ∘ₗ J.component hx 0 - LinearMap.id := LinearMap.ext fun w => by
      refine (J.self.component_apply hl 0 w).trans ?_
      show J.source.coefficient 0 (y (x (J.source.extend w)) - J.source.extend w) = _
      rw [map_sub, J.coefficient_zero_comp hx hy, J.source.coefficient_zero_extend]
      rfl
    have t := J.self.isStateNull_component hn hl 0
    rw [e] at t
    simpa using t
  refine ⟨I.symm.component hf'.1 0, ?_, key I hf.1 hf'.1 h₁, key I.symm hf'.1 hf.1 h₂⟩
  simpa using I.symm.isStateMorphism_component hf' 0

include I in
/-- An equivalence of a replacement gives maps of the insides inverse up to null maps. -/
theorem exists_stateInverse_of_isHomotopyEquivalence {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsHomotopyEquivalence n p f) :
    ∃ g h, ν.IsStateMorphism ν' n p 0 g ∧ ν'.IsStateMorphism ν n p 0 h ∧
      ν.IsStateNull ν n 0 0 (h ∘ₗ g - LinearMap.id) ∧
      ν'.IsStateNull ν' n 0 0 (g ∘ₗ h - LinearMap.id) := by
  obtain ⟨hf, f', hf', h₁, h₂⟩ := hf
  obtain ⟨h, hh, n₁, n₂⟩ := I.exists_stateInverse_component hf hf' h₁ h₂
  exact ⟨I.component hf.1 0, h, by simpa using I.isStateMorphism_component hf 0, hh, n₁, n₂⟩

include I in
/-- An equivalence of the parity of the crossings inside carries a generator from the first tangle
inside to itself to one from the first to the second. -/
theorem hasGenerator_of_isHomotopyEquivalence [IsEmpty ν.MarklessCircle]
    [IsEmpty ν'.MarklessCircle] (hn : 0 < n)
    (hin : T'.isInward = T.isInward) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsHomotopyEquivalence n (T.numCrossings + T'.numCrossings : ZMod 2) f) {χ : ℤ}
    (hG : HasGenerator n T T χ) : HasGenerator n T T' χ := by
  obtain ⟨g, h, hg, hh, h₁, h₂⟩ := I.exists_stateInverse_of_isHomotopyEquivalence hf
  refine hG.of_isShiftedComplex (.of_moveEquiv hn (.refl T)) fun ε hε => ⟨hin.trans hε, ?_⟩
  obtain ⟨i⟩ := Marking.nonempty_iso_of_stateInverse hε (hin.trans hε) hg hh h₁ h₂
  obtain ⟨_, H⟩ := IsShiftedComplex.of_moveEquiv hn (.refl T) ε hε
  obtain ⟨_, H'⟩ := IsShiftedComplex.of_moveEquiv hn (.refl T') ε (hin.trans hε)
  intro μ μ'
  obtain ⟨a⟩ := H μ ν
  obtain ⟨a'⟩ := H' ν' μ'
  let S := fun k : ZMod 2 =>
    (shiftFunctor n (boundaryPotential n ε) k 0).mapHomotopyCategory (ComplexShape.up ℤ)
  have hk : ((T'.numCrossings + T'.numCrossings : ZMod 2) + (T.numCrossings + T'.numCrossings)) +
      (T.numCrossings + T.numCrossings) = T.numCrossings + T'.numCrossings := by
    rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, add_zero]
  exact ⟨a ≪≫ (S _).mapIso (i ≪≫ (S _).mapIso a' ≪≫ (shiftComplexesComp n _ _ _ _ 0 0).app _) ≪≫
    (shiftComplexesComp n _ _ _ _ (0 + 0) 0).app _ ≪≫
      shiftComplexesCongr n _ _ hk (by simp) _⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
