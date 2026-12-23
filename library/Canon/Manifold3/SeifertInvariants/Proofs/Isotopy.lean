/-
Uniqueness of Seifert fibrations up to isotopy.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.KeptOrThree
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.CrossedReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwo
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.KeptStep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.NoReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.NoZeroBesideReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThreeTwist
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.TwistFrame
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.TwistReading
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Uniqueness
import Canon.Manifold3.SeifertInvariants.Statements

/-!
# Uniqueness of Seifert fibrations up to isotopy

## Main results

* `Manifold3.seifertFibrations_isotopic_proved`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- **A closed orientable manifold off the list has one Seifert fibration up to isotopy.**

Route: the source gives no proof and quotes the classical classification.  Here the excluded
manifolds are recognised from their symbols (`Manifold3.SeifertFibration.not_isIsotopyExcluded`)
and the cases are split by the symbol (`Manifold3.SeifertFibration.isotopicTo_of_cases`).  The
large case is Waldhausen's, by vertical annuli and tori
(`Manifold3.SeifertFibration.isotopicTo_of_not_isSmallBase`).  The small case, the sphere with
three cone points, departs from the geometric arguments of the literature: on a sweep-out a
fibre goes by an isotopy onto one of equal multiplicity
(`Manifold3.SeifertIsotopy.exists_isotopic_core_of_sweep`,
`Manifold3.SeifertIsotopy.isotopicTo_of_isotopic_core`) by a descent on the crossings of discs of
a genus-two level (`Manifold3.SeifertIsotopy.LevelBlocks.exists_step`), whose case of multiplicity
two is `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_indexTwo`. -/
theorem seifertFibrations_isotopic_proved {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M)
    (_ : Nonempty (SeifertFibration M))
    (hsphere : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hlens : ∀ (p : ℕ) (q : ℤ), 2 ≤ p → IsCoprime (p : ℤ) q → IsEmpty (M ≃ₜ LensSpace p q))
    (hproduct : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
    (hprojSum : ∀ (A : Type) [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
      [IsManifold (𝓡 3) ∞ A] (A' : Type) [TopologicalSpace A']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A'] [IsManifold (𝓡 3) ∞ A'] (P : Type)
      [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      [T2Space A] [T2Space A'] [T2Space P]
      (oA : Manifold.Orientation (𝓡 3) A) (oA' : Manifold.Orientation (𝓡 3) A')
      (oP : Manifold.Orientation (𝓡 3) P),
      IsRealProjectiveSpace (𝓡 3) A → IsRealProjectiveSpace (𝓡 3) A' →
        IsConnectedSum oA oA' oP → IsEmpty (M ≃ₜ P))
    (hprism : ¬∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n)
    (htorus : IsEmpty (M ≃ₜ Circle × Circle × Circle))
    (hhalfTurn : ¬IsHalfTurnManifold M)
    (hhw : ¬IsHantzscheWendt M) :
    ∀ S S' : SeifertFibration M, ∃ h : (⊤ : Subgroup (M ≃ₜ M)),
      h ∈ Homeomorph.isotopicToOne ⊤ ∧
        ∀ x y, S.fibres x y ↔ S'.fibres ((h : M ≃ₜ M) x) ((h : M ≃ₜ M) y) := by
  refine fun S S' => SeifertIsotopy.isotopicTo_of_descentStep (fun N => ?_) hor hsphere hlens
    hproduct hprojSum hprism htorus hhalfTurn hhw S S'
  intro _ _ _ _ _ _ oN α β a b B hβ I ε hβ2 hβ3 hres hX hI hB hsmall hex hs hε hg L A A' E E' γ X
    D F hp hr hframe hleast hne hdiv
  refine X.exists_step hp.1 hr hframe hleast hne hdiv ?_
  intro X₁ hX₁ hc D₁ F₁ Φ h₁ hΦ heq hleast₁ htri γ' a b a' b' c c' hγ hper hrange hinj hab hab' haD
    hbD haD' hbD' hoff hoff' hdisj hret hret' hcl hcl' hv hv' γ'' u v u' v' i i' W W' hK hi hi' hW
    hW' hzd hm hm' hthin htwo hlev hfE htE hess hminY
  rw [← heq]
  refine X₁.exists_step_indexTwo hX₁ hp.1 h₁ Φ hleast₁ htri hfE htE hess hγ hper hrange hinj hab
    hab' haD hbD haD' hbD' hoff hoff' hret hret' hcl hcl' hv hv' ?_ htwo hlev ?_
    (T₃ := fun q r e n => SeifertIsotopy.IsThreePattern X₁.α (X₁.β 0) q r e n) ?_ ?_
  · rcases hthin with h | h | h | h
    exacts [⟨i, hi, .inl h⟩, ⟨i, hi, .inr h⟩, ⟨i', hi', .inl h⟩, ⟨i', hi', .inr h⟩]
  · intro q r hq hr hqr hβq hβr hβ0 e γ a b a' b' c c' he hw hw' hcl hcl' hv hv' hq' hlev'
    choose! Wp G R hM using fun i (hi : i ≠ (0 : Fin 3)) => Φ.exists_isPartMap hi
    have hfin : (range γ ∩ Subtype.val ⁻¹' F₁).Finite := by
      refine Finite.of_finite_image (hfE.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨x, ⟨⟨t, rfl⟩, hxF⟩, rfl⟩
      exact ⟨⟨hxF, (hw.range_eq.le (mem_range_self t)).1⟩, (γ t).2⟩
    exact X₁.re_ne_of_passage hX₁ hp.1 h₁ Φ hleast₁ hfE hq hr hqr hM hβq hβr hβ0 hw hv
      (fun k u w z hk hz hu hv₀ hre x y n hpc hn => X₁.winding_ne_zero_beside_return _ hX₁ hc
        hp.1.1 h₁ hleast₁
        (fun Y D₂ F₂ hY hY₁ hY₂ hcard => hminY Y D₂ F₂ hY hY₁ hY₂ (hcard.trans heq))
        Φ hq hqr hβq he hfin hw hw' hcl hcl' hq' hlev' hk hz hu hv₀ hre
        (fun G hG _ hΨ hval k hk => X₁.exists_twistReading h₁ Φ hΦ hq hr hqr hβq (by linarith) G hG
          hΨ hval hk) (hM q hq) hpc hn)
      (fun _ horbit k u w z hk hz hu hv₀ hre hqne => X₁.false_of_return_crossed Φ hfE hq hr hqr hM
        hβq hβr hβ0 he hw hw' hcl hcl' hv hv' hq' hlev' horbit hk hz hu hv₀ hre hqne)
  · intro q r hq hr hqr hβq hβr e he γ a a₁ b₁ b c k s hw hs S T N hS hT hN hy below n hn hk
    exact X₁.exists_step_of_floors hX₁ hp.1.1 h₁ Φ hΦ hleast₁ hw hs hS hT hN hy hq hr hqr he
      (X₁.exists_twistFrame h₁ Φ hΦ hq hβq (by linarith)) (X₁.hasThreeTwist Φ hΦ hq hr hqr hβq)
      below hn hk
  · intro γ γ' hT₀ hT' hE hfin hfin' q r hq hr hqr W G R hM hβq hcq hβr hcr e k k' α₀ P he hP hcop
      hP₀ hα₀ hk hk' hlev a a₁ b₁ b c s hw horbit a' a₁' b₁' b' c' s' hw' horbit'
    subst hP₀ hα₀
    exact SeifertIsotopy.LevelFrame.exists_keptFloors_or_three hT₀ hT' hE hfin hfin' hq hr hqr hM
      hβq hcq hβr hcr he hP hcop hk hk' hlev hw horbit hw' horbit'

end Manifold3

end
