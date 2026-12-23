/-
Cycles of framed curves lift to cycles of orbits of complex structures.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses
import Canon.Lemmas.StableMappingClass.Recon.Structures.SimplexSquash
import Canon.Lemmas.StableMappingClass.Recon.Structures.SmallCycle
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.LiftUnique
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.LiftValue
import Canon.Lemmas.EilenbergMacLane.Comparison
import Mathlib.Algebra.Module.Injective

/-!
# Cycles of framed curves as cycles of orbits

When small smooth simplices of the space of framed curves lift to families of metrics, the orbits
of the lifts of the squashed simplices of a cycle form a cycle, as two lifts of one face have the
same orbit.  Its image is homologous to the given cycle, so a class of the space of framed curves
that vanishes on the orbits vanishes.

## Main definitions

* `StableMappingClass.Recon.squashFamily`: the family of a squashed simplex.
* `StableMappingClass.Recon.HasSmallLifts`: finitely many small smooth simplices lift with one
  model on the discs.

## Main results

* `StableMappingClass.Recon.IsLift.comap`: faces of lifts.
* `StableMappingClass.Recon.eq_zero_of_cohomologyMap_orbitsToSing_eq_zero`: injectivity.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology Manifold
open SingularSubdivision StableMappingClass.Classifying
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val contDiff_simplexPoint)

/-- A complex functional that vanishes on the kernel of a map factors through the map. -/
private theorem exists_factor_of_ker {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A]
    [Module ℤ B] (D : A →ₗ[ℤ] B) (φ : A →ₗ[ℤ] ℂ) (h : ∀ z, D z = 0 → φ z = 0) :
    ∃ Ψ : B →ₗ[ℤ] ℂ, ∀ z, Ψ (D z) = φ z := by
  have hB : Module.Baer ℤ ℂ := fun I g => by
    by_cases hI : ∃ a ∈ I, a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hI
      refine ⟨LinearMap.toSpanSingleton ℤ ℂ (g ⟨a, ha⟩ / (a : ℂ)), fun x hx => ?_⟩
      have e : a • g ⟨x, hx⟩ = x • g ⟨a, ha⟩ :=
        (map_smul g a ⟨x, hx⟩).symm.trans
          ((congrArg g (Subtype.ext (mul_comm a x))).trans (map_smul g x ⟨a, ha⟩))
      have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.2 ha0
      rw [zsmul_eq_mul, zsmul_eq_mul] at e
      rw [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, ← mul_div_assoc, ← e,
        mul_div_cancel_left₀ _ ha']
    · refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by_contra fun h' => hI ⟨x, hx, h'⟩
      subst hx0
      exact (map_zero g).symm
  letI : Module ℤ (A ⧸ LinearMap.ker D) := Submodule.Quotient.module (LinearMap.ker D)
  obtain ⟨Ψ, hΨ⟩ := hB.extension_property ((LinearMap.ker D).liftQ D le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker D).liftQ φ fun z hz => LinearMap.mem_ker.2 (h z (LinearMap.mem_ker.1 hz)))
  exact ⟨Ψ, fun z => LinearMap.congr_fun hΨ (Submodule.Quotient.mk z)⟩

/-- The family over the extended simplex of a squashed simplex. -/
def squashFamily {l : ℕ} {F : Type*} (σ : Splx l → F) (s : ExtSimplex l) : F :=
  σ ⟨simplexSquash s.1, simplexSquash_mem s.1⟩

/-- A face of the family of a squashed simplex. -/
theorem squashFamily_face {l : ℕ} {F : Type*} (σ : Splx (l + 1) → F) (i : Fin (l + 2))
    (s : ExtSimplex l) :
    squashFamily σ (ExtSimplex.map i.succAbove s) =
      squashFamily (σ ∘ stdSimplex.map i.succAbove) s := by
  refine congrArg σ (Subtype.ext ?_)
  exact (simplexSquash_map i s).trans (face_val i ⟨_, simplexSquash_mem s.1⟩).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {o' : Manifold.Orientation (𝓡 2) X} {G n d N k l m : ℕ}
  {κ : QuantumRep.Capping S X n} {g₀ : MetricField X}

/-- **Faces of lifts are lifts.** -/
theorem IsLift.comap {K : Set (FramedModuli G n)} {μ : MarkCoordinates d K}
    {lam : Fin n → Plane → ℂ} {σ : ExtSimplex l → FramedModuli G n}
    {g : X → ExtSimplex l → PlaneForm} (hg : IsLift o' κ μ lam g₀ σ g)
    (f : Fin (m + 1) → Fin (l + 1)) :
    IsLift o' κ μ lam g₀ (fun s => σ (ExtSimplex.map f s))
      fun x s => g x (ExtSimplex.map f s) := by
  refine ⟨(metricClass g₀).good_map f g hg.1, fun p => ?_⟩
  set u : (Fin (m + 1) → ℝ) → (Fin (l + 1) → ℝ) :=
    fun v => (ExtSimplex.map f (simplexPoint v)).1
  have hu : ContDiff ℝ ∞ u := by
    simpa [u, ExtSimplex.map_val, Function.comp_def] using
      (ExtSimplex.pushforward f).contDiff.comp (contDiff_simplexPoint (l := m))
  have hpt : ∀ v, ExtSimplex.map f (simplexPoint v) = simplexPoint (u v) := fun v =>
    (simplexPoint_val _).symm
  obtain ⟨P, hP⟩ := hg.2 (u p)
  have hu1 : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ u :=
    contMDiff_iff_contDiff.2 hu
  refine ⟨{
    params := u ⁻¹' P.params
    family := P.family
    framing := P.framing
    chart := P.chart
    base := P.base ∘ u
    factor := P.factor ∘ u
    map := fun w => P.map (u w.1, w.2)
    inv := fun w => P.inv (u w.1, w.2)
    domain := (fun w => (u w.1, w.2)) ⁻¹' P.domain
    isOpen_params := P.isOpen_params.preimage hu.continuous
    isHolomorphic := P.isHolomorphic
    isOpen_chart := P.isOpen_chart
    isOpenEmbedding := P.isOpenEmbedding
    continuousOn_base := P.continuousOn_base.comp hu.continuous.continuousOn fun _ h => h
    continuousOn_factor := P.continuousOn_factor.comp hu.continuous.continuousOn fun _ h => h
    mem_chart := fun v hv => P.mem_chart (u v) hv
    contMDiffOn_map := P.contMDiffOn_map.comp
      ((hu1.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => ⟨h.1, trivial⟩
    isOpen_domain := P.isOpen_domain.preimage
      ((hu.continuous.comp continuous_fst).prodMk continuous_snd)
    contMDiffOn_inv := P.contMDiffOn_inv.comp
      ((hu1.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => h
    class_eq := fun v hv => by
      show σ (ExtSimplex.map f (simplexPoint v)) = _
      rw [hpt]
      exact P.class_eq (u v) hv
    fibre := fun v hv => by
      obtain ⟨h, hh, hv'⟩ := P.fibre (u v) hv
      refine ⟨h, ?_, hv'⟩
      rw [show (fun x => g x (ExtSimplex.map f (simplexPoint v))) =
        fun x => g x (simplexPoint (u v)) from funext fun x => by rw [hpt]]
      exact hh }, hP⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin N)) (FramedModuli G n)]
  [IsManifold (𝓡 N) ∞ (FramedModuli G n)]

/-- Every compact set has a neighbourhood with coordinates at the marks and an open cover such
that finitely many smooth simplices in it small for the cover lift with one model on the discs. -/
def HasSmallLifts (o' : Manifold.Orientation (𝓡 2) X) (κ : QuantumRep.Capping S X n)
    (g₀ : MetricField X) (G d N : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin N)) (FramedModuli G n)] :
    Prop :=
  ∀ K' : Set (FramedModuli G n), IsCompact K' →
    ∃ (K : Set (FramedModuli G n)) (μ : MarkCoordinates d K) (O : Set (FramedModuli G n))
      (𝒱 : Set (Set (FramedModuli G n))), IsOpen O ∧ K' ⊆ O ∧ O ⊆ K ∧
      (∀ x ∈ O, ∃ V ∈ 𝒱, V ∈ 𝓝 x) ∧
      ∀ (l : ℕ) (s : Finset (SmoothSimplex (𝓡 N) (FramedModuli G n) l)),
        (∀ σ ∈ s, range σ.1 ⊆ O ∧ ∃ V ∈ 𝒱, range σ.1 ⊆ V) →
        ∃ lam : Fin n → Plane → ℂ, (∀ j, lam j 0 = 0) ∧
          (∀ j, ∃ T : Plane →L[ℝ] ℂ, HasFDerivAt (lam j) T 0 ∧ T (planeBasis 0) = 1) ∧
          ∀ σ ∈ s, ∃ g, IsLift o' κ μ lam g₀ (squashFamily σ.1) g

variable [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace X]
  {o : Manifold.Orientation (𝓡∂ 2) S} [T2Space (FramedModuli G n)] {Y : Type} [TopologicalSpace Y]
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hgen : Surface.genus X = G) (hst : 3 ≤ 2 * G + n)
  (e : FramedModuli G n ≃ₜ Y)

omit [IsManifold (𝓡 N) ∞ (FramedModuli G n)] [T2Space (FramedModuli G n)]
  [ChartedSpace (EuclideanSpace ℝ (Fin N)) (FramedModuli G n)] in
include hg₀ hκ in
/-- The singular simplex of the orbit of a lift of a squashed simplex. -/
theorem orbitsToSing_app_of_isLift {K : Set (FramedModuli G n)} {μ : MarkCoordinates d K}
    {lam : Fin n → Plane → ℂ} (σ : C(Splx k, FramedModuli G n)) (hσ : range σ ⊆ K)
    (hlam : ∀ j, lam j 0 = 0) (hlam' : ∀ j, ∃ T : Plane →L[ℝ] ℂ,
      HasFDerivAt (lam j) T 0 ∧ T (planeBasis 0) = 1)
    {g : X → ExtSimplex k → PlaneForm} (hg : IsLift o' κ μ lam g₀ (squashFamily σ) g) :
    (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G n, Y))
        (fun _ _ h => continuous_orbitPoint hgen hst κ h)).app (op ⦋k⦌)
        (Quotient.mk (orbitSetoid o κ hg₀ (op ⦋k⦌)) ⟨g, hg.1⟩) =
      (simplexEquiv (TopCat.of Y) k).symm
        ((e : C(FramedModuli G n, Y)).comp (σ.comp (squashMap k))) := by
  refine (simplexEquiv (TopCat.of Y) k).eq_symm_apply.2 (ContinuousMap.ext fun x => ?_)
  refine (familyToSing_apply κ hgen hst (e : C(FramedModuli G n, Y))
    (fun _ _ h => continuous_orbitPoint hgen hst κ h) (d := op ⦋k⦌) ⟨g, hg.1⟩ x).trans ?_
  exact congrArg e (hg.orbitPoint_eq hgen hst (fun s => hσ (mem_range_self _)) hlam hlam'
    (ExtSimplex.ofStdSimplex x))

variable (hn : 0 < n) (hT : HasTransitions G n d) (hlift : HasSmallLifts o' κ g₀ G d N)

include hg₀ hκ hn hT hlift in
set_option backward.isDefEq.respectTransparency false in
/-- **A class that vanishes on the orbits vanishes.** -/
theorem eq_zero_of_cohomologyMap_orbitsToSing_eq_zero {a : singularCohomologyB ℂ Y ℂ k}
    (ha : cohomologyMap ℂ (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G n, Y))
      (fun _ _ h => continuous_orbitPoint hgen hst κ h)) k (simplicialClassOfDegree k a) = 0) :
    a = 0 := by
  classical
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  set β := orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G n, Y))
    (fun _ _ h => continuous_orbitPoint hgen hst κ h)
  have hb : cochainMap ℂ β k φ.1 ∈ coboundaries ℂ _ k := classOf_eq_zero_iff.1 ha
  cases k with
  | zero =>
    have hzero : φ = 0 := Subtype.ext (funext fun τ => by
      obtain ⟨y, hy⟩ : ∃ y, simplexEquiv (TopCat.of Y) 0 τ = ContinuousMap.const _ y :=
        ⟨simplexEquiv (TopCat.of Y) 0 τ default,
          ContinuousMap.ext fun t => congrArg _ (Subsingleton.elim t default)⟩
      obtain ⟨K, μ, O, 𝒱, -, hK', hOK, h𝒱, hl⟩ := hlift {e.symm y} isCompact_singleton
      let σ : SmoothSimplex (𝓡 N) (FramedModuli G n) 0 :=
        ⟨fun _ => e.symm y, univ, fun _ => e.symm y, isOpen_univ, subset_univ _,
          contMDiffOn_const, fun _ => rfl⟩
      have hy' : range σ.1 ⊆ {e.symm y} := range_subset_iff.2 fun _ => rfl
      obtain ⟨lam, hlam, hlam', hs⟩ := hl 0 {σ} fun τ' hτ' => by
        rw [Finset.mem_singleton.1 hτ']
        obtain ⟨V, hV, hVy⟩ := h𝒱 _ (hK' rfl)
        exact ⟨hy'.trans hK', V, hV, range_subset_iff.2 fun _ => mem_of_mem_nhds hVy⟩
      obtain ⟨g, hg⟩ := hs σ (Finset.mem_singleton_self _)
      have h := orbitsToSing_app_of_isLift hg₀ hκ hgen hst e
        (ContinuousMap.const _ (e.symm y)) ((range_subset_iff.2 fun _ => hK' rfl).trans hOK)
        hlam hlam' hg
      have h0 : φ.1 ((simplexEquiv (TopCat.of Y) 0).symm ((e : C(FramedModuli G n, Y)).comp
          ((ContinuousMap.const _ (e.symm y)).comp (squashMap 0)))) = 0 := by
        rw [← h]
        exact congrFun ((Submodule.mem_bot ℂ).1 hb) _
      refine Eq.trans ?_ h0
      refine congrArg φ.1 ((simplexEquiv (TopCat.of Y) 0).eq_symm_apply.2 ?_)
      rw [hy]
      exact ContinuousMap.ext fun _ => (e.apply_symm_apply y).symm)
    rw [hzero]
    exact Submodule.Quotient.mk_zero _
  | succ m =>
    obtain ⟨χ, hχ⟩ := mem_coboundaries_succ.1 hb
    refine singularCohomologyB.mk_eq_zero_iff.2 ?_
    -- it is enough that the cochain vanishes on cycles
    suffices H : ∀ z, sbdry Y m (chainEquiv (TopCat.of Y) (m + 1) z) = 0 →
        Finsupp.linearCombination ℤ φ.1 z = 0 by
      obtain ⟨Ψ, hΨ⟩ := exists_factor_of_ker
        (sbdry Y m ∘ₗ (chainEquiv (TopCat.of Y) (m + 1)).toLinearMap)
        (Finsupp.linearCombination ℤ φ.1) H
      refine ⟨fun τ => Ψ (Finsupp.single (simplexEquiv (TopCat.of Y) m τ) 1),
        funext fun τ => ?_⟩
      have hτ : Ψ (sbdry Y m (chainEquiv (TopCat.of Y) (m + 1) (Finsupp.single τ 1))) =
          Finsupp.linearCombination ℤ φ.1 (Finsupp.single τ 1) := hΨ _
      rw [chainEquiv_single, sbdry_single, map_sum, Finsupp.linearCombination_single,
        one_smul] at hτ
      refine Eq.trans (Eq.symm ?_) hτ
      refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
      refine Eq.trans ?_ (map_smul Ψ _ _).symm
      refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
      refine congrArg (fun ρ => Ψ (Finsupp.single ρ 1)) ?_
      exact simplexEquiv_δ ..
    intro z hz
    -- the cycle in the space of framed curves
    set z₁ := push (e.symm : C(Y, FramedModuli G n)) (m + 1)
      (chainEquiv (TopCat.of Y) (m + 1) z)
    have hz₁ : sbdry _ m z₁ = 0 := by
      rw [← push_sbdry, hz, map_zero]
    obtain ⟨K, μ, O, 𝒱, hO, hK', hOK, h𝒱, hl⟩ :=
      hlift (⋃ σ ∈ z₁.support, range σ)
        (z₁.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous)
    obtain ⟨c, hc, hcs, w, hw⟩ := exists_smooth_small_cycle (N := N) hO h𝒱 hz₁ fun σ hσ =>
      (subset_biUnion_of_mem (u := fun σ : C(Splx (m + 1), FramedModuli G n) => range σ) hσ).trans
        hK'
    obtain ⟨lam, hlam, hlam', hs⟩ := hl (m + 1) c.support hcs
    choose g hg using hs
    -- the cochain read on squashed simplices
    let Φ : ∀ {j : ℕ}, ((TopCat.toSSet.obj (TopCat.of Y)) _⦋j⦌ → ℂ) →
        C(Splx j, FramedModuli G n) → ℂ := fun ψ τ =>
      ψ ((simplexEquiv (TopCat.of Y) _).symm ((e : C(FramedModuli G n, Y)).comp τ))
    have hΦ : ∀ r : SChain (FramedModuli G n) (m + 2),
        Finsupp.linearCombination ℤ (Φ φ.1) (sbdry _ (m + 1) r) = 0 := fun r => by
      induction r using Finsupp.induction_linear with
      | zero => simp
      | add r r' hr hr' => rw [map_add, map_add, hr, hr', add_zero]
      | single τ b =>
        rw [← Finsupp.smul_single_one, map_smul, map_smul, sbdry_single, map_sum]
        refine smul_eq_zero_of_right _ ?_
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (congrFun (LinearMap.mem_ker.1 φ.2) ((simplexEquiv (TopCat.of Y) (m + 2)).symm
            ((e : C(FramedModuli G n, Y)).comp τ)))
        rw [map_smul, Finsupp.linearCombination_single, one_smul]
        refine congrArg (fun ρ => (-1 : ℤ) ^ (i : ℕ) • φ.1 ρ)
          ((simplexEquiv (TopCat.of Y) (m + 1)).symm_apply_eq.2 ?_)
        rw [simplexEquiv_δ, Equiv.apply_symm_apply]
        rfl
    -- the value of the cochain on the faces
    let ψ : SmoothSimplex (𝓡 N) (FramedModuli G n) m → ℂ := fun τ =>
      if h : ∃ g', IsLift o' κ μ lam g₀ (squashFamily τ.1) g' then
        χ (Quotient.mk (orbitSetoid o κ hg₀ (op ⦋m⦌)) ⟨h.choose, h.choose_spec.1⟩) else 0
    have hval : ∀ σ (hσ : σ ∈ c.support),
        Φ φ.1 ((⟨σ.1, σ.continuous⟩ : C(Splx (m + 1), FramedModuli G n)).comp
          (squashMap (m + 1))) =
        Finsupp.linearCombination ℤ ψ (Manifold.chainBoundary m (Finsupp.single σ 1)) :=
      fun σ hσ => by
      have hσK : range σ.1 ⊆ K := (hcs σ hσ).1.trans hOK
      refine Eq.trans ?_ ((congrFun hχ.symm
        (Quotient.mk (orbitSetoid o κ hg₀ (op ⦋m + 1⦌)) ⟨g σ hσ, (hg σ hσ).1⟩)).trans ?_)
      · exact congrArg φ.1 (orbitsToSing_app_of_isLift hg₀ hκ hgen hst e ⟨σ.1, σ.continuous⟩ hσK
          hlam hlam' (hg σ hσ)).symm
      refine (dCochain_apply ℂ _ m χ _).trans ?_
      rw [Manifold.chainBoundary_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.linearCombination_single, one_smul]
      refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
      have hface : IsLift o' κ μ lam g₀ (squashFamily (σ.comap i.succAbove).1)
          fun x s => g σ hσ x (ExtSimplex.map i.succAbove s) := by
        rw [show squashFamily (σ.comap i.succAbove).1 =
          fun s => squashFamily σ.1 (ExtSimplex.map i.succAbove s) from
            funext fun s => (squashFamily_face σ.1 i s).symm]
        exact (hg σ hσ).comap i.succAbove
      have hex : ∃ g', IsLift o' κ μ lam g₀ (squashFamily (σ.comap i.succAbove).1) g' :=
        ⟨_, hface⟩
      refine Eq.trans ?_ (dif_pos hex).symm
      refine congrArg χ (Quotient.sound (s := orbitSetoid o κ hg₀ (op ⦋m⦌)) ?_)
      exact IsLift.exists_pullFamily_eq hκ hn hT (fun s => hσK (mem_range_self _))
        hex.choose_spec hface
    -- the squashed cycle has value zero
    have h0 : Finsupp.linearCombination ℤ (Φ φ.1)
        (squashChain _ (m + 1) (toSChain (m + 1) c)) = 0 := by
      have hcsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) := by
        conv_lhs => rw [← c.sum_single, Finsupp.sum]
        exact Finset.sum_congr rfl fun σ _ => (Finsupp.smul_single_one σ (c σ)).symm
      have h1 := congrArg (Finsupp.linearCombination ℤ ψ) hc
      rw [hcsum, map_zero, map_sum, map_sum] at h1
      refine Eq.trans ?_ h1
      conv_lhs => rw [hcsum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, map_smul, ← hval σ hσ,
        show toSChain (m + 1) (Finsupp.single σ (1 : ℤ)) =
          Finsupp.single ⟨σ.1, σ.continuous⟩ 1 from Finsupp.mapDomain_single,
        squashChain_single, Finsupp.linearCombination_single, one_smul]
    -- homologies
    have hTz : sbdry _ m (toSChain (m + 1) c) = 0 := by rw [sbdry_toSChain, hc, map_zero]
    obtain ⟨w', hw'⟩ := exists_sbdry_eq_squashChain_sub hTz
    have h1 : Finsupp.linearCombination ℤ (Φ φ.1) z₁ = 0 := by
      have e1 := hΦ w'
      have e2 := hΦ w
      rw [hw', map_sub, h0, zero_sub, neg_eq_zero] at e1
      rwa [hw, map_sub, e1, zero_sub, neg_eq_zero] at e2
    refine Eq.trans ?_ h1
    suffices h : Finsupp.linearCombination ℤ φ.1 = Finsupp.linearCombination ℤ (Φ φ.1) ∘ₗ
        push (e.symm : C(Y, FramedModuli G n)) (m + 1) ∘ₗ
          (chainEquiv (TopCat.of Y) (m + 1)).toLinearMap from LinearMap.congr_fun h z
    refine Finsupp.lhom_ext fun τ b => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    refine congrArg (b • ·) ?_
    have h2 : push (e.symm : C(Y, FramedModuli G n)) (m + 1)
        (chainEquiv (TopCat.of Y) (m + 1) (Finsupp.single τ 1)) =
        Finsupp.single ((e.symm : C(Y, FramedModuli G n)).comp
          (simplexEquiv (TopCat.of Y) (m + 1) τ)) 1 := by
      rw [chainEquiv_single]
      exact push_single (e.symm : C(Y, FramedModuli G n)) _ _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h2,
      Finsupp.linearCombination_single, one_smul]
    refine congrArg φ.1 ((simplexEquiv (TopCat.of Y) (m + 1)).eq_symm_apply.2
      (ContinuousMap.ext fun x => ?_))
    exact (e.apply_symm_apply _).symm

end StableMappingClass.Recon
