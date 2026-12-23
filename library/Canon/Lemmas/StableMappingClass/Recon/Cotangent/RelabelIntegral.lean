/-
Relabelling keeps the integrals over the Deligne–Mumford spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Atlases
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.IntegralUnique
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# Relabelling and integrals

Relabelling carries local universal families to local universal families with the same numbers of
automorphisms, so composed with relabelling the integral still counts their centres, and the
integral is determined by that.

## Main results

* `countsPoint_comp_homeomorph`: counting a point moves along homeomorphisms.
* `exists_isLocalFamily_relabelMap`: local universal families move along relabelling.
* `integral_pullback_relabel`: relabelling keeps the integrals.
-/

open Function Set Metric Topology AlgebraicTopology CategoryTheory Simplicial Opposite
  ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

/-- **Counting a point moves along homeomorphisms.** -/
theorem countsPoint_comp_homeomorph (e : X ≃ₜ Y) {φ : ball (0 : Fin d → ℂ) 1 → X} {a : ℕ}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} (h : CountsPoint φ a I) :
    CountsPoint (fun b => e (φ b)) a
      (I.comp (ComplexCohomology.pullback (e : C(X, Y))).toLinearMap) := by
  intro p hp s hs v hv
  set s' : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2 * d⦌)).symm
      ((e.symm : C(Y, X)).comp (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋2 * d⦌) s)) with hs'
  have hs'φ : IsAffineSimplex φ p s' := fun w hw => by
    rw [hs', Equiv.apply_symm_apply]
    exact (congrArg e.symm (hs w hw)).trans (e.symm_apply_apply _)
  have hes : (TopCat.toSSet.map (TopCat.ofHom (e : C(X, Y)))).app (op ⦋2 * d⦌) s' = s := by
    refine (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋2 * d⦌)).injective
      (ContinuousMap.ext fun w => ?_)
    refine Eq.trans (congrArg e (DFunLike.congr_fun ((Equiv.apply_symm_apply _ _) :
      TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2 * d⦌) s' = _) w)) ?_
    exact e.apply_symm_apply _
  have hv' : (singularCocycleMap ℂ ℂ (2 * d) (e : C(X, Y)) v).1 ∈
      relativeCochains ℂ X ℂ {φ ⟨0, by simp⟩}ᶜ (2 * d) := by
    rw [relativeCochains, LinearMap.mem_ker, coe_singularCocycleMap, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    let e' : C(({φ ⟨0, by simp⟩}ᶜ : Set X), ({e (φ ⟨0, by simp⟩)}ᶜ : Set Y)) :=
      ⟨fun x => ⟨e x.1, fun hx => x.2 (e.injective hx)⟩, by fun_prop⟩
    rw [show (e : C(X, Y)).comp ((ContinuousMap.id X).restrict _) =
      ((ContinuousMap.id Y).restrict _).comp e' from rfl, singularCochainMap_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
  have key := h p hp s' hs'φ _ hv'
  rw [coe_singularCocycleMap, singularCochainMap_apply, hes] at key
  exact (congrArg (fun z => I z * (a : ℂ)) (singularCohomologyRingMap_of ℂ (e : C(X, Y)) (2 * d)
    (Submodule.Quotient.mk v))).trans key

variable {g n : ℕ}

/-- An isomorphism moving the marks by a permutation keeps the number of automorphisms. -/
theorem automorphismCount_eq {C C' : StableNodalCurve g n} (σ : Equiv.Perm (Fin n))
    (f : RiemannSurface.Biholomorph C.carrier C'.carrier)
    (hm : ∀ j, C'.mark j = f.toEquiv (C.mark (σ j))) :
    C'.automorphismCount = C.automorphismCount := by
  refine Nat.card_congr ⟨fun a => ⟨biholTrans (biholTrans f a.1) (biholSymm f), fun i => ?_⟩,
    fun a => ⟨biholTrans (biholTrans (biholSymm f) a.1) f, fun j => ?_⟩, fun a => ?_, fun a => ?_⟩
  · have ha := a.2 (σ.symm i)
    simp only [hm, Equiv.apply_symm_apply] at ha
    exact (congrArg f.toEquiv.symm ha).trans (f.toEquiv.symm_apply_apply _)
  · show f.toEquiv (a.1.toEquiv (f.toEquiv.symm (C'.mark j))) = C'.mark j
    rw [hm, Equiv.symm_apply_apply, a.2]
  · exact Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => by
      simp [biholTrans, biholSymm]))
  · exact Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => by
      simp [biholTrans, biholSymm]))

/-- The homeomorphism of relabelling. -/
def relabelHomeomorph (g : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StableNodalCurve.Moduli g n ≃ₜ StableNodalCurve.Moduli g n where
  toFun := relabelMap g σ
  invFun := relabelMap g σ.symm
  left_inv x := by
    rw [← relabelMap_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, relabelMap_one]
  right_inv x := by
    rw [← relabelMap_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, relabelMap_one]
  continuous_toFun := (relabelMap g σ).continuous
  continuous_invFun := (relabelMap g σ.symm).continuous

/-- **Local universal families move along relabelling**, with the numbers of automorphisms. -/
theorem exists_isLocalFamily_relabelMap (σ : Equiv.Perm (Fin n))
    {φ : ball (0 : Fin d → ℂ) 1 → StableNodalCurve.Moduli g n}
    {B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n}
    (h : StableNodalCurve.IsLocalFamily d φ B) :
    ∃ B' : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n,
      StableNodalCurve.IsLocalFamily d (fun b => (relabelHomeomorph g σ).symm (φ b)) B' ∧
        ∀ b, (B' b).automorphismCount = (B b).automorphismCount := by
  obtain ⟨hφ, hmk, hnodes, E, i₁, i₂, i₃, i₄, π, s, i, hr, hπ, hsub, hK, hs, hi⟩ := h
  choose B' f hP hm hglue using fun b => exists_relabelled (B b) σ
  refine ⟨B', ⟨(relabelHomeomorph g σ).symm.isOpenEmbedding.comp hφ, fun b => ?_, fun b => ?_,
    E, i₁, i₂, i₃, i₄, π, fun j => s (σ j), fun b x => i b ((f b).toEquiv.symm x), hr, hπ, hsub,
    hK, fun j => hs (σ j), fun b => ?_⟩, fun b => automorphismCount_eq σ (f b) (hm b)⟩
  · rw [Homeomorph.symm_apply_eq, hmk]
    exact (relabelMap_eq (hglue b)).symm
  · rw [← ncard_nodePairs, ← hP, ncard_image_of_injective _
      (Sym2.map.injective (f b).toEquiv.injective), ncard_nodePairs]
    exact hnodes b
  · obtain ⟨hid, hinj, hdinj, hrange, hmark⟩ := hi b
    refine ⟨hid.comp (f b).mdifferentiable_invFun, hinj.comp (f b).toEquiv.symm.injective,
      fun x => ?_, ?_, fun j => ?_⟩
    · show Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b ∘ ⇑(f b).toEquiv.symm) x)
      rw [mfderiv_comp x (hid _) (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (⇑(f b).toEquiv.symm) x from
        (f b).mdifferentiable_invFun x)]
      exact (hdinj _).comp (injective_mfderiv_of_leftInverse (r := ⇑(f b).toEquiv)
        ((f b).mdifferentiable_toFun _) ((f b).mdifferentiable_invFun x)
        (Filter.Eventually.of_forall fun y => (f b).toEquiv.apply_symm_apply y))
    · rw [← hrange]
      exact (f b).toEquiv.symm.surjective.range_comp (i b)
    · show i b ((f b).toEquiv.symm ((B' b).mark j)) = s (σ j) b
      rw [hm, Equiv.symm_apply_apply, hmark]

variable {M : ModuliIntersectionData.{1}}

/-- **Relabelling keeps the integrals.** -/
theorem integral_pullback_relabel (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (σ : Equiv.Perm (Fin n)) (x : ComplexCohomology (M.space g n)) :
    M.integral g n (ComplexCohomology.pullback (M.relabel (g := g) σ).hom x) =
      M.integral g n x := by
  have := compactSpace_moduli
  have hchart : ∀ g n, 2 < 2 * g + n → ∀ C : StableNodalCurve g n,
      ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
        (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
          Nat.card (automorphisms C') = c.stabilizerCard v) ∧
        HasFamilies c ∧ LiftsFamilies c := fun _ _ h C =>
    (exists_orbifoldChart h C).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := ⟨by omega, by omega⟩
    have := subsingleton_space_zero_three hM
    rw [show (M.relabel (g := 0) σ).hom = ContinuousMap.id _ from
      ContinuousMap.ext fun _ => Subsingleton.elim _ _]
    exact congrArg _ (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) x)
  have := t2Space g n
  obtain ⟨weight, chart, hatlas, hweight, hlift⟩ := exists_isOrbifoldAtlas_moduli hchart g n
  obtain ⟨e, hr, -, -, -, hcount⟩ := exists_moduliHomeomorph hM
  have htop := (integralFacts_of_isDeligneMumford hM).integral_of g n h
  set J := (M.integral g n).comp
    (ComplexCohomology.pullback ((e g n : C(M.space g n, StableNodalCurve.Moduli g n)))).toLinearMap
    with hJ
  have hJ₀ : ∀ k (a : singularCohomologyB ℂ (StableNodalCurve.Moduli g n) ℂ k),
      k ≠ 2 * (3 * g + n - 3) → J (ComplexCohomology.of k a) = 0 := fun k a hk => by
    rw [hJ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ComplexCohomology.of,
      DirectSum.lof_eq_of, singularCohomologyRingMap_of, ← DirectSum.lof_eq_of ℂ]
    exact htop k _ hk
  have hJpoint : ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ B →
      CountsPoint φ (B ⟨0, mem_ball_self one_pos⟩).automorphismCount J := fun φ B hφ => by
    simpa using countsPoint_comp_homeomorph (e g n) (hcount g n h φ B hφ)
  have hc : ∀ C : StableNodalCurve g n, ∃ c : OrbifoldChart (3 * g + n - 3)
      (StableNodalCurve.Moduli g n), c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c :=
    fun C => (hchart g n h C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩
  set r := relabelHomeomorph g σ with hr'
  have e₁ := integral_eq_of_countsPoint hd hatlas hweight hlift hc hJ₀ hJpoint
  have e₂ := integral_eq_of_countsPoint hd hatlas hweight hlift hc
    (J := J.comp (ComplexCohomology.pullback (r : C(_, _))).toLinearMap)
    (fun k a hk => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ComplexCohomology.of,
        DirectSum.lof_eq_of, singularCohomologyRingMap_of, ← DirectSum.lof_eq_of ℂ]
      exact hJ₀ k _ hk)
    fun φ B hφ => by
      obtain ⟨B', hB', hcnt⟩ := exists_isLocalFamily_relabelMap σ hφ
      have := countsPoint_comp_homeomorph r (hJpoint _ B' hB')
      simpa [hcnt, hr'] using this
  set E : C(M.space g n, StableNodalCurve.Moduli g n) :=
    (e g n : C(M.space g n, StableNodalCurve.Moduli g n)) with hE
  set E' : C(StableNodalCurve.Moduli g n, M.space g n) :=
    ((e g n).symm : C(StableNodalCurve.Moduli g n, M.space g n)) with hE'
  set R : C(StableNodalCurve.Moduli g n, StableNodalCurve.Moduli g n) :=
    (r : C(StableNodalCurve.Moduli g n, StableNodalCurve.Moduli g n)) with hR
  have hid : E'.comp E = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => (e g n).symm_apply_apply y
  have hx : x = ComplexCohomology.pullback E (ComplexCohomology.pullback E' x) := by
    rw [singularCohomologyRingMap_map, hid, singularCohomologyRingMap_id]
    rfl
  have hcomm : E.comp (M.relabel (g := g) σ).hom = R.comp E :=
    ContinuousMap.ext fun y => hr g n σ y
  rw [hx, singularCohomologyRingMap_map, hcomm, ← singularCohomologyRingMap_map]
  exact LinearMap.congr_fun (e₂.trans e₁.symm) _

end StableMappingClass.Recon
