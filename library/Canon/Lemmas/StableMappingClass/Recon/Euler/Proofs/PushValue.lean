/-
The class of a moving point over a point push.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneHole
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.ModuliMap
import Canon.Lemmas.StableMappingClass.Recon.Euler.Proofs.PushFamily
import Canon.Lemmas.StableMappingClass.Recon.Euler.Proofs.PushIsotopy
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushLift
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushTorus

/-!
# The class of a moving point over a point push

Over a diffeomorphism isotopic to the identity, with the point carried round a loop, every loop
gives a torus in the bundle of the moving point.  Its image among the curves with one mark
contracts to a circle, so a class pulled back from there has value zero on it.  So over a point
push the class is pulled back from the fibre.

## Main results

* `StableMappingClass.Recon.torusValue_cappedPoint_eq_zero`: the value on the torus.
* `StableMappingClass.Recon.exists_map_pushBundle_groupClass`: the class over a point push.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord AlgebraicTopology
open StableMappingClass.Classifying
open FundamentalGroup (fromPath mapOfEq)
open Path.Homotopic.Quotient renaming mk → pathClass
open SingularSimplex (affine affine_apply affine_map)
open Surface (surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (SurfaceBundle pointedAct)
open scoped Manifold ContDiff
open InfinityCat (vertexOf)

noncomputable section

namespace StableMappingClass.Recon

/-- An affine combination of numbers in the unit interval lies there. -/
theorem affine_mem_unitInterval {l : ℕ} {c : Fin (l + 1) → ℝ} (hc : ∀ i, c i ∈ unitInterval)
    (s : stdSimplex ℝ (Fin (l + 1))) : ∑ i, s i * c i ∈ unitInterval :=
  (convex_Icc (0 : ℝ) 1).sum_mem (fun i _ => stdSimplex.zero_le s i) s.2.2 fun i _ => hc i

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : QuantumRep.Capping S X n) {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty) {F : X ≃ₜ X}
  (hFd : F ∈ Surface.diffeoGroup o' (∅ : Set X))

omit [CompactSpace X] [PreconnectedSpace X] [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The extension of a family is the inverse of that of its inverse. -/
theorem extendedFamily_eq_symm {l : ℕ} {a : diffeoFamilies o l} {s : ExtSimplex l}
    (h : ∀ y, extendedFamily κ a⁻¹ s y = F y) (y : X) : extendedFamily κ a s y = F.symm y := by
  refine F.injective ?_
  rw [F.apply_symm_apply, ← h, ← extendedFamily_mul, inv_mul_cancel, extendedFamily_one]
  rfl

omit [CompactSpace X] in
/-- A family whose inverse extends to `F` takes `g₀` to its pullback along `F`. -/
theorem act_endsSimplex {l : ℕ} (b : diffeoFamilies o l)
    (hb : ∀ s y, extendedFamily κ b⁻¹ s y = F y) :
    (metricAction κ hg₀ hκ hne).act (op ⦋l⦌)
        (b : (metricAction κ hg₀ hκ hne).sym.obj (op ⦋l⦌)) (endsSimplex hg₀ hFd fun _ => 0) =
      endsSimplex hg₀ hFd fun _ => 1 := by
  refine Subtype.ext (funext fun x => funext fun s => ?_)
  show normalise g₀ (pullbackField (extendedFamily κ b⁻¹ s)
    fun y => endsMetric g₀ F (∑ i, s.1 i * (0 : ℝ)) y) x =
      endsMetric g₀ F (∑ i, s.1 i * (1 : ℝ)) x
  have h0 : ∑ i, s.1 i * (0 : ℝ) = 0 := by simp
  have h1 : ∑ i, s.1 i * (1 : ℝ) = 1 := by simpa using s.2
  rw [h0, h1, endsMetric_zero, endsMetric_one, funext (hb s),
    normalise_eq_self (formDet_base_pos hg₀) fun _ => rfl]

omit [T2Space X] [CompactSpace X] [PreconnectedSpace X] in
/-- The vertices of a simplex of metrics. -/
theorem vertexAt_endsSimplex (c : Fin 3 → ℝ) (i : Fin 3) :
    vertexOf (X := (metricClass g₀).toSSet) (n := op ⦋2⦌) (endsSimplex (l := 2) hg₀ hFd c) i =
      endsSimplex (l := 0) hg₀ hFd fun _ => c i :=
  endsSimplex_map hg₀ hFd (d := op ⦋2⦌) (d' := op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op c

variable {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map) (T : C(ℝ × ℝ, X))

omit [CompactSpace X] in
/-- The faces of the orbit of a triangle of metrics and a triangle of the plane. -/
theorem δ_orbit_endsSimplex (c : Fin 3 → ℝ) (q : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    (cappedPoint κ hg₀ hκ hne hp hcap).total.δ i
        ((cappedPoint κ hg₀ hκ hne hp hcap).orbit (d := op ⦋2⦌)
          (endsSimplex (l := 2) hg₀ hFd c) (T.comp (affine q))) =
      (cappedPoint κ hg₀ hκ hne hp hcap).orbit (d := op ⦋1⦌)
        (endsSimplex (l := 1) hg₀ hFd (c ∘ i.succAbove))
        (T.comp (affine (q ∘ i.succAbove))) := by
  show (cappedPoint κ hg₀ hκ hne hp hcap).orbit
    ((metricClass g₀).toSSet.map (SimplexCategory.δ i).op (endsSimplex (l := 2) hg₀ hFd c))
    ((T.comp (affine q)).comp (simpMap (SimplexCategory.δ i).op)) = _
  refine congrArg₂ (fun x σ => (cappedPoint κ hg₀ hκ hne hp hcap).orbit (d := op ⦋1⦌) x σ) ?_ ?_
  · exact endsSimplex_map hg₀ hFd (d := op ⦋2⦌) (d' := op ⦋1⦌) (SimplexCategory.δ i).op c
  · exact ContinuousMap.ext fun s => congrArg T (affine_map q i.succAbove s)

omit [CompactSpace X] in
/-- The opposite sides of the square are one orbit. -/
theorem orbit_sides_eq (a : diffeoFamilies o 0)
    (hFa : ⇑F = extendedFamily κ a⁻¹ (ExtSimplex.vertex 0))
    (hT : ∀ s, T (1, s) = F.symm (T (0, s))) :
    (cappedPoint κ hg₀ hκ hne hp hcap).orbit (d := op ⦋1⦌)
        (endsSimplex (l := 1) hg₀ hFd fun _ => 1)
        (T.comp (affine ![((1 : ℝ), (0 : ℝ)), (1, 1)])) =
      (cappedPoint κ hg₀ hκ hne hp hcap).orbit (d := op ⦋1⦌)
        (endsSimplex (l := 1) hg₀ hFd fun _ => 0)
        (T.comp (affine ![((0 : ℝ), (0 : ℝ)), (0, 1)])) := by
  let b : diffeoFamilies o 1 := pullbackFamily (fun _ => 0) a
  have hb : ∀ s y, extendedFamily κ b⁻¹ s y = F y := fun s y => by
    show extendedFamily κ a⁻¹ (ExtSimplex.map (fun _ => 0) s) y = F y
    rw [Subsingleton.elim (ExtSimplex.map (fun _ => 0) s) (ExtSimplex.vertex 0), hFa]
  refine (((cappedPoint κ hg₀ hκ hne hp hcap).orbit_eq_iff (d := op ⦋1⦌)).2
    ⟨(b : (metricAction κ hg₀ hκ hne).sym.obj (op ⦋1⦌)), act_endsSimplex κ hg₀ hκ hne hFd b hb,
      ContinuousMap.ext fun s => ?_⟩).symm
  refine (extendedMotion_apply κ (op ⦋1⦌) b s _).trans ?_
  rw [extendedFamily_eq_symm κ (hb _)]
  simp only [ContinuousMap.comp_apply, affine_apply]
  erw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hs : s 0 + s 1 = 1 := stdSimplex.add_eq_one s
  simp [hT, hs]

variable {Y : Type} [TopologicalSpace Y] {m : ∀ g : MetricField X, IsMetric g → X → Y}
  (hinv : ∀ {g g' : MetricField X} (hg : IsMetric g) (hg' : IsMetric g') (f : X ≃ₜ X),
    IsConformal o' o' g g' f → ∀ x, m g hg x = m g' hg' (f x))
  (hcont : ∀ {P : Type} [TopologicalSpace P] (g : P → MetricField X) (hmet : ∀ p, IsMetric (g p)),
    (∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) →
    ∀ c : C(P, X), Continuous fun p => m (g p) (hmet p) (c p))
  (hF : IsModulus κ o' id m)

omit [PreconnectedSpace X] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space X]
  [CompactSpace X] in
/-- The triangle among the curves with one mark is that of a map of the plane agreeing with it on
the square. -/
theorem moduliSimplex_endsSimplex (H : C(ℝ × ℝ, Y))
    (hH : ∀ t s : unitInterval, H ((t : ℝ), (s : ℝ)) = m (endsMetric g₀ F t)
      ((isMetricFamilyOn_endsMetric hg₀ hFd).isMetric trivial) (T (t, s)))
    (c : Fin 3 → ℝ) (q : Fin 3 → ℝ × ℝ) (hc : ∀ i, c i = (q i).1)
    (h₁ : ∀ i, (q i).1 ∈ unitInterval) (h₂ : ∀ i, (q i).2 ∈ unitInterval) :
    ((TopCat.of Y).toSSetObjEquiv (op ⦋2⦌)).symm
        (moduliSimplex κ hF (endsSimplex (l := 2) hg₀ hFd c) (T.comp (affine q))) =
      SingularSimplex.affineSimplex H q := by
  refine congrArg _ (ContinuousMap.ext fun s => ?_)
  have hq : affine q s = (∑ i, s i * c i, ∑ i, s i * (q i).2) :=
    Prod.ext (by simp [affine_apply, Prod.fst_sum, hc]) (by simp [affine_apply, Prod.snd_sum])
  have e := hH ⟨_, affine_mem_unitInterval (fun i => (hc i).symm ▸ h₁ i) s⟩
    ⟨_, affine_mem_unitInterval h₂ s⟩
  show m (metricAt _ s) (isMetric_metricAt _ s) (T (affine q s)) = H (affine q s)
  rw [hq, e]
  exact apply_congr_metric rfl rfl

include hinv hcont in
/-- **The value on the torus of a loop and an isotopy is zero**: `k` runs from the identity to
the inverse of the extension of `a`, and `ρ` is the track of the point of its inverse. -/
theorem torusValue_cappedPoint_eq_zero [PathConnectedSpace X]
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (z : groupCohomology.cocycles
      (Rep.trivial ℂ (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ℂ) 2)
    (φ : singularCocyclesB ℂ Y ℂ 2)
    (hz : cohomologyMap ℂ fC 2 (barClass _ ℂ 2 (groupCohomology.π _ 2 z)) =
      cohomologyMap ℂ (moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap)
        (fun _ _ _ _ => rfl) hF) 2 (classOf (simplicialCocycle 2 φ)))
    (hFd : F ∈ Surface.diffeoGroup o' (∅ : Set X)) (a : diffeoFamilies o 0)
    (hFa : ⇑F = extendedFamily κ a⁻¹ (ExtSimplex.vertex 0))
    {k : ℝ → X ≃ₜ X} (hk : ∀ t, k t ∈ Surface.diffeoGroup o' (∅ : Set X))
    (hks : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => k q.1 q.2)
    (hk0 : k 0 = 1) (hk1 : k 1 = F) (ρ : Path p p) (hρ : ∀ t, ρ t = (k t).symm p)
    (hconj : ∀ γ, (cappedPoint κ hg₀ hκ hne hp hcap).hom (familyClassHom o 0 a) γ =
      MulAut.conj (fromPath (pathClass ρ)) γ)
    (v : Path p p) :
    torusValue (groupCohomology.iCocycles (Rep.trivial ℂ _ ℂ) 2 z)
        ⟨(fromPath (pathClass ρ))⁻¹, familyClassHom o 0 a⟩
        (SemidirectProduct.inl (fromPath (pathClass v))⁻¹) = 0 := by
  let P := cappedPoint κ hg₀ hκ hne hp hcap
  let a' : (metricAction κ hg₀ hκ hne).sym.obj (op ⦋0⦌) := a
  have hFa' : ∀ s y, extendedFamily κ a⁻¹ s y = F y := fun s y => by
    rw [Subsingleton.elim s (ExtSimplex.vertex 0), hFa]
  have hsym := fun s y => extendedFamily_eq_symm κ (hFa' s) y
  have hFp : F.symm p = p := by
    rw [← hsym (ExtSimplex.vertex 0) p]
    exact extendMap_of_notMem _ _ hp
  let T : C(ℝ × ℝ, X) := ⟨fun w => (k w.1).symm (v.extend w.2),
    (continuous_symm_family (hks.continuous.comp (continuous_snd.prodMk continuous_fst))).comp
      ((v.continuous_extend.comp continuous_snd).prodMk continuous_fst)⟩
  have hT0 : ∀ s, T (0, s) = v.extend s := fun s => by
    simp only [T, ContinuousMap.coe_mk, hk0]
    rfl
  have hT1 : ∀ s, T (1, s) = F.symm (v.extend s) := fun s => by
    simp only [T, ContinuousMap.coe_mk, hk1]
  have hvert := vertexAt_endsSimplex hg₀ hFd
  have he₀ := (act_endsSimplex κ hg₀ hκ hne hFd a hFa').symm
  refine (P.torusValue_lifted_eq_sub hfC z
    (cocycleMap (k := ℂ) (moduliMap κ hg₀ hκ hne P (fun _ _ _ _ => rfl) hF) 2
      (simplicialCocycle 2 φ)) (hz.trans rfl) (endsSimplex (l := 0) hg₀ hFd fun _ => 0)
    (endsSimplex (l := 2) hg₀ hFd ![0, 1, 1]) (endsSimplex (l := 2) hg₀ hFd ![0, 0, 1]) a'
    (hvert _ 0) ((hvert _ 1).trans he₀) ((hvert _ 2).trans he₀)
    (hvert _ 0) (hvert _ 1) ((hvert _ 2).trans he₀) T
    (by rw [hT0, v.extend_zero]) (by rw [hT1, v.extend_zero, hFp]) (by rw [hT0, v.extend_one])
    (by rw [hT1, v.extend_one, hFp]) ρ v ((v.map F.symm.continuous).cast hFp.symm hFp.symm)
    (fun t => by rw [hρ]; simp [T]) (fun t => by rw [hT0, v.extend_apply t.2])
    (fun t => by rw [hT1, v.extend_apply t.2]; rfl) ?_ ?_ _ _ rfl rfl ?_ ?_ ?_).trans
    (sub_eq_zero.2 ?_)
  · rw [P.hom_component (op ⦋0⦌) a' (stdSimplex.vertex 0)]
    erw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg (fun w => fromPath (pathClass w)) (Path.ext (funext fun t => ?_))
    exact (extendedMotion_apply κ (op ⦋0⦌) a _ (v t)).trans (hsym _ (v t))
  · refine SemidirectProduct.ext ?_ ((mul_one _).trans (one_mul _).symm)
    show (fromPath (pathClass ρ))⁻¹ * P.hom (familyClassHom o 0 a) (fromPath (pathClass v))⁻¹ =
      (fromPath (pathClass v))⁻¹ * P.hom 1 (fromPath (pathClass ρ))⁻¹
    rw [hconj, map_one, MulAut.one_apply, MulAut.conj_apply]
    group
  · rw [δ_orbit_endsSimplex, δ_orbit_endsSimplex,
      show (![0, 1, 1] : Fin 3 → ℝ) ∘ (0 : Fin 3).succAbove = fun _ => 1 from
        funext fun i => by fin_cases i <;> rfl,
      show (![0, 0, 1] : Fin 3 → ℝ) ∘ (2 : Fin 3).succAbove = fun _ => 0 from
        funext fun i => by fin_cases i <;> rfl,
      show (![(0, 0), (1, 0), (1, 1)] : Fin 3 → ℝ × ℝ) ∘ (0 : Fin 3).succAbove =
        ![(1, 0), (1, 1)] from funext fun i => by fin_cases i <;> rfl,
      show (![(0, 0), (0, 1), (1, 1)] : Fin 3 → ℝ × ℝ) ∘ (2 : Fin 3).succAbove =
        ![(0, 0), (0, 1)] from funext fun i => by fin_cases i <;> rfl]
    exact orbit_sides_eq κ hg₀ hκ hne hFd hp hcap T a hFa fun s => by rw [hT1, hT0]
  · rw [δ_orbit_endsSimplex, δ_orbit_endsSimplex]
    exact congrArg₂ (fun c q => P.orbit (d := op ⦋1⦌) (endsSimplex (l := 1) hg₀ hFd c)
        (T.comp (affine q)))
      (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl)
  · rw [δ_orbit_endsSimplex, δ_orbit_endsSimplex,
      show (![0, 1, 1] : Fin 3 → ℝ) ∘ (2 : Fin 3).succAbove =
        ![0, 0, 1] ∘ (0 : Fin 3).succAbove from funext fun i => by fin_cases i <;> rfl]
    refine congrArg (P.orbit (d := op ⦋1⦌) _) (ContinuousMap.ext fun s => ?_)
    simp only [ContinuousMap.comp_apply, affine_apply]
    erw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hs : s 0 + s 1 = 1 := stdSimplex.add_eq_one s
    simp [Fin.succAbove, T, hs]
  · obtain ⟨H, ℓ, H₁, H₂, hℓ, hH⟩ :=
      exists_isotopy_homotopy hg₀ hFd hk hks hinv hcont hk0 hk1 v
    have hH' : ∀ t s : unitInterval, H (0, ((t : ℝ), (s : ℝ))) = m (endsMetric g₀ F t)
        ((isMetricFamilyOn_endsMetric hg₀ hFd).isMetric trivial) (T (t, s)) := fun t s => by
      rw [hH]
      exact apply_congr_metric rfl (congrArg _ (v.extend_apply s.2).symm)
    have hval := moduliSimplex_endsSimplex κ hg₀ hFd T hF
      (H.comp ((ContinuousMap.const _ 0).prodMk (.id _))) hH'
    refine (congrArg φ.1 (hval _ ![(0, 0), (1, 0), (1, 1)] ?_ ?_ ?_)).trans
      ((apply_tri_eq_of_homotopy φ H H₁ H₂ ℓ hℓ).trans
        (congrArg φ.1 (hval _ ![(0, 0), (0, 1), (1, 1)] ?_ ?_ ?_)).symm)
    all_goals intro i; fin_cases i <;> simp

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [IsManifold (𝓡 2) ∞ X] [ChartedSpace (EuclideanHalfSpace 2) S]
  [ChartedSpace Plane X] [TopologicalSpace S] [TopologicalSpace Y] in
/-- Equal maps with the base point fixed act alike on loops. -/
theorem mapOfEq_congr {f f' : C(X, X)} (e : f = f') (h : f p = p) (h' : f' p = p)
    (γ : FundamentalGroup X p) : mapOfEq f h γ = mapOfEq f' h' γ := by
  subst e
  rfl

include hinv hcont in
/-- **Over a point push the class of a moving point comes from the fibre**: in a model of the
bundle, some push along a loop of non-zero exponent. -/
theorem exists_map_pushBundle_groupClass [PathConnectedSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (hg : 2 ≤ g)
    (ν : FundamentalGroup X p ≃* surfaceGroup g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (hCr : eC.toMonoidHom.comp SemidirectProduct.inr = SemidirectProduct.inr.comp E.toMonoidHom)
    (hCl : eC.toMonoidHom.comp SemidirectProduct.inl = SemidirectProduct.inl.comp ν.toMonoidHom)
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (hbij : ∀ i, Function.Bijective (cohomologyMap ℂ (fC ≫ barMap eC.toMonoidHom) i))
    (η : ComplexCohomology Y) :
    ∃ (θ : wordStabilizer g) (a : surfaceGroup g) (hθ : pointedAct g θ = MulAut.conj a)
      (ξ : surfaceGroup g →* Multiplicative ℤ), (ξ a).toAdd ≠ 0 ∧
      groupCohomology.map
          (A := Rep.trivial ℂ (SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
            ℂ)
          (B := Rep.trivial ℂ
            (SurfaceBundle (Kappa.closedAction (zpowersHom (wordStabilizer g) θ))) ℂ)
          (pushBundle θ) (𝟙 _) 2 (groupClass hbij (moduliMap κ hg₀ hκ hne
            (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF) 2 η) =
        groupCohomology.map (A := Rep.trivial ℂ (surfaceGroup g) ℂ)
          (B := Rep.trivial ℂ
            (SurfaceBundle (Kappa.closedAction (zpowersHom (wordStabilizer g) θ))) ℂ)
          (pushRetraction hθ) (𝟙 _) 2
          (groupCohomology.map
            (A := Rep.trivial ℂ
              (SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
            (B := Rep.trivial ℂ (surfaceGroup g) ℂ) SemidirectProduct.inl (𝟙 _) 2
            (groupClass hbij (moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap)
              (fun _ _ _ _ => rfl) hF) 2 η)) := by
  let P := cappedPoint κ hg₀ hκ hne hp hcap
  obtain ⟨a, ξ, hξ⟩ := exists_exponent (g := g) (by omega)
  obtain ⟨θ, hθ⟩ := Kappa.conj_mem_pointedGroup (twistKernel hg) a
  refine ⟨θ, a, hθ, ξ, by rw [hξ]; exact one_ne_zero, ?_⟩
  have heC : ∀ (x : FundamentalGroup X p) (φ : Surface.Mod o (∅ : Set S)),
      eC ⟨x, φ⟩ = ⟨ν x, E φ⟩ := fun x φ => by
    rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
      show eC (SemidirectProduct.inl x) = _ from DFunLike.congr_fun hCl x,
      show eC (SemidirectProduct.inr φ) = _ from DFunLike.congr_fun hCr φ]
    exact (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm
  have hhom : ∀ φ y, ν (P.hom φ y) = pointedAct g (E φ) (ν y) := fun φ y => by
    have e := congrArg SemidirectProduct.left (map_mul eC ⟨1, φ⟩ ⟨y, 1⟩)
    rw [show (⟨1, φ⟩ : P.bundleGroup) * ⟨y, 1⟩ = ⟨P.hom φ y, φ⟩ from
      SemidirectProduct.ext (one_mul _) (mul_one _), heC, heC, heC] at e
    have e' : ν (P.hom φ y) = ν (1 : FundamentalGroup X p) * pointedAct g (E φ) (ν y) := e
    rwa [map_one, one_mul] at e'
  obtain ⟨b, hb⟩ := familyClassHom_surjective (o := o) (E.symm θ)⁻¹
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  let Fp : Surface.diffeoGroup o' ({p} : Set X) :=
    extendHomPointed κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map hκ hp (b⁻¹.1 s₀)
  have hFa : ⇑(Fp : X ≃ₜ X) = extendedFamily κ b⁻¹ s₀ := rfl
  have hmodel : pointedAction ν (QuotientGroup.mk Fp) = MulAut.conj a := by
    refine MulEquiv.ext fun w => ?_
    obtain ⟨y, rfl⟩ := ν.surjective w
    rw [pointedAction_mk_apply, ← hθ, ← E.apply_symm_apply θ, ← hhom,
      show E.symm θ = familyClassHom o 0 b⁻¹ by rw [map_inv, hb, inv_inv]]
    refine congrArg ν (Eq.trans ?_
      ((congrArg (fun x => pointedAction (MulEquiv.refl (FundamentalGroup X p)) x y)
        (cap_familyClassHom κ hκ hp hcap b⁻¹ s₀)).symm))
    exact (pointedAction_mk_apply (MulEquiv.refl (FundamentalGroup X p)) Fp y).symm
  obtain ⟨k, hk, hks, hk0, hk1'⟩ := smoothIsotopicThrough_of_conj hX (by omega) ν Fp a hmodel
  have hFp : (Fp : X ≃ₜ X).symm p = p := by
    rw [Homeomorph.symm_apply_eq, congrFun hFa]
    exact (extendMap_of_notMem _ _ hp).symm
  have hsymm : Continuous fun w : X × ℝ => (k w.2).symm w.1 :=
    continuous_symm_family (hks.continuous.comp (continuous_snd.prodMk continuous_fst))
  let ρ : Path p p := ⟨⟨fun t => (k t).symm p, hsymm.comp
      (continuous_const.prodMk continuous_subtype_val)⟩, by simp [hk0]; rfl, by simp [hk1', hFp]⟩
  have hconj : ∀ γ, P.hom (familyClassHom o 0 b) γ =
      MulAut.conj (fromPath (pathClass ρ)) γ := fun γ => by
    let H : ContinuousMap.Homotopy (ContinuousMap.id X)
        ((Fp : X ≃ₜ X).symm : C(X, X)) :=
      ⟨⟨fun z => (k z.1).symm z.2, hsymm.comp (continuous_snd.prodMk
        (continuous_subtype_val.comp continuous_fst))⟩,
        fun y => by simp [hk0]; rfl, fun y => by simp [hk1']⟩
    rw [← mapOfEq_eq_conj_track H hFp ρ (fun _ => rfl) γ]
    refine (P.hom_component (op ⦋0⦌) b (stdSimplex.vertex 0) γ).trans
      (mapOfEq_congr (ContinuousMap.ext fun y => ?_) _ _ γ)
    exact (extendedMotion_apply κ (op ⦋0⦌) b _ y).trans
      (extendedFamily_eq_symm κ (fun y => by
        rw [Subsingleton.elim (ExtSimplex.ofStdSimplex _) s₀, hFa]) y)
  have hρ : ν (fromPath (pathClass ρ)) = a⁻¹ := by
    refine Closing.conj_surfaceGroup_injective hg (MulEquiv.ext fun w => ?_)
    obtain ⟨y, rfl⟩ := ν.surjective w
    rw [map_inv, ← hθ, ← map_inv, show θ⁻¹ = E (familyClassHom o 0 b) by
      rw [hb, map_inv, E.apply_symm_apply], ← hhom, hconj]
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
  obtain ⟨z, hzy⟩ : ∃ z, groupCohomology.π _ 2 z = groupClass hbij (moduliMap κ hg₀ hκ hne P
      (fun _ _ _ _ => rfl) hF) 2 η := by
    generalize groupClass hbij _ 2 η = y
    induction y using groupCohomology_induction_on with
    | h w => exact ⟨w, rfl⟩
  rw [← hzy]
  refine map_pushBundle_eq_of_torusValue hθ z fun w => ?_
  obtain ⟨y, rfl⟩ := ν.surjective w
  obtain ⟨v, rfl⟩ : ∃ v : Path p p, fromPath (pathClass v) = y :=
    Path.Homotopic.Quotient.mk_surjective y
  obtain ⟨u, hu, hux⟩ := StableMappingClass.map_π eC.toMonoidHom z
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
    (DirectSum.component ℂ ℕ (fun i => singularCohomologyB ℂ Y ℂ i) 2 η)
  have hcl : simplicialClass 2 η = classOf (simplicialCocycle 2 φ) :=
    congrArg (simplicialClassOfDegree 2) hφ.symm
  have key := torusValue_cappedPoint_eq_zero κ hg₀ hκ hne hp hcap hinv hcont hF hfC u φ (by
      rw [← hu]
      erw [← cohomologyMap_barClass]
      rw [← cohomologyMap_comp, ← hcl]
      exact ((groupClass_eq_iff hbij _).1 hzy.symm).symm)
    (diffeoGroup_le_empty o' _ Fp.2) b hFa hk hks hk0 hk1' ρ (fun _ => rfl) hconj v
  have hl : ∀ x₁ x₂, torusValue (groupCohomology.iCocycles (Rep.trivial ℂ P.bundleGroup ℂ) 2 u)
      x₁ x₂ = torusValue (groupCohomology.iCocycles (Rep.trivial ℂ _ ℂ) 2 z) (eC x₁) (eC x₂) :=
    fun x₁ x₂ => by
      have e : ∀ q r : P.bundleGroup, (eC.toMonoidHom ∘ ![q, r]) = ![eC q, eC r] :=
        fun q r => funext fun i => by fin_cases i <;> rfl
      show _ - _ = _
      erw [hux, hux, e, e]
      rfl
  rw [hl, heC, show eC (SemidirectProduct.inl (fromPath (pathClass v))⁻¹) = _ from
    DFunLike.congr_fun hCl _, map_inv, hρ, inv_inv] at key
  have hζ : (⟨a, E (familyClassHom o 0 b)⟩ :
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))) = ⟨a⁻¹, θ⟩⁻¹ := by
    rw [hb, map_inv, E.apply_symm_apply]
    refine SemidirectProduct.ext ?_ rfl
    show a = pointedAct g θ⁻¹ a⁻¹⁻¹
    rw [inv_inv]
    refine Eq.symm ?_
    rw [map_inv (pointedAct g) θ, hθ, MulAut.inv_apply, MulEquiv.symm_apply_eq, MulAut.conj_apply]
    group
  rw [hζ] at key
  have hc : Commute (SemidirectProduct.inl (ν (fromPath (pathClass v))) :
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))) ⟨a⁻¹, θ⟩ := by
    refine SemidirectProduct.ext ?_ ((one_mul _).trans (mul_one _).symm)
    show ν (fromPath (pathClass v)) * pointedAct g 1 a⁻¹ =
      a⁻¹ * pointedAct g θ (ν (fromPath (pathClass v)))
    rw [map_one, MulAut.one_apply, hθ, MulAut.conj_apply]
    group
  have hcyc := groupCohomology.TrivialCup.d_iCocycles z
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, map_inv,
    torusValue_inv hcyc hc.symm.inv_left, neg_eq_zero, torusValue_swap, neg_eq_zero,
    torusValue_inv hcyc hc, neg_eq_zero] at key
  exact key

end StableMappingClass.Recon
