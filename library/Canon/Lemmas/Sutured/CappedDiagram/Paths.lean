/-
The paths of nearly symmetric structures of a capped balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.Sutured.CappedDiagram.Data
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Paths of structures on the capped surface

Let the data of a balanced diagram be standard at the tuples with a point outside the compact set
`K`.  Conjugation by the derivative of the map of tuples, continued by `i`, takes the nearly
symmetric paths of the data to those of the capped data, with the same construction backwards as
inverse on `[0, 1]`.  So a property of a generic path on the capped surface gives one of a generic
path of the diagram.

## Main definitions and results

* `Sutured.BalancedDiagram.Capping.pushPath`, `pullPath`: the two maps of paths.
* `Sutured.BalancedDiagram.Capping.isNearlySymmetricPathFor_pushPath`, `_pullPath`.
* `Sutured.BalancedDiagram.Capping.holdsForGenericPath`: generic properties.
-/

noncomputable section

open Set Filter Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

/-- The tuples with a point outside a compact set form an open set. -/
theorem isOpen_setOf_exists_notMem {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ}
    {K : Set S} (hK : IsCompact K) :
    IsOpen {x : SymmetricProductSpace S d | ∃ a ∈ points x, a ∉ K} := by
  have h : {x : SymmetricProductSpace S d | ∃ a ∈ points x, a ∉ K} =
      (mk '' univ.pi fun _ => K)ᶜ := by
    ext x
    obtain ⟨p, rfl⟩ := mk_surjective x
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨a, ha, haK⟩ ⟨q, hq, he⟩
      obtain ⟨k, rfl⟩ := mem_points_mk.1 (he ▸ ha)
      exact haK (hq k trivial)
    · by_contra hne
      refine hp ⟨p, fun k _ => ?_, rfl⟩
      by_contra hk
      exact hne ⟨p k, mem_points_mk.2 ⟨k, rfl⟩, hk⟩
  rw [h]
  exact ((isCompact_univ_pi fun _ => hK).image
    SymmetricProductSpace.mk.continuous).isClosed.isOpen_compl

/-- At an ordered tuple the derivative of the map of tuples is that of the map at each entry. -/
theorem mkDeriv_map {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    {d : ℕ} {e : OpenPartialHomeomorph S S'} (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {r : Fin d → S} (hr : ∀ k, r k ∈ e.source)
    (v : Fin d → ℂ) :
    mkDeriv (e ∘ r) (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (v k))) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e)
        (SymmetricProductSpace.mk r) (mkDeriv r v) := by
  have hm : SymmetricProductSpace.mk r ∈ (mapPoints d e).source := fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hr k
  have hre : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e e.source := fun z hz =>
    (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω e e.source z from
      ⟨(he z hz).1, (he z hz).2.restrict_scalars ℝ⟩).mdifferentiableWithinAt (by simp)
  let df : Fin d → ℂ →L[ℝ] ℂ := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k)
  have hg : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) (fun p : Fin d → S => e ∘ p) r
      (ContinuousLinearMap.pi fun k => (df k).comp (ContinuousLinearMap.proj k)) := by
    refine hasMFDerivAt_pi_iff.2 fun k => ?_
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (df k) :=
      (hre.mdifferentiableAt (e.open_source.mem_nhds (hr k))).hasMFDerivAt
    have h2 : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
        (fun q : Fin d → S => e (q k)) r ((df k).comp (ContinuousLinearMap.proj k)) :=
      HasMFDerivAt.comp r (g := e) (f := fun q : Fin d → S => q k) h1 (hasMFDerivAt_apply k r)
    exact h2.congr_mfderiv (ContinuousLinearMap.ext fun z => rfl)
  have h1 := HasMFDerivAt.comp r
    ((contMDiff_mk_real (S := S') (d := d) (e ∘ r)).mdifferentiableAt one_ne_zero).hasMFDerivAt hg
  have h2 := HasMFDerivAt.comp r
    (((contMDiffOn_mapPoints_real he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hm)).mdifferentiableAt (by simp)).hasMFDerivAt
    ((contMDiff_mk_real (S := S) (d := d) r).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hfun : (mapPoints d e : SymmetricProductSpace S d → _) ∘
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) =
      SymmetricProductSpace.mk ∘ fun p => e ∘ p := funext fun p => map_mk e p
  exact (ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique (hfun ▸ h2) h1) v).symm

/-- A biholomorphism of open sets carries `i` to `i`. -/
theorem pushPath_apply_of_eq_I {d : ℕ} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
    {Φ : OpenPartialHomeomorph X X'} (hc : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ
      Φ.source) (hr : Φ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ))
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {s : ℝ} {y : X'}
    (h : y ∈ Φ.target → ∀ v : Fin d → ℂ, J s (Φ.symm y) v = Complex.I • v) (v : Fin d → ℂ) :
    pushPath Φ (complexStructurePath X') J s y v = Complex.I • v := by
  by_cases hy : y ∈ Φ.target
  · refine (pushPath_apply hy v).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (Φ.symm y)) (h hy _)).trans ?_
    refine (ModuliTransport.mfderiv_real_smul_I
      (hc.mdifferentiableAt (Φ.open_source.mem_nhds (Φ.map_target hy))) _).trans ?_
    exact congrArg (fun z : Fin d → ℂ => Complex.I • z)
      (ContinuousLinearMap.ext_iff.1 (hr.comp_symm_deriv hy) v)
  · rw [pushPath_of_notMem hy]
    rfl

end FloerAnalysis.Stab

namespace Sutured.BalancedDiagram.Capping

open FloerAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K)

/-- The map of tuples is biholomorphic, over the reals and over the complex numbers, both
ways. -/
theorem mapPoints_smooth :
    (Stab.mapPoints D.size C.map).MDifferentiable 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) ∧
      MDifferentiableOn 𝓘(ℂ, Fin D.size → ℂ) 𝓘(ℂ, Fin D.size → ℂ)
        (Stab.mapPoints D.size C.map) (Stab.mapPoints D.size C.map).source ∧
      MDifferentiableOn 𝓘(ℂ, Fin D.size → ℂ) 𝓘(ℂ, Fin D.size → ℂ)
        (Stab.mapPoints D.size C.map).symm (Stab.mapPoints D.size C.map).target := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  exact ⟨⟨(Stab.contMDiffOn_mapPoints_real he hes).mdifferentiableOn (by simp),
      (Stab.contMDiffOn_mapPoints_symm_real he hes).mdifferentiableOn (by simp)⟩,
    (Stab.contMDiffOn_mapPoints he hes).mdifferentiableOn (by simp),
    (Stab.contMDiffOn_mapPoints_symm he hes).mdifferentiableOn (by simp)⟩

/-- A path on the diagram carried to the capped surface. -/
def pushPath (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) :
    EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size) :=
  Stab.pushPath (Stab.mapPoints D.size C.map) (complexStructurePath _) J

/-- A path on the capped surface carried to the diagram. -/
def pullPath (J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)) :
    EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct :=
  Stab.pushPath (Stab.mapPoints D.size C.map).symm (complexStructurePath _) J'

/-- Where the old structure is `i`, so is the carried one. -/
theorem pushPath_eq_I {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct} {s : ℝ}
    {y : SymmetricProductSpace C.Closed D.size}
    (h : y ∈ (Stab.mapPoints D.size C.map).target → ∀ v : Fin D.size → ℂ,
      J s ((Stab.mapPoints D.size C.map).symm y) v = Complex.I • v) (v : Fin D.size → ℂ) :
    C.pushPath J s y v = Complex.I • v :=
  Stab.pushPath_apply_of_eq_I C.mapPoints_smooth.2.1 C.mapPoints_smooth.1 h v

/-- Where the new structure is `i`, so is the one carried back. -/
theorem pullPath_eq_I
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)} {s : ℝ}
    {x : D.SymProduct}
    (h : x ∈ (Stab.mapPoints D.size C.map).source → ∀ v : Fin D.size → ℂ,
      J' s (Stab.mapPoints D.size C.map x) v = Complex.I • v) (v : Fin D.size → ℂ) :
    C.pullPath J' s x v = Complex.I • v :=
  Stab.pushPath_apply_of_eq_I C.mapPoints_smooth.2.2 C.mapPoints_smooth.1.symm h v

variable {V : Set D.SymProduct} (hK : IsCompact K)
  (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ V)

include hVK

/-- The carried path of a path that is `i` on `V` is `i` on the new open set. -/
theorem pushPath_of_mem {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct} {s : ℝ}
    (hJ : ∀ x ∈ V, ∀ v : Fin D.size → ℂ, J s x v = Complex.I • v)
    {y : SymmetricProductSpace C.Closed D.size} (hy : y ∈ C.nearDiagonal V)
    (v : Fin D.size → ℂ) : C.pushPath J s y v = Complex.I • v := by
  refine C.pushPath_eq_I (fun ht => hJ _ ?_) v
  refine (C.mapPoints_mem_nearDiagonal_iff hVK
    ((Stab.mapPoints D.size C.map).map_target ht)).1 ?_
  rwa [(Stab.mapPoints D.size C.map).right_inv ht]

/-- The path carried back from one that is `i` on the new open set is `i` on `V`. -/
theorem pullPath_of_mem
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)} {s : ℝ}
    (hJ : ∀ y ∈ C.nearDiagonal V, ∀ v : Fin D.size → ℂ, J' s y v = Complex.I • v)
    {x : D.SymProduct} (hx : x ∈ V) (v : Fin D.size → ℂ) :
    C.pullPath J' s x v = Complex.I • v :=
  C.pullPath_eq_I (fun hs => hJ _ ((C.mapPoints_mem_nearDiagonal_iff hVK hs).2 hx)) v

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : C.Closed => TangentSpace 𝓘(ℝ, ℂ) p}
  (hgg : ∀ x ∈ K, ∀ v w : ℂ, g'.inner (C.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x w) = g.inner x v w)

omit hVK [Nonempty D.Surface] in
include hgg in
/-- The forms of the two metrics agree on the tuples in `K`. -/
theorem sum_inner_map {r : Fin D.size → D.Surface} (hr : ∀ k, r k ∈ K) (a b : Fin D.size → ℂ) :
    ∑ k, g'.inner (C.map (r k))
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (a k)) : ℂ)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (b k)) =
      ∑ k, g.inner (r k) (Complex.I * a k : ℂ) (b k) :=
  Finset.sum_congr rfl fun k _ =>
    ((congrArg (fun z : ℂ => g'.inner (C.map (r k)) z
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (b k)))
      (Stab.mfderiv_mul_I C.map C.contMDiffOn_omega.1 (C.subset_source (hr k)) (a k))).symm).trans
      (hgg (r k) (hr k) (Complex.I * a k) (b k))

include hK hgg in
/-- **The carried path is nearly symmetric for the capped data.** -/
theorem isNearlySymmetricPathFor_pushPath
    {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (C.nearDiagonal V) g' (C.pushPath J) := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  have hV' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ C.nearDiagonal V, ∀ v : Fin D.size → ℂ,
      C.pushPath J s y v = Complex.I • v := fun s hs y hy v =>
    C.pushPath_of_mem hVK (hJ.2.1 s hs) hy v
  refine ⟨Stab.isAlmostComplexPath_pushPath (Stab.contMDiffOn_mapPoints_real he hes)
    (Stab.contMDiffOn_mapPoints_symm_real he hes) ComplexStructurePath.isAlmostComplexPath_smul_I
    (Stab.isOpen_setOf_exists_notMem (hK.image_of_continuousOn
      (C.map.continuousOn.mono C.subset_source))) (fun y => ?_) hJ.1 (fun s hs y hy =>
        ContinuousLinearMap.ext fun v => hV' s hs y (Or.inr ?_) v), hV',
      fun s hs p hp v w hv hw => ?_⟩
  · refine or_iff_not_imp_right.2 fun hy a ha => ?_
    obtain ⟨b, hb, rfl⟩ : a ∈ C.map '' K := by
      by_contra h
      exact hy ⟨a, ha, h⟩
    exact C.map.map_source (C.subset_source hb)
  · obtain ⟨a, ha, haK⟩ := hy
    exact fun h => haK (h a ha)
  have hall : ∀ k, p k ∈ C.map '' K := fun k => by
    by_contra hk
    exact hp (Or.inr fun h => hk (h _ (mem_points_mk.2 ⟨k, rfl⟩)))
  choose r hrK hrp using hall
  have hrs : ∀ k, r k ∈ C.map.source := fun k => C.subset_source (hrK k)
  obtain rfl : p = C.map ∘ r := funext fun k => (hrp k).symm
  have hmem : SymmetricProductSpace.mk r ∈ (Stab.mapPoints D.size C.map).source := fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hrs k
  have hx : Stab.mapPoints D.size C.map (SymmetricProductSpace.mk r) =
      SymmetricProductSpace.mk (C.map ∘ r) := map_mk C.map r
  have hrV : SymmetricProductSpace.mk r ∉ V := fun h =>
    hp (hx ▸ (C.mapPoints_mem_nearDiagonal_iff hVK hmem).2 h)
  choose a ha using fun k => (Stab.bijective_mfderiv C.map he hes (hrs k)).2 (v k)
  choose b hb using fun k => (Stab.bijective_mfderiv C.map he hes (hrs k)).2 (w k)
  obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (a k))) = v := funext ha
  obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (b k))) = w := funext hb
  have ha0 : (fun k => (show ℂ from a k)) ≠ (0 : Fin D.size → ℂ) := fun h => hv <|
      funext fun k => by
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (a k)) = 0
    rw [show a k = 0 from congrFun h k]
    exact map_zero _
  have hw' : mkDeriv r b = J s (SymmetricProductSpace.mk r) (mkDeriv r a) := by
    refine (C.mapPoints_smooth.1.mfderiv_injective hmem) ?_
    refine (Stab.mkDeriv_map C.contMDiffOn_omega.1 C.contMDiffOn_omega.2 hrs b).symm.trans
      (hw.trans ?_)
    refine Eq.trans ?_ (Stab.mfderiv_apply_pushPath (c := complexStructurePath _)
      C.mapPoints_smooth.1 s hmem (mkDeriv r a)).symm
    rw [hx]
    exact congrArg _ (Stab.mkDeriv_map C.contMDiffOn_omega.1 C.contMDiffOn_omega.2 hrs a)
  exact lt_of_lt_of_eq (hJ.2.2 s hs r hrV a b ha0 hw')
    (C.sum_inner_map hgg hrK a b).symm

include hK hgg in
/-- **The path carried back is nearly symmetric for the data of the diagram.** -/
theorem isNearlySymmetricPathFor_pullPath
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (C.nearDiagonal V) g' J') :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (C.pullPath J') := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  have hV' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin D.size → ℂ,
      C.pullPath J' s x v = Complex.I • v := fun s hs x hx v =>
    C.pullPath_of_mem hVK (hJ.2.1 s hs) hx v
  refine ⟨Stab.isAlmostComplexPath_pushPath (Φ := (Stab.mapPoints D.size C.map).symm)
    (Stab.contMDiffOn_mapPoints_symm_real he hes) (Stab.contMDiffOn_mapPoints_real he hes)
    ComplexStructurePath.isAlmostComplexPath_smul_I (Stab.isOpen_setOf_exists_notMem hK)
    (fun x => or_iff_not_imp_right.2 fun hx a ha => C.subset_source ?_) hJ.1
    (fun s hs x hx => ContinuousLinearMap.ext fun v => hV' s hs x (hVK x hx) v), hV',
    fun s hs r hr v w hv hw => ?_⟩
  · by_contra h
    exact hx ⟨a, ha, h⟩
  have hrK : ∀ k, r k ∈ K := fun k => by
    by_contra hk
    exact hr (hVK _ ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hk⟩)
  have hrs : ∀ k, r k ∈ C.map.source := fun k => C.subset_source (hrK k)
  have hmem : SymmetricProductSpace.mk r ∈ (Stab.mapPoints D.size C.map).source := fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hrs k
  have hx : Stab.mapPoints D.size C.map (SymmetricProductSpace.mk r) =
      SymmetricProductSpace.mk (C.map ∘ r) := map_mk C.map r
  have hpV : SymmetricProductSpace.mk (C.map ∘ r) ∉ C.nearDiagonal V := fun h =>
    hr ((C.mapPoints_mem_nearDiagonal_iff hVK hmem).1 (hx.symm ▸ h))
  set A : Fin D.size → ℂ := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (v k)
  have hA : A ≠ 0 := fun h => hv <| funext fun k =>
    (Stab.bijective_mfderiv C.map he hes (hrs k)).1 ((congrFun h k).trans (map_zero _).symm)
  refine lt_of_lt_of_eq (hJ.2.2 s hs (C.map ∘ r) hpV A
    (fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map (r k) (w k)) hA ?_) (C.sum_inner_map hgg hrK v w)
  refine (Stab.mkDeriv_map C.contMDiffOn_omega.1 C.contMDiffOn_omega.2 hrs w).trans ?_
  refine ((congrArg (mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ)
    (Stab.mapPoints D.size C.map) (SymmetricProductSpace.mk r)) hw).trans
    (Stab.mfderiv_apply_pushPath (c := complexStructurePath _) (J := C.pullPath J')
      C.mapPoints_smooth.1 s hmem _)).trans ?_
  rw [hx]
  refine (congrArg _ (Stab.mkDeriv_map C.contMDiffOn_omega.1 C.contMDiffOn_omega.2 hrs v).symm).trans
    ?_
  refine ContinuousLinearMap.ext_iff.1 ?_ _
  refine Stab.pushPath_symm_pushPath (Φ := (Stab.mapPoints D.size C.map).symm)
    (c := complexStructurePath _) C.mapPoints_smooth.1.symm (complexStructurePath _) s ?_
  exact hx ▸ (Stab.mapPoints D.size C.map).map_source hmem

/-- Carried back, a carried path is the path on `[0, 1]`. -/
theorem pullPath_pushPath {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    EqOn (C.pullPath (C.pushPath J)) J (Icc 0 1) := fun s hs => by
  funext x
  by_cases hx : x ∈ (Stab.mapPoints D.size C.map).source
  · exact Stab.pushPath_symm_pushPath C.mapPoints_smooth.1 _ s hx
  · refine ContinuousLinearMap.ext fun v =>
      (C.pullPath_eq_I (fun h => absurd h hx) v).trans (hJ.2.1 s hs x (hVK x ?_) v).symm
    by_contra h
    push Not at h
    exact hx fun a ha => C.subset_source (h a ha)

omit hVK in
/-- Carried forward, a path carried back is the path on `[0, 1]`. -/
theorem pushPath_pullPath
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (C.nearDiagonal V) g' J') :
    EqOn (C.pushPath (C.pullPath J')) J' (Icc 0 1) := fun s hs => by
  funext y
  by_cases hy : y ∈ (Stab.mapPoints D.size C.map).target
  · exact Stab.pushPath_symm_pushPath (Φ := (Stab.mapPoints D.size C.map).symm)
      C.mapPoints_smooth.1.symm _ s hy
  · refine ContinuousLinearMap.ext fun v =>
      (C.pushPath_eq_I (fun h => absurd h hy) v).trans (hJ.2.1 s hs y (Or.inr fun h => hy ?_)
        v).symm
    intro a ha
    obtain ⟨b, hb, rfl⟩ := h a ha
    exact C.map.map_source (C.subset_source hb)

omit hVK

/-- **Generic properties on the capped surface give generic properties of the diagram.** -/
theorem holdsForGenericPath
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (hK : IsCompact K)
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
    {B : Set C.Closed}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : C.Closed => TangentSpace 𝓘(ℝ, ℂ) p}
    (hgg : ∀ x ∈ K, ∀ v w : ℂ, g'.inner (C.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x w) = T.metric.inner x v w)
    {h : ∃ J', IsNearlySymmetric (range ∘ C.lower) (range ∘ C.upper) B
      (C.nearDiagonal T.nearDiagonal) g' J'}
    {Q : (ℝ → ∀ x : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) x) → Prop}
    (hQ : HeegaardFloer.HoldsForGenericPath h Q) {P : T.Path → Prop}
    (hP : ∀ (J : T.Path) J', EqOn J' (C.pushPath J.1) (Icc 0 1) → Q J' → P J) :
    T.HoldsForGenericPath P := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  set A := nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
    (T.structures ∩ univ) with hA
  set A' := nearlySymmetricPaths SymmetricProductSpace.mk (C.nearDiagonal T.nearDiagonal) g'
    {F | IsNearlySymmetric (range ∘ C.lower) (range ∘ C.upper) B
      (C.nearDiagonal T.nearDiagonal) g' F} with hA'
  have hAeq : ∀ J, J ∈ A ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J := fun J => by
    rw [hA, inter_univ, SurfaceFloerData.nearlySymmetricPaths_structures]
    rfl
  have hA'eq : ∀ J, J ∈ A' ↔ IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (C.nearDiagonal T.nearDiagonal) g' J := fun J => by
    rw [hA', HeegaardFloer.HoldsForGenericPath.nearlySymmetricPaths_eq_setOf h]
    rfl
  obtain ⟨G, hGδ, hGd, hG⟩ := hQ
  let f : A → A' := fun J =>
    ⟨C.pushPath J.1, (hA'eq _).2 (C.isNearlySymmetricPathFor_pushPath hK hVK hgg J.2.1)⟩
  let k : A' → A := fun J =>
    ⟨C.pullPath J.1, (hAeq _).2 (C.isNearlySymmetricPathFor_pullPath hK hVK hgg J.2.1)⟩
  have hf : Continuous f := by
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro J
    refine Stab.tendsto_pushPath (Stab.contMDiffOn_mapPoints_real he hes)
      (Stab.contMDiffOn_mapPoints_symm_real he hes)
      ((C.isOpen_nearDiagonal hK T.exists_isNearlySymmetric.choose_spec.1.2.2.1))
      (fun y => ?_) (Eventually.of_forall fun (F : A) => F.2.1.1) J.2.1.1
      (Eventually.of_forall fun (F : A) s hs y hy => ContinuousLinearMap.ext fun v =>
        C.pushPath_of_mem hVK (F.2.1.2.1 s hs) hy v)
      (fun s hs y hy => ContinuousLinearMap.ext fun v =>
        C.pushPath_of_mem hVK (J.2.1.2.1 s hs) hy v)
      continuous_subtype_val.continuousAt
    refine or_iff_not_imp_right.2 fun hy a ha => ?_
    have hall : ∀ a ∈ points y, a ∈ C.map '' K := not_not.1 fun hn => hy (Or.inr hn)
    obtain ⟨b, hb, rfl⟩ := hall a ha
    exact C.map.map_source (C.subset_source hb)
  have hk : Continuous k := by
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro J
    refine Stab.tendsto_pushPath (Φ := (Stab.mapPoints D.size C.map).symm)
      (Stab.contMDiffOn_mapPoints_symm_real he hes) (Stab.contMDiffOn_mapPoints_real he hes)
      (Stab.isOpen_setOf_exists_notMem hK)
      (fun x => or_iff_not_imp_right.2 fun hx a ha => C.subset_source ?_)
      (Eventually.of_forall fun (F : A') => F.2.1.1) J.2.1.1
      (Eventually.of_forall fun (F : A') s hs x hx => ContinuousLinearMap.ext fun v =>
        C.pullPath_of_mem hVK (F.2.1.2.1 s hs) (hVK x hx) v)
      (fun s hs x hx => ContinuousLinearMap.ext fun v =>
        C.pullPath_of_mem hVK (J.2.1.2.1 s hs) (hVK x hx) v)
      continuous_subtype_val.continuousAt
    by_contra hn
    exact hx ⟨a, ha, hn⟩
  have hins : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (Fin D.size → ℂ) X]
      {Z : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) X)} {F F' : Z},
      EqOn F.1 F'.1 (Icc 0 1) → Inseparable F F' := fun {X} _ _ {Z F F'} hFF =>
    (subtype_inseparable_iff F F').2 (nhds_eq_of_eqOn_Icc (A := F.1) (B := F'.1) hFF)
  refine ⟨univ, isOpen_univ, mem_univ _, f ⁻¹' G, hGδ.preimage hf,
    Stab.dense_preimage_of_inverse hk (fun b => hins (C.pushPath_pullPath b.2.1))
      (fun a => hins (C.pullPath_pushPath hVK a.2.1)) hGδ hGd, fun J hJ => ?_⟩
  obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn (J := J.1) ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
  refine ⟨p, hp, hP p (f J).1 (fun s hs => funext fun y => ?_) (hG _ hJ)⟩
  show Stab.pushPath _ _ J.1 s y = Stab.pushPath _ _ p.1 s y
  unfold Stab.pushPath
  rw [hp hs]

end Sutured.BalancedDiagram.Capping
