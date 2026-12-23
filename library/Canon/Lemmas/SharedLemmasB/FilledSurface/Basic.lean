/-
Nearly symmetric structures on a Riemann surface and on a larger one that it lies in.
-/
import Canon.Lemmas.SharedLemmasB.FilledSurface.GenericNear
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerAnalysis.Stab.ProductPiece
import Canon.Lemmas.Sutured.CappedDiagram.Paths

/-!
# Nearly symmetric structures on a filled surface

A Riemann surface `S` lies in a larger one `S'` as an open part, and data for nearly symmetric
structures on both are such that the structures are free at the same tuples of points of `S`, with
the same metric.  Then every nearly symmetric path on `S` is carried to one on `S'` that is the
complex structure elsewhere, continuously, and every nearly symmetric path on `S'` comes from one.

## Main definitions and results

* `SharedLemmasB.IsFilling e G V V' g g'`: the relation of the data, for the map `e` of the surfaces
  and the map `G` of the tuples of points.
* `SharedLemmasB.CarriesPath G J J'`: the derivative of `G` carries the path `J` to the path `J'`.
* `SharedLemmasB.IsFilling.isNearlySymmetricPathFor_push`, `_pull`: the two maps of paths.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace SharedLemmasB

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}

/-- The data `(V', g')` on the surface `S'` *fill* the data `(V, g)` on the surface `S`, for the map
`e` of `S` into `S'` and the map `G` of the tuples of points: `e` is a biholomorphism of `S` onto an
open part of `S'`; a tuple of points of `S'` is outside the open set `V'`, where nearly symmetric
structures are the complex structure, exactly when it is the image of a tuple outside `V`; and the
metrics agree at the points of these tuples. -/
structure IsFilling (e : OpenPartialHomeomorph S S')
    (G : SymmetricProductSpace S d → SymmetricProductSpace S' d')
    (V : Set (SymmetricProductSpace S d)) (V' : Set (SymmetricProductSpace S' d'))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop where
  /-- The map is defined on the whole surface. -/
  source_eq : e.source = univ
  /-- The map is holomorphic. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source
  /-- Its inverse is holomorphic. -/
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target
  /-- The map of tuples moves their points by the map of the surfaces. -/
  points_map : ∀ x, points (G x) = (points x).map e
  /-- The structures are free at the same tuples. -/
  image_compl : G '' Vᶜ = V'ᶜ
  /-- The metrics agree at the points of these tuples. -/
  inner_eq : ∀ x ∉ V, ∀ p ∈ points x, ∀ v w : ℂ,
    g'.inner (e p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p w) =
      g.inner p v w

/-- The derivative of the map `G` of tuples carries the path `J` to the path `J'`, for
`0 ≤ s ≤ 1`. -/
def CarriesPath (G : SymmetricProductSpace S d → SymmetricProductSpace S' d')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x) (v : Fin d → ℂ),
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) G x (J s x v) =
      J' s (G x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) G x v)

/-- The field of endomorphisms that a partial homeomorphism of surfaces carries `F` to, continued by
the complex structure. -/
def pushField (e : OpenPartialHomeomorph S S')
    (F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  Stab.pushPath (Stab.mapPoints d e) (complexStructurePath _) (constantPath F) 0

variable {e : OpenPartialHomeomorph S S'} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}

namespace IsFilling

section Tuples

variable {V' : Set (SymmetricProductSpace S' d)}
  (h : IsFilling e (Stab.mapPoints d e) V V' g g')

include h

omit [Nonempty S] [Nonempty S'] in
/-- Every tuple has an image. -/
theorem mem_source (x : SymmetricProductSpace S d) : x ∈ (Stab.mapPoints d e).source :=
  fun _ _ => h.source_eq ▸ mem_univ _

omit [Nonempty S] [Nonempty S'] in
/-- The image of a tuple lies in the new open set exactly when the tuple lies in the old one. -/
theorem mapPoints_mem_iff (x : SymmetricProductSpace S d) :
    Stab.mapPoints d e x ∈ V' ↔ x ∈ V := by
  rw [← not_iff_not, ← mem_compl_iff, ← h.image_compl]
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  exact (Stab.mapPoints d e).injOn (h.mem_source y) (h.mem_source x) he ▸ hy

omit [Nonempty S] [Nonempty S'] in
/-- The tuples that are no images lie in the new open set. -/
theorem mem_of_notMem_target {y : SymmetricProductSpace S' d}
    (hy : y ∉ (Stab.mapPoints d e).target) : y ∈ V' := by
  by_contra hyV
  obtain ⟨x, -, rfl⟩ := h.image_compl.ge hyV
  exact hy ((Stab.mapPoints d e).map_source (h.mem_source x))

omit [Nonempty S] [Nonempty S'] in
/-- The map of the surfaces is analytic, both ways. -/
theorem contMDiffOn_omega :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source
      h.mdifferentiableOn,
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_target
      h.mdifferentiableOn_symm⟩

/-- The map of tuples is smooth, both ways, and holomorphic. -/
theorem mapPoints_smooth :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (Stab.mapPoints d e)
        (Stab.mapPoints d e).source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (Stab.mapPoints d e).symm
        (Stab.mapPoints d e).target ∧
      MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Stab.mapPoints d e)
        (Stab.mapPoints d e).source := by
  obtain ⟨he, hes⟩ := h.contMDiffOn_omega
  exact ⟨Stab.contMDiffOn_mapPoints_real he hes, Stab.contMDiffOn_mapPoints_symm_real he hes,
    (Stab.contMDiffOn_mapPoints he hes).mdifferentiableOn (by simp)⟩

/-- The map of tuples is differentiable, both ways. -/
theorem mdifferentiable_mapPoints :
    (Stab.mapPoints d e).MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
  ⟨h.mapPoints_smooth.1.mdifferentiableOn (by simp),
    h.mapPoints_smooth.2.1.mdifferentiableOn (by simp)⟩

/-- **Paths carried to each other are nearly symmetric together**, if the second one is the complex
structure at the tuples that are no images. -/
theorem isNearlySymmetricPathFor_iff
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hac' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hJ : CarriesPath (Stab.mapPoints d e) J J')
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∉ (Stab.mapPoints d e).target, ∀ v : Fin d → ℂ,
      J' s y v = Complex.I • v) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' := by
  obtain ⟨he, hes⟩ := h.contMDiffOn_omega
  set Φ := Stab.mapPoints d e
  have hb := fun x => Stab.bijective_mfderiv_mapPoints he hes (h.mem_source x)
  have hI := fun x v => Stab.mfderiv_mapPoints_smul_I he hes (h.mem_source x) v
  have hb₁ := fun x => Stab.bijective_mfderiv e he hes (h.source_eq ▸ mem_univ x)
  have hI₁ := fun x (v : ℂ) => Stab.mfderiv_mul_I e he (h.source_eq ▸ mem_univ x) v
  -- the forms of the two metrics
  have hsum : ∀ r : Fin d → S, SymmetricProductSpace.mk r ∉ V → ∀ a b : Fin d → ℂ,
      ∑ k, g'.inner (e (r k))
          (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (a k)) : ℂ)
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (b k)) =
        ∑ k, g.inner (r k) (Complex.I * a k : ℂ) (b k) := fun r hr a b =>
    Finset.sum_congr rfl fun k _ => by
      rw [← h.inner_eq _ hr _ (mem_points_mk.2 ⟨k, rfl⟩)]
      exact congrArg (fun z : ℂ => g'.inner (e (r k)) z _) (hI₁ (r k) (a k)).symm
  have hmk : ∀ r : Fin d → S, Φ (SymmetricProductSpace.mk r) = SymmetricProductSpace.mk (e ∘ r) :=
    fun r => map_mk e r
  have hde := fun r : Fin d → S =>
    Stab.mkDeriv_map he hes (r := r) fun k => h.source_eq ▸ mem_univ _
  -- the pairs of tangent vectors that the condition is about
  have hrel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (r : Fin d → S) (a b : Fin d → ℂ),
      mkDeriv (e ∘ r) (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (b k))) =
          J' s (SymmetricProductSpace.mk (e ∘ r)) (mkDeriv (e ∘ r)
            fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (a k))) ↔
        mkDeriv r b = J s (SymmetricProductSpace.mk r) (mkDeriv r a) := fun s hs r a b => by
    rw [hde, hde, ← hmk]
    exact ((hJ s hs (SymmetricProductSpace.mk r) (mkDeriv r a)).symm ▸ (hb _).1.eq_iff)
  refine ⟨fun ⟨_, hV, ht⟩ => ⟨hac', fun s hs y hy v => ?_, fun s hs p hp v w hv hw => ?_⟩,
    fun ⟨_, hV, ht⟩ => ⟨hac, fun s hs x hx v => (hb x).1 ?_, fun s hs r hr v w hv hw => ?_⟩⟩
  · by_cases hyt : y ∈ Φ.target
    · obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, Φ.right_inv hyt⟩
      obtain ⟨w, rfl⟩ := (hb x).2 v
      exact (hJ s hs x w).symm.trans
        ((congrArg _ (hV s hs x ((h.mapPoints_mem_iff x).1 hy) w)).trans (hI x w))
    · exact hout s hs y hyt v
  · obtain ⟨x, hx, hxp⟩ := h.image_compl.ge hp
    obtain ⟨q, rfl⟩ := mk_surjective x
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 ((hmk q).symm.trans hxp)
    have hr : SymmetricProductSpace.mk (q ∘ σ) ∉ V :=
      (mk_eq_mk_iff q (q ∘ σ)).2 ⟨σ, rfl⟩ ▸ hx
    set r := q ∘ σ
    change mkDeriv (e ∘ r) w = J' s (SymmetricProductSpace.mk (e ∘ r)) (mkDeriv (e ∘ r) v) at hw
    choose a ha using fun k => (hb₁ (r k)).2 (v k)
    choose b hb using fun k => (hb₁ (r k)).2 (w k)
    obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (a k))) = v := funext ha
    obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (b k))) = w := funext hb
    refine lt_of_lt_of_eq (ht s hs r hr a b (fun h0 => hv <| funext fun k => ?_)
      ((hrel s hs r a b).1 hw)) (hsum r hr a b).symm
    rw [h0]
    exact map_zero _
  · exact (hJ s hs x v).trans
      ((hV s hs _ ((h.mapPoints_mem_iff x).2 hx) _).trans (hI x v).symm)
  · exact lt_of_lt_of_eq (ht s hs (e ∘ r) (hmk r ▸ fun hm => hr ((h.mapPoints_mem_iff _).1 hm)) _ _
      (fun h0 => hv <| funext fun k => (hb₁ (r k)).1 ((congrFun h0 k).trans (map_zero _).symm))
      ((hrel s hs r v w).2 hw)) (hsum r hr v w)

/-- A path and the carried one. -/
theorem carriesPath_push (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    CarriesPath (Stab.mapPoints d e) J (mapFields (pushField e) J) := fun s _ x v =>
  Stab.mfderiv_apply_pushPath (c := complexStructurePath _) (J := J) h.mdifferentiable_mapPoints s
    (h.mem_source x) v

/-- A path and the one carried back. -/
theorem carriesPath_pull (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    CarriesPath (Stab.mapPoints d e) (mapFields (pushField e.symm) J) J := fun s _ x v =>
  (FarFloer.Transfer.intertwinesOn_pushPath (J := J) h.mdifferentiable_mapPoints.symm
    (complexStructurePath _)).symm h.mdifferentiable_mapPoints.symm s x (h.mem_source x) v

/-- A field carried from one that is the complex structure on the old open set is the complex
structure on the new one. -/
theorem pushField_of_mem {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hF : ∀ x ∈ V, ∀ v : Fin d → ℂ, F x v = Complex.I • v) {y : SymmetricProductSpace S' d}
    (hy : y ∈ V') (v : Fin d → ℂ) : pushField e F y v = Complex.I • v :=
  Stab.pushPath_apply_of_eq_I (s := 0) (J := constantPath F) h.mapPoints_smooth.2.2
    h.mdifferentiable_mapPoints (fun hyt => hF _ ((h.mapPoints_mem_iff _).1 (by
      rwa [(Stab.mapPoints d e).right_inv hyt]))) v

/-- The complex structure is carried to the complex structure. -/
theorem pushField_complexStructure :
    pushField e (complexStructure (d := d) (SymmetricProductSpace S d)) = complexStructure _ :=
  funext fun y => ContinuousLinearMap.ext fun v =>
    Stab.pushPath_apply_of_eq_I (s := 0) (J := constantPath (complexStructure _)) (y := y)
      h.mapPoints_smooth.2.2 h.mdifferentiable_mapPoints (fun _ _ => rfl) v

/-- Carried back, a carried field is the field. -/
theorem pushField_symm_pushField
    (F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    pushField e.symm (pushField e F) = F :=
  funext fun x => Stab.pushPath_symm_pushPath (J := constantPath F) (c := complexStructurePath _)
    h.mdifferentiable_mapPoints (complexStructurePath _) 0 (h.mem_source x)

/-- A nearly symmetric path is the one carried from any path that is carried to it. -/
theorem eqOn_of_carriesPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J')
    (hJ : CarriesPath (Stab.mapPoints d e) J J') :
    EqOn J' (mapFields (pushField e) J) (Icc 0 1) := fun s hs => funext fun y => by
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hy : y ∈ (Stab.mapPoints d e).target
  · obtain ⟨x, rfl⟩ : ∃ x, Stab.mapPoints d e x = y := ⟨_, (Stab.mapPoints d e).right_inv hy⟩
    obtain ⟨w, rfl⟩ := (Stab.bijective_mfderiv_mapPoints h.contMDiffOn_omega.1
      h.contMDiffOn_omega.2 (h.mem_source x)).2 v
    exact (hJ s hs x w).symm.trans (h.carriesPath_push J s hs x w)
  · rw [hJ'.2.1 s hs y (h.mem_of_notMem_target hy) v]
    exact (congrArg (fun F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => F v)
      (Stab.pushPath_of_notMem (J := J) (s := s) (c := complexStructurePath _) hy)).symm

variable (hV' : IsOpen V')

include hV' in
/-- **A nearly symmetric path is carried to one.** -/
theorem isNearlySymmetricPathFor_push
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' (mapFields (pushField e) J) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V', ∀ v : Fin d → ℂ,
      mapFields (pushField e) J s y v = Complex.I • v := fun s hs y hy v =>
    h.pushField_of_mem (hJ.2.1 s hs) hy v
  refine (h.isNearlySymmetricPathFor_iff hJ.1 ?_ (h.carriesPath_push J) fun s hs y hy v =>
    hI s hs y (h.mem_of_notMem_target hy) v).1 hJ
  exact Stab.isAlmostComplexPath_pushPath h.mapPoints_smooth.1 h.mapPoints_smooth.2.1
    ComplexStructurePath.isAlmostComplexPath_smul_I hV'
    (fun y => or_iff_not_imp_left.2 h.mem_of_notMem_target) hJ.1
    fun s hs y hy => ContinuousLinearMap.ext fun v => hI s hs y hy v

/-- **A nearly symmetric path is carried back to one.** -/
theorem isNearlySymmetricPathFor_pull
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (mapFields (pushField e.symm) J) := by
  refine (h.isNearlySymmetricPathFor_iff ?_ hJ.1 (h.carriesPath_pull J) fun s hs y hy v =>
    hJ.2.1 s hs y (h.mem_of_notMem_target hy) v).2 hJ
  exact Stab.isAlmostComplexPath_pushPath (Φ := (Stab.mapPoints d e).symm)
    h.mapPoints_smooth.2.1 h.mapPoints_smooth.1 ComplexStructurePath.isAlmostComplexPath_smul_I
    isOpen_empty (fun x => Or.inl (h.mem_source x)) hJ.1 fun s hs y hy => hy.elim

include hV' in
/-- Carrying nearly symmetric paths is continuous. -/
theorem continuousOn_push : ContinuousOn (mapFields (pushField e))
    {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} :=
  FarFloer.Sutured.continuousOn_pushPath (Stab.mapPoints d e) hV'
    (fun _ => or_iff_not_imp_left.2 h.mem_of_notMem_target) (fun _ hJ => hJ.1)
    (fun _ hJ s hs _ hy => ContinuousLinearMap.ext fun v =>
      h.pushField_of_mem (hJ.2.1 s hs) hy v) h.mapPoints_smooth.1 h.mapPoints_smooth.2.1

/-- Carrying nearly symmetric paths back is continuous. -/
theorem continuousOn_pull : ContinuousOn (mapFields (pushField e.symm))
    {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J} :=
  FarFloer.Sutured.continuousOn_pushPath (Stab.mapPoints d e).symm isOpen_empty
    (fun x => Or.inl (h.mem_source x)) (fun _ hJ => hJ.1) (fun _ _ _ _ _ hy => hy.elim)
    h.mapPoints_smooth.2.1 h.mapPoints_smooth.1

end Tuples

end IsFilling

end SharedLemmasB
