/-
Near paths of almost complex structures are joined by paths near them.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Generic
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram

/-!
# Joinings of near paths

Let the surface vary in a trivialised family.  Two nearly symmetric paths over one surface near the
base that are close to a given path of the base are the ends of a smooth family of nearly symmetric
paths that are all close to the given path, where closeness does not depend on the surface.

## Main definitions

* `RefinedNotions.SignedNaturality.pathBetween`: the paths on the way.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_forall_exists_isPathJoining`: the joinings.
* `RefinedNotions.SignedNaturality.exists_nhds_joining`: the joinings over marked surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
open FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.Continuation (IsPathJoining)

noncomputable section

namespace RefinedNotions.SignedNaturality

section Between

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {c : ℝ} {J J' : EndomorphismPath 𝓘(ℝ, E) X}

/-- The path on the way from `J` to `J'` where the latter has the weight `c`: with
`N = c (J' - J) + 2 J` it is `N J N⁻¹`. -/
def pathBetween (c : ℝ) (J J' : EndomorphismPath 𝓘(ℝ, E) X) : EndomorphismPath 𝓘(ℝ, E) X :=
  blendPath c J J J' J J

/-- The first two arguments of a blended path do not matter if they are equal. -/
theorem pathBetween_eq (K : EndomorphismPath 𝓘(ℝ, E) X) :
    pathBetween c J J' = blendPath c K K J' J J :=
  funext₂ fun s x => congrArg (fun N : E →L[ℝ] E => deformStructure N 0 (endAt J s x)) <| by
    simp [blendDiff]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The way starts at the first path. -/
theorem pathBetween_zero (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pathBetween 0 J J' s = J s :=
  funext fun x => by
    have h : endAt J s x * endAt J s x = -1 := ContinuousLinearMap.ext (hJ.1 s hs x)
    exact blendStructure_zero (R := E →L[ℝ] E) h h (isUnit_add_self h)

/-- The way ends at the second path. -/
theorem pathBetween_one (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, E) J') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hN : ∀ x, IsUnit (endAt J' s x + endAt J s x)) : pathBetween 1 J J' s = J' s :=
  funext fun x =>
    blendStructure_one (R := E →L[ℝ] E) (ContinuousLinearMap.ext (hJ'.1 s hs x))
      (ContinuousLinearMap.ext (hJ.1 s hs x)) (hN x)

/-- Where the two paths agree all paths on the way do. -/
theorem pathBetween_apply_of_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : X} (h : J' s x = J s x) : pathBetween c J J' s x = J s x :=
  blendStructure_of_eq (R := E →L[ℝ] E) rfl h
    (isUnit_add_self (ContinuousLinearMap.ext (hJ.1 s hs x)))

variable [FiniteDimensional ℝ E] (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
  (hJ' : IsAlmostComplexPath 𝓘(ℝ, E) J')
include hJ hJ'

/-- The paths on the way are smooth in the weight. -/
theorem contDiffOn_coefficients_pathBetween {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hN : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt (blendSum (ρ t) J J J' J J) s x)) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × E) => coefficients (pathBetween (ρ b.1) J J') x₀ b.2)
      (univ ×ˢ PathSpace.chartDomain E x₀) :=
  have h := contDiffOn_coefficients hJ.2 x₀
  contDiffOn_coefficients_blendPath (Λ := univ) (I := fun _ => J) hρ.contDiffOn h h
    (contDiffOn_coefficients hJ'.2 x₀) h (h.comp contDiff_snd.contDiffOn fun _ hb => hb.2)
    fun t _ => hN t

/-- The paths on the way are almost complex. -/
theorem isAlmostComplexPath_pathBetween
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt (blendSum c J J J' J J) s x)) :
    IsAlmostComplexPath 𝓘(ℝ, E) (pathBetween c J J') := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs x v => ?_) fun x₀ => ?_
  · have h : endAt (pathBetween c J J') s x * endAt (pathBetween c J J') s x = -1 :=
      endAt_blendPath_mul_self (ContinuousLinearMap.ext (hJ.1 s hs x)) (hN s hs x)
    exact DFunLike.congr_fun h v
  · exact (contDiffOn_coefficients_pathBetween hJ hJ' (ρ := fun _ => c) contDiff_const
      (fun _ => hN) x₀).comp (f := fun b : ℝ × E => ((0 : ℝ), b))
        (contDiff_prodMk_right 0).contDiffOn fun b hb => ⟨mem_univ _, hb⟩

end Between

section Pullback

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

variable (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S' d)

/-- The derivative of a diffeomorphism of symmetric products at a tuple. -/
abbrev derivUnit (x : SymmetricProductSpace S d) : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
  ContinuousLinearEquiv.toUnit (Φ.mfderivToContinuousLinearEquiv (by simp) x)

/-- The endomorphisms of a carried path are conjugate to those of the path. -/
theorem endAt_eq_conj (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) (s : ℝ)
    (x : SymmetricProductSpace S d) : endAt J s (Φ x) =
      ↑(derivUnit Φ x) * endAt (pullbackPath Φ J) s x * ↑(derivUnit Φ x)⁻¹ := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  exact ContinuousLinearMap.ext fun v => (intertwines_pullbackPath Φ J s x v).symm

variable (J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))

/-- The endomorphisms that define the way are invertible if those of the carried way are. -/
theorem isUnit_blendSum_of_pullbackPath {c : ℝ}
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) {s : ℝ}
    (h : ∀ x, IsUnit (endAt (blendSum c K K (pullbackPath Φ J') (pullbackPath Φ J)
      (pullbackPath Φ J)) s x)) (x : SymmetricProductSpace S' d) :
    IsUnit (endAt (blendSum c J J J' J J) s x) := by
  obtain ⟨x, rfl⟩ : ∃ y, Φ y = x := Φ.surjective x
  set u := derivUnit Φ x
  have e : endAt (blendSum c J J J' J J) s (Φ x) = ↑u * endAt (blendSum c K K (pullbackPath Φ J')
      (pullbackPath Φ J) (pullbackPath Φ J)) s x * ↑u⁻¹ := by
    show blendDiff c (endAt J s (Φ x)) (endAt J s (Φ x)) (endAt J' s (Φ x)) (endAt J s (Φ x)) +
      (endAt J s (Φ x) + endAt J s (Φ x)) = ↑u * (blendDiff c (endAt K s x) (endAt K s x) _ _ +
        (_ + _)) * ↑u⁻¹
    rw [endAt_eq_conj Φ J, endAt_eq_conj Φ J', blendDiff_conj, mul_add, add_mul, mul_add, add_mul]
    simp only [blendDiff, sub_self]
    rfl
  rw [e]
  exact (u.isUnit.mul (h x)).mul u⁻¹.isUnit

/-- The paths on the way are carried along. -/
theorem pullbackPath_pathBetween (c : ℝ) : pullbackPath Φ (pathBetween c J J') =
    pathBetween c (pullbackPath Φ J) (pullbackPath Φ J') := by
  refine (eq_pullbackPath fun s x v => ?_).symm
  set u := derivUnit Φ x
  have key : endAt (pathBetween c J J') s (Φ x) * ↑u =
      ↑u * endAt (pathBetween c (pullbackPath Φ J) (pullbackPath Φ J')) s x := by
    rw [← Units.eq_mul_inv_iff_mul_eq]
    refine Eq.trans ?_ (blendStructure_conj u)
    rw [← endAt_eq_conj Φ J, ← endAt_eq_conj Φ J']
    rfl
  exact (ContinuousLinearMap.ext_iff.1 key v).symm

end Pullback

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {V W O : Set (SymmetricProductSpace S d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The paths on the way stay near the limit.**  If nearly symmetric paths `J` and `J'` of nearby
surfaces tend, pulled back, to a path of the base, so do the paths on the way, whatever the weights
are, and eventually these are nearly symmetric and lead to `J'`. -/
theorem tendsto_pullbackPath_pathBetween (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) {ι : Type*} {l : Filter ι}
    {τ : ι → P} (hτU : ∀ i, τ i ∈ U) (hτ : Tendsto τ l (𝓝 a₀))
    {J J' : ∀ i, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ i)) d)}
    (hJ : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ i) '' V) (g' (τ i)) (J i))
    (hJ' : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ i) '' V) (g' (τ i)) (J' i))
    (hlim : Tendsto (fun i => pullbackPath (Φ (τ i)) (J i)) l (𝓝 J₀))
    (hlim' : Tendsto (fun i => pullbackPath (Φ (τ i)) (J' i)) l (𝓝 J₀)) {b : ι → ℝ}
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => pullbackPath (Φ (τ i)) (pathBetween (b i) (J i) (J' i))) l (𝓝 J₀) ∧
      ∀ᶠ i in l, (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit
        (endAt (blendSum (b i) (J i) (J i) (J' i) (J i) (J i)) s x)) ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ i) '' V) (g' (τ i))
          (pathBetween (b i) (J i) (J' i)) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hac : ∀ {i} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ i)) d)},
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J →
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (pullbackPath (Φ (τ i)) J) := fun {i J} h =>
    isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ (τ i)) J).symm h
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt J₀ s x * endAt J₀ s x = -1 := fun s hs x =>
    ContinuousLinearMap.ext (hJ₀.1.1 s hs x)
  have hc : ∀ x₀, ContDiffOn ℝ ∞ (coefficients J₀ x₀) (PathSpace.chartDomain (Fin d → ℂ) x₀) :=
    contDiffOn_coefficients hJ₀.1.2
  have hcJ := fun i => contDiffOn_coefficients (hac (hJ i).1).2
  have hcJ' := fun i => contDiffOn_coefficients (hac (hJ' i).1).2
  have key : Tendsto (fun i => pullbackPath (Φ (τ i)) (pathBetween (b i) (J i) (J' i))) l (𝓝 J₀) :=
    (tendsto_blendPath hb hc hc hcJ' hcJ hcJ hlim' hlim hlim
      (fun s hs x => isUnit_add_self (hsq s hs x)) hsq hsq).congr fun i =>
        (pathBetween_eq J₀).symm.trans (pullbackPath_pathBetween _ _ _ _).symm
  have hunit := eventually_isUnit_blendSum hb hc hc hcJ' hcJ hcJ hlim' hlim hlim fun s hs x =>
    isUnit_add_self (hsq s hs x)
  have hN : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (endAt (blendSum (b i) (J i) (J i) (J' i) (J i) (J i)) s x) :=
    hunit.mono fun i hi s hs =>
      isUnit_blendSum_of_pullbackPath (Φ (τ i)) (J i) (J' i) J₀ (hi s hs)
  have hV' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V,
      pullbackPath (Φ (τ i)) (pathBetween (b i) (J i) (J' i)) s x =
        pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x := by
    intro i s hs x hx
    have hm := mem_image_of_mem (Φ (τ i)) hx
    have hJx : J i s (Φ (τ i) x) = complexStructurePath (SymmetricProductSpace (T (τ i)) d) s _ :=
      ContinuousLinearMap.ext ((hJ i).2.1 s hs _ hm)
    have hJx' : J' i s (Φ (τ i) x) = complexStructurePath (SymmetricProductSpace (T (τ i)) d) s _ :=
      ContinuousLinearMap.ext ((hJ' i).2.1 s hs _ hm)
    have h := (pathBetween_apply_of_eq (c := b i) (hJ i).1 hs (hJx'.trans hJx.symm)).trans hJx
    refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ (τ i)) x ?_
    rw [intertwines_pullbackPath _ _ s x v, intertwines_pullbackPath _ _ s x v, h]
  refine ⟨key, ?_⟩
  filter_upwards [hN, eventually_isNearlySymmetricPathFor_carried hF hWV hV hdiag hJ₀ hτ key
    (hN.mono fun i hi => hac (isAlmostComplexPath_pathBetween (hJ i).1 (hJ' i).1 hi))
    (.of_forall hV')] with i hi hi'
  have h := hi' (g' (τ i)) (hF.area_eq (τ i) (hτU i))
  rw [pullbackPath_symm_pullbackPath] at h
  exact ⟨hi, h⟩

variable {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- **Joinings of near paths.**  Nearly symmetric paths over one surface near the base that are
close to the path `J₀` of the base are joined by nearly symmetric paths in a given neighbourhood. -/
theorem exists_nhds_forall_exists_isPathJoining (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (hWV : W ⊆ V) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) (hO : O ∈ 𝓝 J₀) :
    ∃ O' ∈ 𝓝 J₀, ∀ᶠ a in 𝓝 a₀,
      ∀ J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) J →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) J' →
        pullbackPath (Φ a) J ∈ O' → pullbackPath (Φ a) J' ∈ O' →
        ∃ K, IsPathJoining K J J' 1 ∧ ∀ t,
          IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) (K t) ∧
            pullbackPath (Φ a) (K t) ∈ O := by
  let ι := {q : Σ a, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d) ×
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d) × ℝ //
    q.1 ∈ U ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ q.1 '' V) (g' q.1) q.2.1 ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ q.1 '' V) (g' q.1) q.2.2.1 ∧
      q.2.2.2 ∈ Icc (0 : ℝ) 1}
  let F : ι → P × EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) ×
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun q =>
    (q.1.1, pullbackPath (Φ q.1.1) q.1.2.1, pullbackPath (Φ q.1.1) q.1.2.2.1)
  have hlim : Tendsto F (comap F (𝓝 a₀ ×ˢ 𝓝 J₀ ×ˢ 𝓝 J₀)) _ := tendsto_comap
  obtain ⟨key, hev⟩ := tendsto_pullbackPath_pathBetween hF hWV hV hdiag hJ₀ (ι := ι)
    (τ := fun q => q.1.1) (fun q => q.2.1) (tendsto_fst.comp hlim) (J := fun q => q.1.2.1)
    (J' := fun q => q.1.2.2.1) (fun q => q.2.2.1) (fun q => q.2.2.2.1)
    ((tendsto_fst.comp tendsto_snd).comp hlim) ((tendsto_snd.comp tendsto_snd).comp hlim)
    (b := fun q => q.1.2.2.2) fun q => q.2.2.2.2
  obtain ⟨B, hB, hBN⟩ := mem_comap.1 ((key.eventually hO).and hev)
  obtain ⟨Z, hZ, M, hM, hZM⟩ := mem_prod_iff.1 hB
  obtain ⟨M₁, hM₁, M₂, hM₂, hM⟩ := mem_prod_iff.1 hM
  refine ⟨O ∩ (M₁ ∩ M₂), inter_mem hO (inter_mem hM₁ hM₂), ?_⟩
  filter_upwards [hZ, hF.isOpen_params.mem_nhds hF.base_mem] with a ha haU J J' hJ hJ' hJO hJO'
  have H : ∀ c ∈ Icc (0 : ℝ) 1, pullbackPath (Φ a) (pathBetween c J J') ∈ O ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt (blendSum c J J J' J J) s x)) ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) (pathBetween c J J') :=
    fun c hc => @hBN ⟨⟨a, J, J', c⟩, haU, hJ, hJ', hc⟩ (hZM ⟨ha, hM ⟨hJO.2.1, hJO'.2.2⟩⟩)
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2)
  have hρ : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  classical
  let K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d) := fun t =>
    if t ≤ -1 then J else if 1 ≤ t then J' else pathBetween (ρ t) J J'
  have hbot : ∀ t ≤ -1, K t = J := fun t ht => if_pos ht
  have htop : ∀ t, 1 ≤ t → K t = J' := fun t ht =>
    (if_neg (by linarith)).trans (if_pos ht)
  have hmid : ∀ t, ¬ t ≤ -1 → ¬ 1 ≤ t → K t = pathBetween (ρ t) J J' := fun t h h' =>
    (if_neg h).trans (if_neg h')
  have hK : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) (K t) ∧
      pullbackPath (Φ a) (K t) ∈ O := fun t => by
    by_cases h : t ≤ -1
    · exact hbot t h ▸ ⟨hJ, hJO.1⟩
    by_cases h' : 1 ≤ t
    · exact htop t h' ▸ ⟨hJ', hJO'.1⟩
    · exact hmid t h h' ▸ ⟨(H _ (hρ t)).2.2, (H _ (hρ t)).1⟩
  refine ⟨K, ⟨fun t => (hK t).1.1, hbot, htop, fun x₀ => ?_⟩, hK⟩
  refine (contDiffOn_coefficients_pathBetween hJ.1 hJ'.1 (ρ := ρ)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun t => (H _ (hρ t)).2.1) x₀).congr
      fun b hb => congrArg (fun F => coefficients (fun _ => F) x₀ b.2) (?_ : K b.1 b.2.1 = _)
  by_cases h : b.1 ≤ -1
  · have h0 : ρ b.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hbot _ h, h0, pathBetween_zero hJ.1 hb.2.1]
  by_cases h' : 1 ≤ b.1
  · have h1 : ρ b.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [htop _ h', h1, pathBetween_one hJ.1 hJ'.1 hb.2.1 fun x => ?_]
    have h : IsUnit (blendDiff 1 (endAt J b.2.1 x) (endAt J b.2.1 x) (endAt J' b.2.1 x)
      (endAt J b.2.1 x) + (endAt J b.2.1 x + endAt J b.2.1 x)) :=
        (H 1 ⟨zero_le_one, le_rfl⟩).2.1 _ hb.2.1 x
    rwa [blendDiff, sub_self, zero_smul, one_smul, zero_add, sub_add_add_cancel] at h
  · rw [hmid _ h h']

end Family

section Marked

variable {D : PointedDiagram} {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {τ : ℝ → ℝ}
  {W : Set (SymmetricProductSpace (c 0).Carrier D.d)}
  {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (c (τ a)).Carrier D.d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c 0).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c (τ a)).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d)}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d))}

/-- The area forms of the data over two marked surfaces correspond. -/
theorem metric_markedData_trans (A : AnalyticData D) (X Y : MarkedSurface D.Surface)
    (x : X.Carrier) (v w : ℂ) : (markedData Y A).metric.inner (X.map.symm.trans Y.map x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map.symm.trans Y.map) x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map.symm.trans Y.map) x w) =
      (markedData X A).metric.inner x (Complex.I * v) w := by
  obtain ⟨p, rfl⟩ : ∃ p, X.map p = x := X.map.surjective x
  have hcomp : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map.symm.trans Y.map) (X.map p)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map p u)) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map p u := fun u => by
    have h1 := mfderiv_comp p (((X.map.symm.trans Y.map).contMDiff (X.map p)).mdifferentiableAt
      (by simp)) ((X.map.contMDiff p).mdifferentiableAt (by simp))
    have h2 : X.map.symm.trans Y.map ∘ X.map = Y.map :=
      funext fun q => congrArg Y.map (X.map.symm_apply_apply q)
    rw [h2] at h1
    exact (ContinuousLinearMap.ext_iff.1 h1 u).symm
  obtain ⟨v, rfl⟩ := ModuliTransport.mfderiv_surjective X.map p v
  obtain ⟨w, rfl⟩ := ModuliTransport.mfderiv_surjective X.map p w
  have key : ∀ (y : Y.Carrier) (_ : y = Y.map p) (u u' : ℂ),
      (markedData Y A).metric.inner y u u' = (markedData Y A).metric.inner (Y.map p) u u' := by
    rintro _ rfl u u'
    rfl
  refine (key _ (congrArg Y.map (X.map.symm_apply_apply p)) _ _).trans ?_
  rw [hcomp v, hcomp w]
  exact (metric_markedData Y A p v w).trans (metric_markedData X A p v w).symm

/-- **Joinings of near paths over marked surfaces.**  Paths of the data over one marked surface of a
curve, near the time zero, that are close to a path `P` of the data at the time zero are joined by
paths of the data in a given neighbourhood. -/
theorem exists_nhds_joining (hW : W ⊆ symmetricHomeomorph (c 0).map '' A.nearDiagonal)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 W)
    (hP : (markedData (c 0) A).IsPath P) (hO : O ∈ 𝓝 P) :
    ∃ O' ∈ 𝓝 P, ∀ᶠ a in 𝓝 0,
      ∀ q q' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace (c (τ a)).Carrier D.d),
        (markedData (c (τ a)) A).IsPath q → (markedData (c (τ a)) A).IsPath q' →
        pullbackPath (Φ a) q ∈ O' → pullbackPath (Φ a) q' ∈ O' →
        ∃ K, IsPathJoining K q q' 1 ∧ ∀ t,
          (markedData (c (τ a)) A).IsPath (K t) ∧ pullbackPath (Φ a) (K t) ∈ O := by
  have : CompactSpace (c 0).Carrier := (markedDiagram D (c 0)).isOfType.compactSpace
  rw [← nearDiagonal_markedData] at hW
  have hF' : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric
      (fun a => (markedData (c (τ a)) A).metric) univ 0 W :=
    { hF with
      invariant := fun a _ => (markedData (c (τ a)) A).toNearlySymmetricData.metric_mul_I
      area_eq := fun a _ => metric_markedData_trans A (c 0) (c (τ a)) }
  have hV : ∀ a, Φ a '' (markedData (c 0) A).nearDiagonal =
      (markedData (c (τ a)) A).nearDiagonal := fun a => by
    refine (hF.isInducedOff hW (mem_univ a)).image_eq.trans ?_
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_image_marking A.nearDiagonal (c 0) (c (τ a))
  have h := exists_nhds_forall_exists_isPathJoining hF' hW
    (markedData (c 0) A).toNearlySymmetricData.isOpen_nearDiagonal
    (markedData (c 0) A).toNearlySymmetricData.diagonal_subset hP hO
  obtain ⟨O', hO', h⟩ := h
  refine ⟨O', hO', h.mono fun a ha q q' hq hq' => ?_⟩
  have h := ha q q'
  rw [hV] at h
  exact h hq hq'

end Marked

end RefinedNotions.SignedNaturality

end
