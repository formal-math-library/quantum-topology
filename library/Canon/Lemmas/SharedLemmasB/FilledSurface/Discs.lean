/-
Holomorphic discs on a Riemann surface and on a larger one that it lies in.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.SharedLemmasB.FilledSurface.GenericPaths
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedOrbits
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# Holomorphic discs on a filled surface

For data on a Riemann surface and on a larger one that fill each other, with tori that correspond
and a connected outside, the rigid discs of the larger surface that avoid a point outside are the
images of the rigid discs of the smaller one.

## Main results

* `SharedLemmasB.FilledDiscs.exists_perm_of_torus_eq`: families of disjoint sets with one torus.
* `SharedLemmasB.FilledDiscs.exists_orbits_equiv`: orbits correspond when discs do.
* `SharedLemmasB.IsFilling.bijOn_comp_tupleMap`: the correspondence of the discs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace SharedLemmasB

namespace FilledDiscs

/-- **Families of disjoint non-empty sets with one torus differ by a numbering.** -/
theorem exists_perm_of_torus_eq {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
    (ha : ∀ i, (a i).Nonempty) (hb : ∀ i, (b i).Nonempty)
    (hda : Pairwise (Function.onFun Disjoint a)) (hdb : Pairwise (Function.onFun Disjoint b))
    (h : torus a = torus b) : ∃ σ : Equiv.Perm (Fin d), ∀ i, a i = b (σ i) := by
  classical
  have hmem : ∀ {a b : Fin d → Set S}, torus a = torus b → ∀ p : Fin d → S, (∀ k, p k ∈ a k) →
      ∃ σ : Equiv.Perm (Fin d), ∀ k, p k ∈ b (σ k) := fun {a b} h p hp => by
    obtain ⟨q, hq, he⟩ := h.le ⟨p, hp, rfl⟩
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 he
    exact ⟨σ, fun k => hq (σ k)⟩
  have key : ∀ {a b : Fin d → Set S}, (∀ i, (a i).Nonempty) → (∀ i, (b i).Nonempty) →
      Pairwise (Function.onFun Disjoint a) → torus a = torus b → ∀ i, ∃ j, a i ⊆ b j := by
    intro a b ha hb hda h i
    choose p hp using ha
    obtain ⟨σ, hσ⟩ := hmem h p hp
    refine ⟨σ i, fun x hx => ?_⟩
    obtain ⟨τ, hτ⟩ := hmem h (Function.update p i x) fun k => by
      rcases eq_or_ne k i with rfl | hk
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hk]
        exact hp k
    have hxτ : x ∈ b (τ i) := by simpa using hτ i
    by_contra hne
    have hij : τ i ≠ σ i := fun he => hne (he ▸ hxτ)
    choose q hq using hb
    obtain ⟨ρ, hρ⟩ := hmem h.symm (Function.update (Function.update q (σ i) (p i)) (τ i) x)
      fun k => by
        rcases eq_or_ne k (τ i) with rfl | hk
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hk]
          rcases eq_or_ne k (σ i) with rfl | hk'
          · rw [Function.update_self]
            exact hσ i
          · rw [Function.update_of_ne hk']
            exact hq k
    have h1 : x ∈ a (ρ (τ i)) := by simpa using hρ (τ i)
    have h2 : p i ∈ a (ρ (σ i)) := by simpa [Function.update_of_ne hij.symm] using hρ (σ i)
    have e1 : ρ (τ i) = i := by_contra fun hk => disjoint_left.1 (hda hk) h1 hx
    have e2 : ρ (σ i) = i := by_contra fun hk => disjoint_left.1 (hda hk) h2 (hp i)
    exact hij (ρ.injective (e1.trans e2.symm))
  choose σ hσ using key ha hb hda h
  choose τ hτ using key hb ha hdb h.symm
  have hτσ : ∀ i, τ (σ i) = i := fun i => by
    by_contra hk
    obtain ⟨x, hx⟩ := ha i
    exact disjoint_left.1 (hda hk) (hτ _ (hσ i hx)) hx
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1
    (Function.LeftInverse.injective hτσ)), fun i => (hσ i).antisymm ((hτ _).trans_eq (by rw [hτσ]))⟩

section Orbits

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X']
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x} {Tα Tβ : Set X}
  {Tα' Tβ' : Set X'} {x y : X} {x' y' : X'} {P : WhitneyClass Tα Tβ x y → Prop}
  {Q : WhitneyClass Tα' Tβ' x' y' → Prop}

/-- The orbits of the discs in the classes that satisfy `P`. -/
abbrev Orbits (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (P : WhitneyClass Tα Tβ x y → Prop) : Type _ :=
  Σ φ : {φ // P φ}, ↥(unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ.1)

/-- Two orbits with a common disc are equal. -/
theorem eq_of_mem_orbits {s t : Orbits J P} {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hs : u ∈ s.2.1)
    (ht : u ∈ t.2.1) : s = t := by
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := s
  obtain ⟨⟨ψ, hψ⟩, O', hO'⟩ := t
  obtain rfl : O = O' :=
    (GLUB.eq_setOf_isTranslate hO hs).1.trans (GLUB.eq_setOf_isTranslate hO' ht).1.symm
  obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
  rfl

/-- **Orbits correspond when discs do.**  When a map `F` of the manifolds gives a bijection of the
discs, it gives one of the orbits. -/
theorem exists_orbits_equiv {F : C(X, X')}
    (hF : BijOn F.comp {u | ∃ φ, P φ ∧ u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ}
      {u | ∃ ψ, Q ψ ∧ u ∈ moduliSpace 𝓘(ℝ, E') J' Tα' Tβ' x' y' ψ}) :
    ∃ T : Orbits J P ≃ Orbits J' Q, ∀ t, ∀ u ∈ t.2.1, F.comp u ∈ (T t).2.1 := by
  have hex : ∀ t : Orbits J P, ∃ t' : Orbits J' Q, ∀ u ∈ t.2.1, F.comp u ∈ t'.2.1 := by
    rintro ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩
    obtain ⟨ψ, hψ, hu'⟩ := hF.mapsTo ⟨φ, hφ, hu⟩
    refine ⟨⟨⟨ψ, hψ⟩, _, F.comp u, hu', rfl⟩, fun v hv => ?_⟩
    obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hv
    exact isTranslate_comp_diskTranslation (F.comp u) hc
  choose T hT using hex
  refine ⟨.ofBijective T ⟨fun s t hst => ?_, fun t' => ?_⟩, hT⟩
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := s
    obtain ⟨⟨ψ, hψ⟩, O', v, hv, rfl⟩ := t
    have h₁ := hT ⟨⟨φ, hφ⟩, _, u, hu, rfl⟩ u (IsTranslate.refl u)
    have h₂ := hT ⟨⟨ψ, hψ⟩, _, v, hv, rfl⟩ v (IsTranslate.refl v)
    rw [← hst, (GLUB.eq_setOf_isTranslate (T _).2.2 h₁).1] at h₂
    obtain ⟨c, hc, he⟩ := IsTranslate.exists_eq_comp_diskTranslation h₂
    have hm := (GLUB.eq_setOf_isTranslate ⟨u, hu, rfl⟩ (isTranslate_comp_diskTranslation u hc)).2
    obtain rfl := hF.injOn ⟨ψ, hψ, hv⟩ ⟨φ, hφ, hm⟩ he
    exact eq_of_mem_orbits (isTranslate_comp_diskTranslation u hc) (IsTranslate.refl _)
  · obtain ⟨⟨ψ, hψ⟩, O, v, hv, rfl⟩ := t'
    obtain ⟨u, ⟨φ, hφ, hu⟩, rfl⟩ := hF.surjOn ⟨ψ, hψ, hv⟩
    exact ⟨⟨⟨φ, hφ⟩, _, u, hu, rfl⟩,
      eq_of_mem_orbits (hT _ u (IsTranslate.refl u)) (IsTranslate.refl (F.comp u))⟩

end Orbits

end FilledDiscs

open FilledDiscs

namespace IsFilling

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {V : Set (SymmetricProductSpace S d)}
  {V' : Set (SymmetricProductSpace S' d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (h : IsFilling e (Stab.mapPoints d e) V V' g g') {α β : Fin d → Circle → S}
  {α' β' : Fin d → Circle → S'}

include h

omit [Nonempty S] [Nonempty S'] in
/-- When the tori correspond, so do the curves, up to their numbers. -/
theorem exists_perm (hα : CurveFamily.IsCurveFamily α) (hα' : CurveFamily.IsCurveFamily α')
    (ha : Stab.mapPoints d e '' torus (range ∘ α) = torus (range ∘ α')) :
    ∃ σ : Equiv.Perm (Fin d), ∀ k, e '' range (α k) = range (α' (σ k)) := by
  refine exists_perm_of_torus_eq (a := fun k => e '' range (α k)) (b := range ∘ α')
    (fun _ => (range_nonempty _).image _) (fun _ => range_nonempty _)
    (fun i j hij => (disjoint_image_iff ?_).2 (hα.disjoint hij)) hα'.disjoint (ha ▸ ?_)
  · exact injOn_univ.1 (h.source_eq ▸ e.injOn)
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      choose q hq hqp using hp
      exact ⟨_, ⟨q, hq, rfl⟩, (map_mk e q).trans (congrArg _ (funext hqp))⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨e ∘ q, fun k => mem_image_of_mem _ (hq k), (map_mk e q).symm⟩

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) (hα' : CurveFamily.IsCurveFamily α')
  (hβ' : CurveFamily.IsCurveFamily β') (hαβ' : CurveFamily.Crosses α' β')
  (ha : Stab.mapPoints d e '' torus (range ∘ α) = torus (range ∘ α'))
  (hb : Stab.mapPoints d e '' torus (range ∘ β) = torus (range ∘ β'))

include hα hβ hαβ hα' hβ' hαβ' ha hb

/-- **The class of the image of a disc has the indices of the class of the disc.** -/
theorem hasClassMaslovIndex_iff {x y : SymmetricProductSpace S d}
    {x' y' : SymmetricProductSpace S' d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
    (hu : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ α')) (torus (range ∘ β')) x' y' u')
    (he : ∀ w, u' w = Stab.mapPoints d e (u w)) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α') (range ∘ β')
        (Quot.mk _ ⟨u', hu'⟩ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) x' y') μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) μ := by
  obtain ⟨σ, hσ⟩ := h.exists_perm hα hα' ha
  obtain ⟨τ, hτ⟩ := h.exists_perm hβ hβ' hb
  obtain rfl : Stab.mapPoints d e x = x' := by
    rw [← hu.1 ⟨-Complex.I, by simp⟩ rfl, ← he, hu'.1 ⟨-Complex.I, by simp⟩ rfl]
  obtain rfl : Stab.mapPoints d e y = y' := by
    rw [← hu.2.1 ⟨Complex.I, by simp⟩ rfl, ← he, hu'.2.1 ⟨Complex.I, by simp⟩ rfl]
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) hα hβ (ContinuousMap.HomotopicWith.refl u hu)
  have hν' := OneHandle.hasMaslovIndex_mapped (a' := (range ∘ α') ∘ σ) (b' := (range ∘ β') ∘ τ)
    h.contMDiffOn_omega.1 h.contMDiffOn_omega.2 (fun z => h.mem_source _) he
    (fun k => h.source_eq ▸ subset_univ _) (fun k => h.source_eq ▸ subset_univ _)
    (fun k => mapsTo_iff_image_subset.2 (hσ k).le) (fun k => mapsTo_iff_image_subset.2 (hτ k).le) hν
  have hν'' : HasMaslovIndex SymmetricProductSpace.mk (range ∘ α') (range ∘ β')
      (Stab.mapPoints d e x) (Stab.mapPoints d e y) u' ν := by
    have := Stab.hasMaslovIndex_comp_perm σ.symm hν'
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
    exact (hasMaslovIndex_comp_perm_iff (σ.symm.trans τ)).1 this
  have hold := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y)
  have hnew := DiagramClasses.existsUnique_hasClassMaslovIndex hα' hβ' hαβ'
    (Quot.mk _ ⟨u', hu'⟩ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β'))
      (Stab.mapPoints d e x) (Stab.mapPoints d e y))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hu', rfl, hν''⟩]
    exact ⟨u, hu, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, hν''⟩

omit hα hβ hαβ hα' hβ' hαβ' ha hb in
/-- The map of the tuples of points, as a continuous map. -/
def tupleMap : C(SymmetricProductSpace S d, SymmetricProductSpace S' d) :=
  ⟨Stab.mapPoints d e, continuousOn_univ.1 <| (Stab.mapPoints d e).continuousOn.mono
    fun x _ => h.mem_source x⟩

/-- **The discs correspond.**  When the outside is connected, the rigid discs of the larger surface
with multiplicity zero at a point outside are the images of those of the smaller one. -/
theorem bijOn_comp_tupleMap (hV' : IsOpen V') {z : S'} (hz : z ∉ e.target)
    (hcon : IsPreconnected e.targetᶜ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J')
    (hc : CarriesPath (Stab.mapPoints d e) J J') {x y : SymmetricProductSpace S d}
    {x' y' : SymmetricProductSpace S' d} (hx : Stab.mapPoints d e x = x')
    (hy : Stab.mapPoints d e y = y') :
    BijOn h.tupleMap.comp
      {u | ∃ φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) φ μ ↔ μ = 1) ∧
          u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J _ _ _ _ φ}
      {u | ∃ φ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) x' y',
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ α')
          (range ∘ β') z φ 0 ∧ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' _ _ _ _ φ} := by
  subst hx hy
  have hinj : Function.Injective (Stab.mapPoints d e) := fun p q hpq =>
    (Stab.mapPoints d e).injOn (h.mem_source p) (h.mem_source q) hpq
  have hol := fun {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      {u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
      (he : ∀ w, u' w = Stab.mapPoints d e (u w)) =>
    FurtherTheory.FloerNaturality.isHolomorphicDisk_iff_of_intertwines h.mapPoints_smooth.1
      h.mapPoints_smooth.2.1 (fun s hs p _ v => hc s hs p v) (fun w => h.mem_source (u w)) he
  have hoff : ∀ {p}, p ∉ e.target → (∀ k, p ∉ (range ∘ α') k) ∧ ∀ k, p ∉ (range ∘ β') k := by
    intro p hp
    obtain ⟨σ, hσ⟩ := h.exists_perm hα hα' ha
    obtain ⟨τ, hτ⟩ := h.exists_perm hβ hβ' hb
    have hsub : ∀ A : Set S, e '' A ⊆ e.target := fun A => by
      rintro _ ⟨a, -, rfl⟩
      exact e.map_source (h.source_eq ▸ mem_univ a)
    refine ⟨fun k hk => hp (hsub (range (α (σ.symm k))) ?_),
      fun k hk => hp (hsub (range (β (τ.symm k))) ?_)⟩
    · rw [hσ, σ.apply_symm_apply]
      exact hk
    · rw [hτ, τ.apply_symm_apply]
      exact hk
  refine ⟨?_, fun u _ v _ huv => ContinuousMap.ext fun w => hinj (DFunLike.congr_fun huv w), ?_⟩
  · rintro u ⟨φ, hφ, -, hu, rfl, hu'⟩
    have hW : IsWhitneyDisk (torus (range ∘ α')) (torus (range ∘ β')) (Stab.mapPoints d e x)
        (Stab.mapPoints d e y) (h.tupleMap.comp u) :=
      ⟨fun w hw => congrArg (Stab.mapPoints d e) (hu.1 w hw),
        fun w hw => congrArg (Stab.mapPoints d e) (hu.2.1 w hw),
        fun w hw hre => ha ▸ mem_image_of_mem _ (hu.2.2.1 w hw hre),
        fun w hw hre => hb ▸ mem_image_of_mem _ (hu.2.2.2 w hw hre)⟩
    have h0 := Stab.hasClassMultiplicity_zero_of_notMem_points (p := z) hW fun w hw => hz <| by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 ((h.points_map (u w)) ▸ hw)
      exact e.map_source (h.source_eq ▸ mem_univ q)
    refine ⟨Quot.mk _ ⟨_, hW⟩, ⟨fun μ => ?_, fun k => ⟨fun hk => ?_, fun hk => hk ▸ h0⟩⟩, hJ'.1, hW,
      rfl, (hol fun _ => rfl).2 hu'⟩
    · exact (h.hasClassMaslovIndex_iff hα hβ hαβ hα' hβ' hαβ' ha hb hu hW (fun _ => rfl) μ).trans
        (hφ μ)
    · exact DiagramClasses.hasClassMultiplicity_unique (hoff hz).1 (hoff hz).2 hk h0
  · rintro v ⟨φ, hφ, -, hv, rfl, hv'⟩
    have hsub : e.targetᶜ ⊆ (⋃ k, (range ∘ α') k ∪ (range ∘ β') k)ᶜ := fun q hq hqU => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hqU
      exact hk.elim ((hoff hq).1 k) ((hoff hq).2 k)
    have hvt : ∀ w, v w ∈ (Stab.mapPoints d e).target :=
      Stab.forall_mem_of_multiplicity_zero (w := ![z]) (U := e.target)
        (fun k => (isCompact_range (hα'.continuous k)).isClosed)
        (fun k => (isCompact_range (hβ'.continuous k)).isClosed)
        (fun p hp => ⟨⟨0, hcon.subset_connectedComponentIn (x := z) hz hsub hp⟩, V', hV',
          fun s hs => h.mem_of_notMem_target fun ht => hp (ht p hs), hJ'.2.1⟩)
        hv hv' fun i => by
          rw [Matrix.cons_val_fin_one]
          exact (hφ.2 0).2 rfl
    let u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
      ⟨fun w => (Stab.mapPoints d e).symm (v w),
        (Stab.mapPoints d e).continuousOn_symm.comp_continuous v.continuous hvt⟩
    have huv : ∀ w, v w = Stab.mapPoints d e (u w) := fun w =>
      ((Stab.mapPoints d e).right_inv (hvt w)).symm
    have hmem : ∀ {A : Set (SymmetricProductSpace S d)} {w}, v w ∈ Stab.mapPoints d e '' A →
        u w ∈ A := by
      rintro A w ⟨q, hq, hqw⟩
      rwa [hinj ((huv w).symm.trans hqw.symm)]
    have hu : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y u :=
      ⟨fun w hw => hinj ((huv w).symm.trans (hv.1 w hw)),
        fun w hw => hinj ((huv w).symm.trans (hv.2.1 w hw)),
        fun w hw hre => hmem (ha ▸ hv.2.2.1 w hw hre),
        fun w hw hre => hmem (hb ▸ hv.2.2.2 w hw hre)⟩
    refine ⟨u, ⟨Quot.mk _ ⟨u, hu⟩, fun μ => ?_, hJ, hu, rfl, (hol huv).1 hv'⟩,
      ContinuousMap.ext fun w => (huv w).symm⟩
    exact (h.hasClassMaslovIndex_iff hα hβ hαβ hα' hβ' hαβ' ha hb hu hv huv μ).symm.trans (hφ.1 μ)

end IsFilling

end SharedLemmasB
