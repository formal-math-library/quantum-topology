/-
Linear independence in the skein module of a thickened surface.
-/
import Canon.Lemmas.Skein.Fibred.DiagramMap
import Canon.Lemmas.Skein.Fibred.Section
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Linear independence in the skein module of a thickened surface

Let `F'` be an oriented surface without boundary which is diffeomorphic to a surface `F`
charted over the half-plane.  The diagram map of the thickened surface `F' × ℝ` sends the class
of a framed link whose cores lie in the level `F' × {0}` to a unit multiple of the class of the
link diagram without crossings formed by the cores.  If none of the cores is contractible, this
diagram is a multicurve, and the classes of the multicurves up to isotopy are a basis of the
module of link diagrams.  Hence the classes of systems of non-contractible curves which are
pairwise not related by a homeomorphism homotopic to the identity are linearly independent in
the skein module.

## Main results

* `Skein.Fibred.linearIndependent_of_thickened`: the independence statement.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F' : Type*}
  [TopologicalSpace F'] [T2Space F'] [ChartedSpace H' F'] [IsManifold J ∞ F'] {F : Type*}
  [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [FiniteDimensional ℝ E'] [T2Space F'] [IsManifold J ∞ F'] in
/-- The curves of a core system in the level `F' × {0}` of a thickened surface are continuous. -/
theorem continuous_of_isCoreSystem_level {n : ℕ} {c : Fin n → ℝ → F'}
    (hc : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c i s, (0 : ℝ))) (i : Fin n) :
    Continuous (c i) :=
  continuous_fst.comp (hc.1 i).continuous

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
/-- The curves of a core system in the level `F' × {0}` of a thickened surface are pairwise
disjoint closed connected subsets of the surface. -/
theorem isConnected_range_of_isCoreSystem_level {n : ℕ} {c : Fin n → ℝ → F'}
    (hc : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c i s, (0 : ℝ))) :
    (∀ i, IsConnected (range (c i))) ∧ (∀ i, IsClosed (range (c i))) ∧
      Pairwise (Function.onFun Disjoint fun i => range (c i)) := by
  have hcont := continuous_of_isCoreSystem_level hc
  refine ⟨fun i => isConnected_range (hcont i), fun i => ?_, fun i i' hne => ?_⟩
  · have h : range (c i) = c i '' Icc (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        have h1 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
        rw [Int.fract_add_floor] at h1
        exact (congrArg Prod.fst h1).symm
      · rintro ⟨s, -, rfl⟩
        exact mem_range_self s
    rw [h]
    exact (isCompact_Icc.image (hcont i)).isClosed
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨s, rfl⟩ ⟨s', hs'⟩
    exact hne (hc.2.2.2.1 i i' s s' (Prod.ext hs'.symm rfl)).1

/-- **Independence of the classes of systems of essential curves.**  Let `F'` be an oriented
surface without boundary which is diffeomorphic to a surface charted over the half-plane.  For
every index `q` let `c q` be a system of curves of `F'`, forming a core system in the level
`F' × {0}` of the thickened surface, none of which is contractible, and let `x q` span the
submodule of the skein module spanned by the framed links with these cores.  If no
homeomorphism of `F'` homotopic to the identity carries the system of one index to the system
of another, the elements `x q` are linearly independent. -/
theorem linearIndependent_of_thickened (hE : Module.finrank ℝ E' = 2) [BoundarylessManifold J F']
    (o' : Manifold.Orientation J F') (j : F' ≃ₘ^∞⟮J, 𝓡∂ 2⟯ F) (R : Type*) [CommRing R]
    (A : Rˣ) {ι : Type*} {n : ι → ℕ} (c : ∀ q, Fin (n q) → ℝ → F')
    (hc : ∀ q, IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c q i s, (0 : ℝ)))
    (x : ι → SkeinModule (thickenedOrientation o') R A)
    (hx : ∀ q, coreSpan (thickenedOrientation o') R A (fun i s => (c q i s, (0 : ℝ))) =
      Submodule.span R {x q})
    (hess : ∀ q i, ¬ Surface.IsContractibleCurve (range (c q i)))
    (hiso : ∀ q q', (∃ φ : F' ≃ₜ F', (φ : C(F', F')).Homotopic (ContinuousMap.id F') ∧
      φ '' (⋃ i, range (c q i)) = ⋃ i, range (c q' i)) → q = q') :
    LinearIndependent R x := by
  classical
  have hE3 : Module.finrank ℝ (E' × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have hp := isSmoothlyFibred_thickened hE o' j
  obtain ⟨Φ, -, hΦ⟩ := exists_linearMap_shadow hp R A (T := Surface.IsContractibleCurve)
    fun C hC => hC.isContractibleCurve
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_quotient (F := F) (B := ∅)
    (T := Surface.IsContractibleCurve) R A (empty_subset _) isotopyInvariant_isContractibleCurve
  -- the diagram of each system
  have key : ∀ q, ∃ (D : SurfaceDiagram (∅ : Set F))
      (hD : IsMulticurveOf Surface.IsContractibleCurve D) (u : Rˣ),
      D.carrier = j '' ⋃ i, range (c q i) ∧
        Φ (x q) = (u : R) • b₀ (Quotient.mk (multicurveSetoid Surface.IsContractibleCurve ∅)
          ⟨D, hD⟩) := by
    intro q
    obtain ⟨b, hb, hbc⟩ := (hc q).exists_isBandFamily hE3
    obtain ⟨L, hL⟩ : ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F' × ℝ),
        (L : Set (F' × ℝ)) = bandSet b := ⟨⟨bandSet b, _, b, hb, rfl⟩, rfl⟩
    have hspan := coreSpan_eq_span_singleton (thickenedOrientation o') hE3 R A hb hbc hL
    rw [hx q] at hspan
    obtain ⟨hreg, hcross⟩ := isRegularOver_thickened_level o' j (hc q)
    have hcore : (fun i s => b i (s, 0)) = fun i s => (c q i s, (0 : ℝ)) :=
      funext fun i => funext fun s => hbc i s
    obtain ⟨D, hD⟩ := exists_isShadowDiagram hp (hc q) hreg
    have hD0 : D.crossings = ∅ := hD.crossings_eq_empty hp (hc q) hreg hcross
    obtain ⟨k, hk⟩ := hΦ _ b L D hb hL (hcore ▸ hreg) (hcore ▸ hD)
    have hcar : D.carrier = j '' ⋃ i, range (c q i) := by
      rw [hD.1]
      ext y
      simp only [mem_ofPred_eq, mem_image, mem_iUnion, mem_range]
      constructor
      · rintro ⟨i, s, rfl⟩
        exact ⟨c q i s, ⟨i, s, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨i, s, rfl⟩, rfl⟩
        exact ⟨i, s, rfl⟩
    obtain ⟨hconn, hclosed, hdisj⟩ := isConnected_range_of_isCoreSystem_level (hc q)
    have hmc : IsMulticurveOf Surface.IsContractibleCurve D := by
      refine ⟨hD0, fun y hy hT => ?_⟩
      rw [hcar, image_iUnion] at hy hT
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint
        (K := fun i => j '' range (c q i))
        (fun i => (hconn i).image _ j.continuous.continuousOn)
        (fun i => j.toHomeomorph.isClosedMap _ (hclosed i))
        (fun i i' hne => (disjoint_image_iff j.injective).2 (hdisj hne)) hi] at hT
      exact hess q i ((Surface.isContractibleCurve_image_homeomorph j.toHomeomorph _).1 hT)
    -- the class of the framed link is a unit multiple of `x q`
    have hcls : Φ (SkeinModule.mk (thickenedOrientation o') R A L) =
        (((-(A ^ 3)) ^ k : Rˣ) : R) • b₀ (Quotient.mk
          (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hmc⟩) := by
      rw [hk, hb₀ D hmc]
    obtain ⟨r, hr⟩ : ∃ r : R, r • SkeinModule.mk (thickenedOrientation o') R A L = x q :=
      Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_span_singleton_self (x q))
    obtain ⟨s, hs⟩ : ∃ s : R, s • x q = SkeinModule.mk (thickenedOrientation o') R A L :=
      Submodule.mem_span_singleton.1 (hspan.symm ▸ Submodule.mem_span_singleton_self _)
    have hsr : s * r = 1 := by
      have h1 : (s * r) • Φ (SkeinModule.mk (thickenedOrientation o') R A L) =
          Φ (SkeinModule.mk (thickenedOrientation o') R A L) := by
        rw [← map_smul, mul_smul, hr, hs]
      rw [hcls, smul_smul] at h1
      have h2 := congrArg (fun v => b₀.repr v (Quotient.mk
        (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hmc⟩)) h1
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at h2
      exact (Units.mul_left_inj _).1 (h2.trans (one_mul _).symm)
    obtain ⟨ur, rfl⟩ : IsUnit r := IsUnit.of_mul_eq_one s (by rwa [mul_comm] at hsr)
    refine ⟨D, hmc, ur * (-(A ^ 3)) ^ k, hcar, ?_⟩
    rw [← hr, map_smul, hcls, smul_smul, Units.val_mul]
  choose D hD u hcar hval using key
  -- different systems have different classes
  have hinj : Function.Injective fun q =>
      Quotient.mk (multicurveSetoid Surface.IsContractibleCurve (∅ : Set F)) ⟨D q, hD q⟩ := by
    intro q q' h
    obtain ⟨Ψ, h1, h0, -, himg, -⟩ : (D q).IsotopicB (D q') := Quotient.exact h
    let φ : F' ≃ₜ F' :=
      j.toHomeomorph.trans ((timeMap Ψ.toHomeomorph h1 1).trans j.toHomeomorph.symm)
    have hφ : ∀ z, φ z = j.symm (Ψ (1, j z)).2 := fun z => rfl
    refine hiso q q' ⟨φ, ContinuousMap.Homotopic.symm ⟨?_⟩, ?_⟩
    · exact
        { toFun := fun z => j.symm (Ψ ((z.1 : ℝ), j z.2)).2
          continuous_toFun := j.symm.continuous.comp (continuous_snd.comp
            (Ψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
              (j.continuous.comp continuous_snd))))
          map_zero_left := fun z => by
            change j.symm (Ψ ((0 : ℝ), j z)).2 = z
            rw [h0]
            exact j.symm_apply_apply z
          map_one_left := fun z => rfl }
    · have h2 : j '' (φ '' ⋃ i, range (c q i)) = j '' ⋃ i, range (c q' i) := by
        rw [← hcar q', ← himg, hcar q, ← image_comp, ← image_comp]
        refine image_congr fun z _ => ?_
        simp only [Function.comp_apply, hφ, Diffeomorph.apply_symm_apply]
      exact (image_eq_image j.injective).1 h2
  have hli : LinearIndependent R fun q => u q • b₀ (Quotient.mk
      (multicurveSetoid Surface.IsContractibleCurve (∅ : Set F)) ⟨D q, hD q⟩) :=
    (b₀.linearIndependent.comp _ hinj).units_smul u
  refine LinearIndependent.of_comp Φ ?_
  convert hli using 1
  funext q
  rw [Function.comp_apply, hval q]
  rfl

end Skein.Fibred
