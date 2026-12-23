import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereMap
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid

/-!
# Ribbon graphs of space seen in the three-sphere

A graph carried into the image of another under an embedding is carried to that one by the map
followed by an inverse of the embedding. So an orientation-preserving diffeomorphism of the sphere
that carries a graph of space to a graph of space is near it the end of an ambient isotopy of
space. Isotopies move a proper subset off the pole and finitely many circles off others.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.of_map`
* `Canon.EmbeddedRibbonGraph.exists_ambientIsotopy_isCarriedBy`
* `Canon.exists_isIsotopicToIdIn_northPole_notMem`, `Canon.exists_isIsotopicToIdIn_disjoint_circles`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- A graph carried onto the image of a second one under an immersion is carried onto the second
one by a map that agrees near it with the given one followed by a retraction. -/
theorem IsCarriedBy.of_map {i : N → P} (hi : ContMDiff J K ∞ i) (hinj : Injective i)
    (himm : ∀ y, Injective (mfderiv J K i y)) {f : M → P} {f' : M → N} {q : P → N} {U : Set P}
    (hU : IsOpen U) (hq : ContMDiffOn K J ∞ q U) (hiU : ∀ y, i y ∈ U) (hqi : ∀ y, q (i y) = y)
    (hqd : ∀ y, Injective (differential K J q (i y)))
    (hf : ∀ x ∈ T.image, MDifferentiableAt I K f x)
    (heq : ∀ x ∈ T.image, f' =ᶠ[𝓝 x] q ∘ f)
    (h : IsCarriedBy f T (T'.map hi hinj himm)) : IsCarriedBy f' T T' := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h
  have hqat : ∀ y, MDifferentiableAt K J q (i y) := fun y =>
    (hq.contMDiffAt (hU.mem_nhds (hiU y))).mdifferentiableAt (by simp)
  have hDi : ∀ y (w : E'), (differential K J q (i y) (differential J K i y w) : E') = w :=
    fun y w => by
      have e := mfderiv_comp y (hqat y) (hi.mdifferentiableAt (by simp))
      rw [show q ∘ i = id from funext hqi, mfderiv_id] at e
      exact (DFunLike.congr_fun e w).symm
  have hs : ∀ (e : T.Strand) (e' : T'.Strand) (ρ : ℝ → ℝ) (S : Set ℝ)
      (F : ℝ × ℝ → TangentBundle K P), MapsTo ρ (T.domain e) (T'.domain e') → S ⊆ T.domain e →
      CarriesStrand f T (T'.map hi hinj himm) e e' ρ S F →
      CarriesStrand f' T T' e e' ρ S (tangentMap K J q ∘ F) := by
    rintro e e' ρ S F hρ hS ⟨hcur, hsm, hind, hends, hfix⟩
    have hproj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e,
        (F (u, t)).proj = i (T'.curve e' (ρ t)) := fun u hu t ht => by
      rw [(hind u hu t ht).1]
      exact T'.curve_map hi hinj himm e' _
    have hmem : ∀ t ∈ T.domain e, T.curve e t ∈ T.image := fun t ht =>
      .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
    have hfi : ∀ t ∈ T.domain e, f (T.curve e t) = i (T'.curve e' (ρ t)) := fun t ht =>
      (hcur t ht).trans (T'.curve_map hi hinj himm e' _)
    refine ⟨fun t ht => ?_, ?_, fun u hu t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
      fun u hu t ht => ?_⟩
    · rw [(heq _ (hmem t ht)).self_of_nhds, comp_apply, hfi t ht, hqi]
    · have h1 : ContMDiffOn K.tangent J.tangent ∞ (tangentMap K J q)
          (Bundle.TotalSpace.proj ⁻¹' U) :=
        (hq.contMDiffOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr fun p hp =>
          (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hp)
            ((hq.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))).symm
      exact h1.comp hsm fun p hp => by
        show (F p).proj ∈ U
        rw [show p = (p.1, p.2) from rfl, hproj _ hp.1 _ hp.2]
        exact hiU _
    · show q (F (u, t)).proj = _
      rw [hproj u hu t ht, hqi]
    · obtain ⟨-, hli⟩ := hind u hu t ht
      have hv := T'.velocity_map hi hinj himm e' (hρ ht)
      show LinearIndependent ℝ ![T'.velocity e' (ρ t),
        (differential K J q (F (u, t)).proj (F (u, t)).2 : E')]
      rw [hproj u hu t ht]
      refine linearIndependent_differential (c := 1) (hqd _) ?_ hli
      rw [one_smul]
      exact (congrArg (fun w : E'' => (differential K J q (i (T'.curve e' (ρ t))) w : E')) hv).trans
        (hDi _ _)
    · show (differential K J q (F (0, t)).proj (F (0, t)).2 : E') = _
      rw [hproj 0 (by simp) t ht, (hends t ht).1]
      show _ = differential I J f' (T.curve e t) (T.band e t).2
      rw [differential, differential, differential, (heq _ (hmem t ht)).mfderiv_eq,
        mfderiv_comp _ (by rw [hfi t ht]; exact hqat _) (hf _ (hmem t ht)), hfi t ht]
      rfl
    · show (differential K J q (F (1, t)).proj (F (1, t)).2 : E') = _
      rw [hproj 1 (by simp) t ht, (hends t ht).2, T'.band_map hi hinj himm e' (ρ t)]
      exact hDi _ _
    · obtain ⟨a, ha, e⟩ := hfix u hu t ht
      refine ⟨a, ha, ?_⟩
      show (differential K J q (F (u, t)).proj (F (u, t)).2 : E') =
        a • differential K J q (F (0, t)).proj (F (0, t)).2
      rw [hproj u hu t (hS ht), hproj 0 (by simp) t (hS ht), e]
      exact map_smul _ _ _
  refine ⟨eL, eE, eC, hL, hE, hC, fun c => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc c
    refine ⟨ρ, hρ, hb, hfix, fun p hpI => ?_⟩
    rw [(heq _ (.inr (mem_iUnion.2 ⟨c, p, hpI, rfl⟩))).self_of_nhds, comp_apply, hp p hpI]
    exact hqi _
  · obtain ⟨ρ, F, hF, hper⟩ := hl j
    exact ⟨ρ, _, hs _ _ _ _ _ (mapsTo_univ _ _) (empty_subset _) hF,
      fun u t => congrArg (tangentMap K J q) (hper u t)⟩
  · obtain ⟨ρ, F, hF⟩ := he j
    exact ⟨ρ, _, hs _ _ _ _ _ (fun x hx => ρ.mem_Icc hx)
      (show ({0, 1} : Set ℝ) ⊆ Icc 0 1 by rintro x (rfl | rfl) <;> simp) hF⟩

/-- An orientation-preserving diffeomorphism of the sphere that carries a graph of space to one of
space carries it as the end of an ambient isotopy of space does. -/
theorem exists_ambientIsotopy_isCarriedBy
    (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hΦ : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ)
    {T T' : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsCarriedBy (Φ ∘ toSphereThree) T (T'.map contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective)) :
    ∃ ψ : AmbientIsotopy, IsCarriedBy (ψ.toFun 1) T T' ∧
      ∀ x ∈ T.image, ψ.toFun 1 =ᶠ[𝓝 x] fun p => ofSphereThree (Φ (toSphereThree p)) := by
  have hN : ∀ x ∈ T.image, Φ (toSphereThree x) ≠ SphereThree.northPole := fun x hx e => by
    have hm := h.image_eq.subset (mem_image_of_mem _ hx)
    rw [image_map] at hm
    obtain ⟨y, -, hy⟩ := hm
    exact toSphereThree_ne_northPole y (hy.trans e)
  have hKc : IsPreconnected (toSphereThree '' T.image)ᶜ := by
    simpa using T.isPreconnected_compl_image_toSphereThree (ι := Fin 0) (k := Fin.elim0)
      (fun j => j.elim0) isCompact_empty (empty_subset _)
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph Φ.toHomeomorph finite_empty
    T.isCompact_image hKc (empty_disjoint _) hN
    fun x _ => ⟨Φ.isLocalDiffeomorph x, hΦ x⟩
  have hDinj : ∀ y, Injective (differential (𝓡 3) (𝓡 3) ofSphereThree (toSphereThree y)) := by
    intro y
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) toSphereThree y
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) ofSphereThree (toSphereThree y)
    have e := mfderiv_comp y
      ((contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds
        (toSphereThree_ne_northPole y))).mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) (𝓡 3)
        toSphereThree y)
    rw [show ofSphereThree ∘ toSphereThree = id from funext ofSphereThree_toSphereThree,
      mfderiv_id] at e
    have hA : Surjective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1
      (mfderiv_toSphereThree_injective y)
    have hBA : ∀ w, B (A w) = w := fun w => (DFunLike.congr_fun e w).symm
    intro v w hvw
    obtain ⟨v, rfl⟩ := hA v
    obtain ⟨w, rfl⟩ := hA w
    rw [show v = w from (hBA v).symm.trans ((show B (A v) = B (A w) from hvw).trans (hBA w))]
  exact ⟨ψ, h.of_map _ _ _ isOpen_compl_singleton contMDiffOn_ofSphereThree
    toSphereThree_ne_northPole ofSphereThree_toSphereThree hDinj
    (fun x _ => (Φ.mdifferentiable (by simp) _).comp x
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))) hψ, hψ⟩

end Canon.EmbeddedRibbonGraph

namespace Canon

/-- An isotopy of the sphere moves a closed set that is not the whole sphere off the pole. -/
theorem exists_isIsotopicToIdIn_northPole_notMem {A : Set SphereThree} (hA : A ≠ univ) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧ SphereThree.northPole ∉ h '' A := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem A).1 hA
  obtain ⟨h, hh, hhq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) isOpen_univ
    hc.isPreconnected_univ (mem_univ q) (mem_univ SphereThree.northPole)
  exact ⟨h, hh, fun ⟨x, hx, e⟩ => hq (hh.bijective.1 (e.trans hhq.symm) ▸ hx)⟩

/-- Finitely many closed curves off a closed set are moved off countably many others by an isotopy
supported off that set. -/
theorem exists_isIsotopicToIdIn_disjoint_circles {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι ι' : Type*}
    [Countable ι] [Finite ι'] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKc : IsClosed (⋃ j, range (k j))) {γ : ι' → ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ i)) (hper : ∀ i, Periodic (γ i) 1) {C : Set M}
    (hC : IsClosed C) (hγC : ∀ i, Disjoint (range (γ i)) C) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) Cᶜ h ∧ ∀ i j, Disjoint (range (h ∘ γ i)) (range (k j)) := by
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hKc subset_rfl
    (γ := γ) (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1)
    (fun i => (hγ i).contMDiffOn) isCompact_empty (empty_disjoint _) hC.isOpen_compl
    fun i => by
      rintro _ ⟨t, -, rfl⟩
      exact disjoint_left.1 (hγC i) (mem_range_self t)
  refine ⟨h, hh, fun i j => hd.mono ?_ (subset_iUnion (fun j => range (k j)) j)⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, hts⟩ := (hper i).exists_mem_Ico₀ one_pos t
  exact ⟨γ i s, .inr (mem_iUnion.2 ⟨i, s, Ico_subset_Icc_self hs, rfl⟩),
    congrArg h hts.symm⟩

end Canon

end
