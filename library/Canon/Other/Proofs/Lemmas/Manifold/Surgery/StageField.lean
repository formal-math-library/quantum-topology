import Canon.Other.Proofs.Lemmas.Manifold.Surgery.StageCollar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShiftHomotopy

/-!
# The shifted singular field at a finite stage

The singular field of a triangulation, shifted to the collar of a stage of the shift of the cores,
is continuous on the whole surgery, adapted to the narrow tubes of the gluing of the stage, and
vanishes only where the singular field does, away from the subcomplex. On given chains its readings
have the invariants of the reading of the full shift, and off the regions it is homotopic to the
shifted field of the full shift.

## Main results

* `Canon.SmoothTriangulation.IsShiftRegions.coreShift_stiefelField_eq_zero`
* `Canon.SmoothTriangulation.areHomotopicOn_coreShift_stage`
* `Canon.Link.IsSurgeryGluing.exists_stageGluing`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

namespace SmoothTriangulation

variable {T T' : SmoothTriangulation 3 M} {e : ℝ} {b R b' : ∀ q : M, TangentSpace (𝓡 3) q}

omit [T2Space M] [CompactSpace M] in
/-- With an inner field that agrees with the collar field from the width on and has no zero below
it, the shifted singular field vanishes only in the parts, away from the subcomplex. -/
theorem IsShiftRegions.coreShift_stiefelField_eq_zero
    {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}
    {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
    (hR : T.IsShiftRegions T' C F A B θ χ ε) (he : 0 < e) (he4 : 4 * e ≤ ε)
    {D : Finset (Fin T'.numVertices)} (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
    (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (heq : ∀ q, e ≤ T'.offWeight D q → b' q = b q)
    (hne : ∀ q, T'.offWeight D q < e → b' q ≠ 0)
    {q : M} (hq : T'.coreShift D e b' R T.stiefelField q = 0) :
    4 * e ≤ T'.offWeight D q ∧ T.stiefelField q = 0 ∧
      ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ q ∈ A s := by
  subst hD
  obtain ⟨-, h0, -, -⟩ := T.mixField_spec T' _ hR.linear.exists_linear 1
  rcases lt_or_ge (T'.offWeight _ q) e with hlt | hge
  · rw [coreShift_of_le he hlt.le] at hq
    exact absurd hq (hne q hlt)
  rcases lt_or_ge (T'.offWeight _ q) (4 * e) with h4 | h4
  · have hpos := he.trans_le hge
    refine absurd hq (coreShift_ne_zero he (fun s hs => ?_) (fun s hs => (hbR q hpos h4 s hs).2)
      fun s hs => ?_)
    · rw [heq q hge]
      exact (hbR q hpos h4 s hs).1
    · have h1 := hR.segment_ne_zero q hpos (h4.trans_le he4) 0 (left_mem_Icc.2 zero_le_one) s hs
      rwa [h0, one_smul] at h1
  rw [coreShift_of_ge he h4] at hq
  obtain ⟨s, hs, hsC, -, hA⟩ := hR.zero_mem q (by linarith) 0 (left_mem_Icc.2 zero_le_one)
    (by rw [h0, one_smul]; exact hq)
  exact ⟨h4, hq, s, hs, hsC, hA⟩

omit [T2Space M] [CompactSpace M] in
/-- Where shifted fields have no zero, changing the inner field below the width along segments
without zeros is a homotopy without zeros. -/
theorem areHomotopicOn_coreShift_stage {D : Finset (Fin T'.numVertices)} {A : Set M}
    {X : ∀ q : M, TangentSpace (𝓡 3) q} (he : 0 < e)
    (hb : Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
    (hR : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hX : Continuous fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M))
    (hb' : Continuous fun q => (⟨q, b' q⟩ : TangentBundle (𝓡 3) M))
    (heq : ∀ q, e ≤ T'.offWeight D q → b' q = b q)
    (hne : ∀ q ∈ A, T'.coreShift D e b R X q ≠ 0)
    (hseg : ∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • b' q ≠ 0) :
    AreHomotopicOn A (T'.coreShift D e b R X) (T'.coreShift D e b' R X) := by
  refine areHomotopicOn_of_segment
    (continuous_coreShift_subtype hb
      ((continuousOn_iff_continuous_domRestrict.1 hR).comp
        (continuous_inclusion inter_subset_right))
      (hX.comp continuous_subtype_val)
      (continuous_pushField continuous_subtype_val (fun _ => isParallel_scaleOff D)
        ((continuous_scaleOff D).comp (by fun_prop)))
      continuous_id continuous_const fun _ => he)
    ((continuous_coreShift_of_collar he hb' hR hX).comp continuous_subtype_val)
    fun q hq s hs => ?_
  have hnz := hne q hq
  rcases lt_or_ge (T'.offWeight D q) e with hlt | hge
  · rw [coreShift_of_le he hlt.le] at hnz ⊢
    rw [coreShift_of_le he hlt.le]
    exact hseg q hnz s hs
  · rw [show T'.coreShift D e b' R X q = T'.coreShift D e b R X q by
        simp only [coreShift, heq q hge], ← add_smul, sub_add_cancel, one_smul]
    exact hnz

end SmoothTriangulation

namespace Link.IsSurgeryGluing

open FieldDegree SphereThree SmoothTriangulation

variable {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

/-- For chains off the link some stage of the shift, read after the motion of the added point,
gives a gluing along the narrow tubes with the same charges, a shifted singular field adapted to it
and without a zero at its added point, and on the chains the invariants of the full shift; on a
given closed set off the cores it is the full shift. -/
theorem exists_stageGluing (g : L.IsSurgeryGluing o τ ψ σ)
    (S : Fin L.numComponents → ShiftedTube M) (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
      ∃ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H h Nᶜ ∧ H '' N = h '' N ∧
        ∀ i x, ∃ z, H (σ i x) = σ i (x.1, z))
    {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
    (hR : T.IsShiftRegions T' C F A B θ χ ε)
    {D : Finset (Fin T'.numVertices)} (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {δ e c : ℝ} (he : 0 < e) (he4 : 4 * e ≤ ε) (heδ : e < δ)
    (hφ : IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ)
    (hfix : ∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y)
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s)
    (hc : 0 < c) (hc8 : c ≤ 1 / 8)
    (hw : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e)
    {b R : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
        (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
        ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
          ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1)))
    (hb0 : ∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0)
    (hRc : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hbne : ∀ q, T'.offWeight D q < e → b q ≠ 0)
    {κ : Type*} [Finite κ] {Ss : κ → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        {Bs : κ → Set (EuclideanSpace ℝ (Fin 3))}
    (hBs : ∀ j, Bs j ⊆ L.complement) (hSs : ∀ j, Ss j ∈ chainsWithin (Bs j) 2) {P : Set M}
    (hP : IsClosed P) (hPc : Disjoint (tubeCores σ) P) :
    ∃ (H : M → M) (bH : ∀ q : M, TangentSpace (𝓡 3) q),
      IsIsotopicToIdIn (𝓡 3) univ H ∧
      L.IsSurgeryGluing o (fun i => τ i ∘ tubeScale c) (φ ∘ H ∘ ψ)
        (fun i => φ ∘ H ∘ σ i ∘ tubeScale c) ∧
      (∀ u k, L.HasCharge o τ ψ σ u k → L.HasCharge o (fun i => τ i ∘ tubeScale c) (φ ∘ H ∘ ψ)
        (fun i => φ ∘ H ∘ σ i ∘ tubeScale c) u k) ∧
      (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ q, e ≤ T'.offWeight D q → bH q = b q) ∧
      (∀ q, T'.offWeight D q < e → bH q ≠ 0) ∧
      (∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • bH q ≠ 0) ∧
      (Continuous fun q =>
        (⟨q, T'.coreShift D e bH R T.stiefelField q⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 →
        (T'.coreShift D e bH R T.stiefelField ((φ ∘ H ∘ σ i ∘ tubeScale c) p) :
            (EuclideanSpace ℝ (Fin 3))) =
          -tubeSign (τ i ∘ tubeScale c) •
            differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ H ∘ σ i ∘ tubeScale c) p (1, 0)) ∧
      H (ψ northPole) = h (ψ northPole) ∧ EqOn H h P ∧
      T'.coreShift D e bH R T.stiefelField (φ (H (ψ northPole))) ≠ 0 ∧
      ∀ j, ∃ E ⊆ Bs j, Ss j ∈ chainsWithin E 2 ∧
        (∀ x ∈ E, φ (H (ψ (toSphereThree x))) = φ (h (ψ (toSphereThree x)))) ∧
        ∀ (X : ∀ q : M, TangentSpace (𝓡 3) q),
          (∀ x ∈ E, (T'.coreShift D e bH R X (φ (h (ψ (toSphereThree x)))) :
              (EuclideanSpace ℝ (Fin 3))) =
            T'.coreShift D e b R X (φ (h (ψ (toSphereThree x))))) ∧
          ∀ (w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
              (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2) (η : singularChains (EuclideanSpace ℝ (Fin 3)) 1),
            fieldInvariant (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) (T'.coreShift D e bH R X))
                (Ss j) cb η =
              fieldInvariant (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) (T'.coreShift D e b R X))
                (Ss j) cb η ∧
            fieldInvariant (FieldDegree.turnedField
                (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) (T'.coreShift D e bH R X)) w ρ)
                (Ss j) cb η =
              fieldInvariant (FieldDegree.turnedField
                (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) (T'.coreShift D e b R X)) w ρ)
                (Ss j) cb η := by
  choose E N hN hTN hEB hout hSE hinv using fun j =>
    g.exists_isOpen_fieldInvariant_stage_eq (hBs j) (hSs j)
  obtain ⟨W, hW, hcW, hclW⟩ := normal_exists_closure_subset
    g.isTubeSystem_solid.isCompact_tubeCores.isClosed
    ((isClosed_singleton (x := ψ northPole)).union hP).isOpen_compl fun x hx e => by
      rcases e with e | e
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact g.core_notMem i t ⟨_, fun ⟨y, _, hy⟩ => toSphereThree_ne_northPole y hy,
          (mem_singleton_iff.1 e).symm⟩
      · exact Set.disjoint_left.1 hPc hx e
  obtain ⟨U, H, bH, hH, hHh, hbHc, hbHeq, hbHout, hbHseg, hadapt⟩ :=
    g.exists_collarStage S hS h hh hnear he heδ hfix hc hc8 hw hb hb0
      (hW.inter (isOpen_iInter_of_finite hN)) (subset_inter hcW (subset_iInter hTN))
  have hclN : closure (W ∩ ⋂ j, N j) ⊆ closure W := closure_mono inter_subset_left
  have hpole : ψ northPole ∉ closure (W ∩ ⋂ j, N j) := fun hm => hclW (hclN hm) (Or.inl rfl)
  have hHpole : H (ψ northPole) = h (ψ northPole) := hHh fun hm => hpole (subset_closure hm)
  have hbHne : ∀ q, T'.offWeight D q < e → bH q ≠ 0 := fun q hq => by
    simpa using hbHseg q (hbne q hq) 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨Hd, rfl⟩ := hH.exists_diffeomorph
  refine ⟨Hd, bH, hH.mono (subset_univ _),
    ((g.scale hc).comp_isIsotopicToIdIn hH).comp_isIsotopicToIdIn hφ,
    fun u k hk => (((hk.scale hc (hc8.trans (by norm_num))).comp_isIsotopicToIdIn hH
      ).comp_isIsotopicToIdIn hφ), hbHc, hbHeq, hbHne, hbHseg,
    continuous_coreShift_of_collar he hbHc hRc T.continuous_stiefelField, fun i p hp => ?_,
    hHpole, fun x hx => hHh fun hm => hclW (hclN (subset_closure hm)) (Or.inr hx), fun hz => ?_,
    fun j => ⟨E j, hEB j, hSE j, fun x hx => congrArg φ (hHh fun hm =>
      hout j x hx (subset_closure (mem_iInter.1 hm.2 j))), fun X => ?_⟩⟩
  · rw [g.tubes.tubeSign_scale hc]
    exact hadapt R T.stiefelField i p hp
  · obtain ⟨-, -, s, hs, hsC, hA⟩ := hR.coreShift_stiefelField_eq_zero he he4 hD hbR hbHeq hbHne hz
    rw [hHpole] at hA
    exact hq₀ s hs hsC (Or.inl hA)
  · have hX : ∀ x ∈ E j, (T'.coreShift D e bH R X (φ (h (ψ (toSphereThree x)))) :
      (EuclideanSpace ℝ (Fin 3))) =
        T'.coreShift D e b R X (φ (h (ψ (toSphereThree x)))) := fun x hx => by
      have e1 := hbHout (ψ (toSphereThree x)) fun hm => hout j x hx
        (closure_mono (inter_subset_right.trans (iInter_subset _ j)) hm)
      simp only [coreShift, e1]
    exact ⟨hX, fun w ρ cb η => hinv j φ Hd h
      (fun x hx => hHh fun hm => hx (mem_iInter.1 hm.2 j)) hX w ρ cb η⟩

end Link.IsSurgeryGluing

end Canon

end
