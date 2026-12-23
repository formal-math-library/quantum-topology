import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Maximality
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelProduct

/-!
# The complement of a maximal cut system in the plane

The complement of a maximal cut system is, without any of its points, mapped into the plane by an
injective local diffeomorphism under which each side of a curve shrinks to a point.

## Main results

* `Canon.CutVertex.exists_strip`: strips beside the curves lie in the complement;
* `Canon.CutVertex.exists_planeMap`: the map into the plane.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- An injective local diffeomorphism onto the complement of a point, after one off a set with an
open complement, gives a map of the image into the plane. -/
theorem exists_planeMap_of_comp [Nonempty F] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Nonempty S] {T : S → F} {Z : Set S}
    (hZ : IsOpen Zᶜ) (hT : ∀ w ∈ Zᶜ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ T w)
    (hTi : InjOn T Zᶜ) {φ : EuclideanSpace ℝ (Fin 2) → S}
    (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) (hφi : Injective φ) {c : S}
    (hφr : range φ = {c}ᶜ) :
    ∃ ψ : F → ℂ, InjOn ψ (T '' Zᶜ \ {T c}) ∧
      (∀ p ∈ T '' Zᶜ \ {T c}, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ p) ∧
      ∀ z ∈ Z, z ≠ c → ∃ ζ, ζ ∉ ψ '' (T '' Zᶜ \ {T c}) ∧
        ∀ {ι : Type} {l : Filter ι} {f : ι → F} (u : ι → S), Tendsto u l (𝓝 z) →
          (∀ᶠ a in l, u a ∈ Zᶜ ∧ T (u a) = f a) → Tendsto (ψ ∘ f) l (𝓝 ζ) := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let R : S → ℂ := fun w => L.symm (invFunOn φ univ w)
  have hR : ∀ w, w ≠ c → IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ R w := fun w hw => by
    obtain ⟨v, rfl⟩ : w ∈ range φ := by rwa [hφr]
    have h1 := TQFT.isLocalDiffeomorphAt_invFunOn isOpen_univ hφi.injOn (mem_univ v) (hφ v)
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ h1 (L.symm.toDiffeomorph.isLocalDiffeomorph _)
  have hRi : InjOn R {c}ᶜ := fun a ha b hb e => by
    obtain ⟨v, rfl⟩ : a ∈ range φ := by rwa [hφr]
    obtain ⟨v', rfl⟩ : b ∈ range φ := by rwa [hφr]
    simp only [R, hφi.injOn.leftInvOn_invFunOn (mem_univ v),
      hφi.injOn.leftInvOn_invFunOn (mem_univ v'), L.symm.injective.eq_iff] at e
    rw [e]
  let U : F → S := invFunOn T Zᶜ
  have hU : ∀ p ∈ T '' Zᶜ, U p ∈ Zᶜ ∧ T (U p) = p := fun p hp =>
    ⟨invFunOn_mem hp, invFunOn_eq hp⟩
  have hUc : ∀ p ∈ T '' Zᶜ \ {T c}, U p ≠ c := fun p hp e =>
    hp.2 (by rw [← e, (hU p hp.1).2]; rfl)
  refine ⟨R ∘ U, fun p hp p' hp' e => ?_, fun p hp => ?_, fun z hz hzc => ⟨R z, ?_, ?_⟩⟩
  · rw [← (hU p hp.1).2, ← (hU p' hp'.1).2, hRi (hUc p hp) (hUc p' hp') e]
  · have h1 := TQFT.isLocalDiffeomorphAt_invFunOn hZ hTi (hU p hp.1).1 (hT _ (hU p hp.1).1)
    rw [(hU p hp.1).2] at h1
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ h1 (hR _ (hUc p hp))
  · rintro ⟨p, hp, e⟩
    exact (hU p hp.1).1 (hRi (hUc p hp) hzc e ▸ hz)
  · intro ι l f u hu hf
    refine ((hR z hzc).contMDiffAt.continuousAt.tendsto.comp hu).congr' ?_
    filter_upwards [hf] with a ha
    simp only [comp_apply, U, ← ha.2, hTi.leftInvOn_invFunOn ha.1]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

namespace CutVertex

variable {g : ℕ} (x : CutVertex g F) {i : Fin g} {f : ℝ × ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- An open set about a curve of the system contains a strip beside it that misses all curves. -/
theorem exists_strip (hf : IsAnnularBand (𝓡 2) f) (hcore : ∀ t, f (t, 0) = x.curve i t)
    {V : Set F} (hV : IsOpen V) (hiV : (x.curve i).range ⊆ V) :
    ∃ r > 0, ∀ t, ∀ s : ℝ, s ≠ 0 → |s| ≤ r →
      f (t, s) ∈ V ∧ f (t, s) ∈ (⋃ j, (x.curve j).range)ᶜ := by
  have hO : IsOpen (⋃ j ∈ ({i}ᶜ : Set (Fin g)), (x.curve j).range)ᶜ :=
    ((toFinite _).isClosed_biUnion fun j _ =>
      (x.curve j).isCompact_range.isClosed).isOpen_compl
  obtain ⟨r, hr, hrV⟩ := hf.exists_pos_forall_strip_mem (hV.inter hO) fun t => by
    rw [hcore]
    refine ⟨hiV ⟨t, rfl⟩, fun h => ?_⟩
    obtain ⟨j, hj, htj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (x.isCutSystem.1 hj) htj ⟨t, rfl⟩
  refine ⟨r, hr, fun t s hs hsr => ⟨(hrV t s hsr).1, fun h => ?_⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  by_cases hji : j = i
  · exact hf.image_prod_subset_compl hcore (S := {0}ᶜ) (by simp)
      ⟨(t, s), ⟨trivial, hs⟩, rfl⟩ (hji ▸ hj)
  · exact (hrV t s hsr).2 (mem_iUnion₂.2 ⟨j, hji, hj⟩)

variable [CompactSpace F] [ConnectedSpace F]

/-- Off any of its points the complement of a maximal cut system maps injectively into the plane
by a local diffeomorphism, and each side of each curve shrinks to a point outside the image. -/
theorem exists_planeMap (o : ManifoldOrientation (𝓡 2) F) {q : F}
    (hq : q ∈ (⋃ i, (x.curve i).range)ᶜ) :
    ∃ ψ : F → ℂ, InjOn ψ ((⋃ i, (x.curve i).range)ᶜ \ {q}) ∧
      (∀ p ∈ (⋃ i, (x.curve i).range)ᶜ \ {q},
        IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ p) ∧
      ∀ (i : Fin g) (f : ℝ × ℝ → F), IsAnnularBand (𝓡 2) f →
        (∀ t, f (t, 0) = x.curve i t) → ∃ z, z ∉ ψ '' ((⋃ i, (x.curve i).range)ᶜ \ {q}) ∧
          Tendsto (ψ ∘ f) (⊤ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z) := by
  set W := (⋃ i, (x.curve i).range)ᶜ with hW
  have : Nonempty F := ⟨q⟩
  rcases g.eq_zero_or_pos with rfl | hg
  · -- without curves the surface without the point is a plane
    have hWu : W = univ := by rw [hW, iUnion_of_empty, compl_empty]
    let S : ClosedOrientedManifold 2 := { carrier := F, orientation := o }
    have : ConnectedSpace S.carrier := inferInstanceAs (ConnectedSpace F)
    rcases exists_plane_or_nonseparating_curve S q with ⟨φ, hi, hl, hr⟩ | ⟨γ, -, hγ⟩
    · obtain ⟨ψ, h1, h2, -⟩ := exists_planeMap_of_comp (S := F) (T := id) (Z := ∅) (by simp)
        (fun w _ => (Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph w) injective_id.injOn hl hi
        hr
      refine ⟨ψ, ?_, ?_, fun i => i.elim0⟩
      · simpa [hWu] using h1
      · simpa [hWu] using h2
    · refine absurd ?_ (x.maximal γ fun i => i.elim0)
      rw [← hW, hWu]
      simpa [compl_eq_univ_sdiff] using hγ
  let P : SimpleDiagram (𝓡 2) F :=
    { numComponents := g
      component := x.curve
      disjoint := x.isCutSystem.1
      not_boundsDisc := IsCutSystem.not_boundsDisc o x.isCutSystem }
  have hPW : P.supportᶜ = W := rfl
  obtain ⟨b, hb, hbd⟩ := P.exists_bands o
  have hqP : q ∉ P.support := hq
  obtain ⟨C, -, -⟩ := P.exists_cappedRegion o hg hqP hb hbd
  have hR : connectedComponentIn P.supportᶜ q = W := by
    refine subset_antisymm (connectedComponentIn_subset _ _) ?_
    rw [hPW]
    exact x.isCutSystem.2.isPreconnected.subset_connectedComponentIn hq subset_rfl
  have := C.connectedSpace
  set Z : Set C.surface.carrier := Set.range fun k => C.chart k 0 with hZ
  have hTd : ∀ w ∈ Zᶜ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ C.toRegion w := fun w hw =>
    C.isLocalDiffeomorphAt_toRegion w fun k hk => hw ⟨k, hk.symm⟩
  have hTW : C.toRegion '' Zᶜ = W := C.image_toRegion.trans hR
  let U : F → C.surface.carrier := invFunOn C.toRegion Zᶜ
  have hU : ∀ p ∈ W, U p ∈ Zᶜ ∧ C.toRegion (U p) = p := fun p hp =>
    ⟨invFunOn_mem (hTW.ge hp), invFunOn_eq (hTW.ge hp)⟩
  have hZo : IsOpen Zᶜ := (finite_range _).isClosed.isOpen_compl
  have hUc : ContinuousOn U W := fun p hp => by
    have h1 := TQFT.isLocalDiffeomorphAt_invFunOn hZo C.injOn_toRegion (hU p hp).1
      (hTd _ (hU p hp).1)
    rw [(hU p hp).2] at h1
    exact h1.contMDiffAt.continuousAt.continuousWithinAt
  -- each side of a curve shrinks to one of the centres
  have hend : ∀ (i : Fin g) (f : ℝ × ℝ → F), IsAnnularBand (𝓡 2) f →
      (∀ t, f (t, 0) = x.curve i t) → ∃ k, Tendsto (fun a => U (f a)) (⊤ ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 (C.chart k 0)) ∧ ∀ᶠ a in ⊤ ×ˢ 𝓝[>] (0 : ℝ), f a ∈ W := by
    intro i f hf hcore
    have hop : ∀ (k : Fin C.numEnds) (V : Set (EuclideanSpace ℝ (Fin 2))), IsOpen V →
        IsOpen (C.chart k '' V) :=
      fun k V hV => (C.isLocalDiffeomorph_chart k).isOpenMap V hV
    have key : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t, ∀ s ∈ Ioc (0 : ℝ) r,
        f (t, s) ∈ W ∧ U (f (t, s)) ∈ ⋃ k, C.chart k '' ball 0 δ := fun δ hδ => by
      set O := ⋃ k, C.chart k '' ball 0 δ
      have hKZ : Oᶜ ⊆ Zᶜ := compl_subset_compl.2 fun w ⟨k, hk⟩ =>
        mem_iUnion.2 ⟨k, 0, mem_ball_self hδ, hk⟩
      have hK : IsCompact (C.toRegion '' Oᶜ) :=
        (isOpen_iUnion fun k =>
          hop k _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
          fun w hw => (hTd w (hKZ hw)).contMDiffAt.continuousAt.continuousWithinAt
      obtain ⟨r, hr, hrW⟩ := x.exists_strip hf hcore hK.isClosed.isOpen_compl fun p hp hp' =>
        (hTW.le (image_mono hKZ hp')) (mem_iUnion.2 ⟨i, hp⟩)
      refine ⟨r, hr, fun t s hs => ?_⟩
      obtain ⟨hfK, hfW⟩ := hrW t s hs.1.ne' (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
      exact ⟨hfW, not_not.1 fun hO => hfK ⟨_, hO, (hU _ hfW).2⟩⟩
    obtain ⟨r₁, hr₁, hin⟩ := key 1 one_pos
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hin 0 r₁ ⟨hr₁, le_rfl⟩).2
    have hcont : ContinuousOn (fun a => U (f a)) (univ ×ˢ Ioc 0 r₁) :=
      hUc.comp hf.contMDiff.continuous.continuousOn fun a ha => (hin a.1 a.2 ha.2).1
    have hconst : ∀ t, ∀ s ∈ Ioc (0 : ℝ) r₁, U (f (t, s)) ∈ C.chart k '' ball 0 1 := by
      intro t s hs
      have hpre := (isPreconnected_univ.prod isPreconnected_Ioc).image _ hcont
      have hmem : ∀ a ∈ (univ : Set ℝ) ×ˢ Ioc 0 r₁,
          (fun a => U (f a)) a ∈ (fun a => U (f a)) '' (univ ×ˢ Ioc 0 r₁) :=
        fun a => mem_image_of_mem _
      refine hpre.subset_left_of_subset_union (hop k _ isOpen_ball)
        (isOpen_iUnion fun l : {l // l ≠ k} => hop l (ball 0 1) isOpen_ball)
        (disjoint_iUnion_right.2 fun l =>
          (C.disjoint_chart l.2.symm).mono (image_subset_range _ _) (image_subset_range _ _))
        ?_ ⟨_, hmem (0, r₁) ⟨trivial, hr₁, le_rfl⟩, hk⟩ (hmem (t, s) ⟨trivial, hs⟩)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hin a.1 a.2 ha.2).2
      rcases eq_or_ne l k with rfl | hlk
      exacts [Or.inl hl, Or.inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩)]
    refine ⟨k, tendsto_nhds.2 fun V hV hkV => ?_, ?_⟩
    · obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
        ((hV.preimage (C.isLocalDiffeomorph_chart k).contMDiff.continuous).mem_nhds hkV)
      obtain ⟨r, hr, hrin⟩ := key δ hδ
      filter_upwards [prod_mem_prod univ_mem (Ioc_mem_nhdsGT (lt_min hr hr₁))] with a ha
      obtain ⟨l, v, hv, hva⟩ :=
        mem_iUnion.1 (hrin a.1 a.2 ⟨ha.2.1, ha.2.2.trans (min_le_left _ _)⟩).2
      obtain ⟨v', -, hv'a⟩ := hconst a.1 a.2 ⟨ha.2.1, ha.2.2.trans (min_le_right _ _)⟩
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (C.disjoint_chart hlk) ⟨v, hva⟩ ⟨v', hv'a⟩
      show U (f a) ∈ V
      exact hva ▸ hδV hv
    · filter_upwards [prod_mem_prod univ_mem (Ioc_mem_nhdsGT hr₁)] with a ha
      exact (hin a.1 a.2 ha.2).1
  -- the capped surface without the point over `q` is a plane
  obtain ⟨k₀, -, -⟩ := hend ⟨0, hg⟩ _ (hb ⟨0, hg⟩).1 (hb ⟨0, hg⟩).2
  obtain ⟨φ, hl, hi, hr⟩ := C.exists_plane_of_separates (fun δ hδ => by
    rw [hR] at hδ ⊢
    exact x.maximal δ fun i => disjoint_left.2 fun p hp hp' => hδ hp' (mem_iUnion.2 ⟨i, hp⟩)) k₀
  obtain ⟨G, hG, -, hGq⟩ := exists_diffeomorph_apply_eq C.surface.orientation
    (P := fun _ : Fin 1 => C.chart k₀ 0) (Q := fun _ : Fin 1 => U q)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨D, rfl⟩ := hG.exists_diffeomorph
  have hφr : range (D ∘ φ) = {U q}ᶜ := by
    rw [range_comp, hr, image_compl_eq (f := ⇑D) D.bijective, image_singleton, hGq 0]
  obtain ⟨ψ, h1, h2, h3⟩ := exists_planeMap_of_comp hZo hTd C.injOn_toRegion
    (fun v => IsLocalDiffeomorphAt.comp (𝓡 2) _ (hl v) (D.isLocalDiffeomorph _))
    (D.injective.comp hi) hφr
  rw [hTW, (hU q hq).2] at h1 h2 h3
  refine ⟨ψ, h1, h2, fun i f hf hcore => ?_⟩
  obtain ⟨k, hk, hev⟩ := hend i f hf hcore
  obtain ⟨ζ, hζ, hlim⟩ := h3 (C.chart k 0) ⟨k, rfl⟩ fun e => (hU q hq).1 ⟨k, e⟩
  exact ⟨ζ, hζ, hlim _ hk (hev.mono fun a ha => hU _ ha)⟩

end CutVertex

end Canon
