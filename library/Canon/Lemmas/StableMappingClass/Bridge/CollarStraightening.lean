/-
Mapping classes of a surface with boundary have representatives that are the identity near the
boundary.
-/
import Canon.Lemmas.StableMappingClass.Bridge.CollarGermIsotopy
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy

/-!
# Straightening diffeomorphisms near the boundary

A diffeomorphism of a compact surface fixing the boundary pointwise differs from one which is the
identity near the boundary by diffeomorphisms carried by a collar and isotopic to the identity
relative to the boundary.

## Main results

* `StableMappingClass.exists_isotopy_mul_mem_nearFixing`: the isotopy may be kept off a closed set
  of interior points.
* `StableMappingClass.exists_smoothIsotopicToOne_mul_mem_nearFixing`.
* `StableMappingClass.exists_mem_nearFixing_mk_eq`: every mapping class has a representative which
  is the identity near the boundary.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

omit [CompactSpace S] in
/-- A diffeotopy carried by a collar of the boundary is an isotopy through diffeomorphisms fixing
the boundary; it fixes the points off the collar. -/
theorem exists_isotopy_collarMap
    {N : Type} [TopologicalSpace N] [CompactSpace N]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [ChartedSpace G N]
    {c : EuclideanHalfSpace 1 × N → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (hb : ∀ b ∈ (𝓡∂ 2).boundary S, ∃ x, c (Manifold.halfLineMk 0, x) = b)
    {Φ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)} {R : ℝ} (hΦ : IsCollarIsotopy Φ R) :
    ∃ k : ℝ → diffeoGroup o (∅ : Set S),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S => (k w.1 : S ≃ₜ S) w.2) ∧
      k 0 = 1 ∧ ∀ t w, (k t : S ≃ₜ S) w = Manifold.collarMap c (Φ t) w := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hj := contMDiff_uncurry_collarMap hc hinj hΦ
  set D := fun t => Manifold.collarMapDiffeomorph hc hinj (Φ t) (hΦ.fix_far t) with hD
  have h0 : ∀ w, Manifold.collarMap c (Φ 0) w = w := fun w => by
    rw [show (Φ 0 : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id from funext hΦ.zero,
      Manifold.collarMap_id hinj]
  have hpres : ∀ t, o.Preserves o (Manifold.collarMap c (Φ t)) :=
    Manifold.Orientation.preserves_of_family o (F := fun t => Manifold.collarMap c (Φ t)) hj
      (fun t p => (((D t).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (by
        rw [show Manifold.collarMap c (Φ 0) = id from funext h0]
        exact Manifold.Orientation.Preserves.id o)
  have hmem : ∀ t, (D t).toHomeomorph ∈ diffeoGroup o (∅ : Set S) := fun t =>
    ⟨⟨⟨(D t).contMDiff, (D t).symm.contMDiff, hpres t⟩, fun b hb' => by
      obtain ⟨x, rfl⟩ := hb b hb'
      change Manifold.collarMap c (Φ t) (c (Manifold.halfLineMk 0, x)) = _
      rw [Manifold.collarMap_apply hinj, hΦ.fix_end]⟩, image_empty _⟩
  exact ⟨fun t => ⟨_, hmem t⟩, hj, Subtype.ext (Homeomorph.ext h0), fun t w => rfl⟩

/-- **Straightening near the boundary, away from a closed set of interior points.**  A
diffeomorphism fixing the boundary becomes the identity near the boundary after composition with
the end of an isotopy which starts at the identity and fixes the given set. -/
theorem exists_isotopy_mul_mem_nearFixing (f : diffeoGroup o (∅ : Set S)) {K : Set S}
    (hK : IsClosed K) (hKb : ∀ b ∈ (𝓡∂ 2).boundary S, b ∉ K) :
    ∃ R : ℝ → diffeoGroup o (∅ : Set S),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S => (R w.1 : S ≃ₜ S) w.2) ∧
      R 0 = 1 ∧ (∀ t, ∀ y ∈ K, (R t : S ≃ₜ S) y = y) ∧
      ((R 1 * f : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) ∈ nearFixing o := by
  rcases isEmpty_or_nonempty ((𝓡∂ 2).boundary S) with hN | hN
  · exact ⟨fun _ => 1, contMDiff_snd, rfl, fun _ _ _ => rfl, (1 * f).2,
      fun b hb => (hN.false ⟨b, hb⟩).elim⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  obtain ⟨c₁, hc₁, hce, hc₁0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 1) (M := S)
  -- the collar cut down off the closed set
  obtain ⟨δ₁, hδ₁, hδK⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hc₁.contMDiff.continuous) fun x => by
      show c₁ (Manifold.halfLineMk 0, x) ∈ Kᶜ
      rw [hc₁0]
      exact hKb _ x.2
  set c := Manifold.shrunkCollar c₁ δ₁ with hcdef
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c :=
    Manifold.isLocalDiffeomorph_shrunkCollar hc₁ hδ₁
  have hcinj : Injective c := Manifold.injective_shrunkCollar hce.injective hδ₁
  have hc0 : ∀ x, c (Manifold.halfLineMk 0, x) = x := fun x =>
    (Manifold.shrunkCollar_of_lt hδ₁ (by
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ₁ / 4
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      linarith)).trans (hc₁0 x)
  have hcK : ∀ y ∈ K, y ∉ range c := by
    rintro _ hy ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := Manifold.shrunkCollar_mem_image c₁ hδ₁ p
    exact hδK q hq (show c₁ q ∈ K by rw [hqp]; exact hy)
  -- the diffeomorphism read in the collar
  set f₀ : S ≃ₜ S := (f : S ≃ₜ S) with hf₀
  let D : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    ⟨f₀.toEquiv, contMDiff_of_mem_diffeoGroup f.2, contMDiff_symm_of_mem_diffeoGroup f.2⟩
  set U := c ⁻¹' (f₀ ⁻¹' range c) with hUdef
  set V := c ⁻¹' (f₀.symm ⁻¹' range c) with hVdef
  set g : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S :=
    fun p => invFun c (f₀ (c p)) with hg
  set h : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S :=
    fun p => invFun c (f₀.symm (c p)) with hh
  have hgspec : ∀ p ∈ U, c (g p) = f₀ (c p) := fun p hp => invFun_eq hp
  have hhspec : ∀ q ∈ V, c (h q) = f₀.symm (c q) := fun q hq => invFun_eq hq
  have hfix : ∀ x : (𝓡∂ 2).boundary S, f₀ x = x := fun x => f.2.1.2 _ x.2
  have hU0 : ∀ x, (Manifold.halfLineMk 0, x) ∈ U := fun x => ⟨(Manifold.halfLineMk 0, x), by
    rw [hc0, hfix]⟩
  have hV0 : ∀ x, (Manifold.halfLineMk 0, x) ∈ V := fun x => ⟨(Manifold.halfLineMk 0, x), by
    rw [hc0, eq_comm, Homeomorph.symm_apply_eq, hfix]⟩
  have hUo : IsOpen U := (hc.isOpen_range.preimage f₀.continuous).preimage hc.contMDiff.continuous
  have hVo : IsOpen V :=
    (hc.isOpen_range.preimage f₀.symm.continuous).preimage hc.contMDiff.continuous
  have hhg : ∀ p ∈ U, h (g p) = p := fun p hp => by
    simp only [hh]
    rw [hgspec p hp, f₀.symm_apply_apply]
    exact leftInverse_invFun hcinj p
  have hgh : ∀ q ∈ V, g (h q) = q := fun q hq => by
    simp only [hg]
    rw [hhspec q hq, f₀.apply_symm_apply]
    exact leftInverse_invFun hcinj q
  have hgloc : ∀ p ∈ U,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hcinj (hc (g p)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (hc p) (D.isLocalDiffeomorph (c p))) ?_
    filter_upwards [hUo.mem_nhds hp] with p' hp'
    exact (hgspec p' hp').symm
  have hhloc : ∀ q ∈ V,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ h q := fun q hq => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hcinj (hc (h q)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (hc q) (D.symm.isLocalDiffeomorph (c q))) ?_
    filter_upwards [hVo.mem_nhds hq] with q' hq'
    exact (hhspec q' hq').symm
  have hg0 : ∀ x, g (Manifold.halfLineMk 0, x) = (Manifold.halfLineMk 0, x) := fun x =>
    hcinj (by rw [hgspec _ (hU0 x), hc0, hfix])
  obtain ⟨Φ, Ψ, ε, R, hε, hΦ, hΨ, hnear⟩ :=
    exists_isCollarIsotopy_eq_germ hUo hVo hU0 hV0 hhg hgh hgloc hhloc hg0
  have hb : ∀ b ∈ (𝓡∂ 2).boundary S, ∃ x, c (Manifold.halfLineMk 0, x) = b := fun b hb =>
    ⟨⟨b, hb⟩, hc0 _⟩
  obtain ⟨kΦ, hkΦs, hkΦ0, hkΦc⟩ := exists_isotopy_collarMap (o := o) hc hcinj hb hΦ
  obtain ⟨kΨ, hkΨs, hkΨ0, hkΨc⟩ := exists_isotopy_collarMap (o := o) hc hcinj hb hΨ
  have hoff : ∀ (k : ℝ → diffeoGroup o (∅ : Set S))
      (Θ : ℝ → (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S)
        ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯ (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S))
      (R : ℝ), IsCollarIsotopy Θ R →
      (∀ t w, (k t : S ≃ₜ S) w = Manifold.collarMap c (Θ t) w) →
      ∀ t, ∀ y ∈ K, (k t : S ≃ₜ S) y = y := fun k Θ R hΘ hk t y hy =>
    (hk t y).trans (Manifold.collarMap_of_notMem_image hcinj (hΘ.fix_far t)
      fun h => hcK y hy (image_subset_range _ _ h))
  refine ⟨fun t => (kΦ 1)⁻¹ * kΦ (1 - t) * kΨ t, ?_, by simp [hkΨ0], fun t y hy => ?_,
    ((kΦ 1)⁻¹ * kΦ (1 - 1) * kΨ 1 * f).2, fun b hb' => ?_⟩
  · exact (contMDiff_symm_of_mem_diffeoGroup (kΦ 1).2).comp (hkΦs.comp
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk hkΨs))
  · show (kΦ 1 : S ≃ₜ S).symm ((kΦ (1 - t) : S ≃ₜ S) ((kΨ t : S ≃ₜ S) y)) = y
    rw [hoff kΨ Ψ R hΨ hkΨc t y hy, hoff kΦ Φ R hΦ hkΦc _ y hy, Homeomorph.symm_apply_eq,
      hoff kΦ Φ R hΦ hkΦc _ y hy]
  obtain ⟨δ, hδ, hδU⟩ := Manifold.exists_forall_halfLineCoord_lt_mem hUo hU0
  have hopen : IsOpen (c '' {p | Manifold.halfLineCoord p.1 < min ε δ}) :=
    hc.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)
  have hbm : b ∈ c '' {p | Manifold.halfLineCoord p.1 < min ε δ} := by
    refine ⟨(Manifold.halfLineMk 0, ⟨b, hb'⟩), ?_, hc0 _⟩
    change Manifold.halfLineCoord (Manifold.halfLineMk 0) < min ε δ
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact lt_min hε hδ
  filter_upwards [hopen.mem_nhds hbm] with _ ⟨p, hp, hpx⟩
  subst hpx
  change (kΦ 1 : S ≃ₜ S).symm ((kΦ (1 - 1) : S ≃ₜ S) ((kΨ 1 : S ≃ₜ S) (f₀ (c p)))) = c p
  rw [sub_self, hkΦ0]
  change (kΦ 1 : S ≃ₜ S).symm ((kΨ 1 : S ≃ₜ S) (f₀ (c p))) = c p
  rw [Homeomorph.symm_apply_eq, ← hgspec p (hδU p (hp.trans_le (min_le_right _ _))), hkΦc, hkΨc,
    Manifold.collarMap_apply hcinj, Manifold.collarMap_apply hcinj,
    hnear p (hp.trans_le (min_le_left _ _))]

/-- **Straightening near the boundary.**  A diffeomorphism fixing the boundary becomes the
identity near the boundary after composition with one isotopic to the identity relative to the
boundary. -/
theorem exists_smoothIsotopicToOne_mul_mem_nearFixing (f : diffeoGroup o (∅ : Set S)) :
    ∃ k ∈ smoothIsotopicToOne o (∅ : Set S),
      ((k * f : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) ∈ nearFixing o := by
  obtain ⟨R, hR, hR0, -, hnear⟩ :=
    exists_isotopy_mul_mem_nearFixing f isClosed_empty fun _ _ h => h
  exact ⟨R 1, SmoothIsotopicThrough.symm ⟨fun t => (R t : S ≃ₜ S), fun t => (R t).2, hR,
    by simp only [hR0]; rfl, rfl⟩, hnear⟩

/-- Every mapping class has a representative which is the identity near the boundary. -/
theorem exists_mem_nearFixing_mk_eq (φ : Mod o (∅ : Set S)) :
    ∃ f : nearFixing o, QuotientGroup.mk ⟨f, nearFixing_le f.2⟩ = φ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨k, hk, hkf⟩ := exists_smoothIsotopicToOne_mul_mem_nearFixing f
  refine ⟨⟨_, hkf⟩, ?_⟩
  change QuotientGroup.mk (k * f) = (QuotientGroup.mk f : Mod o (∅ : Set S))
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).2 hk, one_mul]

end StableMappingClass
