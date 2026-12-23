import Canon.Other.Proofs.Lemmas.Manifold.Interior.Preconnected
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelConnected
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelInduction
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedRegular
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TopLevel

/-!
# The parts of a filling below and above the middle dimension

For an ordered Morse function the level under the critical points of index two carries a spin
structure of residue zero, and that over them one of the residue of the boundary.

## Main results

* `Canon.Bordism.exists_presentsSpin_low`;
* `Canon.Bordism.exists_presentsSpin_high`, `Canon.Bordism.exists_presentsSpin_high_closed`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {g : X → ℝ} {p : X} {i : ℕ} {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}

/-- Along an axis of a Morse chart the function runs to the side of the sign of the axis. -/
theorem IsMorseChart.exists_lt_apply (h : IsMorseChart g p i χ) {U : Set X} (hU : U ∈ 𝓝 p)
    (l : Fin n) : ∃ x ∈ U, 0 < morseSign i l * (g x - g p) := by
  obtain ⟨-, hp, h0, heq⟩ := h
  have hline : Tendsto (fun t : ℝ => t • (EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin n)))
      (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (((continuous_id'.smul (continuous_const
      (y := (EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin n))))).tendsto' (0 : ℝ) 0
        (zero_smul ℝ (EuclideanSpace.single l (1 : ℝ)))) :)
  have hsym : Tendsto χ.symm (𝓝 0) (𝓝 p) := by
    have hc : ContinuousAt χ.symm (χ p) := χ.continuousAt_symm (χ.map_source hp)
    rwa [ContinuousAt, χ.left_inv hp, h0] at hc
  obtain ⟨t, ⟨ht, htU⟩, ht0⟩ :=
    ((hline.eventually ((χ.open_target.eventually_mem (h0 ▸ χ.map_source hp)).and
      (hsym.eventually hU))).and self_mem_nhdsWithin).exists
  refine ⟨_, htU, ?_⟩
  have hs : morseSign i l * morseSign i l = 1 := by rw [morseSign]; split <;> norm_num
  rw [heq _ (χ.map_target ht), χ.right_inv ht, add_sub_cancel_left]
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
  simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
  rw [← mul_assoc, hs, one_mul]
  exact lt_of_le_of_ne (sq_nonneg t) fun e => ht0 (pow_eq_zero_iff two_ne_zero |>.1 e.symm)

namespace Bordism

variable {M N : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}

/-- On the interior distinct critical points keep distinct values. -/
private theorem injOn_criticalPoints_interior
    (hA : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) :
    InjOn (f ∘ W.interiorIncl) {p | IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p} :=
  fun p hp q hq e => W.isOpenEmbedding_interiorIncl.injective (hA.injOn_criticalPoints
    ((W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 p).1 hp)
    ((W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 q).1 hq) e)

/-- The value one is not taken in the interior. -/
private theorem interiorIncl_lt_one (hA : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (x : W.Interior) : f (W.interiorIncl x) ≠ 1 := fun h => by
  have hb : W.interiorIncl x ∈ (collarModel 3).boundary W.carrier := by
    rw [hA.boundary_eq, empty_union, ← hA.preimage_one]; exact h
  exact ((collarModel 3).disjoint_interior_boundary).le_bot
    ⟨W.isInteriorPoint_interiorIncl x, hb⟩

/-- The index of an interior critical point is at most four and read off a Morse chart. -/
private theorem hasMorseIndex_min (hf : IsMorseFunction (collarModel 3) f) {p : W.Interior} {i : ℕ}
    {χ : OpenPartialHomeomorph W.Interior (EuclideanSpace ℝ (Fin 4))}
    (h : IsMorseChart (f ∘ W.interiorIncl) p i χ) :
    HasMorseIndex 4 (f ∘ W.interiorIncl) p (hessianIndex (collarModel 3) f (W.interiorIncl p)) ∧
      hessianIndex (collarModel 3) f (W.interiorIncl p) = min i 4 := by
  have hs : ∀ l : Fin 4, morseSign (min i 4) l = morseSign i l := fun l => by
    have := l.2
    simp only [morseSign, lt_min_iff, this, and_true]
  have h' : IsMorseChart (f ∘ W.interiorIncl) p (min i 4) χ :=
    ⟨h.1, h.2.1, h.2.2.1, fun x hx => by rw [h.2.2.2 x hx]; simp only [hs]⟩
  have e := W.hessianIndex_interiorIncl hf (min_le_right i 4) h'
  exact ⟨⟨e ▸ min_le_right i 4, χ, e ▸ h'⟩, e⟩

/-- Near a critical point of positive index the function goes below its value, near one of index
less than four above. -/
private theorem index_of_isMinOn (hf : IsMorseFunction (collarModel 3) f) {p : W.Interior} {i : ℕ}
    {χ : OpenPartialHomeomorph W.Interior (EuclideanSpace ℝ (Fin 4))}
    (h : IsMorseChart (f ∘ W.interiorIncl) p i χ) :
    (IsMinOn f univ (W.interiorIncl p) → hessianIndex (collarModel 3) f (W.interiorIncl p) = 0) ∧
      (IsMaxOn f univ (W.interiorIncl p) →
        hessianIndex (collarModel 3) f (W.interiorIncl p) = 4) := by
  obtain ⟨-, e⟩ := hasMorseIndex_min hf h
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> rw [e] <;> by_contra hi
  · obtain ⟨x, -, hx⟩ := h.exists_lt_apply univ_mem (0 : Fin 4)
    rw [morseSign, if_pos (show ((0 : Fin 4) : ℕ) < i by
      by_contra h0; exact hi (by simp at h0 ⊢; omega))] at hx
    simp only [comp_apply] at hx
    have hle := hm (mem_univ (W.interiorIncl x))
    simp only [mem_ofPred_eq] at hle
    linarith
  · obtain ⟨x, -, hx⟩ := h.exists_lt_apply univ_mem (Fin.last 3)
    rw [morseSign, if_neg (show ¬ ((Fin.last 3 : Fin 4) : ℕ) < i from
      fun h3 => hi (by rw [Fin.val_last] at h3; omega))] at hx
    simp only [comp_apply] at hx
    have hle := hm (mem_univ (W.interiorIncl x))
    simp only [mem_ofPred_eq] at hle
    linarith

section

variable [ConnectedSpace W.carrier] (hf : W.IsOrderedMorse f a b)
  (hc : ∀ p, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
    ∃ i χ, IsMorseChart (n := 4) (f ∘ W.interiorIncl) p i χ)
include hf hc

/-- The dividing levels are connected. -/
private theorem connectedSpace_level {c : ℝ} (hcab : c = a ∨ c = b)
    (hι : W.IsRegularLevel f c ι) : ConnectedSpace N.carrier := by
  have hA := hf.isAdapted
  have hfc := hA.isMorse.1.continuous
  obtain ⟨v, φ, hv, hφ⟩ := exists_isGradientLike_interior hA hc
  set g := f ∘ W.interiorIncl
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := hA.isMorse.1.comp W.contMDiff_interiorIncl
  have hcr : ∀ {p}, IsCriticalPoint (𝓡 4) g p →
      IsCriticalPoint (collarModel 3) f (W.interiorIncl p) :=
    fun hp => (W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 _).1 hp
  have hc1 : c < 1 := by rcases hcab with rfl | rfl <;> linarith [hf.lt, hf.lt_one]
  have hne : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c := fun p hp => by
    rcases hcab with rfl | rfl
    exacts [(hf.ne_value _ (hcr hp)).1, (hf.ne_value _ (hcr hp)).2]
  have hinj : InjOn g {p | IsCriticalPoint (𝓡 4) g p} := fun p hp q hq e =>
    W.isOpenEmbedding_interiorIncl.injective (hA.injOn_criticalPoints (hcr hp) (hcr hq) e)
  have hK : ∀ x, IsCompact (g ⁻¹' uIcc (g x) c) := fun x =>
    (isCompact_interior_sublevel hA (c := max (g x) c) (max_lt
      ((hA.mem_Icc _).2.lt_of_ne (interiorIncl_lt_one hA x)) hc1)).of_isClosed_subset
      (isClosed_Icc.preimage hg.continuous) fun z hz => hz.2
  have : PreconnectedSpace W.Interior :=
    Subtype.preconnectedSpace (isPreconnected_manifold_interior (I := collarModel 3))
  have hidx : ∀ p i (χ : OpenPartialHomeomorph W.Interior (EuclideanSpace ℝ (Fin 4))),
      IsMorseChart g p i χ → (f (W.interiorIncl p) < c → min i 4 + 2 ≤ 4) ∧
        (c < f (W.interiorIncl p) → 2 ≤ min i 4) := fun p i χ hχ => by
    obtain ⟨-, e⟩ := hasMorseIndex_min hA.isMorse hχ
    have hp := hcr (hχ.isNondegenerateCriticalPoint
      (hg.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1
    obtain ⟨h1, h2⟩ := hf.ne_value _ hp
    rw [← e]
    rcases lt_or_gt_of_ne h1 with hlo | hlo
    · have := hf.index_low _ hp hlo
      exact ⟨fun _ => by omega,
        fun h => absurd h (by rcases hcab with rfl | rfl <;> linarith [hf.lt])⟩
    rcases lt_or_gt_of_ne h2 with hhi | hhi
    · have := hf.index_middle _ hp ⟨hlo, hhi⟩
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    · have := hf.index_high _ hp hhi
      exact ⟨fun h => absurd h (by rcases hcab with rfl | rfl <;> linarith [hf.lt]),
        fun _ => by omega⟩
  have hfin := finite_criticalPoints_interior hA
  have hpre : IsPreconnected (g ⁻¹' {c}) := hv.isPreconnected_level hφ hg hne hinj hfin hK
    (fun p i χ hχ hp => by have := (hidx p i χ hχ).1 hp; omega)
    fun p i χ hχ hp => le_trans ((hidx p i χ hχ).2 hp) (min_le_left _ _)
  have himg : W.interiorIncl '' (g ⁻¹' {c}) = range ι := by
    rw [hι.range_eq]
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · obtain ⟨x, rfl⟩ := W.range_interiorIncl.ge (hι.isInteriorPoint z hz)
      exact ⟨x, hz, rfl⟩
  have hN : IsPreconnected (univ : Set N.carrier) := by
    rw [← hι.isEmbedding.isInducing.isPreconnected_image, image_univ, ← himg]
    exact hpre.image _ W.contMDiff_interiorIncl.continuous.continuousOn
  -- the level lies between the extreme values
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hfc.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.continuousOn
  have hbd : ∀ {x}, ¬ (collarModel 3).IsInteriorPoint x → f x = 1 := fun {x} hx => by
    have : x ∈ (∅ : Set W.carrier) ∪ W.inBoundary := hA.boundary_eq ▸
      ((collarModel 3).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx
    rwa [empty_union, ← hA.preimage_one] at this
  have hext : ∀ {x}, (collarModel 3).IsInteriorPoint x → IsLocalExtr f x →
      ∃ p i χ, W.interiorIncl p = x ∧ IsMorseChart g p i χ ∧ IsCriticalPoint (collarModel 3) f x :=
    fun {x} hx he => by
      obtain ⟨p, rfl⟩ := W.range_interiorIncl.ge hx
      have hcx := isCriticalPoint_of_isLocalExtr hA.isMorse.1 hx he
      obtain ⟨i, χ, hχ⟩ := hc p ((W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 p).2 hcx)
      exact ⟨p, i, χ, rfl, hχ, hcx⟩
  have hca : a ≤ c := by rcases hcab with rfl | rfl <;> linarith [hf.lt]
  have hcb : c ≤ b := by rcases hcab with rfl | rfl <;> linarith [hf.lt]
  have hzc : f z < c := by
    by_cases hzi : (collarModel 3).IsInteriorPoint z
    · obtain ⟨p, i, χ, rfl, hχ, hcz⟩ := hext hzi (Or.inl (hz.isLocalMin univ_mem))
      have h0 := (index_of_isMinOn hA.isMorse hχ).1 hz
      obtain ⟨h1, h2⟩ := hf.ne_value _ hcz
      refine lt_of_lt_of_le (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) h1) hca
      rcases lt_or_gt_of_ne h2 with h | h
      · have := hf.index_middle _ hcz ⟨hlt, h⟩
        omega
      · have := hf.index_high _ hcz h
        omega
    · have hconst : f = fun _ => (1 : ℝ) := funext fun x =>
        le_antisymm (hA.mem_Icc x).2 (hbd hzi ▸ hz (mem_univ x))
      exact absurd (hA.criticalValue_mem_Ioo (x := z)
        ⟨hA.isMorse.1.mdifferentiableAt (by simp), by rw [hconst, mfderiv_const]⟩).2
        (hbd hzi).not_lt
  have hyc : c < f y := by
    by_cases hyi : (collarModel 3).IsInteriorPoint y
    · obtain ⟨p, i, χ, rfl, hχ, hcy⟩ := hext hyi (Or.inr (hy.isLocalMax univ_mem))
      have h4 := (index_of_isMinOn hA.isMorse hχ).2 hy
      obtain ⟨h1, h2⟩ := hf.ne_value _ hcy
      refine lt_of_le_of_lt hcb (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm h2))
      rcases lt_or_gt_of_ne h1 with h | h
      · have := hf.index_low _ hcy h
        omega
      · have := hf.index_middle _ hcy ⟨h, hlt⟩
        omega
    · rw [hbd hyi]; exact hc1
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ y)
    hfc.continuousOn ⟨hzc.le, hyc.le⟩
  obtain ⟨x, -⟩ : w ∈ range ι := hι.range_eq ▸ hw
  exact { toPreconnectedSpace := ⟨hN⟩, toNonempty := ⟨x⟩ }

end

/-- Below the first dividing value a filling is presented: the level there with the spin structure
restricted from the filling has residue zero. -/
theorem exists_presentsSpin_low [ConnectedSpace W.carrier] (hf : W.IsOrderedMorse f a b)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    (hι : W.IsRegularLevel f a ι) (hs : W.RestrictsTo τ f ι s) :
    ∃ F C, SpatialFramedLink.PresentsSpin F C s ∧ SpatialFramedLink.HasRokhlinResidue F C 0 := by
  obtain ⟨f', hf', hseta, hsetb, hev, hc⟩ := hf.exists_morseChart
  have hι' := hι.congr hseta fun x hx => hev x (.inl hx)
  have hs' := hs.congr fun x => hev (ι x) (.inl (hι.range_eq.subset (mem_range_self x)))
  have := connectedSpace_level hf' hc (.inl rfl) hι'
  have hA := hf'.isAdapted
  obtain ⟨v, φ, hv, hφ⟩ := exists_isGradientLike_interior hA hc
  set g := f' ∘ W.interiorIncl
  have h0 : g ⁻¹' {0} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have : W.interiorIncl x ∈ f' ⁻¹' {0} := hx
    rwa [hA.preimage_zero] at this
  have hP : IsPresentedLevel hv.1 (W.interiorSpin τ) g a 0 False := by
    refine (isPresentedLevel_of_empty hv.1 (W.interiorSpin τ) h0 False).of_low_indices hv hφ
      (hA.isMorse.1.comp W.contMDiff_interiorIncl) (injOn_criticalPoints_interior hA)
      hf.zero_lt.le ((isCompact_interior_sublevel hA (c := a) (hf.lt.trans hf.lt_one)
        ).of_isClosed_subset (isClosed_Icc.preimage
          (hA.isMorse.1.comp W.contMDiff_interiorIncl).continuous) fun x hx => hx.2)
      ((finite_criticalPoints_interior hA).subset fun q hq => hq.1) (fun q hq => ?_)
      fun q hq hI => ?_
    · have hcq := (W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 q).1 hq
      exact ⟨(hA.criticalValue_mem_Ioo hcq).1.ne', (hf'.ne_value _ hcq).1⟩
    · have hcq := (W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 q).1 hq
      obtain ⟨i, χ, hχ⟩ := hc q hq
      exact ⟨_, hf'.index_low _ hcq (lt_of_le_of_ne hI.2 (hf'.ne_value _ hcq).1),
        (hasMorseIndex_min hA.isMorse hχ).1⟩
  exact hP.exists_presentsSpin hA.isMorse.1 hv hι' hs'

/-- A presentation of a level above all critical values gives one of the second dividing level
with the same residue. -/
private theorem exists_presentsSpin_of_upper
    (hA : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (hidx : ∀ x, IsCriticalPoint (collarModel 3) f x → b < f x →
      3 ≤ hessianIndex (collarModel 3) f x)
    (hne : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ≠ b)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      ∃ i χ, IsMorseChart (n := 4) (f ∘ W.interiorIncl) p i χ)
    {v : W.Interior → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → W.Interior → W.Interior}
    (hv : IsGradientLike (f ∘ W.interiorIncl) v) (hφ : IsFlowOf φ v)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    [ConnectedSpace N.carrier] (hι : W.IsRegularLevel f b ι) (hs : W.RestrictsTo τ f ι s)
    {c : ℝ} (hbc : b ≤ c) (hc1 : c < 1) (hlt : ∀ x, IsCriticalPoint (collarModel 3) f x → f x < c)
    {m : ZMod 16} {fl : Prop}
    (hP : IsPresentedLevel hv.1 (W.interiorSpin τ) (f ∘ W.interiorIncl) c m fl) :
    ∃ F C, SpatialFramedLink.PresentsSpin F C s ∧ SpatialFramedLink.HasRokhlinResidue F C m := by
  refine (hP.of_high_indices (a := b) hv hφ (hA.isMorse.1.comp W.contMDiff_interiorIncl)
    (injOn_criticalPoints_interior hA) hbc ((isCompact_interior_sublevel hA hc1).of_isClosed_subset
      (isClosed_Icc.preimage (hA.isMorse.1.comp W.contMDiff_interiorIncl).continuous)
      fun x hx => hx.2) ((finite_criticalPoints_interior hA).subset fun q hq => hq.1)
    (fun q hq => ?_) fun q hq hI => ?_).exists_presentsSpin hA.isMorse.1 hv hι hs
  · have hcq := (W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 q).1 hq
    exact ⟨hne _ hcq, (hlt _ hcq).ne⟩
  · have hcq := (W.isCriticalPoint_interiorIncl_iff hA.isMorse.1 q).1 hq
    obtain ⟨i, χ, hχ⟩ := hc q hq
    exact ⟨_, hidx _ hcq (lt_of_le_of_ne hI.1 (hne _ hcq).symm),
      (hasMorseIndex_min hA.isMorse hχ).1⟩

/-- Above the second dividing value the residue of the boundary with its spin structure descends
to the level there. -/
theorem exists_presentsSpin_high [ConnectedSpace W.carrier] [ConnectedSpace M.carrier]
    (hf : W.IsOrderedMorse f a b) {τ : ManifoldSpinStructure W.orientation 4}
    {σ : ManifoldSpinStructure M.orientation 3} (hτ : W.IsSpinExtension τ σ)
    {F : SpatialFramedLink} {C : Finset (Fin F.numComponents)} {m : ZMod 16}
    (hF : F.PresentsSpin C σ) (hm : F.HasRokhlinResidue C m)
    {s : ManifoldSpinStructure N.orientation 3}
    (hι : W.IsRegularLevel f b ι) (hs : W.RestrictsTo τ f ι s) :
    ∃ G C', SpatialFramedLink.PresentsSpin G C' s ∧ SpatialFramedLink.HasRokhlinResidue G C' m := by
  obtain ⟨f', hf', hseta, hsetb, hev, hc⟩ := hf.exists_morseChart
  have hι' := hι.congr hsetb fun x hx => hev x (.inr hx)
  have hs' := hs.congr fun x => hev (ι x) (.inr (hι.range_eq.subset (mem_range_self x)))
  have := connectedSpace_level hf' hc (.inr rfl) hι'
  have hA := hf'.isAdapted
  obtain ⟨v, φ, hv, hφ⟩ := exists_isGradientLike_interior hA hc
  obtain ⟨ε, hε, htop⟩ := W.exists_topLevel hA
  obtain ⟨c, ⟨⟨hcε, hcb⟩, hcrit⟩, hc1⟩ := ((((eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show 1 - ε < 1 by linarith))).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hf.lt_one))).and
    ((hA.finite_criticalPoints.eventually_all (l := 𝓝[<] (1 : ℝ))).2 fun x hx =>
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (hA.criticalValue_mem_Ioo hx).2))).and self_mem_nhdsWithin).exists
  obtain ⟨T, -, -, hT, hTσ⟩ := htop c ⟨hcε, hc1⟩
  exact exists_presentsSpin_of_upper hA hf'.index_high (fun x hx => (hf'.ne_value x hx).2) hc hv hφ
    hι' hs' hcb.le hc1 hcrit
    (isPresentedLevel_of_presentsSpin hv.1 hA.isMorse.1 hv hT ((hTσ τ σ).2 hτ) hF hm)

/-- For a closed filling the level at the second dividing value has residue zero. -/
theorem exists_presentsSpin_high_closed [ConnectedSpace W.carrier] [IsEmpty M.carrier]
    (hf : W.IsOrderedMorse f a b) {τ : ManifoldSpinStructure W.orientation 4}
    {s : ManifoldSpinStructure N.orientation 3}
    (hι : W.IsRegularLevel f b ι) (hs : W.RestrictsTo τ f ι s) :
    ∃ G C', SpatialFramedLink.PresentsSpin G C' s ∧ SpatialFramedLink.HasRokhlinResidue G C' 0 := by
  obtain ⟨f', hf', hseta, hsetb, hev, hc⟩ := hf.exists_morseChart
  have hι' := hι.congr hsetb fun x hx => hev x (.inr hx)
  have hs' := hs.congr fun x => hev (ι x) (.inr (hι.range_eq.subset (mem_range_self x)))
  have := connectedSpace_level hf' hc (.inr rfl) hι'
  have hA := hf'.isAdapted
  obtain ⟨v, φ, hv, hφ⟩ := exists_isGradientLike_interior hA hc
  obtain ⟨y, -, hy⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty hA.isMorse.1.continuous.continuousOn
  have hy1 : f' y < 1 := (hA.mem_Icc y).2.lt_of_ne fun h => by
    have : y ∈ f' ⁻¹' {1} := h
    rw [hA.preimage_one] at this
    obtain ⟨m, -⟩ := this
    exact isEmptyElim m
  obtain ⟨c, ⟨hcy, hcb⟩, hc1⟩ := (((eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds hy1)).and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds hf.lt_one))).and (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)).exists
  exact exists_presentsSpin_of_upper hA hf'.index_high (fun x hx => (hf'.ne_value x hx).2) hc hv hφ
    hι' hs' hcb.le hc1 (fun x _ => (hy (mem_univ x)).trans_lt hcy)
    (isPresentedLevel_of_empty hv.1 (W.interiorSpin τ) (eq_empty_of_forall_notMem fun x hx =>
      ((hy (mem_univ _)).trans_lt hcy).ne hx) False)

end Bordism

end Canon

end
