import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandOrbits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps

/-!
# The orbits between the two levels of a band of saddles

The orbits through the points of the lower level outside the attaching circles fill the band off
the axes of the saddle charts, each once, and carry the exterior of the attaching circles onto the
exterior of the belt circles in the upper level, preserving orientation.

## Main definitions

* `Canon.saddleLimitSet φ S κ₀ l`: the points of a level whose orbits tend to a saddle.

## Main results

* `Canon.IsSaddleWidth.image_orbit`, `Canon.IsSaddleBand.injOn_orbit`;
* `Canon.IsSaddleBand.isLocalDiffeomorphAt_orbit`;
* `Canon.IsSaddleBand.exists_climb`.
-/

noncomputable section

open Set Filter Function Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] {oX : ManifoldOrientation (𝓡 4) X}
  {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}
  {κ : Type*} {S : κ → SaddleData F V}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : ManifoldOrientation (𝓡 3) Y} {κ₀ : Y → X}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o' : ManifoldOrientation (𝓡 3) Y'} {κ₁ : Y' → X}
  {lo a b hi e δ : ℝ} {O : κ → Set X}

/-- Translations keep the limit at infinity. -/
private theorem tendsto_add_atTop (c : ℝ) : Tendsto (fun s => s + c) atTop atTop :=
  tendsto_atTop_add_const_right atTop c tendsto_id

/-- Translations keep the limit at minus infinity. -/
private theorem tendsto_add_atBot (c : ℝ) : Tendsto (fun s => s + c) atBot atBot :=
  tendsto_atBot_add_const_right atBot c tendsto_id

/-- The points of a level whose orbits tend to a saddle as the time tends to `l`. -/
def saddleLimitSet (φ : ℝ → X → X) (S : κ → SaddleData F V) (κ₀ : Y → X) (l : Filter ℝ) : Set Y :=
  {y | ∃ i, Tendsto (fun t => φ t (κ₀ y)) l (𝓝 (S i).point)}

namespace IsSaddleWidth

variable (w : IsSaddleWidth F φ S lo a hi O e δ) (B : IsSaddleBand F V φ S lo a b hi)

include w B

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The lower level meets the cores where its orbits flow into the saddles. -/
theorem mem_saddleLimitSet_atTop_iff {y : Y} (hy : F (κ₀ y) = a) (hab : a ≤ b) :
    y ∈ saddleLimitSet φ S κ₀ atTop ↔
      ∃ i u, ((u, 0) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) ∧
        (S i).chart φ e (u, 0) = κ₀ y := by
  have hI : F (κ₀ y) ∈ Ioo lo hi := hy ▸ ⟨B.lo_lt, hab.trans_lt B.lt_hi⟩
  refine ⟨fun ⟨i, hi⟩ => ⟨i, w.mem_chart_of_tendsto_atTop B hI hi⟩, ?_⟩
  rintro ⟨i, u, hu, he⟩
  have hu0 : u ≠ 0 := fun h => by
    have := (S i).apply_chart B.gradientLike (w.extent i) hu
    rw [he, hy, h, SaddleData.height] at this
    simp at this
    linarith [(B.value_mem i).1]
  exact ⟨i, he ▸ w.tendsto_chart_atTop B hu0 hu⟩

omit [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] in
/-- The upper level meets the cocores where its orbits come from the saddles. -/
theorem mem_saddleLimitSet_atBot_iff {y : Y'} (hy : F (κ₁ y) = b) (hab : a ≤ b) :
    y ∈ saddleLimitSet φ S κ₁ atBot ↔
      ∃ i v, ((0, v) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) ∧
        (S i).chart φ e (0, v) = κ₁ y := by
  have hI : F (κ₁ y) ∈ Ioo lo hi := hy ▸ ⟨B.lo_lt.trans_le hab, B.lt_hi⟩
  refine ⟨fun ⟨i, hi⟩ => ⟨i, w.mem_chart_of_tendsto_atBot B hI hi⟩, ?_⟩
  rintro ⟨i, v, hv, he⟩
  have hv0 : v ≠ 0 := fun h => by
    have := (S i).apply_chart B.gradientLike (w.extent i) hv
    rw [he, hy, h, SaddleData.height] at this
    simp at this
    linarith [(B.value_mem i).2]
  exact ⟨i, he ▸ w.tendsto_chart_atBot B hv0 hv⟩

end IsSaddleWidth

namespace IsSaddleBand

variable (B : IsSaddleBand F V φ S lo a b hi) (hab : a ≤ b)

include B

omit [T2Space X] in
/-- Whether an orbit tends to a point does not depend on the point of the orbit. -/
theorem tendsto_flow_iff {x p : X} (t : ℝ) {l : Filter ℝ}
    (hl : ∀ c : ℝ, Tendsto (fun s => s + c) l l) :
    Tendsto (fun s => φ s (φ t x)) l (𝓝 p) ↔ Tendsto (fun s => φ s x) l (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (h.comp (hl (-t))).congr fun s => ?_
    rw [comp_apply, ← B.isFlow.map_add, neg_add_cancel_right]
  · refine (h.comp (hl t)).congr fun s => ?_
    rw [comp_apply, B.isFlow.map_add]

include hab

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The orbits of the lower level outside the attaching circles meet all heights of the band. -/
theorem mem_hitDomain_level {y : Y} (hy : F (κ₀ y) = a) (hA : y ∉ saddleLimitSet φ S κ₀ atTop)
    {t : ℝ} (ht : t ∈ Ioo lo hi) : (κ₀ y, t) ∈ hitDomain 4 F φ := by
  have hI : F (κ₀ y) ∈ Icc lo hi := hy ▸ ⟨B.lo_lt.le, hab.trans B.lt_hi.le⟩
  have hnc : ¬ IsCriticalPoint (𝓡 4) F (κ₀ y) := fun hc => by
    obtain ⟨i, hi⟩ := B.exists_eq_point _ hc hI
    linarith [(B.value_mem i).1, (congrArg F hi).trans hy]
  refine ⟨hnc, ?_⟩
  rcases le_total t (F (κ₀ y)) with hle | hle
  · exact B.mem_levelReach_of_le hI (fun j hj => B.notMem_levelReach_of_tendsto_atBot hnc hj
      (B.isFlow.mem_levelReach hy)) ⟨ht.1.le, hle⟩
  · exact B.mem_levelReach_of_ge hI (fun j hj => hA ⟨j, hj⟩) ⟨hle, ht.2.le⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Back at the lower level the orbit is at its first point. -/
theorem hitPoint_orbit {y : Y} (hy : F (κ₀ y) = a) (hA : y ∉ saddleLimitSet φ S κ₀ atTop) {t : ℝ}
    (ht : t ∈ Ioo lo hi) :
    (hitPoint F φ (κ₀ y, t), a) ∈ hitDomain 4 F φ ∧
      hitPoint F φ (hitPoint F φ (κ₀ y, t), a) = κ₀ y := by
  have hd := B.mem_hitDomain_level hab hy hA ht
  have ha : (κ₀ y, a) ∈ hitDomain 4 F φ := ⟨hd.1, B.isFlow.mem_levelReach hy⟩
  refine ⟨(B.gradientLike.flow_mem_hitDomain_iff B.isFlow _).2 ha, ?_⟩
  rw [B.gradientLike.hitPoint_hitPoint B.isFlow B.contMDiff ha, ← hy,
    B.gradientLike.hitPoint_self B.isFlow B.contMDiff hd.1]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The orbits are disjoint. -/
theorem injOn_orbit (hinj : Injective κ₀) (hlev : ∀ y, F (κ₀ y) = a) :
    InjOn (fun q : Y × ℝ => hitPoint F φ (κ₀ q.1, q.2))
      ((saddleLimitSet φ S κ₀ atTop)ᶜ ×ˢ Ioo lo hi) := by
  rintro ⟨y, t⟩ ⟨hy, ht⟩ ⟨y', t'⟩ ⟨hy', ht'⟩ he
  have h1 := apply_hitPoint (B.mem_hitDomain_level hab (hlev y) hy ht)
  have h2 := apply_hitPoint (B.mem_hitDomain_level hab (hlev y') hy' ht')
  simp only at he
  rw [he, h2] at h1
  obtain rfl : t' = t := h1
  have g1 := (B.hitPoint_orbit hab (hlev y) hy ht).2
  rw [he, (B.hitPoint_orbit hab (hlev y') hy' ht').2] at g1
  exact Prod.ext (hinj g1.symm) rfl

omit hab [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space X] in
/-- Along the orbit the limits are those of its first point. -/
theorem tendsto_orbit_iff {y : Y} {t : ℝ} {p : X} {l : Filter ℝ}
    (hl : ∀ c : ℝ, Tendsto (fun s => s + c) l l) :
    Tendsto (fun s => φ s (hitPoint F φ (κ₀ y, t))) l (𝓝 p) ↔
      Tendsto (fun s => φ s (κ₀ y)) l (𝓝 p) :=
  B.tendsto_flow_iff _ hl

omit hab [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The orbits of the lower level avoid the saddles backwards. -/
theorem not_tendsto_atBot_of_mem_level {y : Y} (hy : F (κ₀ y) = a)
    (hnc : ¬ IsCriticalPoint (𝓡 4) F (κ₀ y)) (i : κ) :
    ¬ Tendsto (fun s => φ s (κ₀ y)) atBot (𝓝 (S i).point) := fun h =>
  B.notMem_levelReach_of_tendsto_atBot hnc h (B.isFlow.mem_levelReach hy)

/-- The orbit map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_orbit (hκ : IsFlowSlice oX V o κ₀) (hinj : Injective κ₀)
    (hlev : ∀ y, F (κ₀ y) = a) (hA : IsOpen (saddleLimitSet φ S κ₀ atTop)ᶜ)
    {q : Y × ℝ} (hq : q ∈ (saddleLimitSet φ S κ₀ atTop)ᶜ ×ˢ Ioo lo hi) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (fun q : Y × ℝ => hitPoint F φ (κ₀ q.1, q.2)) q := by
  have h := B.gradientLike
  set G : Y × ℝ → X := fun q => hitPoint F φ (κ₀ q.1, q.2) with hG
  set U := (saddleLimitSet φ S κ₀ atTop)ᶜ ×ˢ Ioo lo hi
  have hU : IsOpen U := hA.prod isOpen_Ioo
  have hd : ∀ p ∈ U, (κ₀ p.1, p.2) ∈ hitDomain 4 F φ := fun p hp =>
    B.mem_hitDomain_level hab (hlev _) hp.1 hp.2
  have hmap : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞
      fun p : Y × ℝ => (κ₀ p.1, p.2) :=
    (hκ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hs : ∀ p ∈ U, ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ G p := fun p hp =>
    ((h.contMDiffOn_hitPoint B.isFlow B.contMDiff).contMDiffAt
      ((h.isOpen_hitDomain B.isFlow B.contMDiff).mem_nhds (hd p hp))).comp p (hmap p)
  have : Nonempty (Y × ℝ) := ⟨q⟩
  refine isLocalDiffeomorphAt_of_injOn hU (fun p hp => (hs p hp).contMDiffWithinAt)
    (B.injOn_orbit hab hinj hlev) (fun p hp => ?_) hq
  have hGd := (hs p hp).mdifferentiableAt (n := ∞) (by simp)
  set L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) G p
  -- the height gives the second coordinate and the point at the lower level the first
  have hsnd : ∀ z, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) F (G p) (L z) = z.2 := fun z => by
    have hev : F ∘ G =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [hU.mem_nhds hp] with r hr using apply_hitPoint (hd r hr)
    have := hev.mfderiv_eq (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_comp p (B.contMDiff.mdifferentiableAt (by simp)) hGd, mfderiv_snd] at this
    exact DFunLike.congr_fun this z
  set R : X → X := fun x => hitPoint F φ (x, a)
  have hR : MDifferentiableAt (𝓡 4) (𝓡 4) R (G p) :=
    (((h.contMDiffOn_hitPoint B.isFlow B.contMDiff).contMDiffAt
      ((h.isOpen_hitDomain B.isFlow B.contMDiff).mem_nhds
        (B.hitPoint_orbit hab (hlev p.1) hp.1 hp.2).1)).comp (G p)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (n := ∞) (by simp)
  have hfst : ∀ z, mfderiv (𝓡 4) (𝓡 4) R (G p) (L z) = mfderiv (𝓡 3) (𝓡 4) κ₀ p.1 z.1 := fun z => by
    have hev : R ∘ G =ᶠ[𝓝 p] κ₀ ∘ Prod.fst := by
      filter_upwards [hU.mem_nhds hp] with r hr using
        (B.hitPoint_orbit hab (hlev r.1) hr.1 hr.2).2
    have := hev.mfderiv_eq (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 4)
    rw [mfderiv_comp p hR hGd, mfderiv_comp p (hκ.contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_fst, mfderiv_fst] at this
    exact DFunLike.congr_fun this z
  have hinjL : Injective L := (injective_iff_map_eq_zero L).2 fun z hz => by
    have h2 : z.2 = 0 := by
      rw [← hsnd z, hz]; exact map_zero _
    have h1 : z.1 = 0 := hκ.eq_zero_of_differential_eq (r := 0) (by
      rw [zero_smul]
      exact (hfst z).symm.trans ((congrArg _ hz).trans (map_zero _)))
    exact Prod.ext h1 h2
  exact ⟨hinjL, (L.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinjL⟩

/-- The orbits carry the exterior of the attaching circles onto that of the belt circles. -/
theorem exists_climb (hκ : IsFlowSlice oX V o κ₀) (hinj : Injective κ₀)
    (hrange : range κ₀ = F ⁻¹' {a}) (hA : IsOpen (saddleLimitSet φ S κ₀ atTop)ᶜ)
    (hκ' : IsFlowSlice oX V o' κ₁) (hemb : Topology.IsEmbedding κ₁)
    (hrange' : range κ₁ = F ⁻¹' {b}) (hne : ∀ y ∈ saddleLimitSet φ S κ₀ atTop, Nonempty Y') :
    ∃ C : Y → Y', (∀ y ∉ saddleLimitSet φ S κ₀ atTop, κ₁ (C y) = hitPoint F φ (κ₀ y, b)) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ C (saddleLimitSet φ S κ₀ atTop)ᶜ ∧
      InjOn C (saddleLimitSet φ S κ₀ atTop)ᶜ ∧
      C '' (saddleLimitSet φ S κ₀ atTop)ᶜ = (saddleLimitSet φ S κ₁ atBot)ᶜ ∧
      ∀ y ∉ saddleLimitSet φ S κ₀ atTop, PreservesOrientationAt o o' C y := by
  have h := B.gradientLike
  have hlev : ∀ y, F (κ₀ y) = a := fun y => hrange.le (mem_range_self y)
  have hlev' : ∀ y, F (κ₁ y) = b := fun y => hrange'.le (mem_range_self y)
  have hb : b ∈ Ioo lo hi := ⟨B.lo_lt.trans_le hab, B.lt_hi⟩
  set A := saddleLimitSet φ S κ₀ atTop
  have hex : ∀ y, ∃ y' : Y', y ∉ A → κ₁ y' = hitPoint F φ (κ₀ y, b) := fun y => by
    by_cases hy : y ∈ A
    · obtain ⟨y'⟩ := hne y hy
      exact ⟨y', fun h => absurd hy h⟩
    · obtain ⟨y', hy'⟩ := hrange'.ge (apply_hitPoint (B.mem_hitDomain_level hab (hlev y) hy hb))
      exact ⟨y', fun _ => hy'⟩
  choose C hC using hex
  have hCc : ∀ y ∈ Aᶜ, ContMDiffAt (𝓡 3) (𝓡 4) ∞ (κ₁ ∘ C) y := fun y hy => by
    have h2 : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun z => hitPoint F φ (κ₀ z, b)) y :=
      ((h.contMDiffOn_hitPoint B.isFlow B.contMDiff).contMDiffAt
        ((h.isOpen_hitDomain B.isFlow B.contMDiff).mem_nhds
          (B.mem_hitDomain_level hab (hlev y) hy hb))).comp y
        (hκ.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
    exact h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hA.mem_nhds hy) fun z hz => hC z hz)
  have hCs : ∀ y ∈ Aᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ C y := fun y hy =>
    hκ'.contMDiffAt_lift (hemb.isInducing.continuousAt_iff.2 (hCc y hy).continuousAt) (hCc y hy)
  refine ⟨C, hC, fun y hy => (hCs y hy).contMDiffWithinAt, ?_, ?_, ?_⟩
  · intro y hy y' hy' he
    have := congrArg κ₁ he
    rw [hC y hy, hC y' hy'] at this
    exact congrArg Prod.fst (B.injOn_orbit hab hinj hlev (show (y, b) ∈ Aᶜ ×ˢ _ from ⟨hy, hb⟩)
      (show (y', b) ∈ Aᶜ ×ˢ _ from ⟨hy', hb⟩) this)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩ ⟨i, hi⟩
      rw [hC y hy] at hi
      exact B.not_tendsto_atBot_of_mem_level (hlev y) (B.mem_hitDomain_level hab (hlev y) hy hb).1 i
        ((B.tendsto_orbit_iff tendsto_add_atBot).1 hi)
    · intro y' hy'
      set x := κ₁ y' with hx
      have hI : F x ∈ Icc lo hi := by rw [hlev' y']; exact ⟨hb.1.le, hb.2.le⟩
      have hnc : ¬ IsCriticalPoint (𝓡 4) F x := fun hc => by
        obtain ⟨i, hi⟩ := B.exists_eq_point _ hc hI
        linarith [(B.value_mem i).2, (congrArg F hi).trans (hlev' y')]
      have hr : x ∈ levelReach F φ a := B.mem_levelReach_of_le hI (fun j hj => hy' ⟨j, hj⟩)
        ⟨B.lo_lt.le, hab.trans (hlev' y').ge⟩
      obtain ⟨y, hy⟩ := hrange.ge (apply_hitPoint (n := 4) (q := (x, a)) ⟨hnc, hr⟩)
      have hback : hitPoint F φ (κ₀ y, b) = x := by
        rw [hy, h.hitPoint_hitPoint B.isFlow B.contMDiff ⟨hnc, B.isFlow.mem_levelReach (hlev' y')⟩,
          ← hlev' y', h.hitPoint_self B.isFlow B.contMDiff hnc]
      have hyA : y ∉ A := fun ⟨i, hi⟩ => by
        rw [hy, hitPoint, B.tendsto_flow_iff _ tendsto_add_atTop] at hi
        linarith [B.lt_of_tendsto_atTop hnc hi 0, (B.value_mem i).2,
          show F (φ 0 x) = b by rw [B.isFlow.map_zero, hlev']]
      exact ⟨y, hyA, hemb.injective ((hC y hyA).trans hback)⟩
  · intro y hy
    let U : Opens Y := ⟨Aᶜ, hA⟩
    set y₀ : U := ⟨y, hy⟩
    have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → Y) := contMDiff_subtype_val
    have hcrit : ∀ p, IsCriticalPoint (𝓡 4) F p → F p ≠ b := fun p hp hpb => by
      obtain ⟨i, rfl⟩ := B.exists_eq_point p hp (hpb ▸ ⟨hb.1.le, hb.2.le⟩)
      exact (B.value_mem i).2.ne hpb
    have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z : U => levelTime F φ b (κ₀ z) := fun z => by
      have hL : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (levelTime F φ b) (κ₀ z) :=
        (h.contMDiffOn_levelTime B.isFlow B.contMDiff hcrit).contMDiffAt
          ((h.isOpen_levelReach B.isFlow B.contMDiff hcrit).mem_nhds
            (B.mem_hitDomain_level hab (hlev _) z.2 hb).2)
      exact ContMDiffAt.comp (g := levelTime F φ b) (f := fun z : U => κ₀ z) z hL
        (hκ.contMDiff.comp hval).contMDiffAt
    have hsl := (hκ.comp hval (o.isOrientationPreserving_restrict U)).retime h.1 B.isFlow hT
    have heq : (fun z : U => φ (levelTime F φ b (κ₀ z)) (κ₀ z)) = κ₁ ∘ (C ∘ Subtype.val) :=
      funext fun z => (hC z z.2).symm
    simp only [comp_apply] at hsl
    rw [heq] at hsl
    have hCd : MDifferentiableAt (𝓡 3) (𝓡 3) C y := (hCs y hy).mdifferentiableAt (by simp)
    obtain ⟨-, hpres⟩ := hκ'.preservesOrientationAt_lift (z := y₀)
      (hCd.comp y₀ (hval.mdifferentiableAt (by simp))) hsl
    exact PreservesOrientationAt.of_comp_right (f := (Subtype.val : U → Y)) (x := y₀)
      (o.isOrientationPreserving_restrict U y₀) hpres hCd (hval.mdifferentiableAt (by simp))

end IsSaddleBand

namespace IsSaddleWidth

variable (w : IsSaddleWidth F φ S lo a hi O e δ) (B : IsSaddleBand F V φ S lo a b hi) (hab : a ≤ b)

include w B hab

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The orbits fill the band off the axes. -/
theorem image_orbit (hrange : range κ₀ = F ⁻¹' {a}) :
    (fun q : Y × ℝ => hitPoint F φ (κ₀ q.1, q.2)) ''
        ((saddleLimitSet φ S κ₀ atTop)ᶜ ×ˢ Ioo lo hi) =
      F ⁻¹' Ioo lo hi \
        ⋃ i, (S i).chart φ e '' saddleAxes δ lo hi (F (S i).point) := by
  have h := B.gradientLike
  have hlev : ∀ y, F (κ₀ y) = a := fun y => hrange.le (mem_range_self y)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    have hd := B.mem_hitDomain_level hab (hlev y) hy ht
    refine ⟨by show F _ ∈ Ioo lo hi; rw [apply_hitPoint hd]; exact ht, fun hmem => ?_⟩
    obtain ⟨i, q, ⟨hq, hax⟩, he⟩ := mem_iUnion.1 hmem
    simp only at he
    by_cases h0 : q = 0
    · rw [show (S i).chart φ e q = (S i).point from if_pos h0] at he
      exact h.not_isCriticalPoint_flow B.isFlow hd.1 _ (he ▸ (S i).isCriticalPoint :)
    rcases hax with h1 | h2
    · rw [show q = (0, q.2) from Prod.ext h1 rfl] at hq h0 he
      have hl := w.tendsto_chart_atBot B (fun e' => h0 (Prod.ext rfl e')) hq
      rw [he] at hl
      exact B.not_tendsto_atBot_of_mem_level (hlev y) hd.1 i
        ((B.tendsto_orbit_iff tendsto_add_atBot).1 hl)
    · rw [show q = (q.1, 0) from Prod.ext rfl h2] at hq h0 he
      have hl := w.tendsto_chart_atTop B (fun e' => h0 (Prod.ext e' rfl)) hq
      rw [he] at hl
      exact hy ⟨i, (B.tendsto_orbit_iff tendsto_add_atTop).1 hl⟩
  · rintro x ⟨hx, hnax⟩
    simp only [mem_iUnion, not_exists] at hnax
    have hx' : F x ∈ Ioo lo hi := hx
    have hI : F x ∈ Icc lo hi := Ioo_subset_Icc_self hx'
    have hnc : ¬ IsCriticalPoint (𝓡 4) F x := fun hc => by
      obtain ⟨i, rfl⟩ := B.exists_eq_point _ hc hI
      refine hnax i ⟨0, ⟨⟨by simpa using w.width_pos, by simpa using hx'⟩, .inl rfl⟩, if_pos rfl⟩
    have hno : ∀ i, ¬ Tendsto (fun s => φ s x) atTop (𝓝 (S i).point) := fun i hl => by
      obtain ⟨u, hu, hue⟩ := w.mem_chart_of_tendsto_atTop B hx' hl
      exact hnax i ⟨(u, 0), ⟨hu, .inr rfl⟩, hue⟩
    have hnoB : ∀ i, ¬ Tendsto (fun s => φ s x) atBot (𝓝 (S i).point) := fun i hl => by
      obtain ⟨v, hv, hve⟩ := w.mem_chart_of_tendsto_atBot B hx' hl
      exact hnax i ⟨(0, v), ⟨hv, .inl rfl⟩, hve⟩
    have hr : x ∈ levelReach F φ a := by
      rcases le_total a (F x) with hle | hle
      · exact B.mem_levelReach_of_le hI hnoB ⟨B.lo_lt.le, hle⟩
      · exact B.mem_levelReach_of_ge hI hno ⟨hle, hab.trans B.lt_hi.le⟩
    obtain ⟨y, hy⟩ := hrange.ge (apply_hitPoint (n := 4) (q := (x, a)) ⟨hnc, hr⟩)
    refine ⟨(y, F x), ⟨fun ⟨i, hi⟩ => hno i ?_, hx'⟩, ?_⟩
    · rw [hy, hitPoint] at hi
      exact (B.tendsto_flow_iff _ tendsto_add_atTop).1 hi
    · show hitPoint F φ (κ₀ y, F x) = x
      rw [hy, h.hitPoint_hitPoint B.isFlow B.contMDiff ⟨hnc, B.isFlow.mem_levelReach rfl⟩,
        h.hitPoint_self B.isFlow B.contMDiff hnc]

end IsSaddleWidth

end Canon

end
