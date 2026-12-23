import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Compact

/-!
# Extending homeomorphisms over spaces cut into a ball

A cutting map of a pair `(U, F)` along curves `c` in `F` is a map of the closed ball onto `U`
which only identifies pairs of discs in the sphere, over discs spanning the curves. A
homeomorphism of two such surfaces which carries curves to curves extends over the spaces: cone on
the discs, then cone on the ball.

## Main definitions

* `CuttingMap U F c`: a map of the ball onto `U` undoing the cut along the discs.

## Main results

* `CuttingMap.exists_extend`: the extension.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {m : ℕ}

/-- A point to which all limits in a compact set are forced by the values of a continuous map is
the limit. -/
theorem tendsto_of_unique_fibre {α Z : Type*} [TopologicalSpace Z] {l : Filter α} {u : α → Z}
    {K : Set Z} (hK : IsCompact K) (hu : ∀ᶠ a in l, u a ∈ K) {f : Z → X} (hf : ContinuousOn f K)
    {z₀ : Z} (hfu : Tendsto (f ∘ u) l (𝓝 (f z₀))) (huniq : ∀ z ∈ K, f z = f z₀ → z = z₀) :
    Tendsto u l (𝓝 z₀) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hu fun z hz hcl => huniq z hz ?_
  have h1 : MapClusterPt (f z) l (f ∘ u) := by
    have hne : (𝓝 z ⊓ map u l).NeBot := hcl
    have hle : map f (𝓝 z ⊓ map u l) ≤ 𝓝 (f z) ⊓ map (f ∘ u) l := by
      refine le_inf ?_ (map_mono inf_le_right)
      have h2 : 𝓝 z ⊓ map u l ≤ 𝓝[K] z :=
        le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 hu))
      exact (map_mono h2).trans (hf z hz)
    exact ClusterPt.mono (show ClusterPt (f z) (map (f ∘ u) l) from hne.map f |>.mono hle) le_rfl
  by_contra hne
  obtain ⟨A, B, hA, hB, hzA, hzB, hdisj⟩ := t2_separation hne
  obtain ⟨a, ha, hb⟩ := ((h1.frequently (hA.mem_nhds hzA)).and_eventually
    (hfu.eventually (hB.mem_nhds hzB))).exists
  exact Set.disjoint_left.1 hdisj ha hb

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The start of a collar is in its domain. -/
theorem mk_zero_mem_sphere_prod {θ : E2} (hθ : θ ∈ sphere (0 : E2) 1) :
    ((θ, 0) : E2 × ℝ) ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 :=
  mk_mem_prod hθ (left_mem_Icc.2 zero_le_one)

/-- A map of the closed ball onto `U` which undoes a cut along discs spanning the curves `c` of
`F`: it identifies the discs of each pair in the sphere and nothing else, and the rest of the
sphere goes onto `F`, each rim having a collar there. -/
structure CuttingMap (U F : Set X) (c : Fin m → Set X) where
  /-- The map. -/
  toFun : E3 → X
  /-- The two discs over each spanning disc. -/
  disc : Fin m × Bool → E2 → E3
  /-- Collars of the rims outside the discs. -/
  collar : Fin m × Bool → E2 × ℝ → E3
  subset : F ⊆ U
  continuousOn_toFun : ContinuousOn toFun (closedBall 0 1)
  image_eq : toFun '' closedBall 0 1 = U
  continuousOn_disc : ∀ p, ContinuousOn (disc p) (closedBall 0 1)
  mapsTo_disc : ∀ p, MapsTo (disc p) (closedBall 0 1) (sphere 0 1)
  disc_injective : ∀ {p q z w}, z ∈ closedBall (0 : E2) 1 → w ∈ closedBall (0 : E2) 1 →
    disc p z = disc q w → p = q ∧ z = w
  apply_disc : ∀ i z, z ∈ closedBall (0 : E2) 1 → toFun (disc (i, true) z) = toFun
    (disc (i, false) z)
  eq_or_of_apply_eq : ∀ {x y}, x ∈ closedBall (0 : E3) 1 → y ∈ closedBall (0 : E3) 1 →
    toFun x = toFun y → x = y ∨
      ∃ i b z, z ∈ closedBall (0 : E2) 1 ∧ x = disc (i, b) z ∧ y = disc (i, !b) z
  mem_iff : ∀ {x}, x ∈ closedBall (0 : E3) 1 →
    (toFun x ∈ F ↔ x ∈ sphere (0 : E3) 1 ∧ ∀ p, x ∉ disc p '' ball 0 1)
  rim_eq : ∀ p, toFun '' (disc p '' sphere 0 1) = c p.1
  continuousOn_collar : ∀ p, ContinuousOn (collar p) (sphere 0 1 ×ˢ Icc 0 1)
  mapsTo_collar : ∀ p, MapsTo (collar p) (sphere 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ∩ toFun ⁻¹' F)
  collar_injective : ∀ {p q a b}, a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 →
    b ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 → collar p a = collar q b → p = q ∧ a = b
  collar_zero : ∀ p, ∀ θ ∈ sphere (0 : E2) 1, collar p (θ, 0) = disc p θ
  exists_isOpen : ∀ p, ∃ W : Set E3, IsOpen W ∧ collar p '' (sphere 0 1 ×ˢ Ico 0 1) =
    W ∩ (closedBall 0 1 ∩ toFun ⁻¹' F)

namespace CuttingMap

variable {U F : Set X} {c : Fin m → Set X} (P : CuttingMap U F c)

omit [T2Space X] in
/-- The other disc of a pair has the same image. -/
theorem apply_disc_not (p : Fin m × Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    P.toFun (P.disc (p.1, !p.2) z) = P.toFun (P.disc p z) := by
  obtain ⟨i, b⟩ := p
  cases b
  exacts [P.apply_disc i z hz, (P.apply_disc i z hz).symm]

omit [T2Space X] in
theorem disc_mem_closedBall (p : Fin m × Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    P.disc p z ∈ closedBall (0 : E3) 1 :=
  sphere_subset_closedBall (P.mapsTo_disc p hz)

omit [T2Space X] in
theorem apply_rim_mem (p : Fin m × Bool) {θ : E2} (hθ : θ ∈ sphere (0 : E2) 1) :
    P.toFun (P.disc p θ) ∈ F ∩ c p.1 := by
  refine ⟨(P.mem_iff (P.disc_mem_closedBall p (sphere_subset_closedBall hθ))).2
    ⟨P.mapsTo_disc p (sphere_subset_closedBall hθ), ?_⟩,
    P.rim_eq p ▸ mem_image_of_mem _ (mem_image_of_mem _ hθ)⟩
  rintro q ⟨w, hw, e⟩
  obtain ⟨-, rfl⟩ := P.disc_injective (ball_subset_closedBall hw) (sphere_subset_closedBall hθ) e
  exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hθ)

omit [T2Space X] in
include P in
theorem curve_subset (i : Fin m) : c i ⊆ F := by
  rw [← P.rim_eq (i, true)]
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  exact (P.apply_rim_mem _ hθ).1

omit [T2Space X] in
/-- Points over a curve are on the rims. -/
theorem exists_eq_disc_of_mem_curve {x : E3} (hx : x ∈ closedBall (0 : E3) 1) {i : Fin m}
    (h : P.toFun x ∈ c i) : ∃ b, ∃ θ ∈ sphere (0 : E2) 1, x = P.disc (i, b) θ := by
  rw [← P.rim_eq (i, true)] at h
  obtain ⟨_, ⟨θ, hθ, rfl⟩, e⟩ := h
  rcases P.eq_or_of_apply_eq hx (P.disc_mem_closedBall _ (sphere_subset_closedBall hθ)) e.symm with
    rfl | ⟨j, b, z, hz, rfl, e'⟩
  · exact ⟨true, θ, hθ, rfl⟩
  · obtain ⟨hp, rfl⟩ := P.disc_injective (sphere_subset_closedBall hθ) hz e'
    exact ⟨b, θ, hθ, by rw [show i = j from congrArg Prod.fst hp]⟩

omit [T2Space X] in
/-- Over a point of `F` off the curves there is just one point, off the discs. -/
theorem unique_of_notMem_curve {x y : E3} (hx : x ∈ closedBall (0 : E3) 1)
    (hy : y ∈ closedBall (0 : E3) 1) (hF : P.toFun x ∈ F) (hc : P.toFun x ∉ ⋃ i, c i)
    (h : P.toFun y = P.toFun x) : y = x ∧ ∀ p, x ∉ P.disc p '' closedBall 0 1 := by
  have hoff : ∀ p, x ∉ P.disc p '' closedBall 0 1 := by
    rintro p ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact ((P.mem_iff hx).1 hF).2 p ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
    · exact hc (mem_iUnion.2 ⟨_, (P.apply_rim_mem p (mem_sphere_zero_iff_norm.2 h1)).2⟩)
  refine ⟨(P.eq_or_of_apply_eq hy hx h).resolve_right ?_, hoff⟩
  rintro ⟨i, b, z, hz, -, e⟩
  exact hoff _ ⟨z, hz, e.symm⟩

omit [T2Space X] in
/-- The open collars go off the curves. -/
theorem collar_notMem_curve (p : Fin m × Bool) {a : E2 × ℝ}
    (ha : a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) (hpos : 0 < a.2) :
    P.toFun (P.collar p a) ∉ ⋃ i, c i := by
  simp only [mem_iUnion, not_exists]
  intro i h
  obtain ⟨b, θ, hθ, e⟩ := P.exists_eq_disc_of_mem_curve (P.mapsTo_collar p ha).1 h
  rw [← P.collar_zero _ θ hθ] at e
  exact hpos.ne' (congrArg Prod.snd (P.collar_injective ha (mk_zero_mem_sphere_prod hθ) e).2)

/-- The part of the ball over `F`. -/
def surfacePart : Set E3 := closedBall 0 1 ∩ P.toFun ⁻¹' F

omit [T2Space X] in
theorem isCompact_surfacePart (hF : IsClosed F) : IsCompact P.surfacePart :=
  (isCompact_closedBall 0 1).of_isClosed_subset
    (P.continuousOn_toFun.preimage_isClosed_of_isClosed isClosed_closedBall hF) inter_subset_left

omit [T2Space X] in
/-- Every point of `F` is the image of a point over it. -/
theorem exists_apply_eq {q : X} (hq : q ∈ F) : ∃ x ∈ P.surfacePart, P.toFun x = q := by
  obtain ⟨x, hx, rfl⟩ := P.image_eq ▸ P.subset hq
  exact ⟨x, ⟨hx, hq⟩, rfl⟩

/-- The band of two open collars about a curve. -/
def band (i : Fin m) : Set X :=
  ⋃ b, P.toFun '' (P.collar (i, b) '' (sphere 0 1 ×ˢ Ico 0 1))

/-- The two open collars about a curve cover a neighbourhood of it in `F`. -/
theorem exists_isOpen_band (hF : IsClosed F) (i : Fin m) :
    ∃ O : Set X, IsOpen O ∧ P.band i = O ∩ F := by
  choose W hWo hW using fun b => P.exists_isOpen (i, b)
  set K := P.surfacePart \ ⋃ b, W b
  have hK : IsCompact K := (P.isCompact_surfacePart hF).diff (isOpen_iUnion hWo)
  have hsub : ∀ b, P.collar (i, b) '' (sphere 0 1 ×ˢ Ico 0 1) ⊆ P.surfacePart := fun b =>
    (hW b).trans_subset inter_subset_right
  refine ⟨(P.toFun '' K)ᶜ, (hK.image_of_continuousOn (P.continuousOn_toFun.mono
    (sdiff_subset.trans inter_subset_left))).isClosed.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro q hq
    obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.1 hq
    refine ⟨?_, (hsub b hx).2⟩
    rintro ⟨y, ⟨hyS, hyW⟩, e⟩
    rcases P.eq_or_of_apply_eq hyS.1 (hsub b hx).1 e with rfl | ⟨j, b', z, hz, rfl, e'⟩
    · exact hyW (mem_iUnion.2 ⟨b, ((hW b).le hx).1⟩)
    · obtain ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩ := hx
      have hzs : z ∈ sphere (0 : E2) 1 := by
        refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm ?_)
        by_contra hlt
        exact ((P.mem_iff hyS.1).1 hyS.2).2 _ ⟨z, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩
      rw [← P.collar_zero _ z hzs] at e'
      obtain ⟨hp, -⟩ := P.collar_injective ⟨hθ, Ico_subset_Icc_self hu⟩
        (mk_zero_mem_sphere_prod hzs) e'
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hyW (mem_iUnion.2
        ⟨b', ((hW b').le ⟨(z, 0), ⟨hzs, le_rfl, zero_lt_one⟩, P.collar_zero _ z hzs⟩).1⟩)
  · rintro q ⟨hq, hqF⟩
    obtain ⟨x, hx, rfl⟩ := P.exists_apply_eq hqF
    obtain ⟨b, hb⟩ : ∃ b, x ∈ W b := mem_iUnion.1 (by
      by_contra h
      exact hq ⟨x, ⟨hx, h⟩, rfl⟩)
    exact mem_iUnion.2 ⟨b, x, (hW b).ge ⟨hb, hx⟩, rfl⟩

omit [T2Space X] in
include P in
/-- A curve is compact. -/
theorem isCompact_curve (i : Fin m) : IsCompact (c i) := by
  rw [← P.rim_eq (i, true)]
  exact ((isCompact_sphere 0 1).image_of_continuousOn
    ((P.continuousOn_disc _).mono sphere_subset_closedBall)).image_of_continuousOn
    (P.continuousOn_toFun.mono fun x ⟨z, hz, e⟩ =>
      e ▸ P.disc_mem_closedBall _ (sphere_subset_closedBall hz))

/-- The curve of a number, from the rim of its first disc. -/
def rimMap (i : Fin m) (θ : sphere (0 : E2) 1) : c i :=
  ⟨P.toFun (P.disc (i, false) θ), (P.apply_rim_mem (i, false) θ.2).2⟩

omit [T2Space X] in
theorem rimMap_bijective (i : Fin m) : Bijective (P.rimMap i) := by
  refine ⟨fun θ θ' h => ?_, fun q => ?_⟩
  · have hm := fun θ : sphere (0 : E2) 1 =>
      P.disc_mem_closedBall (i, false) (sphere_subset_closedBall θ.2)
    rcases P.eq_or_of_apply_eq (hm θ) (hm θ') (congrArg Subtype.val h) with e | ⟨j, b, z, hz, e, e'⟩
    · exact Subtype.ext (P.disc_injective (sphere_subset_closedBall θ.2)
        (sphere_subset_closedBall θ'.2) e).2
    · have h1 := (P.disc_injective (sphere_subset_closedBall θ.2) hz e).2
      have h2 := (P.disc_injective (sphere_subset_closedBall θ'.2) hz e').2
      exact Subtype.ext (h1.trans h2.symm)
  · obtain ⟨_, ⟨θ, hθ, rfl⟩, e⟩ := (P.rim_eq (i, false)).ge q.2
    exact ⟨⟨θ, hθ⟩, Subtype.ext e⟩

omit [T2Space X] in
theorem continuous_rimMap (i : Fin m) : Continuous (P.rimMap i) :=
  ((P.continuousOn_toFun.comp_continuous ((P.continuousOn_disc _).comp_continuous
    continuous_subtype_val fun θ => sphere_subset_closedBall θ.2)
    fun θ => P.disc_mem_closedBall _ (sphere_subset_closedBall θ.2)).subtype_mk _)

/-- The rim of a disc is homeomorphic to its curve. -/
def rimHomeomorph (i : Fin m) : sphere (0 : E2) 1 ≃ₜ c i :=
  have : CompactSpace (c i) := isCompact_iff_compactSpace.1 (P.isCompact_curve i)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (P.rimMap_bijective i))
    (P.continuous_rimMap i)

theorem rimHomeomorph_apply (i : Fin m) (θ : sphere (0 : E2) 1) :
    (P.rimHomeomorph i θ : X) = P.toFun (P.disc (i, false) θ) := rfl

section Lift

variable {U' F' : Set Y} {c' : Fin m → Set Y} (P' : CuttingMap U' F' c') {f : Y → X}

omit [T2Space Y] in
/-- `f` carries a part of a collar of one cutting map to one open collar of the other. -/
theorem exists_side (hF : IsClosed F) (hf : ContinuousOn f F') (hbij : BijOn f F' F)
    (hc : ∀ i, f '' c' i = c i) (p : Fin m × Bool) :
    ∃ b : Bool, ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ sphere (0 : E2) 1, ∀ u ∈ Ioo 0 ε,
      f (P'.toFun (P'.collar p (θ, u))) ∈
        P.toFun '' (P.collar (p.1, b) '' (sphere 0 1 ×ˢ Ioo 0 1)) := by
  obtain ⟨O, hO, hband⟩ := P.exists_isOpen_band hF p.1
  set g : E2 × ℝ → X := fun a => f (P'.toFun (P'.collar p a))
  have hg : ContinuousOn g (sphere 0 1 ×ˢ Icc 0 1) :=
    hf.comp (P'.continuousOn_toFun.comp (P'.continuousOn_collar p)
      fun a ha => (P'.mapsTo_collar p ha).1) fun a ha => (P'.mapsTo_collar p ha).2
  have hg0 : ∀ θ ∈ sphere (0 : E2) 1, g (θ, 0) ∈ c p.1 := fun θ hθ => by
    rw [← hc p.1]
    simp only [g, P'.collar_zero p θ hθ]
    exact mem_image_of_mem f (P'.apply_rim_mem p hθ).2
  have hcO : c p.1 ⊆ O := fun q hq => by
    suffices h : q ∈ O ∩ F from h.1
    rw [← hband]
    obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := (P.rim_eq (p.1, true)).ge hq
    exact mem_iUnion.2 ⟨true, _, ⟨(θ, 0), ⟨hθ, le_rfl, zero_lt_one⟩, P.collar_zero _ θ hθ⟩, rfl⟩
  set V := (sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 ∩ g ⁻¹' Oᶜ)ᶜ with hVeq
  have hV : IsOpen V := (hg.preimage_isClosed_of_isClosed (isClosed_sphere.prod isClosed_Icc)
    hO.isClosed_compl).isOpen_compl
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_sphere (0 : E2) 1)
    (isCompact_singleton (x := (0 : ℝ))) hV (by
      rintro ⟨θ, u⟩ ⟨hθ, rfl : u = 0⟩
      rw [hVeq]
      rintro ⟨-, h⟩
      exact h (hcO (hg0 θ hθ)))
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  have hmem : ∀ a ∈ sphere (0 : E2) 1 ×ˢ Ioo 0 ε,
      g a ∈ P.band p.1 ∧ g a ∉ ⋃ i, c i := by
    rintro ⟨θ, u⟩ ⟨hθ, hu0, hu⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.le.trans (min_le_right _ _)⟩
    have hV' : (θ, u) ∈ V := hAB ⟨hA hθ, hδB (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hu0]
      exact hu.trans_le (min_le_left _ _))⟩
    rw [hVeq] at hV'
    have hgF : g (θ, u) ∈ F := hbij.mapsTo (P'.mapsTo_collar p ⟨hθ, hu1⟩).2
    refine ⟨hband.ge ⟨not_not.1 fun h => hV' ⟨⟨hθ, hu1⟩, h⟩, hgF⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [← hc i] at hi
    obtain ⟨y, hy, e⟩ := hi
    exact P'.collar_notMem_curve p (a := (θ, u)) ⟨hθ, hu1⟩ hu0 (mem_iUnion.2 ⟨i,
      (hbij.injOn (P'.curve_subset i hy) (P'.mapsTo_collar p ⟨hθ, hu1⟩).2 e) ▸ hy⟩)
  -- the two open collars are separated by the closed collars
  set H : Bool → Set X := fun b => P.toFun '' (P.collar (p.1, b) '' (sphere 0 1 ×ˢ Icc 0 1))
  have hH : ∀ b, IsClosed (H b) := fun b =>
    (((isCompact_sphere 0 1).prod isCompact_Icc).image_of_continuousOn
      (P.continuousOn_collar _)).image_of_continuousOn (P.continuousOn_toFun.mono
        (by rintro _ ⟨a, ha, rfl⟩; exact (P.mapsTo_collar _ ha).1)) |>.isClosed
  have hpre : IsPreconnected (g '' (sphere (0 : E2) 1 ×ˢ Ioo 0 ε)) :=
    ((isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one).isPreconnected.prod isPreconnected_Ioo).image g
      (hg.mono (prod_mono subset_rfl fun u hu => ⟨hu.1.le, hu.2.le.trans (min_le_right _ _)⟩))
  have hin : ∀ q ∈ g '' (sphere (0 : E2) 1 ×ˢ Ioo 0 ε), ∃ b, q ∈ P.toFun ''
      (P.collar (p.1, b) '' (sphere 0 1 ×ˢ Ioo 0 1)) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, _, ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩, e⟩ := mem_iUnion.1 (hmem a ha).1
    refine ⟨b, _, ⟨(θ, u), ⟨hθ, hu.1.lt_of_ne fun h0 => (hmem a ha).2 ?_, hu.2⟩, rfl⟩, e⟩
    rw [← e, ← show (0 : ℝ) = u from h0, P.collar_zero _ θ hθ]
    exact mem_iUnion.2 ⟨_, (P.apply_rim_mem _ hθ).2⟩
  have hopen_closed : ∀ b, P.toFun '' (P.collar (p.1, b) '' (sphere 0 1 ×ˢ Ioo 0 1)) ⊆ H b :=
    fun b => image_mono (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hdisj : ∀ q ∈ g '' (sphere (0 : E2) 1 ×ˢ Ioo 0 ε), ∀ b b',
      q ∈ P.toFun '' (P.collar (p.1, b) '' (sphere 0 1 ×ˢ Ioo 0 1)) → q ∈ H b' → b = b' := by
    rintro q hq b b' ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨a', ha', rfl⟩, e⟩
    have ha1 : a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨ha.1, Ioo_subset_Icc_self ha.2⟩
    have := (P.unique_of_notMem_curve (P.mapsTo_collar _ ha1).1 (P.mapsTo_collar _ ha').1
      (P.mapsTo_collar _ ha1).2 (P.collar_notMem_curve _ ha1 ha.2.1) e).1
    exact (congrArg Prod.snd (P.collar_injective ha' ha1 this).1).symm
  obtain ⟨θ₀, hθ₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  obtain ⟨b, hb⟩ := hin _ ⟨(θ₀, ε / 2), ⟨hθ₀, half_pos hε, half_lt_self hε⟩, rfl⟩
  refine ⟨b, ε, ⟨hε, min_le_right _ _⟩, fun θ hθ u hu => ?_⟩
  obtain ⟨b', hb'⟩ := hin _ ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  by_cases hbb : b' = b
  · exact hbb ▸ hb'
  exfalso
  obtain ⟨q, hq, hq1, hq2⟩ := isPreconnected_closed_iff.1 hpre (H b) (H (!b)) (hH b) (hH !b)
    (fun q hq => by
      obtain ⟨d, hd⟩ := hin q hq
      by_cases hdb : d = b
      · exact .inl (hopen_closed _ (hdb ▸ hd))
      · exact .inr (hopen_closed _ ((Bool.eq_not.2 hdb) ▸ hd)))
    ⟨_, ⟨(θ₀, ε / 2), ⟨hθ₀, half_pos hε, half_lt_self hε⟩, rfl⟩, hopen_closed _ hb⟩
    ⟨_, ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩, hopen_closed _ ((Bool.eq_not.2 hbb) ▸ hb')⟩
  obtain ⟨d, hd⟩ := hin q hq
  exact (Bool.not_ne_self b) ((hdisj q hq d _ hd hq2).symm.trans (hdisj q hq d _ hd hq1))

open Classical in
/-- The map of the spheres over `f`, given the sides and the maps of the circles. -/
def lift (f : Y → X) (σ : Fin m × Bool → Bool)
    (g : Fin m → sphere (0 : E2) 1 ≃ₜ sphere (0 : E2) 1) (x : sphere (0 : E3) 1) : E3 :=
  if h : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1 then
    P.disc (h.choose.1, σ h.choose) (radialHomeomorph (g h.choose.1) h.choose_spec.choose)
  else invFunOn P.toFun (closedBall 0 1) (f (P'.toFun x))

variable {σ : Fin m × Bool → Bool} {g : Fin m → sphere (0 : E2) 1 ≃ₜ sphere (0 : E2) 1}

omit [T2Space X] [T2Space Y] in
theorem lift_disc (p : Fin m × Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    lift P P' f σ g ⟨_, P'.mapsTo_disc p hz⟩ =
      P.disc (p.1, σ p) (radialHomeomorph (g p.1) z) := by
  classical
  have h : ∃ q, P'.disc p z ∈ P'.disc q '' closedBall 0 1 := ⟨p, z, hz, rfl⟩
  rw [lift, dif_pos h]
  obtain ⟨e, e'⟩ := P'.disc_injective h.choose_spec.choose_spec.1 hz h.choose_spec.choose_spec.2
  generalize h.choose_spec.choose = w at e'
  subst e'
  rw [e]

variable (hbij : BijOn f F' F) (hc : ∀ i, f '' c' i = c i)
include hbij hc

omit [T2Space X] in
omit [T2Space Y] in
/-- Off the discs the map over `f` lands over `F` off the curves. -/
theorem lift_spec {x : sphere (0 : E3) 1} (hx : ∀ p, (x : E3) ∉ P'.disc p '' closedBall 0 1) :
    P'.toFun x ∈ F' ∧ lift P P' f σ g x ∈ P.surfacePart ∧
      P.toFun (lift P P' f σ g x) = f (P'.toFun x) ∧
      P.toFun (lift P P' f σ g x) ∉ ⋃ i, c i := by
  classical
  have hxF : P'.toFun x ∈ F' := (P'.mem_iff (sphere_subset_closedBall x.2)).2
    ⟨x.2, fun p h => hx p (image_mono ball_subset_closedBall h)⟩
  have hex : ∃ y ∈ closedBall (0 : E3) 1, P.toFun y = f (P'.toFun x) := by
    obtain ⟨y, hy, e⟩ := P.exists_apply_eq (hbij.mapsTo hxF)
    exact ⟨y, hy.1, e⟩
  rw [lift, dif_neg (not_exists.2 hx)]
  have h1 := invFunOn_mem hex
  have h2 := invFunOn_eq hex
  refine ⟨hxF, ⟨h1, by rw [mem_preimage, h2]; exact hbij.mapsTo hxF⟩, h2, fun h => ?_⟩
  rw [h2, mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  rw [← hc i] at hi
  obtain ⟨y, hy, e⟩ := hi
  obtain ⟨b, θ, hθ, e'⟩ := P'.exists_eq_disc_of_mem_curve (sphere_subset_closedBall x.2)
    (hbij.injOn (P'.curve_subset i hy) hxF e ▸ hy)
  exact hx _ ⟨θ, sphere_subset_closedBall hθ, e'.symm⟩

omit hc in
omit [T2Space X] in
omit [T2Space Y] in
/-- The map over `f` lands in the sphere. -/
theorem lift_mem_sphere (hc : ∀ i, f '' c' i = c i) (x : sphere (0 : E3) 1) :
    lift P P' f σ g x ∈ sphere (0 : E3) 1 := by
  by_cases h : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1
  · obtain ⟨p, z, hz, e⟩ := h
    rw [show x = ⟨_, P'.mapsTo_disc p hz⟩ from Subtype.ext e.symm, lift_disc P P' p hz]
    exact P.mapsTo_disc _ (by
      rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hz)
  · obtain ⟨-, h1, -, -⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 h)
    exact ((P.mem_iff h1.1).1 h1.2).1

variable (hF : IsClosed F) (hf : ContinuousOn f F')
  (hg : ∀ i, ∀ θ : sphere (0 : E2) 1,
    P.toFun (P.disc (i, false) (g i θ)) = f (P'.toFun (P'.disc (i, false) θ)))
  (hσ : ∀ p : Fin m × Bool, ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ sphere (0 : E2) 1, ∀ u ∈ Ioo 0 ε,
    f (P'.toFun (P'.collar p (θ, u))) ∈
      P.toFun '' (P.collar (p.1, σ p) '' (sphere 0 1 ×ˢ Ioo 0 1)))

omit hbij hc
include hg

omit [T2Space X] [T2Space Y] in
/-- On the rims the map over `f` is over `f`. -/
theorem apply_lift_rim (p : Fin m × Bool) {θ : E2} (hθ : θ ∈ sphere (0 : E2) 1) :
    P.toFun (lift P P' f σ g ⟨_, P'.mapsTo_disc p (sphere_subset_closedBall hθ)⟩) =
      f (P'.toFun (P'.disc p θ)) := by
  rw [lift_disc P P' p (sphere_subset_closedBall hθ),
    radialHomeomorph_coe (g p.1) ⟨θ, hθ⟩]
  have e1 : ∀ b, P.toFun (P.disc (p.1, b) (g p.1 ⟨θ, hθ⟩)) =
      P.toFun (P.disc (p.1, false) (g p.1 ⟨θ, hθ⟩)) := fun b => by
    cases b
    exacts [rfl, P.apply_disc _ _ (sphere_subset_closedBall (g p.1 ⟨θ, hθ⟩).2)]
  rw [e1, hg p.1 ⟨θ, hθ⟩]
  obtain ⟨i, b⟩ := p
  cases b
  exacts [rfl, congrArg f (P'.apply_disc _ _ (sphere_subset_closedBall hθ)).symm]

include hbij hc

omit [T2Space X] in
omit [T2Space Y] in
/-- Over `F` the map is over `f`. -/
theorem apply_lift {x : sphere (0 : E3) 1} (hx : P'.toFun x ∈ F') :
    lift P P' f σ g x ∈ P.surfacePart ∧ P.toFun (lift P P' f σ g x) = f (P'.toFun x) := by
  by_cases h : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1
  · obtain ⟨p, z, hz, e⟩ := h
    have hzs : z ∈ sphere (0 : E2) 1 := by
      refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm ?_)
      by_contra hlt
      exact ((P'.mem_iff (sphere_subset_closedBall x.2)).1 hx).2 p
        ⟨z, mem_ball_zero_iff.2 (not_le.1 hlt), e⟩
    have h1 := apply_lift_rim P P' (σ := σ) hg p hzs
    rw [show x = ⟨_, P'.mapsTo_disc p hz⟩ from Subtype.ext e.symm]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · rw [lift_disc P P' p hz]
      exact P.disc_mem_closedBall _ (by
        rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hz)
    · rw [mem_preimage, h1, e]
      exact hbij.mapsTo hx
  · obtain ⟨-, h1, h2, -⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 h)
    exact ⟨h1, h2⟩

include hF hf hσ

omit [T2Space Y] in
/-- The map over `f` is continuous. -/
theorem continuous_lift (hF' : IsClosed F') : Continuous (lift P P' f σ g) := by
  set L := lift P P' f σ g
  set S : Set (sphere (0 : E3) 1) := Subtype.val ⁻¹' P'.surfacePart with hSdef
  set D : Fin m × Bool → Set (sphere (0 : E3) 1) := fun p =>
    Subtype.val ⁻¹' (P'.disc p '' closedBall 0 1) with hD
  have hDc : ∀ p, IsClosed (D p) := fun p =>
    ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      (P'.continuousOn_disc p)).isClosed.preimage continuous_subtype_val
  have hSc : IsClosed S := (P'.isCompact_surfacePart hF').isClosed.preimage continuous_subtype_val
  have hDcont : ∀ p, ContinuousOn L (D p) := fun p => by
    let ψ : closedBall (0 : E2) 1 → D p := fun z => ⟨⟨_, P'.mapsTo_disc p z.2⟩, z, z.2, rfl⟩
    have hψ : Continuous ψ := (((P'.continuousOn_disc p).domRestrict).subtype_mk _).subtype_mk _
    have hψs : Surjective ψ := fun ⟨x, z, hz, e⟩ => ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext e)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hψ.isClosedMap.isQuotientMap hψ hψs).continuous_iff]
    have h : (D p).domRestrict L ∘ ψ = fun z : closedBall (0 : E2) 1 =>
        P.disc (p.1, σ p) (radialHomeomorph (g p.1) z) :=
      funext fun z => lift_disc P P' p z.2
    rw [h]
    exact (P.continuousOn_disc _).comp_continuous
      ((radialHomeomorph (g p.1)).continuous.comp continuous_subtype_val) fun z => by
        rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 z.2
  have hScont : ContinuousOn L S := fun x hx => by
    have hev : Tendsto (fun y => P.toFun (L y)) (𝓝[S] x) (𝓝 (P.toFun (L x))) := by
      have h1 : ContinuousWithinAt (fun y : sphere (0 : E3) 1 => f (P'.toFun y)) S x :=
        (hf.comp (P'.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun y _ =>
          sphere_subset_closedBall y.2) fun y hy => hy.2) x hx
      rw [(apply_lift P P' hbij hc hg hx.2).2]
      exact h1.congr' (eventually_nhdsWithin_of_forall fun y hy =>
        (apply_lift P P' hbij hc hg hy.2).2.symm)
    by_cases hd : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1
    · obtain ⟨p, θ, hθb, e⟩ := hd
      have hθ : θ ∈ sphere (0 : E2) 1 := by
        refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hθb).antisymm ?_)
        by_contra hlt
        exact ((P'.mem_iff hx.1).1 hx.2).2 p ⟨θ, mem_ball_zero_iff.2 (not_le.1 hlt), e⟩
      obtain ⟨ε, hε, hεmap⟩ := hσ p
      obtain ⟨W, hW, hWeq⟩ := P'.exists_isOpen p
      set C := P.collar (p.1, σ p) '' (sphere 0 1 ×ˢ Icc 0 1)
      have hxW : (x : E3) ∈ W ∩ P'.surfacePart :=
        hWeq.le ⟨(θ, 0), ⟨hθ, le_rfl, zero_lt_one⟩, (P'.collar_zero p θ hθ).trans e⟩
      set B := P'.collar p '' (sphere 0 1 ×ˢ Icc ε 1)
      have hBc : IsClosed B := (((isCompact_sphere 0 1).prod isCompact_Icc).image_of_continuousOn
        ((P'.continuousOn_collar p).mono
          (prod_mono subset_rfl (Icc_subset_Icc_left hε.1.le)))).isClosed
      have hxB : (x : E3) ∉ B := by
        rintro ⟨a, ha, e'⟩
        have := (P'.collar_injective ⟨ha.1, hε.1.le.trans ha.2.1, ha.2.2⟩
          (mk_zero_mem_sphere_prod hθ) (e'.trans ((P'.collar_zero p θ hθ).trans e).symm)).2
        exact (hε.1.trans_le ha.2.1).ne' (congrArg Prod.snd this)
      refine tendsto_of_unique_fibre (f := P.toFun) (K := C) (((isCompact_sphere 0 1).prod
        isCompact_Icc).image_of_continuousOn (P.continuousOn_collar _)) ?_
        (P.continuousOn_toFun.mono fun y ⟨a, ha, e⟩ => e ▸ (P.mapsTo_collar _ ha).1) hev ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (((hW.sdiff hBc).preimage continuous_subtype_val).mem_nhds ⟨hxW.1, hxB⟩)] with y hyS hy
        obtain ⟨⟨φ, u⟩, ⟨hφ, hu⟩, ey⟩ := hWeq.ge ⟨hy.1, hyS⟩
        rcases hu.1.eq_or_lt with h0 | hpos
        · have ey' : P'.disc p φ = y := by rw [← P'.collar_zero p φ hφ, h0]; exact ey
          refine ⟨(g p.1 ⟨φ, hφ⟩, 0), mk_zero_mem_sphere_prod (g p.1 ⟨φ, hφ⟩).2, ?_⟩
          rw [P.collar_zero _ _ (g p.1 ⟨φ, hφ⟩).2, show y = ⟨_, P'.mapsTo_disc p
            (sphere_subset_closedBall hφ)⟩ from Subtype.ext ey'.symm,
            show L _ = _ from lift_disc P P' p (sphere_subset_closedBall hφ)]
          exact congrArg _ (radialHomeomorph_coe (g p.1) ⟨φ, hφ⟩).symm
        · have huε : u < ε := by
            by_contra h
            exact hy.2 ⟨(φ, u), ⟨hφ, not_lt.1 h, hu.2.le⟩, ey⟩
          obtain ⟨_, ⟨a, ha, rfl⟩, ea⟩ := hεmap φ hφ u ⟨hpos, huε⟩
          have ha1 : a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨ha.1, Ioo_subset_Icc_self ha.2⟩
          obtain ⟨h1, h2⟩ := apply_lift P P' (σ := σ) hbij hc hg (x := y) hyS.2
          exact ⟨a, ha1, ((P.unique_of_notMem_curve (P.mapsTo_collar _ ha1).1 h1.1
            (P.mapsTo_collar _ ha1).2 (P.collar_notMem_curve _ ha1 ha.2.1)
            (by rw [show P.toFun (L y) = _ from h2, ← ey, ea])).1).symm⟩
      · rintro _ ⟨a, ha, rfl⟩ ea
        have hgθ := sphere_subset_closedBall (g p.1 ⟨θ, hθ⟩).2
        have hLx : L x = P.disc (p.1, σ p) (g p.1 ⟨θ, hθ⟩) := by
          rw [show x = ⟨_, P'.mapsTo_disc p hθb⟩ from Subtype.ext e.symm,
            show L _ = _ from lift_disc P P' p hθb, radialHomeomorph_coe (g p.1) ⟨θ, hθ⟩]
        rw [hLx] at ea ⊢
        refine (P.eq_or_of_apply_eq (P.mapsTo_collar _ ha).1 (P.disc_mem_closedBall _ hgθ)
          ea).resolve_right ?_
        rintro ⟨i, b, z, hz, e1, e2⟩
        obtain ⟨h1, rfl⟩ := P.disc_injective hgθ hz e2
        have h0 := (P.collar_injective ha (mk_zero_mem_sphere_prod (g p.1 ⟨θ, hθ⟩).2)
          (e1.trans (P.collar_zero _ _ (g p.1 ⟨θ, hθ⟩).2).symm)).1
        exact Bool.not_ne_self b ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h0))
    · obtain ⟨-, h1, h2, h3⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 hd)
      exact tendsto_of_unique_fibre (P.isCompact_surfacePart hF)
        (eventually_nhdsWithin_of_forall fun y hy => (apply_lift P P' hbij hc hg hy.2).1)
        (P.continuousOn_toFun.mono inter_subset_left) hev
        fun z hz e => (P.unique_of_notMem_curve h1.1 hz.1 h1.2 h3 e).1
  refine (locallyFinite_of_finite (fun o : Option (Fin m × Bool) => o.elim S D)).continuous ?_
    (fun o => o.casesOn hSc hDc) fun o => o.casesOn hScont hDcont
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  by_cases h : ∃ p, x ∈ D p
  · exact ⟨some h.choose, h.choose_spec⟩
  · exact ⟨none, sphere_subset_closedBall x.2,
      (lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 h)).1⟩

omit hg hσ hf hF in
omit [T2Space X] in
omit [T2Space Y] in
/-- A point over `F` off the curves is hit. -/
theorem exists_lift_eq {y : E3} (hy : y ∈ P.surfacePart) (hoff : P.toFun y ∉ ⋃ i, c i) :
    ∃ x, lift P P' f σ g x = y := by
  obtain ⟨q, hq, e⟩ := hbij.surjOn hy.2
  obtain ⟨x, hx, rfl⟩ := P'.exists_apply_eq hq
  have hxd : ∀ p, x ∉ P'.disc p '' closedBall 0 1 := by
    refine (P'.unique_of_notMem_curve hx.1 hx.1 hx.2 (fun h => ?_) rfl).2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hoff (mem_iUnion.2 ⟨i, hc i ▸ e ▸ mem_image_of_mem f hi⟩)
  refine ⟨⟨x, ((P'.mem_iff hx.1).1 hx.2).1⟩, ?_⟩
  obtain ⟨-, h1, h2, -⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc
    (x := ⟨x, ((P'.mem_iff hx.1).1 hx.2).1⟩) hxd
  exact (P.unique_of_notMem_curve hy.1 h1.1 hy.2 hoff (h2.trans e)).1

omit [T2Space Y] in
/-- Both sides of every curve are met. -/
theorem side_injective (hF' : IsClosed F') (i : Fin m) : Injective fun b => σ (i, b) := by
  refine Finite.injective_iff_surjective.2 fun b => ?_
  set L := lift P P' f σ g
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have hcl : IsClosed (range L) :=
    (isCompact_range (continuous_lift P P' hbij hc hF hf hg hσ hF')).isClosed
  have hlim : Tendsto (fun n : ℕ => P.collar (i, b) (θ, 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (P.collar (i, b) (θ, 0))) := by
    refine ((P.continuousOn_collar (i, b)) (θ, 0) (mk_zero_mem_sphere_prod hθ)).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n => ⟨hθ, by positivity, ?_⟩⟩)
    rw [div_le_one (by positivity)]
    simp
  obtain ⟨x, hx⟩ : P.collar (i, b) (θ, 0) ∈ range L := hcl.mem_of_tendsto hlim
    (Eventually.of_forall fun n => by
      have ha : (θ, 1 / ((n : ℝ) + 1)) ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hθ, by positivity, by rw [div_le_one (by positivity)]; simp⟩
      exact exists_lift_eq P P' (σ := σ) (g := g) hbij hc (P.mapsTo_collar _ ha)
        (P.collar_notMem_curve _ ha (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)))
  rw [P.collar_zero _ θ hθ] at hx
  by_cases hd : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1
  · obtain ⟨p, z, hz, e⟩ := hd
    rw [show x = ⟨_, P'.mapsTo_disc p hz⟩ from Subtype.ext e.symm,
      show L _ = _ from lift_disc P P' p hz] at hx
    obtain ⟨h1, -⟩ := P.disc_injective (by
      rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hz)
      (sphere_subset_closedBall hθ) hx
    obtain ⟨j, b'⟩ := p
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    exact ⟨b', h1⟩
  · obtain ⟨-, -, -, h3⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 hd)
    exact absurd (mem_iUnion.2 ⟨i, show P.toFun (L x) ∈ c i from hx ▸
      (P.apply_rim_mem (i, b) hθ).2⟩) h3

omit [T2Space Y] in
/-- The map over `f` is a bijection of the spheres. -/
theorem bijective_lift (hF' : IsClosed F') : Bijective (fun x : sphere (0 : E3) 1 =>
    (⟨lift P P' f σ g x, lift_mem_sphere P P' hbij hc x⟩ : sphere (0 : E3) 1)) := by
  have hσi := side_injective P P' hbij hc hF hf hg hσ hF'
  have hball : ∀ i : Fin m, ∀ z ∈ closedBall (0 : E2) 1,
      radialHomeomorph (g i) z ∈ closedBall (0 : E2) 1 := fun i z hz => by
    rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hz
  refine ⟨fun x x' h => ?_, fun y => ?_⟩
  · have h : lift P P' f σ g x = lift P P' f σ g x' := congrArg Subtype.val h
    have key : ∀ x x', lift P P' f σ g x = lift P P' f σ g x' → ∀ p,
        (x : E3) ∈ P'.disc p '' closedBall 0 1 →
          (∀ q, (x' : E3) ∉ P'.disc q '' closedBall 0 1) → False := by
      rintro x x' h p ⟨z, hz, e⟩ hx'
      obtain ⟨-, h1, -, h3⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc hx'
      rw [show x = ⟨_, P'.mapsTo_disc p hz⟩ from Subtype.ext e.symm, lift_disc P P' p hz] at h
      exact (P.unique_of_notMem_curve h1.1 h1.1 h1.2 h3 rfl).2 _ ⟨_, hball _ z hz, h⟩
    by_cases hd : ∃ p, (x : E3) ∈ P'.disc p '' closedBall 0 1
    · by_cases hd' : ∃ p, (x' : E3) ∈ P'.disc p '' closedBall 0 1
      · obtain ⟨⟨i, b⟩, z, hz, e⟩ := hd
        obtain ⟨⟨i', b'⟩, z', hz', e'⟩ := hd'
        rw [show x = ⟨_, P'.mapsTo_disc _ hz⟩ from Subtype.ext e.symm,
          show x' = ⟨_, P'.mapsTo_disc _ hz'⟩ from Subtype.ext e'.symm,
          lift_disc P P' _ hz, lift_disc P P' _ hz'] at h
        obtain ⟨h1, h2⟩ := P.disc_injective (hball _ z hz) (hball _ z' hz') h
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        obtain rfl := hσi i h1
        obtain rfl := (radialHomeomorph (g i)).injective h2
        exact Subtype.ext (e.symm.trans e')
      · exact (key _ _ h _ hd.choose_spec (not_exists.1 hd')).elim
    · by_cases hd' : ∃ p, (x' : E3) ∈ P'.disc p '' closedBall 0 1
      · exact (key _ _ h.symm _ hd'.choose_spec (not_exists.1 hd)).elim
      · obtain ⟨h0, -, h2, h3⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 hd)
        obtain ⟨h0', -, h2', -⟩ := lift_spec P P' (σ := σ) (g := g) hbij hc (not_exists.1 hd')
        have e := hbij.injOn h0 h0' (h2.symm.trans ((congrArg P.toFun h).trans h2'))
        refine Subtype.ext (P'.unique_of_notMem_curve (sphere_subset_closedBall x'.2)
          (sphere_subset_closedBall x.2) h0' (fun hm => ?_) e).1
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact h3 (mem_iUnion.2 ⟨i, h2 ▸ hc i ▸ ⟨_, e ▸ hi, rfl⟩⟩)
  · by_cases hd : ∃ p, (y : E3) ∈ P.disc p '' closedBall 0 1
    · obtain ⟨⟨i, b⟩, z, hz, e⟩ := hd
      obtain ⟨b', rfl⟩ := Finite.surjective_of_injective (hσi i) b
      obtain ⟨w, rfl⟩ := (radialHomeomorph (g i)).surjective z
      have hw : w ∈ closedBall (0 : E2) 1 := by
        rw [mem_closedBall_zero_iff, norm_radialHomeomorph] at hz
        exact mem_closedBall_zero_iff.2 hz
      exact ⟨⟨_, P'.mapsTo_disc (i, b') hw⟩, Subtype.ext ((lift_disc P P' _ hw).trans e)⟩
    · have hyb := sphere_subset_closedBall y.2
      have hyF : P.toFun y ∈ F :=
        (P.mem_iff hyb).2 ⟨y.2, fun p h => hd ⟨p, image_mono ball_subset_closedBall h⟩⟩
      obtain ⟨x, hx⟩ := exists_lift_eq P P' (σ := σ) (g := g) hbij hc ⟨hyb, hyF⟩ fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨b, θ, hθ, e⟩ := P.exists_eq_disc_of_mem_curve hyb hi
        exact hd ⟨_, θ, sphere_subset_closedBall hθ, e.symm⟩
      exact ⟨x, Subtype.ext hx⟩

end Lift

include P in
/-- A homeomorphism of two such surfaces carrying curves to curves extends over the spaces. -/
theorem exists_extend {U' F' : Set Y} {c' : Fin m → Set Y} (P' : CuttingMap U' F' c')
    (hF : IsClosed F) (hF' : IsClosed F') {f : Y → X} (hf : ContinuousOn f F')
    (hbij : BijOn f F' F) (hc : ∀ i, f '' c' i = c i) :
    ∃ Ψ : Y → X, ContinuousOn Ψ U' ∧ BijOn Ψ U' U ∧ EqOn Ψ f F' := by
  classical
  -- the maps of the circles
  have hmap : ∀ i, ∀ q : c' i, f q ∈ c i := fun i q => hc i ▸ mem_image_of_mem f q.2
  have hfc : ∀ i, Bijective fun q : c' i => (⟨f q, hmap i q⟩ : c i) := fun i =>
    ⟨fun q q' h => Subtype.ext (hbij.injOn (P'.curve_subset i q.2) (P'.curve_subset i q'.2)
      (congrArg Subtype.val h)), fun q => by
        obtain ⟨y, hy, e⟩ := (hc i).ge q.2
        exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  let fc : ∀ i, c' i ≃ₜ c i := fun i =>
    have : CompactSpace (c' i) := isCompact_iff_compactSpace.1 (P'.isCompact_curve i)
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hfc i))
      ((hf.comp_continuous continuous_subtype_val fun q => P'.curve_subset i q.2).subtype_mk _)
  let g : Fin m → sphere (0 : E2) 1 ≃ₜ sphere (0 : E2) 1 := fun i =>
    ((P'.rimHomeomorph i).trans (fc i)).trans (P.rimHomeomorph i).symm
  have hg : ∀ i, ∀ θ : sphere (0 : E2) 1,
      P.toFun (P.disc (i, false) (g i θ)) = f (P'.toFun (P'.disc (i, false) θ)) := fun i θ => by
    rw [← P.rimHomeomorph_apply]
    exact congrArg Subtype.val ((P.rimHomeomorph i).apply_symm_apply _)
  choose σ hσ using exists_side P P' hF hf hbij hc
  set Lh : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1 :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (bijective_lift P P' hbij hc hF hf hg hσ hF'))
      ((continuous_lift P P' hbij hc hF hf hg hσ hF').subtype_mk _)
  set Λ := radialHomeomorph Lh
  have hΛ : MapsTo Λ (closedBall 0 1) (closedBall 0 1) := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hx
  have hΛs : ∀ x : sphere (0 : E3) 1, Λ x = lift P P' f σ g x := fun x =>
    radialHomeomorph_coe Lh x
  have hball : ∀ i : Fin m, ∀ z ∈ closedBall (0 : E2) 1,
      radialHomeomorph (g i) z ∈ closedBall (0 : E2) 1 := fun i z hz => by
    rw [mem_closedBall_zero_iff, norm_radialHomeomorph]; exact mem_closedBall_zero_iff.1 hz
  -- the map respects the identifications
  have hΛd : ∀ p z (hz : z ∈ closedBall (0 : E2) 1),
      Λ (P'.disc p z) = P.disc (p.1, σ p) (radialHomeomorph (g p.1) z) := fun p z hz =>
    (hΛs ⟨_, P'.mapsTo_disc p hz⟩).trans (lift_disc P P' p hz)
  have hσne : ∀ i b, σ (i, !b) = !σ (i, b) := fun i b =>
    Bool.eq_not.2 fun h => Bool.not_ne_self b (side_injective P P' hbij hc hF hf hg hσ hF' i h)
  have hwd : ∀ {x y}, x ∈ closedBall (0 : E3) 1 → y ∈ closedBall (0 : E3) 1 →
      P'.toFun x = P'.toFun y → P.toFun (Λ x) = P.toFun (Λ y) := by
    intro x y hx hy h
    rcases P'.eq_or_of_apply_eq hx hy h with rfl | ⟨i, b, z, hz, rfl, rfl⟩
    · rfl
    rw [hΛd _ z hz, hΛd _ z hz]
    simp only [hσne i b]
    exact (P.apply_disc_not (i, σ (i, b)) (hball i z hz)).symm
  set Ψ : Y → X := fun q =>
    if q ∈ U' then P.toFun (Λ (invFunOn P'.toFun (closedBall 0 1) q)) else f q
  have hU' : ∀ x ∈ closedBall (0 : E3) 1, P'.toFun x ∈ U' := fun x hx =>
    P'.image_eq.le (mem_image_of_mem _ hx)
  have hΨ : ∀ x ∈ closedBall (0 : E3) 1, Ψ (P'.toFun x) = P.toFun (Λ x) := fun x hx => by
    simp only [Ψ, if_pos (hU' x hx)]
    exact hwd (invFunOn_mem ⟨x, hx, rfl⟩) hx (invFunOn_eq ⟨x, hx, rfl⟩)
  refine ⟨Ψ, ?_, ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩, fun q hq => ?_⟩
  · let π : closedBall (0 : E3) 1 → U' := fun x => ⟨P'.toFun x, hU' x x.2⟩
    have hπ : Continuous π := P'.continuousOn_toFun.domRestrict.subtype_mk _
    have hπs : Surjective π := fun ⟨q, hq⟩ => by
      obtain ⟨x, hx, e⟩ := P'.image_eq.ge hq
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff,
      show U'.domRestrict Ψ ∘ π = fun x : closedBall (0 : E3) 1 => P.toFun (Λ x) from
        funext fun x => hΨ x x.2]
    exact P.continuousOn_toFun.comp_continuous (Λ.continuous.comp continuous_subtype_val)
      fun x => hΛ x.2
  · obtain ⟨x, hx, rfl⟩ := P'.image_eq.ge hq
    rw [hΨ x hx]
    exact P.image_eq.le (mem_image_of_mem _ (hΛ hx))
  · obtain ⟨x, hx, rfl⟩ := P'.image_eq.ge hq
    obtain ⟨y, hy, rfl⟩ := P'.image_eq.ge hq'
    rw [hΨ x hx, hΨ y hy] at h
    rcases P.eq_or_of_apply_eq (hΛ hx) (hΛ hy) h with e | ⟨i, b, z, hz, e, e'⟩
    · rw [Λ.injective e]
    have hsrc : ∀ {x}, x ∈ closedBall (0 : E3) 1 → ∀ {q}, Λ x = P.disc q z →
        ∃ b' z', z' ∈ closedBall (0 : E2) 1 ∧ x = P'.disc (q.1, b') z' ∧ σ (q.1, b') = q.2 ∧
          radialHomeomorph (g q.1) z' = z := by
      intro x hx q e
      have hxs : x ∈ sphere (0 : E3) 1 := by
        rw [mem_sphere_zero_iff_norm, ← norm_radialHomeomorph Lh, e]
        exact mem_sphere_zero_iff_norm.1 (P.mapsTo_disc q hz)
      by_cases hd : ∃ p, x ∈ P'.disc p '' closedBall 0 1
      · obtain ⟨⟨j, b'⟩, z', hz', rfl⟩ := hd
        rw [hΛd _ z' hz'] at e
        obtain ⟨h1, h2⟩ := P.disc_injective (hball j z' hz') hz e
        subst h1
        exact ⟨b', z', hz', rfl, rfl, h2⟩
      · obtain ⟨-, h1, -, h3⟩ :=
          lift_spec P P' (σ := σ) (g := g) hbij hc (x := ⟨x, hxs⟩) (not_exists.1 hd)
        refine absurd ⟨z, hz, ?_⟩ ((P.unique_of_notMem_curve h1.1 h1.1 h1.2 h3 rfl).2 q)
        exact e.symm.trans (hΛs ⟨x, hxs⟩)
    obtain ⟨b₁, z₁, hz₁, rfl, hb₁, hw₁⟩ := hsrc hx e
    obtain ⟨b₂, z₂, hz₂, rfl, hb₂, hw₂⟩ := hsrc hy e'
    obtain rfl := (radialHomeomorph (g i)).injective (hw₁.trans hw₂.symm)
    have hne : b₂ ≠ b₁ := fun h => by rw [h, hb₁] at hb₂; exact Bool.self_ne_not b hb₂
    rw [Bool.eq_not.2 hne]
    exact (P'.apply_disc_not (i, b₁) hz₁).symm
  · obtain ⟨y, hy, rfl⟩ := P.image_eq.ge hq
    obtain ⟨x, rfl⟩ := Λ.surjective y
    have hx : x ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_radialHomeomorph] at hy
      exact mem_closedBall_zero_iff.2 hy
    exact ⟨P'.toFun x, hU' x hx, hΨ x hx⟩
  · obtain ⟨x, hx, rfl⟩ := P'.exists_apply_eq hq
    rw [hΨ x hx.1]
    have hxs := ((P'.mem_iff hx.1).1 hx.2).1
    rw [hΛs ⟨x, hxs⟩]
    exact (apply_lift P P' (σ := σ) hbij hc hg (x := ⟨x, hxs⟩) hx.2).2

end CuttingMap

end Canon
