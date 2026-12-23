import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Regions
import Canon.Other.Proofs.Lemmas.Topology.FlowTubeCut
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldLoops

/-!
# Loops of a frame cut along a sheet in position

The sheet and the discs meet in arcs with ends on the edge, and both have tubes in the piece. So
the sheet off the discs and the discs off the sheet are injective on fundamental groups in the
whole open sheet and discs. If the open sheet is injective in the open piece, its patches in the
regions, which have no essential loops, have none either, and so the regions cut along it have
none.

## Main results

* `Canon.Sutured.Frame.IsTransversal.injective_sheet_diff`
* `Canon.Sutured.Frame.IsTransversal.subsingleton_fundamentalGroup_patches`
* `Canon.Sutured.Frame.IsTransversal.subsingleton_fundamentalGroup_regionSet_diff`
* `Canon.Sutured.Frame.IsTransversal.fundamentalGroup_map_injective_discs_diff`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

/-- A unit complex number with vanishing imaginary part and non-negative real part is one. -/
private theorem eq_one {z : ℂ} (hn : ‖z‖ = 1) (hi : z.im = 0) (hr : 0 ≤ z.re) : z = 1 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  refine Complex.ext ?_ (by simpa using hi)
  rw [Complex.one_re]
  nlinarith

/-- Components without essential loops leave the region set without any. -/
private theorem subsingleton_regionSet (F : Frame O P) (x : F.regionSet) :
    Subsingleton (FundamentalGroup F.regionSet x) :=
  subsingleton_fundamentalGroup_of_components (fun _ hy => F.simplyConnected _ hy.1 hy.2.1 hy.2.2) x

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

variable [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Near its middle level a band is a tube, if it is one near each point of that level. -/
private theorem exists_tube [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    {ι : Type*} [Fintype ι] {u : N → ℝ} {σ : ι → N → ℝ}
    {Z : ι → Set N} {K G : Set N} {J : Set ι}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hσ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hK : IsCompact K) (hZ : ∀ i, IsClosed (Z i)) (hG : IsOpen G)
    (hKG : ∀ x ∈ K, u x = 0 → x ∈ G)
    (hind : ∀ x ∈ K, u x = 0 → ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i, x ∈ Z i → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ i) x w = v i)
    (hZ0 : ∀ i, ∀ x ∈ K ∩ G, x ∈ Z i → σ i x = 0)
    (hJ : ∀ x ∈ K ∩ G, ∀ j ∈ J, 0 ≤ σ j x ∧ (σ j x = 0 → x ∈ Z j))
    (hKloc : ∀ x ∈ K ∩ G, ∀ᶠ y in 𝓝 x,
      (∀ j ∈ J, 0 ≤ σ j y) → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ K)
    (hZloc : ∀ i, ∀ x ∈ K ∩ G, x ∈ Z i → ∀ᶠ y in 𝓝 x,
      y ∈ K → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ Z i)
    {p : N → Prop} (hp : ∀ x y, (∀ i, y ∈ Z i ↔ x ∈ Z i) → p x → p y) :
    ∃ (Φ : ℝ → N → N) (s : ℝ), 0 < s ∧ (∀ x ∈ K, |u x| < s → x ∈ G) ∧
      IsFlowTube Φ u s {x | x ∈ K ∧ u x = 0 ∧ p x} {x | x ∈ K ∧ |u x| < s ∧ p x} := by
  set G' := G ∩ interior {y | ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y w = c ∧ ∀ i, y ∈ Z i → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ i) y w = v i}
  have hK0 : ∀ x ∈ K, u x = 0 → x ∈ G' := fun x hx h0 => ⟨hKG x hx h0,
    mem_interior_iff_mem_nhds.2 (eventually_independent hu hσ hZ (hind x hx h0))⟩
  obtain ⟨s, hs, hsG⟩ : ∃ s > 0, ∀ x ∈ K, |u x| ≤ s → x ∈ G' := by
    rcases (K \ G').eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => sdiff_eq_empty.1 he hx⟩
    obtain ⟨m, hm, hmin⟩ := (hK.diff (hG.inter isOpen_interior)).exists_isMinOn hne
      hu.continuous.abs.continuousOn
    refine ⟨|u m| / 2, half_pos (abs_pos.2 fun h => hm.2 (hK0 m hm.1 h)), fun x hx hle => ?_⟩
    by_contra hxG
    have h1 : |u m| ≤ |u x| := hmin ⟨hx, hxG⟩
    have h2 : 0 < |u m| := abs_pos.2 fun h => hm.2 (hK0 m hm.1 h)
    linarith
  have hband : ∀ x ∈ K ∩ u ⁻¹' Icc (-s) s, x ∈ K ∩ G ∧ x ∈ G' := fun x hx =>
    ⟨⟨hx.1, (hsG x hx.1 (abs_le.2 hx.2)).1⟩, hsG x hx.1 (abs_le.2 hx.2)⟩
  obtain ⟨Φ, hΦ, h0, hadd, hpush⟩ := exists_band_push (K := K) (J := J) (a := -s) (b := s) hu hσ
    (hK.inter_right (isClosed_Icc.preimage hu.continuous)) hZ
    (fun x hx => interior_subset (hband x hx).2.2) (fun i x hx => hZ0 i x (hband x hx).1)
    (fun x hx => hJ x (hband x hx).1)
    (fun x hx => (hKloc x (hband x hx).1).mono fun y hy _ => hy)
    (fun i x hx hxZ => (hZloc i x (hband x hx).1 hxZ).mono fun y hy hyC => hy hyC.1)
  refine ⟨Φ, s, hs, fun x hx hlt => (hsG x hx hlt.le).1, ⟨hΦ, h0, hadd, hu.continuous.continuousOn,
    ?_, fun x hx => hx.2.1, fun x hx t ht => ?_⟩⟩
  · ext x
    exact ⟨fun h => ⟨⟨h.1, by simpa [h.2.1] using hs, h.2.2⟩, h.2.1⟩,
      fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
  · obtain ⟨hxK, hxs, hxp⟩ := hx
    rw [abs_lt] at hxs
    obtain ⟨h1, h2, h3⟩ := hpush x ⟨hxK, hxs.1.le, hxs.2.le⟩ t
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    exact ⟨⟨h1, h2 ▸ ht, hp x _ h3 hxp⟩, h2⟩

namespace Frame.IsTransversal

variable (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

omit hφ [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- On the sheet the cores are absent. -/
private theorem core_neg {x : N} (hx : 0 ≤ P.height x) (h1 : φ x = 1) (i : Fin F.card) :
    F.core i x < 0 :=
  not_le.1 fun h => hpos.off_cores i x hx h h1

/-- The open sheet has tubes that keep the edge and the discs. -/
private theorem exists_sheetTube {p : N → Prop}
    (hp : ∀ x y, (y ∈ P.edge ↔ x ∈ P.edge) →
      (y ∈ discSet P F.core F.disc ↔ x ∈ discSet P F.core F.disc) → p x → p y) :
    ∃ (Φ : ℝ → N → N) (s : ℝ), 0 < s ∧ (∀ x ∈ P.side ∩ {y | 0 ≤ (φ y).re}, |(φ x).im| < s →
      x ∈ {y | 0 < (φ y).re} ∩ ⋂ i, {y | F.core i y < 0}) ∧
      IsFlowTube Φ (fun y => (φ y).im) s
        {x | x ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ (φ x).im = 0 ∧ p x}
        {x | x ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ |(φ x).im| < s ∧ p x} := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hφc := hφ.contMDiff.continuous
  have hre : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφc)
  have hreD : IsOpen {y | 0 < (F.disc y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hcores : IsOpen (⋂ i, {y | F.core i y < 0}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hedge : IsClosed P.edge := P.isCompact_edge.isClosed
  refine exists_tube (u := fun y => (φ y).im)
    (σ := fun j : Bool => bif j then fun y => (F.disc y).im else P.height)
    (Z := fun j : Bool => bif j then discSet P F.core F.disc else P.edge)
    (K := P.side ∩ {y | 0 ≤ (φ y).re}) (G := {y | 0 < (φ y).re} ∩ ⋂ i, {y | F.core i y < 0})
    (J := {false}) hi (by rintro (_ | _) <;> assumption)
    (P.isCompact_side.inter_right
      (isClosed_le continuous_const (Complex.continuous_re.comp hφc)))
    (by rintro (_ | _); exacts [hedge, F.isCompact_discSet.isClosed]) (hre.inter hcores)
    (fun x hx h0 => by
      have h1 := eq_one (hφ.norm_eq_one x hx.1) h0 hx.2
      exact ⟨by simp [h1], mem_iInter.2 fun i => hpos.core_neg hx.1 h1 i⟩)
    (fun x hx h0 c v => by
      have h1 := eq_one (hφ.norm_eq_one x hx.1) h0 hx.2
      by_cases he : P.height x = 0 <;> by_cases hD : x ∈ discSet P F.core F.disc
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd hh x) (hmd hi x) (hmd ht x)
          (hpos.transverse_edge x hD he h1) (v false) c (v true)
        exact ⟨w, hw2, fun j _ => by cases j <;> assumption⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hh x) (hmd hi x) (hφ.transverse x he h1)
          (v false) c
        refine ⟨w, hw2, ?_⟩
        rintro (_ | _) hj
        exacts [hw1, absurd hj hD]
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hi x) (hmd ht x)
          (hpos.transverse x hD h1) c (v true)
        refine ⟨w, hw1, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj he, hw2]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (hφ.regular x hx.1 h1) c
        refine ⟨w, hw, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj he, absurd hj hD])
    (by
      rintro (_ | _) x - hx
      exacts [hx, (congrArg Complex.im hx.2).trans Complex.one_im])
    (by rintro x hx _ rfl; exact ⟨hx.1.1, fun h => h⟩)
    (fun x hx => by
      filter_upwards [hre.eventually_mem hx.2.1] with y hy hyJ _
      exact ⟨hyJ false rfl, le_of_lt hy⟩)
    (by
      rintro (_ | _) x hx hxZ
      · filter_upwards with y _ hzero
        exact hzero false hxZ
      · filter_upwards [hreD.eventually_mem (show 0 < (F.disc x).re by simp [show F.disc x = 1 from
            hxZ.2]), hcores.eventually_mem hx.2.2] with y hy hyc hyK hzero
        have hoff : y ∈ offCores P F.core := ⟨hyK.1, fun i => le_of_lt (mem_iInter.1 hyc i)⟩
        exact ⟨hoff, eq_one (F.norm_eq_one y hoff) (hzero true hxZ) (le_of_lt hy)⟩)
    (p := p) fun y z h hy => hp y z (h false) (h true) hy

omit [SigmaCompactSpace N] in
/-- The arcs in which the open sheet meets the discs have no essential loops. -/
private theorem subsingleton_arcs
    (x : {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1}) :
    Subsingleton (FundamentalGroup {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} x) := by
  revert x
  set Γ := {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1}
  intro x
  set V : Set N := {y | 0 < P.height y} ∩ ({y | 0 < (φ y).re} ∩
    ({y | 0 < (F.disc y).re} ∩ ⋂ i, {y | F.core i y < 0}))
  have hV : IsOpen V := (isOpen_lt continuous_const P.continuous_height).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).inter
        (isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const)))
  have hoff : ∀ y ∈ V, y ∈ offCores P F.core := fun y hy =>
    ⟨le_of_lt hy.1, fun i => le_of_lt (mem_iInter.1 hy.2.2.2 i)⟩
  have hΓV : Γ = {y | y ∈ V ∧ (φ y).im = 0 ∧ (F.disc y).im = 0} := by
    ext y
    refine ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, by simp [h1], by simp [h2],
      mem_iInter.2 fun i => hpos.core_neg h.le h1 i⟩, by simp [h1], by simp [h2]⟩,
      fun ⟨hy, h1, h2⟩ => ⟨hy.1, eq_one (hφ.norm_eq_one y (le_of_lt hy.1)) h1 (le_of_lt hy.2.1),
        eq_one (F.norm_eq_one y (hoff y hy)) h2 (le_of_lt hy.2.2.1)⟩⟩
  have harcs : HasArcs Γ := by
    rw [hΓV]
    refine hasArcs_pairZeros_inter (Complex.imCLM.contMDiff.comp hφ.contMDiff)
      (Complex.imCLM.contMDiff.comp F.contMDiff) hV fun y hy h1 h2 => ?_
    obtain ⟨-, h1', h2'⟩ := hΓV.ge ⟨hy, h1, h2⟩
    exact hpos.transverse y ⟨hoff y hy, h2'⟩ h1'
  refine harcs.subsingleton_fundamentalGroup (fun z => ⟨fun e => ?_⟩) x
  -- a circle would miss the edge
  have := harcs.locallyConnectedSpace
  set Γ' := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  have hsub : Γ ⊆ Γ' := fun y hy =>
    ⟨⟨⟨hy.1.le, fun i => (hpos.core_neg hy.1.le hy.2.1 i).le⟩, hy.2.2⟩, hy.2.1⟩
  have hΓ' : Γ = Γ' ∩ {y | 0 < P.height y} :=
    Set.ext fun y => ⟨fun hy => ⟨hsub hy, hy.1⟩, fun hy => ⟨hy.2, hy.1.2, hy.1.1.2⟩⟩
  have hC : IsCompact (connectedComponent z) :=
    isCompact_iff_compactSpace.2 e.symm.compactSpace
  set C : Set Γ' := Set.inclusion hsub '' connectedComponent z
  have hopen : IsOpenEmbedding (Set.inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (isOpen_lt continuous_const P.continuous_height).preimage continuous_subtype_val
      using 1
    ext y
    exact ⟨fun h => h.1, fun h => hΓ'.ge ⟨y.2, h⟩⟩
  have hclopen : IsClopen C := ⟨(hC.image hopen.continuous).isClosed,
    hopen.isOpenMap _ isOpen_connectedComponent⟩
  obtain ⟨y, hy, hyE⟩ := hpos.arcs z (hsub z.2).1 z.2.2.1
  rw [connectedComponentIn_eq_image (hsub z.2)] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨v, -, hv⟩ := hclopen.connectedComponent_subset
    (show (⟨z, hsub z.2⟩ : Γ') ∈ C from ⟨z, mem_connectedComponent, rfl⟩) hw
  exact v.2.1.ne' (show P.height (v : N) = 0 from (congrArg P.height
    (congrArg Subtype.val hv)).trans hyE)

/-- The open sheet less some of its arcs with the discs is injective on fundamental groups in it,
if these are the arcs in a closed set. -/
theorem injective_sheet_diff {A : Set N} (hA : IsClosed A)
    (hAo : ∀ y ∈ {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} ∩ A,
      ∀ᶠ v in 𝓝 y, v ∈ {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} → v ∈ A) :
    ∀ a : ({y | 0 < P.height y ∧ φ y = 1} \
      ({y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} ∩ A) : Set N), Injective (FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ :
        C(({y | 0 < P.height y ∧ φ y = 1} \
          ({y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} ∩ A) : Set N),
          {y | 0 < P.height y ∧ φ y = 1})) a) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hφc := hφ.contMDiff.continuous
  have hre : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφc)
  have hreD : IsOpen {y | 0 < (F.disc y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hcores : IsOpen (⋂ i, {y | F.core i y < 0}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hedge : IsClosed P.edge := P.isCompact_edge.isClosed
  -- the tube of the open sheet
  obtain ⟨Φ, s, hs, hsG, htube⟩ := hpos.exists_sheetTube hφ (p := fun y => y ∉ P.edge)
    fun y z h _ hy hz => hy (h.1 hz)
  -- the tube of the arcs in the sheet
  obtain ⟨Ψ, s', hs', hsG', htube'⟩ := exists_tube (u := fun y => (F.disc y).im)
    (σ := fun j : Bool => bif j then fun y => (φ y).im else P.height)
    (Z := fun j : Bool => bif j then P.side ∩ φ ⁻¹' {1} else P.edge)
    (K := P.side ∩ φ ⁻¹' {1} ∩ {y | 0 ≤ (F.disc y).re})
    (G := {y | 0 < (φ y).re} ∩ {y | 0 < (F.disc y).re}) (J := {false}) ht
    (by rintro (_ | _) <;> assumption)
    ((P.isCompact_side.inter_right (isClosed_singleton.preimage hφc)).inter_right
      (isClosed_le continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)))
    (by
      rintro (_ | _)
      exacts [hedge, P.isCompact_side.isClosed.inter (isClosed_singleton.preimage hφc)])
    (hre.inter hreD)
    (fun x hx h0 => by
      have h1 : φ x = 1 := hx.1.2
      have hD := eq_one (F.norm_eq_one x
        ⟨hx.1.1, fun i => (hpos.core_neg hx.1.1 h1 i).le⟩) h0 hx.2
      exact ⟨by simp [h1], by simp [hD]⟩)
    (fun x hx h0 c v => by
      have h1 : φ x = 1 := hx.1.2
      have hoff : x ∈ offCores P F.core := ⟨hx.1.1, fun i => (hpos.core_neg hx.1.1 h1 i).le⟩
      have hD : x ∈ discSet P F.core F.disc := ⟨hoff, eq_one (F.norm_eq_one x hoff) h0 hx.2⟩
      by_cases he : P.height x = 0
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd hh x) (hmd hi x) (hmd ht x)
          (hpos.transverse_edge x hD he h1) (v false) (v true) c
        exact ⟨w, hw3, fun j _ => by cases j <;> assumption⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hi x) (hmd ht x)
          (hpos.transverse x hD h1) (v true) c
        refine ⟨w, hw2, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj he, hw1])
    (by
      rintro (_ | _) x - hx
      exacts [hx, (congrArg Complex.im hx.2).trans Complex.one_im])
    (by rintro x hx _ rfl; exact ⟨hx.1.1.1, fun h => h⟩)
    (fun x hx => by
      filter_upwards [hre.eventually_mem hx.2.1, hreD.eventually_mem hx.2.2] with y hy hy' hyJ hzero
      have hy0 : 0 ≤ P.height y := hyJ false rfl
      exact ⟨⟨hy0, eq_one (hφ.norm_eq_one y hy0) (hzero true ⟨hx.1.1.1, hx.1.1.2⟩) (le_of_lt hy)⟩,
        le_of_lt hy'⟩)
    (by
      rintro (_ | _) x hx hxZ
      · filter_upwards with y _ hzero
        exact hzero false hxZ
      · filter_upwards with y hyK _
        exact hyK.1)
    (p := fun y => y ∉ P.edge) fun y z h hy hz => hy ((h false).1 hz)
  -- the tubes read as open sets
  have hne : ∀ y, 0 ≤ P.height y → y ∉ P.edge → 0 < P.height y := fun y h h' =>
    lt_of_le_of_ne h fun e => h' e.symm
  have hT : {y | y ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ |(φ y).im| < s ∧ y ∉ P.edge} =
      {y | 0 < P.height y} ∩ ({y | 0 < (φ y).re} ∩ {y | |(φ y).im| < s}) := by
    ext y
    exact ⟨fun h => ⟨hne y h.1.1 h.2.2, (hsG y h.1 h.2.1).1, h.2.1⟩,
      fun h => ⟨⟨(show 0 < P.height y from h.1).le, (show 0 < (φ y).re from h.2.1).le⟩,
        h.2.2, fun e => h.1.ne' e⟩⟩
  have hL : {y | y ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ (φ y).im = 0 ∧ y ∉ P.edge} =
      {y | 0 < P.height y ∧ φ y = 1} := by
    ext y
    exact ⟨fun h => ⟨hne y h.1.1 h.2.2, eq_one (hφ.norm_eq_one y h.1.1) h.2.1 h.1.2⟩,
      fun h => ⟨⟨h.1.le, by simp [h.2]⟩, by simp [h.2], fun e => h.1.ne' e⟩⟩
  have hΓ : {y | y ∈ P.side ∩ φ ⁻¹' {1} ∩ {y | 0 ≤ (F.disc y).re} ∧ (F.disc y).im = 0 ∧
      y ∉ P.edge} = {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} := by
    ext y
    exact ⟨fun h => ⟨hne y h.1.1.1 h.2.2, h.1.1.2, eq_one (F.norm_eq_one y ⟨h.1.1.1, fun i =>
        (hpos.core_neg h.1.1.1 h.1.1.2 i).le⟩) h.2.1 h.1.2⟩,
      fun h => ⟨⟨⟨h.1.le, h.2.1⟩, by simp [h.2.2]⟩, by simp [h.2.2], fun e => h.1.ne' e⟩⟩
  rw [hT, hL] at htube
  rw [hΓ] at htube'
  -- the arcs in the set and the part of their tube
  set Γ := {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1}
  set L := {y | 0 < P.height y ∧ φ y = 1}
  set C := {y | y ∈ P.side ∩ φ ⁻¹' {1} ∩ {y | 0 ≤ (F.disc y).re} ∧ |(F.disc y).im| < s' ∧
    y ∉ P.edge}
  obtain ⟨V, hV, hVA, hVΓ⟩ : ∃ V, IsOpen V ∧ Γ ∩ A ⊆ V ∧ Γ ∩ V ⊆ A :=
    ⟨interior {v | v ∈ Γ → v ∈ A}, isOpen_interior,
      fun y hy => mem_interior_iff_mem_nhds.2 (hAo y hy), fun y hy => interior_subset hy.2 hy.1⟩
  obtain ⟨u, hu, huC⟩ := continuousOn_iff'.1 (htube'.continuous.comp_continuousOn
    (htube'.continuousOn.neg.prodMk continuousOn_id) :
      ContinuousOn (fun x => Ψ (-(F.disc x).im) x) C) V hV
  have hWC : L ∩ ({y | 0 < (F.disc y).re} ∩ {y | |(F.disc y).im| < s'}) = C := by
    ext y
    exact ⟨fun h => ⟨⟨⟨h.1.1.le, h.1.2⟩, (show 0 < (F.disc y).re from h.2.1).le⟩,
        h.2.2, fun e => h.1.1.ne' e⟩,
      fun h => ⟨⟨hne y h.1.1.1 h.2.2, h.1.1.2⟩, (hsG' y h.1 h.2.1).2, h.2.1⟩⟩
  have hΓA : ∀ x : (Γ ∩ A : Set N), Subsingleton (FundamentalGroup (Γ ∩ A : Set N) x) := fun x =>
    have := hpos.subsingleton_arcs hφ (Set.inclusion inter_subset_left x)
    (fundamentalGroup_map_injective_of_relClopen inter_subset_left
      (fun v hv => ⟨hv.2, hA.closure_subset (closure_mono inter_subset_right hv.1)⟩)
      (fun v hv => (hAo v hv).mono fun w hw hwΓ => ⟨hwΓ, hw hwΓ⟩) x).subsingleton
  intro a
  refine htube.fundamentalGroup_map_injective_diff ((isOpen_lt continuous_const P.continuous_height
    ).inter (hre.inter (isOpen_lt hi.continuous.abs continuous_const)))
    (U := F.disc ⁻¹' {1}ᶜ ∪ Aᶜ) (W := {y | 0 < (F.disc y).re} ∩ {y | |(F.disc y).im| < s'} ∩ u)
    ((isOpen_compl_singleton.preimage F.contMDiff.continuous).union hA.isOpen_compl)
    ((hreD.inter (isOpen_lt ht.continuous.abs continuous_const)).inter hu) ?_
    (C := C ∩ u) (Ψ := Ψ) (w := fun y => (F.disc y).im) (s' := s') ?_ ?_
    (fun x _ => exists_simplyConnected_nhds x) hΓA _
  · ext y
    exact ⟨fun h => ⟨h.1, fun hg => h.2.elim (fun h' => h' hg.1.2.2) fun h' => h' hg.2⟩,
      fun h => ⟨h.1, (em (F.disc y = 1)).symm.imp (fun hd => hd)
        fun hd hA' => h.2 ⟨⟨h.1.1, h.1.2, hd⟩, hA'⟩⟩⟩
  · rw [← inter_assoc, hWC]
  · refine ⟨htube'.continuous, htube'.zero, htube'.add, htube'.continuousOn.mono inter_subset_left,
      ?_, fun x hx => htube'.abs_lt x hx.1, fun x hx t ht' => ?_⟩
    · ext y
      have hlev : y ∈ Γ ↔ y ∈ C ∧ (F.disc y).im = 0 := Set.ext_iff.1 htube'.level y
      have hfix : (F.disc y).im = 0 → Ψ (-(F.disc y).im) y = y := fun h0 => by
        rw [h0, neg_zero, htube'.zero]
      constructor
      · rintro ⟨hyΓ, hyA⟩
        obtain ⟨hyC, h0⟩ := hlev.1 hyΓ
        refine ⟨⟨hyC, (huC.subset ⟨?_, hyC⟩).1⟩, h0⟩
        show Ψ (-(F.disc y).im) y ∈ V
        rw [hfix h0]
        exact hVA ⟨hyΓ, hyA⟩
      · rintro ⟨⟨hyC, hyu⟩, h0⟩
        have hyΓ := hlev.2 ⟨hyC, h0⟩
        refine ⟨hyΓ, hVΓ ⟨hyΓ, ?_⟩⟩
        have : Ψ (-(F.disc y).im) y ∈ V := (huC.superset ⟨hyu, hyC⟩).1
        rwa [hfix h0] at this
    · obtain ⟨h1, h2⟩ := htube'.move x hx.1 t ht'
      refine ⟨⟨h1, (huC.subset ⟨?_, h1⟩).1⟩, h2⟩
      show Ψ (-(F.disc (Ψ t x)).im) (Ψ t x) ∈ V
      rw [h2, ← htube'.add, show -((F.disc x).im + t) + t = -(F.disc x).im by ring]
      exact (huC.superset ⟨hx.2, hx.1⟩).1

/-- If the open sheet is injective on fundamental groups in the open piece, its patches in the
regions have no essential loops. -/
theorem subsingleton_fundamentalGroup_patches
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (x : (F.regionSet ∩ φ ⁻¹' {1} : Set N)) :
    Subsingleton (FundamentalGroup (F.regionSet ∩ φ ⁻¹' {1} : Set N) x) := by
  have he : F.regionSet ∩ φ ⁻¹' {1} =
      {y | 0 < P.height y ∧ φ y = 1} \
        ({y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} ∩ univ) := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun hg => h.1.2.2 hg.1.2.2⟩,
      fun h => ⟨⟨h.1.1, fun i => hpos.core_neg h.1.1.le h.1.2 i,
        fun hd => h.2 ⟨⟨h.1.1, h.1.2, hd⟩, trivial⟩⟩, h.1.2⟩⟩
  revert x
  rw [he]
  intro x
  have hreg := subsingleton_regionSet F ⟨x, (he.ge x.2).1⟩
  refine ⟨fun p q => hpos.injective_sheet_diff hφ isClosed_univ
    (fun _ _ => Eventually.of_forall fun _ _ => trivial) x (hinc _ ?_)⟩
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  let l : C(({y | 0 < P.height y ∧ φ y = 1} \
      ({y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} ∩ univ) : Set N), F.regionSet) :=
    ⟨fun y => ⟨y, (he.ge y.2).1⟩, continuous_subtype_val.subtype_mk _⟩
  let k : C(F.regionSet, {y | 0 < P.height y}) :=
    ⟨fun y => ⟨y, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have h := (Path.Homotopic.Quotient.eq.1 (hreg.elim
    (Path.Homotopic.Quotient.mk (γ.map l.continuous))
    (Path.Homotopic.Quotient.mk (δ.map l.continuous)))).map k
  exact Path.Homotopic.Quotient.eq.2 h

/-- If the open sheet is injective on fundamental groups in the open piece, the regions cut along it
have no essential loops. -/
theorem subsingleton_fundamentalGroup_regionSet_diff
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (x : (F.regionSet \ φ ⁻¹' {1} : Set N)) :
    Subsingleton (FundamentalGroup (F.regionSet \ φ ⁻¹' {1} : Set N) x) := by
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hφc := hφ.contMDiff.continuous
  have hre : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφc)
  obtain ⟨Φ, s, hs, hsG, htube⟩ := hpos.exists_sheetTube hφ
    (p := fun y => y ∉ P.edge ∧ y ∉ discSet P F.core F.disc)
    fun y z h h' hy => ⟨fun hz => hy.1 (h.1 hz), fun hz => hy.2 (h'.1 hz)⟩
  have hT : {y | y ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ |(φ y).im| < s ∧
      (y ∉ P.edge ∧ y ∉ discSet P F.core F.disc)} =
      F.regionSet ∩ ({y | 0 < (φ y).re} ∩ {y | |(φ y).im| < s}) := by
    ext y
    refine ⟨fun h => ?_, fun h => ⟨⟨le_of_lt h.1.1, (show 0 < (φ y).re from h.2.1).le⟩,
      h.2.2, fun e => h.1.1.ne' e,
      fun hd => h.1.2.2 hd.2⟩⟩
    obtain ⟨hr, hc⟩ := hsG y h.1 h.2.1
    exact ⟨⟨lt_of_le_of_ne h.1.1 fun e => h.2.2.1 e.symm, fun i => mem_iInter.1 hc i,
      fun hd => h.2.2.2 ⟨⟨h.1.1, fun i => le_of_lt (mem_iInter.1 hc i)⟩, hd⟩⟩, hr, h.2.1⟩
  have hL : {y | y ∈ P.side ∩ {y | 0 ≤ (φ y).re} ∧ (φ y).im = 0 ∧
      (y ∉ P.edge ∧ y ∉ discSet P F.core F.disc)} = F.regionSet ∩ φ ⁻¹' {1} := by
    ext y
    refine ⟨fun h => ?_, fun h => ⟨⟨le_of_lt h.1.1, by simp [show φ y = 1 from h.2]⟩,
      by simp [show φ y = 1 from h.2], fun e => h.1.1.ne' e, fun hd => h.1.2.2 hd.2⟩⟩
    have h1 := eq_one (hφ.norm_eq_one y h.1.1) h.2.1 h.1.2
    exact ⟨⟨lt_of_le_of_ne h.1.1 fun e => h.2.2.1 e.symm, hpos.core_neg h.1.1 h1,
      fun hd => h.2.2.2 ⟨⟨h.1.1, fun i => (hpos.core_neg h.1.1 h1 i).le⟩, hd⟩⟩, h1⟩
  rw [hT, hL] at htube
  revert x
  rw [← sdiff_self_inter]
  exact htube.subsingleton_fundamentalGroup_diff (F.isOpen_regionSet.inter
    (hre.inter (isOpen_lt hi.continuous.abs continuous_const))) inter_subset_left
    (by
      rw [sdiff_self_inter]
      exact F.isOpen_regionSet.sdiff (isClosed_singleton.preimage hφc))
    (fun x _ => exists_simplyConnected_nhds x) (subsingleton_regionSet F)
    (hpos.subsingleton_fundamentalGroup_patches hφ hinc)

/-- The open discs off the sheet are injective on fundamental groups in the open discs. -/
theorem fundamentalGroup_map_injective_discs_diff
    (a : ({y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1} \
      {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} : Set N)) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ :
        C(({y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1} \
          {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} : Set N),
          {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1})) a) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  have hφc := hφ.contMDiff.continuous
  have hψc := F.contMDiff.continuous
  have hre : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφc)
  have hreD : IsOpen {y | 0 < (F.disc y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hψc)
  have hcores : IsOpen (⋂ i, {y | F.core i y < 0}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hedge : IsClosed P.edge := P.isCompact_edge.isClosed
  have hZS : IsClosed (P.side ∩ φ ⁻¹' {1}) :=
    P.isCompact_side.isClosed.inter (isClosed_singleton.preimage hφc)
  -- the tube of the open discs
  obtain ⟨Φ, s, hs, hsG, htube⟩ := exists_tube (u := fun y => (F.disc y).im)
    (σ := Sum.elim (fun j : Bool => bif j then fun y => (φ y).im else P.height)
      fun i y => -F.core i y)
    (Z := Sum.elim (fun j : Bool => bif j then P.side ∩ φ ⁻¹' {1} else P.edge)
      fun i => offCores P F.core ∩ {y | F.core i y = 0})
    (K := offCores P F.core ∩ {y | 0 ≤ (F.disc y).re}) (G := {y | 0 < (F.disc y).re})
    (J := {j | j ≠ Sum.inl true}) ht
    (by
      rintro ((_ | _) | i)
      exacts [hh, hi, (hk i).neg])
    (F.isCompact_offCores.inter_right
      (isClosed_le continuous_const (Complex.continuous_re.comp hψc)))
    (by
      rintro ((_ | _) | i)
      exacts [hedge, hZS, F.isCompact_offCores.isClosed.inter
        (isClosed_eq (F.continuous_core i) continuous_const)])
    hreD (fun x hx h0 => by simp [eq_one (F.norm_eq_one x hx.1) h0 hx.2])
    (fun x hx h0 c v => by
      have hD : x ∈ discSet P F.core F.disc :=
        ⟨hx.1, eq_one (F.norm_eq_one x hx.1) h0 hx.2⟩
      have hneg : ∀ i w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w = (-v (Sum.inr i) : ℝ) →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -F.core i y) x w = (v (Sum.inr i) : ℝ) := fun i w hw => by
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-F.core i) x w = _
        rw [mfderiv_neg]
        show -(mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w) = _
        rw [hw]
        exact neg_neg (v (Sum.inr i))
      by_cases hcore : ∃ i, F.core i x = 0
      · obtain ⟨i, hi0⟩ := hcore
        have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj =>
          by_contra fun h => (F.disjoint h).le_bot ⟨hj.ge, hi0.ge⟩
        have hns : x ∉ P.side ∩ φ ⁻¹' {1} := fun h =>
          hpos.off_cores i x h.1 hi0.ge h.2
        by_cases he : P.height x = 0
        · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd hh x) (hmd (hk i) x) (hmd ht x)
            (F.transverse_mouth i x hD he hi0) (v (Sum.inl false)) (-v (Sum.inr i)) c
          refine ⟨w, hw3, ?_⟩
          rintro ((_ | _) | j) hj
          · exact hw1
          · exact absurd hj hns
          · obtain rfl := huniq j hj.2
            exact hneg j w hw2
        · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd (hk i) x) (hmd ht x)
            (F.transverse_core i x hD hi0) (-v (Sum.inr i)) c
          refine ⟨w, hw2, ?_⟩
          rintro ((_ | _) | j) hj
          · exact absurd hj he
          · exact absurd hj hns
          · obtain rfl := huniq j hj.2
            exact hneg j w hw1
      · by_cases he : P.height x = 0 <;> by_cases h1 : φ x = 1
        · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd hh x) (hmd hi x) (hmd ht x)
            (hpos.transverse_edge x hD he h1) (v (Sum.inl false)) (v (Sum.inl true)) c
          refine ⟨w, hw3, ?_⟩
          rintro ((_ | _) | j) hj
          exacts [hw1, hw2, absurd ⟨j, hj.2⟩ hcore]
        · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hh x) (hmd ht x)
            (F.transverse_edge x hD he) (v (Sum.inl false)) c
          refine ⟨w, hw2, ?_⟩
          rintro ((_ | _) | j) hj
          exacts [hw1, absurd hj.2 h1, absurd ⟨j, hj.2⟩ hcore]
        · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hi x) (hmd ht x)
            (hpos.transverse x hD h1) (v (Sum.inl true)) c
          refine ⟨w, hw2, ?_⟩
          rintro ((_ | _) | j) hj
          exacts [absurd hj he, hw1, absurd ⟨j, hj.2⟩ hcore]
        · obtain ⟨w, hw⟩ := exists_mfderiv_single (F.regular x hD) c
          refine ⟨w, hw, ?_⟩
          rintro ((_ | _) | j) hj
          exacts [absurd hj he, absurd hj.2 h1, absurd ⟨j, hj.2⟩ hcore])
    (by
      rintro ((_ | _) | i) x - hx
      exacts [hx, (congrArg Complex.im hx.2).trans Complex.one_im, neg_eq_zero.2 hx.2])
    (by
      rintro x hx ((_ | _) | i) hj
      · exact ⟨hx.1.1.1, fun h => h⟩
      · exact absurd rfl hj
      · exact ⟨neg_nonneg.2 (hx.1.1.2 i), fun h => ⟨hx.1.1, neg_eq_zero.1 h⟩⟩)
    (fun x hx => by
      filter_upwards [hreD.eventually_mem hx.2] with y hy hyJ _
      exact ⟨⟨hyJ (Sum.inl false) (by simp), fun i => neg_nonneg.1 (hyJ (Sum.inr i) (by simp))⟩,
        le_of_lt hy⟩)
    (by
      rintro ((_ | _) | i) x hx hxZ
      · filter_upwards with y _ hzero
        exact hzero (Sum.inl false) hxZ
      · filter_upwards [hre.eventually_mem (show 0 < (φ x).re by simp [show φ x = 1 from hxZ.2])]
          with y hy hyK hzero
        exact ⟨hyK.1.1, eq_one (hφ.norm_eq_one y hyK.1.1) (hzero (Sum.inl true) hxZ) (le_of_lt hy)⟩
      · filter_upwards with y hyK hzero
        exact ⟨hyK.1, neg_eq_zero.1 (hzero (Sum.inr i) hxZ)⟩)
    (p := fun y => y ∉ P.edge ∧ ∀ i, y ∉ offCores P F.core ∩ {z | F.core i z = 0})
    fun y z h hy => ⟨fun hz => hy.1 ((h (Sum.inl false)).1 hz),
      fun i hz => hy.2 i ((h (Sum.inr i)).1 hz)⟩
  -- the tube of the arcs in the discs
  obtain ⟨Ψ, s', hs', hsG', htube'⟩ := exists_tube (u := fun y => (φ y).im)
    (σ := fun j : Bool => bif j then fun y => (F.disc y).im else P.height)
    (Z := fun j : Bool => bif j then discSet P F.core F.disc else P.edge)
    (K := discSet P F.core F.disc ∩ {y | 0 ≤ (φ y).re})
    (G := {y | 0 < (φ y).re} ∩ ({y | 0 < (F.disc y).re} ∩ ⋂ i, {y | F.core i y < 0}))
    (J := {false}) hi (by rintro (_ | _) <;> assumption)
    (F.isCompact_discSet.inter_right
      (isClosed_le continuous_const (Complex.continuous_re.comp hφc)))
    (by rintro (_ | _); exacts [hedge, F.isCompact_discSet.isClosed])
    (hre.inter (hreD.inter hcores))
    (fun x hx h0 => by
      have h1 := eq_one (hφ.norm_eq_one x hx.1.1.1) h0 hx.2
      exact ⟨by simp [h1], by simp [show F.disc x = 1 from hx.1.2],
        mem_iInter.2 fun i => hpos.core_neg hx.1.1.1 h1 i⟩)
    (fun x hx h0 c v => by
      have h1 := eq_one (hφ.norm_eq_one x hx.1.1.1) h0 hx.2
      by_cases he : P.height x = 0
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd hh x) (hmd hi x) (hmd ht x)
          (hpos.transverse_edge x hx.1 he h1) (v false) c (v true)
        exact ⟨w, hw2, fun j _ => by cases j <;> assumption⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hi x) (hmd ht x)
          (hpos.transverse x hx.1 h1) c (v true)
        refine ⟨w, hw1, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj he, hw2])
    (by
      rintro (_ | _) x - hx
      exacts [hx, (congrArg Complex.im hx.2).trans Complex.one_im])
    (by rintro x hx _ rfl; exact ⟨hx.1.1.1.1, fun h => h⟩)
    (fun x hx => by
      filter_upwards [hre.eventually_mem hx.2.1, hreD.eventually_mem hx.2.2.1,
        hcores.eventually_mem hx.2.2.2] with y hy hy' hyc hyJ hzero
      have hoff : y ∈ offCores P F.core :=
        ⟨hyJ false rfl, fun i => le_of_lt (mem_iInter.1 hyc i)⟩
      exact ⟨⟨hoff, eq_one (F.norm_eq_one y hoff) (hzero true hx.1.1) (le_of_lt hy')⟩,
        le_of_lt hy⟩)
    (by
      rintro (_ | _) x hx hxZ
      · filter_upwards with y _ hzero
        exact hzero false hxZ
      · filter_upwards with y hyK _
        exact hyK.1)
    (p := fun y => y ∉ P.edge) fun y z h hy hz => hy ((h false).1 hz)
  have hne : ∀ y, 0 ≤ P.height y → y ∉ P.edge → 0 < P.height y := fun y h h' =>
    lt_of_le_of_ne h fun e => h' e.symm
  have hT : {y | y ∈ offCores P F.core ∩ {y | 0 ≤ (F.disc y).re} ∧ |(F.disc y).im| < s ∧
      (y ∉ P.edge ∧ ∀ i, y ∉ offCores P F.core ∩ {z | F.core i z = 0})} =
      {y | 0 < P.height y} ∩ ((⋂ i, {y | F.core i y < 0}) ∩
        ({y | 0 < (F.disc y).re} ∩ {y | |(F.disc y).im| < s})) := by
    ext y
    refine ⟨fun h => ⟨hne y h.1.1.1 h.2.2.1, mem_iInter.2 fun i => lt_of_le_of_ne (h.1.1.2 i)
      fun e => h.2.2.2 i ⟨h.1.1, e⟩, hsG y h.1 h.2.1, h.2.1⟩, fun h => ?_⟩
    have hk' := mem_iInter.1 h.2.1
    exact ⟨⟨⟨le_of_lt h.1, fun i => le_of_lt (hk' i)⟩, (show 0 < (F.disc y).re from h.2.2.1).le⟩,
      h.2.2.2,
      fun e => h.1.ne' e, fun i e => (hk' i).ne e.2⟩
  have hL : {y | y ∈ offCores P F.core ∩ {y | 0 ≤ (F.disc y).re} ∧ (F.disc y).im = 0 ∧
      (y ∉ P.edge ∧ ∀ i, y ∉ offCores P F.core ∩ {z | F.core i z = 0})} =
      {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y = 1} := by
    ext y
    exact ⟨fun h => ⟨hne y h.1.1.1 h.2.2.1, fun i => lt_of_le_of_ne (h.1.1.2 i)
        fun e => h.2.2.2 i ⟨h.1.1, e⟩, eq_one (F.norm_eq_one y h.1.1) h.2.1 h.1.2⟩,
      fun h => ⟨⟨⟨h.1.le, fun i => (h.2.1 i).le⟩, by simp [h.2.2]⟩, by simp [h.2.2],
        fun e => h.1.ne' e, fun i e => (h.2.1 i).ne e.2⟩⟩
  have hΓ : {y | y ∈ discSet P F.core F.disc ∩ {y | 0 ≤ (φ y).re} ∧ (φ y).im = 0 ∧ y ∉ P.edge} =
      {y | 0 < P.height y ∧ φ y = 1 ∧ F.disc y = 1} := by
    ext y
    exact ⟨fun h => ⟨hne y h.1.1.1.1 h.2.2, eq_one (hφ.norm_eq_one y h.1.1.1.1) h.2.1 h.1.2,
        h.1.1.2⟩,
      fun h => ⟨⟨⟨⟨h.1.le, fun i => (hpos.core_neg h.1.le h.2.1 i).le⟩, h.2.2⟩,
        by simp [h.2.1]⟩, by simp [h.2.1], fun e => h.1.ne' e⟩⟩
  rw [hT, hL] at htube
  rw [hΓ] at htube'
  refine htube.fundamentalGroup_map_injective_diff ((isOpen_lt continuous_const P.continuous_height
    ).inter (hcores.inter (hreD.inter (isOpen_lt ht.continuous.abs continuous_const))))
    (U := φ ⁻¹' {1}ᶜ) (W := {y | 0 < (φ y).re} ∩ {y | |(φ y).im| < s'})
    (isOpen_compl_singleton.preimage hφc)
    (hre.inter (isOpen_lt hi.continuous.abs continuous_const)) ?_ ?_ htube'
    (fun x _ => exists_simplyConnected_nhds x) (hpos.subsingleton_arcs hφ) a
  · ext y
    exact ⟨fun h => ⟨h.1, fun hg => h.2 hg.2.1⟩,
      fun h => ⟨h.1, fun hd => h.2 ⟨h.1.1, hd, h.1.2.2⟩⟩⟩
  · ext y
    refine ⟨fun h => ⟨⟨⟨⟨h.1.1.le, fun i => (h.1.2.1 i).le⟩, h.1.2.2⟩,
      (show 0 < (φ y).re from h.2.1).le⟩, h.2.2,
      fun e => h.1.1.ne' e⟩, fun h => ?_⟩
    obtain ⟨hr, -, hc⟩ := hsG' y h.1 h.2.1
    exact ⟨⟨hne y h.1.1.1.1 h.2.2, fun i => by exact mem_iInter.1 hc i, h.1.1.2⟩, hr, h.2.1⟩

end Frame.IsTransversal

end Canon.Sutured

end
