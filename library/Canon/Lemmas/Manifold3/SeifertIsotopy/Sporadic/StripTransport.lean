/-
Paths and crossings carried along a flow of levels in the strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Transport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths and crossings carried along levels

Paths of a set of the plane with the same ends in one simply connected part of it are homotopic in
the set; arcs of levels, segments of edges and images of star-shaped sets are such parts.  A flow
of levels carries the crossings of an edge to crossings, in the same order and with the same
signs, and the square swept by a piece of an arc is a homotopy.

## Main results

* `Manifold3.SeifertIsotopy.homotopic_of_isSimplyConnected`
* `Manifold3.SeifertIsotopy.homotopic_of_square`
* `Manifold3.SeifertIsotopy.Thin.IsLevelFlow.isCrossings`
* `Manifold3.SeifertIsotopy.Thin.IsLevelFlow.pos_iff`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {X : Set E}

/-- **Paths in one simply connected part of a set are homotopic in the set.** -/
theorem homotopic_of_isSimplyConnected {K : Set E} (hK : IsSimplyConnected K) (hKX : K ⊆ X)
    {x y : X} (p q : Path x y) (hp : ∀ s, (p s : E) ∈ K) (hq : ∀ s, (q s : E) ∈ K) :
    p.Homotopic q := by
  have := hK.simplyConnectedSpace
  have hx : (x : E) ∈ K := p.source ▸ hp 0
  have hy : (y : E) ∈ K := p.target ▸ hp 1
  let lift : ∀ r : Path x y, (∀ s, (r s : E) ∈ K) → Path (⟨x, hx⟩ : K) ⟨y, hy⟩ := fun r hr =>
    ⟨⟨fun s => ⟨r s, hr s⟩, (continuous_subtype_val.comp r.continuous).subtype_mk _⟩,
      Subtype.ext (show (r 0 : E) = x by rw [r.source]),
      Subtype.ext (show (r 1 : E) = y by rw [r.target])⟩
  exact ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Set.inclusion hKX, continuous_inclusion hKX⟩).pathCast
      (show x = Set.inclusion hKX ⟨x, hx⟩ from rfl) (show y = Set.inclusion hKX ⟨y, hy⟩ from rfl)

/-- Two points of a simply connected part are joined inside it. -/
theorem exists_path_mem {K : Set E} (hK : IsSimplyConnected K) (hKX : K ⊆ X) {x y : X}
    (hx : (x : E) ∈ K) (hy : (y : E) ∈ K) : ∃ p : Path x y, ∀ s, (p s : E) ∈ K := by
  obtain ⟨p, hp⟩ := hK.isPathConnected.joinedIn x hx y hy
  exact ⟨⟨⟨fun s => ⟨p s, hKX (hp s)⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
    Subtype.ext p.target⟩, hp⟩

/-- **A square in the set** makes its bottom side homotopic to the other three. -/
theorem homotopic_of_square (H : C(I × I, X)) {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (A : Path x x') (B : Path y y') (hp : ∀ u, H (0, u) = p u) (hq : ∀ u, H (1, u) = q u)
    (hA : ∀ s, H (s, 0) = A s) (hB : ∀ s, H (s, 1) = B s) :
    p.Homotopic (A.trans (q.trans B.symm)) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  let side₀ : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun u => (0, u), by fun_prop⟩, rfl, rfl⟩
  let side₁ : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun u => (1, u), by fun_prop⟩, rfl, rfl⟩
  let sA : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let sB : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  have hx : x = H (0, 0) := by rw [hp, p.source]
  have hy : y = H (0, 1) := by rw [hp, p.target]
  have key := ((SimplyConnectedSpace.paths_homotopic side₀
    (sA.trans (side₁.trans sB.symm))).map H).pathCast hx hy
  have e₀ : (side₀.map H.continuous).cast hx hy = p := Path.ext (funext fun u => hp u)
  have e₁ : ((sA.trans (side₁.trans sB.symm)).map H.continuous).cast hx hy =
      A.trans (q.trans B.symm) := by
    ext u
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [congrArg Subtype.val (hA _), congrArg Subtype.val (hq _), congrArg Subtype.val (hB _)]
  rwa [e₀, e₁] at key

/-- An injective path on an interval has a simply connected image. -/
theorem isSimplyConnected_image_Icc [T2Space E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    IsSimplyConnected (f '' Icc a b) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have he := hf.domRestrict.isClosedEmbedding hi.injective
  rw [← Set.range_domRestrict, ← image_univ]
  refine he.isEmbedding.isSimplyConnected_image.2 ?_
  have : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

/-- A simply connected set is carried to one by a map with a continuous inverse. -/
theorem isSimplyConnected_image_of_leftInvOn {f : E → E'} {f' : E' → E} {K : Set E}
    (hK : IsSimplyConnected K) (hf : ContinuousOn f K) (hf' : ContinuousOn f' (f '' K))
    (h : ∀ x ∈ K, f' (f x) = x) : IsSimplyConnected (f '' K) := by
  have hback : ∀ y : f '' K, f' y ∈ K := fun y => by
    obtain ⟨_, x, hx, rfl⟩ := y
    rwa [h x hx]
  let φ : K ≃ₜ f '' K :=
    { toFun := fun x => ⟨f x, mem_image_of_mem f x.2⟩
      invFun := fun y => ⟨f' y, hback y⟩
      left_inv := fun x => Subtype.ext (h x x.2)
      right_inv := fun y => by
        obtain ⟨_, x, hx, rfl⟩ := y
        exact Subtype.ext (congrArg f (h x hx))
      continuous_toFun := hf.domRestrict.subtype_mk fun x => mem_image_of_mem f x.2
      continuous_invFun := hf'.domRestrict.subtype_mk hback }
  exact show SimplyConnectedSpace _ from φ.toHomotopyEquiv.simplyConnectedSpace_iff.1 hK

variable {g : ℝ × ℝ → ℝ} {t : ℝ} {w : ℝ → ℝ × ℝ}

/-- An arc is simply connected. -/
theorem isSimplyConnected_arc (hw : IsBandArc g t w) : IsSimplyConnected (w '' Icc (-1) 1) :=
  isSimplyConnected_image_Icc (by norm_num) hw.smooth.continuous.continuousOn fun y hy r hr he =>
    (hw.injOn y hy r hr 0 (by simp [he, Prod.mk_zero_zero])).1

/-- An interval of an edge is simply connected. -/
theorem isSimplyConnected_edge (c : ℝ) {S : Set ℝ} (hS : IsPreconnected S) (hne : S.Nonempty) :
    IsSimplyConnected ({c} ×ˢ S) := by
  obtain ⟨a, ha⟩ := hne
  have : ContractibleSpace ({c} ×ˢ S : Set (ℝ × ℝ)) :=
    ((convex_singleton c).prod hS.ordConnected.convex).contractibleSpace ⟨(c, a), rfl, ha⟩
  exact SimplyConnectedSpace.ofContractible _

/-- Two points of a connected part of an arc lie in a simply connected piece of it. -/
theorem exists_isSimplyConnected_between (hw : IsBandArc g t w) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hsub : S ⊆ w '' Icc (-1) 1) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    ∃ P, IsSimplyConnected P ∧ p ∈ P ∧ q ∈ P ∧ P ⊆ S := by
  obtain ⟨a, ha, rfl⟩ := hsub hp
  obtain ⟨b, hb, rfl⟩ := hsub hq
  have hinj : InjOn w (Icc (-1) 1) := fun y hy r hr he =>
    (hw.injOn y hy r hr 0 (by simp [he, Prod.mk_zero_zero])).1
  have hI : uIcc a b ⊆ Icc (-1) 1 := uIcc_subset_Icc ha hb
  refine ⟨w '' uIcc a b, isSimplyConnected_image_Icc inf_le_sup
    hw.smooth.continuous.continuousOn (hinj.mono hI), mem_image_of_mem w left_mem_uIcc,
    mem_image_of_mem w right_mem_uIcc, ?_⟩
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have he := hw.smooth.continuous.continuousOn.domRestrict.isClosedEmbedding hinj.injective
  have hpre : IsPreconnected {y ∈ Icc (-1 : ℝ) 1 | w y ∈ S} := by
    have h1 : IsPreconnected ((Icc (-1 : ℝ) 1).domRestrict w ⁻¹' S) := by
      rw [← he.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
      · exact hS
      · rw [range_domRestrict]
        exact hsub
    have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
    rw [show {y ∈ Icc (-1 : ℝ) 1 | w y ∈ S} =
      Subtype.val '' ((Icc (-1 : ℝ) 1).domRestrict w ⁻¹' S) from ?_]
    · exact h2
    · ext y
      exact ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.2, hx⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hpre.ordConnected.uIcc_subset ⟨ha, hp⟩ ⟨hb, hq⟩ hy).2

/-- `θ` lists the crossings of the level `t` by the height `f` of an edge in order. -/
structure IsCrossings (f : ℝ → ℝ) (t : ℝ) (θ : ℤ → ℝ) : Prop where
  mono : StrictMono θ
  iff : ∀ s, f s = t ↔ ∃ i, θ i = s

namespace IsCrossings

variable {f : ℝ → ℝ} {θ : ℤ → ℝ}

/-- Crossings of a height are zeros of its difference with the level. -/
theorem congr_zero (h : IsCrossings f t θ) {f' : ℝ → ℝ} (hf : ∀ s, f' s = f s - t) :
    IsCrossings f' 0 θ :=
  ⟨h.mono, fun s => by rw [hf, sub_eq_zero]; exact h.iff s⟩

/-- Zeros of the difference with a level are crossings. -/
theorem of_zero {f' : ℝ → ℝ} (h : IsCrossings f' 0 θ) (hf : ∀ s, f' s = f s - t) :
    IsCrossings f t θ :=
  ⟨h.mono, fun s => by rw [← sub_eq_zero, ← hf]; exact h.iff s⟩

/-- There is no crossing between neighbours. -/
theorem ne_of_mem (h : IsCrossings f t θ) {k : ℤ} {s : ℝ} (hs : s ∈ Ioo (θ k) (θ (k + 1))) :
    f s ≠ t := fun he => by
  obtain ⟨i, rfl⟩ := (h.iff s).1 he
  have h1 := h.mono.lt_iff_lt.1 hs.1
  have h2 := h.mono.lt_iff_lt.1 hs.2
  omega

/-- **The height stays below between a falling crossing and the next.** -/
theorem lt_of_deriv_neg (h : IsCrossings f t θ) (hf : Continuous f) {k : ℤ} {d : ℝ}
    (hd : HasDerivAt f d (θ k)) (hneg : d < 0) {s : ℝ} (hs : s ∈ Ioo (θ k) (θ (k + 1))) :
    f s < t := by
  have hft : f (θ k) = t := (h.iff _).2 ⟨k, rfl⟩
  obtain ⟨r, hr, hr1, hr2⟩ := ((hd.tendsto_slope.mono_left (nhdsWithin_mono (θ k)
    (fun x (hx : x ∈ Ioi (θ k)) => ne_of_gt hx))).eventually (gt_mem_nhds hneg) |>.and
      (Ioo_mem_nhdsGT hs.1)).exists
  rw [slope_def_field, hft, div_lt_iff₀ (sub_pos.2 hr1), zero_mul] at hr
  by_contra hge
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hr2.le hf.continuousOn
    (show t ∈ Icc (f r) (f s) from ⟨by linarith, not_lt.1 hge⟩)
  exact h.ne_of_mem ⟨hr1.trans_le hx.1, hx.2.trans_lt hs.2⟩ hxt

/-- Crossings `k` and `l` with none between them are neighbours. -/
theorem eq_succ (h : IsCrossings f t θ) {k l : ℤ} (hkl : θ k < θ l)
    (hne : ∀ s ∈ Ioo (θ k) (θ l), f s ≠ t) : l = k + 1 := by
  have h1 := h.mono.lt_iff_lt.1 hkl
  by_contra hne'
  exact hne (θ (k + 1)) ⟨h.mono (lt_add_one k), h.mono (by omega)⟩ ((h.iff _).2 ⟨_, rfl⟩)

end IsCrossings

namespace Thin.IsLevelFlow

variable {F : ℝ × (ℝ × ℝ) → ℝ} {T : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)} (hT : IsLevelFlow F T) {s r c : ℝ}
include hT

/-- An image on an edge in coordinates. -/
theorem eq_edge (hc : |c| = 1) (s r a : ℝ) : T (s, r, (c, a)) = (c, (T (s, r, (c, a))).2) :=
  Prod.ext (hT.edge s r (c, a) hc) rfl

/-- Images of crossings are crossings. -/
theorem zero_edge (hc : |c| = 1) (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {a : ℝ}
    (ha : F (s, (c, a)) = 0) : F (r, (c, (T (s, r, (c, a))).2)) = 0 := by
  rw [← hT.eq_edge hc]
  exact (hT.mem s hs r hr _ hc.le ha).2

/-- **The order along an edge is kept.** -/
theorem edge_lt (hc : |c| = 1) (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hab : a < b) : (T (s, r, (c, a))).2 < (T (s, r, (c, b))).2 := by
  set φ := fun u => (T (s, u, (c, b))).2 - (T (s, u, (c, a))).2
  have hφ : Continuous φ := by fun_prop
  by_contra hle
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := s) (b := r) hφ.continuousOn
    (show (0 : ℝ) ∈ uIcc (φ s) (φ r) from mem_uIcc.2 (Or.inr
      ⟨sub_nonpos.2 (not_lt.1 hle), by simpa [φ, hT.refl] using hab.le⟩))
  have he : T (s, u, (c, b)) = T (s, u, (c, a)) := by
    rw [hT.eq_edge hc, hT.eq_edge hc s u a]
    exact congrArg (Prod.mk c) (sub_eq_zero.1 hu0)
  have := congrArg (fun z => T (u, s, z)) he
  simp only [hT.comp s hs u (uIcc_subset_Icc hs hr hu) s (c, b) hc.le,
    hT.comp s hs u (uIcc_subset_Icc hs hr hu) s (c, a) hc.le, hT.refl, Prod.mk.injEq] at this
  exact hab.ne' this.2

/-- **The flow carries the crossings of an edge to those at the other parameter.** -/
theorem isCrossings (hc : |c| = 1) (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {θ : ℤ → ℝ}
    (h : IsCrossings (fun a => F (s, (c, a))) 0 θ) :
    IsCrossings (fun a => F (r, (c, a))) 0 fun i => (T (s, r, (c, θ i))).2 := by
  refine ⟨fun i j hij => hT.edge_lt hc hs hr (h.mono hij), fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := (h.iff _).1 (hT.zero_edge hc hr hs ha)
    refine ⟨i, ?_⟩
    show (T (s, r, (c, θ i))).2 = a
    rw [hi, ← hT.eq_edge hc, hT.comp r hr s hs _ _ hc.le, hT.refl]
  · rintro ⟨i, rfl⟩
    exact hT.zero_edge hc hs hr ((h.iff _).2 ⟨i, rfl⟩)

/-- **The signs of the crossings are kept.** -/
theorem pos_iff (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, IsRegularLevel (fun z => F (u, z)) 0) (hc : |c| = 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : F (s, (c, a)) = 0) :
    0 < fderiv ℝ (fun z => F (s, z)) (c, a) (0, 1) ↔
      0 < fderiv ℝ (fun z => F (r, z)) (T (s, r, (c, a))) (0, 1) := by
  have hd : ∀ q : ℝ × (ℝ × ℝ), fderiv ℝ (fun z => F (q.1, z)) q.2 (0, 1) =
      fderiv ℝ F q (0, (0, 1)) := fun q => by
    have h1 := (hF.differentiable (by simp) q).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    rw [show fderiv ℝ (fun z => F (q.1, z)) q.2 = _ from h1.fderiv]
    rfl
  set φ := fun u => fderiv ℝ F (u, T (s, u, (c, a))) (0, (0, 1))
  have hφ : Continuous φ :=
    ((hF.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have hne : ∀ u ∈ uIcc s r, φ u ≠ 0 := fun u hu h0 => by
    have hu' := uIcc_subset_Icc hs hr hu
    exact (hreg u hu').edge _ (by rw [hT.edge s u (c, a) hc]; exact hc)
      (hT.mem s hs u hu' _ hc.le ha).2 ((hd (u, _)).trans h0)
  have hs' : φ s = fderiv ℝ (fun z => F (s, z)) (c, a) (0, 1) := by
    simp only [φ, hT.refl]
    exact (hd (s, _)).symm
  rw [← hs', hd (r, _)]
  constructor <;> intro h <;> by_contra hcon
  · obtain ⟨u, hu, h0⟩ := intermediate_value_uIcc (a := s) (b := r) hφ.continuousOn
      (show (0 : ℝ) ∈ uIcc (φ s) (φ r) from mem_uIcc.2 (Or.inr ⟨not_lt.1 hcon, h.le⟩))
    exact hne u hu h0
  · obtain ⟨u, hu, h0⟩ := intermediate_value_uIcc (a := s) (b := r) hφ.continuousOn
      (show (0 : ℝ) ∈ uIcc (φ s) (φ r) from mem_uIcc.2 (Or.inl ⟨not_lt.1 hcon, h.le⟩))
    exact hne u hu h0

/-- **The square swept by a piece of an arc.** In a set containing the levels of the family, a path
in a piece of the arc is homotopic to a path in the carried arc between the tracks of the ends. -/
theorem exists_sweep {X : Set (ℝ × ℝ)}
    (hX : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |z.1| ≤ 1 → F (u, z) = 0 → z ∈ X)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {W W' : ℝ → ℝ × ℝ}
    (hW : IsBandArc (fun z => F (s, z)) 0 W) (hW' : IsBandArc (fun z => F (r, z)) 0 W')
    (hmem : ∀ y ∈ Icc (-1 : ℝ) 1, T (s, r, W y) ∈ W' '' Icc (-1) 1) {y₀ y₁ : ℝ}
    (hy₀ : y₀ ∈ Icc (-1 : ℝ) 1) (hy₁ : y₁ ∈ Icc (-1 : ℝ) 1) {x y x' y' : X}
    (hx : (x : ℝ × ℝ) = W y₀) (hy : (y : ℝ × ℝ) = W y₁)
    (hx' : (x' : ℝ × ℝ) = T (s, r, W y₀)) (hy' : (y' : ℝ × ℝ) = T (s, r, W y₁)) :
    ∃ (A : Path x x') (B : Path y y'),
      (∀ a, ∃ u ∈ Icc (0 : ℝ) 1, (A a : ℝ × ℝ) = T (s, u, W y₀)) ∧
      (∀ a, ∃ u ∈ Icc (0 : ℝ) 1, (B a : ℝ × ℝ) = T (s, u, W y₁)) ∧
      ∀ (p : Path x y) (q : Path x' y'), (∀ a, (p a : ℝ × ℝ) ∈ W '' Icc (-1) 1) →
        (∀ a, (q a : ℝ × ℝ) ∈ W' '' Icc (-1) 1) → p.Homotopic (A.trans (q.trans B.symm)) := by
  have hu : ∀ a : I, s + (r - s) * a ∈ Icc (0 : ℝ) 1 := fun a =>
    (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hs hr a.2 |> fun h => by
      simpa [mul_comm] using h
  have hv : ∀ b : I, y₀ + (y₁ - y₀) * b ∈ Icc (-1 : ℝ) 1 := fun b =>
    (convex_Icc (-1 : ℝ) 1).add_smul_sub_mem hy₀ hy₁ b.2 |> fun h => by
      simpa [mul_comm] using h
  have hH : ∀ q : I × I, T (s, s + (r - s) * q.1, W (y₀ + (y₁ - y₀) * q.2)) ∈ X := fun q =>
    let h := hT.mem s hs _ (hu q.1) _ (hW.abs_fst_le (hv q.2)) (hW.level _ (hv q.2))
    hX _ (hu q.1) _ h.1 h.2
  let H : C(I × I, X) := ⟨fun q => ⟨_, hH q⟩, (T.continuous.comp (continuous_const.prodMk
    ((by fun_prop : Continuous fun q : I × I => s + (r - s) * (q.1 : ℝ)).prodMk
      (hW.smooth.continuous.comp (by fun_prop))))).subtype_mk _⟩
  have h00 : H (0, 0) = x := Subtype.ext (by simp [H, hx, hT.refl])
  have h01 : H (0, 1) = y := Subtype.ext (by simp [H, hy, hT.refl])
  have h10 : H (1, 0) = x' := Subtype.ext (by simp [H, hx'])
  have h11 : H (1, 1) = y' := Subtype.ext (by simp [H, hy'])
  let A : Path x x' := ⟨⟨fun a => H (a, 0), by fun_prop⟩, h00, h10⟩
  let B : Path y y' := ⟨⟨fun a => H (a, 1), by fun_prop⟩, h01, h11⟩
  refine ⟨A, B, fun a => ⟨_, hu a, by simp [A, H]⟩, fun a => ⟨_, hu a, by simp [B, H]⟩,
    fun p q hp hq => ?_⟩
  let P : Path x y := ⟨⟨fun b => H (0, b), by fun_prop⟩, h00, h01⟩
  let Q : Path x' y' := ⟨⟨fun b => H (1, b), by fun_prop⟩, h10, h11⟩
  have key := homotopic_of_square H P Q A B (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  have hP : ∀ b, (P b : ℝ × ℝ) ∈ W '' Icc (-1) 1 := fun b => ⟨_, hv b, by simp [P, H, hT.refl]⟩
  have hQ : ∀ b, (Q b : ℝ × ℝ) ∈ W' '' Icc (-1) 1 := fun b => by
    simpa [Q, H] using hmem _ (hv b)
  have hWX : W '' Icc (-1) 1 ⊆ X := by
    rintro _ ⟨a, ha, rfl⟩
    exact hX s hs _ (hW.abs_fst_le ha) (hW.level a ha)
  have hW'X : W' '' Icc (-1) 1 ⊆ X := by
    rintro _ ⟨a, ha, rfl⟩
    exact hX r hr _ (hW'.abs_fst_le ha) (hW'.level a ha)
  exact ((homotopic_of_isSimplyConnected (isSimplyConnected_arc hW) hWX p P hp hP).trans key).trans
    ((Path.Homotopic.refl A).hcomp
      ((homotopic_of_isSimplyConnected (isSimplyConnected_arc hW') hW'X Q q hQ hq).hcomp
        (Path.Homotopic.refl B.symm)))

end Thin.IsLevelFlow

end Manifold3.SeifertIsotopy

end
