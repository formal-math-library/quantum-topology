import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Topology.LiftedWalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle

/-!
# Necklaces of circles on surfaces

A necklace is a cyclic chain of circles on a surface, cut out alternately by two functions, in
which each circle meets its two neighbours once and the two functions together cut the surface
into four open discs, the quarters. The standard surface of genus `g` has one with `2g + 2`
circles.

## Main definitions

* `Canon.IsDiscModel`: a parametrisation of an open set by the open disc, up to the boundary.
* `Canon.Necklace`: a necklace with bands about its circles.
* `Canon.Necklace.family`: the two-sided family of its circles over a covering.

## Main results

* `Canon.Necklace.mem_band_iff`: a circle meets a band in the middle or in a fibre at a vertex.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- `Φ` maps the closed disc injectively onto `K` and the open disc diffeomorphically onto `U`,
continuously up to the boundary. -/
structure IsDiscModel (Φ : ℂ → F) (U K : Set F) : Prop where
  continuousOn : ContinuousOn Φ (Metric.closedBall 0 1)
  injOn : InjOn Φ (Metric.closedBall 0 1)
  image_ball : Φ '' Metric.ball 0 1 = U
  image_closedBall : Φ '' Metric.closedBall 0 1 = K
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ Φ (Metric.ball 0 1)
  bijective_mfderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z)

variable (F) in
/-- A cyclic chain of circles, each the middle of a band, cut out by two functions whose signs in
the bands are those of the two coordinates: the height, and the sine of the turn along the
circle, which changes at the two vertices. The two functions cut the surface into four discs. -/
structure Necklace (n : ℕ) where
  /-- There are at least four circles. -/
  four_le : 4 ≤ n
  /-- The function which cuts out a circle. -/
  plane : ZMod n → Bool
  /-- Neighbours are cut out by different functions. -/
  plane_add_one : ∀ i, plane (i + 1) = !plane i
  /-- The bands about the circles. -/
  band : ZMod n → ℝ × ℝ → F
  /-- They are bands. -/
  isAnnularBand : ∀ i, IsAnnularBand (𝓡 2) (band i)
  /-- A circle meets the next one half a turn after the previous one. -/
  band_half : ∀ i, band i (1 / 2, 0) = band (i + 1) (0, 0)
  /-- Two circles of one function are disjoint. -/
  disjoint_of_plane_eq : ∀ i j, i ≠ j → plane i = plane j →
    Disjoint (range fun s => band i (s, 0)) (range fun s => band j (s, 0))
  /-- Circles which are no neighbours are disjoint. -/
  disjoint_of_ne : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
    Disjoint (range fun s => band i (s, 0)) (range fun s => band j (s, 0))
  /-- The two functions. -/
  height : Bool → C(F, ℝ)
  /-- Their zero sets are the circles. -/
  height_eq_zero_iff : ∀ b x, height b x = 0 ↔ ∃ i, plane i = b ∧ ∃ s, band i (s, 0) = x
  /-- The function of a circle has in its band the sign of the height. -/
  sign_height : ∀ i s t,
    SignType.sign (height (plane i) (band i (s, t))) = SignType.sign t
  /-- The other function has in the band the sign of the sine of the turn. -/
  sign_height_not : ∀ i s t,
    SignType.sign (height (!plane i) (band i (s, t))) = SignType.sign (Real.sin (2 * π * s))
  /-- The parametrisations of the quarters. -/
  model : Bool × Bool → ℂ → F
  /-- They are disc models. -/
  isDiscModel : ∀ q : Bool × Bool, IsDiscModel (model q)
    {x | 0 < (bif q.1 then 1 else -1) * height false x ∧
      0 < (bif q.2 then 1 else -1) * height true x}
    {x | 0 ≤ (bif q.1 then 1 else -1) * height false x ∧
      0 ≤ (bif q.2 then 1 else -1) * height true x}

namespace Necklace

variable {n : ℕ} (N : Necklace F n)

/-- A circle of the necklace. -/
def core (i : ZMod n) : Set F := range fun s => N.band i (s, 0)

/-- The meeting point of a circle with the next one. -/
def vertex (i : ZMod n) : F := N.band i (1 / 2, 0)

/-- The graph of the necklace: all its circles. -/
def graph : Set F := ⋃ i, N.core i

/-- An open quarter. -/
def quarter (q : Bool × Bool) : Set F :=
  {x | 0 < (bif q.1 then 1 else -1) * N.height false x ∧
    0 < (bif q.2 then 1 else -1) * N.height true x}

/-- A closed quarter. -/
def closedQuarter (q : Bool × Bool) : Set F :=
  {x | 0 ≤ (bif q.1 then 1 else -1) * N.height false x ∧
    0 ≤ (bif q.2 then 1 else -1) * N.height true x}

/-- A circle meets the previous one at its point without turn. -/
theorem band_zero (i : ZMod n) : N.band i (0, 0) = N.vertex (i - 1) := by
  rw [vertex, N.band_half, sub_add_cancel]

/-- The function of the previous circle is the other one. -/
theorem plane_sub_one (i : ZMod n) : N.plane (i - 1) = !N.plane i := by
  have h := N.plane_add_one (i - 1)
  rw [sub_add_cancel] at h
  rw [h, Bool.not_not]

/-- A point of a circle is a zero of its function. -/
theorem height_eq_zero {i : ZMod n} {x : F} (hx : x ∈ N.core i) : N.height (N.plane i) x = 0 :=
  (N.height_eq_zero_iff _ x).2 ⟨i, rfl, hx⟩

/-- The graph is where one of the functions vanishes. -/
theorem mem_graph_iff {x : F} : x ∈ N.graph ↔ ∃ b, N.height b x = 0 := by
  simp only [graph, mem_iUnion, N.height_eq_zero_iff, core, mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨_, i, rfl, h⟩, fun ⟨_, i, _, h⟩ => ⟨i, h⟩⟩

/-- Circles are compact. -/
theorem isCompact_core (i : ZMod n) : IsCompact (N.core i) := by
  have he : N.core i = (fun s => N.band i (s, 0)) '' Icc (0 : ℝ) 1 := by
    refine subset_antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    show N.band i (Int.fract s, 0) = _
    rw [← (N.isAnnularBand i).apply_add_int (Int.fract s) 0 ⌊s⌋, Int.fract_add_floor]
  rw [he]
  exact isCompact_Icc.image ((N.isAnnularBand i).contMDiff.continuous.comp (by fun_prop))

/-- The sine of a turn vanishes at whole and half turns only. -/
theorem sin_two_pi_mul_eq_zero_iff {s : ℝ} :
    Real.sin (2 * π * s) = 0 ↔ ∃ m : ℤ, s = m ∨ s = 1 / 2 + m := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := k.even_or_odd
    · exact ⟨m, .inl (by push_cast at hk; nlinarith [Real.pi_pos])⟩
    · exact ⟨m, .inr (by push_cast at hk; nlinarith [Real.pi_pos])⟩
  · rintro ⟨m, rfl | rfl⟩
    · exact ⟨2 * m, by push_cast; ring⟩
    · exact ⟨2 * m + 1, by push_cast; ring⟩

variable [T2Space F]

/-- A fibre of a band at a vertex lies in the circle through that vertex. -/
theorem fibre_mem_core (i j : ZMod n) {s : ℝ} (hj : N.plane j = !N.plane i)
    (hs : Real.sin (2 * π * s) = 0) (hv : N.band i (s, 0) ∈ N.core j) (t : ℝ) :
    N.band i (s, t) ∈ N.core j := by
  let L : Set F := range fun t => N.band i (s, t)
  have hL : IsPreconnected L :=
    isPreconnected_range ((N.isAnnularBand i).contMDiff.continuous.comp (by fun_prop))
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  let B : Set F := ⋃ k ∈ {k | N.plane k = !N.plane i ∧ k ≠ j}, N.core k
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun k _ => (N.isCompact_core k).isClosed
  have hsub : L ⊆ N.core j ∪ B := by
    rintro _ ⟨t, rfl⟩
    have h0 : N.height (!N.plane i) (N.band i (s, t)) = 0 :=
      sign_eq_zero_iff.1 (by rw [N.sign_height_not, hs, sign_zero])
    obtain ⟨k, hk, hx⟩ := (N.height_eq_zero_iff _ _).1 h0
    rcases eq_or_ne k j with rfl | hkj
    · exact .inl hx
    · exact .inr (mem_biUnion (show k ∈ {k | N.plane k = !N.plane i ∧ k ≠ j} from ⟨hk, hkj⟩) hx)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hL _ _ (N.isCompact_core j).isClosed hB hsub
    (by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx.2.2
      exact disjoint_left.1 (N.disjoint_of_plane_eq k j hk.2 (hk.1.trans hj.symm)) hxk hx.2.1)
    with h | h
  · exact h ⟨t, rfl⟩
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h ⟨0, rfl⟩)
    exact absurd hv (disjoint_left.1 (N.disjoint_of_plane_eq k j hk.2 (hk.1.trans hj.symm)) hxk)

/-- A point of a band is on a circle just if it is in the middle and the circle is that of the
band, or it is in the fibre at a vertex and the circle is the neighbour there. -/
theorem mem_band_iff {i j : ZMod n} {s t : ℝ} :
    N.band i (s, t) ∈ N.core j ↔ t = 0 ∧ j = i ∨
      (∃ m : ℤ, s = m) ∧ j = i - 1 ∨ (∃ m : ℤ, s = 1 / 2 + m) ∧ j = i + 1 := by
  have hb := N.isAnnularBand i
  have hfib : ∀ {s₀ : ℝ}, Real.sin (2 * π * s₀) = 0 → ∀ {k}, N.plane k = !N.plane i →
      N.band i (s₀, 0) ∈ N.core k → N.band i (s₀, t) ∈ N.core k :=
    fun hs k hk hv => N.fibre_mem_core i k hk hs hv t
  have h0 : N.band i ((0 : ℝ), t) ∈ N.core (i - 1) :=
    hfib (by simp) (N.plane_sub_one i) ⟨1 / 2, (N.band_zero i).symm⟩
  have h1 : N.band i (1 / 2, t) ∈ N.core (i + 1) :=
    hfib (by rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi]) (N.plane_add_one i)
      ⟨0, (N.band_half i).symm⟩
  constructor
  · intro h
    by_cases hp : N.plane j = N.plane i
    · have ht : t = 0 := by
        have := N.sign_height i s t
        rw [← hp, N.height_eq_zero h, sign_zero] at this
        exact sign_eq_zero_iff.1 this.symm
      refine .inl ⟨ht, by_contra fun hne => ?_⟩
      exact disjoint_left.1 (N.disjoint_of_plane_eq j i hne hp) h ⟨s, by rw [ht]⟩
    · have hp' : N.plane j = !N.plane i := Bool.eq_not.2 hp
      have hs : Real.sin (2 * π * s) = 0 := by
        have := N.sign_height_not i s t
        rw [← hp', N.height_eq_zero h, sign_zero] at this
        exact sign_eq_zero_iff.1 this.symm
      obtain ⟨m, rfl | rfl⟩ := sin_two_pi_mul_eq_zero_iff.1 hs
      · refine .inr (.inl ⟨⟨m, rfl⟩, by_contra fun hne => ?_⟩)
        rw [show ((m : ℝ), t) = ((0 : ℝ) + m, t) by simp, hb.apply_add_int] at h
        exact disjoint_left.1
          (N.disjoint_of_plane_eq j (i - 1) hne (hp'.trans (N.plane_sub_one i).symm)) h h0
      · refine .inr (.inr ⟨⟨m, rfl⟩, by_contra fun hne => ?_⟩)
        rw [hb.apply_add_int] at h
        exact disjoint_left.1
          (N.disjoint_of_plane_eq j (i + 1) hne (hp'.trans (N.plane_add_one i).symm)) h h1
  · rintro (⟨rfl, rfl⟩ | ⟨⟨m, rfl⟩, rfl⟩ | ⟨⟨m, rfl⟩, rfl⟩)
    · exact ⟨s, rfl⟩
    · rwa [show ((m : ℝ), t) = ((0 : ℝ) + m, t) by simp, hb.apply_add_int]
    · rwa [hb.apply_add_int]

/-- The circle as the circle of turns. -/
def turn (i : ZMod n) : AddCircle (1 : ℝ) → F :=
  (show Periodic (fun s => N.band i (s, 0)) 1 from fun s => (N.isAnnularBand i).periodic s 0).lift

/-- A circle is the circle of turns. -/
theorem exists_homeomorph_core (i : ZMod n) :
    ∃ e : AddCircle (1 : ℝ) ≃ₜ N.core i, ∀ s : ℝ, (e s : F) = N.band i (s, 0) := by
  have hb := N.isAnnularBand i
  let f : AddCircle (1 : ℝ) → N.core i := codRestrict (N.turn i) _ fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H s => exact ⟨s, rfl⟩
  have hfc : Continuous f := by
    refine continuous_quot_lift _ ?_ |>.codRestrict _
    exact hb.contMDiff.continuous.comp (by fun_prop)
  have hfinj : Injective f := by
    intro a b h
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H u =>
        obtain ⟨-, m, hm⟩ := hb.injective_mod (s, 0) (u, 0) (congrArg Subtype.val h)
        simp only at hm
        rw [hm, QuotientAddGroup.mk_add_of_mem]
        exact ⟨m, by simp⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact ⟨(hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorphOfSurjective (f := f)
    fun ⟨_, s, rfl⟩ => ⟨(s : AddCircle (1 : ℝ)), rfl⟩, fun _ => rfl⟩

/-- The band as a product neighbourhood of its circle is an open embedding. -/
theorem exists_collar (i : ZMod n) :
    ∃ c : N.core i × Ioo (-1 : ℝ) 1 → F, IsOpenEmbedding c ∧
      ∀ (x : N.core i) (t : Ioo (-1 : ℝ) 1),
        ∃ s, N.band i (s, 0) = x ∧ c (x, t) = N.band i (s, t) := by
  have hb := N.isAnnularBand i
  let π' : ℝ × Ioo (-1 : ℝ) 1 → N.core i × Ioo (-1 : ℝ) 1 :=
    fun z => (⟨N.band i (z.1, 0), z.1, rfl⟩, z.2)
  have hπ : Function.Surjective π' := fun ⟨⟨_, s, rfl⟩, t⟩ => ⟨(s, t), rfl⟩
  obtain ⟨e, he⟩ := N.exists_homeomorph_core i
  have hopen : IsOpenQuotientMap π' := by
    have h1 : IsOpenQuotientMap fun s : ℝ => e (s : AddCircle (1 : ℝ)) :=
      e.isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk
    rw [show π' = Prod.map (fun s : ℝ => e s) id from
      funext fun z => Prod.ext (Subtype.ext (he z.1).symm) rfl]
    exact h1.prodMap (IsOpenQuotientMap.id (X := Ioo (-1 : ℝ) 1))
  let c : N.core i × Ioo (-1 : ℝ) 1 → F := fun z => N.band i (((hπ z).choose).1, z.2)
  have hc : ∀ z, c (π' z) = N.band i (z.1, z.2) := by
    intro z
    have h := (hπ (π' z)).choose_spec
    obtain ⟨-, m, hm⟩ := hb.injective_mod _ _ (congrArg (fun w => (w.1 : F)) h).symm
    show N.band i (((hπ (π' z)).choose).1, (z.2 : ℝ)) = _
    simp only at hm
    rw [hm, hb.apply_add_int]
  refine ⟨c, .of_continuous_injective_isOpenMap ?_ ?_ ?_, fun x t => ?_⟩
  · rw [hopen.isQuotientMap.continuous_iff, show c ∘ π' = _ from funext hc]
    exact hb.contMDiff.continuous.comp (by fun_prop)
  · intro z w h
    obtain ⟨z, rfl⟩ := hπ z
    obtain ⟨w, rfl⟩ := hπ w
    rw [hc, hc] at h
    obtain ⟨ht, m, hm⟩ := hb.injective_mod _ _ h
    simp only at ht hm
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
    show N.band i (z.1, 0) = N.band i (w.1, 0)
    rw [hm, hb.apply_add_int]
  · intro W hW
    rw [← image_preimage_eq W hπ, image_image, funext hc]
    exact hb.isLocalDiffeomorph.isOpenMap.comp
      (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val) _ (hW.preimage hopen.continuous)
  · obtain ⟨⟨s, t'⟩, h⟩ := hπ (x, t)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨s, rfl, hc (s, t')⟩

/-- The two-sided family of the circles over a covering. -/
def family {E : Type*} [TopologicalSpace E] {p : E → F} (hp : IsCoveringMap p) :
    TwoSidedFamily (ZMod n) F E where
  set := N.core
  isCompact := N.isCompact_core
  collar i := (N.exists_collar i).choose
  isOpenEmbedding i := (N.exists_collar i).choose_spec.1
  collar_zero i x := by
    obtain ⟨s, hs, h⟩ := (N.exists_collar i).choose_spec.2 x ⟨0, by simp⟩
    exact h.trans hs
  not_three {i j k} hij hjk hik h₁ h₂ h₃ := by
    have key : ∀ {a b : ZMod n}, a ≠ b → (N.core a ∩ N.core b).Nonempty →
        N.plane b = !N.plane a := by
      rintro a b hab ⟨x, hxa, hxb⟩
      refine Bool.eq_not.2 fun e => ?_
      exact disjoint_left.1 (N.disjoint_of_plane_eq b a hab.symm e) hxb hxa
    have e₁ := key hij h₁
    have e₂ := key hjk h₂
    have e₃ := key hik h₃
    rw [e₂, e₁, Bool.not_not] at e₃
    exact Bool.eq_not.1 e₃ rfl
  proj := p
  isCoveringMap := hp

end Necklace

end Canon

end
