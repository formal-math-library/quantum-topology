/-
Simple paths of every twist between two half collars in a face.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EmbeddedPath
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedPath
import Canon.Lemmas.Topology.ArcInPath
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Twists along a collar

A face with half collars at two closed arcs of its boundary stays connected when thin collars are
taken out. So for every integer `m` there is a simple path in the face between the two corners that
winds `m` times in the first collar: a spiral, an arc outside the collars, and a radius. It is
homotopic in the face to the path with the radius and `m` turns for the spiral. Hence every
homotopy class that differs from one path by turns about the arc has a simple representative.

## Main definitions

* `Manifold3.SeifertIsotopy.IsHalfCollar`
* `Manifold3.SeifertIsotopy.IsHalfCollar.radius`, `Manifold3.SeifertIsotopy.IsHalfCollar.turns`

## Main results

* `Manifold3.SeifertIsotopy.IsHalfCollar.exists_twistPath`
* `Manifold3.SeifertIsotopy.closedArc_disjoint`
-/

open Set Function Topology Filter Port Surface
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- A half collar in `F` of a closed curve outside `F`, of period one on the line. -/
structure IsHalfCollar (Q : C(ℝ × I, X)) (F : Set X) : Prop where
  periodic : ∀ x s, Q (x + 1, s) = Q (x, s)
  injective : ∀ p p', Q p = Q p' → p.2 = p'.2 ∧ ∃ m : ℤ, p'.1 = p.1 + m
  mem : ∀ x (s : I), 0 < s → Q (x, s) ∈ F
  notMem : ∀ x, Q (x, 0) ∉ F
  isOpen : IsOpen (Q '' (univ ×ˢ Ioo 0 1))

namespace IsHalfCollar

variable {Q Q' : C(ℝ × I, X)} {F : Set X} (hQ : IsHalfCollar Q F)
include hQ

theorem periodic_int (x : ℝ) (m : ℤ) (s : I) : Q (x + m, s) = Q (x, s) := by
  have h : Periodic (fun x => Q (x, s)) 1 := fun x => hQ.periodic x s
  simpa using h.int_mul m x

theorem snd_eq {x x' : ℝ} {s s' : I} (h : Q (x, s) = Q (x', s')) : s = s' :=
  (hQ.injective _ _ h).1

/-- A part of the collar is the image of a compact box. -/
theorem image_univ_prod (A : Set I) : Q '' (univ ×ˢ A) = Q '' (Icc 0 1 ×ˢ A) := by
  refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
  rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
  refine ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hs⟩, ?_⟩
  rw [← hQ.periodic_int (Int.fract x) ⌊x⌋ s, Int.fract_add_floor]

theorem isCompact_image (A : Set I) (hA : IsClosed A) : IsCompact (Q '' (univ ×ˢ A)) := by
  rw [hQ.image_univ_prod]
  exact (isCompact_Icc.prod hA.isCompact).image Q.continuous

theorem isClosed_image [T2Space X] (A : Set I) (hA : IsClosed A) :
    IsClosed (Q '' (univ ×ˢ A)) :=
  (hQ.isCompact_image A hA).isClosed

theorem isOpen_image_Ioo [T2Space X] (b : I) : IsOpen (Q '' (univ ×ˢ Ioo 0 b)) := by
  have h : Q '' (univ ×ˢ Ioo 0 b) = Q '' (univ ×ˢ Ioo 0 1) \ Q '' (univ ×ˢ Ici b) := by
    ext z
    constructor
    · rintro ⟨⟨x, s⟩, ⟨-, h0, h1⟩, rfl⟩
      refine ⟨⟨_, ⟨mem_univ _, h0, h1.trans_le b.2.2⟩, rfl⟩, ?_⟩
      rintro ⟨⟨x', s'⟩, ⟨-, hs'⟩, he⟩
      exact absurd (hQ.snd_eq he ▸ hs') (not_le.2 h1)
    · rintro ⟨⟨⟨x, s⟩, ⟨-, h0, -⟩, rfl⟩, hn⟩
      exact ⟨_, ⟨mem_univ _, h0, not_le.1 fun hbs => hn ⟨_, ⟨mem_univ _, hbs⟩, rfl⟩⟩, rfl⟩
  rw [h]
  exact hQ.isOpen.sdiff (hQ.isClosed_image _ isClosed_Ici)

/-- **A thin collar does not cut a connected set.** -/
theorem isPreconnected_diff [T2Space X] {G : Set X} (hG : IsOpen G) (hGc : IsPreconnected G)
    (hGF : G ⊆ F) {a b : I} (hab : a < b) (hbG : ∀ x, ∀ s ∈ Ioc 0 b, Q (x, s) ∈ G) :
    IsPreconnected (G \ Q '' (univ ×ˢ Icc 0 a)) := by
  set s := G \ Q '' (univ ×ˢ Icc 0 a) with hs
  set C := Q '' (univ ×ˢ Ioc a b)
  have hCs : C ⊆ s := by
    rintro _ ⟨⟨x, r⟩, ⟨-, har, hrb⟩, rfl⟩
    refine ⟨hbG x r ⟨(show (0 : I) ≤ a from a.2.1).trans_lt har, hrb⟩, ?_⟩
    rintro ⟨⟨x', r'⟩, ⟨-, -, hr'⟩, he⟩
    exact absurd (hQ.snd_eq he ▸ hr') (not_le.2 har)
  have hC : IsPreconnected C :=
    (isPreconnected_univ.prod isPreconnected_Ioc).image Q Q.continuous.continuousOn
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → s ⊆ u ∪ v → s ∩ (u ∩ v) = ∅ → C ⊆ u →
      s ⊆ u := by
    intro u v hu hv hsuv hd hCu
    have hO : IsOpen (s ∩ u ∪ Q '' (univ ×ˢ Ioo 0 b)) :=
      ((hG.sdiff (hQ.isClosed_image _ isClosed_Icc)).inter hu).union (hQ.isOpen_image_Ioo b)
    have hO' : IsOpen (s ∩ v) := (hG.sdiff (hQ.isClosed_image _ isClosed_Icc)).inter hv
    have hin : ∀ z ∈ s, z ∈ Q '' (univ ×ˢ Ioo 0 b) → z ∈ u := by
      rintro _ hz ⟨⟨x, r⟩, ⟨-, h0, hrb⟩, rfl⟩
      exact hCu ⟨_, ⟨mem_univ _, not_le.1 fun hra => hz.2 ⟨_, ⟨mem_univ _, h0.le, hra⟩, rfl⟩,
        hrb.le⟩, rfl⟩
    have hdisj : Disjoint (s ∩ u ∪ Q '' (univ ×ˢ Ioo 0 b)) (s ∩ v) := by
      refine disjoint_left.2 fun z hz hz' => ?_
      have hzu : z ∈ u := hz.elim (fun h => h.2) (hin z hz'.1)
      exact (Set.eq_empty_iff_forall_notMem.1 hd) z ⟨hz'.1, hzu, hz'.2⟩
    have hcov : G ⊆ (s ∩ u ∪ Q '' (univ ×ˢ Ioo 0 b)) ∪ s ∩ v := by
      intro z hz
      by_cases hK : z ∈ Q '' (univ ×ˢ Icc 0 a)
      · obtain ⟨⟨x, r⟩, ⟨-, -, hra⟩, rfl⟩ := hK
        refine Or.inl (Or.inr ⟨_, ⟨mem_univ _, ?_, hra.trans_lt hab⟩, rfl⟩)
        exact unitInterval.pos_iff_ne_zero.2 fun h => hQ.notMem x (hGF (h ▸ hz))
      · rcases hsuv ⟨hz, hK⟩ with h | h
        exacts [Or.inl (Or.inl ⟨⟨hz, hK⟩, h⟩), Or.inr ⟨⟨hz, hK⟩, h⟩]
    have hb : Q (0, b) ∈ C := ⟨_, ⟨mem_univ _, hab, le_rfl⟩, rfl⟩
    intro z hz
    have := hGc.subset_left_of_subset_union hO hO' hdisj hcov
      ⟨Q (0, b), (hCs hb).1, Or.inl ⟨hCs hb, hCu hb⟩⟩ hz.1
    exact this.elim (fun h => h.2) (hin z hz)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hC u v hu hv (hCs.trans hsuv)
      (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hCs)) with h | h
  · exact Or.inl (key u v hu hv hsuv hd h)
  · exact Or.inr (key v u hv hu ((union_comm u v) ▸ hsuv) (inter_comm u v ▸ hd) h)

omit hQ in
/-- The radius at the time zero up to the height `a`. -/
def radius (Q : C(ℝ × I, X)) (a : I) : Path (Q (0, 0)) (Q (0, a)) where
  toFun u := Q (0, a * u)
  continuous_toFun := Q.continuous.comp (continuous_const.prodMk
    (((continuous_const (y := (a : ℝ))).mul continuous_subtype_val).subtype_mk _))
  source' := by simp
  target' := by simp

omit hQ in
theorem radius_apply (Q : C(ℝ × I, X)) (a u : I) : radius Q a u = Q (0, a * u) := rfl

/-- The loop of `m` turns at the height `a`. -/
def turns (a : I) (m : ℤ) : Path (Q (0, a)) (Q (0, a)) where
  toFun u := Q ((m : ℝ) * u, a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    show Q ((m : ℝ) * ((1 : I) : ℝ), a) = Q (0, a)
    rw [Icc.coe_one, mul_one, ← zero_add (m : ℝ), hQ.periodic_int]

/-- The spiral of `m` turns from the curve to the height `a`. -/
def spiral (a : I) (m : ℤ) : Path (Q (0, 0)) (Q (0, a)) where
  toFun u := Q ((m : ℝ) * u, a * u)
  continuous_toFun := Q.continuous.comp ((continuous_const.mul continuous_subtype_val).prodMk
    (((continuous_const (y := (a : ℝ))).mul continuous_subtype_val).subtype_mk _))
  source' := by simp
  target' := by
    show Q ((m : ℝ) * ((1 : I) : ℝ), a * 1) = Q (0, a)
    rw [Icc.coe_one, mul_one, mul_one, ← zero_add (m : ℝ), hQ.periodic_int]

theorem spiral_apply (a : I) (m : ℤ) (u : I) : hQ.spiral a m u = Q ((m : ℝ) * u, a * u) := rfl

theorem injective_spiral {a : I} (ha : 0 < a) (m : ℤ) : Injective (hQ.spiral a m) := fun _ _ he =>
  Subtype.ext (mul_left_cancel₀ (show (a : ℝ) ≠ 0 from (show (0 : ℝ) < a from ha).ne')
    (congrArg Subtype.val (hQ.snd_eq he)))

omit hQ in
theorem injective_radius (hQ : IsHalfCollar Q F) {a : I} (ha : 0 < a) : Injective (radius Q a) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀
    (show (a : ℝ) ≠ 0 from (show (0 : ℝ) < a from ha).ne')
    (congrArg Subtype.val (hQ.snd_eq he)))

/-- The spiral is homotopic in `F` to the radius followed by the turns. -/
theorem isHomotopicOff_spiral {a : I} (ha : 0 < a) (m : ℤ) :
    IsHomotopicOff Fᶜ (hQ.spiral a m) ((radius Q a).trans (hQ.turns a m)) := by
  let g₁ : I → ℝ := fun u => (m : ℝ) * max (2 * (u : ℝ) - 1) 0
  let g₂ : I → ℝ := fun u => (a : ℝ) * min (2 * (u : ℝ)) 1
  have hg₂ : ∀ u, g₂ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg a.2.1 (le_min (by linarith [u.2.1]) zero_le_one),
      mul_le_one₀ a.2.2 (le_min (by linarith [u.2.1]) zero_le_one) (min_le_right _ _)⟩
  let f : C(I × I, ℝ × I) :=
    ⟨fun z => ((1 - (z.1 : ℝ)) * (m * z.2) + z.1 * g₁ z.2,
      ⟨(1 - (z.1 : ℝ)) * (a * z.2) + z.1 * g₂ z.2, (convex_Icc (0 : ℝ) 1)
        (unitInterval.mul_mem a.2 z.2.2) (hg₂ z.2) (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩),
      by fun_prop⟩
  have h0 : ∀ u, f (0, u) = ((m : ℝ) * u, a * u) := fun u =>
    Prod.ext (by simp [f]) (Subtype.ext (by simp [f]))
  have h1 : ∀ u, Q (f (1, u)) = ((radius Q a).trans (hQ.turns a m)) u := fun u => by
    rw [Path.trans_apply]
    split_ifs with hu
    · show Q (f (1, u)) = Q (0, a * _)
      refine congrArg Q (Prod.ext ?_ (Subtype.ext ?_))
      · simp [f, g₁, max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith)]
      · simp [f, g₂, min_eq_left (show 2 * (u : ℝ) ≤ 1 by linarith)]
    · show Q (f (1, u)) = Q (_, a)
      refine congrArg Q (Prod.ext ?_ (Subtype.ext ?_))
      · simp [f, g₁, max_eq_left (show 0 ≤ 2 * (u : ℝ) - 1 by linarith)]
      · simp [f, g₂, min_eq_right (show 1 ≤ 2 * (u : ℝ) by linarith)]
  refine ⟨{ toFun := fun z => Q (f z)
            continuous_toFun := Q.continuous.comp f.continuous
            map_zero_left := fun u => by rw [h0]; rfl
            map_one_left := h1
            prop' := fun r u hu => ?_ }, fun r u hu0 hu1 hn => hn ?_⟩
  · show Q (f (r, u)) = Q ((m : ℝ) * u, a * u)
    refine congrArg Q (Prod.ext ?_ (Subtype.ext ?_))
    · rcases hu with rfl | rfl
      · simp [f, g₁]
      · norm_num [f, g₁]
        ring
    · rcases hu with rfl | rfl
      · simp [f, g₂]
      · norm_num [f, g₂]
        ring
  · have hu0' : (0 : ℝ) < u := hu0
    have ha' : (0 : ℝ) < a := ha
    show Q (f (r, u)) ∈ F
    refine hQ.mem _ _ (show (0 : ℝ) < (1 - (r : ℝ)) * (a * u) + r * g₂ u from ?_)
    have hg : 0 < g₂ u := mul_pos ha' (lt_min (by linarith) one_pos)
    rcases r.2.1.eq_or_lt with h | h
    · rw [← h]
      simpa using mul_pos ha' hu0'
    · nlinarith [r.2.2, mul_pos h hg, mul_pos ha' hu0']

end IsHalfCollar

/-- A path off `P` except at its last point continues homotopies off `P`. -/
theorem IsHomotopicOff.trans_right {P : Set X} {x y z : X} {p p' : Path x y}
    (h : IsHomotopicOff P p p') (q : Path y z) (hq : ∀ u : I, u < 1 → q u ∉ P) :
    IsHomotopicOff P (p.trans q) (p'.trans q) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.hcomp (Path.Homotopy.refl q), fun s u h0 h1 => ?_⟩
  have h0' : (0 : ℝ) < u := h0
  have h1' : (u : ℝ) < 1 := h1
  rw [Path.Homotopy.hcomp_apply]
  split_ifs with hu
  · rcases hu.eq_or_lt with he | hlt
    · have hy : y ∉ P := q.source ▸ hq 0 zero_lt_one
      rwa [Path.Homotopy.eval, show (⟨2 * (u : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        show 2 * (u : ℝ) = 1
        linarith), Path.target]
    · exact hH _ _ (show (0 : ℝ) < 2 * u by linarith) (show 2 * (u : ℝ) < 1 by linarith)
  · exact hq _ (show 2 * (u : ℝ) - 1 < 1 by linarith)

namespace IsHalfCollar

variable {Q Q' : C(ℝ × I, X)} {F : Set X} (hQ : IsHalfCollar Q F) (hQ' : IsHalfCollar Q' F)
include hQ hQ'

/-- **A simple path of each twist** between two closed curves with collars in a connected open
set. -/
theorem exists_twistPath [T2Space X] [LocallyPathConnectedSpace X] (hF : IsOpen F)
    (hFc : IsPreconnected F) (hdisj : ∀ x x', Q (x, 0) ≠ Q' (x', 0)) :
    ∃ (a a' : I) (z : Path (Q (0, a)) (Q' (0, a'))), 0 < a ∧ 0 < a' ∧ Injective z ∧
      (∀ u, z u ∈ F) ∧ ∀ m : ℤ, ∃ x : Path (Q (0, 0)) (Q' (0, 0)), Injective x ∧
        (∀ u : I, 0 < u → u < 1 → x u ∈ F) ∧
        IsHomotopicOff Fᶜ x
          (((radius Q a).trans (hQ.turns a m)).trans (z.trans (radius Q' a').symm)) := by
  -- a thin collar of the second curve, off all of the first collar
  obtain ⟨b, hb, hbQ⟩ : ∃ b : I, 0 < b ∧ ∀ x, ∀ s ≤ b, ∀ p, Q' (x, s) ≠ Q p := by
    have hK := hQ.isClosed_image univ isClosed_univ
    have hev : ∀ᶠ s in 𝓝 (0 : I), ∀ x ∈ Icc (0 : ℝ) 1, Q' (x, s) ∉ Q '' (univ ×ˢ univ) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      refine ((Q'.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
        (x := ((0 : I), x))).preimage_mem_nhds (hK.isOpen_compl.mem_nhds ?_)
      rintro ⟨⟨x', s'⟩, -, he⟩
      rcases eq_or_ne s' 0 with rfl | hs
      · exact hdisj x' x he
      · exact hQ'.notMem x (show Q' (x, 0) ∈ F from
          (show Q (x', s') = Q' (x, 0) from he) ▸ hQ.mem x' s' (unitInterval.pos_iff_ne_zero.2 hs))
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩,
      show (0 : ℝ) < min (ε / 2) 1 by positivity, fun x s hs p he => ?_⟩
    have hs' : (s : ℝ) ≤ min (ε / 2) 1 := hs
    refine hsub s ?_ (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      ⟨p, ⟨mem_univ _, mem_univ _⟩, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
        abs_of_nonneg s.2.1]
      linarith [min_le_left (ε / 2) 1]
    · rw [← hQ'.periodic_int (Int.fract x) ⌊x⌋ s, Int.fract_add_floor, he]
  set a : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set a' : I := ⟨b / 2, by linarith [b.2.1], by linarith [b.2.2]⟩
  have ha : 0 < a := show (0 : ℝ) < 1 / 2 by norm_num
  have ha1 : a < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have hb' : (0 : ℝ) < b := hb
  have ha' : 0 < a' := show (0 : ℝ) < b / 2 by linarith
  have hab : a' < b := show (b : ℝ) / 2 < b by linarith
  set K := Q '' (univ ×ˢ Icc 0 a) with hK_def
  set K' := Q' '' (univ ×ˢ Icc 0 a') with hK'_def
  set G := (F \ K) \ K'
  have hQ'K : ∀ x, ∀ s ≤ b, Q' (x, s) ∉ K := fun x s hs ⟨p, _, he⟩ => hbQ x s hs p he.symm
  have hG : IsOpen G :=
    (hF.sdiff (hQ.isClosed_image _ isClosed_Icc)).sdiff (hQ'.isClosed_image _ isClosed_Icc)
  have hGc : IsPreconnected G :=
    hQ'.isPreconnected_diff (hF.sdiff (hQ.isClosed_image _ isClosed_Icc))
      (hQ.isPreconnected_diff hF hFc Subset.rfl ha1 fun x s hs => hQ.mem x s hs.1)
      sdiff_subset hab fun x s hs => ⟨hQ'.mem x s hs.1, hQ'K x s hs.2⟩
  -- the two radii beyond the thin collars
  have hseg : ∀ s : I, a < s → Q (0, s) ∈ G := fun s hs => by
    refine ⟨⟨hQ.mem _ _ (ha.trans hs), ?_⟩, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨-, -, hr⟩, he⟩
      exact absurd (hQ.snd_eq he ▸ hr) (not_le.2 hs)
    · rintro ⟨⟨x, r⟩, ⟨-, -, hr⟩, he⟩
      exact hbQ x r (hr.trans hab.le) _ he
  have hseg' : ∀ s : I, a' < s → s ≤ b → Q' (0, s) ∈ G := fun s hs hsb => by
    refine ⟨⟨hQ'.mem _ _ (ha'.trans hs), hQ'K _ _ hsb⟩, ?_⟩
    rintro ⟨⟨x, r⟩, ⟨-, -, hr⟩, he⟩
    exact absurd (hQ'.snd_eq he ▸ hr) (not_le.2 hs)
  have hpc : IsPathConnected G := hG.isConnected_iff_isPathConnected.1
    ⟨⟨_, hseg' b hab le_rfl⟩, hGc⟩
  obtain ⟨mid, hmid⟩ := hpc.joinedIn _ (hseg 1 ha1) _ (hseg' b hab le_rfl)
  let p₁ : Path (Q (0, a)) (Q (0, 1)) :=
    (curveSegment ⟨fun s => Q (0, s), by fun_prop⟩ a 1)
  let p₂ : Path (Q' (0, a')) (Q' (0, b)) :=
    (curveSegment ⟨fun s => Q' (0, s), by fun_prop⟩ a' b)
  have hne : Q (0, a) ≠ Q' (0, a') := fun he => hbQ 0 a' hab.le _ he.symm
  obtain ⟨z, hz, hzsub⟩ := ((p₁.trans mid).trans p₂.symm).exists_injective_range_subset hne
  have hzmem : ∀ u, z u ∈ G ∨ u = 0 ∨ u = 1 := fun u => by
    have hor : z u ∈ G ∨ z u = Q (0, a) ∨ z u = Q' (0, a') := by
      have hmem := hzsub (mem_range_self u)
      simp only [Path.trans_range, Path.symm_range, mem_union] at hmem
      rcases hmem with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
      · obtain ⟨r, har, -, -, -, -, he⟩ := exists_curveSegment_eq
          ⟨fun s => Q (0, s), by fun_prop⟩ ha1 s
        rw [← hs]
        show p₁ s ∈ G ∨ _
        rw [show p₁ s = Q (0, r) from he]
        rcases har.eq_or_lt with rfl | hlt
        exacts [Or.inr (Or.inl rfl), Or.inl (hseg r hlt)]
      · exact Or.inl (hs ▸ hmid s)
      · obtain ⟨r, har, hrb, -, -, -, he⟩ := exists_curveSegment_eq
          ⟨fun s => Q' (0, s), by fun_prop⟩ hab s
        rw [← hs]
        show p₂ s ∈ G ∨ _
        rw [show p₂ s = Q' (0, r) from he]
        rcases har.eq_or_lt with rfl | hlt
        exacts [Or.inr (Or.inr rfl), Or.inl (hseg' r hlt hrb)]
    rcases hor with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hz (h.trans z.source.symm)))
    · exact Or.inr (Or.inr (hz (h.trans z.target.symm)))
  have hzF : ∀ u, z u ∈ F := fun u => by
    rcases hzmem u with h | rfl | rfl
    · exact h.1.1
    · rw [z.source]; exact hQ.mem _ _ ha
    · rw [z.target]; exact hQ'.mem _ _ ha'
  refine ⟨a, a', z, ha, ha', hz, hzF, fun m => ?_⟩
  have hq : Injective (z.trans (radius Q' a').symm) := by
    refine injective_trans hz (fun u u' he => ?_) fun u v he => ?_
    · exact unitInterval.symm_bijective.injective (injective_radius hQ' ha' he)
    · simp only [Path.symm_apply, comp_apply, radius_apply] at he
      have hv : a' * σ v ≤ a' := mul_le_of_le_one_right a'.2.1 (σ v).2.2
      rcases hzmem u with h | rfl | rfl
      · exact absurd ⟨_, ⟨mem_univ _, (show (0 : I) ≤ _ from (a' * σ v).2.1), hv⟩, he.symm⟩ h.2
      · rw [z.source] at he
        exact absurd he.symm (hbQ _ _ (hv.trans hab.le) _)
      · rw [z.target] at he
        refine ⟨rfl, unitInterval.symm_bijective.injective (Subtype.ext ?_)⟩
        have h1 : (a' : ℝ) = a' * (σ v : ℝ) := congrArg Subtype.val (hQ'.snd_eq he)
        have ha0 : (a' : ℝ) ≠ 0 := (show (0 : ℝ) < a' from ha').ne'
        rw [unitInterval.symm_zero, Icc.coe_one]
        exact (mul_left_cancel₀ ha0 (by rw [← h1, mul_one]))
  refine ⟨(hQ.spiral a m).trans (z.trans (radius Q' a').symm),
    injective_trans (hQ.injective_spiral ha m) hq fun u v he => ?_, ?_, ?_⟩
  · rw [spiral_apply, Path.trans_apply] at he
    have hu : a * u ≤ a := mul_le_of_le_one_right a.2.1 u.2.2
    split_ifs at he with hv
    · rcases hzmem ⟨2 * (v : ℝ), _⟩ with h | h | h
      · exact absurd ⟨_, ⟨mem_univ _, (show (0 : I) ≤ _ from (a * u).2.1), hu⟩, he⟩ h.1.2
      · rw [h, z.source] at he
        have h1 : (a : ℝ) * u = a := congrArg Subtype.val (hQ.snd_eq he)
        have h2 : 2 * (v : ℝ) = 0 := congrArg Subtype.val h
        exact ⟨Subtype.ext (mul_left_cancel₀ (show (a : ℝ) ≠ 0 from (show (0 : ℝ) < a from ha).ne')
          (by rw [h1, Icc.coe_one, mul_one])), Subtype.ext (by
            show (v : ℝ) = 0
            linarith)⟩
      · rw [h, z.target] at he
        exact absurd he.symm (hbQ _ _ hab.le _)
    · simp only [Path.symm_apply, comp_apply, radius_apply] at he
      exact absurd he.symm (hbQ _ _ ((mul_le_of_le_one_right a'.2.1 (σ _).2.2).trans hab.le) _)
  all_goals
    have hqF : ∀ u : I, u < 1 → (z.trans (radius Q' a').symm) u ∉ Fᶜ := fun u hu hn => hn (by
      rw [Path.trans_apply]
      split_ifs with h
      · exact hzF _
      · simp only [Path.symm_apply, comp_apply, radius_apply]
        refine hQ'.mem _ _ (mul_pos (show (0 : ℝ) < a' from ha') ?_)
        show (0 : ℝ) < 1 - (2 * (u : ℝ) - 1)
        linarith [show (u : ℝ) < 1 from hu])
  · intro u h0 h1
    have h0' : (0 : ℝ) < u := h0
    rw [Path.trans_apply]
    split_ifs with h
    · exact hQ.mem _ _ (mul_pos (show (0 : ℝ) < a from ha) (show (0 : ℝ) < 2 * (u : ℝ) by linarith))
    · exact not_not.1 (hqF _ (show 2 * (u : ℝ) - 1 < 1 by linarith [show (u : ℝ) < 1 from h1]))
  · exact (hQ.isHomotopicOff_spiral ha m).trans_right _ hqF

end IsHalfCollar

/-- The time on an arc of a time on the line. -/
def fractTime (x : ℝ) : I :=
  ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Closed arcs at different vertices are disjoint. -/
theorem closedArc_disjoint {S : Type} [TopologicalSpace S] {n : ℕ} {P : Finset S}
    {c : ZMod n → C(I, S)} (hP : IsArcGraph P c) {l l' : ZMod n} (hne : c l 0 ≠ c l' 0)
    (x x' : ℝ) :
    c l (fractTime x) ≠ c l' (fractTime x') := fun he => by
  have hint : ∀ y, fractTime y = 0 ∨ ((0 : I) < fractTime y ∧ fractTime y < 1) := fun y => by
    rcases (fractTime y).2.1.eq_or_lt with h | h
    exacts [Or.inl (Subtype.ext h.symm), Or.inr ⟨h, show Int.fract y < 1 from Int.fract_lt_one y⟩]
  rcases hint x with hx | ⟨h0, h1⟩ <;> rcases hint x' with hx' | ⟨h0', h1'⟩
  · exact hne (by rwa [hx, hx'] at he)
  · rw [hx] at he
    exact hP.interior_notMem _ _ h0' h1' (he ▸ (hP.ends _).1)
  · rw [hx'] at he
    exact hP.interior_notMem _ _ h0 h1 (he.symm ▸ (hP.ends _).1)
  · exact hne (by rw [(hP.interior_injective _ _ _ _ h0 h1 he).1])

end Manifold3.SeifertIsotopy

end
