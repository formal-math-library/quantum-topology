/-
The space of a triangulated disc is a closed disc with the rim on the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Planar
import Canon.Lemmas.BordismPresentation.Model.Fill.Products
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.DiscOrientation
import Canon.Triangulation.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# The space of a triangulated disc

By induction on the construction of a triangulated disc its space is a closed disc whose circle
is the union of the sides of the rim: a triangle is one, and two discs glued along an arc of both
rims form one.

## Main definitions

* `discBody D`, `rimBody w`: the spaces of the triangles and of the rim.

## Main results

* `Disc.isBallPair`: the space of a disc is a closed disc with the rim as its circle.
-/

open Set Metric Function AbstractSimplicialComplex BallCut BordismPresentation.Model.Fill

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*} [Fintype U]

/-- The space of a set of triangles. -/
def discBody (D : Finset (Finset U)) : Set (U → ℝ) :=
  ⋃ t ∈ D, closedFace t

variable [DecidableEq U]

/-- The space of the sides of a cycle. -/
def rimBody (w : List U) : Set (U → ℝ) :=
  ⋃ p ∈ sides w, closedFace {p.1, p.2}

/-- Two closed faces meet in the face of the common vertices. -/
theorem closedFace_inter (s t : Finset U) :
    closedFace s ∩ closedFace t = (closedFace (s ∩ t) : Set (U → ℝ)) := by
  ext x
  simp only [closedFace, mem_inter_iff, mem_ofPred_eq, Finset.mem_inter, not_and_or]
  exact ⟨fun h => ⟨h.1.1, fun i hi => hi.elim (h.1.2 i) (h.2.2 i)⟩,
    fun h => ⟨⟨h.1, fun i hi => h.2 i (Or.inl hi)⟩, h.1, fun i hi => h.2 i (Or.inr hi)⟩⟩

omit [DecidableEq U] in
/-- A larger set of vertices spans a larger face. -/
theorem closedFace_subset {s t : Finset U} (h : s ⊆ t) :
    (closedFace s : Set (U → ℝ)) ⊆ closedFace t :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i fun hs => hi (h hs)⟩

/-- A vertex spans the one point with all weight at it. -/
theorem eq_single_of_mem_closedFace {u : U} {x : U → ℝ}
    (h : x ∈ closedFace ({u} : Finset U)) : x = Pi.single u 1 := by
  funext i
  by_cases hi : i = u
  · subst hi
    rw [Pi.single_eq_same, ← h.1.2]
    exact (Finset.sum_eq_single i (fun j _ hj => h.2 j (by simpa using hj)) (by simp)).symm
  · rw [Pi.single_eq_of_ne hi]
    exact h.2 i (by simpa using hi)

/-- A vertex is a point of every face containing it. -/
theorem single_mem_closedFace {s : Finset U} {u : U} (h : u ∈ s) :
    Pi.single u (1 : ℝ) ∈ (closedFace s : Set (U → ℝ)) :=
  ⟨single_mem_stdSimplex ℝ u, fun _ hi => Pi.single_eq_of_ne (fun e => hi (by rwa [e])) _⟩

/-- The model interval. -/
theorem isBallPair_interval : IsBallPair ℝ (closedBall (0 : ℝ) 1) {t : ℝ | ‖t‖ = 1} :=
  ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

/-- A side is an arc with the two vertices as ends. -/
theorem isBallPair_side {u v : U} (h : u ≠ v) : IsBallPair ℝ (closedFace {u, v} : Set (U → ℝ))
    {Pi.single u 1, Pi.single v 1} := by
  let f : ℝ → U → ℝ := fun s => Pi.single u ((1 - s) / 2) + Pi.single v ((1 + s) / 2)
  have hf : Continuous f := continuous_pi fun i => by
    simp only [f, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have hfu : ∀ s, f s u = (1 - s) / 2 := fun s => by simp [f, h]
  have hfv : ∀ s, f s v = (1 + s) / 2 := fun s => by simp [f, h.symm]
  have hfo : ∀ s i, i ≠ u → i ≠ v → f s i = 0 := fun s i hu hv => by simp [f, hu, hv]
  have hi : InjOn f (closedBall 0 1) := fun s _ t _ e => by
    have := congrFun e v
    rw [hfv, hfv] at this
    linarith
  have himg : f '' closedBall 0 1 = closedFace {u, v} := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := abs_le.1 (mem_closedBall_zero_iff.1 hs)
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi' => hfo s i ?_ ?_⟩
      · by_cases hu : i = u
        · rw [hu, hfu]; linarith
        by_cases hv : i = v
        · rw [hv, hfv]; linarith
        rw [hfo s i hu hv]
      · rw [Finset.sum_eq_add u v h (fun i _ hi' => hfo s i hi'.1 hi'.2) (by simp) (by simp),
          hfu, hfv]
        ring
      all_goals intro e; simp [e] at hi'
    · intro hx
      have hsum : x u + x v = 1 := by
        rw [← hx.1.2, Finset.sum_eq_add u v h
          (fun i _ hi' => hx.2 i (by simp [hi'.1, hi'.2])) (by simp) (by simp)]
      refine ⟨x v - x u, mem_closedBall_zero_iff.2 (abs_le.2 ?_), funext fun i => ?_⟩
      · constructor <;> linarith [hx.1.1 u, hx.1.1 v]
      by_cases hu : i = u
      · rw [hu, hfu]; linarith
      by_cases hv : i = v
      · rw [hv, hfv]; linarith
      rw [hfo _ i hu hv, hx.2 i (by simp [hu, hv])]
  obtain ⟨a, ha⟩ := himg ▸ isBallPair_image_of_injOn isBallPair_interval hf.continuousOn hi
  refine ⟨a, fun x => Iff.trans ?_ (ha x)⟩
  have h₁ : f (-1) = Pi.single u 1 := by simp [f]
  have h₂ : f 1 = Pi.single v 1 := by simp [f]
  constructor
  · rintro (e | e)
    exacts [⟨-1, ⟨by simp, by simp⟩, h₁.trans e.symm⟩, ⟨1, ⟨by simp, by simp⟩, h₂.trans e.symm⟩]
  · rintro ⟨s, ⟨-, hs⟩, e⟩
    rcases (abs_eq zero_le_one).1 (hs : |s| = 1) with rfl | rfl
    exacts [Or.inr (e.symm.trans h₂), Or.inl (e.symm.trans h₁)]

/-- Two sides with a common vertex are an arc. -/
theorem isBallPair_two_sides {a x b : U} (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b) :
    IsBallPair ℝ (closedFace {a, x} ∪ closedFace {x, b} : Set (U → ℝ))
      {Pi.single a 1, Pi.single b 1} := by
  let f : ℝ → U → ℝ := fun s =>
    Pi.single a (max 0 (-s)) + Pi.single x (1 - |s|) + Pi.single b (max 0 s)
  have hf : Continuous f := continuous_pi fun i => by
    simp only [f, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have hfa : ∀ s, f s a = max 0 (-s) := fun s => by simp [f, hax, hab]
  have hfx : ∀ s, f s x = 1 - |s| := fun s => by simp [f, (Ne.symm hax), hxb]
  have hfb : ∀ s, f s b = max 0 s := fun s => by simp [f, (Ne.symm hab), (Ne.symm hxb)]
  have hfo : ∀ s i, i ≠ a → i ≠ x → i ≠ b → f s i = 0 := fun s i h₁ h₂ h₃ => by simp [f, h₁, h₂, h₃]
  have hi : InjOn f (closedBall 0 1) := fun s _ t _ e => by
    have h₁ := congrFun e a
    have h₂ := congrFun e b
    rw [hfa, hfa] at h₁
    rw [hfb, hfb] at h₂
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
      simp only [max_eq_right, max_eq_left, neg_nonneg, neg_nonpos, hs, ht] at h₁ h₂ <;> linarith
  have himg : f '' closedBall 0 1 = closedFace {a, x} ∪ closedFace {x, b} := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : |s| ≤ 1 := mem_closedBall_zero_iff.1 hs
      have hsum : ∑ i, f s i = 1 := by
        simp only [f, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
        rcases le_total 0 s with h | h
        · rw [max_eq_left (neg_nonpos.2 h), max_eq_right h, abs_of_nonneg h]; ring
        · rw [max_eq_right (neg_nonneg.2 h), max_eq_left h, abs_of_nonpos h]; ring
      have hnn : ∀ i, 0 ≤ f s i := fun i => by
        by_cases h₁ : i = a
        · rw [h₁, hfa]; exact le_max_left _ _
        by_cases h₂ : i = x
        · rw [h₂, hfx]; linarith
        by_cases h₃ : i = b
        · rw [h₃, hfb]; exact le_max_left _ _
        rw [hfo s i h₁ h₂ h₃]
      rcases le_total 0 s with h | h
      · refine Or.inr ⟨⟨hnn, hsum⟩, fun i hi' => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
        by_cases h₁ : i = a
        · rw [h₁, hfa, max_eq_left (neg_nonpos.2 h)]
        · exact hfo s i h₁ hi'.1 hi'.2
      · refine Or.inl ⟨⟨hnn, hsum⟩, fun i hi' => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
        by_cases h₁ : i = b
        · rw [h₁, hfb, max_eq_left h]
        · exact hfo s i hi'.1 hi'.2 h₁
    · have key : ∀ {p q : U}, p ≠ q → ∀ y ∈ (closedFace {p, q} : Set (U → ℝ)), y p + y q = 1 :=
        fun {p q} hpq y hy => by
          rw [← hy.1.2, Finset.sum_eq_add p q hpq
            (fun i _ hi' => hy.2 i (by simp [hi'.1, hi'.2])) (by simp) (by simp)]
      rintro (hy | hy)
      · have h := key hax y hy
        have ha := hy.1.1 a
        refine ⟨-(y a), mem_closedBall_zero_iff.2 ?_, funext fun i => ?_⟩
        · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]; linarith [hy.1.1 x]
        by_cases h₁ : i = a
        · rw [h₁, hfa, neg_neg, max_eq_right ha]
        by_cases h₂ : i = x
        · rw [h₂, hfx, abs_neg, abs_of_nonneg ha]; linarith
        by_cases h₃ : i = b
        · rw [h₃, hfb, max_eq_left (neg_nonpos.2 ha), hy.2 b (by simp [(Ne.symm hab), (Ne.symm hxb)])]
        rw [hfo _ i h₁ h₂ h₃, hy.2 i (by simp [h₁, h₂])]
      · have h := key hxb y hy
        have hb := hy.1.1 b
        refine ⟨y b, mem_closedBall_zero_iff.2 ?_, funext fun i => ?_⟩
        · rw [Real.norm_eq_abs, abs_of_nonneg hb]; linarith [hy.1.1 x]
        by_cases h₁ : i = a
        · rw [h₁, hfa, max_eq_left (neg_nonpos.2 hb), hy.2 a (by simp [hab, hax])]
        by_cases h₂ : i = x
        · rw [h₂, hfx, abs_of_nonneg hb]; linarith
        by_cases h₃ : i = b
        · rw [h₃, hfb, max_eq_right hb]
        rw [hfo _ i h₁ h₂ h₃, hy.2 i (by simp [h₂, h₃])]
  obtain ⟨e, he⟩ := himg ▸ isBallPair_image_of_injOn isBallPair_interval hf.continuousOn hi
  refine ⟨e, fun y => Iff.trans ?_ (he y)⟩
  have h₁ : f (-1) = Pi.single a 1 := by simp [f]
  have h₂ : f 1 = Pi.single b 1 := by simp [f]
  constructor
  · rintro (h | h)
    exacts [⟨-1, ⟨by simp, by simp⟩, h₁.trans h.symm⟩, ⟨1, ⟨by simp, by simp⟩, h₂.trans h.symm⟩]
  · rintro ⟨s, ⟨-, hs⟩, h⟩
    rcases (abs_eq zero_le_one).1 (hs : |s| = 1) with rfl | rfl
    exacts [Or.inr (h.symm.trans h₂), Or.inl (h.symm.trans h₁)]

/-- A triangle is a disc with the three sides as its circle. -/
theorem isBallPair_triangle {a b c : U} (h : [a, b, c].Nodup) :
    IsBallPair ℂ (closedFace {a, b, c} : Set (U → ℝ)) (rimBody [a, b, c]) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hab, hac⟩, hbc, -⟩ := h
  let T : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}
  have hTc : Convex ℝ T := (convex_halfSpace_re_ge 0).inter
    ((convex_halfSpace_im_ge 0).inter
      (convex_halfSpace_le (f := fun z : ℂ => z.re + z.im)
        ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩ 1))
  have hTcl : IsClosed T := (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hTk : IsCompact T := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hTcl fun z hz =>
    mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans (by
      rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]; exact hz.2.2))
  have hint : ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → z ∈ interior T := fun z h₁ h₂ h₃ =>
    interior_maximal (fun w (hw : w ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}) =>
      (⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩ : w ∈ T))
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)))
      (show z ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} from ⟨h₁, h₂, h₃⟩)
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl hTc hTk
    ⟨⟨1 / 4, 1 / 4⟩, hint _ (by norm_num) (by norm_num) (by norm_num)⟩
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  have hT : IsBallPair ℂ T (frontier T) := ⟨e, fun z => by
    rw [he, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]⟩
  have hfront : ∀ z ∈ T, z ∈ frontier T ↔ z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1 := by
    intro z hz
    rw [hTcl.frontier_eq, mem_sdiff, and_iff_right hz]
    constructor
    · intro hz'
      by_contra hne
      push Not at hne
      exact hz' (hint z (lt_of_le_of_ne hz.1 hne.1.symm) (lt_of_le_of_ne hz.2.1 hne.2.1.symm)
        (lt_of_le_of_ne hz.2.2 hne.2.2))
    · intro hor hz'
      obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz')
      have hin : ∀ d : ℂ, ‖d‖ < ε → z + d ∈ T := fun d hd => hεT (by
        rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
      rcases hor with h₁ | h₁ | h₁
      · have := (hin ((-(ε / 2) : ℝ) : ℂ) (by rw [Complex.norm_real]; simp [abs_of_pos hε]; linarith)).1
        simp [h₁] at this
        linarith
      · have := (hin ((-(ε / 2) : ℝ) * Complex.I) (by
          rw [norm_mul, Complex.norm_I, Complex.norm_real]; simp [abs_of_pos hε]; linarith)).2.1
        simp [h₁] at this
        linarith
      · have := (hin ((ε / 2 : ℝ) : ℂ) (by rw [Complex.norm_real]; simp [abs_of_pos hε]; linarith)).2.2
        simp at this
        linarith
  let f : ℂ → U → ℝ := fun z =>
    Pi.single a (1 - z.re - z.im) + Pi.single b z.re + Pi.single c z.im
  have hf : Continuous f := continuous_pi fun i => by
    simp only [f, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have hfa : ∀ z, f z a = 1 - z.re - z.im := fun z => by simp [f, hab, hac]
  have hfb : ∀ z, f z b = z.re := fun z => by simp [f, (Ne.symm hab), hbc]
  have hfc : ∀ z, f z c = z.im := fun z => by simp [f, (Ne.symm hac), (Ne.symm hbc)]
  have hfo : ∀ z i, i ≠ a → i ≠ b → i ≠ c → f z i = 0 := fun z i h₁ h₂ h₃ => by simp [f, h₁, h₂, h₃]
  have hi : InjOn f T := fun z _ z' _ h' => Complex.ext
    ((hfb z).symm.trans ((congrFun h' b).trans (hfb z')))
    ((hfc z).symm.trans ((congrFun h' c).trans (hfc z')))
  have hmem : ∀ z ∈ T, f z ∈ (closedFace {a, b, c} : Set (U → ℝ)) := fun z hz => by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi' => ?_⟩
    · by_cases h₁ : i = a
      · rw [h₁, hfa]; linarith [hz.2.2]
      by_cases h₂ : i = b
      · rw [h₂, hfb]; exact hz.1
      by_cases h₃ : i = c
      · rw [h₃, hfc]; exact hz.2.1
      rw [hfo z i h₁ h₂ h₃]
    · simp only [f, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      exact hfo z i hi'.1 hi'.2.1 hi'.2.2
  have hback : ∀ y ∈ (closedFace {a, b, c} : Set (U → ℝ)),
      (⟨y b, y c⟩ : ℂ) ∈ T ∧ f ⟨y b, y c⟩ = y := fun y hy => by
    have hsum : y a + y b + y c = 1 := by
      rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi' => hy.2 i hi',
        Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
      ring
    refine ⟨⟨hy.1.1 b, hy.1.1 c, ?_⟩, funext fun i => ?_⟩
    · show y b + y c ≤ 1
      linarith [hy.1.1 a]
    by_cases h₁ : i = a
    · rw [h₁, hfa]; show 1 - y b - y c = y a; linarith
    by_cases h₂ : i = b
    · rw [h₂, hfb]
    by_cases h₃ : i = c
    · rw [h₃, hfc]
    rw [hfo _ i h₁ h₂ h₃, hy.2 i (by simp [h₁, h₂, h₃])]
  have himg : f '' T = closedFace {a, b, c} :=
    Subset.antisymm (image_subset_iff.2 hmem) fun y hy => ⟨_, (hback y hy).1, (hback y hy).2⟩
  obtain ⟨g, hg⟩ := himg ▸ isBallPair_image_of_injOn hT hf.continuousOn hi
  refine ⟨g, fun y => Iff.trans ?_ (hg y)⟩
  obtain ⟨hyT, hyf⟩ := hback y y.2
  rw [← hyf, hi.mem_image_iff inter_subset_left hyT, mem_inter_iff, and_iff_right hyT,
    hfront _ hyT]
  simp only [rimBody, Disc.sides_triangle, List.mem_cons, List.not_mem_nil, or_false,
    iUnion_or, iUnion_union_distrib, iUnion_iUnion_eq_left, mem_union]
  have hface : ∀ p q r : U, ({p, q, r} : Finset U) = {a, b, c} → r ∉ ({p, q} : Finset U) →
      (f ⟨y.1 b, y.1 c⟩ ∈ (closedFace {p, q} : Set (U → ℝ)) ↔ f ⟨y.1 b, y.1 c⟩ r = 0) := by
    intro p q r hpqr hr
    refine ⟨fun hm => hm.2 r hr, fun h0 => ⟨(hmem _ hyT).1, fun i hi' => ?_⟩⟩
    by_cases hir : i = r
    · rwa [hir]
    · refine (hmem _ hyT).2 i fun h' => ?_
      rw [← hpqr] at h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h' hi'
      tauto
  rw [hface a b c rfl (by simp [(Ne.symm hac), (Ne.symm hbc)]),
    hface b c a (by ext; simp; tauto) (by simp [hab, hac]),
    hface c a b (by ext; simp; tauto) (by simp [hbc, (Ne.symm hab)]), hfa, hfb, hfc]
  constructor
  · rintro (h₁ | h₁ | h₁)
    exacts [Or.inr (Or.inl h₁), Or.inr (Or.inr (by linarith)), Or.inl h₁]
  · rintro (h₁ | h₁ | h₁)
    exacts [Or.inr (Or.inr h₁), Or.inl h₁, Or.inr (Or.inl (by linarith))]

/-- The faces of two sets of triangles meet only in faces of common vertices. -/
theorem mem_closedFace_of_mem_discBody {D : Finset (Finset U)} {s : Finset U} {y : U → ℝ}
    (hy : y ∈ discBody D) (hys : y ∈ (closedFace s : Set (U → ℝ))) :
    ∃ t ∈ D, y ∈ (closedFace (t ∩ s) : Set (U → ℝ)) := by
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  exact ⟨t, ht, (closedFace_inter t s).subset ⟨hyt, hys⟩⟩

/-- The rim lies in the disc. -/
theorem Disc.rimBody_subset {w : List U} {D : Finset (Finset U)} (hd : Disc w D) :
    rimBody w ⊆ discBody D :=
  iUnion₂_subset fun p hp => by
    obtain ⟨t, ht, h₁, h₂⟩ := hd.exists_mem_side hp
    exact (closedFace_subset (by simp [Finset.insert_subset_iff, h₁, h₂])).trans
      (subset_iUnion₂_of_subset t ht subset_rfl)

/-- A pair of different vertices meets a side in an end of the side, unless it is the side. -/
theorem eq_single_of_mem_pair {u v : U} {s : Finset U} {y : U → ℝ} (hs : u ∉ s ∨ v ∉ s)
    (hy : y ∈ (closedFace s : Set (U → ℝ))) (hy' : y ∈ (closedFace {u, v} : Set (U → ℝ))) :
    y = Pi.single u 1 ∨ y = Pi.single v 1 := by
  have h := (closedFace_inter s {u, v}).subset ⟨hy, hy'⟩
  rcases hs with hu | hv
  · exact Or.inr (eq_single_of_mem_closedFace (closedFace_subset (fun i hi => by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      exact hi.2.resolve_left fun e => hu (e ▸ hi.1)) h))
  · exact Or.inl (eq_single_of_mem_closedFace (closedFace_subset (fun i hi => by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      exact hi.2.resolve_right fun e => hv (e ▸ hi.1)) h))

/-- **The space of a disc is a closed disc** with the rim as its circle. -/
theorem Disc.isBallPair {w : List U} {D : Finset (Finset U)} (hd : Disc w D) :
    IsBallPair ℂ (discBody D) (rimBody w) := by
  induction hd with
  | @triangle a b c h =>
    have e : discBody ({{a, b, c}} : Finset (Finset U)) = closedFace {a, b, c} := by
      simp [discBody]
    rw [e]
    exact isBallPair_triangle h
  | @notch a x b l D h hl hab ih =>
    have hn := h.nodup
    have hn' := hn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hax, hab', hal⟩, ⟨hxb, hxl⟩, hbl, -⟩ := hn
    have hold : rimBody (a :: x :: b :: l) = closedFace {a, x} ∪ (closedFace {x, b} ∪
        ⋃ p ∈ pairs (b :: l ++ [a]), closedFace {p.1, p.2}) := by
      simp [rimBody, sides_cons_cons, pairs_cons_cons, iUnion_or, iUnion_union_distrib]
    have hnew : rimBody (a :: b :: l) = closedFace {a, b} ∪
        ⋃ p ∈ pairs (b :: l ++ [a]), closedFace {p.1, p.2} := by
      simp [rimBody, sides_cons_cons, iUnion_or, iUnion_union_distrib]
    have htri : rimBody [a, x, b] = closedFace {a, x} ∪ (closedFace {x, b} ∪
        closedFace {b, a}) := by
      simp [rimBody, Disc.sides_triangle, iUnion_or, iUnion_union_distrib]
    have hsideA : closedFace {a, x} ∪ closedFace {x, b} ⊆ discBody D := fun y hy =>
      h.rimBody_subset (hold ▸ hy.elim Or.inl fun hy => Or.inr (Or.inl hy))
    have hAB : discBody D ∩ closedFace {a, x, b} = closedFace {a, x} ∪ closedFace {x, b} := by
      refine Subset.antisymm (fun y hy => ?_) (subset_inter hsideA (union_subset
        (closedFace_subset (by simp [Finset.insert_subset_iff]))
        (closedFace_subset (by simp))))
      obtain ⟨t, ht, hyt⟩ := mem_closedFace_of_mem_discBody hy.1 hy.2
      by_cases hat : a ∈ t
      · refine Or.inl (closedFace_subset (fun i hi => ?_) hyt)
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi.2 with e | e | e
        exacts [Or.inl e, Or.inr e, absurd (e ▸ hi.1) (hab t ht hat)]
      · refine Or.inr (closedFace_subset (fun i hi => ?_) hyt)
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        exact hi.2.resolve_left fun e => hat (e ▸ hi.1)
    have key := isBallPair_union_arc ih (isBallPair_triangle (a := a) (b := x) (c := b)
      (by simp [hax, hab', hxb])) (isBallPair_two_sides hax hxb hab') hAB
      (fun y hy => hold ▸ hy.elim Or.inl fun hy => Or.inr (Or.inl hy))
      (fun y hy => htri ▸ hy.elim Or.inl fun hy => Or.inr (Or.inl hy))
    have hbody : discBody (insert {a, x, b} D) = discBody D ∪ closedFace {a, x, b} := by
      simp [discBody, union_comm]
    rw [hbody]
    obtain ⟨g, hg⟩ := key
    refine ⟨g, fun y => Iff.trans ?_ (hg y)⟩
    rw [hnew, hold, htri]
    constructor
    · intro hy
      refine ⟨?_, fun ⟨hD, hE⟩ => hE ?_⟩
      · rcases hy with hy | hy
        · refine Or.inr ⟨closedFace_subset (by simp [Finset.insert_subset_iff]) hy, ?_⟩
          exact Or.inr (Or.inr (by rwa [Finset.pair_comm b a]))
        · refine Or.inl ⟨h.rimBody_subset ?_, Or.inr (Or.inr hy)⟩
          rw [hold]
          exact Or.inr (Or.inr hy)
      · have hx : ∀ s : Finset U, x ∉ s → (y : U → ℝ) ∈ (closedFace s : Set (U → ℝ)) →
            (y : U → ℝ) ∈ ({Pi.single a 1, Pi.single b 1} : Set (U → ℝ)) := fun s hs hys => by
          rcases hD with hD | hD
          · refine (eq_single_of_mem_pair (Or.inr hs) hys hD).elim Or.inl fun e => ?_
            have := hys.2 x hs
            simp [e] at this
          · refine (eq_single_of_mem_pair (Or.inl hs) hys hD).elim (fun e => ?_) Or.inr
            have := hys.2 x hs
            simp [e] at this
        rcases hy with hy | hy
        · exact hx {a, b} (by simp [(Ne.symm hax), hxb]) hy
        · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
          refine hx _ (fun hxp => ?_) hyp
          obtain ⟨h₁, h₂⟩ := mem_of_mem_pairs hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
          rcases hxp with e | e <;> [rw [← e] at h₁; rw [← e] at h₂] <;>
            simp [(Ne.symm hax), hxb, hxl] at *
    · rintro ⟨⟨-, h'⟩ | ⟨-, h'⟩, hoff⟩
      all_goals
        have hends : (y : U → ℝ) ∈ (closedFace {a, x} ∪ closedFace {x, b} : Set (U → ℝ)) →
            (y : U → ℝ) ∈ (closedFace {a, b} : Set (U → ℝ)) := fun hD => by
          rcases by_contra fun hE => hoff ⟨hD, hE⟩ with e | e <;> rw [e] <;>
            exact single_mem_closedFace (by simp)
      · rcases h' with h' | h' | h'
        exacts [Or.inl (hends (Or.inl h')), Or.inl (hends (Or.inr h')), Or.inr h']
      · rcases h' with h' | h' | h'
        exacts [Or.inl (hends (Or.inl h')), Or.inl (hends (Or.inr h')),
          Or.inl (by rwa [Finset.pair_comm a b])]
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    have hn₁ := h₁.nodup
    have huv : u ≠ v := fun e => (List.nodup_cons.1 hn₁).1 (by simp [e])
    have hr₁ : rimBody (u :: v :: l₁) = closedFace {u, v} ∪
        ⋃ p ∈ pairs (v :: l₁ ++ [u]), closedFace {p.1, p.2} := by
      simp [rimBody, sides_cons_cons, iUnion_or, iUnion_union_distrib]
    have hr₂ : rimBody (v :: u :: l₂) = closedFace {v, u} ∪
        ⋃ p ∈ pairs (u :: l₂ ++ [v]), closedFace {p.1, p.2} := by
      simp [rimBody, sides_cons_cons, iUnion_or, iUnion_union_distrib]
    have hnew : rimBody (u :: l₂ ++ v :: l₁) = (⋃ p ∈ pairs (u :: l₂ ++ [v]),
        closedFace {p.1, p.2}) ∪ ⋃ p ∈ pairs (v :: l₁ ++ [u]), closedFace {p.1, p.2} := by
      rw [rimBody, sides_glue]
      simp only [List.mem_append, iUnion_or, iUnion_union_distrib]
    have hS₁ : (closedFace {u, v} : Set (U → ℝ)) ⊆ rimBody (u :: v :: l₁) :=
      hr₁ ▸ subset_union_left
    have hS₂ : (closedFace {u, v} : Set (U → ℝ)) ⊆ rimBody (v :: u :: l₂) := by
      rw [Finset.pair_comm u v]
      exact hr₂ ▸ subset_union_left
    have hAB : discBody D₁ ∩ discBody D₂ = closedFace {u, v} := by
      refine Subset.antisymm (fun y hy => ?_) (subset_inter (hS₁.trans h₁.rimBody_subset)
        (hS₂.trans h₂.rimBody_subset))
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy.2
      obtain ⟨t, ht, hyt⟩ := mem_closedFace_of_mem_discBody hy.1 hys
      exact closedFace_subset (fun i hi => by
        rw [Finset.mem_inter] at hi
        simpa using hmeet t ht s hs i hi.1 hi.2) hyt
    have hbody : discBody (D₁ ∪ D₂) = discBody D₁ ∪ discBody D₂ := by
      simp [discBody, Finset.mem_union, iUnion_or, iUnion_union_distrib]
    -- the other sides avoid the open side along which the discs are glued
    have hfree : ∀ {p q : U} {l : List U} {E : Finset (Finset U)}, Disc (p :: q :: l) E →
        ∀ r ∈ pairs (q :: l ++ [p]), p ∉ ({r.1, r.2} : Finset U) ∨ q ∉ ({r.1, r.2} : Finset U) := by
      intro p q l E hE r hr
      by_contra hboth
      push Not at hboth
      simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
      have hn := hE.nodup
      have hpq : p ≠ q := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
      have hnd : (sides (p :: q :: l)).Nodup :=
        List.Nodup.of_map Prod.fst (by rwa [map_fst_sides])
      rw [sides_cons_cons, List.nodup_cons] at hnd
      have hl : l ≠ [] := fun e => by
        have := hE.three_le_length
        simp [e] at this
      rcases hboth with ⟨e₁ | e₁, e₂ | e₂⟩
      · exact hpq (e₁.trans e₂.symm)
      · exact hnd.1 (by rwa [show (p, q) = r from Prod.ext e₁ e₂])
      · refine swap_notMem_sides hn hl ?_
        rw [sides_cons_cons, show (q, p) = r from Prod.ext e₂ e₁]
        exact List.mem_cons_of_mem _ hr
      · exact hpq (e₁.trans e₂.symm)
    have key := isBallPair_union_arc ih₁ ih₂ (isBallPair_side huv) hAB hS₁ hS₂
    rw [hbody]
    obtain ⟨g, hg⟩ := key
    refine ⟨g, fun y => Iff.trans ?_ (hg y)⟩
    constructor
    · intro hy
      rw [hnew] at hy
      refine ⟨?_, fun ⟨hD, hE⟩ => hE ?_⟩
      · rcases hy with hy | hy
        · exact Or.inr ⟨h₂.rimBody_subset (hr₂ ▸ Or.inr hy), hr₂ ▸ Or.inr hy⟩
        · exact Or.inl ⟨h₁.rimBody_subset (hr₁ ▸ Or.inr hy), hr₁ ▸ Or.inr hy⟩
      · rcases hy with hy | hy <;> obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy
        · exact eq_single_of_mem_pair (hfree h₂ r hr).symm hyr hD
        · exact eq_single_of_mem_pair (hfree h₁ r hr) hyr hD
    · rintro ⟨hor, hoff⟩
      rw [hnew]
      have hends : (y : U → ℝ) ∈ (closedFace {u, v} : Set (U → ℝ)) → (y : U → ℝ) ∈
          ⋃ p ∈ pairs (v :: l₁ ++ [u]), (closedFace {p.1, p.2} : Set (U → ℝ)) := fun hD => by
        have hends' : ∀ i ∈ ({u, v} : Finset U), Pi.single i (1 : ℝ) ∈
            ⋃ p ∈ pairs (v :: l₁ ++ [u]), (closedFace {p.1, p.2} : Set (U → ℝ)) := by
          intro i hi
          have hne : sides (u :: v :: l₁) = (u, v) :: pairs (v :: l₁ ++ [u]) := sides_cons_cons u v l₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · obtain ⟨-, w', hw'⟩ := exists_mem_sides (w := i :: v :: l₁) (List.mem_cons_self ..)
            rw [hne, List.mem_cons] at hw'
            refine mem_iUnion₂.2 ⟨(w', i), hw'.resolve_left fun e => huv (congrArg Prod.snd e),
              single_mem_closedFace (by simp)⟩
          · obtain ⟨⟨w', hw'⟩, -⟩ := exists_mem_sides (w := u :: i :: l₁) (i := i) (by simp)
            rw [hne, List.mem_cons] at hw'
            refine mem_iUnion₂.2 ⟨(i, w'), hw'.resolve_left fun e => huv (congrArg Prod.fst e).symm,
              single_mem_closedFace (by simp)⟩
        rcases by_contra fun hE => hoff ⟨hD, hE⟩ with e | e <;> rw [e] <;>
          exact hends' _ (by simp)
      rcases hor with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [hr₁] at h'
        exact Or.inr (h'.elim hends id)
      · rw [hr₂, Finset.pair_comm v u] at h'
        exact h'.elim (fun hy => Or.inr (hends hy)) Or.inl
  | @rotate a l D h ih =>
    have e : rimBody (l ++ [a]) = rimBody (a :: l) := by
      simp only [rimBody, mem_sides_rotate]
    rwa [e]

end ShortProofs.TuraevViroExtended.DiscMoves
