/-
The twisted circle round some strands of a morphism and the twist that removes it, as tangles.
-/
import Canon.Lemmas.StatementNotions.BlowDown.Rings
import Canon.Lemmas.StatementNotions.BlowDown.EncircledSlab

/-!
# A blow down pair of a morphism

Two morphisms that differ by a twisted circle round some strands in the middle are the classes
of a tangle with a round circle in standard position and of its image under the twist of the
disc of the circle.

Route: the middle layer is a row of vertical strands in which the circle is round the cable.

## Main results

* `StatementNotions.BlowDown.exists_isClassOf_withRing_twisted`
-/

open Set Real CategoryTheory MonoidalCategory
open scoped ContDiff
open TangleB (RibbonCat FramedHom Curve.graphRays Curve.graphFrames Curve.spunPath)
open TangleB.RibbonCat (ofList twistWordAut twistedCircle)
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions.BlowDown

/-- The map of points with vectors induced by the twist of a cylinder. -/
def twistTangent (x₀ r z₀ h : ℝ) (n : ℤ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (ringTwist x₀ r z₀ h n q.1,
    fderiv ℝ (ringTwist x₀ r z₀ h n) q.1 q.2)

variable {a₁ c₁ a₂ c₂ a c b₁ d₁ b₂ d₂ b d : ℕ} {x₀ r z₀ h : ℝ} {ε n : ℤ}

/-- The upper factor of a product is replaced. -/
theorem isProduct_replace_upper {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} {X₁ : FramedTangleB b₁ d₁} {X : FramedTangleB b d}
    (hP : T₁.IsProduct T₂ T) (hw₁ : X₁.width = T₁.width) (hh₁ : X₁.height = T₁.height)
    (hw : X.width = T.width) (hh : X.height = T.height)
    (hface : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 = 0 →
      (q ∈ X₁.toTangleB.orientedCarrier ↔ q ∈ T₁.toTangleB.orientedCarrier))
    (hoc : X.toTangleB.orientedCarrier = T₂.toTangleB.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) ''
        X₁.toTangleB.orientedCarrier)
    (hfr : X.framing = T₂.framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) '' X₁.framing) :
    X₁.IsProduct T₂ X :=
  ⟨⟨hw₁.trans hP.1.width_eq, hw.trans hP.1.width_right, by rw [hh, hh₁]; exact hP.1.height_eq,
    fun x v => (hface ((x, 0, 0), v) rfl).trans (hP.1.ends_iff x v), hoc⟩, hfr⟩

/-- The lower factor of a product is replaced. -/
theorem isProduct_replace_lower {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} {X₂ : FramedTangleB b₂ d₂} {X : FramedTangleB b d}
    (hP : T₁.IsProduct T₂ T) (hw₂ : X₂.width = T₂.width) (hh₂ : X₂.height = T₂.height)
    (hw : X.width = T.width) (hh : X.height = T.height)
    (hface : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 = T₂.height →
      (q ∈ X₂.toTangleB.orientedCarrier ↔ q ∈ T₂.toTangleB.orientedCarrier))
    (hoc : X.toTangleB.orientedCarrier = X₂.toTangleB.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) ''
        T₁.toTangleB.orientedCarrier)
    (hfr : X.framing = X₂.framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) '' T₁.framing) :
    T₁.IsProduct X₂ X :=
  ⟨⟨hP.1.width_eq.trans hw₂.symm, by rw [hw, hw₂]; exact hP.1.width_right,
    by rw [hh, hh₂]; exact hP.1.height_eq,
    fun x v => by rw [hh₂]; exact (hP.1.ends_iff x v).trans (hface ((x, 0, _), v) rfl).symm,
    by rw [hh₂]; exact hoc⟩, by rw [hh₂]; exact hfr⟩

variable {D : FramedTangleB a c}

/-- The reversal of the round circle that gives it the sense of the sign. -/
theorem orientedCarrier_reverse_withRing (hε : ε = 1 ∨ ε = -1)
    (hfit : RingFits D.toTangleB x₀ r z₀ h) (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) :
    ((withRing D ε hfit hfree).reverse (fun _ => false)
        fun l => decide (l = 0 ∧ ε = -1)).toTangleB.orientedCarrier =
      D.toTangleB.orientedCarrier ∪ ringRays x₀ r z₀ ε := by
  ext q
  rw [mem_orientedCarrier_reverse_iff (withRing D ε hfit hfree) (j := 0)
    (fun l hl => by simp [hl]), orientedCarrier_withRing hfit hfree]
  have hc : (withRing D ε hfit hfree).circle 0 = ringPoint x₀ r z₀ := rfl
  rw [hc, mem_ringRays_iff hfit.radius_pos (decide (0 = (0 : Fin (c + 1)) ∧ ε = -1))
    (s := ε) (by rcases hε with rfl | rfl <;> simp) q]
  constructor
  · rintro (hq | ⟨hq | ⟨t, k, -, rfl⟩, hn⟩)
    · exact Or.inr hq
    · exact Or.inl hq
    · exact absurd ⟨t, rfl⟩ hn
  · rintro (hq | hq)
    · refine Or.inr ⟨Or.inl hq, ?_⟩
      rintro ⟨t, ht⟩
      have hm : q.1 ∈ D.carrier := by
        show q.1 ∈ D.toTangleB.carrier
        rw [← D.toTangleB.image_fst_orientedCarrier]
        exact ⟨q, hq, rfl⟩
      exact hfree _ hm (ht ▸ ringPoint_mem_ringZone hfit.half_pos t)
    · exact Or.inl hq

/-- The framing after the reversal of the round circle. -/
theorem framing_reverse_withRing (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) (s : Fin (c + 1) → Bool) :
    ((withRing D ε hfit hfree).reverse (fun _ => false) s).framing =
      D.framing ∪ ringFrames x₀ r z₀ (6 * h) ε :=
  ((withRing D ε hfit hfree).pairs_reverse _ _).trans (framing_withRing hfit hfree)

/-- The sets of a twisted tangle. -/
theorem sets_of_isImageUnder {D' : FramedTangleB a c} (hh : 0 < h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h)
    (hD : IsImageUnder (ringTwist x₀ r z₀ h n) D D') :
    D'.toTangleB.orientedCarrier = twistTangent x₀ r z₀ h n '' D.toTangleB.orientedCarrier ∧
      D'.framing = twistTangent x₀ r z₀ h n '' D.framing := by
  have hd : ∀ p ∈ D.carrier,
      DifferentiableAt ℝ (ringTwist x₀ r z₀ h n) p := fun p hp =>
    (contDiffAt_ringTwist hh n (notMem_wall hh (hfree p hp))).differentiableAt (by simp)
  constructor <;> ext q
  · rw [hD.mem_orientedCarrier_iff hd]
    exact ⟨fun ⟨q₀, h₀, e⟩ => ⟨q₀, h₀, e.symm⟩, fun ⟨q₀, h₀, e⟩ => ⟨q₀, h₀, e.symm⟩⟩
  · rw [hD.mem_framing_iff]
    exact ⟨fun ⟨q₀, h₀, e⟩ => ⟨q₀, h₀, e.symm⟩, fun ⟨q₀, h₀, e⟩ => ⟨q₀, h₀, e.symm⟩⟩

/-- The twist keeps heights, and is the identity off the band of its cylinder. -/
theorem twistTangent_band (hh : 0 < h) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (twistTangent x₀ r z₀ h n q).1.2.2 = q.1.2.2 ∧
      (h < |q.1.2.2 - z₀| → twistTangent x₀ r z₀ h n q = q) := by
  refine ⟨ringTwist_snd_snd x₀ r z₀ h n q.1, fun hq => ?_⟩
  have hw : q.1 ∉ ringWall x₀ r z₀ h := fun hm => absurd hm.2 (not_le.2 hq)
  obtain ⟨e1, e2⟩ := twist_off_point hh n hw hq.le
  simp [twistTangent, e1, e2]

/-- The twist commutes with vertical translations. -/
theorem twistTangent_shift (s : ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    twistTangent x₀ r (z₀ + s) h n (q.1 + (0, 0, s), q.2) =
      ((twistTangent x₀ r z₀ h n q).1 + (0, 0, s), (twistTangent x₀ r z₀ h n q).2) := by
  set f := ringTwist x₀ r z₀ h n
  set g := ringTwist x₀ r (z₀ + s) h n
  have hfg : ∀ p : ℝ × ℝ × ℝ, g (p + (0, 0, s)) = f p + (0, 0, s) := ringTwist_add x₀ r z₀ h n s
  have hd : fderiv ℝ g (q.1 + (0, 0, s)) = fderiv ℝ f q.1 := by
    rw [← fderiv_comp_add_right, funext hfg, fderiv_add_const]
  show (g (q.1 + (0, 0, s)), fderiv ℝ g (q.1 + (0, 0, s)) q.2) = _
  rw [hfg, hd]
  rfl

/-- The heights of the points of a tangle. -/
theorem height_mem_of_mem_sets {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ D.toTangleB.orientedCarrier ∨ q ∈ D.framing) :
    q.1.2.2 ∈ Icc 0 D.height := by
  rcases hq with hq | hq
  · exact D.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq
  · exact D.toTangleB.snd_snd_mem_Icc_of_mem_carrier (D.fst_mem_carrier_of_mem_framing hq)

variable {V : FramedTangleB a₁ c₁} {A : FramedTangleB a₂ c₂} {P : FramedTangleB a c}

/-- A tangle is free of the shell when its upper factor is. -/
theorem free_of_upper (hP : V.IsProduct A P) (hlo : 2 * h < z₀)
    (hV : ∀ p ∈ V.carrier, p ∉ ringZone x₀ r z₀ h) :
    ∀ p ∈ P.carrier, p ∉ ringZone x₀ r (z₀ + A.height) h := by
  intro p hp hz
  have hp' : p ∈ P.toTangleB.carrier := hp
  rw [hP.1.carrier_eq] at hp'
  rcases hp' with hA | ⟨p', hV', rfl⟩
  · have h1 := (A.toTangleB.snd_snd_mem_Icc_of_mem_carrier hA).2
    have h2 := (abs_le.1 hz.2.2).1
    linarith
  · refine hV p' hV' ?_
    simpa [ringZone, add_sub_add_right_eq_sub] using hz

/-- A tangle is free of the shell when its lower factor is. -/
theorem free_of_lower (hP : V.IsProduct A P) (hhi : z₀ + 2 * h < A.height)
    (hA : ∀ p ∈ A.carrier, p ∉ ringZone x₀ r z₀ h) :
    ∀ p ∈ P.carrier, p ∉ ringZone x₀ r z₀ h := by
  intro p hp hz
  have hp' : p ∈ P.toTangleB.carrier := hp
  rw [hP.1.carrier_eq] at hp'
  rcases hp' with hp' | ⟨p', hV', rfl⟩
  · exact hA _ hp' hz
  · have h1 := (V.toTangleB.snd_snd_mem_Icc_of_mem_carrier hV').1
    have h2 := (abs_le.1 hz.2.2).2
    simp only [Prod.snd_add] at h2
    linarith

/-- The shell fits in a product when it fits in the upper factor. -/
theorem ringFits_of_upper (hP : V.IsProduct A P) (hfit : RingFits V.toTangleB x₀ r z₀ h) :
    RingFits P.toTangleB x₀ r (z₀ + A.height) h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfit
  have hA := A.height_pos
  have hw := hP.1.width_left
  have hh := hP.1.height_eq
  exact ⟨h1, h2, h3, by linarith, h5, by linarith, by linarith⟩

/-- The shell fits in a product when it fits in the lower factor. -/
theorem ringFits_of_lower (hP : V.IsProduct A P) (hfit : RingFits A.toTangleB x₀ r z₀ h) :
    RingFits P.toTangleB x₀ r z₀ h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfit
  have hV := V.height_pos
  have hw := hP.1.width_right
  have hh := hP.1.height_eq
  exact ⟨h1, h2, h3, by linarith, h5, h6, by linarith⟩

/-- The tangles of the pair in the upper factor give those of the product. -/
theorem isProduct_pair_upper (hε : ε = 1 ∨ ε = -1) (hP : V.IsProduct A P)
    (hfit : RingFits V.toTangleB x₀ r z₀ h) (hfree : ∀ p ∈ V.carrier, p ∉ ringZone x₀ r z₀ h)
    (hfit' : RingFits P.toTangleB x₀ r (z₀ + A.height) h)
    (hfree' : ∀ p ∈ P.carrier, p ∉ ringZone x₀ r (z₀ + A.height) h)
    {V' : FramedTangleB a₁ c₁} {P' : FramedTangleB a c}
    (hV' : IsImageUnder (ringTwist x₀ r z₀ h (-ε)) V V')
    (hP' : IsImageUnder (ringTwist x₀ r (z₀ + A.height) h (-ε)) P P') :
    ((withRing V ε hfit hfree).reverse (fun _ => false)
        fun l => decide (l = 0 ∧ ε = -1)).IsProduct A
      ((withRing P ε hfit' hfree').reverse (fun _ => false) fun l => decide (l = 0 ∧ ε = -1)) ∧
      V'.IsProduct A P' := by
  have hr := hfit.radius_pos
  have hh := hfit.half_pos
  have hlo := hfit.below
  constructor
  · refine isProduct_replace_upper hP rfl rfl rfl rfl (fun q hq => ?_) ?_ ?_
    · rw [orientedCarrier_reverse_withRing hε]
      refine or_iff_left ?_
      rintro ⟨t, k, -, rfl⟩
      simp only [ringPoint] at hq
      linarith
    · rw [orientedCarrier_reverse_withRing hε, orientedCarrier_reverse_withRing hε,
        hP.1.orientedCarrier_eq_union, image_union, union_assoc]
      congr 2
      ext q
      constructor
      · rintro ⟨t, k, hk, rfl⟩
        exact ⟨_, ⟨t, k, hk, rfl⟩, by simp [ringPoint]⟩
      · rintro ⟨_, ⟨t, k, hk, rfl⟩, rfl⟩
        exact ⟨t, k, hk, by simp [ringPoint]⟩
    · rw [framing_reverse_withRing, framing_reverse_withRing, hP.2, image_union, union_assoc]
      congr 2
      ext q
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, by simp [ringPoint]⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, by simp [ringPoint]⟩
  · obtain ⟨oV, fV⟩ := sets_of_isImageUnder hh hfree hV'
    obtain ⟨oP, fP⟩ := sets_of_isImageUnder hh hfree' hP'
    have hid : ∀ q, q ∈ A.toTangleB.orientedCarrier ∨ q ∈ A.framing →
        twistTangent x₀ r (z₀ + A.height) h (-ε) q = q := fun q hq => by
      refine (twistTangent_band hh q).2 (lt_abs.2 (Or.inr ?_))
      linarith [(height_mem_of_mem_sets hq).2]
    refine isProduct_replace_upper hP hV'.size_eq.1 hV'.size_eq.2 hP'.size_eq.1 hP'.size_eq.2
      (fun q hq => ?_) ?_ ?_
    · have key : ∀ q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q'.1.2.2 = 0 →
          twistTangent x₀ r z₀ h (-ε) q' = q' := fun q' hq' =>
        (twistTangent_band hh q').2 (lt_abs.2 (Or.inr (by linarith)))
      rw [oV]
      constructor
      · rintro ⟨q', hq', rfl⟩
        rw [(twistTangent_band hh q').1] at hq
        rwa [key q' hq]
      · exact fun hq' => ⟨q, hq', key q hq⟩
    · rw [oP, oV, hP.1.orientedCarrier_eq_union, image_union, image_image, image_image,
        image_congr fun q hq => hid q (Or.inl hq), image_id']
      exact congrArg _ (image_congr fun q _ => twistTangent_shift _ q)
    · rw [fP, fV, hP.2, image_union, image_image, image_image,
        image_congr fun q hq => hid q (Or.inr hq), image_id']
      exact congrArg _ (image_congr fun q _ => twistTangent_shift _ q)

/-- The tangles of the pair in the lower factor give those of the product. -/
theorem isProduct_pair_lower (hε : ε = 1 ∨ ε = -1) (hP : V.IsProduct A P)
    (hfit : RingFits A.toTangleB x₀ r z₀ h) (hfree : ∀ p ∈ A.carrier, p ∉ ringZone x₀ r z₀ h)
    (hfit' : RingFits P.toTangleB x₀ r z₀ h)
    (hfree' : ∀ p ∈ P.carrier, p ∉ ringZone x₀ r z₀ h)
    {A' : FramedTangleB a₂ c₂} {P' : FramedTangleB a c}
    (hA' : IsImageUnder (ringTwist x₀ r z₀ h (-ε)) A A')
    (hP' : IsImageUnder (ringTwist x₀ r z₀ h (-ε)) P P') :
    V.IsProduct ((withRing A ε hfit hfree).reverse (fun _ => false)
        fun l => decide (l = 0 ∧ ε = -1))
      ((withRing P ε hfit' hfree').reverse (fun _ => false) fun l => decide (l = 0 ∧ ε = -1)) ∧
      V.IsProduct A' P' := by
  have hr := hfit.radius_pos
  have hh := hfit.half_pos
  have hhi := hfit.above
  constructor
  · refine isProduct_replace_lower hP rfl rfl rfl rfl (fun q hq => ?_) ?_ ?_
    · rw [orientedCarrier_reverse_withRing hε]
      refine or_iff_left ?_
      rintro ⟨t, k, -, rfl⟩
      simp only [ringPoint] at hq
      linarith
    · rw [orientedCarrier_reverse_withRing hε, orientedCarrier_reverse_withRing hε,
        hP.1.orientedCarrier_eq_union, union_right_comm]
    · rw [framing_reverse_withRing, framing_reverse_withRing, hP.2, union_right_comm]
  · obtain ⟨oA, fA⟩ := sets_of_isImageUnder hh hfree hA'
    obtain ⟨oP, fP⟩ := sets_of_isImageUnder hh hfree' hP'
    have hid : ∀ q, q ∈ V.toTangleB.orientedCarrier ∨ q ∈ V.framing →
        twistTangent x₀ r z₀ h (-ε) (q.1 + (0, 0, A.height), q.2) =
          (q.1 + (0, 0, A.height), q.2) := fun q hq => by
      refine (twistTangent_band hh _).2 (lt_abs.2 (Or.inl ?_))
      show h < q.1.2.2 + A.height - z₀
      linarith [(height_mem_of_mem_sets hq).1]
    refine isProduct_replace_lower hP hA'.size_eq.1 hA'.size_eq.2 hP'.size_eq.1 hP'.size_eq.2
      (fun q hq => ?_) ?_ ?_
    · have key : ∀ q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q'.1.2.2 = A.height →
          twistTangent x₀ r z₀ h (-ε) q' = q' := fun q' hq' =>
        (twistTangent_band hh q').2 (lt_abs.2 (Or.inl (by linarith)))
      rw [oA]
      constructor
      · rintro ⟨q', hq', rfl⟩
        rw [(twistTangent_band hh q').1] at hq
        rwa [key q' hq]
      · exact fun hq' => ⟨q, hq', key q hq⟩
    · rw [oP, oA, hP.1.orientedCarrier_eq_union, image_union, image_image]
      exact congrArg _ (image_congr fun q hq => hid q (Or.inl hq))
    · rw [fP, fA, hP.2, image_union, image_image]
      exact congrArg _ (image_congr fun q hq => hid q (Or.inr hq))

/-- The image of a vertical strand through the disc. -/
theorem image_twistTangent_cable (hh : 0 < h) {H X : ℝ} (hX : |X - x₀| < r) (s : Bool) :
    twistTangent x₀ r z₀ h n '' Curve.graphRays H (fun _ => (X, 0)) s =
        Curve.graphRays H (Curve.spunPath x₀ X (twistPhase n z₀ h)) s ∧
      twistTangent x₀ r z₀ h n '' Curve.graphFrames H (fun _ => (X, 0)) (fun _ => 0) =
        Curve.graphFrames H (Curve.spunPath x₀ X (twistPhase n z₀ h)) (twistPhase n z₀ h) := by
  have key := fun z => twist_cable_point (z₀ := z₀) hh n hX z
  have hray : ∀ z k : ℝ,
      twistTangent x₀ r z₀ h n ((X, 0, z), (if s then -k else k) •
        ((deriv (fun _ : ℝ => (X, (0 : ℝ))) z).1, (deriv (fun _ : ℝ => (X, (0 : ℝ))) z).2,
          (1 : ℝ))) =
      (((Curve.spunPath x₀ X (twistPhase n z₀ h) z).1,
        (Curve.spunPath x₀ X (twistPhase n z₀ h) z).2, z), (if s then -k else k) •
        ((deriv (Curve.spunPath x₀ X (twistPhase n z₀ h)) z).1,
          (deriv (Curve.spunPath x₀ X (twistPhase n z₀ h)) z).2, (1 : ℝ))) := fun z k => by
    simp only [twistTangent, deriv_const, Prod.fst_zero, Prod.snd_zero, map_smul]
    rw [(key z).1, (key z).2.1]
  have hfrm : ∀ z : ℝ,
      twistTangent x₀ r z₀ h n ((X, 0, z), (sin (0 : ℝ), -cos (0 : ℝ), (0 : ℝ))) =
      (((Curve.spunPath x₀ X (twistPhase n z₀ h) z).1,
        (Curve.spunPath x₀ X (twistPhase n z₀ h) z).2, z),
        (sin (twistPhase n z₀ h z), -cos (twistPhase n z₀ h z), (0 : ℝ))) := fun z => by
    simp only [twistTangent, sin_zero, cos_zero]
    rw [(key z).1, (key z).2.2]
  constructor <;> ext q <;> constructor
  · rintro ⟨_, ⟨z, hz, k, hk, rfl⟩, rfl⟩
    exact ⟨z, hz, k, hk, hray z k⟩
  · rintro ⟨z, hz, k, hk, rfl⟩
    exact ⟨_, ⟨z, hz, k, hk, rfl⟩, hray z k⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, hfrm z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hfrm z⟩

/-- The image of a vertical strand beside the disc. -/
theorem image_twistTangent_side (hr : 0 < r) {X : ℝ} (hX : x₀ + r < X)
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (hS : ∀ q ∈ S, q.1.1 = X) :
    twistTangent x₀ r z₀ h n '' S = S := by
  refine (image_congr fun q hq => ?_).trans (image_id' S)
  obtain ⟨e1, e2⟩ := twist_side_point (z₀ := z₀) (h := h) (p := q.1) hr n
    (by rw [hS q hq]; exact hX)
  simp [twistTangent, e1, e2]

/-- A braid of constant strands has straight ends. -/
theorem hasStraightEnds_constBraid {W H : ℝ} {m : ℕ} {x : Fin m → ℝ}
    (bV : TangleB.IsGraphBraid W H fun i _ => (x i, (0 : ℝ))) (s : Fin m → Bool) :
    (bV.tangle s).HasStraightEnds := by
  intro i
  have he : ∀ t, (bV.tangle s).arc i t = (x i, 0, H * if s i then 1 - t else t) :=
    fun t => bV.arc_apply (s i) i t
  have hd : ∀ t, deriv ((bV.tangle s).arc i) t = (0, 0, if s i then -H else H) := fun t => by
    rw [bV.tangle_arc, bV.deriv_arc, deriv_const]
    cases s i <;> simp
  refine ⟨⟨1, one_pos, fun t _ => ⟨?_, ?_⟩⟩, by rw [hd, hd]⟩ <;>
    (rw [he, he, hd]; cases s i <;> simp <;> ring)

/-- A union over the members of two lists. -/
theorem biUnion_mem_append {α β : Type*} (l l' : List α) (F : α → Set β) :
    ⋃ x ∈ l ++ l', F x = (⋃ x ∈ l, F x) ∪ ⋃ x ∈ l', F x := by
  simp only [List.mem_append, iUnion_or, iUnion_union_distrib]

/-- A product with straight ends of factors with vertical ends has vertical ends. -/
theorem hasVerticalEnds_of_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (hP : T₁.IsProduct T₂ T) (hs : T.toTangleB.HasStraightEnds)
    (h₁ : T₁.toTangleB.HasVerticalEnds) (h₂ : T₂.toTangleB.HasVerticalEnds) :
    T.toTangleB.HasVerticalEnds := by
  refine hs.hasVerticalEnds fun i => ?_
  have key : ∀ {a' c' : ℕ} (X : TangleB a' c'), X.HasVerticalEnds → ∀ {p v : ℝ × ℝ × ℝ},
      p.2.2 = 0 ∨ p.2.2 = X.height → (p, v) ∈ X.orientedCarrier → v.1 = 0 ∧ v.2.1 = 0 := by
    intro a' c' X hX p v hz hm
    obtain ⟨l, t, ht, -, k, -, rfl⟩ := (X.mem_orientedCarrier_face_iff hz).1 hm
    obtain ⟨⟨e0, e0'⟩, e1, e1'⟩ := hX.deriv_ends l
    rcases ht with rfl | rfl <;> simp [*]
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ TangleB.endLines T.width T.height →
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0 := fun t ht hl => by
    obtain ⟨-, -, hy, hz⟩ := hl
    have hm := T.toTangleB.mem_orientedCarrier_arc i ht (k := 1) one_pos
    rw [one_smul, show T.arc i t = ((T.arc i t).1, 0, (T.arc i t).2.2) from
      Prod.ext rfl (Prod.ext hy rfl)] at hm
    rcases hz with hz | hz <;> rw [hz] at hm
    · exact key T₂.toTangleB h₂ (Or.inl rfl) ((hP.1.bottom_iff _ _).1 hm)
    · exact key T₁.toTangleB h₁ (Or.inr rfl) ((hP.1.top_iff _ _).1 hm)
  exact ⟨hend 0 ⟨le_rfl, zero_le_one⟩ (T.arc_zero_mem i),
    hend 1 ⟨zero_le_one, le_rfl⟩ (T.arc_one_mem i)⟩

/-- The pair of a morphism through strands of given abscissas. -/
theorem exists_pair_of_lists (hε : ε = 1 ∨ ε = -1) {cable Rc : List (ℝ × Bool)}
    (hsort : (cable ++ Rc).Pairwise fun q q' => q.1 < q'.1)
    (hC : ∀ q ∈ cable, |q.1 - 1| < 1 / 4) (hRc : ∀ q ∈ Rc, 2 ≤ q.1) {v u : List Bool}
    (L : ofList v ⟶ ofList (cable.map Prod.snd) ⊗ ofList (Rc.map Prod.snd))
    (U : ofList (cable.map Prod.snd) ⊗ ofList (Rc.map Prod.snd) ⟶ ofList u) :
    ∃ (a c : ℕ) (D D' : FramedTangleB a c) (z₀ : ℝ)
      (hfit : RingFits D.toTangleB 1 (1 / 2) z₀ (1 / 8))
      (hfree : ∀ p ∈ D.carrier, p ∉ ringZone 1 (1 / 2) z₀ (1 / 8)),
      D.toTangleB.HasVerticalEnds ∧ D.HasBlackboardEnds ∧
      IsImageUnder (ringTwist 1 (1 / 2) z₀ (1 / 8) (-ε)) D D' ∧
      (FramedHom.stacking.real (L ≫ twistedCircle ε (cable.map Prod.snd) ▷
          ofList (Rc.map Prod.snd) ≫ U)).IsClassOf
        ((withRing D ε hfit hfree).reverse (fun _ => false)
          fun l => decide (l = 0 ∧ ε = -1)) ∧
      (FramedHom.stacking.real (L ≫ U)).IsClassOf D' := by
  obtain ⟨W, hW, hW'⟩ : ∃ W : ℝ, (∀ q ∈ cable ++ Rc, q.1 < W) ∧ 2 ≤ W := by
    obtain ⟨B, hB⟩ := ((cable ++ Rc).finite_toSet.image Prod.fst).bddAbove
    exact ⟨max (B + 1) 2, fun q hq => lt_max_of_lt_left
      (lt_of_le_of_lt (hB ⟨q, hq, rfl⟩) (lt_add_one B)), le_max_right _ _⟩
  have hpos : ∀ q ∈ cable ++ Rc, 0 < q.1 := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · linarith [(abs_lt.1 (hC q hq)).1]
    · linarith [hRc q hq]
  have hlt := List.pairwise_iff_get.1 hsort
  have bV : TangleB.IsGraphBraid W 1
      fun (i : Fin (cable ++ Rc).length) (_ : ℝ) => (((cable ++ Rc).get i).1, (0 : ℝ)) :=
    { width_pos := by linarith
      height_pos := one_pos
      contDiff := fun _ => contDiff_const
      mem := fun i _ _ => ⟨hpos _ (List.get_mem _ i), hW _ (List.get_mem _ i),
        by norm_num, by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i j _ _ e => by
        have e' : ((cable ++ Rc).get i).1 = ((cable ++ Rc).get j).1 := (Prod.mk.inj e).1
        by_contra hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact (hlt i j h).ne e'
        · exact (hlt j i h).ne' e' }
  set V := FramedTangleB.graphBraid bV (TangleB.isGraphFraming_zero 1)
    fun i => ((cable ++ Rc).get i).2 with hVdef
  have hVoc : V.toTangleB.orientedCarrier =
      ⋃ b ∈ cable ++ Rc, Curve.graphRays 1 (fun _ => (b.1, 0)) b.2 := by
    rw [TangleB.biUnion_mem_list_eq_iUnion_get]
    exact bV.orientedCarrier_tangle _
  have hVfr : V.framing =
      ⋃ b ∈ cable ++ Rc, Curve.graphFrames 1 (fun _ => (b.1, 0)) fun _ => 0 := by
    rw [TangleB.biUnion_mem_list_eq_iUnion_get]
    exact FramedTangleB.framing_graphBraid bV _ _
  have hbot : V.botWord = cable.map Prod.snd ++ Rc.map Prod.snd := by
    rw [← List.map_append]
    exact (bV.botWord_tangle_ofFn _ hlt).trans ((List.map_ofFn (g := Prod.snd)).symm.trans
      (congrArg (List.map Prod.snd) (List.ofFn_get _)))
  have htop : V.topWord = cable.map Prod.snd ++ Rc.map Prod.snd := by
    refine (TangleB.FramedHom.isClassOf_strands_of_forall_mem_orientedCarrier
      (FramedTangleB.graphBraid_isBlackboard bV _) fun q hq => ?_).1.2.trans hbot
    rw [hVoc] at hq
    simp only [mem_iUnion] at hq
    obtain ⟨b, -, z, -, κ, -, rfl⟩ := hq
    cases b.2 <;> simp
  have hVs : V.toTangleB.HasStraightEnds := hasStraightEnds_constBraid bV _
  have hVv : V.toTangleB.HasVerticalEnds :=
    bV.hasVerticalEnds_tangle _ one_pos (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hVb : V.HasBlackboardEnds := (FramedTangleB.graphBraid_isBlackboard bV _).hasBlackboardEnds
  have hfitV : RingFits V.toTangleB 1 (1 / 2) (1 / 2) (1 / 8) :=
    ⟨by norm_num, by norm_num, by norm_num,
      (by linarith : 1 + 4 * (1 / 2 : ℝ) / 3 < W),
      by norm_num, by norm_num, (by norm_num : (1 / 2 : ℝ) + 2 * (1 / 8) < 1)⟩
  have hfreeV : ∀ p ∈ V.carrier, p ∉ ringZone 1 (1 / 2) (1 / 2) (1 / 8) := by
    intro p hp hz
    obtain ⟨i, z, -, rfl⟩ := (bV.mem_carrier_tangle _).1 hp
    rcases List.mem_append.1 (List.get_mem (cable ++ Rc) i) with hi | hi
    · have h1 := hz.1
      have h2 := abs_lt.1 (hC _ hi)
      simp only at h1
      nlinarith
    · have h1 := hz.2.1
      have h2 := hRc _ hi
      simp only at h1
      nlinarith
  -- the middle layer
  obtain ⟨V', hV'⟩ := exists_twisted hfitV hfreeV (-ε)
  have hmem : ∀ {b}, b ∈ Rc → ∀ {q}, q ∈ Curve.graphRays 1 (fun _ => (b.1, 0)) b.2 ∨
      q ∈ Curve.graphFrames 1 (fun _ => (b.1, 0)) (fun _ => 0) → q.1.1 = b.1 := by
    rintro b - q (⟨z, -, k, -, rfl⟩ | ⟨z, -, rfl⟩) <;> rfl
  have cR := isClassOf_encircled
    (X := (withRing V ε hfitV hfreeV).reverse (fun _ => false)
      fun l => decide (l = 0 ∧ ε = -1))
    (x₀ := 1) (r := 1 / 2) (d := 6 * (1 / 8)) (H := 1) hε hsort
    (fun q hq => (hC q hq).trans (by norm_num))
    (fun q hq => ⟨by linarith [hRc q hq], hW q (List.mem_append_right _ hq)⟩)
    (by norm_num) (by norm_num) (by norm_num) (by show (1 : ℝ) + 1 / 2 < W; linarith)
    (by norm_num) one_pos rfl
    (by rw [orientedCarrier_reverse_withRing hε, hVoc, union_comm])
    (by rw [framing_reverse_withRing, hVfr, union_comm])
  obtain ⟨oV, fV⟩ := sets_of_isImageUnder (by norm_num) hfreeV hV'
  have hVw : V'.width = W := hV'.size_eq.1
  have hφ0 : twistPhase (-ε) (1 / 2) (1 / 8) 0 = 0 := by
    rw [twistPhase, smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have hφ1 : twistPhase (-ε) (1 / 2) (1 / 8) 1 = ((-ε : ℤ) : ℝ) * (2 * π) := by
    rw [twistPhase, smoothTransition.one_of_one_le (by norm_num)]
    ring
  have cT := FramedHom.isClassOf_tensor_twistWordAut_zpow_of_sets (X := V') (Lc := [])
    (cable := cable) (Rc := Rc) (x₀ := 1) (R := 1 / 2) (H := 1)
    (φ := twistPhase (-ε) (1 / 2) (1 / 8)) (k := -ε) hsort (by simp)
    (fun q hq => (hC q hq).trans (by norm_num))
    (fun q hq => ⟨by linarith [hRc q hq], hVw ▸ hW q (List.mem_append_right _ hq)⟩)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hVw]; linarith) one_pos hV'.size_eq.2
    (contDiff_twistPhase _ _ _) hφ0 hφ1
    (by
      rw [oV, hVoc, image_iUnion₂, List.nil_append, biUnion_mem_append, union_comm]
      refine congrArg₂ _ (iUnion₂_congr fun b hb => ?_) (iUnion₂_congr fun b hb => ?_)
      · exact image_twistTangent_side (by norm_num) (by linarith [hRc b hb])
          fun q hq => hmem hb (Or.inl hq)
      · exact (image_twistTangent_cable (by norm_num)
          ((hC b hb).trans (by norm_num)) _).1)
    (by
      rw [fV, hVfr, image_iUnion₂, List.nil_append, biUnion_mem_append, union_comm]
      refine congrArg₂ _ (iUnion₂_congr fun b hb => ?_) (iUnion₂_congr fun b hb => ?_)
      · exact image_twistTangent_side (by norm_num) (by linarith [hRc b hb])
          fun q hq => hmem hb (Or.inr hq)
      · exact (image_twistTangent_cable (by norm_num)
          ((hC b hb).trans (by norm_num)) b.2).2)
  rw [List.map_nil, TangleB.FramedHom.stacking.strands_nil_tensor] at cT
  -- the layers below and above
  obtain ⟨_, _, A₀, hA₀⟩ := TangleB.FramedHom.exists_isClassOf (FramedHom.stacking.real
    (L ≫ (twistWordAut (cable.map Prod.snd) ^ ε).hom ▷ ofList (Rc.map Prod.snd)))
  obtain ⟨_, _, B₀, hB₀⟩ := TangleB.FramedHom.exists_isClassOf (FramedHom.stacking.real U)
  obtain ⟨A, _, _, P, iA, -, ⟨-, hAv, -⟩, hP, hPs, hPb⟩ :=
    FramedTangleB.exists_isotopic_isProduct_lower
    (T₁ := V) (T₂ := A₀) (hbot.trans hA₀.1.2.symm) hVs hVv hVb
  obtain ⟨B, _, _, Q, iB, -, ⟨hBs, hBv, hBb⟩, hQ, -, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct_upper
      (T₁ := B₀) (T₂ := V) (hB₀.1.1.trans htop.symm) hVs hVv hVb
  obtain ⟨_, _, D, hDs, hDb, hD⟩ := FramedTangleB.exists_isProduct (T₁ := B) (T₂ := P)
    (hQ.1.width_eq.trans hP.1.width_left.symm)
    (fun x v => (hQ.1.ends_iff x v).trans (hP.1.top_iff x v).symm) hBs hPs hBb hPb
  have hfitP := ringFits_of_upper hP hfitV
  have hfreeP := free_of_upper hP hfitV.below hfreeV
  have hfitD := ringFits_of_lower hD hfitP
  have hfreeD := free_of_lower hD hfitP.above hfreeP
  obtain ⟨P', hP'⟩ := exists_twisted hfitP hfreeP (-ε)
  obtain ⟨D', hD'⟩ := exists_twisted hfitD hfreeD (-ε)
  obtain ⟨pR, pT⟩ := isProduct_pair_upper hε hP hfitV hfreeV hfitP hfreeP hV' hP'
  obtain ⟨qR, qT⟩ := isProduct_pair_lower hε hD hfitP hfreeP hfitD hfreeD hP' hD'
  have hθ : (twistWordAut (cable.map Prod.snd) ^ ε).hom ≫
      (twistWordAut (cable.map Prod.snd) ^ (-ε)).hom = 𝟙 _ := by
    rw [zpow_neg]
    exact Iso.hom_inv_id _
  have cA := hA₀.of_freeEndIsotopic iA.freeEndIsotopic
  have cB := hB₀.of_freeEndIsotopic iB.freeEndIsotopic
  refine ⟨_, _, D, D', _, hfitD, hfreeD, hasVerticalEnds_of_isProduct hD hDs hBv
    (hasVerticalEnds_of_isProduct hP hPs hVv hAv), hDb, hD', ?_, ?_⟩
  · have c := FramedHom.stacking.isClassOf_comp
      (FramedHom.stacking.isClassOf_comp cA cR pR) cB qR
    have e : L ≫ twistedCircle ε (cable.map Prod.snd) ▷ ofList (Rc.map Prod.snd) ≫ U =
        ((L ≫ (twistWordAut (cable.map Prod.snd) ^ ε).hom ▷ ofList (Rc.map Prod.snd)) ≫
          ((twistWordAut (cable.map Prod.snd) ^ (-ε)).hom ≫
            twistedCircle ε (cable.map Prod.snd)) ▷ ofList (Rc.map Prod.snd)) ≫ U := by
      simp only [Category.assoc, comp_whiskerRight]
      rw [← comp_whiskerRight_assoc, hθ, id_whiskerRight, Category.id_comp]
    refine (congrArg (fun f => FramedHom.IsClassOf f _) ?_).mp c
    rw [congrArg FramedHom.stacking.real e]
    exact ((FramedHom.stacking.real_comp _ _).trans (congrArg (fun f => FramedHom.stacking.comp f
      (FramedHom.stacking.real U)) ((FramedHom.stacking.real_comp _ _).trans
        (congrArg (FramedHom.stacking.comp _) (FramedHom.stacking.real_whiskerRight _ _))))).symm
  · have c := FramedHom.stacking.isClassOf_comp
      (FramedHom.stacking.isClassOf_comp cA cT pT) cB qT
    have e : L ≫ U = ((L ≫ (twistWordAut (cable.map Prod.snd) ^ ε).hom ▷
          ofList (Rc.map Prod.snd)) ≫
        (twistWordAut (cable.map Prod.snd) ^ (-ε)).hom ▷ ofList (Rc.map Prod.snd)) ≫ U := by
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, hθ, id_whiskerRight, Category.id_comp]
    refine (congrArg (fun f => FramedHom.IsClassOf f _) ?_).mp c
    rw [congrArg FramedHom.stacking.real e]
    exact ((FramedHom.stacking.real_comp _ _).trans (congrArg (fun f => FramedHom.stacking.comp f
      (FramedHom.stacking.real U)) ((FramedHom.stacking.real_comp _ _).trans
        (congrArg (FramedHom.stacking.comp _) (FramedHom.stacking.real_whiskerRight _ _))))).symm

/-- **A blow down pair of a morphism.** -/
theorem exists_isClassOf_withRing_twisted (hε : ε = 1 ∨ ε = -1) {v w p u : List Bool}
    (L : ofList v ⟶ ofList w ⊗ ofList p) (U : ofList w ⊗ ofList p ⟶ ofList u) :
    ∃ (a c : ℕ) (D D' : FramedTangleB a c) (z₀ : ℝ)
      (hfit : RingFits D.toTangleB 1 (1 / 2) z₀ (1 / 8))
      (hfree : ∀ p ∈ D.carrier, p ∉ ringZone 1 (1 / 2) z₀ (1 / 8)),
      D.toTangleB.HasVerticalEnds ∧ D.HasBlackboardEnds ∧
      IsImageUnder (ringTwist 1 (1 / 2) z₀ (1 / 8) (-ε)) D D' ∧
      (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf
        ((withRing D ε hfit hfree).reverse (fun _ => false)
          fun l => decide (l = 0 ∧ ε = -1)) ∧
      (FramedHom.stacking.real (L ≫ U)).IsClassOf D' := by
  obtain ⟨cable, hw, hC, hsC⟩ : ∃ cable : List (ℝ × Bool), w = cable.map Prod.snd ∧
      (∀ q ∈ cable, |q.1 - 1| < 1 / 4) ∧ cable.Pairwise fun q q' => q.1 < q'.1 := by
    refine ⟨List.ofFn fun i : Fin w.length =>
      (3 / 4 + ((i : ℕ) + 1) / (2 * (w.length + 1) : ℝ), w[i]),
      by rw [List.map_ofFn]; exact List.ofFn_getElem.symm, fun q hq => ?_,
      List.pairwise_ofFn.2 fun i j hij => ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast i.2
      have h2 : (((i : ℕ) : ℝ) + 1) / (2 * (w.length + 1)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have h3 : 0 < (((i : ℕ) : ℝ) + 1) / (2 * ((w.length : ℝ) + 1)) := by positivity
      rw [abs_lt]
      constructor <;> linarith
    · have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      simp only [add_lt_add_iff_left]
      gcongr
  obtain ⟨Rc, hp, hR, hsR⟩ : ∃ Rc : List (ℝ × Bool), p = Rc.map Prod.snd ∧
      (∀ q ∈ Rc, 2 ≤ q.1) ∧ Rc.Pairwise fun q q' => q.1 < q'.1 := by
    refine ⟨List.ofFn fun i : Fin p.length => (2 + ((i : ℕ) : ℝ), p[i]),
      by rw [List.map_ofFn]; exact List.ofFn_getElem.symm, fun q hq => ?_,
      List.pairwise_ofFn.2 fun i j hij => ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · simpa using hij
  subst hw hp
  exact exists_pair_of_lists hε (List.pairwise_append.2 ⟨hsC, hsR, fun q hq q' hq' =>
    by linarith [(abs_lt.1 (hC q hq)).2, hR q' hq']⟩) hC hR L U

end StatementNotions.BlowDown

end
