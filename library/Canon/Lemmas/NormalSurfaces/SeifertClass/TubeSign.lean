/-
The sign of a tube against a product over the punctured disc.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# The sign of a tube against a product

Near one of the centres a Seifert fibration is a positive tube of type `(p, q)` and, off the
centre, a positive product over a part of a chart of the space of fibres.  One sign is then both
the winding of the rim of the tube about the centre and the degree of the coordinate of the
product along the fibres of the tube.  So the ends of a positive product over a punctured disc
all have one sense, when each is read with the positive direction of the fibres of its tube.

## Main results

* `NormalSurfaces.SeifertClass.isTube_discSlice`: small discs of a product are tubes.
* `NormalSurfaces.SeifertClass.exists_tubeSign`: the sign.
-/

open Set Filter Function Metric Manifold3
open scoped Manifold Topology ComplexConjugate unitInterval

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {J : ℂ → Quotient S.fibres} {K : Set ℂ} {E : ℂ × Circle → M}

omit [IsManifold (𝓡 3) 1 M] in
/-- A small disc of a product over `K` is a tube of type `(0, 1)`. -/
theorem isTube_discSlice (hEc : ContinuousOn E (K ×ˢ univ))
    (hEi : InjOn E (K ×ˢ univ)) (hEp : ∀ a : ℂ × Circle, a.1 ∈ K → S.fibreMk (E a) = J a.1)
    (hEs : ∀ x v, v ∈ K → S.fibreMk x = J v → ∃ u, E (v, u) = x) {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ball v ρ ⊆ K) : S.IsTube 0 1 fun b => E (discMap v ρ b.1, b.2) := by
  have hm : ∀ z, discMap v ρ z ∈ K := fun z => hK (discMap_mem_ball v hρ z)
  have hd := isOpenEmbedding_discMap v hρ
  refine ⟨isOpenEmbedding_of_injective (hEc.comp_continuous
    ((hd.continuous.comp continuous_fst).prodMk continuous_snd) fun b => ⟨hm b.1, mem_univ _⟩)
    fun a b h => ?_, isCoprime_zero_left.mpr (by simp), one_ne_zero, fun a x => ⟨fun hx => ?_, ?_⟩⟩
  · have h1 := hEi (show (discMap v ρ a.1, a.2) ∈ K ×ˢ univ from ⟨hm a.1, mem_univ _⟩)
      ⟨hm b.1, mem_univ _⟩ h
    exact Prod.ext (hd.injective (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  · obtain ⟨u, hu⟩ := hEs x _ (hm a.1) ((S.fibreMk_eq_iff.2 hx).symm.trans (hEp _ (hm a.1)))
    exact ⟨u * a.2⁻¹, by rw [← hu]; simp [tubeAct]⟩
  · rintro ⟨θ, rfl⟩
    refine S.fibreMk_eq_iff.1 ((hEp _ (hm a.1)).trans ?_)
    rw [hEp _ (hm (tubeAct 0 1 θ a).1)]
    simp [tubeAct]

/-- A small disc of a positive product is a positive tube. -/
theorem isPositiveAt_discSlice {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : IsPositiveAt o E (v, 1)) :
    IsPositiveAt o (fun b => E (discMap v ρ b.1, b.2)) (0, 1) := by
  have hd := isOpenEmbedding_discMap v hρ
  have hk : ∀ z, discMap v ρ z = v + ((ρ * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * z := fun z => rfl
  have hkpos : ∀ z : ℂ, 0 < ρ * (√(1 + ‖z‖ ^ 2))⁻¹ := fun z =>
    mul_pos hρ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  refine IsPositiveAt.comp_cover (ψ := E) (Z := fun b => (discMap v ρ b.1, b.2))
    (f := fun x => (discMap v ρ x.1 - v, x.2)) ?_ (by simp [discMap_zero]) ?_ ?_
  · simpa [discMap_zero] using h
  · filter_upwards with x
    simp [coverMap, discMap_zero]
  · let H : ℝ → ℂ × ℝ → ℂ × ℝ := fun s x =>
      (((((1 - s) * (ρ * (√(1 + ‖x.1‖ ^ 2))⁻¹) + s : ℝ) : ℂ)) * x.1, x.2)
    refine isOrientationPreservingAt_of_homotopy ?_ one_pos H ?_ ?_ ?_ ?_
    · exact (((hd.continuous.comp continuous_fst).sub continuous_const).prodMk
        continuous_snd).continuousAt
    · refine Continuous.continuousOn ?_
      have h2 : Continuous fun y : ℝ × ℂ × ℝ => (√(1 + ‖y.2.1‖ ^ 2))⁻¹ :=
        (by fun_prop : Continuous fun y : ℝ × ℂ × ℝ => √(1 + ‖y.2.1‖ ^ 2)).inv₀
          fun y => (Real.sqrt_pos.2 (by positivity)).ne'
      simp only [H]
      fun_prop
    · intro x _
      simp [H, hk]
    · intro x _
      simp [H]
    · intro s hs x hx h0
      simp only [H, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero,
        Complex.ofReal_eq_zero] at h0
      have hk' : 0 < (1 - s) * (ρ * (√(1 + ‖x.1‖ ^ 2))⁻¹) + s := by
        rcases eq_or_lt_of_le hs.1 with h2 | h2
        · simp [← h2, hkpos x.1]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hkpos _).le) h2
      exact hx.2 (Prod.ext (h0.1.resolve_left hk'.ne') h0.2)

omit [IsManifold (𝓡 3) 1 M] in
/-- A product over an open part of the chart is an open embedding. -/
theorem isOpenEmbedding_product (hK : IsOpen K) (hEc : ContinuousOn E (K ×ˢ univ))
    (hEi : InjOn E (K ×ˢ univ)) (hEp : ∀ a : ℂ × Circle, a.1 ∈ K → S.fibreMk (E a) = J a.1)
    (hEs : ∀ x v, v ∈ K → S.fibreMk x = J v → ∃ u, E (v, u) = x) :
    Topology.IsOpenEmbedding fun a : ↥(K ×ˢ (univ : Set Circle)) => E a := by
  let e : ↥(K ×ˢ (univ : Set Circle)) → M := fun a => E a
  refine .of_continuous_injective_isOpenMap hEc.domRestrict
    (fun a b hab => Subtype.ext (hEi a.2 b.2 hab)) ?_
  refine IsOpenMap.of_nhds_le fun a s hs => ?_
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK _ a.2.1
  have hd' := isTube_discSlice hEc hEi hEp hEs hρ hρK
  have hm : Continuous fun b : ℂ × Circle => (⟨(discMap (a : ℂ × Circle).1 ρ b.1, b.2),
      hρK (discMap_mem_ball _ hρ _), mem_univ _⟩ : ↥(K ×ˢ (univ : Set Circle))) :=
    (((isOpenEmbedding_discMap _ hρ).continuous.comp continuous_fst).prodMk
      continuous_snd).subtype_mk _
  have h1 := hm.continuousAt.preimage_mem_nhds (x := ((0 : ℂ), (a : ℂ × Circle).2))
    (t := e ⁻¹' s) (by simpa [discMap_zero] using hs)
  have h2 := hd'.isOpenEmbedding.isOpenMap.image_mem_nhds h1
  simp only [discMap_zero] at h2
  refine mem_of_superset h2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hb

/-- The winding of the rim about the centre is the sign of the coordinate at the centre. -/
theorem winding_dir_sub_eq {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hG : ContinuousOn G (closedBall 0 R)) (hGi : InjOn G (closedBall 0 R)) {d : ℤ}
    (hd : (d = 1 ∧ IsOrientationPreservingAt G 0) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) 0)) :
    Circle.winding (fun v => Jordan.dir (G v - G 0)) 0 R = d := by
  have h0R : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hball : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  have hne : ∀ v ∈ closedBall (0 : ℂ) R \ {0}, G v - G 0 ≠ 0 := fun v hv hz =>
    hv.2 (hGi hv.1 h0R (sub_eq_zero.1 hz))
  obtain ⟨ρ, hρ, hcomp⟩ := Circle.exists_winding_comp_eq
    (g := fun z => Jordan.dir (z - G 0)) (G := G) (x := 0) (d := d) one_pos
    (Jordan.continuousOn_dir.comp (continuous_id.sub continuous_const).continuousOn
      fun z hz => sub_ne_zero.2 hz.2)
    (eventually_of_mem (ball_mem_nhds 0 hR) fun v hv =>
      hG.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hv) hball)) hd
  have hc : ContinuousOn (fun v => Jordan.dir (G v - G 0)) (closedBall 0 R \ {0}) :=
    Jordan.continuousOn_dir.comp ((hG.mono sdiff_subset).sub continuousOn_const) hne
  have hr : 0 < min ρ R := lt_min hρ hR
  rw [← Circle.winding_eq_of_continuousOn_annulus hr.le (min_le_right _ _)
    (hc.mono fun v hv => ⟨hv.1, fun h1 => hv.2 ((mem_singleton_iff.1 h1).symm ▸
      mem_ball_self hr)⟩), (hcomp _ ⟨hr, min_le_left _ _⟩).2]
  have h1 : ∀ u : Circle, Jordan.dir (G 0 + ((1 : ℝ) : ℂ) * u - G 0) = u := fun u => by
    rw [add_sub_cancel_left, Jordan.dir_ofReal_mul one_pos]
  rw [Circle.winding_eq_degree zero_le_one (g := fun z => Jordan.dir (z - G 0))
    (Jordan.continuousOn_dir.comp (continuous_id.sub continuous_const).continuousOn
      fun z hz => sub_ne_zero.2 (ne_of_mem_sphere hz one_ne_zero))]
  rw [show (⟨fun u : Circle => Jordan.dir (G 0 + ((1 : ℝ) : ℂ) * u - G 0), _⟩ :
    C(Circle, Circle)) = ContinuousMap.id Circle from ContinuousMap.ext h1, Circle.degree_id,
    mul_one]

variable {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} {j : ℂ → Quotient S.fibres}

/-- Along a fibre of the tube where the coordinate `G` has a sign, the coordinate of the product
has that sign as its degree. -/
theorem degree_eq_sign (h : S.IsTubeChart p q φ j) (hpos : IsPositiveAt o φ (0, 1))
    (hK : IsOpen K) (hEc : ContinuousOn E (K ×ˢ univ))
    (hEi : InjOn E (K ×ˢ univ)) (hEp : ∀ a : ℂ × Circle, a.1 ∈ K → S.fibreMk (E a) = J a.1)
    (hEs : ∀ x v, v ∈ K → S.fibreMk x = J v → ∃ u, E (v, u) = x)
    (hEpos : ∀ a : ℂ × Circle, a.1 ∈ K → IsPositiveAt o E a)
    {R : ℝ} {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 R))
    (hGJ : ∀ v ∈ closedBall 0 R, J (G v) = j v) {a₀ : ℂ × Circle}
    (hv₀R : tubeProj p q a₀ ∈ ball (0 : ℂ) R) (ha₀ : a₀.1 ≠ 0)
    (hv₀K : G (tubeProj p q a₀) ∈ K) {d : ℤ}
    (hdv : (d = 1 ∧ IsOrientationPreservingAt G (tubeProj p q a₀)) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) (tubeProj p q a₀)))
    {g₀ : C(Circle, Circle)}
    (hg₀ : ∀ θ, E (G (tubeProj p q a₀), g₀ θ) = φ (tubeAct p q θ a₀)) :
    Circle.degree g₀ = d := by
  have hball : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  set v₀ := tubeProj p q a₀ with hv₀
  obtain ⟨r, hr, hχ, hχp, hPc, hPi, hP⟩ := h.isTube.exists_offCore hpos ha₀
  set P : ℂ → ℂ := fun v => tubeProj p q (discMap a₀.1 r v, a₀.2) with hPdef
  have hP0 : P 0 = v₀ := by simp [P, discMap_zero, v₀]
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK _ hv₀K
  have hD := isOpenEmbedding_discMap (G v₀) hρ
  obtain ⟨k, hk0, hkc, hDk, -⟩ := Complex.exists_local_inverse_of_continuousOn_of_injOn
    isOpen_univ hD.continuous.continuousOn hD.injective.injOn (mem_univ (0 : ℂ))
  rw [discMap_zero] at hk0 hkc hDk
  obtain ⟨N, hN, hNo, hbN⟩ := _root_.eventually_nhds_iff.1 (hkc.and hDk)
  set U : Set ℂ := P ⁻¹' (ball 0 R ∩ G ⁻¹' N) with hU
  have hUo : IsOpen U :=
    ((hG.mono hball).isOpen_inter_preimage isOpen_ball hNo).preimage hPc
  have hU0 : (0 : ℂ) ∈ U := by
    rw [hU, mem_preimage, hP0]
    exact ⟨hv₀R, hbN⟩
  have hGU : ContinuousOn (fun v => k (G (P v))) U := fun v hv =>
    (ContinuousAt.comp (g := k) (f := fun v => G (P v)) (hN _ hv.2).1
      (ContinuousAt.comp (g := G) ((hG.mono hball).continuousAt (isOpen_ball.mem_nhds hv.1))
        hPc.continuousAt)).continuousWithinAt
  have hkG0 : k (G (P 0)) = 0 := by rw [hP0, hk0]
  have hpos' := isPositiveAt_discSlice hρ (hEpos (G v₀, 1) hv₀K)
  have key := hχ.sign_transition (isTube_discSlice hEc hEi hEp hEs hρ hρK) hχp hpos' hUo
    hU0 hGU (g := g₀)
    (fun v hv => by
      simp only [tubeAct_one]
      rw [hEp _ (hρK (discMap_mem_ball _ hρ _)), (hN _ hv.2).2, hGJ _ (hball hv.1),
        ← h.fibreMk_eq])
    (fun θ => by
      simp only [hkG0, discMap_zero]
      exact hg₀ θ)
  have hDor : IsOrientationPreservingAt (discMap (G v₀) ρ) 0 := by
    refine isOrientationPreservingAt_of_segment one_pos hD.continuous.continuousOn
      fun t ht y hy => ?_
    rw [discMap_zero, discMap, add_sub_cancel_left, sub_zero, Complex.real_smul,
      Complex.real_smul, ← mul_assoc, ← add_mul]
    refine mul_ne_zero ?_ hy.2
    norm_cast
    have := mul_pos hρ (inv_pos.2 (Real.sqrt_pos.2 (show 0 < 1 + ‖y‖ ^ 2 by positivity)))
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · subst h1; simpa using this.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) this.le) h1).ne'
  have hev : (fun v => discMap (G v₀) ρ (k (G (P v)))) =ᶠ[𝓝 0] G ∘ P :=
    eventually_of_mem (hUo.mem_nhds hU0) fun v hv => (hN _ hv.2).2
  have hiff : IsOrientationPreservingAt (fun v => k (G (P v))) 0 ↔
      IsOrientationPreservingAt G (P 0) := by
    constructor <;> intro h1
    · refine Complex.isOrientationPreservingAt_of_comp_right isOpen_univ hPc.continuousOn
        hPi.injOn (mem_univ _)
        ((IsOrientationPreservingAt.comp (k := discMap (G v₀) ρ) ?_ h1).congr hev) hP
      rwa [hkG0]
    · refine Complex.isOrientationPreservingAt_of_comp_left
        (hGU.continuousAt (hUo.mem_nhds hU0)) isOpen_univ hD.continuous.continuousOn
        hD.injective.injOn (mem_univ _) ((h1.comp hP).congr hev.symm) ?_
      rwa [hkG0]
  rw [← hP0] at hdv
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hdv with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h1, h3]
  · exact absurd h4 (Complex.not_isOrientationPreservingAt_conj (hiff.1 h2))
  · exact absurd h2 (Complex.not_isOrientationPreservingAt_conj (hiff.2 h4))
  · rw [h1, h3]

omit [IsManifold (𝓡 3) 1 M] in
/-- Two fibres of the tube over the punctured disc are joined, and the degree of the coordinate
of the product moves along. -/
theorem exists_degree_eq_of_orbits (h : S.IsTubeChart p q φ j)
    (hK : IsOpen K) (hEc : ContinuousOn E (K ×ˢ univ))
    (hEi : InjOn E (K ×ˢ univ)) (hEp : ∀ a : ℂ × Circle, a.1 ∈ K → S.fibreMk (E a) = J a.1)
    (hEs : ∀ x v, v ∈ K → S.fibreMk x = J v → ∃ u, E (v, u) = x)
    {R : ℝ} {G : ℂ → ℂ}
    (hGJ : ∀ v ∈ closedBall 0 R, J (G v) = j v) (hGK : ∀ v ∈ closedBall 0 R \ {0}, G v ∈ K)
    {a a₀ : ℂ × Circle} (haR : tubeProj p q a ∈ closedBall 0 R \ {0})
    (ha₀R : tubeProj p q a₀ ∈ closedBall 0 R \ {0}) {g : C(Circle, Circle)}
    (hg : ∀ θ, E (G (tubeProj p q a), g θ) = φ (tubeAct p q θ a)) :
    ∃ g₁ : C(Circle, Circle), (∀ θ, E (G (tubeProj p q a₀), g₁ θ) = φ (tubeAct p q θ a₀)) ∧
      Circle.degree g = Circle.degree g₁ := by
  have hmem : ∀ b : ℂ × Circle, tubeProj p q b ∈ closedBall (0 : ℂ) R \ {0} ↔
      b.1 ≠ 0 ∧ ‖b.1‖ ^ q ≤ R := fun b => by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, norm_tubeProj, mem_singleton_iff,
      tubeProj_eq_zero_iff h.isTube.ne_zero, and_comm]
  obtain ⟨ha0, haq⟩ := (hmem a).1 haR
  obtain ⟨hb0, hbq⟩ := (hmem a₀).1 ha₀R
  let pu : Path (Jordan.dir a.1) (Jordan.dir a₀.1) := PathConnectedSpace.somePath _ _
  let pw : Path a.2 a₀.2 := PathConnectedSpace.somePath _ _
  let c : I → ℂ × Circle := fun s =>
    ((((1 - (s : ℝ)) * ‖a.1‖ + (s : ℝ) * ‖a₀.1‖ : ℝ) : ℂ) * (pu s : ℂ), pw s)
  have hc : Continuous c := by fun_prop
  have hn : ∀ s : I, 0 < (1 - (s : ℝ)) * ‖a.1‖ + (s : ℝ) * ‖a₀.1‖ ∧
      ((1 - (s : ℝ)) * ‖a.1‖ + (s : ℝ) * ‖a₀.1‖) ^ q ≤ R := fun s => by
    have hA := norm_pos_iff.2 ha0
    have hB := norm_pos_iff.2 hb0
    have h1 : 0 < (1 - (s : ℝ)) * ‖a.1‖ + (s : ℝ) * ‖a₀.1‖ := by
      nlinarith [s.2.1, s.2.2, lt_min hA hB, min_le_left ‖a.1‖ ‖a₀.1‖,
        min_le_right ‖a.1‖ ‖a₀.1‖]
    refine ⟨h1, le_trans (pow_le_pow_left₀ h1.le ?_ q) (show max ‖a.1‖ ‖a₀.1‖ ^ q ≤ R by
      rcases max_choice ‖a.1‖ ‖a₀.1‖ with hm | hm <;> rw [hm] <;> assumption)⟩
    nlinarith [s.2.1, s.2.2, le_max_left ‖a.1‖ ‖a₀.1‖, le_max_right ‖a.1‖ ‖a₀.1‖]
  have hcn : ∀ (s : I) θ, tubeProj p q (tubeAct p q θ (c s)) ∈ closedBall (0 : ℂ) R \ {0} :=
      fun s θ => by
    rw [tubeProj_tubeAct, hmem]
    have hnorm : ‖(c s).1‖ = (1 - (s : ℝ)) * ‖a.1‖ + (s : ℝ) * ‖a₀.1‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hn s).1.le]
    exact ⟨norm_pos_iff.1 (hnorm ▸ (hn s).1), hnorm ▸ (hn s).2⟩
  have hex : ∀ x : I × Circle, ∃ b : ↥(K ×ˢ (univ : Set Circle)),
      E (b : ℂ × Circle) = φ (tubeAct p q x.2 (c x.1)) ∧
        (b : ℂ × Circle).1 = G (tubeProj p q (c x.1)) :=
    fun x => by
    have h1 := hcn x.1 x.2
    obtain ⟨u, hu⟩ := hEs (φ (tubeAct p q x.2 (c x.1))) _ (hGK _ h1)
      (by rw [hGJ _ h1.1, ← h.fibreMk_eq])
    exact ⟨⟨(_, u), hGK _ h1, mem_univ _⟩, hu, congrArg G (tubeProj_tubeAct _ _)⟩
  choose B hBe hBG using hex
  have hBc : Continuous B :=
      (isOpenEmbedding_product hK hEc hEi hEp hEs).isEmbedding.continuous_iff.2 (by
    rw [show (fun b : ↥(K ×ˢ (univ : Set Circle)) => E b) ∘ B = fun x =>
      φ (tubeAct p q x.2 (c x.1)) from funext hBe]
    exact h.isTube.isOpenEmbedding.continuous.comp
      (continuous_tubeAct.comp (continuous_snd.prodMk (hc.comp continuous_fst))))
  let g₁ : C(Circle, Circle) := ⟨fun θ => (B (1, θ) : ℂ × Circle).2, by fun_prop⟩
  have hc0 : c 0 = a := by
    refine Prod.ext ?_ pw.source
    simp [c, Jordan.norm_mul_dir ha0]
  have hc1 : c 1 = a₀ := by
    refine Prod.ext ?_ pw.target
    simp [c, Jordan.norm_mul_dir hb0]
  have hend : ∀ s θ, E (G (tubeProj p q (c s)), (B (s, θ) : ℂ × Circle).2) =
      φ (tubeAct p q θ (c s)) := fun s θ => by
    rw [← hBG (s, θ)]
    exact hBe (s, θ)
  refine ⟨g₁, fun θ => ?_, Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => (B (x.1, x.2) : ℂ × Circle).2
    continuous_toFun := by fun_prop
    map_zero_left := fun θ => ?_
    map_one_left := fun θ => rfl }⟩⟩
  · rw [← hc1]
    exact hend 1 θ
  have h1 := hend 0 θ
  rw [hc0, ← hg θ] at h1
  exact congrArg Prod.snd (hEi
    (show (G (tubeProj p q a), (B (0, θ) : ℂ × Circle).2) ∈ K ×ˢ univ from ⟨hGK _ haR, mem_univ _⟩)
    ⟨hGK _ haR, mem_univ _⟩ h1)

/-- **The sign of a tube against a product.**  A positive tube chart `j` and a positive product
`E` over the part `K` of a chart `J`, with `G` the coordinate in `J` of the chart of the tube on
a closed disc: one sign is the winding of the rim about the centre and the degree of the
coordinate of the product along each fibre of the tube over the punctured disc. -/
theorem exists_tubeSign (h : S.IsTubeChart p q φ j) (hpos : IsPositiveAt o φ (0, 1))
    (hK : IsOpen K) (hEc : ContinuousOn E (K ×ˢ univ))
    (hEi : InjOn E (K ×ˢ univ)) (hEp : ∀ a : ℂ × Circle, a.1 ∈ K → S.fibreMk (E a) = J a.1)
    (hEs : ∀ x v, v ∈ K → S.fibreMk x = J v → ∃ u, E (v, u) = x)
    (hEpos : ∀ a : ℂ × Circle, a.1 ∈ K → IsPositiveAt o E a)
    {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 R))
    (hGJ : ∀ v ∈ closedBall 0 R, J (G v) = j v) (hGK : ∀ v ∈ closedBall 0 R \ {0}, G v ∈ K) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ Circle.winding (fun v => Jordan.dir (G v - G 0)) 0 R = d ∧
      ∀ a : ℂ × Circle, tubeProj p q a ∈ closedBall 0 R \ {0} → ∀ g : C(Circle, Circle),
        (∀ θ, E (G (tubeProj p q a), g θ) = φ (tubeAct p q θ a)) → Circle.degree g = d := by
  classical
  have hGi : InjOn G (closedBall 0 R) := fun v hv v' hv' hvv =>
    h.isOpenEmbedding.injective (by rw [← hGJ v hv, hvv, hGJ v' hv'])
  have hball : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  -- the sign of the coordinate at the centre
  obtain ⟨d, hd, hdev⟩ : ∃ d : ℤ, ((d = 1 ∧ IsOrientationPreservingAt G 0) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) 0)) ∧
      ∀ᶠ v in 𝓝 0, ((d = 1 ∧ IsOrientationPreservingAt G v) ∨
        (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) v)) := by
    rcases Complex.isOrientationPreservingAt_or_conj isOpen_ball (hG.mono hball) (hGi.mono hball)
      (mem_ball_self hR) with h1 | h1
    · exact ⟨1, Or.inl ⟨rfl, h1⟩, (Complex.eventually_isOrientationPreservingAt isOpen_ball
        (hG.mono hball) (hGi.mono hball) (mem_ball_self hR) h1).mono fun v hv => Or.inl ⟨rfl, hv⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, h1⟩, (Complex.eventually_isOrientationPreservingAt isOpen_ball
        (Complex.continuous_conj.comp_continuousOn (hG.mono hball))
        (fun v hv v' hv' hvv => hGi (hball hv) (hball hv') ((starRingEnd ℂ).injective hvv))
        (mem_ball_self hR) h1).mono fun v hv => Or.inr ⟨rfl, hv⟩⟩
  refine ⟨d, hd.imp And.left And.left, winding_dir_sub_eq hR hG hGi hd, fun a haR g hg => ?_⟩
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hdev
  obtain ⟨a₀, ha₀R, ha₀δ⟩ : ∃ a₀ : ℂ × Circle,
      tubeProj p q a₀ ∈ closedBall (0 : ℂ) R \ {0} ∧ ‖tubeProj p q a₀‖ < min δ R := by
    obtain ⟨a, ha⟩ := tubeProj_surjective (p := p) h.isTube.ne_zero
      (((min δ R) / 2 : ℝ) : ℂ)
    have hr : 0 < min δ R / 2 := half_pos (lt_min hδ hR)
    have hn : ‖tubeProj p q a‖ = min δ R / 2 := by
      rw [ha, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨a, ⟨mem_closedBall_zero_iff.2 ?_, norm_ne_zero_iff.1 (hn ▸ hr.ne')⟩, ?_⟩
    · linarith [min_le_right δ R]
    · linarith [min_le_left δ R, lt_min hδ hR]
  obtain ⟨g₁, hg₁, he⟩ := exists_degree_eq_of_orbits h hK hEc hEi hEp hEs hGJ hGK haR ha₀R hg
  rw [he]
  exact degree_eq_sign h hpos hK hEc hEi hEp hEs hEpos hG hGJ
    (mem_ball_zero_iff.2 (ha₀δ.trans_le (min_le_right _ _)))
    (fun h1 => ha₀R.2 ((tubeProj_eq_zero_iff h.isTube.ne_zero).2 h1)) (hGK _ ha₀R)
    (hδev (show dist (tubeProj p q a₀) 0 < δ by
      rw [dist_zero_right]; exact ha₀δ.trans_le (min_le_left _ _))) hg₁

end NormalSurfaces.SeifertClass
