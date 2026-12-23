import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Handles
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Regions

/-!
# The solid tori over the triangles of a complex

Sort the barycentric coordinates of a point as `a₁ ≥ a₂ ≥ a₃ ≥ …`. Where `a₁ + a₂ - 2a₃ = c` and
`a₃ - a₄ ≥ d` three vertices lead, those of a triangle `s`, and the point is given by its offsets
on `s` from their least one, which form the boundary of a triangle, and by its coordinates off `s`,
which form the cone over the link of `s`. If this link is a circle, the part is a solid torus, in
which a meridian is cut out by fixing the differences of the three coordinates on `s`.

## Main definitions

* `Canon.CraneYetter.linkSet`: the link of a set of vertices, in barycentric coordinates;
* `Canon.CraneYetter.offsetRing`: the possible offsets on a triangle at height `c`.

## Main results

* `Canon.CraneYetter.exists_offsetRingMap`: the offsets on a triangle form a circle;
* `Canon.CraneYetter.exists_triangleTorusMap`: the part is a circle times a disc.
-/

open Set Metric

noncomputable section

namespace Canon.CraneYetter

open ChainMail (coneOn continuous_coneOn eq_of_norm_eq_of_exp_arg_eq)

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (s : Finset V) (c d : ℝ)

/-- The link of `s`: barycentric coordinates off `s` carried by a face that holds `s`. -/
def linkSet : Set (V → ℝ) :=
  {w | w ∈ stdSimplex ℝ V ∧ (∀ v ∈ s, w v = 0) ∧
    ∃ f ∈ K.faces, s ⊆ f ∧ ∀ v ∉ f, w v = 0}

/-- The offsets on `s` from the least coordinate there: they are at least zero, one of them is
zero and they add up to `c`. -/
def offsetRing : Set (V → ℝ) :=
  {r | (∀ v ∉ s, r v = 0) ∧ (∀ v, 0 ≤ r v) ∧ ∑ v, r v = c ∧ ∃ p ∈ s, r p = 0}

variable {K s c d}

/-- Over a triangle: three coordinates lead by `d` and their sum exceeds three times the least of
them by `c`. -/
theorem mem_triangleTorus_iff (hs : s.card = 3) (hd : 0 ≤ d) {x : V → ℝ} :
    x ∈ triangleTorus K c d s ↔ x ∈ geometricRealization K ∧
      (∀ p ∈ s, ∀ v ∉ s, x v + d ≤ x p) ∧
      (∀ p ∈ s, ∑ q ∈ s, x q ≤ c + 3 * x p) ∧ ∃ p ∈ s, ∑ q ∈ s, x q = c + 3 * x p := by
  classical
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image s x (Finset.card_pos.1 (by omega))
  have hval : (∀ p ∈ s, ∀ v ∉ s, x v + d ≤ x p) → height x = ∑ q ∈ s, x q - 3 * x p₀ := fun h => by
    have hV : 2 + 1 ≤ Fintype.card V := by have := Finset.card_le_univ s; omega
    have hr : ranked 2 x = x p₀ := by
      refine le_antisymm ((ranked_le_iff hV).2 fun t ht => ?_)
        ((le_ranked_iff hV).2 ⟨s, hs, hmin⟩)
      by_cases hts : t ⊆ s
      · exact ⟨p₀, (Finset.eq_of_subset_of_card_le hts (by omega)).symm ▸ hp₀, le_rfl⟩
      · obtain ⟨u, hu, hus⟩ := Finset.not_subset.1 hts
        exact ⟨u, hu, by linarith [h p₀ hp₀ u hus]⟩
    rw [height_eq_of_top hs fun u hu i hi => by linarith [h i hi u hu], hr]
  constructor
  · rintro ⟨⟨hx, hh⟩, hlead⟩
    rw [hval hlead] at hh
    exact ⟨hx, hlead, fun p hp => by linarith [hmin p hp], p₀, hp₀, by linarith⟩
  · rintro ⟨hx, hlead, hlow, p, hp, heq⟩
    exact ⟨⟨hx, by rw [hval hlead]; linarith [hlow p₀ hp₀, hmin p hp]⟩, hlead⟩

/-- Over a triangle the drop is `d` exactly where some coordinate off it is `d` below one on it. -/
theorem drop_eq_iff_of_mem_triangleTorus (hs : s.card = 3) (hV : 4 ≤ Fintype.card V) (hd : 0 ≤ d)
    {x : V → ℝ} (hx : x ∈ triangleTorus K c d s) :
    drop x = d ↔ ∃ p ∈ s, ∃ v ∉ s, x v + d = x p := by
  classical
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s x (Finset.card_pos.1 (by omega))
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image sᶜ x (Finset.card_pos.1
    (by rw [Finset.card_compl]; omega))
  simp only [Finset.mem_compl] at hu hmax
  have hV3 : 2 + 1 ≤ Fintype.card V := by omega
  have h2 : ranked 2 x = x p := by
    refine le_antisymm ((ranked_le_iff hV3).2 fun t ht => ?_) ((le_ranked_iff hV3).2 ⟨s, hs, hmin⟩)
    by_cases hts : t ⊆ s
    · exact ⟨p, (Finset.eq_of_subset_of_card_le hts (by omega)).symm ▸ hp, le_rfl⟩
    · obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 hts
      exact ⟨w, hw, by linarith [hx.2 p hp w hws]⟩
  have h3 : ranked 3 x = x u := by
    refine le_antisymm ((ranked_le_iff hV).2 fun t ht => ?_) ((le_ranked_iff hV).2
      ⟨insert u s, by rw [Finset.card_insert_of_notMem hu, hs], fun i hi => ?_⟩)
    · obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 fun hts : t ⊆ s => by
        have := Finset.card_le_card hts
        omega
      exact ⟨w, hw, hmax w hws⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · linarith [hx.2 i hi u hu]
  rw [drop, h2, h3]
  refine ⟨fun h => ⟨p, hp, u, hu, by linarith⟩, fun ⟨q, hq, v, hv, h⟩ => ?_⟩
  linarith [hx.2 p hp u hu, hmin q hq, hmax v hv]

variable (K s c d)

/-- The part over a triangle with a circle as link is a circle times a disc; its boundary is where
the gap is exactly `d`, and on each meridian disc the differences of the coordinates on the
triangle are constant. -/
theorem exists_triangleTorusMap [DecidableEq V] (hs : s.card = 3) (hd : 0 < d)
    (hcd : c + 3 * d < 1) {ρ φ : Circle → V → ℝ}
    (hρc : Continuous ρ) (hρi : Function.Injective ρ) (hρr : range ρ = offsetRing s c)
    (hφc : Continuous φ) (hφi : Function.Injective φ) (hφr : range φ = linkSet K s) :
    ∃ σ : Circle × closedBall (0 : ℂ) 1 → V → ℝ, Continuous σ ∧ Function.Injective σ ∧
      range σ = triangleTorus K c d s ∧
      (∀ θ z, (∃ p ∈ s, ∃ v ∉ s, σ (θ, z) v + d = σ (θ, z) p) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ θ z, ∀ p ∈ s, ∀ q ∈ s, σ (θ, z) p - σ (θ, z) q = ρ θ p - ρ θ q := by
  have hne : (Finset.univ : Finset V).Nonempty :=
    (Finset.card_pos.1 (by omega : 0 < s.card)).mono (Finset.subset_univ _)
  have hρ : ∀ θ, ρ θ ∈ offsetRing s c := fun θ => hρr ▸ mem_range_self θ
  have hφ : ∀ θ, φ θ ∈ linkSet K s := fun θ => hφr ▸ mem_range_self θ
  -- the cone over the link, scaled so that its rim has gap `d`
  let top : (V → ℝ) → ℝ := fun w => Finset.univ.sup' hne w + 1 / 3
  let κ : ℝ := (1 - c) / 3 - d
  have hκ : 0 < κ := by simp only [κ]; linarith
  have htop : ∀ θ, 0 < top (φ θ) := fun θ => by
    obtain ⟨v₀, -⟩ := hne
    have := ((hφ θ).1.1 v₀).trans (Finset.le_sup' (φ θ) (Finset.mem_univ v₀))
    simp only [top]; linarith
  let g : Circle → V → ℝ := fun θ => (κ / top (φ θ)) • φ θ
  let u : ℂ → V → ℝ := coneOn g
  let A : ℂ → ℝ := fun z => ‖z‖ * (κ / top (φ (Circle.exp z.arg)))
  have hu : ∀ z v, u z v = A z * φ (Circle.exp z.arg) v := fun z v => by
    simp [u, coneOn, g, A, mul_assoc]
  have hA : ∀ z, 0 ≤ A z := fun z =>
    mul_nonneg (norm_nonneg _) (div_pos hκ (htop _)).le
  have hAtop : ∀ z, A z * top (φ (Circle.exp z.arg)) = ‖z‖ * κ := fun z => by
    simp only [A]; rw [mul_assoc, div_mul_cancel₀ _ (htop _).ne']
  have hus : ∀ z, ∀ v ∈ s, u z v = 0 := fun z v hv => by rw [hu, (hφ _).2.1 v hv, mul_zero]
  have husum : ∀ z, ∑ v, u z v = A z := fun z => by
    simp only [hu, ← Finset.mul_sum, (hφ _).1.2, mul_one]
  let F : Circle × ℂ → V → ℝ := fun p v =>
    if v ∈ s then ρ p.1 v + (1 - c - ∑ w, u p.2 w) / 3 else u p.2 v
  have hFs : ∀ p, ∀ v ∈ s, F p v = ρ p.1 v + (1 - c - A p.2) / 3 := fun p v hv => by
    simp [F, hv, husum]
  have hFo : ∀ p, ∀ v ∉ s, F p v = u p.2 v := fun p v hv => by simp [F, hv]
  have hρsum : ∀ θ, ∑ q ∈ s, ρ θ q = c := fun θ => by
    rw [Finset.sum_subset (Finset.subset_univ s) fun v _ hv => (hρ θ).1 v hv, (hρ θ).2.2.1]
  have hsum : ∀ p, ∑ q ∈ s, F p q = 1 - A p.2 := fun p => by
    rw [Finset.sum_congr rfl (hFs p), Finset.sum_add_distrib, hρsum, Finset.sum_const, hs]
    ring
  have hgap : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ v,
      u z v + A z / 3 ≤ ‖z‖ * κ ∧ ‖z‖ * κ ≤ κ := fun z hz v => by
    have h := mul_le_mul_of_nonneg_left
      (Finset.le_sup' (φ (Circle.exp z.arg)) (Finset.mem_univ v)) (hA z)
    have h' := hAtop z
    simp only [top, mul_add] at h'
    exact ⟨by rw [hu]; linarith, mul_le_of_le_one_left hκ.le hz⟩
  let σ : Circle × closedBall (0 : ℂ) 1 → V → ℝ := fun p => F (p.1, p.2)
  refine ⟨σ, ?_, ?_, ?_, fun θ z => ?_, fun θ z p hp q hq => ?_⟩
  · have hgc : Continuous g := by
      refine (continuous_const.div ((Continuous.finset_sup'_apply hne fun v _ =>
        (continuous_apply v).comp hφc).add continuous_const) fun θ => (htop θ).ne').smul hφc
    have huc : Continuous u := continuous_coneOn hgc
    refine continuous_pi fun v => ?_
    simp only [σ, F]
    split
    · fun_prop
    · fun_prop
  · rintro ⟨θ, z⟩ ⟨θ', z'⟩ h
    have h' : ∀ v, F (θ, z.1) v = F (θ', z'.1) v := congrFun h
    have hAA : A z.1 = A z'.1 := by
      have := hsum (θ, z.1)
      rw [Finset.sum_congr rfl fun q _ => h' q, hsum] at this
      simp only at this
      linarith
    have hθ : θ = θ' := hρi <| funext fun v => by
      by_cases hv : v ∈ s
      · have := h' v
        rw [hFs _ v hv, hFs _ v hv] at this
        simp only [hAA] at this
        linarith
      · rw [(hρ θ).1 v hv, (hρ θ').1 v hv]
    subst hθ
    refine Prod.ext rfl (Subtype.ext ?_)
    have huu : ∀ v, A z.1 * φ (Circle.exp z.1.arg) v = A z.1 * φ (Circle.exp z'.1.arg) v :=
      fun v => by
        rw [← hu, hAA, ← hu]
        by_cases hv : v ∈ s
        · rw [hus _ v hv, hus _ v hv]
        · rw [← hFo (θ, z.1) v hv, ← hFo (θ, z'.1) v hv, h']
    rcases eq_or_ne (A z.1) 0 with h0 | h0
    · have hz : ∀ w : ℂ, A w = 0 → w = 0 := fun w hw => by
        have := hAtop w
        rw [hw, zero_mul, eq_comm, mul_eq_zero, norm_eq_zero] at this
        exact this.resolve_right hκ.ne'
      exact (hz _ h0).trans (hz _ (hAA ▸ h0)).symm
    · have harg : Circle.exp z.1.arg = Circle.exp z'.1.arg :=
        hφi (funext fun v => mul_left_cancel₀ h0 (huu v))
      refine eq_of_norm_eq_of_exp_arg_eq ?_ fun _ => harg
      have := hAtop z.1
      rw [hAA, harg, hAtop] at this
      exact (mul_right_cancel₀ hκ.ne' this).symm
  · ext x
    rw [mem_triangleTorus_iff hs hd.le]
    constructor
    · rintro ⟨⟨θ, z, hz⟩, rfl⟩
      have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      obtain ⟨p₀, hp₀, hρ₀⟩ := (hρ θ).2.2.2
      have hlow : ∀ p ∈ s, ∑ q ∈ s, F (θ, z) q ≤ c + 3 * F (θ, z) p := fun p hp => by
        rw [hsum, hFs _ p hp]
        linarith [(hρ θ).2.1 p]
      have hlead : ∀ p ∈ s, ∀ v ∉ s, F (θ, z) v + d ≤ F (θ, z) p := fun p hp v hv => by
        rw [hFs _ p hp, hFo _ v hv]
        have hb := hgap z hz' v
        simp only [κ] at hb
        linarith [(hρ θ).2.1 p]
      refine ⟨?_, hlead, hlow, p₀, hp₀, by
        show ∑ q ∈ s, F (θ, z) q = c + 3 * F (θ, z) p₀
        rw [hsum, hFs _ p₀ hp₀, hρ₀]; ring⟩
      obtain ⟨-, -, f, hf, hsf, hzero⟩ := hφ (Circle.exp z.arg)
      have hnn : ∀ v, 0 ≤ F (θ, z) v := fun v => by
        by_cases hv : v ∈ s
        · have := hgap z hz' v
          rw [hus z v hv] at this
          simp only [κ] at this
          rw [hFs _ v hv]
          linarith [(hρ θ).2.1 v]
        · rw [hFo _ v hv, hu]
          exact mul_nonneg (hA z) ((hφ _).1.1 v)
      refine mem_iUnion₂.2 ⟨f, hf, ⟨hnn, ?_⟩, fun v hv => ?_⟩
      · have hout : ∑ v ∈ Finset.univ \ s, F (θ, z) v = A z := by
          rw [Finset.sum_congr rfl fun v hv => hFo _ v (Finset.mem_sdiff.1 hv).2,
            Finset.sum_subset Finset.sdiff_subset fun v _ hv => hus z v (by simpa using hv), husum]
        rw [← Finset.sum_sdiff (Finset.subset_univ s), hout, hsum]
        ring
      · show F (θ, z) v = 0
        rw [hFo _ v fun h => hv (hsf h), hu, hzero v hv, mul_zero]
    · rintro ⟨hx, hlead, hlow, p₀, hp₀, heq⟩
      obtain ⟨f, hf, ⟨hnn, hone⟩, hzero⟩ := mem_iUnion₂.1 hx
      set T := ∑ v ∈ Finset.univ \ s, x v with hT
      have hS : ∑ q ∈ s, x q = 1 - T := by
        rw [← hone, ← Finset.sum_sdiff (Finset.subset_univ s), hT]; ring
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun v _ => hnn v
      obtain ⟨θ, hθ⟩ : (fun v => if v ∈ s then x v - (1 - c - T) / 3 else 0) ∈ range ρ := by
        rw [hρr]
        refine ⟨fun v hv => if_neg hv, fun v => ?_, ?_, p₀, hp₀, ?_⟩
        · show 0 ≤ if v ∈ s then _ else _
          split_ifs with hv
          · linarith [hlow v hv]
          · exact le_rfl
        · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, hS, Finset.sum_const,
            hs]
          ring
        · show (if p₀ ∈ s then _ else _) = _
          rw [if_pos hp₀]; linarith
      obtain ⟨z, hz, hzA, hzu⟩ : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ A z = T ∧ ∀ v ∉ s, u z v = x v := by
        rcases hT0.eq_or_lt with h0 | h0
        · refine ⟨0, by simp, by simp [A, ← h0], fun v hv => ?_⟩
          have : x v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hnn w).1 (hT ▸ h0.symm)
            v (by simp [hv])
          simp [hu, A, this]
        obtain ⟨ω, hω⟩ : (fun v => if v ∈ s then 0 else x v / T) ∈ range φ := by
          rw [hφr]
          refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_pos hv, f, hf, fun p hp => ?_, fun v hv => ?_⟩
          · show 0 ≤ if v ∈ s then _ else _
            split_ifs
            exacts [le_rfl, div_nonneg (hnn v) hT0]
          · show ∑ v, (if v ∈ s then 0 else x v / T) = 1
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_div,
              Finset.filter_not, Finset.filter_univ_mem, ← hT, div_self h0.ne']
          · by_contra hpf
            obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
              by_contra hall; push Not at hall
              simp [hT, Finset.eq_univ_of_forall hall] at h0
            linarith [hlead p hp v hv, hnn v, hzero p hpf]
          · show (if v ∈ s then _ else _) = _
            split_ifs
            · rfl
            · rw [hzero v hv, zero_div]
        let r := T * top (φ ω) / κ
        have hr0 : 0 < r := div_pos (mul_pos h0 (htop ω)) hκ
        have hr1 : r ≤ 1 := by
          obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' hne (φ ω)
          rw [div_le_one hκ]
          show T * (Finset.univ.sup' hne (φ ω) + 1 / 3) ≤ κ
          have hmul : T * φ ω v + T / 3 ≤ κ := by
            rw [hω]
            show T * (if v ∈ s then 0 else x v / T) + T / 3 ≤ κ
            simp only [κ]
            split_ifs with hvs
            · have : x p₀ = (1 - c - T) / 3 := by linarith
              obtain ⟨w, hw⟩ : ∃ w, w ∉ s := by
                by_contra hall; push Not at hall
                simp [hT, Finset.eq_univ_of_forall hall] at h0
              linarith [hlead p₀ hp₀ w hw, hnn w]
            · rw [mul_div_cancel₀ _ h0.ne']
              linarith [hlead p₀ hp₀ v hvs]
          rw [hv]; linarith
        have hnorm : ‖(r : ℂ) * ω‖ = r := by simp [abs_of_pos hr0, Circle.norm_coe]
        have harg : Circle.exp ((r : ℂ) * ω).arg = ω := by
          rw [Complex.arg_real_mul _ hr0, Circle.exp_arg]
        have hAz : A ((r : ℂ) * ω) = T := by
          simp only [A, hnorm, harg, r]
          field_simp [(htop ω).ne']
        refine ⟨(r : ℂ) * ω, by rw [hnorm]; exact hr1, hAz, fun v hv => ?_⟩
        rw [hu, hAz, harg, hω]
        show T * (if v ∈ s then _ else _) = _
        rw [if_neg hv, mul_div_cancel₀ _ h0.ne']
      refine ⟨(θ, ⟨z, mem_closedBall_zero_iff.2 hz⟩), funext fun v => ?_⟩
      show F (θ, z) v = x v
      by_cases hv : v ∈ s
      · rw [hFs _ v hv, congrFun hθ v]
        simp only [hv, if_true, hzA]
        ring
      · rw [hFo _ v hv, hzu v hv]
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    constructor
    · rintro ⟨p, hp, v, hv, h⟩
      refine le_antisymm hz ?_
      rw [show σ (θ, z) = F (θ, z.1) from rfl, hFs _ p hp, hFo _ v hv] at h
      have hg := (hgap _ hz v).1
      simp only [κ] at hg h
      by_contra hlt
      nlinarith [(hρ θ).2.1 p, mul_lt_mul_of_pos_right (not_le.1 hlt) hκ]
    · intro h
      obtain ⟨p, hp, hp0⟩ := (hρ θ).2.2.2
      obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' hne (φ (Circle.exp (z : ℂ).arg))
      have hvs : v ∉ s := fun hv' => by
        have hzero : ∀ w, φ (Circle.exp (z : ℂ).arg) w ≤ 0 := fun w => by
          rw [← (hφ (Circle.exp (z : ℂ).arg)).2.1 v hv', ← hv]
          exact Finset.le_sup' _ (Finset.mem_univ w)
        have := Finset.sum_nonpos fun w (_ : w ∈ Finset.univ) => hzero w
        rw [(hφ _).1.2] at this
        norm_num at this
      refine ⟨p, hp, v, hvs, ?_⟩
      show F (θ, z.1) v + d = F (θ, z.1) p
      rw [hFs _ p hp, hp0, hFo _ v hvs, hu, ← hv]
      have := hAtop (z : ℂ)
      simp only [top, κ, h] at this ⊢
      linarith
  · show F (θ, z.1) p - F (θ, z.1) q = _
    rw [hFs _ p hp, hFs _ q hq]
    ring

/-- The offsets on a triangle form a circle, parametrised by their meridional angle. -/
theorem exists_offsetRingMap [DecidableEq V] {p : Fin 3 → V} (hp : Function.Injective p)
    (hc : 0 < c) :
    ∃ ρ : Circle → V → ℝ, Continuous ρ ∧ range ρ = offsetRing (Finset.univ.image p) c ∧
      ∀ θ, meridian p (ρ θ) = θ := by
  let w : Circle → Fin 3 → ℝ := fun θ =>
    ![(θ : ℂ).re, -(θ : ℂ).re / 2 + √3 / 2 * (θ : ℂ).im, -(θ : ℂ).re / 2 - √3 / 2 * (θ : ℂ).im]
  let m : Circle → ℝ := fun θ => Finset.univ.sup' Finset.univ_nonempty fun k => -w θ k
  let ρ : Circle → V → ℝ := fun θ v =>
    ∑ k, if p k = v then c / 3 * (1 + w θ k / m θ) else 0
  have hmge : ∀ θ k, -w θ k ≤ m θ := fun θ k =>
    Finset.le_sup' (fun k => -w θ k) (Finset.mem_univ k)
  have hm : ∀ θ, 0 < m θ := fun θ => by
    by_contra h
    have h' : ∀ k, 0 ≤ w θ k := fun k => by linarith [hmge θ k, not_lt.1 h]
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp [w] at h0 h1 h2
    have hre : (θ : ℂ).re = 0 := by linarith
    have him : (θ : ℂ).im = 0 :=
      (mul_eq_zero.1 (by linarith : √3 / 2 * (θ : ℂ).im = 0)).resolve_left (by positivity)
    exact θ.coe_ne_zero (Complex.ext hre him)
  have hρp : ∀ θ k, ρ θ (p k) = c / 3 * (1 + w θ k / m θ) := fun θ k => by
    simp [ρ, hp.eq_iff]
  have hρ0 : ∀ θ v, v ∉ Finset.univ.image p → ρ θ v = 0 := fun θ v hv =>
    Finset.sum_eq_zero fun k _ => if_neg fun h => hv (by simp [← h])
  have hvec : ∀ θ, triangleVector p (ρ θ) = ((c / (2 * m θ) : ℝ) : ℂ) * (θ : ℂ) := fun θ => by
    have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have := (hm θ).ne'
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      simp [triangleVector, hρp, w]
      field_simp
      ring
    · rw [Complex.im_ofReal_mul]
      simp [triangleVector, hρp, w]
      field_simp
      linear_combination (2 * (θ : ℂ).im) * h3
  have hmer : ∀ θ, meridian p (ρ θ) = θ := fun θ => by
    rw [meridian, hvec, Complex.arg_real_mul _ (div_pos hc (mul_pos two_pos (hm θ))),
      Circle.exp_arg]
  refine ⟨ρ, ?_, ?_, hmer⟩
  · have hwc : ∀ k, Continuous fun θ => w θ k := fun k => by
      fin_cases k <;> simp [w] <;> fun_prop
    have hmc : Continuous m := Continuous.finset_sup'_apply _ fun k _ => (hwc k).neg
    refine continuous_pi fun v => continuous_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuous_const.mul (continuous_const.add ((hwc k).div hmc fun θ => (hm θ).ne'))
    · exact continuous_const
  ext r
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨hρ0 θ, fun v => Finset.sum_nonneg fun k _ => ?_, ?_, ?_⟩
    · split_ifs
      · have := (le_div_iff₀ (hm θ)).2 (by linarith [hmge θ k] : -1 * m θ ≤ w θ k)
        exact mul_nonneg (by positivity) (by linarith)
      · exact le_rfl
    · simp only [ρ]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_three]
      simp [w]
      ring_nf
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => -w θ k
      refine ⟨p k, by simp, ?_⟩
      rw [hρp, show w θ k = -m θ by simp only [m, hk, neg_neg], neg_div, div_self (hm θ).ne']
      ring
  · rintro ⟨hoff, hnn, hsum, v, hv, hv0⟩
    obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.1 hv
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)) fun u _ hu => hoff u hu,
      Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three] at hsum
    have hT : triangleVector p r ≠ 0 := fun h => by
      obtain ⟨h01, h12⟩ := triangleVector_eq_zero_iff.1 h
      fin_cases k₀ <;> simp at hv0 <;> linarith
    set T := triangleVector p r with hTdef
    set θ := meridian p r
    refine ⟨θ, funext fun v => ?_⟩
    have hn : 0 < ‖T‖ := norm_pos_iff.2 hT
    have hcoe : (θ : ℂ) = T / ‖T‖ := coe_meridian hT
    have hTre : ‖T‖ * (θ : ℂ).re = r (p 0) - (r (p 1) + r (p 2)) / 2 := by
      rw [hcoe, Complex.div_ofReal_re, mul_div_cancel₀ _ hn.ne']
      simp [hTdef, triangleVector]
    have hTim : ‖T‖ * (θ : ℂ).im = √3 / 2 * (r (p 1) - r (p 2)) := by
      rw [hcoe, Complex.div_ofReal_im, mul_div_cancel₀ _ hn.ne']
      simp [hTdef, triangleVector]
    have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hw : ∀ k, 2 / 3 * (‖T‖ * w θ k) = r (p k) - c / 3 := fun k => by
      fin_cases k <;> simp [w]
      · linear_combination (2 / 3 : ℝ) * hTre - (1 / 3 : ℝ) * hsum
      · linear_combination (-1 / 3 : ℝ) * hTre + (√3 / 3) * hTim - (1 / 3 : ℝ) * hsum +
          ((r (p 1) - r (p 2)) / 6) * h3
      · linear_combination (-1 / 3 : ℝ) * hTre - (√3 / 3) * hTim - (1 / 3 : ℝ) * hsum -
          ((r (p 1) - r (p 2)) / 6) * h3
    have hme : 2 / 3 * (‖T‖ * m θ) = c / 3 := by
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => -w θ k
      have h1 := hw k
      rw [show w θ k = -m θ by simp only [m, hk, neg_neg]] at h1
      have h2 := mul_le_mul_of_nonneg_left (hmge θ k₀) hn.le
      linarith [hnn (p k), hw k₀]
    by_cases hv : v ∈ Finset.univ.image p
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      have hk : r (p k) = c / 3 + 2 / 3 * (‖T‖ * w θ k) := by linarith [hw k]
      rw [hρp, hk, ← hme]
      field_simp [(hm θ).ne']
    · rw [hρ0 θ v hv, hoff v hv]

end Canon.CraneYetter

end
