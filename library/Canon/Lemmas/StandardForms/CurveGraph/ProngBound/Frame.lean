/-
A transversal with a basis of prongs, and the intervals of equal returns.
-/
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Transversal

/-!
# Frames

A frame is a transversal with a representative of each orbit of prongs, moved so that it first
meets the translates of the transversal on the transversal itself.  On each side the heights of
these meetings and of the returns to ends of the transversal cut it into at most `N + 6` intervals
in all, for `N` prongs, and the returns send each interval to another one.

* `StandardForms.CurveGraph.Frame`, `exists_frame`.
* `StandardForms.CurveGraph.Frame.cuts`, `intervals`, `card_intervals_le`.
* `StandardForms.CurveGraph.Frame.exists_return`, `index_ne_of_return`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

/-- A transversal and representatives of the orbits of prongs which first meet the translates of
the transversal on it, the prong `a` after the length `len a` at the height `height a` from the
side `side a`. -/
structure Frame {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] (D : FlatCover G X)
    (κ : Type*) where
  /-- The map of the square around the transversal. -/
  F : ℂ → X
  /-- The length of the transversal. -/
  ε : ℝ
  /-- The representatives of the prongs. -/
  p : κ → ℝ → X
  /-- The length of a prong up to the transversal. -/
  len : κ → ℝ
  /-- The side from which a prong arrives. -/
  side : κ → ℤˣ
  /-- The height at which a prong arrives. -/
  height : κ → ℝ
  isTransversal : IsTransversal D F ε
  basis : IsProngBasis D p
  len_pos : ∀ a, 0 < len a
  height_mem : ∀ a, height a ∈ Ioo 0 ε
  arrive : ∀ a, ∀ᶠ u : ℝ in 𝓝[≥] 0,
    p a (len a - u) = F (((side a : ℤ) : ℂ) * u + height a * I)
  free : ∀ a, ∀ u ∈ Ioo 0 (len a), p a u ∉ transversal G F ε

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  [T2Space X] {κ : Type*}

omit [T2Space X] in
/-- Moving the members of a basis by deck transformations keeps it a basis. -/
theorem IsProngBasis.smul {r : κ → ℝ → X} (hr : IsProngBasis D r) (c : κ → G) :
    IsProngBasis D fun i t => c i • r i t := by
  refine ⟨fun i => isHProng_smul (hr.1 i) _, fun h hh => ?_, fun i j γ t ht e => ?_⟩
  · obtain ⟨i, γ, he⟩ := hr.2.1 h hh
    exact ⟨i, γ * (c i)⁻¹, fun t ht => by simp [he ht, mul_smul]⟩
  · exact hr.2.2 i j ((c j)⁻¹ * γ * c i) t ht (by simp [mul_smul, e])

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Frames exist.** -/
theorem exists_frame [ContinuousConstSMul G X] (P : D.IsIrreducible) {r : κ → ℝ → X}
    (hr : IsProngBasis D r) : Nonempty (Frame D κ) := by
  obtain ⟨F, ε, hF⟩ := exists_isTransversal D
  choose T γ τ w hT hw hfin hfree using fun i => exists_arrival P hF (hr.1 i)
  exact ⟨⟨F, ε, fun i t => (γ i)⁻¹ • r i t, T, τ, w, hF, hr.smul _, hT, hw,
    fun i => (hfin i).mono fun u hu => by simp only [hu, inv_smul_smul],
    fun i u hu hm => hfree i u hu (smul_mem_transversal.1 hm)⟩⟩

namespace Frame

variable (Φ : Frame D κ)

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The points of a prong reached at positive parameters along a segment through one of them. -/
theorem exists_line {γ : G} {a : κ} {x y s : ℝ} (hx : |x| ≤ Φ.ε) (hy : y ∈ Icc 0 Φ.ε)
    (hs : 0 < s) (e : γ • Φ.p a s = Φ.F (x + y * I)) :
    ∃ σ : ℤˣ, ∀ u ∈ Icc (-Φ.ε) Φ.ε, 0 < ((σ : ℤ) : ℝ) * (u - x) + s ∧
      Φ.F ((u : ℂ) + y * I) = γ • Φ.p a (((σ : ℤ) : ℝ) * (u - x) + s) := by
  have := hprong_reparam (isHProng_smul (Φ.basis.1 a) γ)
    ((Φ.isTransversal.isHSeg_sign 1 hy).congr (g' := fun u : ℝ => Φ.F ((u : ℂ) + y * I))
      fun u _ => by simp) isPreconnected_Icc (abs_le.1 hx) hs e.symm
  exact this

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The last stretch of a prong.** -/
theorem arrive_eq (hns : D.NoSaddle) (a : κ) : Φ.ε < Φ.len a ∧ ∀ u : ℝ, |u| ≤ Φ.ε →
    Φ.p a (Φ.len a - u) = Φ.F (((Φ.side a : ℤ) : ℂ) * u + Φ.height a * I) := by
  have hF := Φ.isTransversal
  have hh := Ioo_subset_Icc_self (Φ.height_mem a)
  obtain ⟨σ, hσ⟩ := hprong_reparam (Φ.basis.1 a) (hF.isHSeg_sign (Φ.side a) hh)
    isPreconnected_Icc (t₀ := 0) ⟨by linarith [hF.pos], hF.pos.le⟩ (Φ.len_pos a)
    (by simpa using ((Φ.arrive a).self_of_nhdsWithin self_mem_Ici).symm)
  obtain ⟨u, hu, hu'⟩ := ((Φ.arrive a).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
    (Ioo_mem_nhdsGT (lt_min hF.pos (Φ.len_pos a))) |>.exists
  have hσu := hσ u ⟨by linarith [hu'.1, hF.pos], hu'.2.le.trans (min_le_left _ _)⟩
  obtain rfl : σ = -1 := by
    refine (Int.units_eq_one_or σ).resolve_left fun h => ?_
    subst h
    have h1 := hu.trans hσu.2
    have := (hprong_eqOn_of_meet hns (Φ.basis.1 a) (Φ.basis.1 a)
      (show 0 < Φ.len a - u by linarith [hu'.2.trans_le (min_le_right _ _)]) hσu.1 h1).1
    simp at this
    linarith [hu'.1]
  refine ⟨?_, fun v hv => ?_⟩
  · have := (hσ Φ.ε ⟨by linarith [hF.pos], le_rfl⟩).1
    simp at this
    linarith
  · have := (hσ v (abs_le.1 hv)).2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, sub_zero] at this
    rw [this]
    congr 1
    ring

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Prongs near the transversal.** A translate of a prong before its arrival comes near the
transversal only on its last stretch. -/
theorem meet_square (hns : D.NoSaddle) {γ : G} {a : κ} {x y s : ℝ} (hx : |x| ≤ Φ.ε)
    (hy : y ∈ Icc 0 Φ.ε) (hs : 0 < s) (hsT : s ≤ Φ.len a)
    (e : γ • Φ.p a s = Φ.F (x + y * I)) :
    γ = 1 ∧ y = Φ.height a ∧ x = ((Φ.side a : ℤ) : ℝ) * (Φ.len a - s) := by
  have hF := Φ.isTransversal
  have hε := hF.pos
  obtain ⟨σ, hσ⟩ := Φ.exists_line hx hy hs e
  have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  -- the line crosses the transversal after the arrival
  obtain ⟨hpos, h0⟩ := hσ 0 ⟨by linarith, hε.le⟩
  simp only [ofReal_zero, zero_add, zero_sub] at hpos h0
  have hge : Φ.len a ≤ ((σ : ℤ) : ℝ) * -x + s := by
    by_contra! hlt
    refine Φ.free a _ ⟨hpos, hlt⟩ ((smul_mem_transversal (γ := γ)).1 ?_)
    exact h0 ▸ ⟨1, y, hy, by simp⟩
  -- the arrival is on the line
  set v := x + ((σ : ℤ) : ℝ) * (Φ.len a - s)
  have hv : v ∈ Icc (-Φ.ε) Φ.ε := by
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [v] at hge ⊢ <;>
      constructor <;> linarith
  obtain ⟨-, hv'⟩ := hσ v hv
  rw [show ((σ : ℤ) : ℝ) * (v - x) + s = Φ.len a by
    simp only [v]; linear_combination (Φ.len a - s) * hσ2] at hv'
  have hlast := (Φ.arrive_eq hns a).2
  have hlen := hlast 0 (by simpa using hε.le)
  simp only [sub_zero, ofReal_zero, mul_zero, zero_add] at hlen
  rw [hlen] at hv'
  obtain ⟨hγ, e'⟩ := hF.free γ _ _ (hF.mul_I_mem_square (Ioo_subset_Icc_self (Φ.height_mem a)))
    (hF.mem_square (abs_le.2 hv) hy) hv'.symm
  subst hγ
  have hy' : y = Φ.height a := by simpa using (congrArg Complex.im e').symm
  have hv0 : v = 0 := by simpa using (congrArg Complex.re e').symm
  refine ⟨rfl, hy', ?_⟩
  have habs : |Φ.len a - s| ≤ Φ.ε := by
    rw [show Φ.len a - s = ((σ : ℤ) : ℝ) * (v - x) by
      simp only [v]; linear_combination -(Φ.len a - s) * hσ2, hv0]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using hx
  have h1 := hlast (Φ.len a - s) habs
  rw [sub_sub_cancel] at h1
  rw [one_smul, h1] at e
  obtain ⟨-, e⟩ := hF.free 1 _ _ (hF.sign_mem_square _ habs (Ioo_subset_Icc_self (Φ.height_mem a)))
    (hF.mem_square hx hy) (by rw [one_smul]; exact e)
  simpa using (congrArg Complex.re e).symm

/-- The heights on the side `σ` at which a prong arrives or the ray returns to an end. -/
def cuts (σ : ℤˣ) : Set ℝ :=
  {t | ∃ a, Φ.side a = σ ∧ Φ.height a = t} ∪
    {t ∈ Ioo 0 Φ.ε | ∃ h T γ τ w, (w = 0 ∨ w = Φ.ε) ∧ IsReturn D Φ.F Φ.ε σ t h T γ τ w}

/-- The number of cuts below a height. -/
noncomputable def index (σ : ℤˣ) (t : ℝ) : ℕ :=
  {c ∈ Φ.cuts σ | c < t}.ncard

/-- The intervals between cuts. -/
def intervals : Set (ℤˣ × ℕ) :=
  {P | ∃ t ∈ Ioo 0 Φ.ε, t ∉ Φ.cuts P.1 ∧ Φ.index P.1 t = P.2}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- All cuts with their sides, as prongs and as returns to ends. -/
theorem ncard_cuts [Finite κ] : (Φ.cuts 1).Finite ∧ (Φ.cuts (-1)).Finite ∧
    (Φ.cuts 1).ncard + (Φ.cuts (-1)).ncard ≤ Nat.card κ + 4 := by
  classical
  set E : Set (ℤˣ × ℝ) := {P | ∃ h T γ τ w, P.2 ∈ Ioo 0 Φ.ε ∧ (w = 0 ∨ w = Φ.ε) ∧
    IsReturn D Φ.F Φ.ε P.1 P.2 h T γ τ w}
  choose! h T γ τ w hmem hw hR using fun P (hP : P ∈ E) => hP
  set f : ℤˣ × ℝ → ℤˣ × Bool := fun P => (τ P, decide (w P = 0))
  have hinj : InjOn f E := by
    intro P hP Q hQ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [f] at e1 e2
    have hww : w P = w Q := by
      rcases hw P hP with h1 | h1 <;> rcases hw Q hQ with h2 | h2 <;>
        simp [h1, h2, Φ.isTransversal.pos.ne'] at e2 ⊢
    obtain ⟨-, -, h3, h4, -⟩ := (hR P hP).symm.unique Φ.isTransversal
      (e1 ▸ hww ▸ (hR Q hQ).symm)
    exact Prod.ext h3 h4
  have hEf : E.Finite := Finite.of_finite_image (toFinite _) hinj
  have hEc : E.ncard ≤ 4 := by
    refine (ncard_le_ncard_of_injOn f (fun _ _ => mem_univ _) hinj finite_univ).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card]
    rfl
  set H : Set (ℤˣ × ℝ) := range fun a => (Φ.side a, Φ.height a)
  have hHc : H.ncard ≤ Nat.card κ := by
    simpa [H, ← image_univ, ncard_univ] using
      ncard_image_le (f := fun a => (Φ.side a, Φ.height a)) (s := univ) finite_univ
  have hsub : ∀ σ, Prod.mk σ '' Φ.cuts σ ⊆ H ∪ E := by
    rintro σ _ ⟨t, (⟨a, rfl, rfl⟩ | ⟨ht, h, T, γ, τ, w, hw, R⟩), rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨h, T, γ, τ, w, ht, hw, R⟩
  have hfin : (H ∪ E).Finite := (finite_range _).union hEf
  have hinj' : ∀ σ : ℤˣ, Function.Injective (Prod.mk σ : ℝ → ℤˣ × ℝ) := fun σ a b h =>
    (Prod.ext_iff.1 h).2
  have hfin' : ∀ σ, (Φ.cuts σ).Finite := fun σ =>
    Finite.of_finite_image (hfin.subset (hsub σ)) (hinj' σ).injOn
  refine ⟨hfin' 1, hfin' (-1), ?_⟩
  rw [← ncard_image_of_injective _ (hinj' 1), ← ncard_image_of_injective _ (hinj' (-1)),
    ← ncard_union_eq (disjoint_left.2 ?_) ((hfin' 1).image _) ((hfin' (-1)).image _)]
  · exact (ncard_le_ncard (union_subset (hsub 1) (hsub _)) hfin).trans
      ((ncard_union_le _ _).trans (add_le_add hHc hEc))
  · rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
    exact absurd (congrArg Prod.fst e) (by simp)

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The cuts on a side are finitely many. -/
theorem finite_cuts [Finite κ] (σ : ℤˣ) : (Φ.cuts σ).Finite := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [Φ.ncard_cuts.1, Φ.ncard_cuts.2.1]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **There are few intervals.** -/
theorem card_intervals_le [Finite κ] :
    Φ.intervals.Finite ∧ Φ.intervals.ncard ≤ Nat.card κ + 6 := by
  obtain ⟨h1, h2, hle⟩ := Φ.ncard_cuts
  set n := fun σ => (Φ.cuts σ).ncard
  have hsub : Φ.intervals ⊆
      Prod.mk 1 '' (Set.Iic (n 1)) ∪ Prod.mk (-1) '' (Set.Iic (n (-1))) := by
    rintro ⟨σ, k⟩ ⟨t, -, -, (rfl : Φ.index σ t = k)⟩
    have hb : Φ.index σ t ∈ Set.Iic (n σ) := ncard_le_ncard (sep_subset _ _) (Φ.finite_cuts σ)
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [Or.inl ⟨_, hb, rfl⟩, Or.inr ⟨_, hb, rfl⟩]
  have hfin := ((finite_Iic (n 1)).image (Prod.mk (1 : ℤˣ))).union
    ((finite_Iic (n (-1))).image (Prod.mk (-1 : ℤˣ)))
  refine ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ((ncard_union_le _ _).trans ?_)⟩
  have hI : ∀ m : ℕ, ∀ σ : ℤˣ, (Prod.mk σ '' Set.Iic m).ncard ≤ m + 1 := fun m σ =>
    (ncard_image_le (finite_Iic m)).trans
      (by rw [← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic])
  linarith [hI (n 1) 1, hI (n (-1)) (-1), show n 1 + n (-1) ≤ Nat.card κ + 4 from hle]

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Heights with the same index have no cut between them. -/
theorem notMem_of_index_eq {σ : ℤˣ} {t t' c : ℝ} (hfin : (Φ.cuts σ).Finite)
    (ht : t ∉ Φ.cuts σ) (ht' : t' ∉ Φ.cuts σ) (he : Φ.index σ t = Φ.index σ t')
    (hc : c ∈ uIcc t t') : c ∉ Φ.cuts σ := by
  intro hcm
  wlog hle : t ≤ t' generalizing t t'
  · exact this ht' ht he.symm (uIcc_comm t t' ▸ hc) (le_of_not_ge hle)
  rw [uIcc_of_le hle] at hc
  have hlt : c < t' := hc.2.lt_of_ne fun h => ht' (h ▸ hcm)
  exact he.not_lt (ncard_lt_ncard ⟨fun d hd => ⟨hd.1, hd.2.trans_le hle⟩,
    fun h => (h ⟨hcm, hlt⟩).2.not_ge hc.1⟩ (hfin.subset (sep_subset _ _)))

/-- **Rays off the cuts return to inner points.** -/
theorem exists_return (P : D.IsIrreducible) {σ : ℤˣ} {t : ℝ} (ht : t ∈ Ioo 0 Φ.ε)
    (htc : t ∉ Φ.cuts σ) :
    ∃ h T γ τ w, IsReturn D Φ.F Φ.ε σ t h T γ τ w ∧ w ∈ Ioo 0 Φ.ε := by
  have hF := Φ.isTransversal
  rcases exists_return_or_germ P hF σ (Ioo_subset_Icc_self ht) with
    ⟨h, T, γ, τ, w, R⟩ | ⟨h, L, hL, hh, hst, ⟨q, j, hq⟩, hfree⟩
  · refine ⟨h, T, γ, τ, w, R, R.end_mem.1.lt_of_ne fun e => htc (Or.inr ⟨ht, ?_⟩),
      R.end_mem.2.lt_of_ne fun e => htc (Or.inr ⟨ht, ?_⟩)⟩
    exacts [⟨h, T, γ, τ, w, Or.inl e.symm, R⟩, ⟨h, T, γ, τ, w, Or.inr e, R⟩]
  exfalso
  -- the ray is the reverse of a prong
  obtain ⟨π, hπ, hπq⟩ := exists_prong P.noSaddle q j
  have hπp : IsHProng D π := ⟨hπ, q, j, by
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with u hu using hπq u hu⟩
  have heq : EqOn π (fun v => h (L - v)) (Ioo 0 L) := by
    refine (hπ.mono Ioo_subset_Ioi_self).eqOn_of_germ (q := q) (k := 2 * j)
      (hh.comp_const_sub L fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩) ?_ hq
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with u hu using hπq u hu
  obtain ⟨a, γ, hγ⟩ := Φ.basis.2.1 π hπp
  obtain ⟨η, ⟨hη, hη'⟩, hstη⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hF.pos hL))
    (hst.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))).exists
  have hηε : η < Φ.ε := hη'.trans_le (min_le_left _ _)
  have hηL : η < L := hη'.trans_le (min_le_right _ _)
  have hlen : L - η ≤ Φ.len a := by
    by_contra! hlt
    have hm : Φ.len a ∈ Ioo 0 L := ⟨Φ.len_pos a, hlt.trans (by linarith)⟩
    refine hfree (L - Φ.len a) ⟨by linarith [hm.2], by linarith [Φ.len_pos a]⟩ ?_
    have e1 := heq hm
    simp only [hγ (Φ.len_pos a)] at e1
    rw [← e1, smul_mem_transversal]
    have := (Φ.arrive a).self_of_nhdsWithin self_mem_Ici
    simp at this
    exact this ▸ ⟨1, _, Ioo_subset_Icc_self (Φ.height_mem a), by simp⟩
  have hmem : L - η ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have e : γ • Φ.p a (L - η) = Φ.F (((((σ : ℤ) : ℝ) * η : ℝ) : ℂ) + t * I) := by
    have e1 := heq hmem
    simp only [hγ hmem.1, sub_sub_cancel, hstη] at e1
    simpa using e1
  have hx : |((σ : ℤ) : ℝ) * η| ≤ Φ.ε := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos hη, hηε.le]
  obtain ⟨-, hy, hside⟩ := Φ.meet_square P.noSaddle hx (Ioo_subset_Icc_self ht) hmem.1 hlen e
  refine htc (Or.inl ⟨a, ?_, hy.symm⟩)
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    rcases Int.units_eq_one_or (Φ.side a) with h1 | h1 <;> rw [h1] at hside ⊢ <;>
    simp at hside ⊢ <;> linarith

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Returns end off the cuts.** -/
theorem notMem_cuts_of_return (hns : D.NoSaddle) {σ τ : ℤˣ} {t w T : ℝ} {h : ℝ → X} {γ : G}
    (R : IsReturn D Φ.F Φ.ε σ t h T γ τ w) (ht : t ∈ Ioo 0 Φ.ε) : w ∉ Φ.cuts τ := by
  have hF := Φ.isTransversal
  rintro (⟨a, rfl, rfl⟩ | ⟨-, h', T', γ', τ', w', hw', R'⟩)
  · -- the reversed return runs back along the prong
    set g : ℝ → X := fun u => γ⁻¹ • h (T - u)
    obtain ⟨σ', hσ'⟩ := hprong_reparam (Φ.basis.1 a) R.symm.seg isPreconnected_Icc (t₀ := 0)
      ⟨le_rfl, R.pos.le⟩ (Φ.len_pos a) (by
        rw [R.symm.apply_zero hF]
        simpa using ((Φ.arrive a).self_of_nhdsWithin self_mem_Ici).symm)
    obtain ⟨u, ⟨hu, hu'⟩, ⟨hua, hur⟩⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min R.pos (Φ.len_pos a)))
      (((Φ.arrive a).and R.symm.start).filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self))).exists
    have huT : u < T := hu'.trans_le (min_le_left _ _)
    have hua' : u < Φ.len a := hu'.trans_le (min_le_right _ _)
    obtain ⟨hp1, hp2⟩ := hσ' u ⟨hu.le, huT.le⟩
    obtain rfl : σ' = -1 := by
      refine (Int.units_eq_one_or σ').resolve_left fun h => ?_
      subst h
      have := (hprong_eqOn_of_meet hns (Φ.basis.1 a) (Φ.basis.1 a) (sub_pos.2 hua') hp1
        (hua.trans (hur.symm.trans hp2))).1
      simp at this
      linarith
    obtain ⟨h1, h2⟩ := hσ' T ⟨R.pos.le, le_rfl⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, sub_zero, neg_mul,
      one_mul] at h1 h2
    exact Φ.free a _ ⟨h1, by linarith [R.pos]⟩ (h2 ▸ R.symm.length_mem hF)
  · obtain ⟨-, -, -, h4, -⟩ := R.symm.unique hF R'
    rcases hw' with rfl | rfl
    exacts [ht.1.ne' h4, ht.2.ne h4]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Returns miss the prongs.** -/
theorem return_ne_prong {σ τ : ℤˣ} {t w T s : ℝ} {h : ℝ → X} {γ γ' : G} {a : κ}
    (R : IsReturn D Φ.F Φ.ε σ t h T γ τ w) {u : ℝ} (hu : u ∈ Ioo 0 T) (hs : 0 < s)
    (hsT : s ≤ Φ.len a) : h u ≠ γ' • Φ.p a s := by
  intro e
  have hF := Φ.isTransversal
  obtain ⟨σ', hσ⟩ := hprong_reparam (isHProng_smul (Φ.basis.1 a) γ') R.seg isPreconnected_Icc
    (Ioo_subset_Icc_self hu) hs e
  obtain ⟨h0, h0'⟩ := hσ 0 ⟨le_rfl, R.pos.le⟩
  obtain ⟨hT, hT'⟩ := hσ T ⟨R.pos.le, le_rfl⟩
  have hge : ∀ {v : ℝ}, 0 < v → γ' • Φ.p a v ∈ transversal G Φ.F Φ.ε → Φ.len a ≤ v :=
    fun hv hm => le_of_not_gt fun hlt => Φ.free a _ ⟨hv, hlt⟩ (smul_mem_transversal.1 hm)
  have g0 := hge h0 (h0' ▸ R.apply_zero hF ▸ ⟨1, t, R.start_mem, by simp⟩)
  have gT := hge hT (hT' ▸ R.length_mem hF)
  rcases Int.units_eq_one_or σ' with rfl | rfl <;> simp at g0 gT <;> linarith [hu.1, hu.2]

/-- **Returns change the interval.** -/
theorem index_ne_of_return [ContinuousConstSMul G X] [Finite κ] (P : D.IsIrreducible)
    {σ τ : ℤˣ} {t w T : ℝ} {h : ℝ → X} {γ : G} (ht : t ∈ Ioo 0 Φ.ε) (htc : t ∉ Φ.cuts σ)
    (R : IsReturn D Φ.F Φ.ε σ t h T γ τ w) (hw : w ∈ Ioo 0 Φ.ε) :
    (τ, Φ.index τ w) ≠ (σ, Φ.index σ t) := by
  intro e
  obtain ⟨rfl, hidx⟩ := Prod.ext_iff.1 e
  have hF := Φ.isTransversal
  have hwc := Φ.notMem_cuts_of_return P.noSaddle R ht
  have hK : ∀ c ∈ uIcc t w, c ∈ Ioo 0 Φ.ε ∧ c ∉ Φ.cuts τ := fun c hc =>
    ⟨(ordConnected_Ioo.uIcc_subset ht hw) hc,
      Φ.notMem_of_index_eq (Φ.finite_cuts τ) htc hwc hidx.symm hc⟩
  -- the shifts of returns along the interval
  let Rel : ℝ → ℝ → Prop := fun a b => ∀ h' T' γ' τ' v, IsReturn D Φ.F Φ.ε τ a h' T' γ' τ' v →
    ∃ h'', IsReturn D Φ.F Φ.ε τ b h'' T' γ' τ' (v - ((τ * τ' : ℤˣ) : ℤ) * (b - a))
  have hloc : ∀ a ∈ uIcc t w, ∀ᶠ b in 𝓝[uIcc t w] a, Rel a b := by
    intro a ha
    obtain ⟨h₁, T₁, γ₁, τ₁, v₁, R₁, hv₁⟩ := Φ.exists_return P (hK a ha).1 (hK a ha).2
    filter_upwards [(R₁.eventually_shift hF (hK a ha).1 hv₁).filter_mono nhdsWithin_le_nhds]
      with b hb h' T' γ' τ' v R'
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := R₁.unique hF R'
    exact hb
  have htrans : ∀ a b c, a ∈ uIcc t w → b ∈ uIcc t w → c ∈ uIcc t w → Rel a b → Rel b c →
      Rel a c := by
    intro a b c _ _ _ h1 h2 h' T' γ' τ' v R'
    obtain ⟨h₁, R₁⟩ := h1 _ _ _ _ _ R'
    obtain ⟨h₂, R₂⟩ := h2 _ _ _ _ _ R₁
    refine ⟨h₂, ?_⟩
    convert R₂ using 1
    ring
  have hsymm : ∀ a b, a ∈ uIcc t w → b ∈ uIcc t w → Rel a b → Rel b a := by
    intro a b ha _ h1 h' T' γ' τ' v R'
    obtain ⟨h₁, T₁, γ₁, τ₁, v₁, R₁, -⟩ := Φ.exists_return P (hK a ha).1 (hK a ha).2
    obtain ⟨h₂, R₂⟩ := h1 _ _ _ _ _ R₁
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := R'.unique hF R₂
    refine ⟨h₁, ?_⟩
    convert R₁ using 1
    ring
  have hm : (t + w) / 2 ∈ uIcc t w := by
    rw [mem_uIcc]
    rcases le_total t w with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨h', R'⟩ := isPreconnected_uIcc.induction₂ Rel hloc htrans hsymm left_mem_uIcc hm
    _ _ _ _ _ R
  exact R'.ne_self hF P.noInvariantLeaf rfl (by simp; ring)

end Frame

end StandardForms.CurveGraph
