/-
Families of bordisms with coloured boundary that are not empty.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.NonemptyFibre

/-!
# Bordisms with coloured boundary that are not empty

A family of bordisms with coloured boundary that has a point has one over every parameter of the
family, and one whose box coordinates lie between the middles of the outer intervals.  Of the points
over a parameter one that lies least outside the middles is not outside: over the outer intervals
the family is a product, also along the coloured boundary, so that the point could be moved inwards.

* `Supplements.exists_mem_stableBdryTuple_of_nonempty`: there is a point over every parameter.
* `Supplements.exists_mem_stableBdryTuple_between_middles`: there is one between the middles.
-/

open Filter Topology HigherBord

namespace Supplements

/-- A function that measures how far a point of the interval `(a, b)` lies outside `[m, m']`: it
tends to `1` at the ends of the interval, and decreases in one direction at the points outside. -/
theorem exists_continuous_outside {a m m' b : ℝ} (h₁ : a < m) (h₂ : m ≤ m') (h₃ : m' < b) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t < 1 ↔ a < t ∧ t < b) ∧
      (∀ t, g t = 0 → m ≤ t ∧ t ≤ m') ∧
        ∀ t, 0 < g t → (t < m ∨ m' < t) ∧ ∃ w : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (t + ε * w) < g t := by
  have ha : 0 < m - a := sub_pos.2 h₁
  have hb : 0 < b - m' := sub_pos.2 h₃
  refine ⟨fun t => max 0 (max ((m - t) / (m - a)) ((t - m') / (b - m'))), by fun_prop,
    fun t => le_max_left _ _, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [max_lt_iff, zero_lt_one, true_and, div_lt_one ha, div_lt_one hb]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  · have h := max_le_iff.1 (ht.le.trans' (le_max_right 0 _))
    rw [div_le_iff₀ ha, div_le_iff₀ hb] at h
    constructor <;> linarith
  · have hε : ∀ {u v : ℝ}, u < v → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < v - u := fun huv =>
      Ioo_mem_nhdsGT (sub_pos.2 huv)
    rcases lt_or_ge t m with h | h
    · have hg : 0 < (m - t) / (m - a) := div_pos (sub_pos.2 h) ha
      refine ⟨.inl h, 1, (hε h).mono fun ε he => lt_max_of_lt_right (lt_max_of_lt_left ?_)⟩
      refine max_lt hg (max_lt (by gcongr; linarith [he.1]) (hg.trans_le' ?_))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [he.2]) hb.le
    · rcases lt_or_ge m' t with h' | h'
      · have hg : 0 < (t - m') / (b - m') := div_pos (sub_pos.2 h') hb
        refine ⟨.inr h', -1, (hε h').mono fun ε he => lt_max_of_lt_right (lt_max_of_lt_right ?_)⟩
        refine max_lt hg (max_lt (hg.trans_le' ?_) (by gcongr; linarith [he.1]))
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [he.2]) ha.le
      · refine absurd ht (not_lt.2 (max_le le_rfl (max_le ?_ ?_)))
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {m : ℕ} {M : Set E} {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}

/-- A linear map that is submersive on `M` at `x` stays so together with a linear functional, if
some tangent vector in its kernel is not in the kernel of the functional. -/
theorem isSubmersiveOnAt_prod (h : IsSubmersiveOnAt m M p T x) (q : E →ₗ[ℝ] ℝ) {v : E}
    (hv : v ∈ tangentSpace M x) (hq : q v ≠ 0) (hp : p v = 0) :
    IsSubmersiveOnAt m M (q.prod p) (Submodule.prod ⊤ T) x := by
  obtain ⟨hx, c, F, hc, hF, h₁, h₂⟩ := h
  have hFv : fderiv ℝ F x v = 0 := tangentSpace_le_ker hF hv
  refine ⟨hx, c, F, hc, hF, fun e he => ⟨trivial, h₁ e he⟩, ?_⟩
  rintro ⟨t, w⟩ ⟨-, hw⟩
  obtain ⟨e, he, rfl⟩ := h₂ w hw
  refine ⟨e + ((t - q e) / q v) • v, by simp [he, hFv], Prod.ext ?_ ?_⟩
  · change q (e + ((t - q e) / q v) • v) = t
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hq, add_sub_cancel]
  · change p (e + ((t - q e) / q v) • v) = p e
    rw [map_add, map_smul, hp, smul_zero, add_zero]

/-- A linear map that is submersive on `M` at `x` onto `T`, and that maps `M` to a translate of `T`,
maps neighbourhoods of `x` in `M` to neighbourhoods. -/
theorem eventually_exists_mem_of_isSubmersiveOnAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : IsSubmersiveOnAt m M p T x) (hM : ∀ y ∈ M, p y - p x ∈ T) {W : Set E} (hW : W ∈ 𝓝 x) :
    ∀ᶠ w : T in 𝓝 0, ∃ y ∈ M ∩ W, p y = p x + w := by
  obtain ⟨hx, c, F, -, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := h
  obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  have hπ' : ∀ w : T, π w = w := fun w => congrArg (fun t => t w) hπ
  let q : E →L[ℝ] T := LinearMap.toContinuousLinearMap (π ∘ₗ p)
  have hq : ∀ e, q e = π (p e) := fun _ => rfl
  have := FiniteDimensional.complete ℝ E
  have hΦ : HasStrictFDerivAt (fun e => (F e, q e)) ((fderiv ℝ F x).prod q) x :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk q.hasStrictFDerivAt
  have hr : ((fderiv ℝ F x).prod q).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, w⟩ -
    obtain ⟨e₁, he₁⟩ := hsurj a
    obtain ⟨e₂, he₂, hpe₂⟩ := hT ((w : G) - π (p e₁)) (T.sub_mem w.2 (π (p e₁)).2)
    refine ⟨e₁ + e₂, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F x (e₁ + e₂) = a
      rw [map_add, he₁, he₂, add_zero]
    · change q (e₁ + e₂) = w
      rw [map_add, hq, hq, hpe₂, map_sub, hπ', hπ', add_sub_cancel]
  have hFx : F x = 0 := ((Set.ext_iff.1 hMU x).1 ⟨hx, hxU⟩).1
  have hU' : (fun e => (F e, q e)) '' (U ∩ W) ∈ 𝓝 (F x, q x) := by
    rw [← hΦ.map_nhds_eq_of_surj hr]
    exact image_mem_map (inter_mem (hU.mem_nhds hxU) hW)
  have hg : Continuous fun w : T => ((0 : Fin c → ℝ), q x + w) :=
    continuous_const.prodMk (continuous_const.add continuous_id)
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := 0)
    (by rw [add_zero, ← hFx]; exact hU')] with w hw
  obtain ⟨y, ⟨hyU, hyW⟩, hy⟩ := hw
  have hyM : y ∈ M := ((Set.ext_iff.1 hMU y).2 ⟨congrArg Prod.fst hy, hyU⟩).1
  refine ⟨y, ⟨hyM, hyW⟩, ?_⟩
  have h₁ : π (p y - p x) = w := by
    rw [map_sub, sub_eq_iff_eq_add']
    exact congrArg Prod.snd hy
  have h₂ := hπ' ⟨_, hM y hyM⟩
  rw [← h₁, h₂, add_sub_cancel]

/-- Near a point of `M` on the side of `0` of a transversal linear functional `q`, the points of `M`
on this side take all nearby values of a linear map that is submersive on `M`. -/
theorem eventually_exists_mem_nonneg_of_isSubmersiveOnAt [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ G] (h : IsSubmersiveOnAt m M p T x) (hM : ∀ y ∈ M, p y - p x ∈ T)
    (q : E →ₗ[ℝ] ℝ) (h₀ : 0 ≤ q x)
    (hq : q x = 0 → ∃ v ∈ tangentSpace M x, q v ≠ 0 ∧ p v = 0) {W : Set E} (hW : W ∈ 𝓝 x) :
    ∀ᶠ w : T in 𝓝 0, ∃ y ∈ M ∩ W, 0 ≤ q y ∧ p y = p x + w := by
  rcases h₀.lt_or_eq with h₀ | h₀
  · filter_upwards [eventually_exists_mem_of_isSubmersiveOnAt h hM (inter_mem hW
      (q.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h₀)))]
      with w ⟨y, ⟨hy, hyW, hy₀⟩, hyw⟩
    exact ⟨y, ⟨hy, hyW⟩, le_of_lt hy₀, hyw⟩
  · obtain ⟨v, hv, hqv, hpv⟩ := hq h₀.symm
    have hM' : ∀ y ∈ M, q.prod p y - q.prod p x ∈ Submodule.prod ⊤ T :=
      fun y hy => ⟨trivial, hM y hy⟩
    have hcont : Continuous fun w : T =>
        (⟨(0, w), trivial, w.2⟩ : Submodule.prod (⊤ : Submodule ℝ ℝ) T) := by
      fun_prop
    filter_upwards [hcont.continuousAt.eventually (eventually_exists_mem_of_isSubmersiveOnAt
      (isSubmersiveOnAt_prod h q hv hqv hpv) hM' hW)] with w ⟨y, hy, hyw⟩
    exact ⟨y, hy, (h₀.trans (add_zero _).symm).le.trans_eq (congrArg Prod.fst hyw).symm,
      congrArg Prod.snd hyw⟩

section Family

variable {r n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)

/-- The simplex coordinates of two points of a family differ by a direction of the simplex. -/
theorem sub_mem_simplexDirection (s s' : ExtSimplex l) : s.1 - s'.1 ∈ simplexDirection l := by
  rw [mem_simplexDirection]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  exact (congrArg₂ _ s.2 s'.2).trans (sub_self 1)

/-- Near a point of a family of bordisms that lies over one of the intervals in the direction `i`,
and on the side of `0` of a transversal linear functional `q`, the points on this side take all
nearby values of the box coordinates from `i` on. -/
theorem eventually_exists_mem_boxCoordinates (q : Ambient r d l →ₗ[ℝ] ℝ) {x : Total r d l}
    (hx : x ∈ σ.M) (hx₀ : 0 ≤ q x.toAmbient) {i : Fin d} {j : Fin (k i + 1)}
    (ha : (σ.I i).a j x.2.2 ≤ x.2.1 i) (hb : x.2.1 i ≤ (σ.I i).b j x.2.2)
    (hq : q x.toAmbient = 0 → ∃ v ∈ verticalSpace σ.M x, q (v.1, v.2, 0) ≠ 0 ∧
      ∀ i', i ≤ i' → v.2 i' = 0) {W : Set (Ambient r d l)} (hW : W ∈ 𝓝 x.toAmbient) :
    ∀ᶠ w : {i' : Fin d // i ≤ i'} → ℝ in 𝓝 0, ∃ y ∈ σ.M, y.toAmbient ∈ W ∧ 0 ≤ q y.toAmbient ∧
      y.2.2 = x.2.2 ∧ ∀ i', y.2.1 i'.1 = x.2.1 i'.1 + w i' := by
  have hcont : Continuous fun w : {i' : Fin d // i ≤ i'} → ℝ =>
      (⟨(w, 0), trivial, Submodule.zero_mem _⟩ : (Submodule.prod ⊤ (simplexDirection l) :
        Submodule ℝ (({i' : Fin d // i ≤ i'} → ℝ) × (Fin (l + 1) → ℝ)))) := by
    fun_prop
  filter_upwards [hcont.continuousAt.eventually (eventually_exists_mem_nonneg_of_isSubmersiveOnAt
    (σ.cut_submersive i j x hx ha hb) (by
      rintro _ ⟨y, -, rfl⟩
      exact ⟨trivial, sub_mem_simplexDirection y.2.2 x.2.2⟩) q hx₀ (fun h => by
      obtain ⟨v, hv, hqv, hvi⟩ := hq h
      exact ⟨_, hv, hqv, Prod.ext (funext fun i' => hvi i'.1 i'.2) rfl⟩) hW)] with w hw
  obtain ⟨_, ⟨⟨y, hy, rfl⟩, hyW⟩, hyq, hyw⟩ := hw
  exact ⟨y, hy, hyW, hyq, Subtype.ext ((congrArg Prod.snd hyw).trans (add_zero _)),
    fun i' => congrFun (congrArg Prod.fst hyw) i'⟩

/-- The parameters over which a family of bordisms has a point on the side of `0` of a transversal
linear functional form an open set. -/
theorem isOpen_setOf_exists_mem_nonneg (q : Ambient r d l →ₗ[ℝ] ℝ)
    (hq : ∀ x ∈ σ.M, q x.toAmbient = 0 → ∃ v ∈ verticalSpace σ.M x, q (v.1, v.2, 0) ≠ 0) :
    IsOpen {s : ExtSimplex l | ∃ x ∈ σ.M, 0 ≤ q x.toAmbient ∧ x.2.2 = s} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, hx₀, rfl⟩
  have hcont : Continuous fun s : ExtSimplex l =>
      (⟨s.1 - x.2.2.1, sub_mem_simplexDirection s x.2.2⟩ : simplexDirection l) := by
    fun_prop
  have h := eventually_exists_mem_nonneg_of_isSubmersiveOnAt (σ.submersion x hx) (by
    rintro _ ⟨y, -, rfl⟩
    exact sub_mem_simplexDirection y.2.2 x.2.2) q hx₀ (fun h => by
    obtain ⟨v, hv, hqv⟩ := hq x hx h
    exact ⟨_, hv, hqv, rfl⟩) univ_mem
  have h₀ : (⟨x.2.2.1 - x.2.2.1, sub_mem_simplexDirection x.2.2 x.2.2⟩ : simplexDirection l) = 0 :=
    Subtype.ext (sub_self _)
  filter_upwards [hcont.continuousAt.eventually (h₀ ▸ h)] with s hs
  obtain ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, hyq, hyw⟩ := hs
  exact ⟨y, hy, hyq, Subtype.ext (hyw.trans (add_sub_cancel x.2.2.1 s.1))⟩

/-- If a family of bordisms has a point over `s` on the side of `0` of a transversal linear
functional `q`, it has one that lies, in every direction, between the middle of the first and the
middle of the last interval. -/
theorem exists_mem_between_middles (q : Ambient r d l →ₗ[ℝ] ℝ)
    (hq : ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ x ∈ σ.M, q x.toAmbient = 0 →
      (σ.I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (σ.I i).b j x.2.2 →
        ∃ v ∈ verticalSpace σ.M x, q (v.1, v.2, 0) ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0)
    {x₀ : Total r d l} (hx₀ : x₀ ∈ σ.M) (h₀ : 0 ≤ q x₀.toAmbient) :
    ∃ x ∈ σ.M, 0 ≤ q x.toAmbient ∧ x.2.2 = x₀.2.2 ∧ ∀ i,
      ((σ.I i).a 0 x₀.2.2 + (σ.I i).b 0 x₀.2.2) / 2 ≤ x.2.1 i ∧
        x.2.1 i ≤ ((σ.I i).a (Fin.last _) x₀.2.2 + (σ.I i).b (Fin.last _) x₀.2.2) / 2 := by
  set s := x₀.2.2 with hs
  -- how far a point lies outside, in every direction
  have hg := fun i : Fin d => exists_continuous_outside
    (a := (σ.I i).a 0 s) (m := ((σ.I i).a 0 s + (σ.I i).b 0 s) / 2)
    (m' := ((σ.I i).a (Fin.last _) s + (σ.I i).b (Fin.last _) s) / 2)
    (b := (σ.I i).b (Fin.last _) s)
    (by linarith [(σ.I i).lt 0 s])
    (by linarith [(σ.I i).a_mono 0 (Fin.last _) (Fin.zero_le _) s,
      (σ.I i).b_mono 0 (Fin.last _) (Fin.zero_le _) s])
    (by linarith [(σ.I i).lt (Fin.last _) s])
  choose g hgc hg₀ hg₁ hgm hgt using hg
  let f : Total r d l → ℝ := fun x => ‖fun i => g i (x.2.1 i)‖
  have hf : Continuous f := by
    refine continuous_norm.comp (continuous_pi fun i => (hgc i).comp ?_)
    fun_prop
  have hf₁ : f x₀ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    rw [Real.norm_of_nonneg (hg₀ i _)]
    exact (hg₁ i _).2 (σ.subset_box x₀ hx₀ i)
  -- the points that lie no further outside than `x₀` form a compact set
  have hK : IsCompact {t : Fin d → ℝ | ‖fun i => g i (t i)‖ ≤ f x₀} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
      isCompact_Icc (a := (σ.I i).a 0 s) (b := (σ.I i).b (Fin.last _) s)) ?_ fun t ht i _ => ?_
    · exact isClosed_le (continuous_norm.comp (continuous_pi fun i =>
        (hgc i).comp (continuous_apply i))) continuous_const
    · have := (hg₁ i (t i)).1 (((le_abs_self _).trans
        (norm_le_pi_norm (fun i => g i (t i)) i)).trans_lt (lt_of_le_of_lt ht hf₁))
      exact ⟨this.1.le, this.2.le⟩
  have hqc : Continuous fun x : Total r d l => q x.toAmbient := by
    refine q.continuous_of_finiteDimensional.comp ?_
    unfold Total.toAmbient
    fun_prop
  have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' ({t : Fin d → ℝ | ‖fun i => g i (t i)‖ ≤ f x₀} ×ˢ {s}) ∩
      {x | 0 ≤ q x.toAmbient}) := by
    refine (σ.proper _ ?_ (hK.prod isCompact_singleton)).inter_right
      (isClosed_le continuous_const hqc)
    rintro ⟨t, s'⟩ ⟨ht, rfl : s' = s⟩ i
    exact (hg₁ i (t i)).1 (((le_abs_self _).trans (norm_le_pi_norm (fun i => g i (t i)) i)).trans_lt
      (lt_of_le_of_lt ht hf₁))
  obtain ⟨x, ⟨⟨hx, hxf, hxs : x.2.2 = s⟩, hxq⟩, hmin⟩ := hC.exists_isMinOn
    ⟨x₀, ⟨hx₀, le_refl (f x₀), rfl⟩, h₀⟩ hf.continuousOn
  refine ⟨x, hx, hxq, hxs, fun i => hgm i _ ?_⟩
  -- a point where the distance is least lies nowhere outside
  have hfx : f x = 0 := by
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hle : ∀ i, g i (x.2.1 i) ≤ f x := fun i =>
      (le_abs_self _).trans (norm_le_pi_norm (fun i => g i (x.2.1 i)) i)
    have hex : ∃ i, g i (x.2.1 i) = f x := by
      by_contra! hall
      refine lt_irrefl (f x) ((pi_norm_lt_iff hpos).2 fun i => ?_)
      rw [Real.norm_of_nonneg (hg₀ i _)]
      exact lt_of_le_of_ne (hle i) (hall i)
    obtain ⟨i₀, hi₀, hfirst⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d))
      {i | g i (x.2.1 i) = f x} hex
    -- this direction lies over the first or the last interval
    have hbox := σ.subset_box x hx i₀
    rw [hxs] at hbox
    obtain ⟨j, hja, hjb⟩ : ∃ j, (σ.I i₀).a j x.2.2 ≤ x.2.1 i₀ ∧ x.2.1 i₀ ≤ (σ.I i₀).b j x.2.2 := by
      rw [hxs]
      rcases (hgt i₀ _ (hpos.trans_eq hi₀.symm)).1 with h | h
      · exact ⟨0, hbox.1.le, by linarith [(σ.I i₀).lt 0 s]⟩
      · exact ⟨Fin.last _, by linarith [(σ.I i₀).lt (Fin.last _) s], hbox.2.le⟩
    -- directions in which all distances from this one on decrease
    have hu : ∀ i' : {i' : Fin d // i₀ ≤ i'}, ∃ w : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        g i'.1 (x.2.1 i'.1 + ε * w) < f x := fun i' => by
      rcases (hg₀ i'.1 (x.2.1 i'.1)).lt_or_eq with h | h
      · obtain ⟨w, hw⟩ := (hgt i'.1 _ h).2
        exact ⟨w, hw.mono fun ε hε => hε.trans_le (hle i'.1)⟩
      · exact ⟨0, .of_forall fun ε => by rw [mul_zero, add_zero, ← h]; exact hpos⟩
    choose u hu using hu
    have hW : {e : Ambient r d l | ∀ i, i < i₀ → g i (e.2.1 i) < f x} ∈ 𝓝 x.toAmbient := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i < i₀
      · have hc : Continuous fun e : Ambient r d l => g i (e.2.1 i) := (hgc i).comp (by fun_prop)
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_of_le_of_ne (hle i)
          fun h => hfirst i h hi))] with e he _
        exact he
      · exact .of_forall fun _ h => absurd h hi
    have htend : Tendsto (fun ε : ℝ => ε • u) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => ε • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨y, hy, hyW, hyq, hys, hyi⟩, hε⟩ := ((htend.eventually
      (eventually_exists_mem_boxCoordinates σ q hx hxq hja hjb
        (fun h => hq i₀ j x hx h hja hjb) hW)).and (eventually_all.2 hu)).exists
    have hfy : f y < f x := (pi_norm_lt_iff hpos).2 fun i => by
      rw [Real.norm_of_nonneg (hg₀ i _)]
      rcases lt_or_ge i i₀ with h | h
      · exact hyW i h
      · rw [hyi ⟨i, h⟩]
        exact hε ⟨i, h⟩
    exact (hmin ⟨⟨hy, hfy.le.trans hxf, hys.trans hxs⟩, hyq⟩).not_gt hfy
  exact le_antisymm (((le_abs_self _).trans (norm_le_pi_norm (fun i => g i (x.2.1 i)) i)).trans
    hfx.le) (hg₀ i _)

/-- The parameters over which a family of bordisms has a point on the side of `0` of a transversal
linear functional form a closed set. -/
theorem isClosed_setOf_exists_mem (q : Ambient r d l →ₗ[ℝ] ℝ)
    (hq : ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ x ∈ σ.M, q x.toAmbient = 0 →
      (σ.I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (σ.I i).b j x.2.2 →
        ∃ v ∈ verticalSpace σ.M x, q (v.1, v.2, 0) ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0) :
    IsClosed {s : ExtSimplex l | ∃ x ∈ σ.M, 0 ≤ q x.toAmbient ∧ x.2.2 = s} := by
  refine isClosed_of_closure_subset fun s hs => ?_
  have : LocallyCompactSpace (ExtSimplex l) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).locallyCompactSpace
  -- near `s` the middles of the outer intervals stay in a compact box
  let lo : Fin d → ℝ := fun i => (3 * (σ.I i).a 0 s + (σ.I i).b 0 s) / 4
  let up : Fin d → ℝ := fun i => ((σ.I i).a (Fin.last _) s + 3 * (σ.I i).b (Fin.last _) s) / 4
  have hV : {s' : ExtSimplex l | ∀ i, ((σ.I i).a 0 s' < lo i ∧
      lo i < ((σ.I i).a 0 s' + (σ.I i).b 0 s') / 2) ∧
        ((σ.I i).a (Fin.last _) s' + (σ.I i).b (Fin.last _) s') / 2 < up i ∧
          up i < (σ.I i).b (Fin.last _) s'} ∈ 𝓝 s := by
    refine eventually_all.2 fun i => ?_
    have ha := fun j => ((σ.I i).continuous_a j).continuousAt (x := s)
    have hb := fun j => ((σ.I i).continuous_b j).continuousAt (x := s)
    have h₀ := (σ.I i).lt 0 s
    have h₁ := (σ.I i).lt (Fin.last _) s
    refine (((ha 0).eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt (((ha 0).add (hb 0)).div_const 2) ?_)).and
      (((((ha _).add (hb _)).div_const 2).eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt (hb _) ?_)) <;>
      simp only [lo, up, Pi.add_apply] <;> linarith
  obtain ⟨N, hN, hNV, hNc⟩ := LocallyCompactSpace.local_compact_nhds s _ hV
  have hqc : Continuous fun x : Total r d l => q x.toAmbient := by
    refine q.continuous_of_finiteDimensional.comp ?_
    unfold Total.toAmbient
    fun_prop
  have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' ((Set.univ.pi fun i => Set.Icc (lo i) (up i)) ×ˢ N) ∩
      {x | 0 ≤ q x.toAmbient}) := by
    refine (σ.proper _ ?_ ((isCompact_univ_pi fun i => isCompact_Icc).prod hNc)).inter_right
      (isClosed_le continuous_const hqc)
    rintro ⟨t, s'⟩ ⟨ht, hs'⟩ i
    exact ⟨(hNV hs' i).1.1.trans_le (ht i trivial).1, (ht i trivial).2.trans_lt (hNV hs' i).2.2⟩
  have hcl := (hC.image (f := fun x : Total r d l => x.2.2) (by fun_prop)).isClosed
  have hmem : s ∈ closure ((fun x : Total r d l => x.2.2) '' (σ.M ∩ Prod.snd ⁻¹'
      ((Set.univ.pi fun i => Set.Icc (lo i) (up i)) ×ˢ N) ∩ {x | 0 ≤ q x.toAmbient})) := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨s', ⟨hs't, hs'N⟩, x₀, hx₀, h₀, rfl⟩ := mem_closure_iff_nhds.1 hs _ (inter_mem ht hN)
    obtain ⟨x, hx, hxq, hxs, hxi⟩ := exists_mem_between_middles σ q hq hx₀ h₀
    refine ⟨x₀.2.2, hs't, x, ⟨⟨hx, fun i _ => ?_, hxs ▸ hs'N⟩, hxq⟩, hxs⟩
    exact ⟨(hNV hs'N i).1.2.le.trans (hxi i).1, (hxi i).2.trans (hNV hs'N i).2.1.le⟩
  rw [hcl.closure_eq] at hmem
  obtain ⟨x, ⟨⟨hx, -⟩, hxq⟩, hxs⟩ := hmem
  exact ⟨x, hx, hxq, hxs⟩

end Family

section Coloured

open Bundle

variable {r n d l m' : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : X → Type} [∀ x, AddCommGroup (B x)]
  [∀ x, Module ℝ (B x)] [TopologicalSpace (TotalSpace F B)] [∀ x, TopologicalSpace (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]

/-- The first coordinate in `ℝ^∞`, as a linear functional. -/
def firstCoordinate (r d l : ℕ) : Ambient r d l →ₗ[ℝ] ℝ where
  toFun e := extendZero r e.1 0
  map_add' e e' := by
    unfold extendZero
    split_ifs <;> simp
  map_smul' c e := by
    unfold extendZero
    split_ifs <;> simp

/-- A bordism with coloured boundary comes from a family of bordisms that crosses the hyperplane
transversally, as the part over the half-space. -/
theorem exists_pBordSimplex_of_stableBdryTuple (p : StableBdryTuple F B n d m' k l) (β : Fin m') :
    ∃ (r : ℕ) (σ : PBordSimplex r n d k l), σ.I = p.1.1 ∧
      (∀ x : TotalInf d l, (∃ z ∈ p.1.2 β, z.1.1 = x) ↔
        ∃ y ∈ σ.M, 0 ≤ firstCoordinate r d l y.toAmbient ∧ y.toInf = x) ∧
      (∀ x ∈ σ.M, firstCoordinate r d l x.toAmbient = 0 →
        ∃ v ∈ verticalSpace σ.M x, firstCoordinate r d l (v.1, v.2, 0) ≠ 0) ∧
      ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ x ∈ σ.M, firstCoordinate r d l x.toAmbient = 0 →
        (σ.I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (σ.I i).b j x.2.2 →
          ∃ v ∈ verticalSpace σ.M x, firstCoordinate r d l (v.1, v.2, 0) ≠ 0 ∧
            ∀ i', i ≤ i' → v.2 i' = 0 := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσ⟩ := hr β
  have hp : p.1.2 β = σ.graphInf ∩ GraphInf.halfSpace F B d l := by rw [hG β, hσ]
  have htr' := htr β
  rw [← hσ] at htr'
  have hv : ∀ x ∈ σ.M, ∀ z' ∈ σ.graphInf, z'.1.1 = x.toInf → z'.1.2.1 0 ≠ 0 →
      ∃ v ∈ verticalSpace σ.M x, firstCoordinate r d l (v.1, v.2, 0) ≠ 0 ∧ v.2 = z'.1.2.2 := by
    rintro x hx _ ⟨w, rfl⟩ hw h₀
    obtain rfl : w.1.1 = x := Total.toInf_injective hw
    exact ⟨w.1.2, w.2.2, h₀, rfl⟩
  refine ⟨r, σ.toPBordSimplex, hσI.trans hI, fun x => ?_, fun x hx h₀ => ?_,
    fun i j x hx h₀ ha hb => ?_⟩
  · rw [hp]
    constructor
    · rintro ⟨_, ⟨⟨w, rfl⟩, hw⟩, rfl⟩
      exact ⟨w.1.1, w.2.1, hw, rfl⟩
    · rintro ⟨y, hy, hy₀, rfl⟩
      obtain ⟨z, hz, hzy⟩ := σ.exists_mem_graphInf_of_mem hy
      refine ⟨z, ⟨hz, ?_⟩, hzy⟩
      change 0 ≤ z.1.1.1 0
      rw [hzy]
      exact hy₀
  · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    obtain ⟨z', hz', hzz, h⟩ := htr'.1 z hz (by rw [hzx]; exact h₀)
    obtain ⟨v, hv, hv₀, -⟩ := hv x hx z' hz' (hzz.trans hzx) h
    exact ⟨v, hv, hv₀⟩
  · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    rw [hσI.trans hI] at ha hb
    obtain ⟨z', hz', hzz, h, hbox⟩ := htr'.2 i j z hz (by rw [hzx]; exact h₀)
      (by rw [hzx]; exact ha) (by rw [hzx]; exact hb)
    obtain ⟨v, hv, hv₀, hv₂⟩ := hv x hx z' hz' (hzz.trans hzx) h
    exact ⟨v, hv, hv₀, fun i' hi' => (congrFun hv₂ i').trans (hbox i' hi')⟩

/-- A family of bordisms with coloured boundary that is not empty has a point over every
parameter. -/
theorem exists_mem_stableBdryTuple_of_nonempty (p : StableBdryTuple F B n d m' k l) (β : Fin m')
    (h : (p.1.2 β).Nonempty) (s : ExtSimplex l) : ∃ z ∈ p.1.2 β, z.1.1.2.2 = s := by
  obtain ⟨r, σ, -, hσ, h₁, h₂⟩ := exists_pBordSimplex_of_stableBdryTuple p β
  have := ExtSimplex.preconnectedSpace l
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, hx, hx₀, -⟩ := (hσ z.1.1).1 ⟨z, hz, rfl⟩
  have hs : s ∈ {s : ExtSimplex l | ∃ x ∈ σ.M, 0 ≤ firstCoordinate r d l x.toAmbient ∧
      x.2.2 = s} := by
    rw [IsClopen.eq_univ ⟨isClosed_setOf_exists_mem σ _ h₂, isOpen_setOf_exists_mem_nonneg σ _ h₁⟩
      ⟨x.2.2, x, hx, hx₀, rfl⟩]
    trivial
  obtain ⟨y, hy, hy₀, rfl⟩ := hs
  obtain ⟨z', hz', hzy⟩ := (hσ y.toInf).2 ⟨y, hy, hy₀, rfl⟩
  exact ⟨z', hz', congrArg (fun t => t.2.2) hzy⟩

/-- A bordism with coloured boundary that is not empty has a point that lies, in every direction,
between the middle of the first and the middle of the last interval. -/
theorem exists_mem_stableBdryTuple_between_middles (p : StableBdryTuple F B n d m' k l) (β : Fin m')
    {z : GraphInf F B d l} (hz : z ∈ p.1.2 β) :
    ∃ z' ∈ p.1.2 β, z'.1.1.2.2 = z.1.1.2.2 ∧ ∀ i,
      ((p.1.1 i).a 0 z.1.1.2.2 + (p.1.1 i).b 0 z.1.1.2.2) / 2 ≤ z'.1.1.2.1 i ∧
        z'.1.1.2.1 i ≤
          ((p.1.1 i).a (Fin.last _) z.1.1.2.2 + (p.1.1 i).b (Fin.last _) z.1.1.2.2) / 2 := by
  obtain ⟨r, σ, hI, hσ, -, h₂⟩ := exists_pBordSimplex_of_stableBdryTuple p β
  obtain ⟨x, hx, hx₀, hxz⟩ := (hσ z.1.1).1 ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hy₀, hys, hyi⟩ := exists_mem_between_middles σ _ h₂ hx hx₀
  obtain ⟨z', hz', hzy⟩ := (hσ y.toInf).2 ⟨y, hy, hy₀, rfl⟩
  have hs : x.2.2 = z.1.1.2.2 := congrArg (fun t => t.2.2) hxz
  rw [hI, hs] at hyi
  refine ⟨z', hz', ?_, fun i => ?_⟩
  · rw [hzy]
    exact hys.trans hs
  · rw [hzy]
    exact hyi i

end Coloured

end Supplements
