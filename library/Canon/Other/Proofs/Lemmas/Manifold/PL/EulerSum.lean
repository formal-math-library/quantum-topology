import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Euler sums of bounded relatively open convex sets

If an integral combination of the indicators of finitely many bounded relatively open convex sets
vanishes, then so does the combination of their Euler signs `(-1) ^ dim`. The proof cuts by the
levels of a linear form and sums the jumps on the line.
-/

open Set Module Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex set is relatively open if each of its segments extends a little beyond its ends
inside the set. -/
structure IsRelOpenConvex (C : Set E) : Prop where
  convex : Convex ℝ C
  exists_extend : ∀ x ∈ C, ∀ y ∈ C, ∃ ε > (0 : ℝ), x + ε • (x - y) ∈ C

variable {C : Set E} {x v : E}

/-- From each of its points a relatively open convex set extends in each direction of its span. -/
theorem IsRelOpenConvex.exists_add_smul_mem (hC : IsRelOpenConvex C) (hx : x ∈ C)
    (hv : v ∈ vectorSpan ℝ C) : ∃ ε > (0 : ℝ), x + ε • v ∈ C ∧ x - ε • v ∈ C := by
  have shrink : ∀ {w : E} {e e' : ℝ}, x + e • w ∈ C → 0 < e' → e' ≤ e → x + e' • w ∈ C := by
    intro w e e' h he' hle
    have he : 0 < e := he'.trans_le hle
    have hmem := hC.convex.add_smul_mem hx (y := e • w) h
      (t := e' / e) ⟨(div_pos he' he).le, (div_le_one he).2 hle⟩
    rwa [smul_smul, div_mul_cancel₀ _ he.ne'] at hmem
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨e, he, hmem⟩ := hC.exists_extend x hx y hy
    refine ⟨min e 1, by positivity, shrink (e := 1) (by simpa using hy) (by positivity)
      (min_le_right _ _), ?_⟩
    have hmem' : x + e • (-(y - x)) ∈ C := by simpa using hmem
    have := shrink hmem' (show 0 < min e 1 by positivity) (min_le_left _ _)
    rwa [smul_neg, ← sub_eq_add_neg] at this
  | zero => exact ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
  | add a b _ _ ha hb =>
    obtain ⟨e₁, he₁, ha⟩ := ha
    obtain ⟨e₂, he₂, hb⟩ := hb
    have hm : 0 < min e₁ e₂ := lt_min he₁ he₂
    have h1 := shrink ha.1 hm (min_le_left _ _)
    have h2 := shrink hb.1 hm (min_le_right _ _)
    have h1' := shrink (w := -a) (by simpa [← sub_eq_add_neg] using ha.2) hm (min_le_left _ _)
    have h2' := shrink (w := -b) (by simpa [← sub_eq_add_neg] using hb.2) hm (min_le_right _ _)
    refine ⟨min e₁ e₂ / 2, by positivity, ?_, ?_⟩
    · convert hC.convex h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        using 1
      match_scalars <;> ring
    · convert hC.convex h1' h2' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) using 1
      match_scalars <;> ring
  | smul a b _ hb =>
    obtain ⟨e, he, hb₁, hb₂⟩ := hb
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact ⟨e / -a, div_pos he (neg_pos.2 ha),
        by rw [smul_smul, div_neg, neg_mul, div_mul_cancel₀ _ ha.ne, neg_smul, ← sub_eq_add_neg]
           exact hb₂,
        by rw [smul_smul, div_neg, neg_mul, div_mul_cancel₀ _ ha.ne, neg_smul, sub_neg_eq_add]
           exact hb₁⟩
    · exact ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
    · refine ⟨e / a, div_pos he ha, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ ha.ne']
      exact ⟨hb₁, hb₂⟩

/-- A level of a linear form on a relatively open convex set is relatively open convex. -/
theorem IsRelOpenConvex.inter_level (hC : IsRelOpenConvex C) (φ : E →ₗ[ℝ] ℝ) (t : ℝ) :
    IsRelOpenConvex (C ∩ {x | φ x = t}) := by
  refine ⟨hC.convex.inter (convex_hyperplane φ.isLinear t), ?_⟩
  rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩
  obtain ⟨e, he, h⟩ := hC.exists_extend x hx y hy
  exact ⟨e, he, h, by simp_all⟩

/-- The span of a level of a linear form on a relatively open convex set. -/
theorem IsRelOpenConvex.vectorSpan_inter_level (hC : IsRelOpenConvex C) (φ : E →ₗ[ℝ] ℝ) {t : ℝ}
    (h : (C ∩ {x | φ x = t}).Nonempty) :
    vectorSpan ℝ (C ∩ {x | φ x = t}) = vectorSpan ℝ C ⊓ LinearMap.ker φ := by
  obtain ⟨x, hx, hxt⟩ := h
  refine le_antisymm (le_inf (vectorSpan_mono ℝ inter_subset_left) ?_) fun v hv ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [vsub_eq_sub, show φ a = t from ha.2, show φ b = t from hb.2]
  · obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.1 hv
    obtain ⟨e, he, hmem, -⟩ := hC.exists_add_smul_mem hx hv₁
    have hlevel : φ (x + e • v) = t := by
      rw [map_add, map_smul, LinearMap.mem_ker.1 hv₂, smul_zero, add_zero]; exact hxt
    have := vsub_mem_vectorSpan ℝ (s := C ∩ {x | φ x = t}) (p₁ := x + e • v) (p₂ := x)
      ⟨hmem, hlevel⟩ ⟨hx, hxt⟩
    rw [vsub_eq_sub, add_sub_cancel_left] at this
    simpa [smul_smul, inv_mul_cancel₀ he.ne'] using Submodule.smul_mem _ e⁻¹ this

/-- The image of a bounded relatively open convex set under a linear form which is not constant on
it is an open interval. -/
theorem IsRelOpenConvex.image_eq_Ioo [FiniteDimensional ℝ E] (hC : IsRelOpenConvex C)
    (hb : Bornology.IsBounded C) (φ : E →ₗ[ℝ] ℝ) (hφ : ∃ a ∈ C, ∃ b ∈ C, φ a ≠ φ b) :
    φ '' C = Ioo (sInf (φ '' C)) (sSup (φ '' C)) := by
  obtain ⟨a, ha, b, hb', hab⟩ := hφ
  have hbdd : Bornology.IsBounded (φ '' C) :=
    (LinearMap.toContinuousLinearMap φ).lipschitz.isBounded_image hb
  have hne : (φ '' C).Nonempty := ⟨_, a, ha, rfl⟩
  have hends : ∀ u ∈ φ '' C, ∃ l ∈ φ '' C, ∃ r ∈ φ '' C, l < u ∧ u < r := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ C, φ y ≠ φ x := by
      by_cases h : φ a = φ x
      · exact ⟨b, hb', fun h' ↦ hab (h.trans h'.symm)⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨e, he, hmem⟩ := hC.exists_extend x hx y hy
    have hval : φ (x + e • (x - y)) = φ x + e * (φ x - φ y) := by simp
    rcases lt_or_gt_of_ne hyx with h | h
    · exact ⟨φ y, ⟨y, hy, rfl⟩, _, ⟨_, hmem, rfl⟩, h, by rw [hval]; nlinarith⟩
    · exact ⟨_, ⟨_, hmem, rfl⟩, φ y, ⟨y, hy, rfl⟩, by rw [hval]; nlinarith, h⟩
  refine subset_antisymm (fun u hu ↦ ?_) fun u hu ↦ ?_
  · obtain ⟨l, hl, r, hr, hlu, hur⟩ := hends u hu
    exact ⟨(csInf_le hbdd.bddBelow hl).trans_lt hlu, hur.trans_le (le_csSup hbdd.bddAbove hr)⟩
  · obtain ⟨l, hl, hlu⟩ := exists_lt_of_csInf_lt hne hu.1
    obtain ⟨r, hr, hur⟩ := exists_lt_of_lt_csSup hne hu.2
    exact (hC.convex.linear_image φ).ordConnected.out hl hr ⟨hlu.le, hur.le⟩

/-- A linear form which is not zero on a subspace cuts its dimension by one. -/
theorem finrank_inf_ker_add_one [FiniteDimensional ℝ E] (V : Submodule ℝ E) (φ : E →ₗ[ℝ] ℝ)
    (hV : ¬ V ≤ LinearMap.ker φ) :
    finrank ℝ ↥(V ⊓ LinearMap.ker φ) + 1 = finrank ℝ V := by
  have hne : φ.domRestrict V ≠ 0 := fun h ↦ hV fun v hv ↦ LinearMap.congr_fun h ⟨v, hv⟩
  have h1 : finrank ℝ (LinearMap.range (φ.domRestrict V)) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self]
  have h2 : finrank ℝ ↥(V ⊓ LinearMap.ker φ) = finrank ℝ (LinearMap.ker (φ.domRestrict V)) := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, ← Submodule.map_comap_subtype V]
    exact (Submodule.equivSubtypeMap V _).finrank_eq.symm
  have := (φ.domRestrict V).finrank_range_add_finrank_ker
  omega

/-- Over a finite set of reals containing both ends, the jumps to the right of the indicator of an
open interval add up to minus one. -/
theorem sum_jump_Ioo {T : Finset ℝ} {a b η : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hη : 0 < η) (hsep : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + η < t') :
    ∑ t ∈ T, ((Ioo a b).indicator (1 : ℝ → ℤ) t - (Ioo a b).indicator 1 (t + η)) = -1 := by
  classical
  rw [Finset.sum_eq_single_of_mem a ha fun t ht hne ↦ ?_]
  · simp [hη, hsep a ha b hb hab]
  rcases lt_or_gt_of_ne hne with h | h
  · have := hsep t ht a ha h
    simp [indicator, h.not_gt, this.not_gt]
  · rcases lt_or_ge t b with h' | h'
    · simp [indicator, h, h', hsep t ht b hb h', show a < t + η by linarith]
    · simp [indicator, h'.not_gt, show ¬ t + η < b by linarith]

open Classical in
/-- The induction for the Euler relation, on the dimension of a plane holding all the sets. -/
theorem sum_neg_one_pow_eq_zero_aux [FiniteDimensional ℝ E] {ι : Type*} (n : ℕ) :
    ∀ (s : Finset ι) (C : ι → Set E) (c : ι → ℤ), (∀ i ∈ s, IsRelOpenConvex (C i)) →
      (∀ i ∈ s, (C i).Nonempty) → (∀ i ∈ s, Bornology.IsBounded (C i)) →
      (∀ x, ∑ i ∈ s, (C i).indicator (fun _ ↦ c i) x = 0) →
      ∀ (W : Submodule ℝ E) (p : E), finrank ℝ W ≤ n → (∀ i ∈ s, ∀ x ∈ C i, x - p ∈ W) →
      ∑ i ∈ s, c i * (-1) ^ finrank ℝ (vectorSpan ℝ (C i)) = 0 := by
  induction n with
  | zero =>
    intro s C c _ hne _ h W p hW hsub
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)
    have hC : ∀ i ∈ s, C i = {p} := fun i hi ↦ eq_singleton_iff_nonempty_unique_mem.2
      ⟨hne i hi, fun x hx ↦ sub_eq_zero.1 (by simpa [hW0] using hsub i hi x hx)⟩
    rw [← h p]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hC i hi, vectorSpan_singleton, finrank_bot, pow_zero, mul_one,
      indicator_of_mem (mem_singleton p)]
  | succ n ih =>
    intro s C c hC hne hb h W p hW hsub
    by_cases hWn : finrank ℝ W ≤ n
    · exact ih s C c hC hne hb h W p hWn hsub
    obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot
      (fun h0 ↦ hWn (by rw [h0, finrank_bot]; exact Nat.zero_le _))
    obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] ℝ, φ w ≠ 0 := by
      by_contra! h'
      exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℝ w).1 h')
    have hW' : finrank ℝ ↥(W ⊓ LinearMap.ker φ) ≤ n := by
      have := finrank_inf_ker_add_one W φ fun hle ↦ hφ (hle hw)
      omega
    let a : ι → ℝ → ℤ := fun i t ↦ if (C i ∩ {x | φ x = t}).Nonempty
      then (-1) ^ finrank ℝ (vectorSpan ℝ (C i ∩ {x | φ x = t})) else 0
    have hlevel : ∀ t, ∑ i ∈ s, c i * a i t = 0 := by
      intro t
      rcases (s.filter fun i ↦ (C i ∩ {x | φ x = t}).Nonempty).eq_empty_or_nonempty with he | hne'
      · exact Finset.sum_eq_zero fun i hi ↦ by
          simp [a, (Finset.filter_eq_empty_iff.1 he) hi]
      obtain ⟨i₀, hi₀⟩ := hne'
      obtain ⟨hi₀s, q, hq, hqt⟩ := Finset.mem_filter.1 hi₀
      have key := ih (s.filter fun i ↦ (C i ∩ {x | φ x = t}).Nonempty)
        (fun i ↦ C i ∩ {x | φ x = t}) c
        (fun i hi ↦ (hC i (Finset.mem_filter.1 hi).1).inter_level φ t)
        (fun i hi ↦ (Finset.mem_filter.1 hi).2)
        (fun i hi ↦ (hb i (Finset.mem_filter.1 hi).1).subset inter_subset_left) (fun x ↦ ?_)
        (W ⊓ LinearMap.ker φ) q hW' fun i hi x hx ↦ ⟨?_, ?_⟩
      · rw [← key, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [a, mul_ite]
      · rw [Finset.sum_filter_of_ne fun i _ hi ↦
          ⟨x, by_contra fun hx ↦ hi (indicator_of_notMem hx _)⟩]
        by_cases hxt : φ x = t
        · rw [← h x]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [indicator, hxt]
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [indicator, hxt]
      · have := W.sub_mem (hsub i (Finset.mem_filter.1 hi).1 x hx.1) (hsub i₀ hi₀s q hq)
        rwa [sub_sub_sub_cancel_right] at this
      · simp [show φ x = t from hx.2, show φ q = t from hqt]
    let T : Finset ℝ :=
      s.image (fun i ↦ sInf (φ '' C i)) ∪ s.image fun i ↦ sSup (φ '' C i)
    obtain ⟨η, hη, hsep⟩ : ∃ η > (0 : ℝ), ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + η < t' := by
      obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ),
          ∀ u ∈ ((T ×ˢ T).filter fun u : ℝ × ℝ ↦ u.1 < u.2), u.1 + η < u.2 := by
        have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
            ∀ u ∈ ((T ×ˢ T).filter fun u : ℝ × ℝ ↦ u.1 < u.2), u.1 + η < u.2 := by
          rw [Finset.eventually_all]
          intro u hu
          refine eventually_nhdsWithin_of_eventually_nhds ?_
          have hu' : u.1 + 0 < u.2 := by simpa using (Finset.mem_filter.1 hu).2
          exact (continuous_const.add continuous_id).tendsto (0 : ℝ) |>.eventually_lt_const hu'
        exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists.imp fun η h ↦ ⟨h.1, h.2⟩
      exact ⟨η, hη, fun t ht t' ht' hlt ↦
        hη' (t, t') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht, ht'⟩, hlt⟩)⟩
    have hjump : ∀ i ∈ s,
        ∑ t ∈ T, (a i t - a i (t + η)) = (-1) ^ finrank ℝ (vectorSpan ℝ (C i)) := by
      intro i hi
      have hlo : sInf (φ '' C i) ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      have hhi : sSup (φ '' C i) ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      by_cases hconst : ∃ u ∈ C i, ∃ v ∈ C i, φ u ≠ φ v
      · have himg := (hC i hi).image_eq_Ioo (hb i hi) φ hconst
        have hlt : sInf (φ '' C i) < sSup (φ '' C i) := by
          obtain ⟨u, hu, -⟩ := hconst
          have := himg.subset ⟨u, hu, rfl⟩
          exact this.1.trans this.2
        have hnle : ¬ vectorSpan ℝ (C i) ≤ LinearMap.ker φ := fun hle ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := hconst
          exact huv (sub_eq_zero.1 (by
            simpa [vsub_eq_sub] using hle (vsub_mem_vectorSpan ℝ hu hv)))
        have ha : ∀ t, a i t = -(-1) ^ finrank ℝ (vectorSpan ℝ (C i)) *
            (Ioo (sInf (φ '' C i)) (sSup (φ '' C i))).indicator 1 t := by
          intro t
          rw [← himg]
          by_cases ht : (C i ∩ {x | φ x = t}).Nonempty
          · have ht' : t ∈ φ '' C i := ht.imp fun x hx ↦ ⟨hx.1, hx.2⟩
            simp only [a, if_pos ht, indicator_of_mem ht', Pi.one_apply, mul_one]
            rw [(hC i hi).vectorSpan_inter_level φ ht, ← finrank_inf_ker_add_one _ φ hnle]
            ring
          · have ht' : t ∉ φ '' C i := fun ⟨x, hx, hxt⟩ ↦ ht ⟨x, hx, hxt⟩
            simp [a, ht, ht']
        simp only [ha, ← mul_sub, ← Finset.mul_sum, sum_jump_Ioo hlo hhi hlt hη hsep]
        ring
      · push Not at hconst
        obtain ⟨u, hu⟩ := hne i hi
        have himg : φ '' C i = {φ u} :=
          subset_antisymm (image_subset_iff.2 fun x hx ↦ hconst x hx u hu)
            (singleton_subset_iff.2 ⟨u, hu, rfl⟩)
        rw [himg, csInf_singleton] at hlo
        have hfull : C i ∩ {x | φ x = φ u} = C i :=
          inter_eq_left.2 fun x hx ↦ hconst x hx u hu
        have hout : ∀ t, t ≠ φ u → a i t = 0 := fun t ht ↦
          if_neg fun ⟨x, hx, hxt⟩ ↦ ht (hxt.symm.trans (hconst x hx u hu))
        have hnext : ∀ t ∈ T, t + η ≠ φ u := fun t ht he ↦
          absurd he (hsep t ht _ hlo (by linarith)).ne
        rw [Finset.sum_eq_single_of_mem _ hlo fun t ht hne' ↦ by
          simp [hout t hne', hout _ (hnext t ht)]]
        rw [hout _ (hnext _ hlo), sub_zero]
        simp only [a, hfull]
        rw [if_pos (hne i hi), hfull]
    calc ∑ i ∈ s, c i * (-1) ^ finrank ℝ (vectorSpan ℝ (C i))
        = ∑ i ∈ s, c i * ∑ t ∈ T, (a i t - a i (t + η)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hjump i hi]
      _ = ∑ t ∈ T, (∑ i ∈ s, c i * a i t - ∑ i ∈ s, c i * a i (t + η)) := by
          simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          rw [Finset.sum_comm, Finset.sum_comm (s := s)]
      _ = 0 := by simp [hlevel]

/-- The Euler relation: if a combination of the indicators of non-empty bounded relatively open
convex sets vanishes, then so does that of their Euler signs. -/
theorem sum_neg_one_pow_finrank_eq_zero [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι)
    (C : ι → Set E) (c : ι → ℤ) (hC : ∀ i ∈ s, IsRelOpenConvex (C i))
    (hne : ∀ i ∈ s, (C i).Nonempty) (hb : ∀ i ∈ s, Bornology.IsBounded (C i))
    (h : ∀ x, ∑ i ∈ s, (C i).indicator (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s, c i * (-1) ^ finrank ℝ (vectorSpan ℝ (C i)) = 0 :=
  sum_neg_one_pow_eq_zero_aux _ s C c hC hne hb h ⊤ 0 le_rfl fun _ _ _ _ ↦ Submodule.mem_top

/-- Two partitions of one set into finitely many bounded relatively open convex cells have the
same Euler sum. -/
theorem euler_sum_eq_of_partition [FiniteDimensional ℝ E] {ι κ : Type*} (s : Finset ι)
    (t : Finset κ) (C : ι → Set E) (D : κ → Set E)
    (hC : ∀ i ∈ s, IsRelOpenConvex (C i) ∧ (C i).Nonempty ∧ Bornology.IsBounded (C i))
    (hD : ∀ j ∈ t, IsRelOpenConvex (D j) ∧ (D j).Nonempty ∧ Bornology.IsBounded (D j))
    (hCd : (s : Set ι).PairwiseDisjoint C) (hDd : (t : Set κ).PairwiseDisjoint D)
    (h : ⋃ i ∈ s, C i = ⋃ j ∈ t, D j) :
    ∑ i ∈ s, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (C i)) =
      ∑ j ∈ t, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (D j)) := by
  have hmem : ∀ k ∈ s.disjSum t, IsRelOpenConvex (Sum.elim C D k) ∧ (Sum.elim C D k).Nonempty ∧
      Bornology.IsBounded (Sum.elim C D k) := by
    rintro (i | j) hk
    · exact hC i (Finset.inl_mem_disjSum.1 hk)
    · exact hD j (Finset.inr_mem_disjSum.1 hk)
  have key := sum_neg_one_pow_finrank_eq_zero (s.disjSum t) (Sum.elim C D)
    (Sum.elim (fun _ ↦ 1) fun _ ↦ -1) (fun k hk ↦ (hmem k hk).1) (fun k hk ↦ (hmem k hk).2.1)
    (fun k hk ↦ (hmem k hk).2.2) fun x ↦ ?_
  · rw [Finset.sum_disjSum] at key
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib] at key
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact key)
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.indicator_biUnion_apply s C hCd, ← Finset.indicator_biUnion_apply t D hDd, h]
  by_cases hx : x ∈ ⋃ j ∈ t, D j <;> simp [hx]

end Canon
