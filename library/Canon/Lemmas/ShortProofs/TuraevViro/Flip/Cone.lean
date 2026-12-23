/-
Extending a homeomorphism of the boundary of a simplex over the simplex.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Triangulation.Basic

/-!
# Maps of the boundary of a simplex extend over the simplex

A continuous bijection of the boundary of a closed face of a standard simplex extends to one of
the face, linearly along the segments from the centre.

## Main results

* `exists_bijOn_closedFace`: the extension.
-/

open Set AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {ι : Type*} [Fintype ι]

/-- The facets of a closed face opposite to the vertices `A`. -/
def facetsOpposite (s A : Finset ι) : Set (ι → ℝ) :=
  {x ∈ closedFace s | ∃ i ∈ A, x i = 0}

/-- A closed face is closed. -/
theorem isClosed_closedFace (s : Finset ι) : IsClosed (closedFace s) := by
  refine (isClosed_stdSimplex ℝ ι).inter ?_
  show IsClosed {x : ι → ℝ | ∀ i, i ∉ s → x i = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- The facets opposite to a set of vertices are closed. -/
theorem isClosed_facetsOpposite (s A : Finset ι) : IsClosed (facetsOpposite s A) := by
  have : facetsOpposite s A = closedFace s ∩ ⋃ i ∈ (A : Set ι), {x | x i = 0} := by
    ext x; simp [facetsOpposite]
  rw [this]
  exact (isClosed_closedFace s).inter (A.finite_toSet.isClosed_biUnion fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

/-- A closed face is compact. -/
theorem isCompact_closedFace (s : Finset ι) : IsCompact (closedFace s) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_closedFace s) fun _ hx => hx.1

/-- The coordinates in a closed face add up to one over the face. -/
theorem sum_eq_one_of_mem_closedFace {s : Finset ι} {x : ι → ℝ} (hx : x ∈ closedFace s) :
    ∑ i ∈ s, x i = 1 :=
  (Finset.sum_subset s.subset_univ fun i _ hi => hx.2 i hi).trans hx.1.2

open Classical in
/-- The centre of a closed face. -/
def faceCentre (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then (s.card : ℝ)⁻¹ else 0

/-- The point at height `t` on the segment from the centre of a face to `b`. -/
def facePoint (s : Finset ι) (p : (ι → ℝ) × ℝ) : ι → ℝ :=
  fun i => faceCentre s i + p.2 * (p.1 i - faceCentre s i)

/-- The height of a point of a face: zero at the centre, one on the boundary. -/
def faceHeight (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) : ℝ :=
  1 - (s.card : ℝ) * s.inf' hs x

/-- The segments from the centre to the boundary lie in the face and their heights are linear. -/
theorem facePoint_mem {s : Finset ι} (hs : s.Nonempty) {b : ι → ℝ} (hb : b ∈ facetsOpposite s s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    facePoint s (b, t) ∈ closedFace s ∧ faceHeight s hs (facePoint s (b, t)) = t := by
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  obtain ⟨⟨⟨h0, h1⟩, hout⟩, i₀, hi₀, hb0⟩ := hb
  have hval : ∀ i ∈ s, facePoint s (b, t) i = (1 - t) * (s.card : ℝ)⁻¹ + t * b i := fun i hi => by
    simp only [facePoint, faceCentre, if_pos hi]; ring
  have hinf : s.inf' hs (facePoint s (b, t)) = (1 - t) * (s.card : ℝ)⁻¹ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i hi => ?_)
    · refine (Finset.inf'_le _ hi₀).trans_eq ?_
      rw [hval i₀ hi₀, hb0]; ring
    · rw [hval i hi]; nlinarith [mul_nonneg ht.1 (h0 i)]
  have hzero : ∀ i ∉ s, facePoint s (b, t) i = 0 := fun i hi => by
    simp [facePoint, faceCentre, hi, hout i hi]
  refine ⟨⟨⟨fun i => ?_, ?_⟩, hzero⟩, ?_⟩
  · by_cases hi : i ∈ s
    · rw [hval i hi]
      have := mul_nonneg ht.1 (h0 i)
      have := mul_nonneg (sub_nonneg.2 ht.2) (inv_nonneg.2 hk.le)
      linarith
    · rw [hzero i hi]
  · rw [← Finset.sum_subset s.subset_univ fun i _ hi => hzero i hi, Finset.sum_congr rfl hval,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      sum_eq_one_of_mem_closedFace ⟨⟨h0, h1⟩, hout⟩]
    field_simp
    ring
  · rw [faceHeight, hinf]
    field_simp
    ring

omit [Fintype ι] in
/-- Off the centre the endpoint on the boundary is recovered from a point. -/
theorem facePoint_inj {s : Finset ι} {b b' : ι → ℝ} {t : ℝ} (ht : t ≠ 0)
    (h : facePoint s (b, t) = facePoint s (b', t)) : b = b' :=
  funext fun i => by simpa [facePoint, ht] using congrFun h i

/-- Every point of a face is on a segment from the centre to the boundary. -/
theorem exists_facePoint_eq {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ} (hx : x ∈ closedFace s)
    (hb : (facetsOpposite s s).Nonempty) :
    ∃ b ∈ facetsOpposite s s, ∃ t ∈ Icc (0 : ℝ) 1, facePoint s (b, t) = x := by
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs x
  have hle : ∀ i ∈ s, x i₀ ≤ x i := fun i hi => hmin ▸ Finset.inf'_le _ hi
  have h1 : (s.card : ℝ) * x i₀ ≤ 1 := by
    rw [← sum_eq_one_of_mem_closedFace hx, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hle
  set t := 1 - (s.card : ℝ) * x i₀ with ht
  have h0 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 h1, by nlinarith [hx.1.1 i₀]⟩
  rcases eq_or_ne t 0 with ht0 | ht0
  · obtain ⟨b, hb⟩ := hb
    refine ⟨b, hb, 0, ⟨le_rfl, zero_le_one⟩, funext fun i => ?_⟩
    have hc : x i₀ = (s.card : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by linarith)
    by_cases hi : i ∈ s
    · have heq : ∑ j ∈ s, x i₀ = ∑ j ∈ s, x j := by
        rw [Finset.sum_const, nsmul_eq_mul, sum_eq_one_of_mem_closedFace hx]; linarith
      simp [facePoint, faceCentre, hi, ← (Finset.sum_eq_sum_iff_of_le hle).1 heq i hi, hc]
    · simp [facePoint, faceCentre, hi, hx.2 i hi]
  · let b : ι → ℝ := fun i => faceCentre s i + (x i - faceCentre s i) / t
    have hbv : ∀ i ∈ s, b i = (x i - x i₀) / t := fun i hi => by
      have hc : faceCentre s i = (s.card : ℝ)⁻¹ := by simp [faceCentre, hi]
      simp only [b, hc]
      field_simp
      rw [ht]
      ring
    have hbo : ∀ i ∉ s, b i = 0 := fun i hi => by simp [b, faceCentre, hi, hx.2 i hi]
    refine ⟨b, ⟨⟨⟨fun i => ?_, ?_⟩, hbo⟩, i₀, hi₀, by simp [hbv i₀ hi₀]⟩, t, h0, funext fun i => ?_⟩
    · by_cases hi : i ∈ s
      · rw [hbv i hi]; exact div_nonneg (sub_nonneg.2 (hle i hi)) h0.1
      · rw [hbo i hi]
    · rw [← Finset.sum_subset s.subset_univ fun i _ hi => hbo i hi, Finset.sum_congr rfl hbv,
        ← Finset.sum_div, Finset.sum_sub_distrib, sum_eq_one_of_mem_closedFace hx, Finset.sum_const,
        nsmul_eq_mul, div_eq_one_iff_eq ht0]
    · simp only [facePoint, b]
      field_simp
      ring

/-- **A continuous bijection of the boundary of a simplex extends to one of the simplex.** -/
theorem exists_bijOn_closedFace {s : Finset ι} (hs : s.Nonempty)
    (hne : (facetsOpposite s s).Nonempty) {ψ : (ι → ℝ) → ι → ℝ}
    (hc : ContinuousOn ψ (facetsOpposite s s))
    (hψ : BijOn ψ (facetsOpposite s s) (facetsOpposite s s)) :
    ∃ Ψ : (ι → ℝ) → ι → ℝ, ContinuousOn Ψ (closedFace s) ∧ BijOn Ψ (closedFace s) (closedFace s) ∧
      EqOn Ψ ψ (facetsOpposite s s) := by
  let t := faceHeight s hs
  let Ψ : (ι → ℝ) → ι → ℝ := fun x =>
    facePoint s (ψ fun i => faceCentre s i + (x i - faceCentre s i) / t x, t x)
  have key : ∀ b ∈ facetsOpposite s s, ∀ r ∈ Icc (0 : ℝ) 1,
      Ψ (facePoint s (b, r)) = facePoint s (ψ b, r) := fun b hb r hr => by
    have ht : t (facePoint s (b, r)) = r := (facePoint_mem hs hb hr).2
    simp only [Ψ, ht]
    rcases eq_or_ne r 0 with rfl | hr0
    · funext i
      simp [facePoint]
    · congr 3
      funext i
      simp [facePoint, hr0]
  have himg : facePoint s '' (facetsOpposite s s ×ˢ Icc 0 1) = closedFace s := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => (facePoint_mem hs hp.1 hp.2).1)
      fun x hx => ?_
    obtain ⟨b, hb, r, hr, rfl⟩ := exists_facePoint_eq hs hx hne
    exact mem_image_of_mem _ (mk_mem_prod hb hr)
  have hB : IsClosed (facetsOpposite s s) := isClosed_facetsOpposite s s
  have hK : IsCompact (facetsOpposite s s ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_closedFace s).of_isClosed_subset hB fun _ hx => hx.1).prod isCompact_Icc
  have hP : Continuous (facePoint s) := by
    unfold facePoint; fun_prop
  refine ⟨Ψ, ?_, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩, fun b hb => ?_⟩
  · rw [← himg]
    refine TopManifold.continuousOn_image_of_isCompact hK hP.continuousOn
      (ContinuousOn.congr ?_ fun p hp => key p.1 hp.1 p.2 hp.2)
    exact hP.comp_continuousOn
      ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  · obtain ⟨b, hb, r, hr, rfl⟩ := exists_facePoint_eq hs hx hne
    rw [key b hb r hr]
    exact (facePoint_mem hs (hψ.mapsTo hb) hr).1
  · obtain ⟨b, hb, r, hr, rfl⟩ := exists_facePoint_eq hs hx hne
    obtain ⟨b', hb', r', hr', rfl⟩ := exists_facePoint_eq hs hy hne
    rw [key b hb r hr, key b' hb' r' hr'] at hxy
    have hrr := congrArg t hxy
    simp only [t] at hrr
    rw [(facePoint_mem hs (hψ.mapsTo hb) hr).2,
      (facePoint_mem hs (hψ.mapsTo hb') hr').2] at hrr
    subst hrr
    rcases eq_or_ne r 0 with rfl | hr0
    · funext i
      simp [facePoint]
    · rw [hψ.injOn hb hb' (facePoint_inj hr0 hxy)]
  · obtain ⟨b, hb, r, hr, rfl⟩ := exists_facePoint_eq hs hz hne
    obtain ⟨b', hb', rfl⟩ := hψ.surjOn hb
    exact ⟨_, (facePoint_mem hs hb' hr).1, key b' hb' r hr⟩
  · have h1 : ∀ c : ι → ℝ, facePoint s (c, 1) = c := fun c => funext fun i => by simp [facePoint]
    have := key b hb 1 ⟨zero_le_one, le_rfl⟩
    rwa [h1, h1] at this

end ShortProofs.TuraevViroExtended
