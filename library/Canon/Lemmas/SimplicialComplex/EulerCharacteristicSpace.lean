/-
The count of faces of a finite geometric complex is the Euler characteristic of its polyhedron.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of the polyhedron of a finite complex

Removing the centre of a maximal simplex of a finite complex leaves a space that retracts onto the
complex without that simplex, and the open simplex without its centre retracts onto the boundary
of the simplex.  Both retractions push along the rays from the centre.  Mayer–Vietoris and
induction on the number of faces give the alternating count of faces.

## Main results

* `Geometry.SimplicialComplex.exists_minWeight`: the least barycentric coordinate on a simplex.
* `Geometry.SimplicialComplex.exists_ray_retraction`: pushing along the rays from the centre.
* `Geometry.SimplicialComplex.exists_isHomologyFinite_and_eulerCharacteristic_space`: the Euler
  characteristic of the polyhedron is the alternating count of the faces.
-/

open Set AlgebraicTopology HandleCalculus

universe u

namespace Geometry.SimplicialComplex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the simplex of affinely independent points `s` the least barycentric coordinate is a
continuous function `μ`, with the largest value `1 / card s` only at the centre `c`, zero exactly
on the proper faces, and affine along the rays from the centre. -/
theorem exists_minWeight {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) :
    ∃ μ : E → ℝ, ContinuousOn μ (convexHull ℝ (s : Set E)) ∧
      (∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ μ y ∧ (s.card : ℝ) * μ y ≤ 1 ∧
        ((s.card : ℝ) * μ y = 1 ↔ y = ∑ v ∈ s, (s.card : ℝ)⁻¹ • v) ∧
        (μ y = 0 ↔ ∃ p ⊂ s, y ∈ convexHull ℝ (p : Set E))) ∧
      Convex ℝ {y ∈ convexHull ℝ (s : Set E) | 0 < μ y} ∧
      ∀ y ∈ convexHull ℝ (s : Set E), ∀ a b : ℝ, 0 ≤ a → a + b = 1 →
        0 ≤ a * μ y + b * (s.card : ℝ)⁻¹ →
          a • y + b • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ convexHull ℝ (s : Set E) ∧
            μ (a • y + b • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v) = a * μ y + b * (s.card : ℝ)⁻¹ := by
  classical
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  -- barycentric coordinates
  have hw : ∀ y ∈ convexHull ℝ (s : Set E), ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧
      ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = y := fun y hy => Finset.mem_convexHull'.1 hy
  choose! w hw0 hw1 hwy using hw
  have huniq : ∀ y ∈ convexHull ℝ (s : Set E), ∀ f : E → ℝ, ∑ v ∈ s, f v = 1 →
      ∑ v ∈ s, f v • v = y → ∀ v ∈ s, f v = w y v := fun y hy f hf1 hfy =>
    eq_of_sum_smul_eq hs (hf1.trans (hw1 y hy).symm) (hfy.trans (hwy y hy).symm)
  refine ⟨fun y => s.inf' hne (w y), ?_, ?_, ?_, ?_⟩
  · -- continuity, through the homeomorphism with the standard simplex
    set Φ : _root_.stdSimplex ℝ s → convexHull ℝ (s : Set E) := fun f =>
      ⟨∑ v : s, f.1 v • (v : E), (convex_convexHull ℝ _).sum_mem (fun v _ => f.2.1 v) f.2.2
        fun v _ => subset_convexHull ℝ _ v.2⟩
    set g : convexHull ℝ (s : Set E) → _root_.stdSimplex ℝ s := fun y =>
      ⟨fun v => w y v, fun v => hw0 y y.2 v v.2,
        (Finset.sum_coe_sort s (w y)).trans (hw1 y y.2)⟩
    have hΦg : ∀ y, Φ (g y) = y := fun y => Subtype.ext
      ((Finset.sum_coe_sort s fun v => w y v • v).trans (hwy y y.2))
    have hgΦ : ∀ f, g (Φ f) = f := by
      intro f
      refine Subtype.ext (funext fun v => ?_)
      set φ : E → ℝ := fun x => if h : x ∈ s then f.1 ⟨x, h⟩ else 0
      have hφ : ∀ v : s, φ v = f.1 v := fun v => by simp [φ]
      refine ((huniq _ (Φ f).2 φ ?_ ?_ v v.2).symm.trans (hφ v))
      · rw [← Finset.sum_coe_sort]
        exact (Finset.sum_congr rfl fun v _ => hφ v).trans f.2.2
      · rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun v _ => by rw [hφ v]
    have hΦ : Continuous Φ := (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const).subtype_mk _
    have : CompactSpace (_root_.stdSimplex ℝ s) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex _ _)
    have hg : Continuous g :=
      (Continuous.homeoOfEquivCompactToT2 (f := ⟨Φ, g, hgΦ, hΦg⟩) hΦ).symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.finset_inf'_apply hne fun v hv =>
      (continuous_apply (⟨v, hv⟩ : s)).comp (continuous_subtype_val.comp hg)
  · intro y hy
    beta_reduce
    obtain ⟨i, hi, hμ⟩ := s.exists_mem_eq_inf' hne (w y)
    refine ⟨hμ.symm ▸ hw0 y hy i hi, ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · rw [← nsmul_eq_mul, ← hw1 y hy]
      exact Finset.card_nsmul_le_sum s (w y) _ fun v hv => Finset.inf'_le _ hv
    · have hle : ∀ v ∈ s, s.inf' hne (w y) ≤ w y v := fun v hv => Finset.inf'_le _ hv
      have hall : ∀ v ∈ s, s.inf' hne (w y) = w y v :=
        (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [Finset.sum_const, nsmul_eq_mul, hw1 y hy, h])
      conv_lhs => rw [← hwy y hy]
      exact Finset.sum_congr rfl fun v hv => by rw [← hall v hv, eq_inv_of_mul_eq_one_right h]
    · have : ∀ v ∈ s, (s.card : ℝ)⁻¹ = w y v := huniq y hy (fun _ => (s.card : ℝ)⁻¹)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) h.symm
      rw [hμ, ← this i hi, mul_inv_cancel₀ hcard.ne']
    · refine ⟨s.erase i, Finset.erase_ssubset hi, Finset.mem_convexHull'.2 ⟨w y,
        fun v hv => hw0 y hy v (Finset.mem_of_mem_erase hv), ?_, ?_⟩⟩
      · rw [Finset.sum_erase _ (hμ ▸ h), hw1 y hy]
      · rw [Finset.sum_erase _ (by rw [← hμ, h, zero_smul]), hwy y hy]
    · rintro ⟨p, hp, hyp⟩
      obtain ⟨f, -, hf1, hfy⟩ := Finset.mem_convexHull'.1 hyp
      obtain ⟨j, hj, hjp⟩ := Finset.exists_of_ssubset hp
      have := huniq y hy (fun v => if v ∈ p then f v else 0)
        (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hp.1, hf1])
        (by simp only [ite_smul, zero_smul]
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hp.1, hfy]) j hj
      rw [if_neg hjp] at this
      exact le_antisymm ((Finset.inf'_le _ hj).trans this.symm.le)
        (Finset.le_inf' hne _ fun v hv => hw0 y hy v hv)
  · rintro y ⟨hy, hy0⟩ z ⟨hz, hz0⟩ a b ha hb hab
    have hm := convex_convexHull ℝ (s : Set E) hy hz ha hb hab
    beta_reduce at hy0 hz0
    rw [Finset.lt_inf'_iff] at hy0 hz0
    refine ⟨hm, (Finset.lt_inf'_iff _).2 fun v hv => ?_⟩
    rw [← huniq _ hm (fun v => a * w y v + b * w z v)
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1 y hy, hw1 z hz,
        mul_one, mul_one, hab])
      (by simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwy y hy,
        hwy z hz]) v hv]
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show b = 1 by linarith] using hz0 v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hy0 v hv)) (mul_nonneg hb (hz0 v hv).le)
  · intro y hy a b ha hab hnn
    beta_reduce at hnn ⊢
    set f : E → ℝ := fun v => a * w y v + b * (s.card : ℝ)⁻¹ with hf
    have hf0 : ∀ v ∈ s, 0 ≤ f v := fun v hv => hnn.trans (by
      have := mul_le_mul_of_nonneg_left (Finset.inf'_le (w y) hv) ha
      simp only [hf]; linarith)
    have hf1 : ∑ v ∈ s, f v = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1 y hy, Finset.sum_const, nsmul_eq_mul]
      field_simp
      linarith
    have hfy : ∑ v ∈ s, f v • v = a • y + b • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v := by
      simp only [hf, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwy y hy]
    have hmem : a • y + b • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ convexHull ℝ (s : Set E) :=
      Finset.mem_convexHull'.2 ⟨f, hf0, hf1, hfy⟩
    refine ⟨hmem, ?_⟩
    have hfw := huniq _ hmem f hf1 hfy
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun v hv => ?_)
    · obtain ⟨i, hi, hμ⟩ := s.exists_mem_eq_inf' hne (w y)
      exact (Finset.inf'_le _ hi).trans (by rw [← hfw i hi, hf, hμ])
    · rw [← hfw v hv, hf]
      have := mul_le_mul_of_nonneg_left (Finset.inf'_le (w y) hv) ha
      linarith

/-- The map that pushes a simplex without its centre along the rays from the centre onto the
boundary: continuous, fixed on the boundary, with the segment to the image avoiding the centre. -/
theorem exists_ray_retraction {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) :
    ∃ r : E → E, ContinuousOn r (convexHull ℝ (s : Set E) \ {∑ v ∈ s, (s.card : ℝ)⁻¹ • v}) ∧
      ∀ y ∈ convexHull ℝ (s : Set E) \ {∑ v ∈ s, (s.card : ℝ)⁻¹ • v},
        (∃ p ⊂ s, r y ∈ convexHull ℝ (p : Set E)) ∧
        ((∃ p ⊂ s, y ∈ convexHull ℝ (p : Set E)) → r y = y) ∧
        (∃ a : ℝ, 0 < a ∧ r y = a • y + (1 - a) • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v) ∧
        segment ℝ y (r y) ⊆ convexHull ℝ (s : Set E) \ {∑ v ∈ s, (s.card : ℝ)⁻¹ • v} ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • y + t • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ≠
            ∑ v ∈ s, (s.card : ℝ)⁻¹ • v → r ((1 - t) • y + t • ∑ v ∈ s, (s.card : ℝ)⁻¹ • v) =
              r y := by
  obtain ⟨μ, hμc, hμ, -, hray⟩ := exists_minWeight hs hne
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  set n : ℝ := (s.card : ℝ)
  set c : E := ∑ v ∈ s, n⁻¹ • v with hc
  refine ⟨fun y => (1 - n * μ y)⁻¹ • (y - (n * μ y) • c), ?_, ?_⟩
  · have h : ContinuousOn μ (convexHull ℝ (s : Set E) \ {c}) := hμc.mono sdiff_subset
    refine ContinuousOn.smul ((continuousOn_const.sub (continuousOn_const.mul h)).inv₀ ?_)
      (continuousOn_id.sub ((continuousOn_const.mul h).smul continuousOn_const))
    rintro y ⟨hy, hyc⟩ h0
    simp only [Pi.sub_apply, Pi.mul_apply] at h0
    exact hyc (((hμ y hy).2.2.1).1 (by linarith))
  rintro y ⟨hy, hyc⟩
  obtain ⟨h0, h1, hone, hzero⟩ := hμ y hy
  have hlt : n * μ y < 1 := lt_of_le_of_ne h1 fun h => hyc (hone.1 h)
  set q : ℝ := 1 - n * μ y with hq
  have hqpos : 0 < q := by rw [hq]; linarith
  have hr : ∀ z, (1 - n * μ z)⁻¹ • (z - (n * μ z) • c) =
      (1 - n * μ z)⁻¹ • z + (-((1 - n * μ z)⁻¹ * (n * μ z))) • c := fun z => by
    rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  obtain ⟨hrmem, hrμ⟩ := hray y hy q⁻¹ (-(q⁻¹ * (n * μ y))) (by positivity)
    (by field_simp; rw [hq]; ring) (le_of_eq (by field_simp; ring))
  have hrμ' : μ ((1 - n * μ y)⁻¹ • (y - (n * μ y) • c)) = 0 := by
    rw [hr, hrμ]; field_simp; ring
  have hrmem' : (1 - n * μ y)⁻¹ • (y - (n * μ y) • c) ∈ convexHull ℝ (s : Set E) := by
    rwa [hr]
  refine ⟨(hμ _ hrmem').2.2.2.1 hrμ', fun h => ?_, ⟨q⁻¹, inv_pos.2 hqpos, ?_⟩, ?_,
    fun t ht htc => ?_⟩
  · simp [hzero.2 h]
  · beta_reduce
    rw [hr, ← hq]
    congr 2
    field_simp
    rw [hq]; ring
  · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
    beta_reduce
    have he : α • y + β • ((1 - n * μ y)⁻¹ • (y - (n * μ y) • c)) =
        (α + β * q⁻¹) • y + (-(β * q⁻¹ * (n * μ y))) • c := by
      rw [hr, ← hq]; module
    have hab : (α + β * q⁻¹) + -(β * q⁻¹ * (n * μ y)) = 1 := by
      have : q⁻¹ - q⁻¹ * (n * μ y) = 1 := by field_simp; rw [hq]
      linear_combination hαβ + β * this
    have hv : (α + β * q⁻¹) * μ y + -(β * q⁻¹ * (n * μ y)) * n⁻¹ = α * μ y := by
      field_simp; ring
    obtain ⟨hm, hmμ⟩ := hray y hy _ _ (by positivity) hab (by rw [hv]; positivity)
    rw [he]
    refine ⟨hm, fun h => ?_⟩
    have hle : α ≤ 1 := by linarith
    have := ((hμ _ hm).2.2.1).2 h
    rw [hmμ, hv] at this
    nlinarith [mul_nonneg hcard.le h0]
  · beta_reduce
    obtain ⟨hm, hmμ⟩ := hray y hy (1 - t) t (by linarith [ht.2]) (by ring)
      (by have := ht.1; have := ht.2; positivity)
    have ht1 : 1 - t ≠ 0 := fun h => htc (by rw [h, ← sub_eq_zero.1 h]; simp)
    have hden : 1 - n * μ ((1 - t) • y + t • c) = (1 - t) * q := by
      rw [hmμ, hq]; field_simp; ring
    have hnum : n * μ ((1 - t) • y + t • c) = (1 - t) * (n * μ y) + t := by
      rw [hmμ]; field_simp
    rw [hden, hnum, ← hq, mul_inv, smul_sub, smul_sub]
    match_scalars <;> field_simp
    ring

/-- The alternating sum over the nonempty proper subsets of a finite set. -/
theorem sum_properSubsets_eq {E : Type*} [DecidableEq E] {s : Finset E} (hne : s.Nonempty) :
    ∑ p ∈ s.ssubsets.filter Finset.Nonempty, (-1 : ℤ) ^ (p.card + 1) =
      1 - (-1) ^ (s.card + 1) := by
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
  have e : s.powerset = insert ∅ (insert s (s.ssubsets.filter Finset.Nonempty)) := by
    ext p
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter, Finset.mem_ssubsets]
    refine ⟨fun hp => ?_, ?_⟩
    · rcases p.eq_empty_or_nonempty with rfl | hpne
      · exact .inl rfl
      · exact .inr ((eq_or_lt_of_le hp).imp id fun h' => ⟨h', hpne⟩)
    · rintro (rfl | rfl | ⟨h', -⟩)
      exacts [Finset.empty_subset _, subset_rfl, h'.1]
  rw [e, Finset.sum_insert (by simp [hne.ne_empty.symm]), Finset.sum_insert (by simp)] at h
  simp only [pow_succ, Finset.card_empty, pow_zero, mul_neg_one, Finset.sum_neg_distrib] at h ⊢
  linarith

/-- The Euler characteristic of a contractible space is `1`. -/
theorem eulerCharacteristic_eq_one_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : eulerCharacteristic X = 1 := by
  unfold eulerCharacteristic
  rw [finsum_eq_single _ 0 fun n hn => by rw [bettiNumber_of_contractibleSpace hn X]; simp,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

/-- A map onto `B` with a right inverse is a homotopy equivalence when the segments from the
points to their images stay in `A`. -/
theorem nonempty_homotopyEquiv_of_segment {A B : Set E} {r g : E → E} (hr : ContinuousOn r A)
    (hg : ContinuousOn g B) (hrB : MapsTo r A B) (hgA : MapsTo g B A)
    (hseg : ∀ y ∈ A, segment ℝ y (g (r y)) ⊆ A) (hrg : ∀ z ∈ B, r (g z) = z) :
    Nonempty (ContinuousMap.HomotopyEquiv A B) := by
  let f : C(A, B) := ⟨hrB.restrict r A B,
    (continuousOn_iff_continuous_domRestrict.1 hr).subtype_mk fun x : A => hrB x.2⟩
  let h : C(B, A) := ⟨hgA.restrict g B A,
    (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk fun x : B => hgA x.2⟩
  refine ⟨⟨f, h, ⟨ContinuousMap.Homotopy.symm
    (⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • g (r p.2),
      hseg _ p.2.2 ⟨1 - (p.1 : ℝ), p.1, by linarith [p.1.2.2], p.1.2.1, by ring, rfl⟩⟩, ?_⟩,
      ?_, ?_⟩ : ContinuousMap.Homotopy (ContinuousMap.id A) (h.comp f))⟩, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp ((h.comp f).continuous.comp continuous_snd)))
  · intro x; apply Subtype.ext; simp
  · intro x; apply Subtype.ext; simp [h, f]; rfl
  · rw [show f.comp h = ContinuousMap.id B from
      ContinuousMap.ext fun z => Subtype.ext (hrg z z.2)]

/-- **The Euler characteristic of a polyhedron.**  The singular homology of the polyhedron of a
finite complex is of finite type, and its Euler characteristic is the alternating count of the
faces. -/
theorem exists_isHomologyFinite_and_eulerCharacteristic_space (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) :
    ∃ N, IsHomologyFinite K.space N ∧
      eulerCharacteristic K.space = ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card + 1) := by
  classical
  induction hn : hK.toFinset.card using Nat.strong_induction_on generalizing K with
  | _ m ih =>
  subst hn
  rcases hK.toFinset.eq_empty_or_nonempty with he | hne
  · have : IsEmpty K.space := by
      refine ⟨fun x => ?_⟩
      obtain ⟨t, ht, -⟩ := mem_space_iff.1 x.2
      exact Finset.notMem_empty t (he ▸ hK.mem_toFinset.2 ht)
    exact ⟨0, isHomologyFinite_of_isEmpty, by rw [eulerCharacteristic_of_isEmpty, he,
      Finset.sum_empty]⟩
  -- a maximal face `s`
  obtain ⟨s, hsK', hsmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hsK : s ∈ K.faces := hK.mem_toFinset.1 hsK'
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t = s := fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (hsmax t (hK.mem_toFinset.2 ht))).symm
  have hsne := K.nonempty_of_mem_faces hsK
  have hss : ∀ p, p ⊂ s → p ∈ (restrictFaces K (fun t => t ⊂ s)
      fun _ _ h h' => lt_of_le_of_lt h h').faces ∨ p = ∅ := fun p hp => by
    rcases p.eq_empty_or_nonempty with rfl | hpne
    · exact .inr rfl
    · exact .inl ⟨K.down_closed hsK hp.1 hpne, hp⟩
  set K' := restrictFaces K (fun t => ¬ s ⊆ t) fun _ _ h h' h'' => h' (h''.trans h) with hK'def
  set D := restrictFaces K (fun t => t ⊂ s) fun _ _ h h' => lt_of_le_of_lt h h' with hDdef
  have hK' : K'.faces.Finite := hK.subset fun t h => h.1
  have hD : D.faces.Finite := hK.subset fun t h => h.1
  have hK'set : hK'.toFinset = hK.toFinset.erase s := by
    ext t
    simp only [Finite.mem_toFinset, Finset.mem_erase]
    exact ⟨fun h => ⟨fun e => h.2 e.superset, h.1⟩, fun h => ⟨h.2, fun e => h.1 (hmax t h.2 e)⟩⟩
  have hDset : hD.toFinset = s.ssubsets.filter Finset.Nonempty := by
    ext p
    simp only [Finite.mem_toFinset, Finset.mem_filter, Finset.mem_ssubsets]
    exact ⟨fun h => ⟨h.2, K.nonempty_of_mem_faces h.1⟩,
      fun h => ⟨K.down_closed hsK h.1.1 h.2, h.1⟩⟩
  have hlt' : hK'.toFinset.card < hK.toFinset.card := by
    rw [hK'set]; exact Finset.card_erase_lt_of_mem hsK'
  have hltD : hD.toFinset.card < hK.toFinset.card := by
    refine lt_of_le_of_lt (Finset.card_le_card fun p hp => ?_) hlt'
    rw [Finite.mem_toFinset] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  obtain ⟨N₁, hN₁, hχ₁⟩ := ih _ hlt' K' hK' rfl
  obtain ⟨N₂, hN₂, hχ₂⟩ := ih _ hltD D hD rfl
  -- the geometry at `s`
  set S : Set E := convexHull ℝ (s : Set E) with hS
  set c : E := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v with hc
  have hcS : c ∈ S := centre_mem_convexHull hsne
  have hSK : S ⊆ K.space := K.convexHull_subset_space hsK
  have hmemD : ∀ {y}, y ∈ D.space ↔ ∃ p ⊂ s, y ∈ convexHull ℝ (p : Set E) := by
    refine ⟨fun hy => ?_, fun ⟨p, hp, hyp⟩ => ?_⟩
    · obtain ⟨p, hp, hyp⟩ := mem_space_iff.1 hy
      exact ⟨p, hp.2, hyp⟩
    · refine mem_space_iff.2 ⟨p, (hss p hp).resolve_right ?_, hyp⟩
      rintro rfl
      simp at hyp
  have hDS : D.space ⊆ S := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := hmemD.1 hy
    exact convexHull_mono (Finset.coe_subset.2 hp.1) hyp
  have hSK' : S ∩ K'.space = D.space := by
    ext y
    refine ⟨fun ⟨hyS, hy⟩ => ?_, fun hy => ⟨hDS hy, ?_⟩⟩
    · obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      have := K.inter_subset_convexHull hsK ht.1 ⟨hyS, hyt⟩
      rw [← Finset.coe_inter] at this
      exact hmemD.2 ⟨s ∩ t, lt_of_le_of_ne Finset.inter_subset_left
        fun e => ht.2 (Finset.inter_eq_left.1 e), this⟩
    · obtain ⟨p, hp, hyp⟩ := mem_space_iff.1 hy
      exact mem_space_iff.2 ⟨p, ⟨hp.1, hp.2.2⟩, hyp⟩
  have hsp : K.space = S ∪ K'.space := by
    refine subset_antisymm (fun y hy => ?_) (union_subset hSK fun y hy => ?_)
    · obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      by_cases hst : s ⊆ t
      · exact .inl (by rw [hmax t ht hst] at hyt; exact hyt)
      · exact .inr (mem_space_iff.2 ⟨t, ⟨ht, hst⟩, hyt⟩)
    · obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      exact K.convexHull_subset_space ht.1 hyt
  obtain ⟨r, hr, hprop⟩ := exists_ray_retraction (K.indep hsK) hsne
  have hcD : c ∉ D.space := fun h => by
    obtain ⟨p, hp, hcp⟩ := hmemD.1 h
    exact hp.ne (eq_of_centre_mem (K.indep hsK) hsne hp.1 hcp)
  have hcK' : c ∉ K'.space := fun h => hcD (hSK' ▸ ⟨hcS, h⟩)
  have hrD : ∀ y ∈ S \ {c}, r y ∈ D.space := fun y hy => hmemD.2 (hprop y hy).1
  have hrfix : ∀ y ∈ D.space, r y = y := fun y hy =>
    (hprop y ⟨hDS hy, fun e => hcD (mem_singleton_iff.1 e ▸ hy :)⟩).2.1 (hmemD.1 hy)
  obtain ⟨μ, -, hμ, hconv, hray⟩ := exists_minWeight (K.indep hsK) hsne
  have hcard : (0 : ℝ) < (s.card : ℝ)⁻¹ := by
    have : 0 < s.card := hsne.card_pos
    positivity
  have hμD : ∀ y ∈ S, μ y = 0 ↔ y ∈ K'.space := fun y hy =>
    ((hμ y hy).2.2.2).trans (hmemD.symm.trans ⟨fun h => ((Set.ext_iff.1 hSK' y).2 h).2,
      fun h => (Set.ext_iff.1 hSK' y).1 ⟨hy, h⟩⟩)
  -- the two open sets
  set U : Set K.space := {x | (x : E) ∉ K'.space} with hU
  set V : Set K.space := {x | (x : E) ≠ c} with hV
  have hUo : IsOpen U :=
    ((isCompact_space_of_finite_faces hK').isClosed.preimage continuous_subtype_val).isOpen_compl
  have hVo : IsOpen V := isOpen_compl_singleton.preimage continuous_subtype_val
  set A : Set E := {y ∈ convexHull ℝ (s : Set E) | 0 < μ y} with hA
  have hUA : Subtype.val '' U = A := by
    ext y
    refine ⟨?_, fun ⟨hy, h0⟩ => ⟨⟨y, hSK hy⟩, fun h => h0.ne' ((hμD y hy).2 h), rfl⟩⟩
    rintro ⟨⟨y, hy⟩, hx, rfl⟩
    have hyS : y ∈ S := ((hsp ▸ hy : y ∈ S ∪ K'.space)).resolve_right hx
    exact ⟨hyS, (hμ y hyS).1.lt_of_ne fun h => hx ((hμD y hyS).1 h.symm)⟩
  have hVA : Subtype.val '' V = K.space \ {c} := by
    ext y; exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨hy, h⟩ => ⟨⟨y, hy⟩, h, rfl⟩⟩
  have hcA : c ∈ A := ⟨hcS, (hμ c hcS).1.lt_of_ne fun h => hcK' ((hμD c hcS).1 h.symm)⟩
  have hemb : Topology.IsEmbedding (Subtype.val : K.space → E) := Topology.IsEmbedding.subtypeVal
  have hUc : ContractibleSpace U :=
    have := hconv.contractibleSpace ⟨c, hcA⟩
    ((hemb.homeomorphImage U).trans (Homeomorph.setCongr hUA)).contractibleSpace
  -- `V` retracts onto the complex without `s`
  set R : E → E := fun y => if y ∈ K'.space then y else r y with hR
  have hRS : ∀ y ∈ S, y ≠ c → R y = r y := fun y hy _ => by
    by_cases h : y ∈ K'.space
    · rw [hR]; simp only [h, if_true]; exact (hrfix y (hSK' ▸ ⟨hy, h⟩)).symm
    · simp [hR, h]
  have hRc : ContinuousOn R (K.space \ {c}) := by
    have h₁ : ContinuousOn R (S \ {c}) := hr.congr fun y hy => hRS y hy.1 hy.2
    have h₂ : ContinuousOn R K'.space := continuousOn_id.congr fun y hy => by simp [hR, hy]
    rw [hsp, union_sdiff_distrib, sdiff_singleton_eq_self hcK']
    intro y hy
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hyS : y ∈ S
      · exact h₁ y ⟨hyS, fun e => by
          rcases hy with hy | hy
          exacts [hy.2 e, hcK' (mem_singleton_iff.1 e ▸ hy)]⟩
      · refine continuousWithinAt_of_notMem_closure fun h => hyS ?_
        exact (s.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_subset_iff.2
          sdiff_subset h
    · by_cases hyK : y ∈ K'.space
      · exact h₂ y hyK
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hyK ((isCompact_space_of_finite_faces hK').isClosed.closure_eq ▸ h)
  have hRmem : ∀ y ∈ K.space, y ≠ c → R y ∈ K'.space := fun y hy hyc => by
    by_cases h : y ∈ K'.space
    · simp [hR, h]
    · rw [hsp] at hy
      rw [hRS y (hy.resolve_right h) hyc]
      exact (hSK' ▸ hrD y ⟨hy.resolve_right h, hyc⟩ : r y ∈ S ∩ K'.space).2
  have hRseg : ∀ y ∈ K.space, y ≠ c → segment ℝ y (R y) ⊆ K.space \ {c} := fun y hy hyc => by
    by_cases h : y ∈ K'.space
    · simp [hR, h, segment_same, hy, hyc]
    · rw [hsp] at hy
      rw [hRS y (hy.resolve_right h) hyc]
      exact ((hprop y ⟨hy.resolve_right h, hyc⟩).2.2.2.1).trans (sdiff_subset_sdiff_left hSK)
  have hK'K : K'.space ⊆ K.space := hsp ▸ subset_union_right
  obtain ⟨eV⟩ := nonempty_homotopyEquiv_of_segment (g := id) hRc continuousOn_id
    (fun y hy => hRmem y hy.1 hy.2)
    (fun y hy => ⟨hK'K hy, fun e => hcK' (by
      rw [id, mem_singleton_iff] at e
      exact e ▸ hy)⟩)
    (fun y hy => hRseg y hy.1 hy.2) (fun y hy => by simp [hR, hy])
  -- the open simplex without its centre retracts onto the boundary
  have hhalf : ∀ y ∈ D.space, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • c ∈ A \ {c} := fun y hy => by
    have h0 := (hμ y (hDS hy)).2.2.2.2 (hmemD.1 hy)
    obtain ⟨h, h'⟩ := hray y (hDS hy) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by rw [h0]; positivity)
    refine ⟨⟨h, by rw [h', h0]; positivity⟩, fun e => hcD ?_⟩
    have hyc : y = c := by
      have e' : (1 / 2 : ℝ) • (y - c) = 0 := by
        linear_combination (norm := module) mem_singleton_iff.1 e
      exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_left (by norm_num))
    exact hyc ▸ hy
  have hseg : ∀ y ∈ A \ {c}, segment ℝ y ((1 / 2 : ℝ) • r y + (1 / 2 : ℝ) • c) ⊆ A \ {c} := by
    intro y hy
    obtain ⟨a, ha, hra⟩ := (hprop y ⟨hy.1.1, hy.2⟩).2.2.1
    intro z hz
    refine ⟨hconv.segment_subset hy.1 (hhalf _ (hrD y ⟨hy.1.1, hy.2⟩)).1 hz, fun e => hy.2 ?_⟩
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
    rw [mem_singleton_iff] at e ⊢
    rw [hra] at e
    have e' : (α + β / 2 * a) • (y - c) = 0 := by
      rw [← hc] at e
      rw [show α = 1 - β by linarith] at e ⊢
      linear_combination (norm := module) e
    have hne0 : α + β / 2 * a ≠ 0 := by
      rcases hα.eq_or_lt with rfl | h
      · rw [show β = 1 by linarith]; positivity
      · positivity
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_left hne0)
  have hrg : ∀ y ∈ D.space, r ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • c) = y := by
    intro y hy
    have h := (hprop y ⟨hDS hy, fun e => hcD (mem_singleton_iff.1 e ▸ hy :)⟩).2.2.2.2 (1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact (h (hhalf y hy).2).trans (hrfix y hy)
  obtain ⟨eI⟩ := nonempty_homotopyEquiv_of_segment (A := A \ {c}) (B := D.space)
    (g := fun y => (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • c)
    (hr.mono fun y hy => ⟨hy.1.1, hy.2⟩)
    ((continuousOn_id.const_smul _).add continuousOn_const)
    (fun y hy => hrD y ⟨hy.1.1, hy.2⟩) hhalf hseg hrg
  have hIA : Subtype.val '' (U ∩ V) = A \ {c} := by
    rw [image_inter Subtype.val_injective, hUA, hVA]
    exact subset_antisymm (fun y hy => ⟨hy.1, hy.2.2⟩) fun y hy => ⟨hy.1, hSK hy.1.1, hy.2⟩
  -- Mayer–Vietoris
  set N := max 1 (max N₁ N₂)
  have hcover : interior U ∪ interior V = univ := by
    rw [hUo.interior_eq, hVo.interior_eq]
    refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx e => hx fun h => hcK' ?_
    exact e ▸ h
  obtain ⟨hfin, hχ⟩ := IsHomologyFinite.of_cover (N := N) U V hcover
    ((isHomologyFinite_of_contractibleSpace (X := U)).mono (le_max_left _ _))
    (((hN₁.of_homotopyEquiv eV).of_homeomorph
      ((hemb.homeomorphImage V).trans (Homeomorph.setCongr hVA)).symm).mono ((le_max_left _ _).trans (le_max_right _ _)))
    (((hN₂.of_homotopyEquiv eI).of_homeomorph
      ((hemb.homeomorphImage (U ∩ V)).trans (Homeomorph.setCongr hIA)).symm).mono ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨N + 1, hfin, ?_⟩
  rw [hχ, eulerCharacteristic_eq_of_homeomorph
      ((hemb.homeomorphImage V).trans (Homeomorph.setCongr hVA)),
    eulerCharacteristic_eq_of_homeomorph
      ((hemb.homeomorphImage (U ∩ V)).trans (Homeomorph.setCongr hIA)),
    eulerCharacteristic_eq_of_homotopyEquiv eV, eulerCharacteristic_eq_of_homotopyEquiv eI,
    eulerCharacteristic_eq_one_of_contractibleSpace U, hχ₁, hχ₂, hK'set, hDset,
    sum_properSubsets_eq hsne, Finset.sum_erase_eq_sub hsK']
  ring

end Geometry.SimplicialComplex
