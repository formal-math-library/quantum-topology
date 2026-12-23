import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.AddCircle.Real


open Topology Set TopologicalSpace

noncomputable section

namespace TopMfld.CircleModel

local instance factTwelve : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩

abbrev S1 : Type := AddCircle (12 : ℝ)

def iooHomeo (c d : ℝ) (h : c < d) : Ioo c d ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  let hp : 0 < (d - c) / 2 := by linarith
  let e := affineHomeomorph ((d - c) / 2) ((c + d) / 2) hp.ne'
  have hs : e '' Ioo (-1) 1 = Ioo c d := by
    rw [affineHomeomorph_image_Ioo _ _ _ _ hp]
    congr 1 <;> ring
  (((Homeomorph.setCongr hs.symm).trans (e.image (Ioo (-1) 1)).symm).trans
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

def arc (c d : ℝ) : Opens S1 :=
  ⟨((↑) : ℝ → S1) '' Ioo c d, QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo⟩

def arcHomeo (c d : ℝ) (h : c < d) (hl : d ≤ c + 12) : arc c d ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  (((AddCircle.openPartialHomeomorphCoe (12 : ℝ) c).homeomorphOfImageSubsetSource
    (s := Ioo c d) (t := ((↑) : ℝ → S1) '' Ioo c d)
    (fun _ hx ↦ ⟨hx.1, hx.2.trans_le hl⟩) rfl).symm).trans (iooHomeo c d h)

theorem exists_int_of_coe_eq {t s : ℝ} (h : (t : S1) = s) : ∃ k : ℤ, t - s = 12 * k := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h)
  exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_comm]⟩

theorem coe_sub_twelve (s : ℝ) : ((s - 12 : ℝ) : S1) = s := by
  rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

theorem arc01 : (arc (-3) 3 : Set S1) ∩ arc 1 7 = arc 1 3 := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
    obtain ⟨k, hk⟩ := exists_int_of_coe_eq hst
    have k1 : (k : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have k2 : (-1 : ℝ) < k := by linarith [hs.1, hs.2, ht.1, ht.2]
    have : k = 0 := by
      have a : k < 1 := by exact_mod_cast k1
      have b : -1 < k := by exact_mod_cast k2
      omega
    subst this
    simp only [Int.cast_zero, mul_zero] at hk
    refine ⟨s, ⟨hs.1, by linarith [ht.2]⟩, hst⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩⟩

theorem arc12 : (arc 1 7 : Set S1) ∩ arc 5 11 = arc 5 7 := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
    obtain ⟨k, hk⟩ := exists_int_of_coe_eq hst
    have k1 : (k : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have k2 : (-1 : ℝ) < k := by linarith [hs.1, hs.2, ht.1, ht.2]
    have : k = 0 := by
      have a : k < 1 := by exact_mod_cast k1
      have b : -1 < k := by exact_mod_cast k2
      omega
    subst this
    simp only [Int.cast_zero, mul_zero] at hk
    refine ⟨s, ⟨hs.1, by linarith [ht.2]⟩, hst⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩⟩

theorem arc02 : (arc (-3) 3 : Set S1) ∩ arc 5 11 = arc 9 11 := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
    obtain ⟨k, hk⟩ := exists_int_of_coe_eq hst
    have k1 : (0 : ℝ) < k := by linarith [hs.1, hs.2, ht.1, ht.2]
    have k2 : (k : ℝ) < 2 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have : k = 1 := by
      have a : 0 < k := by exact_mod_cast k1
      have b : k < 2 := by exact_mod_cast k2
      omega
    subst this
    simp only [Int.cast_one, mul_one] at hk
    refine ⟨s, ⟨by linarith [ht.1], hs.2⟩, hst⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t - 12, ⟨by linarith [ht.1], by linarith [ht.2]⟩, coe_sub_twelve t⟩,
      ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩⟩

theorem arc012 : (arc (-3) 3 : Set S1) ∩ arc 1 7 ∩ arc 5 11 = ∅ := by
  rw [arc01, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
  obtain ⟨k, hk⟩ := exists_int_of_coe_eq hst
  have k1 : (0 : ℝ) < k := by linarith [hs.1, hs.2, ht.1, ht.2]
  have k2 : (k : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
  have a : 0 < k := by exact_mod_cast k1
  have b : k < 1 := by exact_mod_cast k2
  omega

theorem arc_cover (x : S1) : x ∈ arc (-3) 3 ∨ x ∈ arc 1 7 ∨ x ∈ arc 5 11 := by
  have hx : x ∈ ((↑) : ℝ → S1) '' Ico (-2) (-2 + 12) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  obtain ⟨t, ht, rfl⟩ := hx
  rcases lt_or_ge t 3 with h | h
  · exact Or.inl ⟨t, ⟨by linarith [ht.1], h⟩, rfl⟩
  rcases lt_or_ge t 7 with h' | h'
  · exact Or.inr (Or.inl ⟨t, ⟨by linarith, h'⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩)

def cover : Fin 3 → Opens S1 := ![arc (-3) 3, arc 1 7, arc 5 11]

theorem mem_inf_cover (S : Finset (Fin 3)) (x : S1) :
    x ∈ ((S.inf cover : Opens S1) : Set S1) ↔ ∀ i ∈ S, x ∈ cover i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ i hi ↦ absurd hi (Finset.notMem_empty i), fun _ ↦ trivial⟩
  | insert j S hj ih =>
    rw [Finset.inf_insert, Opens.coe_inf, Set.mem_inter_iff, ih, Finset.forall_mem_insert]
    rfl

def circle : TopMfld 1 where
  carrier := S1
  isFinitaryManifold := by
    refine ⟨inferInstance, Fin 3, inferInstance, cover, ?_, fun S hS hne ↦ ?_⟩
    · refine eq_top_iff.2 fun x _ ↦ ?_
      rcases arc_cover x with h | h | h
      · exact Opens.mem_iSup.2 ⟨0, h⟩
      · exact Opens.mem_iSup.2 ⟨1, h⟩
      · exact Opens.mem_iSup.2 ⟨2, h⟩
    · have key (T : Opens S1) (hT : ((S.inf cover : Opens S1) : Set S1) = T)
          (e : T ≃ₜ EuclideanSpace ℝ (Fin 1)) :
          Nonempty ((S.inf cover : Opens S1) ≃ₜ EuclideanSpace ℝ (Fin 1)) :=
        ⟨(Homeomorph.setCongr hT).trans e⟩
      have hset (A : Set S1) (hA : ∀ x, (∀ i ∈ S, x ∈ cover i) ↔ x ∈ A) :
          ((S.inf cover : Opens S1) : Set S1) = A :=
        Set.ext fun x ↦ (mem_inf_cover S x).trans (hA x)
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S
      · exfalso
        obtain ⟨x, hx⟩ := hne
        have hx' := (mem_inf_cover S x).1 hx
        have : x ∈ (arc (-3) 3 : Set S1) ∩ arc 1 7 ∩ arc 5 11 :=
          ⟨⟨hx' 0 h0, hx' 1 h1⟩, hx' 2 h2⟩
        rw [arc012] at this
        exact this
      · refine key (arc 1 3) (hset _ fun x ↦ ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩)
          (arcHomeo 1 3 (by norm_num) (by norm_num))
        · rw [← arc01]; exact ⟨h 0 h0, h 1 h1⟩
        · rw [← arc01] at h
          fin_cases i
          exacts [h.1, h.2, absurd hi h2]
      · refine key (arc 9 11) (hset _ fun x ↦ ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩)
          (arcHomeo 9 11 (by norm_num) (by norm_num))
        · rw [← arc02]; exact ⟨h 0 h0, h 2 h2⟩
        · rw [← arc02] at h
          fin_cases i
          exacts [h.1, absurd hi h1, h.2]
      · refine key (arc (-3) 3) (hset _ fun x ↦ ⟨fun h ↦ h 0 h0, fun h i hi ↦ ?_⟩)
          (arcHomeo (-3) 3 (by norm_num) (by norm_num))
        fin_cases i
        exacts [h, absurd hi h1, absurd hi h2]
      · refine key (arc 5 7) (hset _ fun x ↦ ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩)
          (arcHomeo 5 7 (by norm_num) (by norm_num))
        · rw [← arc12]; exact ⟨h 1 h1, h 2 h2⟩
        · rw [← arc12] at h
          fin_cases i
          exacts [absurd hi h0, h.1, h.2]
      · refine key (arc 1 7) (hset _ fun x ↦ ⟨fun h ↦ h 1 h1, fun h i hi ↦ ?_⟩)
          (arcHomeo 1 7 (by norm_num) (by norm_num))
        fin_cases i
        exacts [absurd hi h0, h, absurd hi h2]
      · refine key (arc 5 11) (hset _ fun x ↦ ⟨fun h ↦ h 2 h2, fun h i hi ↦ ?_⟩)
          (arcHomeo 5 11 (by norm_num) (by norm_num))
        fin_cases i
        exacts [absurd hi h0, absurd hi h1, h]
      · exfalso
        obtain ⟨i, hi⟩ := hS
        fin_cases i
        exacts [h0 hi, h1 hi, h2 hi]

theorem preconnectedSpace_circle : PreconnectedSpace circle :=
  inferInstanceAs (PreconnectedSpace S1)

theorem compactSpace_circle : CompactSpace circle :=
  inferInstanceAs (CompactSpace S1)

end TopMfld.CircleModel
