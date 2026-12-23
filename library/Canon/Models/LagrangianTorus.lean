import Canon.Models.LagrangianTorus.Base
import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Canon.Lemmas.Manifold.FlatTorusAtlas
import Canon.Models.FirstHomology.Transport
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section

namespace LagrangianTorusModel

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Module FirstHomology FirstHomology.Transport QuadraticMap QuadraticForm

/-- Wall's index of the meridian, longitude and diagonal lines of the torus is `1`. -/
theorem wallIndex_torusLine :
    LinearMap.BilinForm.wallIndex torusH1Form (torusLine 1 0) (torusLine 0 1) (torusLine 1 1) =
      1 := by
  unfold LinearMap.BilinForm.wallIndex
  dsimp only
  generalize hPdef : Submodule.comap ((torusLine 1 0).subtype.coprod (torusLine 0 1).subtype)
    (torusLine 1 1) = P
  set Q := LinearMap.BilinMap.toQuadraticMap (LinearMap.compl₁₂ torusH1Form
    ((torusLine 1 0).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ P.subtype)
    ((torusLine 0 1).subtype ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ P.subtype)) with hQdef
  have memP : ∀ x : torusLine 1 0 × torusLine 0 1, x ∈ P ↔
      (x.1 : realH1 torus2) + x.2 ∈ torusLine 1 1 := fun x => by
    rw [← hPdef, Submodule.mem_comap, LinearMap.coprod_apply, Submodule.subtype_apply,
      Submodule.subtype_apply]
  have hA : ∀ a : torusLine 1 0, ∃ s : ℝ, s • meridian = a := fun a => by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 a.2
    exact ⟨s, by simpa only [one_smul, zero_smul, add_zero] using hs⟩
  have hB : ∀ b : torusLine 0 1, ∃ t : ℝ, t • longitude = b := fun b => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 b.2
    exact ⟨t, by simpa only [one_smul, zero_smul, zero_add] using ht⟩
  have hP : ∀ p : P, ∃ r : ℝ, r • meridian = (p.1.1 : realH1 torus2) ∧
      r • longitude = (p.1.2 : realH1 torus2) := fun p => by
    obtain ⟨s, hs⟩ := hA p.1.1
    obtain ⟨t, ht⟩ := hB p.1.2
    have hC : (p.1.1 : realH1 torus2) + p.1.2 ∈ torusLine 1 1 := (memP p.1).1 p.2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hC
    have h0 : (s - r) • meridian + (t - r) • longitude = 0 :=
      calc _ = (s • meridian + t • longitude) - r • ((1 : ℝ) • meridian + (1 : ℝ) • longitude) :=
            by module
        _ = 0 := by rw [hs, ht, hr, sub_self]
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul h0
    refine ⟨r, ?_, ?_⟩
    · rw [← hs, sub_eq_zero.1 h1]
    · rw [← ht, sub_eq_zero.1 h2]
  have hQ : ∀ p : P, ∀ r : ℝ, r • meridian = (p.1.1 : realH1 torus2) →
      r • longitude = (p.1.2 : realH1 torus2) →
      Q p = r ^ 2 := fun p r h1 h2 => by
    change torusH1Form (p.1.1 : realH1 torus2) (p.1.2 : realH1 torus2) = r ^ 2
    rw [← h1, ← h2]
    simp only [map_smul, LinearMap.smul_apply, torusH1Form_meridian_longitude, smul_eq_mul]
    ring
  have hpos : Q.PosDef := fun p hp => by
    obtain ⟨r, h1, h2⟩ := hP p
    rw [hQ p r h1 h2]
    have hr : r ≠ 0 := by
      rintro rfl
      apply hp
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact h1.symm.trans (zero_smul ℝ _)
      · exact h2.symm.trans (zero_smul ℝ _)
    exact lt_of_le_of_ne (sq_nonneg r) (Ne.symm (pow_ne_zero 2 hr))
  have hm : meridian ∈ torusLine 1 0 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul, zero_smul, add_zero]⟩
  have hl : longitude ∈ torusLine 0 1 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul, zero_smul, zero_add]⟩
  have hml : meridian + longitude ∈ torusLine 1 1 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul]⟩
  let p₀ : P := ⟨(⟨meridian, hm⟩, ⟨longitude, hl⟩), (memP _).2 hml⟩
  have hp₀ : p₀ ≠ 0 := fun h => by
    have e : meridian = 0 := congrArg (fun q : P => ((q.1.1 : torusLine 1 0) : realH1 torus2)) h
    exact smul_add_smul_ne_zero (a := 1) (b := 0) (Or.inl one_ne_zero)
      (by rw [e, one_smul, zero_smul, add_zero])
  have hle : finrank ℝ P ≤ 1 := finrank_le_one p₀ fun w => by
    obtain ⟨r, h1, h2⟩ := hP w
    refine ⟨r, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · exact h1
    · exact h2
  have hge : 0 < finrank ℝ P := Module.finrank_pos_iff_exists_ne_zero.2 ⟨p₀, hp₀⟩
  have hsp : sigPos Q = 1 := by
    refine le_antisymm ((sigPos_le_finrank _).trans hle) ?_
    have h := le_sigPos_of_posDef Q (V := ⊤)
      (fun x hx => hpos x (fun h0 => hx (Subtype.ext h0)))
    rw [finrank_top] at h
    exact (Nat.succ_le_of_lt hge).trans h
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q)
  have hsn : sigNeg Q = 0 := by omega
  rw [hsp, hsn]
  norm_num

/-- Wall's index of the longitude, meridian and diagonal lines of the torus is `-1`: swapping the
first two lines of `wallIndex_torusLine` changes the sign. -/
theorem wallIndex_torusLine_swap :
    LinearMap.BilinForm.wallIndex torusH1Form (torusLine 0 1) (torusLine 1 0) (torusLine 1 1) =
      -1 := by
  unfold LinearMap.BilinForm.wallIndex
  dsimp only
  generalize hPdef : Submodule.comap ((torusLine 0 1).subtype.coprod (torusLine 1 0).subtype)
    (torusLine 1 1) = P
  set Q := LinearMap.BilinMap.toQuadraticMap (LinearMap.compl₁₂ torusH1Form
    ((torusLine 0 1).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ P.subtype)
    ((torusLine 1 0).subtype ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ P.subtype)) with hQdef
  have memP : ∀ x : torusLine 0 1 × torusLine 1 0, x ∈ P ↔
      (x.1 : realH1 torus2) + x.2 ∈ torusLine 1 1 := fun x => by
    rw [← hPdef, Submodule.mem_comap, LinearMap.coprod_apply, Submodule.subtype_apply,
      Submodule.subtype_apply]
  have hA : ∀ a : torusLine 0 1, ∃ s : ℝ, s • longitude = a := fun a => by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 a.2
    exact ⟨s, by simpa only [one_smul, zero_smul, zero_add] using hs⟩
  have hB : ∀ b : torusLine 1 0, ∃ t : ℝ, t • meridian = b := fun b => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 b.2
    exact ⟨t, by simpa only [one_smul, zero_smul, add_zero] using ht⟩
  have hP : ∀ p : P, ∃ r : ℝ, r • longitude = (p.1.1 : realH1 torus2) ∧
      r • meridian = (p.1.2 : realH1 torus2) := fun p => by
    obtain ⟨s, hs⟩ := hA p.1.1
    obtain ⟨t, ht⟩ := hB p.1.2
    have hC : (p.1.1 : realH1 torus2) + p.1.2 ∈ torusLine 1 1 := (memP p.1).1 p.2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hC
    have h0 : (t - r) • meridian + (s - r) • longitude = 0 :=
      calc _ = (s • longitude + t • meridian) - r • ((1 : ℝ) • meridian + (1 : ℝ) • longitude) :=
            by module
        _ = 0 := by rw [hs, ht, hr, sub_self]
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul h0
    refine ⟨r, ?_, ?_⟩
    · rw [← hs, sub_eq_zero.1 h2]
    · rw [← ht, sub_eq_zero.1 h1]
  have hlm : torusH1Form longitude meridian = -1 := by
    rw [← LinearMap.IsAlt.neg torusH1Form_isAlt meridian longitude,
      torusH1Form_meridian_longitude]
  have hQ : ∀ p : P, ∀ r : ℝ, r • longitude = (p.1.1 : realH1 torus2) →
      r • meridian = (p.1.2 : realH1 torus2) →
      Q p = -r ^ 2 := fun p r h1 h2 => by
    change torusH1Form (p.1.1 : realH1 torus2) (p.1.2 : realH1 torus2) = -r ^ 2
    rw [← h1, ← h2]
    simp only [map_smul, LinearMap.smul_apply, hlm, smul_eq_mul]
    ring
  have hneg : (-Q).PosDef := fun p hp => by
    obtain ⟨r, h1, h2⟩ := hP p
    rw [neg_apply, hQ p r h1 h2, neg_neg]
    have hr : r ≠ 0 := by
      rintro rfl
      apply hp
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact h1.symm.trans (zero_smul ℝ _)
      · exact h2.symm.trans (zero_smul ℝ _)
    exact lt_of_le_of_ne (sq_nonneg r) (Ne.symm (pow_ne_zero 2 hr))
  have hm : meridian ∈ torusLine 1 0 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul, zero_smul, add_zero]⟩
  have hl : longitude ∈ torusLine 0 1 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul, zero_smul, zero_add]⟩
  have hlm' : longitude + meridian ∈ torusLine 1 1 :=
    Submodule.mem_span_singleton.2 ⟨1, by simp only [one_smul]; exact add_comm _ _⟩
  let p₀ : P := ⟨(⟨longitude, hl⟩, ⟨meridian, hm⟩), (memP _).2 hlm'⟩
  have hp₀ : p₀ ≠ 0 := fun h => by
    have e : meridian = 0 := congrArg (fun q : P => ((q.1.2 : torusLine 1 0) : realH1 torus2)) h
    exact smul_add_smul_ne_zero (a := 1) (b := 0) (Or.inl one_ne_zero)
      (by rw [e, one_smul, zero_smul, add_zero])
  have hle : finrank ℝ P ≤ 1 := finrank_le_one p₀ fun w => by
    obtain ⟨r, h1, h2⟩ := hP w
    refine ⟨r, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · exact h1
    · exact h2
  have hge : 0 < finrank ℝ P := Module.finrank_pos_iff_exists_ne_zero.2 ⟨p₀, hp₀⟩
  have hsn : sigNeg Q = 1 := by
    rw [← sigPos_neg]
    refine le_antisymm ((sigPos_le_finrank _).trans hle) ?_
    have h := le_sigPos_of_posDef (-Q) (V := ⊤)
      (fun x hx => hneg x (fun h0 => hx (Subtype.ext h0)))
    rw [finrank_top] at h
    exact (Nat.succ_le_of_lt hge).trans h
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q)
  have hsp : sigPos Q = 0 := by omega
  rw [hsp, hsn]
  norm_num

end LagrangianTorusModel
