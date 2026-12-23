/-
The sections of the sheaf of a graded algebra on a basic open set.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.GradedSheaf

/-!
# Sections on basic open sets

On the basic open set of a homogeneous element `f` of positive degree `m` every section of the
sheaf of a graded algebra is one fraction `b / f ^ k` with `b` of degree `m k`, and two fractions
give the same section exactly when they agree after a power of `f`.

## Main results

* `ShortProofs.QuiverSheaf.exists_eq_fractionSection`: every section is a fraction.
* `ShortProofs.QuiverSheaf.fractionSection_eq_iff`: equality of fractions.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat

namespace ShortProofs.QuiverSheaf

variable {S : Type u} {σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {B : Type u} [Ring B] [Algebra S B] {ℬ : ℕ → AddSubgroup B}
  (hB : IsGradedAlgebra 𝒜 ℬ)

/-- A homogeneous element that lies in every relevant prime over a homogeneous ideal lies in the
radical of the ideal, as it lies in every irrelevant one. -/
theorem mem_radical_of_forall_point {I : Ideal S} (hI : I.IsHomogeneous 𝒜) {f : S} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (h : ∀ x : ProjectiveSpectrum 𝒜, I ≤ x.asHomogeneousIdeal.toIdeal →
      f ∈ x.asHomogeneousIdeal.toIdeal) : f ∈ I.radical := by
  rw [hI.radical_eq, Submodule.mem_sInf]
  rintro J ⟨hJ, hIJ, hJp⟩
  by_contra hfJ
  refine hfJ (h ⟨⟨J, hJ⟩, hJp, fun hle => hfJ (hle ?_)⟩ hIJ)
  exact (HomogeneousIdeal.mem_irrelevant_iff 𝒜 f).2
    ((GradedRing.proj_apply 𝒜 0 f).trans (DirectSum.decompose_of_mem_ne 𝒜 hf hm.ne'))

include hB in
/-- An element of one degree that is zero in the localisations at all points of a basic open set
is killed by a power of the function. -/
theorem exists_pow_smul_eq_zero {f : S} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) {i : ℕ} {b : B}
    (hb : b ∈ ℬ i)
    (h : ∀ x ∈ ProjectiveSpectrum.basicOpen 𝒜 f,
      ∃ u ∉ (x : ProjectiveSpectrum 𝒜).asHomogeneousIdeal.toIdeal, u • b = 0) :
    ∃ k : ℕ, f ^ k • b = 0 := by
  let I : Ideal S :=
    { carrier := {u | u • b = 0}
      zero_mem' := zero_smul S b
      add_mem' := fun {u v} (hu : u • b = 0) (hv : v • b = 0) =>
        show (u + v) • b = 0 by rw [add_smul, hu, hv, add_zero]
      smul_mem' := fun c u (hu : u • b = 0) =>
        show (c * u) • b = 0 by rw [mul_smul, hu, smul_zero] }
  obtain ⟨k, hk⟩ : f ∈ I.radical :=
    mem_radical_of_forall_point (fun j u hu => hB.proj_smul_eq_zero u hb hu j) hf hm fun x hx => by
      by_contra hfx
      obtain ⟨u, hu, hub⟩ := h x ((ProjectiveSpectrum.mem_basicOpen ..).2 hfx)
      exact hu (hx hub)
  exact ⟨k, hk⟩

/-- The section `b / f ^ k` on the basic open set of `f`. -/
def fractionSection {f : S} {m : ℕ} (hf : f ∈ 𝒜 m) {k : ℕ} {b : B} (hb : b ∈ ℬ (m * k)) :
    (gradedSheaf hB).presheaf.obj (op (Proj.basicOpen 𝒜 f)) :=
  ⟨fun x => LocalizedModule.mk b ⟨f ^ k, (denominators x.1).pow_mem x.2 k⟩,
    fun x => ⟨_, x.2, 𝟙 _, m * k, b, f ^ k, hb,
      by simpa [mul_comm] using SetLike.pow_mem_graded k hf,
      fun y => (denominators y.1).pow_mem y.2 k, fun _ => rfl⟩⟩

include hB in
/-- Every section is a fraction on a basic neighbourhood of each point, inside a given basic open
set. -/
theorem exists_local_fraction {f : S} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (s : (gradedSheaf hB).presheaf.obj (op (Proj.basicOpen 𝒜 f)))
    (x : Proj.basicOpen 𝒜 f) :
    ∃ (i : ℕ) (t : S) (b : B), t ∉ (x.1 : ProjectiveSpectrum 𝒜).asHomogeneousIdeal.toIdeal ∧
      t ∈ 𝒜 i ∧ 0 < i ∧ b ∈ ℬ i ∧
        ∀ (y : ProjectiveSpectrum 𝒜) (ht : t ∉ y.asHomogeneousIdeal.toIdeal),
        ∃ hy : y ∈ ProjectiveSpectrum.basicOpen 𝒜 f,
          s.1 ⟨y, hy⟩ = LocalizedModule.mk b ⟨t, ht⟩ := by
  obtain ⟨V, hxV, iV, n, b, t, hb, ht, h, w⟩ := s.2 x
  obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, hxu, huV⟩ :=
    (Proj.isBasis_basicOpen 𝒜).exists_subset_of_mem_open hxV V.isOpen
  rw [SetLike.mem_coe, Proj.basicOpen_eq_iSup_proj, Opens.mem_iSup] at hxu
  obtain ⟨j, hj⟩ := hxu
  set v := GradedRing.proj 𝒜 j u with hv
  have hle : Proj.basicOpen 𝒜 v ≤ V := le_trans
    ((le_iSup (fun j => Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 j u)) j).trans
      (Proj.basicOpen_eq_iSup_proj 𝒜 u).ge) huV
  have hv' : v ∈ 𝒜 j := by rw [hv, GradedRing.proj_apply]; exact SetLike.coe_mem _
  refine ⟨j + m + n, v * f * t, (v * f) • b, ?_,
    SetLike.mul_mem_graded (SetLike.mul_mem_graded hv' hf) ht, by omega,
    hB.smul_mem (SetLike.mul_mem_graded hv' hf) hb, fun y hy => ?_⟩
  · exact (denominators x.1).mul_mem ((denominators x.1).mul_mem hj x.2) (h ⟨x.1, hxV⟩)
  · have hyv : v ∉ y.asHomogeneousIdeal.toIdeal := fun hh =>
      hy (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hh))
    have hyf : f ∉ y.asHomogeneousIdeal.toIdeal := fun hh =>
      hy (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hh))
    refine ⟨hyf, (w ⟨y, hle hyv⟩).trans (LocalizedModule.mk_eq.2 ⟨1, ?_⟩)⟩
    simp only [Submonoid.smul_def, one_smul, smul_smul]
    exact congrArg (· • b) (mul_comm t (v * f)).symm

include hB in
/-- Two fractions give the same section exactly when they agree after a power of `f`. -/
theorem fractionSection_eq_iff {f : S} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) {k k' : ℕ} {b b' : B}
    (hb : b ∈ ℬ (m * k)) (hb' : b' ∈ ℬ (m * k')) :
    fractionSection hB hf hb = fractionSection hB hf hb' ↔
      ∃ j : ℕ, f ^ j • (f ^ k' • b - f ^ k • b') = 0 := by
  have hpow : ∀ j, f ^ j ∈ 𝒜 (m * j) := fun j => by
    simpa [mul_comm] using SetLike.pow_mem_graded j hf
  constructor
  · intro h
    refine exists_pow_smul_eq_zero hB hf hm (sub_mem (hB.smul_mem (hpow k') hb)
      (Nat.add_comm (m * k) (m * k') ▸ hB.smul_mem (hpow k) hb')) fun x hx => ?_
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)
    refine ⟨u.1, u.2, ?_⟩
    rw [smul_sub, sub_eq_zero]
    exact hu
  · rintro ⟨j, hj⟩
    refine Subtype.ext (funext fun x => LocalizedModule.mk_eq.2
      ⟨⟨f ^ j, (denominators x.1).pow_mem x.2 j⟩, ?_⟩)
    rw [smul_sub, sub_eq_zero] at hj
    exact hj

include hB in
/-- **Every section on a basic open set is one fraction.** -/
theorem exists_eq_fractionSection {f : S} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (s : (gradedSheaf hB).presheaf.obj (op (Proj.basicOpen 𝒜 f))) :
    ∃ (k : ℕ) (b : B) (hb : b ∈ ℬ (m * k)), s = fractionSection hB hf hb := by
  classical
  choose i t b hxt ht hi hb hw using exists_local_fraction hB hf hm s
  obtain ⟨M, hM⟩ : f ∈ (Ideal.span (Set.range t)).radical := by
    refine mem_radical_of_forall_point (Ideal.homogeneous_span 𝒜 _ ?_) hf hm fun x hx => ?_
    · rintro _ ⟨y, rfl⟩; exact ⟨_, ht y⟩
    · by_contra hfx
      exact hxt ⟨x, hfx⟩ (hx (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hM
  set T := c.support
  have key : ∀ a a', ∃ j : ℕ, (t a * t a') ^ j • (t a' • b a - t a • b a') = 0 := fun a a' => by
    refine exists_pow_smul_eq_zero hB (SetLike.mul_mem_graded (ht a) (ht a'))
      (Nat.add_pos_left (hi a) _) (sub_mem (hB.smul_mem (ht a') (hb a))
        (Nat.add_comm (i a) (i a') ▸ hB.smul_mem (ht a) (hb a'))) fun y hy => ?_
    obtain ⟨hy₁, hy₂⟩ : t a ∉ y.asHomogeneousIdeal.toIdeal ∧
        t a' ∉ y.asHomogeneousIdeal.toIdeal :=
      ⟨fun h => hy (Ideal.mul_mem_right _ _ h), fun h => hy (Ideal.mul_mem_left _ _ h)⟩
    obtain ⟨_, e⟩ := hw a y hy₁
    obtain ⟨_, e'⟩ := hw a' y hy₂
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 (e.symm.trans e')
    exact ⟨u.1, u.2, by rw [smul_sub, sub_eq_zero]; exact hu⟩
  choose J hJ using key
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ T, ∀ a' ∈ T, J a a' ≤ N :=
    ⟨(T ×ˢ T).sup fun p => J p.1 p.2, fun a ha a' ha' =>
      Finset.le_sup (f := fun p => J p.1 p.2) (Finset.mk_mem_product ha ha')⟩
  have hcross : ∀ a ∈ T, ∀ a' ∈ T,
      t a' ^ (N + 1) • t a ^ N • b a = t a ^ (N + 1) • t a' ^ N • b a' := by
    intro a ha a' ha'
    obtain ⟨d, hd⟩ := Nat.le.dest (hN a ha a' ha')
    have e := congrArg (fun z => (t a * t a') ^ d • z) (hJ a a')
    simp only [smul_zero, smul_sub, sub_eq_zero, smul_smul] at e
    simp only [smul_smul, pow_succ]
    rw [← hd]
    convert e using 2 <;> ring
  obtain ⟨K, hK⟩ : f ^ M ∈ (Ideal.span (Set.range fun a : T => t a.1 ^ (N + 1))).radical := by
    rw [← hc]
    refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ⟨N + 1, ?_⟩
    exact Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩
  rw [← pow_mul] at hK
  set L := M * K
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hK
  let g' : T → S := fun a => if i a.1 * (N + 1) ≤ m * L then
    (DirectSum.decompose 𝒜 (g a) (m * L - i a.1 * (N + 1)) : S) else 0
  have hfL : f ^ L = ∑ a : T, g' a * t a.1 ^ (N + 1) := by
    have h1 : f ^ L ∈ 𝒜 (m * L) := by simpa [mul_comm] using SetLike.pow_mem_graded L hf
    rw [← DirectSum.decompose_of_mem_same 𝒜 h1, ← GradedRing.proj_apply, ← hg, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hta : t a.1 ^ (N + 1) ∈ 𝒜 (i a.1 * (N + 1)) := by
      simpa [mul_comm] using SetLike.pow_mem_graded (N + 1) (ht a.1)
    rw [smul_eq_mul, GradedRing.proj_apply]
    simp only [g']
    split_ifs with h
    · exact DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hta h
    · exact (DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hta h).trans (zero_mul _).symm
  let r : B := ∑ a : T, g' a • t a.1 ^ N • b a.1
  have hr : r ∈ ℬ (m * L) := by
    refine sum_mem fun a _ => ?_
    simp only [g']
    split_ifs with h
    · have hta : t a.1 ^ N ∈ 𝒜 (i a.1 * N) := by
        simpa [mul_comm] using SetLike.pow_mem_graded N (ht a.1)
      have := hB.smul_mem (SetLike.coe_mem
        (DirectSum.decompose 𝒜 (g a) (m * L - i a.1 * (N + 1)))) (hB.smul_mem hta (hb a.1))
      rwa [show m * L - i a.1 * (N + 1) + (i a.1 * N + i a.1) = m * L by
        rw [← Nat.mul_succ]; exact Nat.sub_add_cancel h] at this
    · rw [zero_smul]; exact zero_mem _
  refine ⟨L, r, hr, Subtype.ext (funext fun y => ?_)⟩
  obtain ⟨a, ha, hta⟩ : ∃ a ∈ T, t a ∉ y.1.asHomogeneousIdeal.toIdeal := by
    by_contra h
    push Not at h
    refine (denominators y.1).pow_mem y.2 L ?_
    rw [hfL]
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ (h a.1 a.2) _ (Nat.succ_pos N))
  obtain ⟨_, e⟩ := hw a y.1 hta
  refine e.trans (LocalizedModule.mk_eq.2 ⟨⟨t a ^ N, (denominators y.1).pow_mem hta N⟩, ?_⟩)
  change t a ^ N • f ^ L • b a = t a ^ N • t a • r
  have : f ^ L • t a ^ N • b a = t a ^ (N + 1) • r := by
    rw [hfL, Finset.sum_smul]
    simp only [r, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [mul_smul, hcross a ha a'.1 a'.2, smul_comm]
  rw [smul_comm, this, smul_smul, ← pow_succ]

end ShortProofs.QuiverSheaf

end
