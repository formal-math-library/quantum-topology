/-
The boundary unitary of one cut localised where it crosses the boundaries of another cut.
-/
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.EdgeUnitary

/-!
# Corners of two cuts

The generator at the near boundary of the cut `v`, kept only near the near or near the far boundary
of the cut `u`, moves the corrected charge of `u` only there, as does the full generator up to the
restriction error.

* `SharedLemmas.ChargedTerms.cornerGenerator`, `farCornerGenerator`: the two restrictions.
* `SharedLemmas.ChargedTerms.transportedCharge`: the charge moved across `u` at a corner.
* `SharedLemmas.ChargedTerms.IsHallEstimate.norm_conj_nearGenerator_sub_le`: the full generator
  moves the corrected charge as the two corners do.
-/

open Finset MeasureTheory LatticeDynamics Quantum.Lattice

namespace SharedLemmas.ChargedTerms

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : V → ℕ}
  {emb : ∀ X : Finset V, VolumeOp D X →⋆ₐ[ℂ] (E →L[ℂ] E)} {hι : IsQuasiLocalAlgebra D emb}
  {ν : ∀ x, VolumeOp D {x}} (d : ChargedTerms hι ν κ) (W : ℝ → ℝ) (L ℓ : ℕ) (u v : V → ℤ)

/-- The near generator of `v` restricted to the near boundary of `u`. -/
noncomputable def cornerGenerator : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) v (posCut v ∩ nearCut v (16 * ℓ) ∩ nearCut u (32 * ℓ))
    (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ))

/-- The near generator of `v` restricted to the far boundary of `u`. -/
noncomputable def farCornerGenerator : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) v (posCut v ∩ nearCut v (16 * ℓ) ∩ farCut L u (32 * ℓ))
    (nearCut v (3 * d.range) ∩ farCut L u (32 * ℓ))

/-- The corrected charge of `u` with the currents at the corner only. -/
noncomputable def cornerCharge : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) u (posCut u) (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ))

/-- The charge moved across `u` at the corner. -/
noncomputable def transportedCharge : E →L[ℂ] E :=
  star (fluxUnitary (d.cornerGenerator W ℓ u v)) * d.cornerCharge W ℓ u v *
    fluxUnitary (d.cornerGenerator W ℓ u v) - d.cornerCharge W ℓ u v

/-- The charge moved across `u` at the far corner. -/
noncomputable def farTransportedCharge : E →L[ℂ] E :=
  star (fluxUnitary (d.farCornerGenerator W L ℓ u v)) * d.correctedCharge W ℓ u *
    fluxUnitary (d.farCornerGenerator W L ℓ u v) - d.correctedCharge W ℓ u

omit [Fintype V] [DecidableEq V] [Fintype κ] in
/-- A part commuting with a unitary does not enter the change by its conjugation. -/
theorem conj_add_sub_of_commute {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    {b : E →L[ℂ] E} (h : Commute U b) (a : E →L[ℂ] E) :
    star U * (a + b) * U - (a + b) = star U * a * U - a := by
  rw [mul_add, add_mul, mul_assoc (star U) b, ← h.eq, ← mul_assoc (star U) U,
    Unitary.star_mul_self_of_mem hU, one_mul]
  abel

omit [Fintype V] [DecidableEq V] [Fintype κ] in
/-- Conjugation changes an element as it changes one that differs from it by a commuting part. -/
theorem conj_eq_add_of_commute_sub {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    {q c : E →L[ℂ] E} (h : Commute U (q - c)) :
    star U * q * U = q + (star U * c * U - c) := by
  rw [← conj_add_sub_of_commute hU h c, add_sub_cancel, add_sub_cancel]

omit [Fintype V] [DecidableEq V] [Fintype κ] in
/-- Two successive conjugations change an element by both changes when the second fixes the first
change. -/
theorem conj_mul_eq_add {U U' : E →L[ℂ] E} (hU' : U' ∈ unitary (E →L[ℂ] E))
    {q t : E →L[ℂ] E} (hU : star U * q * U = q + t) (h : Commute U' t) :
    star (U * U') * q * (U * U') = q + t + (star U' * q * U' - q) := by
  rw [star_mul, ← conj_add_sub_of_commute hU' h q, ← hU]
  simp only [mul_assoc]
  abel

/-- A charge moved by conjugation is self-adjoint. -/
theorem isSelfAdjoint_transportedCharge : IsSelfAdjoint (d.transportedCharge W ℓ u v) :=
  ((d.isSelfAdjoint_generator W _ u _ _).conjugate' _).sub (d.isSelfAdjoint_generator W _ u _ _)

/-- The charge moved at the far corner is self-adjoint. -/
theorem isSelfAdjoint_farTransportedCharge : IsSelfAdjoint (d.farTransportedCharge W L ℓ u v) :=
  ((d.isSelfAdjoint_generator W _ u _ _).conjugate' _).sub (d.isSelfAdjoint_generator W _ u _ _)

/-- The corner generator is self-adjoint. -/
theorem isSelfAdjoint_cornerGenerator : IsSelfAdjoint (d.cornerGenerator W ℓ u v) :=
  d.isSelfAdjoint_generator W _ v _ _

/-- The far corner generator is self-adjoint. -/
theorem isSelfAdjoint_farCornerGenerator : IsSelfAdjoint (d.farCornerGenerator W L ℓ u v) :=
  d.isSelfAdjoint_generator W _ v _ _

namespace IsHallEstimate

variable {d W L ℓ u v} {ψ : E} {e Δ B ε η : ℝ} (hd : d.IsHallEstimate W L ℓ ψ e Δ B ε η)
  (hu : IsCut d.G L u) (hv : IsCut d.G L v)

include hd hu

/-- All local currents of a cut live near its two boundaries. -/
theorem currentSum_mem_union (Z : Finset V) :
    d.currentSum W (d.range + ℓ) u Z ∈ d.P (nearCut u (5 * ℓ) ∪ farCut L u (5 * ℓ)) := by
  have hR := hd.range_le
  refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hu fun a _ hb => ?_
  rcases mem_union.1 hb with hb | hb
  · exact (hu.ball_subset_nearCut hb (by omega)).trans subset_union_left
  · exact (hu.ball_subset_farCut hb (by omega)).trans subset_union_right

/-- A ball off the near and far strips of width `6 ℓ` is on one side of the cut. -/
theorem ball_dichotomy_of_notMem {a : V} (hn : a ∉ nearCut u (6 * ℓ))
    (hf : a ∉ farCut L u (6 * ℓ)) :
    d.G.ball a (d.range + ℓ) ⊆ posCut u ∨ Disjoint (d.G.ball a (d.range + ℓ)) (posCut u) := by
  have hR := hd.range_le
  exact hu.ball_dichotomy (fun h => hn (nearCut_mono u (by omega) h))
    (fun h => hf (farCut_mono L u (by omega) h))

include hv

/-- The corner currents of `v` live at the corner. -/
theorem cornerCurrent_mem :
    d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ)) ∈
      d.P (nearCut v (5 * ℓ) ∩ nearCut u (34 * ℓ)) := by
  have hR := hd.range_le
  refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hv fun a ha _ => ?_
  rw [mem_inter] at ha
  exact subset_inter (hv.ball_subset_nearCut ha.1 (by omega))
    (hu.ball_subset_nearCut ha.2 (by omega))

/-- The corner generator lives near the near boundary of `u`. -/
theorem cornerGenerator_mem : d.cornerGenerator W ℓ u v ∈ d.P (nearCut u (34 * ℓ)) :=
  sub_mem (d.regionCharge_mem (inter_subset_right.trans (nearCut_mono u (by omega))))
    (d.isCommutingNet.mono inter_subset_right (hd.cornerCurrent_mem hu hv))

/-- The far corner generator lives near the far boundary of `u`. -/
theorem farCornerGenerator_mem :
    d.farCornerGenerator W L ℓ u v ∈ d.P (farCut L u (34 * ℓ)) := by
  have hR := hd.range_le
  refine sub_mem (d.regionCharge_mem (inter_subset_right.trans (farCut_mono L u (by omega))))
    (d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hv fun a ha _ => ?_)
  exact hu.ball_subset_farCut (mem_inter.1 ha).2 (by omega)

/-- The corner unitary lives at the corner. -/
theorem fluxUnitary_cornerGenerator_mem :
    fluxUnitary (d.cornerGenerator W ℓ u v) ∈
      d.P (nearCut v (5 * ℓ) ∩ nearCut u (34 * ℓ)) := by
  have hm := hd.cornerCurrent_mem hu hv
  set T := posCut v ∩ nearCut v (16 * ℓ) ∩ nearCut u (32 * ℓ)
  set C := nearCut v (5 * ℓ) ∩ nearCut u (34 * ℓ)
  set K := d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ))
  have h : d.cornerGenerator W ℓ u v =
      (regionCharge hι ν (T ∩ C) - K) + regionCharge hι ν (T \ C) := by
    have hs : regionCharge hι ν (T ∩ C) + regionCharge hι ν (T \ C) = regionCharge hι ν T :=
      sum_inter_add_sum_sdiff T C _
    rw [cornerGenerator, generator, ← hs]
    abel
  rw [h, d.fluxUnitary_add_regionCharge]
  · exact fluxUnitary_mem d.isCommutingNet (sub_mem (d.regionCharge_mem inter_subset_right) hm)
  · exact (commute_regionCharge_regionCharge _ _).sub_left
      (d.commute_regionCharge hm (.inr disjoint_sdiff)).symm

/-- The corrected charge of `u` differs from the corner charge by what commutes with the corner
unitary. -/
theorem commute_fluxUnitary_cornerGenerator :
    Commute (fluxUnitary (d.cornerGenerator W ℓ u v))
      (d.correctedCharge W ℓ u - d.cornerCharge W ℓ u v) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have h : d.correctedCharge W ℓ u - d.cornerCharge W ℓ u v = -d.currentSum W (d.range + ℓ) u
      (univ \ (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ))) := by
    rw [correctedCharge, cornerCharge, generator, generator,
      ← d.currentSum_sdiff W (d.range + ℓ) u (subset_univ
        (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)))]
    abel
  rw [h]
  refine Commute.neg_right (d.commute_currentSum hd.integrable (Nat.le_add_right _ _) hu
    (hd.fluxUnitary_cornerGenerator_mem hu hv) fun a ha hb => ?_).symm
  rcases mem_union.1 hb with hb | hb
  · have hav : a ∉ nearCut v (7 * ℓ) := fun h => (Finset.mem_sdiff.1 ha).2 (mem_inter.2 ⟨hb, h⟩)
    exact (hv.disjoint_ball_nearCut hav (by omega)).mono_right inter_subset_left
  · exact (((disjoint_nearCut_farCut (by omega : 2 * (34 * ℓ) + 2 * (5 * ℓ) < L)).symm).mono
      (hu.ball_subset_farCut hb (by omega)) inter_subset_right)

/-- The corner unitary moves the corrected charge by the transported charge. -/
theorem conj_cornerGenerator :
    star (fluxUnitary (d.cornerGenerator W ℓ u v)) * d.correctedCharge W ℓ u *
      fluxUnitary (d.cornerGenerator W ℓ u v) =
        d.correctedCharge W ℓ u + d.transportedCharge W ℓ u v := by
  have h₁ := fluxUnitary_mem_unitary (d.isSelfAdjoint_cornerGenerator W ℓ u v)
  have h₂ := hd.commute_fluxUnitary_cornerGenerator hu hv
  rw [transportedCharge]
  generalize fluxUnitary (d.cornerGenerator W ℓ u v) = U at h₁ h₂ ⊢
  generalize d.correctedCharge W ℓ u = q at h₁ h₂ ⊢
  generalize d.cornerCharge W ℓ u v = c at h₁ h₂ ⊢
  exact conj_eq_add_of_commute_sub h₁ h₂

/-- The transported charge lives near the near boundary of `u`. -/
theorem transportedCharge_mem :
    d.transportedCharge W ℓ u v ∈ d.P (nearCut u (34 * ℓ)) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hU := fluxUnitary_mem d.isCommutingNet (hd.cornerGenerator_mem hu hv)
  set N := nearCut u (34 * ℓ)
  have hK : d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)) ∈
      d.P N :=
    d.isCommutingNet.mono (nearCut_mono u (by omega)) (hd.currentSum_mem_nearCut hu
      ((disjoint_nearCut_farCut (by omega)).mono_left inter_subset_left))
  have h : d.cornerCharge W ℓ u v = (regionCharge hι ν (posCut u ∩ N) -
      d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ))) +
        regionCharge hι ν (posCut u \ N) := by
    have hs : regionCharge hι ν (posCut u ∩ N) + regionCharge hι ν (posCut u \ N) =
        regionCharge hι ν (posCut u) :=
      sum_inter_add_sum_sdiff _ _ _
    rw [cornerCharge, generator, ← hs]
    abel
  rw [transportedCharge, h, conj_add_sub_of_commute
    (U := fluxUnitary (d.cornerGenerator W ℓ u v))
    (fluxUnitary_mem_unitary (d.isSelfAdjoint_cornerGenerator W ℓ u v))
    (d.commute_regionCharge hU (.inr disjoint_sdiff)).symm]
  have hq := sub_mem (d.regionCharge_mem (T := posCut u ∩ N) inter_subset_right) hK
  exact sub_mem (mul_mem (mul_mem (star_mem hU) hq) hU) hq

/-- The charge moved at the far corner lives near the far boundary of `u`. -/
theorem farTransportedCharge_mem :
    d.farTransportedCharge W L ℓ u v ∈ d.P (farCut L u (34 * ℓ)) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hU := fluxUnitary_mem d.isCommutingNet (hd.farCornerGenerator_mem hu hv)
  set F := farCut L u (34 * ℓ)
  set Z := univ \ nearCut u (3 * d.range)
  have hK : d.currentSum W (d.range + ℓ) u Z ∈ d.P F :=
    d.isCommutingNet.mono (farCut_mono L u (by omega)) (hd.currentSum_mem_farCut hu sdiff_disjoint)
  have hKn := hd.currentSum_mem_nearCut hu (Z := nearCut u (3 * d.range))
    (disjoint_nearCut_farCut (by omega))
  have h : d.correctedCharge W ℓ u =
      (regionCharge hι ν (posCut u ∩ F) - d.currentSum W (d.range + ℓ) u Z) +
        (regionCharge hι ν (posCut u \ F) -
          d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range))) := by
    have hs : regionCharge hι ν (posCut u ∩ F) + regionCharge hι ν (posCut u \ F) =
        regionCharge hι ν (posCut u) :=
      sum_inter_add_sum_sdiff _ _ _
    rw [correctedCharge, generator, ← hs,
      ← d.currentSum_sdiff W (d.range + ℓ) u (subset_univ (nearCut u (3 * d.range)))]
    abel
  rw [farTransportedCharge, h, conj_add_sub_of_commute
    (U := fluxUnitary (d.farCornerGenerator W L ℓ u v))
    (fluxUnitary_mem_unitary (d.isSelfAdjoint_farCornerGenerator W L ℓ u v))
    ((d.commute_regionCharge hU (.inr disjoint_sdiff)).symm.sub_right
      (d.isCommutingNet.commute (disjoint_nearCut_farCut (by omega)).symm _ hU _ hKn))]
  have hq := sub_mem (d.regionCharge_mem (T := posCut u ∩ F) inter_subset_right) hK
  exact sub_mem (mul_mem (mul_mem (star_mem hU) hq) hU) hq

/-- The commutator of a restricted generator of `v` with a charge of the positive side of `u` less
currents lives near the boundaries of `u`. -/
theorem commutator_generator_mem (T Z Z' : Finset V) :
    d.generator W (d.range + ℓ) v T Z * d.generator W (d.range + ℓ) u (posCut u) Z' -
        d.generator W (d.range + ℓ) u (posCut u) Z' * d.generator W (d.range + ℓ) v T Z ∈
      d.P (nearCut u (12 * ℓ) ∪ farCut L u (12 * ℓ)) := by
  classical
  have hR := hd.range_le
  have hKu := hd.currentSum_mem_union hu Z'
  set S := nearCut u (12 * ℓ) ∪ farCut L u (12 * ℓ)
  have h5 : nearCut u (5 * ℓ) ∪ farCut L u (5 * ℓ) ⊆ S :=
    union_subset_union (nearCut_mono u (by omega)) (farCut_mono L u (by omega))
  have h1 := d.isCommutingNet.mono h5 (d.commutator_regionCharge_mem (T := T) hKu)
  have h2 : regionCharge hι ν (posCut u) * d.currentSum W (d.range + ℓ) v Z -
      d.currentSum W (d.range + ℓ) v Z * regionCharge hι ν (posCut u) ∈ d.P S := by
    refine d.commutator_regionCharge_currentSum_mem hd.integrable (Nat.le_add_right _ _) hv
      fun a _ _ => ?_
    by_cases hn : a ∈ nearCut u (6 * ℓ)
    · exact .inr ((hu.ball_subset_nearCut hn (by omega)).trans subset_union_left)
    by_cases hf : a ∈ farCut L u (6 * ℓ)
    · exact .inr ((hu.ball_subset_farCut hf (by omega)).trans subset_union_right)
    exact .inl (hd.ball_dichotomy_of_notMem hu hn hf)
  have h3 : d.currentSum W (d.range + ℓ) v Z * d.currentSum W (d.range + ℓ) u Z' -
      d.currentSum W (d.range + ℓ) u Z' * d.currentSum W (d.range + ℓ) v Z ∈ d.P S := by
    refine d.commutator_currentSum_mem hd.integrable (Nat.le_add_right _ _) hv hKu h5
      fun a _ _ ha => ?_
    rw [disjoint_union_right, not_and_or] at ha
    rcases ha with ha | ha
    · exact (hu.ball_subset_nearCut (w := 7 * ℓ)
        (by_contra fun h => ha (hu.disjoint_ball_nearCut h (by omega))) (by omega)).trans
          subset_union_left
    · exact (hu.ball_subset_farCut (w := 7 * ℓ)
        (by_contra fun h => ha (hu.disjoint_ball_farCut h (by omega))) (by omega)).trans
          subset_union_right
  have hq := (commute_regionCharge_regionCharge (hι := hι) (ν := ν) T (posCut u)).eq
  convert add_mem (add_mem (neg_mem h1) h2) h3 using 1
  simp only [generator, sub_mul, mul_sub, hq]
  abel

/-- The middle part of the near generator of `v` commutes with the corrected charge of `u`. -/
theorem commute_middle (T Z : Finset V)
    (hT : Disjoint T (nearCut u (32 * ℓ) ∪ farCut L u (32 * ℓ)))
    (hZ : Disjoint Z (nearCut u (32 * ℓ) ∪ farCut L u (32 * ℓ))) :
    Commute (d.generator W (d.range + ℓ) v T Z) (d.correctedCharge W ℓ u) := by
  have hR := hd.range_le
  have hKu := hd.currentSum_mem_union hu univ
  rw [disjoint_union_right] at hT hZ
  rw [correctedCharge, generator, generator]
  refine (Commute.sub_right (commute_regionCharge_regionCharge _ _) ?_).sub_left
    (Commute.sub_right ?_ ?_)
  · exact d.commute_regionCharge hKu (.inr (disjoint_union_left.2
      ⟨(hT.1.mono_right (nearCut_mono u (by omega))).symm,
        (hT.2.mono_right (farCut_mono L u (by omega))).symm⟩))
  · refine (d.commute_regionCharge_currentSum hd.integrable (Nat.le_add_right _ _) hv
      fun a ha _ => hd.ball_dichotomy_of_notMem hu ?_ ?_).symm
    · exact fun h => disjoint_left.1 hZ.1 ha (nearCut_mono u (by omega) h)
    · exact fun h => disjoint_left.1 hZ.2 ha (farCut_mono L u (by omega) h)
  · refine d.commute_currentSum hd.integrable (Nat.le_add_right _ _) hv hKu fun a ha _ => ?_
    exact disjoint_union_right.2
      ⟨hu.disjoint_ball_nearCut (disjoint_left.1 hZ.1 ha) (by omega),
        hu.disjoint_ball_farCut (disjoint_left.1 hZ.2 ha) (by omega)⟩

/-- The two corners together move the corrected charge by both transported charges. -/
theorem conj_corners :
    star (fluxUnitary (d.cornerGenerator W ℓ u v + d.farCornerGenerator W L ℓ u v)) *
        d.correctedCharge W ℓ u *
        fluxUnitary (d.cornerGenerator W ℓ u v + d.farCornerGenerator W L ℓ u v) =
      d.correctedCharge W ℓ u + d.transportedCharge W ℓ u v +
        d.farTransportedCharge W L ℓ u v := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hdis : Disjoint (nearCut u (34 * ℓ)) (farCut L u (34 * ℓ)) :=
    disjoint_nearCut_farCut (by omega)
  have hGm := hd.cornerGenerator_mem hu hv
  have hFm := fluxUnitary_mem d.isCommutingNet (hd.farCornerGenerator_mem hu hv)
  have hTF := d.isCommutingNet.commute hdis.symm _ hFm _ (hd.transportedCharge_mem hu hv)
  have hGF := d.isCommutingNet.commute hdis _ hGm _ (hd.farCornerGenerator_mem hu hv)
  have h₁ := fluxUnitary_mem_unitary (d.isSelfAdjoint_farCornerGenerator W L ℓ u v)
  have h₂ := hd.conj_cornerGenerator hu hv
  rw [fluxUnitary_add hGF, farTransportedCharge]
  generalize fluxUnitary (d.cornerGenerator W ℓ u v) = U at h₂ ⊢
  generalize fluxUnitary (d.farCornerGenerator W L ℓ u v) = U' at h₁ hTF ⊢
  generalize d.correctedCharge W ℓ u = q at h₂ ⊢
  generalize d.transportedCharge W ℓ u v = t at h₂ hTF ⊢
  exact conj_mul_eq_add h₁ h₂ hTF

/-- **The near generator of `v` moves the corrected charge of `u` as its two corners do.** -/
theorem norm_conj_nearGenerator_sub_le :
    ‖star (fluxUnitary (d.nearGenerator W ℓ v)) * d.correctedCharge W ℓ u *
        fluxUnitary (d.nearGenerator W ℓ v) -
      (d.correctedCharge W ℓ u + d.transportedCharge W ℓ u v +
        d.farTransportedCharge W L ℓ u v)‖ ≤ 64 * B ^ 2 * η := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hB : 0 ≤ B := zero_le_one.trans hd.one_le
  set Q := d.correctedCharge W ℓ u
  set r := d.range + ℓ
  set T₀ := posCut v ∩ nearCut v (16 * ℓ)
  set Z₀ := nearCut v (3 * d.range)
  set N := nearCut u (32 * ℓ) ∪ farCut L u (32 * ℓ)
  set G := d.cornerGenerator W ℓ u v
  set F := d.farCornerGenerator W L ℓ u v
  set Y := d.generator W r v (T₀ ∩ N) (Z₀ ∩ N)
  have hdis : Disjoint (nearCut u (32 * ℓ)) (farCut L u (32 * ℓ)) :=
    disjoint_nearCut_farCut (by omega)
  have hY : Y = G + F := by
    simp only [Y, G, F, cornerGenerator, farCornerGenerator, N, inter_union_distrib_left]
    exact d.generator_union W r v (hdis.mono inter_subset_right inter_subset_right)
      (hdis.mono inter_subset_right inter_subset_right)
  have hX : d.nearGenerator W ℓ v = Y + d.generator W r v (T₀ \ N) (Z₀ \ N) := by
    have h := d.generator_sdiff W r v (inter_subset_left : T₀ ∩ N ⊆ T₀)
      (inter_subset_left : Z₀ ∩ N ⊆ Z₀)
    rw [sdiff_inter_self_left, sdiff_inter_self_left] at h
    exact h.symm
  have hcomm : d.nearGenerator W ℓ v * Q - Q * d.nearGenerator W ℓ v = Y * Q - Q * Y := by
    rw [hX, add_mul, mul_add,
      (hd.commute_middle hu hv (T₀ \ N) (Z₀ \ N) sdiff_disjoint sdiff_disjoint).eq]
    abel
  have hYsa : IsSelfAdjoint Y := d.isSelfAdjoint_generator W r v _ _
  have hXsa : IsSelfAdjoint (d.nearGenerator W ℓ v) := d.isSelfAdjoint_generator W r v _ _
  have hC := hd.commutator_generator_mem hu hv (T₀ ∩ N) (Z₀ ∩ N) univ
  have hnorm : ‖Complex.I • (Y * Q - Q * Y)‖ ≤ 8 * B ^ 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have hy : ‖Y‖ ≤ 2 * B := hd.norm_generator_le v _ _
    have hq : ‖Q‖ ≤ 2 * B := hd.norm_generator_le u _ _
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le Y Q, norm_mul_le Q Y, norm_nonneg Y, norm_nonneg Q]
  have hπ : |-(2 * Real.pi)| ≤ 8 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith [Real.pi_le_four]
  have key : ‖heisenberg (d.nearGenerator W ℓ v) (-(2 * Real.pi)) Q -
      heisenberg Y (-(2 * Real.pi)) Q‖ ≤ |-(2 * Real.pi)| * (η * (8 * B ^ 2)) := by
    refine norm_heisenberg_sub_le_of_commutator_eq hXsa hYsa hcomm fun s hs => ?_
    refine (hd.evolution_restrict v T₀ (T₀ ∩ N) Z₀ (Z₀ ∩ N) inter_subset_left inter_subset_left
      _ _ (SMulMemClass.smul_mem _ hC) (fun x hx y hy => ?_) s ?_).trans
      (mul_le_mul_of_nonneg_left hnorm hd.eta_nonneg)
    · have hyN : y ∉ N := by
        intro h
        simp only [mem_union, Finset.mem_sdiff, mem_inter, not_and] at hy
        rcases hy with hy | hy <;> exact hy.2 hy.1 h
      simp only [N, mem_union, not_or] at hyN
      rcases mem_union.1 hx with hx | hx
      · exact le_trans (by omega) (hu.le_dist_of_mem_nearCut hx hyN.1)
      · exact le_trans (by omega) (hu.le_dist_of_mem_farCut hx hyN.2)
    · rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hs
      exact hs
  have hsum : star (fluxUnitary Y) * Q * fluxUnitary Y =
      Q + d.transportedCharge W ℓ u v + d.farTransportedCharge W L ℓ u v := by
    rw [hY]
    exact hd.conj_corners hu hv
  rw [← hsum, star_fluxUnitary_mul_mul hXsa, star_fluxUnitary_mul_mul hYsa]
  refine key.trans ((mul_le_mul_of_nonneg_right hπ
    (mul_nonneg hd.eta_nonneg (by positivity))).trans (le_of_eq ?_))
  ring

end IsHallEstimate

end SharedLemmas.ChargedTerms

