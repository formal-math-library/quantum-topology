/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.QuotientModule
import Canon.Lemmas.Skein.RelKauffman.BadCrossings
import Canon.Lemmas.Skein.RelKauffman.Base
import Canon.Lemmas.Skein.RelKauffman.NormalForm
import Canon.Lemmas.Skein.RelKauffman.Outer
import Canon.Lemmas.Skein.RelKauffman.Step
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Relative spanning for the standard framed points

The quotient of the relative Kauffman skein module of the cylinder with `2n` standard framed
points by the relations removing a trivial component is spanned by the classes of `(2n - 1)!!`
links of rectangles, one for each matching of the framed points.

Every relative link has the isotopy class of the cut of a gated family of bands whose cores
project regularly.  By induction on the number of crossings of the projection and on the number
of crossings which disagree with a layering of the family, the Kauffman relation at a crossing
which disagrees expresses the class of the cut by those of a family with one such crossing less
and of two families with fewer crossings; a family whose crossings all agree with a layering is
a multiple of a standard link of rectangles.

## Main results

* `Skein.RelKauffmanCylinder.qmk_mem_span_of_isGated`: the induction.
* `Skein.RelKauffmanCylinder.exists_span_std`: relative spanning for the standard framed
  points.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

section Induction

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- Relative links with the same isotopy class have the same class in the quotient module. -/
theorem qmk_eq_of_class_eq (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} {ξ : Fin k → ℝ → E3}
    {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L') :
    qmk o ξ a x L = qmk o ξ a x L' :=
  congrArg (fun c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ =>
    (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ
      ((Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).mkQ
        (Finsupp.single c (1 : R)))) h

/-- **The induction** on the number of crossings of the regular projection and the number of
crossings that disagree with a layering: the class of the cut of every gated family in regular
position lies in the span of the standard tangles. -/
theorem qmk_mem_span_of_isGated (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {T : Matching n → Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w)}
    (hT : ∀ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ)
      (hg : IsGated σ Ψ iW tW cW eW) (D : PlaneDiagram k)
      (_ : D.IsProjectionOf (coreLink Ψ hg.band)) (H : Fin k → ℝ → ℝ)
      (_ : IsLayering iW tW cW H)
      (_ : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))),
      ∃ (m : Matching n) (r : R),
        qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
            ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
          r • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m)) :
    ∀ (N d k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ)
      (hg : IsGated σ Ψ iW tW cW eW) (D : PlaneDiagram k),
      D.IsProjectionOf (coreLink Ψ hg.band) → D.crossingNumber = N →
      ∀ H : Fin k → ℝ → ℝ, IsLayering iW tW cW H → (∀ i s, H i (s + 1) = H i s) →
      (∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        H i (s / (2 * Real.pi)) ≠ H j (t / (2 * Real.pi))) →
      (∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (∀ l, iW l ≠ i) → (∀ l, iW l ≠ j) →
        (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))) →
      (badCrossings D H).ncard ≤ d →
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ ∈
        Submodule.span R (range fun m =>
          qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m)) := by
  set S := Submodule.span R (range fun m =>
    qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m)) with hS
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    -- the base: no bad crossing
    have base : ∀ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ)
        (hg : IsGated σ Ψ iW tW cW eW) (D : PlaneDiagram k),
        D.IsProjectionOf (coreLink Ψ hg.band) → ∀ H : Fin k → ℝ → ℝ, IsLayering iW tW cW H →
        badCrossings D H = ∅ →
        qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ ∈ S := by
      intro k Ψ iW tW cW eW hg D hD H hH hB
      obtain ⟨m, r, hr⟩ := hT k Ψ iW tW cW eW hg D hD H hH
        fun i j s t hst hne => isOver_iff_of_badCrossings_eq_empty hB hst hne
      rw [hr]
      exact S.smul_mem r (Submodule.subset_span ⟨m, rfl⟩)
    intro d
    induction d with
    | zero =>
      intro k Ψ iW tW cW eW hg D hD _ H hH _ _ _ hd
      refine base k Ψ iW tW cW eW hg D hD H hH ?_
      have hfin : (badCrossings D H).Finite := D.finite_crossings.subset (badCrossings_subset D H)
      exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hd)
    | succ d ih =>
      intro k Ψ iW tW cW eW hg D hD hN H hH hper hsep hcl hd
      by_cases hB : badCrossings D H = ∅
      · exact base k Ψ iW tW cW eW hg D hD H hH hB
      obtain ⟨p, i₁, i₂, s₁, s₂, h1, h2, hne, hov, hbad⟩ := Set.nonempty_iff_ne_empty.2 hB
      have hx : D i₁ s₁ = D i₂ s₂ := h1.trans h2.symm
      obtain ⟨Ψp, Ψm, hp, hm, D', k0, Ψ0, iW0, tW0, cW0, eW0, h0, D0, ki, Ψi, iWi, tWi, cWi, eWi,
        hi, Di, hiso, hquad, hc', hov', hD', hD0, hlt0, hDi, hlti⟩ :=
        exists_crossing_step hθ hσ hg hD hx hne hov
      -- the two smoothings have fewer crossings
      have hQ0 : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψ0 ∩ cyl, h0.isRelLink hσ⟩ ∈ S := by
        obtain ⟨H0, hH0, hper0, hprop0⟩ := exists_isLayering hθ hσ h0 hD0
        exact IH D0.crossingNumber (hN ▸ hlt0) (badCrossings D0 H0).ncard k0 Ψ0 iW0 tW0 cW0 eW0
          h0 D0 hD0 rfl H0 hH0 hper0 (fun i j s t hst hns => (hprop0 i j s t hst hns).1)
          (fun i j s t hst hns => (hprop0 i j s t hst hns).2) le_rfl
      have hQi : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψi ∩ cyl, hi.isRelLink hσ⟩ ∈ S := by
        obtain ⟨Hi, hHi, hperi, hpropi⟩ := exists_isLayering hθ hσ hi hDi
        exact IH Di.crossingNumber (hN ▸ hlti) (badCrossings Di Hi).ncard ki Ψi iWi tWi cWi eWi
          hi Di hDi rfl Hi hHi hperi (fun i j s t hst hns => (hpropi i j s t hst hns).1)
          (fun i j s t hst hns => (hpropi i j s t hst hns).2) le_rfl
      -- the changed crossing has one bad crossing less
      obtain ⟨hsub, hcl'⟩ := badCrossings_crossingChange hper hsep hx hne hov hbad hc' hov'
      have hfin : (badCrossings D H).Finite := D.finite_crossings.subset (badCrossings_subset D H)
      have hmem : D i₁ s₁ ∈ badCrossings D H := ⟨i₁, i₂, s₁, s₂, rfl, hx.symm, hne, hov, hbad⟩
      have hcard : (badCrossings D' H).ncard ≤ d := by
        have h3 := Set.ncard_le_ncard hsub (hfin.subset Set.sdiff_subset)
        have h4 := Set.ncard_sdiff_singleton_add_one hmem hfin
        omega
      have hcr : D'.crossingNumber = N := by
        rw [← hN]
        show D'.crossings.ncard = D.crossings.ncard
        congr 1
        ext q
        simp only [PlaneDiagram.crossings, Set.mem_ofPred_eq, hc']
      have hQm : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψm ∩ cyl, hm.isRelLink hσ⟩ ∈ S :=
        ih k Ψm iW tW cW eW hm D' hD' hcr H hH hper
          (fun i j s t hst hns => hsep i j s t (by rwa [hc', hc'] at hst) hns)
          (fun i j s t hst hns hi hj => hcl' (fun i => ∀ l, iW l ≠ i)
            (fun i j s t hst hns hi hj => hcl i j s t hst hns hi hj) i j s t hst hns hi hj) hcard
      -- the Kauffman relation
      have hrel := qmk_quadruple (Manifold.Orientation.euclidean 3) a x
        (Lp := ⟨bandSet Ψp ∩ cyl, hp.isRelLink hσ⟩)
        (Lm := ⟨bandSet Ψm ∩ cyl, hm.isRelLink hσ⟩)
        (L0 := ⟨bandSet Ψ0 ∩ cyl, h0.isRelLink hσ⟩)
        (Li := ⟨bandSet Ψi ∩ cyl, hi.isRelLink hσ⟩) hquad
      have hval : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
            ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
          (x : R) • (qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
              ⟨bandSet Ψ0 ∩ cyl, h0.isRelLink hσ⟩ +
            qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
              ⟨bandSet Ψi ∩ cyl, hi.isRelLink hσ⟩) -
          qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
            ⟨bandSet Ψm ∩ cyl, hm.isRelLink hσ⟩ := by
        rw [qmk_eq_of_class_eq a x (Manifold.Orientation.euclidean 3)
          (L := ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩)
          (L' := ⟨bandSet Ψp ∩ cyl, hp.isRelLink hσ⟩) hiso, ← hrel, add_sub_cancel_right]
      rw [hval]
      exact S.sub_mem (S.smul_mem _ (S.add_mem hQ0 hQi)) hQm

/-- **Relative spanning for the standard framed points.**  There is one relative link `T m` for
each matching `m` of the `2n` standard framed points of the cylinder, made of `n` rectangles
joined as the matching says, such that the classes of these links span the quotient of the
relative Kauffman skein module by the relations removing a trivial component. -/
theorem exists_span_std {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w) :
    ∃ T : Matching n → Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w),
      (∀ m, IsMatched (stdPts θ w) m.1 (T m).1) ∧
      Submodule.span R (range fun m =>
        qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m)) = ⊤ := by
  obtain ⟨σ, hσ⟩ := exists_isOuterStrips hθ
  obtain ⟨T, hT, hbase⟩ := exists_standard_tangles hθ hσ a x
  refine ⟨T, hT, ?_⟩
  have hall : ∀ L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w),
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x L ∈ Submodule.span R
        (range fun m => qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m)) := by
    intro L
    obtain ⟨k, Ψ, iW, tW, cW, eW, hg, D, hD, hiso⟩ := exists_isGated_regular hθ hσ L
    obtain ⟨H, hH, hper, hprop⟩ := exists_isLayering hθ hσ hg hD
    rw [qmk_eq_of_class_eq a x (Manifold.Orientation.euclidean 3) (L := L)
      (L' := ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩) hiso]
    exact qmk_mem_span_of_isGated a x hθ hσ hbase D.crossingNumber (badCrossings D H).ncard k Ψ iW
      tW cW eW hg D hD rfl H hH hper (fun i j s t hst hns => (hprop i j s t hst hns).1)
      (fun i j s t hst hns => (hprop i j s t hst hns).2) le_rfl
  rw [eq_top_iff, ← span_range_qmk (Manifold.Orientation.euclidean 3) a x (stdPts θ w)]
  exact Submodule.span_le.2 (by rintro _ ⟨L, rfl⟩; exact hall L)

end Induction

end RelKauffmanCylinder

end Skein
