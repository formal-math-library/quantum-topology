/-
Supported classes of sections and their charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Classes
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.TestCycles
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSquare

/-!
# Classes of sections

The class of a section is that of a cocycle vanishing off its image, which in charts lies in
hyperplanes as the values of a section have nodes.

## Main results

* `exists_supported_sectionClass`, `exists_charts_inHyperplanes_sectionMap`, `small_space`.
-/

open AlgebraicTopology Function Set Metric Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

variable {M} {g m : ℕ}

/-- **The class of a section is supported on its image.** -/
theorem exists_supported_sectionClass (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    ∃ T : singularCocyclesB ℂ (M.space g (m + 2)) ℂ 2,
      D = ComplexCohomology.of 2 (Submodule.Quotient.mk T) ∧
        IsRelCocycleOn (range (sectionMap M i pt)) univ T.1 := by
  classical
  have hd : 3 * g + (m + 2) - 3 ≠ 0 := by omega
  obtain ⟨hT2, hC, weight, chart, h, hint⟩ := exists_isOrbifoldAtlas_space hM (g := g) (n := m + 2)
    (by omega) hd
  have := compactSpace_space hM g (m + 1)
  have htop := (integralFacts_of_isDeligneMumford hM).integral_of g (m + 1) hs
  have hz : ∀ k ≠ 2, D k = 0 := fun k hk => h.isPushforward_apply_eq_zero hd
    (n := 2 * (3 * g + (m + 1) - 3)) (fun j hj a => htop j a hj) (k := 0)
    (a := Submodule.Quotient.mk (constantCocycle ℂ (M.space g (m + 1)) (1 : ℂ))) (hint ▸ hD)
    (by omega)
  have hD2 : D = ComplexCohomology.of 2 (D 2) := by
    refine DFinsupp.ext fun k => ?_
    rw [ComplexCohomology.of, DirectSum.lof_eq_of]
    by_cases hk : k = 2
    · subst hk
      exact (DirectSum.of_eq_same _ _).symm
    · exact (hz k hk).trans (DirectSum.of_eq_of_ne _ _ _ hk).symm
  obtain ⟨T, hT, hTrel⟩ := h.exists_isRelCocycleOn_of_isPushforward hd (by omega)
    (hD2 ▸ hint ▸ hD)
  exact ⟨T, by rw [hT]; exact hD2, hTrel⟩

/-- The values of a section are curves with nodes. -/
theorem nodes_ne_zero_of_mk_eq_moduliSection {i : Fin (m + 1)} {q : StableNodalCurve.Moduli 0 3}
    {x : StableNodalCurve.Moduli g (m + 1)} {C : StableNodalCurve g (m + 2)}
    (hC : .mk C = moduliSection g i q x) : C.nodes ≠ 0 := fun h0 => by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨S, rfl⟩ := exists_mk_eq q
  obtain ⟨D, hD, hP⟩ := exists_presented_moduliSection (isPresented_self A) (isPresented_self S) i
  obtain ⟨e, he, -⟩ := hP.of_mk_eq (hD.symm.trans hC.symm)
  rw [nodePairs_eq_empty h0, image_eq_empty] at he
  exact he.subset (Or.inr rfl)

/-- **In a chart at a point the image of a section lies in hyperplanes.** -/
theorem exists_chart_inHyperplanes_sectionMap (hM : M.IsDeligneMumford)
    (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 2)) :
    ∃ c : OrbifoldChart (3 * g + (m + 2) - 3) (M.space g (m + 2)),
      c.toFun 0 = x ∧ c.InHyperplanes (range (sectionMap M i pt)) := by
  obtain ⟨e, -, -, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  obtain ⟨C, hC⟩ := exists_mk_eq (e g (m + 2) x)
  obtain ⟨c, hc0, -, -, -, E, L, hcE, hL, hnodal⟩ :=
    exists_orbifoldChart (by omega : 2 < 2 * g + (m + 2)) C
  refine ⟨c.mapHomeomorph (e g (m + 2)).symm, ?_,
    L.card, fun k => (L.equivFin.symm k : _), E, hcE, fun k => hL _ (L.equivFin.symm k).2,
    fun v hv hvS => ?_⟩
  · show (e g (m + 2)).symm (c.toFun 0) = x
    rw [hc0, hC, Homeomorph.symm_apply_apply]
  · by_contra hno
    push Not at hno
    obtain ⟨z, hz⟩ := hvS
    obtain ⟨C', hC'⟩ := exists_mk_eq (c.toFun v)
    refine nodes_ne_zero_of_mk_eq_moduliSection (i := i) (q := e 0 3 pt)
      (x := e g (m + 1) z) (C := C') ?_ (hnodal v hv (fun l hl => ?_) C' hC')
    · rw [hC', ← hsec, hz]
      exact ((e g (m + 2)).apply_symm_apply _).symm
    · simpa using hno (L.equivFin ⟨l, hl⟩)

/-- **In charts the image of a section lies in hyperplanes.** -/
theorem exists_charts_inHyperplanes_sectionMap (hM : M.IsDeligneMumford)
    (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) :
    ∃ c : M.space g (m + 2) → OrbifoldChart (3 * g + (m + 2) - 3) (M.space g (m + 2)),
      ∀ x, x ∈ (c x).target ∧ (c x).InHyperplanes (range (sectionMap M i pt)) := by
  choose c hc using exists_chart_inHyperplanes_sectionMap hM hs i pt
  exact ⟨c, fun x => ⟨⟨0, (c x).zero_mem, (hc x).1⟩, (hc x).2⟩⟩

/-- The spaces of Deligne–Mumford data are small. -/
theorem small_space (hM : M.IsDeligneMumford) (g n : ℕ) : Small.{0} (M.space g n) := by
  obtain ⟨e, -⟩ := exists_moduliHomeomorph hM
  obtain ⟨w, ch, hat, -⟩ := exists_isOrbifoldAtlas_moduli
    (fun g n h C => (exists_orbifoldChart h C).imp fun _ hc =>
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g n
  have := t2Space g n
  have := compactSpace_moduli g n
  have := hat.small
  exact small_map (e g n).toEquiv

end StableMappingClass.Recon
