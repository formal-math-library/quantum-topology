/-
Transversal points of the squares of sections and gluing maps.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointGeneral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionAutomorphisms
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPresentations
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Section

/-!
# Transversal points of a section and a gluing map

A section adds a node, and keeps the group of automorphisms, hence the weight.  So where a gluing
map meets a section in the gluings of the section of a piece, a general point over a curve with
two nodes is transversal: the orders of the four groups are equal in pairs.

## Main results

* `IsGluingHomeomorph.moduliNodes_sectionMap`: a section adds a node.
* `weight_sectionMap`: sections keep the weights.
* `exists_transversalPoint_sectionSquare`: the transversal point.
-/

open Function Set Filter Topology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g n m : ℕ}

/-- A section adds a node. -/
theorem IsGluingHomeomorph.moduliNodes_sectionMap (he : IsGluingHomeomorph M e)
    (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)) :
    moduliNodes (e g (m + 2) (sectionMap M i pt x)) = moduliNodes (e g (m + 1) x) + 1 := by
  obtain ⟨S, hS⟩ := exists_mk_eq (e 0 3 pt)
  show moduliNodes (e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2)
    (Nat.add_zero g) rfl (M.relabel _ x, pt)))) = _
  rw [he.moduliNodes_relabel, he.moduliNodes_glueSep, he.moduliNodes_relabel, ← hS, moduliNodes_mk,
    (smooth_of_zero_three S).1, Nat.add_zero]

variable [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]

/-- **Sections keep the weights.** -/
theorem weight_sectionMap (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e)
    (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)) :
    A.weight g (m + 2) (sectionMap M i pt x) = A.weight g (m + 1) x := by
  obtain ⟨D, hD⟩ := exists_mk_eq (e g (m + 2) (sectionMap M i pt x))
  obtain ⟨G, hG⟩ := exists_mk_eq (e g (m + 1) x)
  rw [weight_eq_natCard_automorphisms (by omega) (e g (m + 2)) (A.isChartOf g (m + 2) (by omega))
      hD.symm,
    weight_eq_natCard_automorphisms hs (e g (m + 1)) (A.isChartOf g (m + 1) hs) hG.symm]
  exact natCard_automorphisms_moduliSection
    (hD.trans ((apply_sectionMap_eq_moduliSection (relabel_eq_relabelMap he.relabel)
      (glueSep_eq_glueSepMap he.glueSep) i pt x).trans (by rw [hG])))

/-- **A transversal point of a section and a gluing map**, over a general curve with two nodes. -/
theorem exists_transversalPoint_sectionSquare (he : IsGluingHomeomorph M e)
    (A : FamilyAtlases M e) (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    {X Z : Type 1} [TopologicalSpace X] [TopologicalSpace Z] {dX k : ℕ}
    (hdX : dX + 1 = 3 * g + (m + 2) - 3) (hk : k + 2 = 3 * g + (m + 2) - 3)
    {wX : X → ℕ} {chartX : X → OrbifoldChart dX X} {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart k Z}
    {f : C(X, M.space g (m + 2))} {η : C(Z, M.space g (m + 1))} {q : C(Z, X)}
    (hsq : (sectionMap M i pt).comp η = f.comp q)
    (hcov : ∀ x p, f x = sectionMap M i pt p → ∃ z, η z = p) (hq : Injective q)
    (F : GluingPresentation (e g (m + 2)) wX chartX f) (hF : F.joins.ncard = 1)
    (Q : GluingPresentation (e g (m + 2)) wZ chartZ ((sectionMap M i pt).comp η))
    (hQ : Q.joins.ncard = 2) (hw : ∀ z, wX (q z) = wZ z)
    (hone : ∀ z, 1 ≤ moduliNodes (e g (m + 1) (η z)))
    (hsmooth : ∃ z, moduliNodes (e g (m + 1) (η z)) = 1) :
    ∃ z, Nonempty (TransversalPoint (A.weight g (m + 1)) (A.chart g (m + 1))
      (A.weight g (m + 2)) (A.chart g (m + 2)) wX chartX wZ chartZ
        (sectionMap M i pt) f η q z) := by
  have hnodes : ∀ z, moduliNodes (e g (m + 2) (sectionMap M i pt (η z))) =
      moduliNodes (e g (m + 1) (η z)) + 1 := fun z => he.moduliNodes_sectionMap i pt (η z)
  let r : C(Z, M.space g (m + 2)) := (sectionMap M i pt).comp η
  obtain ⟨z, hz, hconst⟩ := exists_mem_eventually_weight_eq (A.isAtlas g (m + 2)) r
    (U := {z | moduliNodes (e g (m + 2) (r z)) < 3})
    (by
      rw [show {z | moduliNodes (e g (m + 2) (r z)) < 3} =
        (fun z => e g (m + 2) (r z)) ⁻¹' {x | 3 ≤ moduliNodes x}ᶜ from
          Set.ext fun z => by simp]
      exact ((isClosed_le_moduliNodes (by omega) 3).isOpen_compl).preimage
        ((e g (m + 2)).continuous.comp r.continuous))
    (hsmooth.imp fun z hz => show moduliNodes (e g (m + 2) (r z)) < 3 by
      rw [show r z = sectionMap M i pt (η z) from rfl, hnodes, hz]; omega)
  change moduliNodes (e g (m + 2) (sectionMap M i pt (η z))) < 3 at hz
  obtain ⟨G, hG⟩ := exists_gluingPresentation_section (e g (m + 2)) (e g (m + 1)) i
    (sectionMap M i pt) (apply_sectionMap_eq_moduliSection (relabel_eq_relabelMap he.relabel)
      (glueSep_eq_glueSepMap he.glueSep) i pt) (A.isChartOf g (m + 1) hs)
  refine ⟨z, exists_transversalPoint_of_gluingPresentations (by omega)
    (dX := 3 * g + (m + 1) - 3) (by omega) hdX hk (A.isChartOf g (m + 2) (by omega)) G F Q hG hF
    hQ (fun z' => (DFunLike.congr_fun hsq z').symm) ?_ hconst
    (Eventually.of_forall fun w hfw => ?_) (fun z' _ h => hq h) ?_⟩
  · have h1 := hone z
    rw [hnodes] at hz ⊢
    omega
  · obtain ⟨z', hz'⟩ := hcov w.2 w.1 hfw.symm
    have h1 := hone z'
    rw [← hz', hnodes]
    omega
  · rw [weight_sectionMap he A hs i pt (η z), hw]

end StableMappingClass.Recon
