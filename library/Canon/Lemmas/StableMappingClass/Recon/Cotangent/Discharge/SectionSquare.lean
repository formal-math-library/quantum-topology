/-
The squares of sections and gluing maps.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage

/-!
# The squares of sections and gluing

On Deligne–Mumford data sections are injective, and the square of a section at a point of a glued
curve, the gluing, the section of the piece and the gluing with the new point on the piece is a
fibre product of sets.

## Main results

* `sectionMap_injective`.
* `exists_of_glueSepLeft_eq_sectionMap`, `exists_of_glueSepRight_eq_sectionMap`,
  `exists_of_glueNonsepNew_eq_sectionMap`.
-/

open Function Set ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' g₁ g₂ m n₁ n₂ : ℕ}

/-- **Sections are injective.** -/
theorem sectionMap_injective (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (pt : M.space 0 3) : Injective (sectionMap M (g := g) i pt) :=
  have := subsingleton_space_zero_three hM
  LeftInverse.injective (g := M.forget h) fun x =>
    DFunLike.congr_fun (forget_comp_sectionMap hM h i pt) x

/-- **Left square.** -/
theorem exists_of_glueSepLeft_eq_sectionMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (i : Fin n₁) (pt : M.space 0 3)
    {p : M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1)} {z : M.space g (m + 1)}
    (hp : glueSepLeft M h h' p = sectionMap M (Fin.cast h' (Fin.castAdd n₂ i)) pt z) :
    ∃ x, p.1 = sectionMap M i.castSucc pt x ∧ z = M.glueSep h h' (x, p.2) := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  have h₂ := stable_of_nonempty_space hM g₂ (n₂ + 1) ⟨p.2⟩
  obtain ⟨w, hw⟩ : e g₁ (n₁ + 2) p.1 ∈ range (moduliSection g₁ i.castSucc (e 0 3 pt)) := by
    refine mem_range_moduliSection_of_glueSepMap_left h h' (by omega) h₁ i _ _ (e g₂ (n₂ + 1) p.2)
      ⟨e g (m + 1) z, ?_⟩
    rw [← hsec, ← hp]
    show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
      (n := m + 2) h (by omega) (M.relabel _ p.1, p.2))) = _
    rw [hr, hs, hr]
  obtain ⟨x, rfl⟩ := (e g₁ (n₁ + 1)).surjective w
  rw [← hsec] at hw
  refine ⟨x, ((e g₁ (n₁ + 2)).injective hw).symm,
    sectionMap_injective hM (by omega) _ pt (hp.symm.trans ?_)⟩
  refine Eq.trans ?_
    (DFunLike.congr_fun (sectionMap_comp_glueSep_left hM h h' i pt) (x, p.2)).symm
  exact congrArg (glueSepLeft M h h') (Prod.ext ((e g₁ (n₁ + 2)).injective hw).symm rfl)

/-- **Right square.** -/
theorem exists_of_glueSepRight_eq_sectionMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₂) (pt : M.space 0 3)
    {p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2)} {z : M.space g (m + 1)}
    (hp : glueSepRight M h h' p = sectionMap M (Fin.cast h' (Fin.natAdd n₁ i)) pt z) :
    ∃ y, p.2 = sectionMap M i.castSucc pt y ∧ z = M.glueSep h h' (p.1, y) := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  have h₁ := stable_of_nonempty_space hM g₁ (n₁ + 1) ⟨p.1⟩
  obtain ⟨w, hw⟩ : e g₂ (n₂ + 2) p.2 ∈ range (moduliSection g₂ i.castSucc (e 0 3 pt)) := by
    refine mem_range_moduliSection_of_glueSepMap_right h h' (by omega) h₂ i _ (e g₁ (n₁ + 1) p.1) _
      ⟨e g (m + 1) z, ?_⟩
    rw [← hsec, ← hp]
    show e g (m + 2) (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1)
      (n := m + 2) h (by omega) (p.1, M.relabel _ p.2)) = _
    rw [hs, hr]
  obtain ⟨y, rfl⟩ := (e g₂ (n₂ + 1)).surjective w
  rw [← hsec] at hw
  refine ⟨y, ((e g₂ (n₂ + 2)).injective hw).symm,
    sectionMap_injective hM (by omega) _ pt (hp.symm.trans ?_)⟩
  refine Eq.trans ?_
    (DFunLike.congr_fun (sectionMap_comp_glueSep_right hM h h' i pt) (p.1, y)).symm
  exact congrArg (glueSepRight M h h') (Prod.ext rfl ((e g₂ (n₂ + 2)).injective hw).symm)

/-- **Non-separating square.** -/
theorem exists_of_glueNonsepNew_eq_sectionMap (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (i : Fin (m + 1)) (pt : M.space 0 3) {p : M.space g' (m + 2 + 2)} {z : M.space g (m + 1)}
    (hp : glueNonsepNew M (n := m + 1) h p = sectionMap M i pt z) :
    ∃ x, p = sectionMap M (m := m + 2) i.castSucc.castSucc pt x ∧ z = M.glueNonsep h x := by
  obtain ⟨e, hr, -, hn, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  have h₁ := stable_of_nonempty_space hM g' (m + 2 + 2) ⟨p⟩
  obtain ⟨w, hw⟩ : e g' (m + 2 + 2) p ∈
      range (moduliSection g' (m := m + 2) i.castSucc.castSucc (e 0 3 pt)) := by
    refine mem_range_moduliSection_of_glueNonsepMap h i (by omega) _ _ ⟨e g (m + 1) z, ?_⟩
    rw [← hsec, ← hp]
    show e g (m + 2) (M.glueNonsep (g' := g') (n := m + 2) h (M.relabel _ p)) = _
    rw [hn, hr]
  obtain ⟨x, rfl⟩ := (e g' (m + 2 + 1)).surjective w
  rw [← hsec] at hw
  refine ⟨x, ((e g' (m + 2 + 2)).injective hw).symm,
    sectionMap_injective hM (by omega) _ pt (hp.symm.trans ?_)⟩
  refine Eq.trans ?_ (DFunLike.congr_fun (sectionMap_comp_glueNonsep hM h i pt) x).symm
  exact congrArg (glueNonsepNew M (n := m + 1) h) ((e g' (m + 2 + 2)).injective hw).symm

end StableMappingClass.Recon
