/-
Gluing and cotangent classes from the base change of sections.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# Cotangent classes and gluing

A section at a point of a glued curve is the section on the piece followed by gluing with the new
point on that piece.  So the cotangent class there pulls back to that of the piece once the class
of a section pulls back along the latter gluing to the class of the section of the piece.

## Main definitions

* `StableMappingClass.Recon.SectionBaseChange M`: the pull-backs of the classes of sections.

## Main results

* `apply_sectionMap_eq_moduliSection`: sections are `moduliSection`.
* `sectionMap_comp_glueSep_left`, `sectionMap_comp_glueSep_right`,
  `sectionMap_comp_glueNonsep`: sections commute with gluing.
* `psiGluingFacts_of_sectionBaseChange`.
-/

open Function AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g g' g₁ g₂ m n₁ n₂ : ℕ}

/-- **The classes of sections pull back along gluing** with the new point on the piece to the
classes of the sections of the piece. -/
structure SectionBaseChange : Prop where
  /-- The new point on the first curve. -/
  left : ∀ (g m g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ (i : Fin n₁) (pt : M.space 0 3)
      (D : ComplexCohomology (M.space g (m + 2))) (D' : ComplexCohomology (M.space g₁ (n₁ + 2))),
      IsPushforward (sectionMap M (g := g) (Fin.cast h' (Fin.castAdd n₂ i)) pt)
          (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
        IsPushforward (sectionMap M (g := g₁) i.castSucc pt) (M.integral g₁ (n₁ + 1))
            (M.integral g₁ (n₁ + 2)) 1 D' →
          ComplexCohomology.pullback (glueSepLeft M h h') D =
            ComplexCohomology.pullback (ContinuousMap.fst :
              C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 2))) D'
  /-- The new point on the second curve. -/
  right : ∀ (g m g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ (i : Fin n₂) (pt : M.space 0 3)
      (D : ComplexCohomology (M.space g (m + 2))) (D' : ComplexCohomology (M.space g₂ (n₂ + 2))),
      IsPushforward (sectionMap M (g := g) (Fin.cast h' (Fin.natAdd n₁ i)) pt)
          (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
        IsPushforward (sectionMap M (g := g₂) i.castSucc pt) (M.integral g₂ (n₂ + 1))
            (M.integral g₂ (n₂ + 2)) 1 D' →
          ComplexCohomology.pullback (glueSepRight M h h') D =
            ComplexCohomology.pullback (ContinuousMap.snd :
              C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₂ (n₂ + 2))) D'
  /-- Non-separating gluing. -/
  nonsep : ∀ (g g' m : ℕ) (h : g' + 1 = g), 2 < 2 * g' + (m + 1 + 2) →
    ∀ (i : Fin (m + 1)) (pt : M.space 0 3) (D : ComplexCohomology (M.space g (m + 2)))
      (D' : ComplexCohomology (M.space g' (m + 2 + 2))),
      IsPushforward (sectionMap M (g := g) i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
        IsPushforward (sectionMap M (g := g') (m := m + 2) i.castSucc.castSucc pt)
            (M.integral g' (m + 2 + 1)) (M.integral g' (m + 2 + 2)) 1 D' →
          ComplexCohomology.pullback (glueNonsepNew M (n := m + 1) h) D = D'

variable {M}

/-- Homeomorphisms carrying relabelling and gluing to those of curves carry the sections to the
sections of the spaces of curves. -/
theorem apply_sectionMap_eq_moduliSection {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    {g m : ℕ} (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)) :
    e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x) := by
  show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2)
    (Nat.add_zero g) rfl (M.relabel _ x, pt))) = _
  rw [hr, hs, hr]
  rfl

/-- Under the homeomorphisms with the spaces of stable curves the sections are `moduliSection`. -/
theorem exists_moduliHomeomorph_sectionMap (hM : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
        e g n (M.relabel σ x) = relabelMap g σ (e g n x)) ∧
      (∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
        (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
        e g n (M.glueSep h h' (x, y)) =
          glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y)) ∧
      (∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
        e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x)) ∧
      ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
        e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x) := by
  obtain ⟨e, hr, hs, hn, -⟩ := exists_moduliHomeomorph hM
  exact ⟨e, hr, hs, hn, fun _ _ => apply_sectionMap_eq_moduliSection hr hs⟩

/-- **Sections commute with separating gluing**, at a point of the first curve. -/
theorem sectionMap_comp_glueSep_left (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (i : Fin n₁) (pt : M.space 0 3) :
    (sectionMap M (Fin.cast h' (Fin.castAdd n₂ i)) pt).comp (M.glueSep h h').hom =
      (glueSepLeft M h h').comp
        ((sectionMap M (g := g₁) i.castSucc pt).prodMap (ContinuousMap.id _)) := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => (e g (m + 2)).injective ?_
  show e g (m + 2) (sectionMap M _ pt (M.glueSep h h' (x, y))) =
    e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
      (n := m + 2) h (by omega) (M.relabel _ (sectionMap M i.castSucc pt x), y)))
  rw [hsec, hs, hr, hs, hr, hsec]
  exact moduliSection_glueSepMap_left h h' (by omega) i _ _ _

/-- **Sections commute with separating gluing**, at a point of the second curve. -/
theorem sectionMap_comp_glueSep_right (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (i : Fin n₂) (pt : M.space 0 3) :
    (sectionMap M (Fin.cast h' (Fin.natAdd n₁ i)) pt).comp (M.glueSep h h').hom =
      (glueSepRight M h h').comp
        ((ContinuousMap.id _).prodMap (sectionMap M (g := g₂) i.castSucc pt)) := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => (e g (m + 2)).injective ?_
  show e g (m + 2) (sectionMap M _ pt (M.glueSep h h' (x, y))) =
    e g (m + 2) (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1) (n := m + 2) h
      (by omega) (x, M.relabel _ (sectionMap M i.castSucc pt y)))
  rw [hsec, hs, hs, hr, hsec]
  exact moduliSection_glueSepMap_right h h' (by omega) i _ _ _

/-- **Sections commute with non-separating gluing.** -/
theorem sectionMap_comp_glueNonsep (hM : M.IsDeligneMumford) (h : g' + 1 = g) (i : Fin (m + 1))
    (pt : M.space 0 3) :
    (sectionMap M i pt).comp (M.glueNonsep h).hom =
      (glueNonsepNew M (n := m + 1) h).comp
        (sectionMap M (g := g') (m := m + 2) i.castSucc.castSucc pt) := by
  obtain ⟨e, hr, -, hn, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  refine ContinuousMap.ext fun x => (e g (m + 2)).injective ?_
  show e g (m + 2) (sectionMap M _ pt (M.glueNonsep h x)) =
    e g (m + 2) (M.glueNonsep (g' := g') (n := m + 2) h (M.relabel _ (sectionMap M _ pt x)))
  rw [hsec, hn, hn, hr, hsec]
  exact moduliSection_glueNonsepMap h i _ _

/-- **Relabelling and gluing respect the cotangent classes**, given the base change of sections. -/
theorem psiGluingFacts_of_sectionBaseChange (hM : M.IsDeligneMumford) (hR : RelabelFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0)
    (hB : SectionBaseChange M) : PsiGluingFacts M := by
  have := subsingleton_space_zero_three hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  obtain ⟨e, -⟩ := exists_moduliHomeomorph hM
  set pt := (e 0 3).symm (.mk B)
  refine ⟨fun g n h σ i => pullback_relabel_psiClass hM hR hpair pt h σ i, ?_, ?_, ?_⟩
  · intro g n g₁ n₁ g₂ n₂ h h' h₁ h₂ i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM (g := g) (by omega)
      (Fin.cast h' (Fin.castAdd n₂ i)) pt
    obtain ⟨D', hD', hψ'⟩ := exists_sectionClass hM h₁ i.castSucc pt
    rw [hψ, hψ', map_neg, map_neg, singularCohomologyRingMap_map,
      sectionMap_comp_glueSep_left hM h h' i pt, ← singularCohomologyRingMap_map,
      hB.left g m g₁ n₁ g₂ n₂ h h' h₁ h₂ i pt D D' hD hD', singularCohomologyRingMap_map,
      singularCohomologyRingMap_map]
    rfl
  · intro g n g₁ n₁ g₂ n₂ h h' h₁ h₂ i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM (g := g) (by omega)
      (Fin.cast h' (Fin.natAdd n₁ i)) pt
    obtain ⟨D', hD', hψ'⟩ := exists_sectionClass hM h₂ i.castSucc pt
    rw [hψ, hψ', map_neg, map_neg, singularCohomologyRingMap_map,
      sectionMap_comp_glueSep_right hM h h' i pt, ← singularCohomologyRingMap_map,
      hB.right g m g₁ n₁ g₂ n₂ h h' h₁ h₂ i pt D D' hD hD', singularCohomologyRingMap_map,
      singularCohomologyRingMap_map]
    rfl
  · intro g g' n h hst i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM (g := g) (by omega) i pt
    obtain ⟨D', hD', hψ'⟩ :=
      exists_sectionClass hM (g := g') (m := m + 2) (by omega) i.castSucc.castSucc pt
    rw [hψ, hψ', map_neg, singularCohomologyRingMap_map, sectionMap_comp_glueNonsep hM h i pt,
      ← singularCohomologyRingMap_map, hB.nonsep g g' m h hst i pt D D' hD hD']

end StableMappingClass.Recon
