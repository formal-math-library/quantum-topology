/-
The sections of the forgetful maps and their classes.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Basic

/-!
# Sections of the forgetful maps

The section at a point glues a three-pointed sphere there; its class `D` is the push-forward of
one.  If cotangent classes go to cotangent classes under relabelling and separating gluing, the
classes at the point and at the new point restrict to zero on the section, so both are killed by
`D`, and the other classes restrict to themselves.

## Main definitions

* `StableMappingClass.Recon.sectionMap M i pt`: the section at the point `i`.
* `StableMappingClass.Recon.PsiGluingFacts M`: relabelling and gluing respect cotangent classes.

## Main results

* `exists_sectionClass`: the class of a section and `ψ` as minus its restriction.
* `pullback_sectionMap_psiClass_self`, `pullback_sectionMap_psiClass_last`,
  `pullback_sectionMap_psiClass_of_ne`: restrictions to a section.
* `psiClass_mul_eq_zero`: `ψ_i D_i = 0` and `ψ_{n+1} D_i = 0`.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cotangent class commutes with every class. -/
theorem commute_psiClass (M : ModuliIntersectionData.{u}) {g n : ℕ} (i : Fin n)
    (x : ComplexCohomology (M.space g n)) : Commute (M.psiClass i) x := by
  rw [ModuliIntersectionData.psiClass, ComplexCohomology.of, DirectSum.lof_eq_of]
  exact commute_of_even ℂ even_two _ x

/-- A cotangent class on a one-point space is zero. -/
theorem psiClass_eq_zero_of_subsingleton (M : ModuliIntersectionData.{u}) {g n : ℕ}
    [Subsingleton (M.space g n)] (i : Fin n) : M.psiClass (g := g) i = 0 := by
  have := subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ (M.space g n) ℂ two_ne_zero
  rw [ModuliIntersectionData.psiClass, Subsingleton.elim (M.psi i) 0, map_zero]

/-- A class restricting to zero along a map is killed by the push-forwards along it, where the
pairing is perfect. -/
theorem mul_eq_zero_of_pullback_eq_zero {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    (hpair : ∀ a : ComplexCohomology Y, (∀ c, J (a * c) = 0) → a = 0)
    {α : ComplexCohomology X} {β x : ComplexCohomology Y} (hβ : IsPushforward f I J α β)
    (hx : ComplexCohomology.pullback f x = 0) : β * x = 0 :=
  hpair _ fun c => by
    rw [mul_assoc, hβ, map_mul (ComplexCohomology.pullback f), hx, zero_mul, mul_zero, map_zero]

variable (M : ModuliIntersectionData.{1})

/-- The section of the forgetful map at the point `i`, gluing the sphere `pt` there. -/
def sectionMap {g m : ℕ} (i : Fin (m + 1)) (pt : M.space 0 3) :
    C(M.space g (m + 1), M.space g (m + 2)) :=
  (M.relabel (g := g) (Equiv.swap i.castSucc (Fin.last m).castSucc)).hom.comp
    (((M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).hom).comp
      ((M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom.prodMk (ContinuousMap.const _ pt)))

/-- **The class of a section**: its push-forward of one, with `ψ` minus its restriction. -/
theorem exists_sectionClass {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) {g m : ℕ}
    (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) :
    ∃ D, IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D ∧
      M.psiClass i = -ComplexCohomology.pullback (sectionMap M i pt) D := by
  obtain ⟨e, -, -, -, -, -, -, -, hpsi⟩ := hM
  exact hpsi g m i pt h (sectionMap M i pt) fun _ => rfl

/-- **Relabelling and separating gluing respect the cotangent classes.** -/
structure PsiGluingFacts : Prop where
  /-- A relabelling permutes the classes. -/
  relabel : ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (M.psiClass i) = M.psiClass (σ.symm i)
  /-- The class at a point of the first curve. -/
  glueSep_left : ∀ (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ i : Fin n₁,
      ComplexCohomology.pullback (M.glueSep h h').hom
          (M.psiClass (Fin.cast h' (Fin.castAdd n₂ i))) =
        ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (M.psiClass i.castSucc)
  /-- The class at a point of the second curve. -/
  glueSep_right : ∀ (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ i : Fin n₂,
      ComplexCohomology.pullback (M.glueSep h h').hom
          (M.psiClass (Fin.cast h' (Fin.natAdd n₁ i))) =
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (M.psiClass i.castSucc)
  /-- The class at a point which stays after a non-separating gluing. -/
  glueNonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g), 2 < 2 * g' + (n + 2) → ∀ i : Fin n,
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (M.psiClass i) =
      M.psiClass i.castSucc.castSucc

variable {M} {g m : ℕ}

/-- The class at a point read on the section through the gluing. -/
theorem pullback_sectionMap_psiClass (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) (a : Fin (m + 2)) :
    ComplexCohomology.pullback (sectionMap M (g := g) i pt) (M.psiClass a) =
      ComplexCohomology.pullback
        ((M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom.prodMk (ContinuousMap.const _ pt))
        (ComplexCohomology.pullback
          (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).hom
          (M.psiClass (Equiv.swap i.castSucc (Fin.last m).castSucc a))) := by
  rw [sectionMap, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    hF.relabel g (m + 2) (by omega), Equiv.symm_swap]

variable [Subsingleton (M.space 0 3)]

/-- A class of the sphere restricts to zero on the section. -/
theorem pullback_sectionMap_psiClass_sphere (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) (a : Fin (m + 2)) (b : Fin 2)
    (hab : Equiv.swap i.castSucc (Fin.last m).castSucc a = Fin.natAdd m b) :
    ComplexCohomology.pullback (sectionMap M (g := g) i pt) (M.psiClass a) = 0 := by
  have hb := hF.glueSep_right g (m + 2) g m 0 2 (Nat.add_zero g) rfl (by omega) (by omega) b
  rw [Fin.cast_refl, id_eq, psiClass_eq_zero_of_subsingleton M b.castSucc, map_zero] at hb
  rw [pullback_sectionMap_psiClass hF h, hab, hb, map_zero]

/-- The class at the point restricts to zero on its section. -/
theorem pullback_sectionMap_psiClass_self (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) :
    ComplexCohomology.pullback (sectionMap M (g := g) i pt) (M.psiClass i.castSucc) = 0 :=
  pullback_sectionMap_psiClass_sphere hF h i pt _ 0 (by
    rw [Equiv.swap_apply_left]; exact Fin.ext (by simp))

/-- The class at the new point restricts to zero on a section. -/
theorem pullback_sectionMap_psiClass_last (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) :
    ComplexCohomology.pullback (sectionMap M (g := g) i pt) (M.psiClass (Fin.last (m + 1))) = 0 :=
  pullback_sectionMap_psiClass_sphere hF h i pt _ 1 (by
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
      (Fin.castSucc_lt_last _).ne']
    exact Fin.ext (by simp))

omit [Subsingleton (M.space 0 3)] in
/-- The class at another point restricts to itself on a section. -/
theorem pullback_sectionMap_psiClass_of_ne (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    {i j : Fin (m + 1)} (hji : j ≠ i) (pt : M.space 0 3) :
    ComplexCohomology.pullback (sectionMap M (g := g) i pt) (M.psiClass j.castSucc) =
      M.psiClass j := by
  obtain ⟨c, hc⟩ : ∃ c : Fin m, Equiv.swap i (Fin.last m) j = c.castSucc := by
    refine ⟨(Equiv.swap i (Fin.last m) j).castPred fun hl => hji ?_,
      (Fin.castSucc_castPred _ _).symm⟩
    exact (Equiv.swap i (Fin.last m)).injective (hl.trans (Equiv.swap_apply_left i _).symm)
  have hcs : Equiv.swap i.castSucc (Fin.last m).castSucc j.castSucc = Fin.castAdd 2 c := by
    rw [(Fin.castSucc_injective (m + 1)).swap_apply, hc]
    exact Fin.ext rfl
  have hb := hF.glueSep_left g (m + 2) g m 0 2 (Nat.add_zero g) rfl h (by omega) c
  rw [Fin.cast_refl, id_eq] at hb
  rw [pullback_sectionMap_psiClass hF h, hcs, hb, singularCohomologyRingMap_map,
    show (ContinuousMap.fst : C(M.space g (m + 1) × M.space 0 3, M.space g (m + 1))).comp
      ((M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom.prodMk (ContinuousMap.const _ pt)) =
        (M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom from rfl,
    hF.relabel g (m + 1) h, Equiv.symm_swap, ← hc, Equiv.swap_apply_self]

/-- **`ψ_i D_i = 0` and `ψ_{n+1} D_i = 0`.** -/
theorem psiClass_mul_eq_zero (hF : PsiGluingFacts M) (h : 2 < 2 * g + (m + 1))
    (hpair : ∀ a : ComplexCohomology (M.space g (m + 2)),
      (∀ c, M.integral g (m + 2) (a * c) = 0) → a = 0)
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    M.psiClass i.castSucc * D = 0 ∧ M.psiClass (Fin.last (m + 1)) * D = 0 := by
  rw [(commute_psiClass M _ D).eq, (commute_psiClass M _ D).eq]
  exact ⟨mul_eq_zero_of_pullback_eq_zero hpair hD (pullback_sectionMap_psiClass_self hF h i pt),
    mul_eq_zero_of_pullback_eq_zero hpair hD (pullback_sectionMap_psiClass_last hF h i pt)⟩

end StableMappingClass.Recon
