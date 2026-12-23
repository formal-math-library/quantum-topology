/-
Sections of the determinant lines in relative form.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers
import Canon.StatementNotions.OpenModuli.DetSystem

/-!
# Sections of the determinant lines in relative form

The determinant line of a family of surfaces is identified with the line of its cohomology relative
to the outgoing open collars.

## Main definitions

* `StatementNotions.OpenModuli.OpenClosedFamily.relativeEquiv`: the identification.
* `StatementNotions.OpenModuli.OpenClosedFamily.sectionEquiv`: the multiples of an orientation as
  sections.

## Main results

* `StatementNotions.OpenModuli.OpenClosedFamily.relativeEquiv_map`: it respects pullbacks.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Opposite Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L} {m n : ℕ}

theorem ModuliSimplex.bijective_total {X Y : ModuliSimplex α β} (f : X ⟶ Y) :
    ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i (total f) (mapsTo_total f)) :=
  bijective_map_of_isQuis ((Y.2.isQuis_comapMap f.1.1).comp f.2.isQuis)

namespace OpenClosedFamily

variable (X : OpenClosedFamily α β n)

/-- The determinant line of a family of surfaces is the line of its cohomology relative to the
outgoing open collars. -/
def relativeEquiv : surfaceLine K d X.outgoingPart ≃ₗ[K] pairLine K d X.outgoingPart :=
  (X.exists_relativeEquiv K d).choose

variable {X}

theorem isRelative_iff {s : surfaceLine K d X.outgoingPart} {t : pairLine K d X.outgoingPart} :
    surfaceLine.IsRelative s t ↔ X.relativeEquiv s = t :=
  (X.exists_relativeEquiv K d).choose_spec s t

theorem relativeEquiv_map {Y : OpenClosedFamily α β m} (f : X.simplex ⟶ Y.simplex) {e : ℤ}
    (s : Y.detSections K d e) :
    X.relativeEquiv ((detSystem K d α β).map f.op e s : X.detSections K d e).1 =
      pairLine.pull (ModuliSimplex.total f) (ModuliSimplex.mapsTo_total f)
        (ModuliSimplex.bijective_total f) (Y.relativeEquiv s.1) :=
  isRelative_iff.1 ((isRelative_iff (s := s.1).2 rfl).pull (ModuliSimplex.isLineIso_total f)
    (ModuliSimplex.bijective_total f))

theorem isOne_iff {s : surfaceLine K d X.outgoingPart}
    (b : Basis (Fin 0) ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 0))
    (c : Basis (Fin 0) ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 1)) :
    surfaceLine.IsOne s ↔ (X.relativeEquiv s).1 0 0 b c = 1 := by
  constructor
  · rintro ⟨k, x, y, z, h⟩
    have key : ∀ m, m = k → ∃ (x : Basis (Fin m) ℤ (relativeCohomology ℤ _ ℤ ∅ 0))
        (y : Basis (Fin m) ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0)),
        (∀ i, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id _).restrict _) (mapsTo_empty _ _)
          (x i) = y i) ∧ s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z = 1 := by
      rintro _ rfl
      exact ⟨x, y, h⟩
    obtain ⟨x, y, h, hs⟩ := key (0 + k) (zero_add k)
    obtain ⟨t, ht⟩ := linePower.exists_apply_eq (d := d) b c (1 : K)
    rw [isRelative_iff.1 ⟨0, k, 0, 0, b, c, y, x, z, fun i => i.elim0, fun i => h _,
      fun i => i.elim0, fun i => i.elim0, hs.trans ht.symm⟩, ht]
  · intro h
    obtain ⟨p, q, r, e, x, x', y, z, z', -, h₂, -, -, h'⟩ := isRelative_iff (s := s).2 rfl
    obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv b⟩
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 (Fin.equiv_iff_eq.1 ⟨x'.indexEquiv c⟩)
    obtain rfl : x = b := Basis.eq_of_apply_eq fun i => i.elim0
    obtain rfl : x' = c := Basis.eq_of_apply_eq fun i => i.elim0
    exact ⟨_, z, y, z', Fin.addCases (fun i => i.elim0) h₂, h'.trans h⟩

theorem degree_toOpen {α β : OpenBoundary L} (X : OpenClosedFamily α.1 β.1 n) :
    X.toOpen.degree = X.degree := X.eulerChar_eq

end OpenClosedFamily

section Orientations

theorem nonempty_detOrientation (X : SurfaceFamily α β n) : Nonempty X.DetOrientation :=
  (SurfaceFamily.isSmooth_detOrientationTheory L).nonempty X

theorem eq_or_eq_neg {X : SurfaceFamily α β n} (o o' : X.DetOrientation) : o = o' ∨ o = -o' :=
  (SurfaceFamily.isSmooth_detOrientationTheory L).eq_or_eq_neg o o'

theorem exists_eq_smul_power {X : SurfaceFamily α β n} (s : pairLine K d X.outgoingPart)
    (o : X.DetOrientation) : ∃ r : K, s = r • o.power K d := by
  obtain ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := X.nonempty_res.elim exists_bases
  exact ⟨_, o.eq_smul_power s b c⟩

theorem eq_of_smul_power_eq {X : SurfaceFamily α β n} {o : X.DetOrientation} {r r' : K}
    (h : r • o.power K d = r' • o.power K d) : r = r' :=
  let ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := X.nonempty_res.elim exists_bases
  PairOrientation.eq_of_smul_power_eq h b c

end Orientations

namespace OpenClosedFamily

variable {α β : OpenBoundary L} {X : OpenClosedFamily α.1 β.1 n}

variable (K d) in
/-- The multiples of an orientation as sections of the determinant line. -/
def sectionMap (o : X.toOpen.DetOrientation) : K →ₗ[K] X.detSections K d (d * X.degree) :=
  (X.relativeEquiv.symm.toLinearMap ∘ₗ LinearMap.toSpanSingleton K _ (o.power K d)).codRestrict _
    fun _ h => absurd rfl h

theorem relativeEquiv_sectionMap (o : X.toOpen.DetOrientation) (r : K) :
    X.relativeEquiv (sectionMap K d o r).1 = r • o.power K d :=
  X.relativeEquiv.apply_symm_apply _

theorem bijective_sectionMap (o : X.toOpen.DetOrientation) : Bijective (sectionMap K d o) := by
  refine ⟨fun r r' h => eq_of_smul_power_eq (d := d) (o := o) ?_, fun s => ?_⟩
  · rw [← relativeEquiv_sectionMap, h, relativeEquiv_sectionMap]
  · obtain ⟨r, hr⟩ := exists_eq_smul_power (X := X.toOpen) (X.relativeEquiv s.1) o
    have h := (relativeEquiv_sectionMap (K := K) (d := d) o r).trans hr.symm
    exact ⟨r, Subtype.ext ((X.relativeEquiv (K := K) (d := d)).injective h)⟩

variable (K d) in
/-- The sections of the determinant line over a family are the multiples of an orientation. -/
def sectionEquiv (o : X.toOpen.DetOrientation) :
    K ≃ₗ[K] (detSystem K d α.1 β.1).obj (op X.simplex) (d * X.degree) :=
  .ofBijective (sectionMap K d o) (bijective_sectionMap o)

end OpenClosedFamily

end StatementNotions.OpenModuli
