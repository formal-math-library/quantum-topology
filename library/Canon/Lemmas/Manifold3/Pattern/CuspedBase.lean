/-
The base of the induction from a cusped pattern of planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CuspedRadial
import Canon.Lemmas.Manifold3.Pattern.Transfer

/-!
# Cusped patterns realise pieces with trivial group

A finite right-angled family of planes that is a cusped pattern realises the piece with trivial
group whose adjacent faces have orthogonal planes.  All points at infinity are radial or bounded
parabolic points of its reflection group, and the parabolic fixed points are countable, so almost
every point is conical.

## Main results

* `Hyperbolic.countable_setOf_isParabolicFixedPoint`: a countable group has countably many
  parabolic fixed points.
* `Hyperbolic.RightAngledWalls.IsCuspedPattern.ae_isConical`: almost every point is conical.
* `Manifold3.Pattern.Realisation.ofCuspedPattern`: the realisation.
-/

open Set MeasureTheory
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

/-- A countable group has countably many parabolic fixed points. -/
theorem countable_setOf_isParabolicFixedPoint
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : (Γ : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)).Countable) :
    {p | IsParabolicFixedPoint Γ p}.Countable := by
  refine Countable.mono (s₂ := ⋃ g ∈ (Γ : Set _), {p | ∃ B : SL(2, ℂ), moebius B = g ∧
      (B : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity B p = p})
    (fun p ⟨A, hA, hp, hfix⟩ => mem_iUnion₂.2 ⟨moebius A, hA, A, rfl, hp, hfix⟩)
    (h.biUnion fun g _ => Set.Subsingleton.countable ?_)
  rintro p ⟨A, hA, hp, hfix⟩ q ⟨B, hB, -, hfix'⟩
  have hq : moebiusAtInfinity A q = q := by
    rw [← sphereMap_moebius, hA, ← hB, sphereMap_moebius, hfix']
  exact ((Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff hp).1 hfix).trans
    ((Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff hp).1 hq).symm

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι}

/-- The reflection group of countably many planes is countable. -/
theorem countable_group [Countable ι] (P : RightAngledWalls ι) :
    (P.group : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)).Countable :=
  (countable_range fun l : List ι => (l.map fun i => (P.wall i).refl).prod).mono fun _ hg => by
    obtain ⟨n, l, -, e⟩ := P.isFamily_open.exists_hasWord hg
    exact ⟨l, e⟩

/-- **Almost every point is conical** for the reflection group of a cusped pattern. -/
theorem IsCuspedPattern.ae_isConical [Finite ι] (hP : P.IsCuspedPattern) :
    ∀ᵐ z : ℂ, Kleinian.IsConical (P.group.comap moebius) z := by
  filter_upwards [((countable_setOf_isParabolicFixedPoint P.countable_group).preimage
    OnePoint.coe_injective).ae_notMem volume] with z hz
  exact (hP.isConical_or_isParabolicFixedPoint z).resolve_right hz

end RightAngledWalls

end Hyperbolic

namespace Manifold3.Pattern

open Hyperbolic

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}

omit [MulAction G F] in
/-- With trivial group the matrix group is that of the reflection group. -/
theorem matrixGroup_one (P : RightAngledWalls F) :
    matrixGroup (1 : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) P.wall = P.group.comap moebius := by
  rw [matrixGroup, MonoidHom.range_one, bot_sup_eq, RightAngledWalls.group]

/-- **The base of the induction from a cusped pattern.** -/
def Realisation.ofCuspedPattern [Subsingleton G] [Finite F] (P : RightAngledWalls F)
    (hadj : ∀ x y, x ≠ y → (D.Adj x y ↔ (P.wall x).inner (P.wall y) = 0))
    {σ : F → F → F → SignType}
    (hσ : ∀ x y z, D.Adj x y → D.Adj y z → D.Adj z x →
      tripleSign (P.wall x) (P.wall y) (P.wall z) = σ x y z)
    (hP : P.IsCuspedPattern) : Realisation G D σ :=
  Realisation.ofWalls P hadj hσ fun z => by
    rw [matrixGroup_one]
    exact hP.isRadialPoint_or_isBoundedParabolicPoint z

end Manifold3.Pattern

end
