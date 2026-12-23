import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Hecke.NearbySections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces
import Canon.MainEquivalence.ChangedBundle

/-!
# Families of bundles with a root and a point of the curve

A family of bundles with a root and a point of the curve over a reduced algebra comes from one over
an algebra of finite type.  Over a smooth domain it has an extension with a section on the disc at
the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_hom_rootWithPoint`: the point of a family.
* `SatakeTheory.MainEquivalence.exists_finiteType_of_hom`: families of finite type.
* `SatakeTheory.MainEquivalence.exists_pointSection_of_isDomain`: extensions with sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open _root_.MainEquivalence (ofBorelDegree)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

/-- Roots with a point of the curve map to the roots under them with this point. -/
theorem exists_forall_hom_rootWithPoint
    (a : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj) :
    ∃ x : testScheme a.fst.point.algebra ⟶ X, ∀ {Q : SquareRootPoint L} (m : a.fst ⟶ Q),
      ∃ n : a ⟶ rootWithPoint Q (testHom m.point.map ≫ x), n.fst = m := by
  have h := a.base_eq
  obtain ⟨P, ⟨R, t⟩, i, hi⟩ := a
  obtain rfl : R = P.point.algebra := h
  refine ⟨t ⟨0⟩, fun {Q} m => ?_⟩
  let Y : (pointsStack X (Labels.{u} 0)).obj := ⟨P.point.algebra, t⟩
  let f : Y ⟶ (rootWithPoint Q (testHom m.point.map ≫ t ⟨0⟩)).snd :=
    CategoryOfElements.homMk _ _ m.point.map (funext fun j => by
      obtain rfl : j = ⟨0⟩ := Subsingleton.elim (α := ULift (Fin 1)) _ _
      rfl)
  obtain ⟨n, hn, -⟩ := exists_prod_hom_of_isHomLift (P := ⟨P, Y, i, hi⟩)
    (Q := rootWithPoint Q (testHom m.point.map ≫ t ⟨0⟩)) m.point.map m f
    (IsHomLift.map (squareRootGerbe L).p m) (IsHomLift.map (pointsStack X (Labels.{u} 0)).p f)
  exact ⟨n, hn⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- Over a reduced algebra, a bundle with a root and a point of the curve comes from one of finite
type, and from a given family of bundles of finite type if the bundle does. -/
theorem exists_finiteType_of_hom
    (a : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
    (ha : _root_.IsReduced a.fst.point.algebra) {E : BunPoint X (hopfGroup k H)}
    (g : E ⟶ a.fst.point) (hE : Algebra.FiniteType k E.algebra) :
    ∃ x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj,
      Nonempty (E ⟶ x.fst.point) ∧ Algebra.FiniteType k x.fst.point.algebra ∧
        Nonempty (x ⟶ a) := by
  have := a.fst.invertible
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule ((bunStack X (hopfGroup k H)).p.obj a.fst.point) a.fst.root).FG)
  obtain ⟨Q, μ, m, hQ, -⟩ := a.fst.exists_descend_families g hE T T hT hT
  obtain ⟨b, ψ, hb, -⟩ := (hasDescent_pointsStack X _ a.snd (a.base_eq ▸ ha)).exists_point
  obtain ⟨x, χ, q, -, hx, -⟩ := exists_descended_prod a μ hQ ψ hb
  exact ⟨x, ⟨m ≫ q.point⟩, hx, ⟨χ⟩⟩

/-- Over a smooth domain, a bundle with a root and a point of the curve has an extension with a
section on the disc at the point. -/
theorem exists_pointSection_of_isDomain [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (a : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
    [Algebra.Smooth k a.fst.point.algebra] [IsDomain a.fst.point.algebra] :
    ∃ (Q : SquareRootPoint L) (x : testScheme Q.point.algebra ⟶ X) (m : a ⟶ rootWithPoint Q x)
      (_ : PointSection Q.point x) (U : X.left.Opens) (s : Γ(X.left, U)),
      Algebra.Smooth k Q.point.algebra ∧ Nontrivial Q.point.algebra ∧
        Function.Injective m.fst.point.map.hom ∧ IsAffineOpen U ∧ IsCoordinate X.hom s ∧
          ⊤ ≤ x.left ⁻¹ᵁ U := by
  obtain ⟨x₀, hx₀⟩ := exists_forall_hom_rootWithPoint a
  obtain ⟨E, m, hm, ⟨q, hq⟩, ⟨σ⟩, U, s, hU, hs, hx⟩ :=
    PointSection.exists_near a.fst.point x₀ ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨N, hN, sq, hsq, n, rfl⟩ := exists_squareRootPoint_push a.fst m
  obtain ⟨f, hf⟩ := hx₀ n
  refine ⟨_, _, f, σ, U, s, ?_, ?_, ?_, hU, hs, hx⟩
  · exact RingHom.smooth_algebraMap.1 (n.point.map.hom.comp_algebraMap ▸
      (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k a.fst.point.algebra›).comp hm)
  · exact q.nontrivial
  · rw [hf]
    refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    have h : r ∈ (PrimeSpectrum.comap n.point.map.hom.toRingHom q).asIdeal :=
      (congrArg (· ∈ q.asIdeal) hr).mpr q.asIdeal.zero_mem
    exact (congrArg (r ∈ PrimeSpectrum.asIdeal ·) hq).mp h

end SatakeTheory.MainEquivalence

end
