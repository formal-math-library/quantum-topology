import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcResidues
import Canon.Lemmas.SatakeTheory.CasselmanShalika.MovedArcs

/-!
# Closed points of the families of moved arcs

The loops `t^(-l - κ) n t^l` of arcs `n` in the unipotent radical lie in the semi-infinite orbit of
`t^(-κ)`.  Those for `l` are among those for `l + m`, if `m` is dominant, with the same residues.

## Main results

* `HopfAlgebra.BorelTorus.loopQuotientPoint_movedArc_mem`: the semi-infinite orbit.
* `HopfAlgebra.BorelTorus.exists_movedArc_add_eq`: other cocharacters.
* `SatakeTheory.pointImage_algebraPoint_comp`: the rational points of a family of lattices.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands.ProperComparison LanglandsSatake
  LanglandsStatement Opposite PositiveGradedBialgebra

namespace PositiveGradedBialgebra

/-- The powers of the coordinate at sums of cocharacters. -/
theorem loopCharacter_add {X : Type u} [AddCommGroup X] (R : Type u) [CommRing R] (l m : X →+ ℤ) :
    loopCharacter R (l + m) = loopCharacter R l * loopCharacter R m :=
  MonoidHom.ext fun x => by simp [loopCharacter, HahnSeries.single_mul_single]

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.radical.IsHopfIdeal k] {R S : CommAlgCat.{u} k}

/-- Moved arcs lie in a semi-infinite orbit. -/
theorem loopQuotientPoint_movedArc_mem (l κ : X →+ ℤ)
    (n : Points k (H ⧸ P.radical) (PowerSeries k)) :
    loopQuotientPoint k H (.of k k) (P.movedArc (R := .of k k) l κ n) ∈
      P.semiInfiniteOrbit (-κ) := by
  refine ⟨subgroupPoints P.radical ((CharacterAction.conjugation P.isNormalised_radical).act
    (loopCharacter k (-(l + κ))) (pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k k) n)),
    fun a ha => subgroupPoints_vanish P.radical _ ha, congrArg _ ?_⟩
  have ht (m : X →+ ℤ) : HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      (loopCharacter k m) = P.loopPoint m := (P.map_loopPoint (R := .of k k) m).symm
  have h₀ : P.loopPoint l = P.loopPoint (l + κ) * P.loopPoint (-κ) := by
    rw [← loopPoint_add, add_neg_cancel_right]
  rw [CharacterAction.subgroupPoints_act, ht, loopPoint_neg, inv_inv, mul_assoc, ← h₀]
  exact mul_assoc _ _ _

variable {P}

/-- Moved arcs over other algebras. -/
theorem pointsMap_movedArc (f : R ⟶ S) (l κ : X →+ ℤ)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) (P.movedArc l κ n) =
      P.movedArc l κ (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f.hom) n) := by
  rw [movedArc, map_mul, map_inv, pointsMap_arcLoop, movedArc, ← pointsMap_comp k H
    (LaurentSeries.mapCoeffAlgHom f.hom), ← LaurentSeries.mapCoeffAlgHom_comp,
    Subsingleton.elim (f.hom.comp (Algebra.ofId k R))]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **The moved arcs for `l` are among those for `l + m`**, with the same residues. -/
theorem exists_movedArc_add_eq {m : X →+ ℤ} (hm : P.IsDominant m)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    ∃ n' : Points k (H ⧸ P.radical) (PowerSeries R), ∀ l,
      (∀ κ, P.movedArc (l + m) κ n' = P.movedArc l κ n) ∧
        ∀ f : P.simpleRoots → H ⧸ P.radical, arcResidue f (l + m) n' = arcResidue f l n := by
  classical
  have := hH.1
  obtain ⟨deg, I, _, G, hA, hdeg⟩ := P.exists_generators_radical hH
  let n' := (G.pointsEquiv hA).symm fun i =>
    PowerSeries.X ^ (m (G.degree i)).toNat * G.coord n i
  have h : pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k R) n' =
      (CharacterAction.conjugation P.isNormalised_radical).act (loopCharacter R m)
        (pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k R) n) := by
    refine G.ext_coord hA fun i => ?_
    rw [CharacterAction.act_eq_scale _ G hA, G.coord_scale, G.coord_pointsMap, G.coord_pointsMap,
      G.coord_pointsEquiv_symm, map_mul]
    refine congrArg (· * _) ((HahnSeries.ofPowerSeries_X_pow _).trans ?_)
    rw [Int.toNat_of_nonneg (hm _ (hdeg i))]
    rfl
  refine ⟨n', fun l => ⟨fun κ => ?_, fun f => finsum_congr fun α => ?_⟩⟩
  · have h₁ : ArcGroup.toLoopGroup k H R (subgroupPoints P.radical n') =
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint m) *
          ArcGroup.toLoopGroup k H R (subgroupPoints P.radical n) *
            (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R))
              (P.loopPoint m))⁻¹ := by
      rw [map_loopPoint]
      exact (congrArg (subgroupPoints P.radical) h).trans
        (CharacterAction.subgroupPoints_act P.isNormalised_radical _ _)
    simp only [movedArc, arcLoop, h₁, add_comm l m, loopPoint_add, map_mul]
    group
  · rw [h, ← CharacterAction.act_act, ← loopCharacter_add, neg_add, neg_add_cancel_right]

/-- Universal families of arcs exist. -/
theorem exists_isUniversalArc (l : X →+ ℤ) :
    ∃ (n : ℕ) (u : Points k (H ⧸ P.radical) (PowerSeries (SatakeTheory.affineAlgebra k n))),
      IsUniversalArc P.radicalGrading l u := by
  classical
  have := hH.1
  obtain ⟨deg, I, _, G, hA, -⟩ := P.exists_generators_radical hH
  exact ⟨_, _, G.isUniversalArc hA (Fintype.equivFin _)⟩

end HopfAlgebra.BorelTorus

namespace SatakeTheory

open SatakeTheory.OneLabel

section Family

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R : CommAlgCat.{u} k} [Algebra.Smooth k R]

/-- The rational point of the spectrum of an algebra at a map to the ground field. -/
def algebraPoint (v : R ⟶ .of k k) : point ⟶ algebraVariety R :=
  ObjectProperty.homMk (Over.homMk (Spec.map (CommRingCat.ofHom v.hom.toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext ?_)).trans
      (Spec.map_id _))
    exact v.hom.comp_algebraMap))

/-- All rational points are of this form. -/
theorem exists_algebraPoint_eq (y : point ⟶ algebraVariety R) : ∃ v, algebraPoint v = y := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (R := .of R) (S := .of k) (toSchemeHom y)
  have h : φ.hom.comp (algebraMap k R) = .id k := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective (R := .of k) (S := .of k)
      (a₁ := CommRingCat.ofHom (algebraMap k R) ≫ φ) (a₂ := 𝟙 _) ?_)
    rw [Spec.map_comp, hφ, Spec.map_id]
    exact Over.w y.hom
  exact ⟨CommAlgCat.ofHom ⟨φ.hom, fun r => congr($h r)⟩,
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ)⟩

/-- **The rational points of a family of lattices** are the lattices of the loops over `k`. -/
theorem pointImage_algebraPoint_comp {g : LoopGroup k H R} (h : HasLevel ρ N g)
    (v : R ⟶ .of k k) :
    pointImage (algebraPoint v ≫ ObjectProperty.homMk (loopPointOver h) :
      point ⟶ ambientVariety ρ N) =
        ρ.loopClosedPoint N (HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom v.hom) g) := by
  rw [MatrixRealisation.loopClosedPoint, ← windowPoint_eq_loopPoint (h.map v.hom),
    ← map_windowPoint h]
  exact congrArg (Spec.map (CommRingCat.ofHom v.hom.toRingHom) ≫ windowPoint h)
    (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)

end Family

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} [P.radical.IsHopfIdeal k] {ρ : MatrixRealisation k H} {N : ℕ}
  {l κ ν : X →+ ℤ}

attribute [local instance] zariskiTopologyPoints in
/-- **The points of the closure of an orbit in a semi-infinite one** are points of the family. -/
theorem exists_pointImage_eq_of_isFar (hH : HopfAlgebra.IsReductive k H) (hl : P.IsDominant l)
    {m : ℕ} {u : HopfAlgebra.Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
    (hu : IsUniversalArc P.radicalGrading l u) (h : HasLevel ρ N (P.movedArc l κ u))
    (hfar : P.IsFar l κ ν) {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hgκ : loopQuotientPoint k H (.of k k) g ∈ P.semiInfiniteOrbit (-κ))
    (hgν : loopQuotientPoint k H (.of k k) g ∈ closure (P.arcOrbit ν)) :
    ∃ y : point ⟶ algebraVariety (affineAlgebra k m),
      pointImage (y ≫ ObjectProperty.homMk (loopPointOver h) : point ⟶ ambientVariety ρ N) =
        ρ.loopClosedPoint N g := by
  have := hH.1
  obtain ⟨n, hn⟩ := hfar _ ⟨hgκ, hgν⟩
  obtain ⟨v, hv⟩ := (hu k n).exists
  obtain ⟨a, ha⟩ := loopTorsorClass_eq_iff.1
    ((HopfAlgebra.BorelTorus.loopTorsorClass_arcLoop_eq_iff (R := .of k k) hH hl).2 hv)
  refine ⟨algebraPoint (CommAlgCat.ofHom v), (pointImage_algebraPoint_comp h _).trans ?_⟩
  refine (ρ.loopClosedPoint_eq_iff_class hH P (hasLevel_iff_isBounded.1 (h.map v)) hg).2 ?_
  rw [← hn, loopQuotientPoint_ground_eq_iff]
  refine ⟨a, eq_inv_mul_of_mul_eq ?_⟩
  refine (congrArg (· * _) (HopfAlgebra.BorelTorus.pointsMap_movedArc
    (CommAlgCat.ofHom v) l κ u)).trans ?_
  rw [HopfAlgebra.BorelTorus.movedArc, HopfAlgebra.BorelTorus.movedArc, mul_assoc]
  exact congrArg (_ * ·) ha

end SatakeTheory

end
