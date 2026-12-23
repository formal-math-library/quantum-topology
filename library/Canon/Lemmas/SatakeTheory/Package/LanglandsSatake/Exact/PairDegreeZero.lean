import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FibreStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPieces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The second projection on twisted pairs

In a product of two lattice ambients let a holonomic complex have non-zero costalks only at points
`(g, g h)` with `(g, h)` over `Gr^l × Gr^m` for finitely many dominant `(l, m)`, there in degrees
`≥ ⟨2ρ, l + m⟩`.  By semismallness of convolution its direct image by the second projection is in
degrees `≥ 0`; when the dual has such costalks too it is in degree zero, the projection being
proper.

## Main definitions

* `LanglandsSatake.ambientPair`: the product of two lattice ambients as a smooth variety.
* `LanglandsSatake.pairPoints`: the points `(g, g h)` over a pair of orbits.
* `LanglandsSatake.HasPairCostalks`: the bound on costalks.

## Main results

* `LanglandsSatake.isGE_push_pairSnd`, `LanglandsSatake.isLE_push_pairSnd`
* `LanglandsSatake.exists_iso_single_push_pairSnd`: the push-forward is a module.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace Opposite DerivedGeometry

open ClassicalLanglands ClassicalLanglands.ProperComparison

open LanglandsStatement (MatrixRealisation isClosedUnderFiniteProducts_overObj)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Variety

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The product of two lattice ambients is proper. -/
theorem isProper_ambientPair (M M' : ℕ) :
    IsProper (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k).hom := by
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsProper.{u}
  exact ObjectProperty.prop_prod (MorphismProperty.overObj @IsProper.{u}) _ _
    (ρ.isProper_latticeAmbient M k) (ρ.isProper_latticeAmbient M' k)

/-- The product of two lattice ambients is smooth. -/
theorem smooth_ambientPair (M M' : ℕ) :
    Smooth (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k).hom := by
  have := AlgebraicGeometry.isMultiplicative_smooth.{u}
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  exact ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _
    (ρ.smooth_latticeAmbient M k) (ρ.smooth_latticeAmbient M' k)

/-- The product of two lattice ambients as a smooth variety. -/
abbrev ambientPair (M M' : ℕ) : SmoothVariety k :=
  ⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k, smooth_ambientPair ρ M M',
    haveI := isProper_ambientPair ρ M M'; inferInstance,
    haveI := isProper_ambientPair ρ M M'; inferInstance⟩

/-- The second projection of a product of two lattice ambients. -/
abbrev pairSnd (M M' : ℕ) : ambientPair ρ M M' ⟶ ambientVariety ρ M' :=
  ObjectProperty.homMk prod.snd

instance (M M' : ℕ) : Smooth (toSchemeHom (pairSnd ρ M M')) := by
  show Smooth (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k ⟶ _).left
  have := ρ.smooth_latticeAmbient M k
  rw [← Over.prodLeftIsoPullback_hom_snd]
  infer_instance

instance (M M' : ℕ) : IsProper (toSchemeHom (pairSnd ρ M M')) := by
  show IsProper (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k ⟶ _).left
  have := ρ.isProper_latticeAmbient M k
  rw [← Over.prodLeftIsoPullback_hom_snd]
  infer_instance

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- The closed points `(g, g h)` of loops with `g` over `Gr^l` and `h` over `Gr^m`. -/
def pairPoints (M M' : ℕ) (l m : X →+ ℤ) : Set (ambientPair ρ M M').obj.left :=
  (fun p : LoopGroup k H k × LoopGroup k H k =>
      (prod.lift (ρ.loopPoint M p.1) (ρ.loopPoint M' (p.1 * p.2))).left.base
        (IsLocalRing.closedPoint k)) ''
    {p | ρ.IsBounded M p.1 ∧ ρ.IsBounded M' (p.1 * p.2) ∧
      loopQuotientPoint k H (CommAlgCat.of k k) p.1 ∈ P.arcOrbit l ∧
      loopQuotientPoint k H (CommAlgCat.of k k) p.2 ∈ P.arcOrbit m}

/-- The second projection of a point `(g, g h)` is the point of a loop. -/
theorem exists_eq_loopClosedPoint_of_mem_pairPoints {M M' : ℕ} {l m : X →+ ℤ}
    {z : (ambientPair ρ M M').obj.left} (hz : z ∈ pairPoints ρ P M M' l m) :
    ∃ γ, ρ.IsBounded M' γ ∧ toSchemeHom (pairSnd ρ M M') z = ρ.loopClosedPoint M' γ := by
  obtain ⟨⟨g, h⟩, ⟨-, hgh, -, -⟩, rfl⟩ := hz
  exact ⟨g * h, hgh, congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
    (prod.lift_snd (ρ.loopPoint M g) (ρ.loopPoint M' (g * h)))⟩

variable [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- A complex on a product of two lattice ambients whose non-zero costalks lie at points
`(g, g h)` over finitely many pairs `(l, m)` of orbits, there in degrees `≥ ⟨2ρ, l + m⟩`. -/
def HasPairCostalks {M M' : ℕ} (Q : HolonomicPreservation.{w} k)
    (S : Finset ((X →+ ℤ) × (X →+ ℤ))) (K : Hol.{w} (ambientPair ρ M M')) : Prop :=
  ∀ x : point ⟶ ambientPair ρ M M', IsZero ((Q.holPull x).obj K) ∨
    ∃ p ∈ S, pointImage x ∈ pairPoints ρ P M M' p.1 p.2 ∧
      ((Q.holPull x).obj K).obj.IsGE (p.1 P.twoRho + p.2 P.twoRho)

end Variety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H) {M M' : ℕ}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k}
  {S : Finset ((X →+ ℤ) × (X →+ ℤ))} (hS : ∀ p ∈ S, P.IsDominant p.1 ∧ P.IsDominant p.2)
  {K : Hol.{w} (ambientPair ρ M M')}

include hG hS

/-- **The direct image of twisted pairs is in degrees at least zero.** -/
theorem isGE_push_pairSnd (hK : HasPairCostalks ρ P Q S K) :
    ((Q.holPush (pairSnd ρ M M')).obj K).obj.IsGE 0 := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let A : Set (X →+ ℤ) := {ν | P.IsDominant ν ∧ ρ.IsBounded M' (P.loopPoint ν)}
  have : Finite A := (finite_strata P hG ρ).to_subtype
  choose δ hδ using fun a : A => exists_nat_twoRho P hG a.2.1
  choose d hd using fun (a : A) (p : S) =>
    exists_pairs_fibre_bound ρ P hG (hS p.1 p.2).1 (hS p.1 p.2).2 a.2.1 M M'
  let ι (a : A) := {p : S // (δ a : ℤ) + 2 * d a p ≤ p.1.1 P.twoRho + p.1.2 P.twoRho}
  have hout : ∀ x : point ⟶ ambientPair ρ M M',
      (∀ a : A, pointImage (x ≫ pairSnd ρ M M') ∉ ρ.schubertPoints P M' a) →
        IsZero ((Q.holPull x).obj K) := fun x hx => (hK x).resolve_right fun ⟨p, _, hpx, _⟩ => by
    obtain ⟨γ, hγ, he⟩ := exists_eq_loopClosedPoint_of_mem_pairPoints ρ P hpx
    obtain ⟨ν, _, hν, hbd, -, hmem, -, -⟩ := exists_stratum P hG ρ hγ
    exact hx ⟨ν, hν, hbd⟩ ⟨γ, ⟨hγ, hmem⟩, he.symm⟩
  refine SemismallPush.isGE_push I (pairSnd ρ M M') K (fun a : A => ρ.schubertPoints P M' a) δ
    (fun a => ρ.topologicalKrullDim_schubertVariety_le hG P a.2.1
      ((ρ.schubertPoints_nonempty_iff P).2 a.2.2) (hδ a)) hout
    (ι := ι) (fun a p => pairPoints ρ P M M' p.1.1.1 p.1.1.2) (fun a p => d a p.1)
    (fun a p => p.1.1.1 P.twoRho + p.1.1.2 P.twoRho) (fun a p y hy => ?_) (fun a x hx => ?_)
    fun a p => p.2
  · obtain ⟨γ, ⟨hγ, hmem⟩, he⟩ := hy
    rw [← he]
    exact (hd a p.1 γ hγ hmem).2
  · rcases hK x with h | ⟨p, hp, hpx, h⟩
    · exact Or.inl h
    · obtain ⟨γ, ⟨hγ, hmem⟩, he⟩ := hx
      refine Or.inr ⟨⟨⟨p, hp⟩, ?_⟩, hpx, h⟩
      have := (hd a ⟨p, hp⟩ γ hγ hmem).1 ⟨pointImage x, hpx, he.symm⟩
      rw [hδ]
      exact this

/-- **The direct image of twisted pairs is in degrees at most zero** when the dual has such
costalks. -/
theorem isLE_push_pairSnd
    (hK : HasPairCostalks ρ P Q S ((Q.holDual _).obj (op K))) :
    ((Q.holPush (pairSnd ρ M M')).obj K).obj.IsLE 0 := by
  obtain ⟨e⟩ := nonempty_holBang_iso_holPush Q (pairSnd ρ M M')
  exact SemismallPush.isLE_push_of_isGE_push_dual Q _ K (e.app K)
    (isGE_push_pairSnd P hG ρ hS hK)

/-- **The direct image of twisted pairs is one holonomic module**: with both profiles the direct
image is a holonomic module placed in degree zero. -/
theorem exists_iso_single_push_pairSnd (hK : HasPairCostalks ρ P Q S K)
    (hK' : HasPairCostalks ρ P Q S ((Q.holDual _).obj (op K))) :
    ∃ C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M' k)),
      IsHolonomicDModule C ∧
      Nonempty (((Q.holPush (pairSnd ρ M M')).obj K).obj ≅
        (DerivedCategory.singleFunctor _ 0).obj C) := by
  have := isGE_push_pairSnd P hG ρ hS hK
  have := isLE_push_pairSnd P hG ρ hS hK'
  exact ⟨_, ((Q.holPush (pairSnd ρ M M')).obj K).property.2 0,
    DerivedCategory.nonempty_iso_single_homology _ 0⟩

end SatakePackage.LanglandsSatake
