import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositionStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FibreStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The direct image by the composition of graphs

Let `a ≤ b ≤ c` and let a holonomic complex on the pairs of graphs from `b` to `c` and from `a` to
`b` have non-zero costalks only at pairs of graphs of loops over `Gr^l × Gr^m` for finitely many
dominant `(l, m)`, there in degrees `≥ ⟨2ρ, l + m⟩ + d(a) + d(b)`, as the exterior product of two
lifts does.  By semismallness of convolution its direct image by the composition of graphs is in
degrees `≥ -d(b)`, `d(b) = 2 b dim G`.

## Main definitions

* `LanglandsSatake.compositionPairs`, `LanglandsSatake.compositionHom`: the composition of graphs
  as a map of varieties.
* `LanglandsSatake.HasCompositionCostalks`: the bound on costalks.

## Main results

* `LanglandsSatake.isGE_push_compositionHom`: the lower bound.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry

open ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (LoopGroup)

open LanglandsStatement.MatrixRealisation (subspacePoint)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Variety

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The pairs of composable graphs, as a variety. -/
abbrev compositionPairs (a b c : ℕ) : SmoothVariety k :=
  ⟨graphAmbient ρ b c ⨯ graphAmbient ρ a b,
    smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c) (smoothSeparated_graphAmbient ρ a b)⟩

/-- The composition of graphs as a map of varieties. -/
abbrev compositionHom (a b c : ℕ) :
    compositionPairs ρ a b c ⟶ ⟨graphAmbient ρ a c, smoothSeparated_graphAmbient ρ a c⟩ :=
  ObjectProperty.homMk (graphComp ρ a b c)

instance (a b c : ℕ) : Smooth (toSchemeHom (compositionHom ρ a b c)) :=
  smooth_graphComp ρ a b c

variable [IsAlgClosed k] [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The pairs of graphs, from `a + N` to `a + N + N'` and from `a` to `a + N`, of loops over a pair
of orbits. -/
def compositionPairPoints (a N N' : ℕ) (l m : X →+ ℤ) :
    Set (compositionPairs ρ a (a + N) (a + N + N')).obj.left :=
  {x | ∃ (g h : LoopGroup k H k) (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h),
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
    loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m ∧
    (prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh)).left.base
      (IsLocalRing.closedPoint k) = x}

/-- A complex on composable graphs whose non-zero costalks lie at pairs of graphs of loops over
finitely many pairs `(l, m)` of orbits, there in degrees `≥ ⟨2ρ, l + m⟩ + d(a) + d(b)`. -/
def HasCompositionCostalks {a N N' : ℕ} (Q : HolonomicPreservation.{w} k)
    (S : Finset ((X →+ ℤ) × (X →+ ℤ)))
    (K : Hol.{w} (compositionPairs ρ a (a + N) (a + N + N'))) : Prop :=
  ∀ x : point ⟶ compositionPairs ρ a (a + N) (a + N + N'), IsZero ((Q.holPull x).obj K) ∨
    ∃ p ∈ S, pointImage x ∈ compositionPairPoints ρ P a N N' p.1 p.2 ∧
      ((Q.holPull x).obj K).obj.IsGE (p.1 P.twoRho + p.2 P.twoRho +
        jetsDimension k H (2 * a) + jetsDimension k H (2 * (a + N)))

end Variety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H) {a N N' : ℕ}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k}
  {S : Finset ((X →+ ℤ) × (X →+ ℤ))} (hS : ∀ p ∈ S, P.IsDominant p.1 ∧ P.IsDominant p.2)
  {K : Hol.{w} (compositionPairs ρ a (a + N) (a + N + N'))}

include hG hS

omit hS [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- The composite of a pair of graphs of loops is the graph of their product, in one of the
finitely many strata. -/
theorem exists_stratum_compositionHom (x : point ⟶ compositionPairs ρ a (a + N) (a + N + N'))
    {p : (X →+ ℤ) × (X →+ ℤ)}
    (hx : pointImage x ∈ compositionPairPoints ρ P a N N' p.1 p.2) :
    ∃ ν : X →+ ℤ, (P.IsDominant ν ∧ ρ.IsBounded (N' + N) (P.loopPoint ν)) ∧
      pointImage (x ≫ compositionHom ρ a (a + N) (a + N + N')) ∈
        graphPointsOver ρ a (a + N + N') (N' + N) (P.arcOrbit ν) := by
  obtain ⟨g, h, hg, hh, -, -, he⟩ := hx
  obtain ⟨ν, -, hν, hbd, -, hmem, -, -⟩ := exists_stratum P hG ρ (isBounded_mul ρ hg hh)
  refine ⟨ν, ⟨hν, hbd⟩, prod.lift (graphPoint ρ (a + N) N' g hg) (graphPoint ρ a N h hh) ≫
    graphComp ρ a (a + N) (a + N + N'), g * h, isBounded_mul ρ hg hh, hmem,
    fun j => (Category.assoc _ _ _).trans (graphPoint_graphComp_factor ρ hg hh j), ?_⟩
  exact congrArg (graphComp ρ a (a + N) (a + N + N')).left.base he

/-- **The costalks of the direct image on a stratum.** -/
theorem isGE_pull_push_compositionHom (hK : HasCompositionCostalks ρ P Q S K) {ν : X →+ ℤ}
    (hν : P.IsDominant ν) {δ : ℕ} (hδ : (δ : ℤ) = ν P.twoRho)
    (y : point ⟶ ⟨graphAmbient ρ a (a + N + N'), smoothSeparated_graphAmbient ρ a (a + N + N')⟩)
    (hy : pointImage y ∈ graphPointsOver ρ a (a + N + N') (N' + N) (P.arcOrbit ν)) :
    ((Q.holPull y).obj
        ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K)).obj.IsGE
      ((δ : ℤ) + jetsDimension k H (2 * a) - jetsDimension k H (2 * (a + N))) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨z, γ, hγ, hγν, hz, hzy⟩ := hy
  choose d hd using fun p : S =>
    exists_composition_fibre_bound ρ hG P (hS p.1 p.2).1 (hS p.1 p.2).2 hν a N N'
  let ι := {p : S // (δ : ℤ) + 2 * d p ≤
    p.1.1 P.twoRho + p.1.2 P.twoRho + 2 * jetsDimension k H (2 * (a + N))}
  refine SemismallPush.isGE_pull_push I (compositionHom ρ a (a + N) (a + N + N')) y K
    (ι := ι) (fun p => compositionPairPoints ρ P a N N' p.1.1.1 p.1.1.2) (fun p => d p.1)
    (fun p => p.1.1.1 P.twoRho + p.1.1.2 P.twoRho +
      jetsDimension k H (2 * a) + jetsDimension k H (2 * (a + N))) (fun p => ?_) (fun x hx => ?_)
    fun p => ?_
  · rw [← hzy]
    exact (hd p.1 γ hγ hγν z hz).2
  · rcases hK x with h | ⟨p, hp, hpx, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨⟨p, hp⟩, ?_⟩, hpx, h⟩
      have he : pointImage (x ≫ compositionHom ρ a (a + N) (a + N + N')) =
          z.left.base (IsLocalRing.closedPoint k) := by
        rw [hx, hzy]
      rw [hδ]
      exact (hd ⟨p, hp⟩ γ hγ hγν z hz).1 ⟨pointImage x, hpx, he⟩
  · have := p.2
    omega

/-- **The direct image by the composition of graphs is in degrees at least `-d(b)`.** -/
theorem isGE_push_compositionHom (hK : HasCompositionCostalks ρ P Q S K) :
    ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K).obj.IsGE
      (-(jetsDimension k H (2 * (a + N)) : ℤ)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let A : Set (X →+ ℤ) := {ν | P.IsDominant ν ∧ ρ.IsBounded (N' + N) (P.loopPoint ν)}
  have : Finite A := (finite_strata P hG ρ).to_subtype
  choose δ hδ using fun ν : A => exists_nat_twoRho P hG ν.2.1
  have hL : a + N + N' = a + (N' + N) := by omega
  refine isGE_of_costalk
    (X := ⟨graphAmbient ρ a (a + N + N'), smoothSeparated_graphAmbient ρ a (a + N + N')⟩) Q I
    ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K)
    (fun ν : A => graphPointsOver ρ a (a + N + N') (N' + N) (P.arcOrbit ν.1))
    (fun ν => δ ν + jetsDimension k H (2 * a))
    (fun ν => (δ ν : ℤ) + jetsDimension k H (2 * a) - jetsDimension k H (2 * (a + N)))
    (fun ν => topologicalKrullDim_graphPointsOver_le ρ hG P hL ν.2.1 (hδ ν))
    (fun y => ?_) _ fun ν => by push_cast; omega
  by_cases hy : ∃ ν : A, pointImage y ∈ graphPointsOver ρ a (a + N + N') (N' + N) (P.arcOrbit ν.1)
  · obtain ⟨ν, hν⟩ := hy
    exact Or.inr ⟨ν, hν, isGE_pull_push_compositionHom P hG ρ hS hK ν.2.1 (hδ ν) y hν⟩
  · have hout : ∀ x, x ≫ compositionHom ρ a (a + N) (a + N + N') = y →
        IsZero ((Q.holPull x).obj K) := fun x hx => (hK x).resolve_right fun ⟨p, _, hpx, _⟩ => by
      obtain ⟨ν, hνA, hν⟩ := exists_stratum_compositionHom P hG ρ x hpx
      exact hy ⟨⟨ν, hνA⟩, by rwa [hx] at hν⟩
    have hzero (m : ℤ) : ((Q.holPull y).obj
        ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K)).obj.IsGE m :=
      SemismallPush.isGE_pull_push I _ y K (fun i : PEmpty.{1} => i.elim) (fun i => i.elim)
        (fun i => i.elim) (fun i => i.elim) (fun x hx => Or.inl (hout x hx)) fun i => i.elim
    obtain ⟨b, hb⟩ := ((Q.holPull y).obj
      ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K)).property.1.2
    have := hzero (b + 1)
    exact Or.inl (DerivedCategory.TStructure.t.isZero
      ((Q.holPull y).obj ((Q.holPush (compositionHom ρ a (a + N) (a + N + N'))).obj K)).obj
      b (b + 1) (by omega))

end SatakePackage.LanglandsSatake

end
