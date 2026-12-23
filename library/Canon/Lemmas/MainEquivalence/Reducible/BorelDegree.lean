import Canon.Lemmas.MainEquivalence.Reducible.ReductionDegree
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.MainEquivalence.BorelDegree
import Canon.MainEquivalence.LeviBundle

/-!
# Borel and Levi reductions of large degree

A bundle that is induced from a bundle for a Levi subgroup of large degree has no reduction to the
Borel subgroup with small degrees.

## Main result

* `MainEquivalence.subsingleton_of_hasBorelDegree`: the statement for families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus SatakeTheory.Parabolic
  SatakeTheory.MainEquivalence PositiveGradedBialgebra LanglandsSpectral LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped TensorProduct

namespace MainEquivalence

/-- Maps of torsors along a homomorphism have inverse images. -/
theorem exists_lift_of_mapOver {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G'] {γ : G' ⟶ G}
    {Y Y' : Over S} {u : Y' ⟶ Y} {E : SchemeTorsor G Y} {E' : SchemeTorsor G Y'}
    (m : MapOver u E' E) {B : SchemeTorsor G' Y} {B' : SchemeTorsor G' Y'} (m' : MapOver u B' B)
    {j : B.tot ⟶ E.tot} (hj : j ≫ E.proj = B.proj)
    (hj' : B.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ γ) ≫ E.act) :
    ∃ j' : B'.tot ⟶ E'.tot, j' ≫ m.hom = m'.hom ≫ j ∧ j' ≫ E'.proj = B'.proj ∧
      B'.act ≫ j' = lift (fst _ _ ≫ j') (snd _ _ ≫ γ) ≫ E'.act := by
  let j' := m.isPullback.lift (m'.hom ≫ j) B'.proj (by rw [Category.assoc, hj, m'.isPullback.w])
  have h₁ : j' ≫ m.hom = m'.hom ≫ j := m.isPullback.lift_fst _ _ _
  have h₂ : j' ≫ E'.proj = B'.proj := m.isPullback.lift_snd _ _ _
  refine ⟨j', h₁, h₂, m.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, Category.assoc, m.act_hom, reassoc_of% m'.act_hom, hj',
      comp_lift_assoc, comp_lift_assoc]
    simp [h₁]
  · rw [Category.assoc, h₂, Category.assoc, E'.act_proj, B'.act_proj, lift_fst_assoc,
      Category.assoc, h₂]

/-- The degree of the line of a representation on the inverse image of a bundle. -/
theorem hasFibreDegree_of_mapOver {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    {X S S' : Over (Spec (CommRingCat.of k))} {s : S' ⟶ S}
    {Q' : SchemeTorsor ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
    {Q : SchemeTorsor ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (m : MapOver (X ◁ s) Q' Q) {W : FDComod.{u, u} k L} {q : ℤ}
    (h : HasFibreDegree (Q.associatedBundle W) q) : HasFibreDegree (Q'.associatedBundle W) q :=
  fun K _ b t => by
    have := isIso_pullbackComparison m W
    exact (h.pullback s K b t).of_iso ((Scheme.Modules.pullback _).mapIso
      (asIso (pullbackComparison m W)))

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- A bundle induced in two steps: the first bundle gives reductions of its base changes. -/
theorem exists_map_of_inducedFunctor {R : Type u} [CommRing R] {X G G₁ G₂ : Over (Spec (.of R))}
    [GrpObj G] [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁} {π₂ : G₁ ⟶ G₂} [IsMonHom π₁] [IsMonHom π₂]
    [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] [IsAffineHom G₂.hom]
    [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom] {Q : BunPoint X G} {y : BunPoint X G₂}
    (g : (inducedFunctor X π₂).obj ((inducedFunctor X π₁).obj Q) ⟶ y) :
    ∃ (s : (algSpec (.of R)).obj (op y.algebra) ⟶ (algSpec (.of R)).obj (op Q.algebra))
      (i : (Q.torsor.pullback (X ◁ s)).tot ⟶ y.torsor.tot),
        i ≫ y.torsor.proj = (Q.torsor.pullback (X ◁ s)).proj ∧
          (Q.torsor.pullback (X ◁ s)).act ≫ i =
            lift (fst _ _ ≫ i) (snd _ _ ≫ π₁ ≫ π₂) ≫ y.torsor.act :=
  let ⟨i, _, h⟩ := exists_lift_of_mapOver g.torsor (MapOver.ofPullback Q.torsor _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toInducedAlong_proj _ _)).trans
      (toInducedAlong_proj _ _))) (SatakeTheory.Tori.act_toInducedAlong_toInducedAlong _ _ _)
  ⟨_, i, h⟩

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}

/-- Base changes keep the degrees of a Borel reduction. -/
theorem HasBorelDegree.of_hom (hH : IsReductive k H) {P : BorelTorus k H Λ}
    {E y : BunPoint X P.ambientGroup} {d : Λ →+ ℤ} (hE : HasBorelDegree P E d) (f : E ⟶ y) :
    HasBorelDegree P y d := by
  classical
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := hE
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  obtain ⟨j', -, hj₁, hj₂⟩ := exists_lift_of_mapOver f.torsor (MapOver.ofPullback B _)
    (hj.comp_proj.trans (Category.comp_id _)) hj.equivariant
  obtain ⟨t', -, ht₁, ht₂⟩ := exists_lift_of_mapOver (MapOver.ofPullback F _)
    (MapOver.ofPullback B (X ◁ (algSpec (CommRingCat.of k)).map f.map.op))
    (ht'.1.trans (Category.comp_id _)) ht'.2
  exact ⟨_, _, j', t', ⟨hj₁.trans (Category.comp_id _).symm, hj₂⟩,
    (inducesTorusTorsor_iff hinj hρ).2 ⟨ht₁.trans (Category.comp_id _).symm, ht₂⟩,
      fun χ => hasFibreDegree_of_mapOver (.ofPullback _ _) (hF χ)⟩

/-- **Borel and Levi reductions**: a bundle from a Levi bundle of large degree has no reduction to
the Borel subgroup of small degrees. -/
theorem subsingleton_of_hasBorelDegree [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l) {r : ℕ} (V : WeightRep P.torus r)
    (e : ℤ)
    {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction P.torus) l)} (hW₁ : Module.finrank k W = 1)
    (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _
      ((Matrix.of V.c).toSquareBlockProp fun i => l (V.χ i) < e).det)
    {E : BunPoint X P.ambientGroup} {d : Λ →+ ℤ} (hE : HasBorelDegree P E d)
    (hd : ∀ α ∈ P.positiveRoots, 0 < l α → d α ≤ 0)
    {Q : BunPoint X (leviGroup (innerAction P.torus) l)} {q : ℤ}
    (hq : HasFibreDegree (Q.torsor.associatedBundle W) q)
    (hdq : ∑ i with l (V.χ i) < e, d (V.χ i) < q) {y : BunPoint X P.ambientGroup} (f : E ⟶ y)
    (g : leviBundle Q ⟶ y) : Subsingleton y.algebra := by
  classical
  by_contra hy
  have : Nontrivial y.algebra := not_subsingleton_iff_nontrivial.1 hy
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := hE.of_hom hH f
  obtain ⟨s, i, hi₁, hi₂⟩ := exists_map_of_inducedFunctor g
  obtain ⟨I, -, hI, hqI⟩ := exists_finset_degree_le hH P hl V e hW₁ hW hj ht hi₁ hi₂ hF
    (hasFibreDegree_of_mapOver (.ofPullback _ _) hq)
  have hle : d (∑ i ∈ I, V.χ i - ∑ i with l (V.χ i) < e, V.χ i) ≤ 0 :=
    AddSubmonoid.closure_induction (motive := fun x _ => d x ≤ 0) (fun α hα => hd α hα.1 hα.2)
      (map_zero d).le (fun x y _ _ hx hy => (map_add d x y).le.trans (add_nonpos hx hy)) hI
  rw [map_sub, map_sum, map_sum] at hle
  omega

end MainEquivalence

end
