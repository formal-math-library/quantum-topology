import Canon.Lemmas.SatakeTheory.Tori.DetRatio.Exists
import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial

/-!
# Vectors of roots that square to a trivialisation

Let a chain on the curve have roots of a trivialised line at its cuts, with vectors that square to
the trivialisation.  Then the ratio of the roots at two cuts has a map that keeps the vectors, and a
map to a chain on discs takes it to vectors of the roots of runs.

## Main definitions and results

* `SatakeTheory.Tori.IsTrivialVector`: the vectors.
* `SatakeTheory.Tori.runVector`: their images in the roots of runs, with their naturality.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.Tori

/-- A vector on which a form has value one is a basis of an invertible module. -/
theorem existsUnique_map_of_form {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M]
    [Module R M] [Module.Invertible R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] R) {m : M}
    (hg : g m = 1) (n : N) : ∃! v : M →ₗ[R] N, v m = n := by
  have hb := Module.Invertible.bijective_of_surjective (f := g) fun r => ⟨r • m, by
    rw [map_smul, hg, smul_eq_mul, mul_one]⟩
  have hm (x : M) : g x • m = x := hb.1 (by rw [map_smul, hg, smul_eq_mul, mul_one])
  refine ⟨g.smulRight n, (congrArg (· • n) hg).trans (one_smul R n), fun v hv =>
    LinearMap.ext fun x => ?_⟩
  rw [LinearMap.smulRight_apply, ← hv, ← map_smul, hm]

/-- A map commutes with bilinear forms when it does at a basis of an invertible module. -/
theorem apply_form_eq_of_form {R : Type u} [CommRing R] {M M' N N' : Type u} [AddCommGroup M]
    [Module R M] [Module.Invertible R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N]
    [Module R N] [AddCommGroup N'] [Module R N'] (g : M →ₗ[R] R) {m : M} (hg : g m = 1)
    {p : M →ₗ[R] M →ₗ[R] N} {q : M' →ₗ[R] M' →ₗ[R] N'} {v : M →ₗ[R] M'} {w : N →ₗ[R] N'}
    (h : w (p m m) = q (v m) (v m)) (x y : M) : w (p x y) = q (v x) (v y) := by
  have h' : p.compr₂ w = q.compl₁₂ v v :=
    (existsUnique_map_of_form g hg (q.compl₁₂ v v m)).unique
      ((existsUnique_map_of_form g hg (q (v m) (v m))).unique h rfl) rfl
  exact LinearMap.congr_fun₂ h' x y

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {A A' : RootedGlobalChain.{u, w} L}

/-- Vectors of the roots at the cuts that square to the trivialisation. -/
def IsTrivialVector (o : ∀ c, A.rootModule c) : Prop :=
  ∀ c, A.square c (o c) (o c) = trivialisingVector t (A.chain.cutBundle c.1 c.2)

variable {t} {o : ∀ c, A.rootModule c} (ho : IsTrivialVector t o)

include ho in
omit [Algebra.FiniteType k H] in
/-- A form with value one at the vector. -/
theorem IsTrivialVector.exists_form (c : GlobalCut A.chain.operation) :
    ∃ g : A.rootModule c →ₗ[A.chain.algebra] A.chain.algebra, g (o c) = 1 :=
  ⟨(trivialisationAt t (A.chain.cutBundle c.1 c.2)).symm.toLinearMap ∘ₗ (A.square c).flip (o c),
    (congrArg (trivialisationAt t _).symm (ho c)).trans
      ((trivialisationAt t _).symm_apply_apply _)⟩

include ho in
omit [Algebra.FiniteType k H] in
/-- **One map of the roots at two cuts keeps the vectors.** -/
theorem IsTrivialVector.existsUnique_ratio (c c' : GlobalCut A.chain.operation) :
    ∃! v : A.rootModule c →ₗ[A.chain.algebra] A.rootModule c', v (o c) = o c' := by
  obtain ⟨g, hg⟩ := ho.exists_form c
  exact existsUnique_map_of_form g hg _

variable {B B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A.chain B)
  (D : RootSet B.chain.operation)

/-- The ratio of roots that keeps the vectors. -/
def unitRatio : f.RootRatio D :=
  (ho.existsUnique_ratio (f.cutBefore D) (f.cutAfter D)).choose

omit [Algebra.FiniteType k H] in
theorem unitRatio_apply : unitRatio ho f D (o _) = o _ :=
  (ho.existsUnique_ratio (f.cutBefore D) (f.cutAfter D)).choose_spec.1

omit [Algebra.FiniteType k H] in
theorem eq_unitRatio {v : f.RootRatio D} (h : v (o _) = o _) : v = unitRatio ho f D :=
  (ho.existsUnique_ratio (f.cutBefore D) (f.cutAfter D)).choose_spec.2 v h

omit [Algebra.FiniteType k H] in
/-- A map of scalar one keeps the trivialisation. -/
theorem apply_trivialisingVector {f : CrossChain A.chain B} {n n' : ChainNode B.chain.operation}
    {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} {a : f.LineRatio L n n' hn hn'}
    (h : lineScalar t f a = 1) :
    a (trivialisingVector t (f.cutPoint n hn)) = trivialisingVector t (f.cutPoint n' hn') :=
  (LinearEquiv.symm_apply_eq (t.app (f.cutPoint n' hn'))).1 h

omit [Algebra.FiniteType k H] in
/-- Its square has scalar one. -/
theorem exists_isRatioProduct_unitRatio : ∃ w : f.LineRatio L D.before D.after rfl rfl,
    f.IsRatioProduct D (unitRatio ho f D) (unitRatio ho f D) w ∧ lineScalar t f w = 1 := by
  obtain ⟨w, hw⟩ := exists_lineScalar_eq_one t f (hn := rfl) (hn' := rfl) (n := D.before)
    (n' := D.after)
  obtain ⟨g, hg⟩ := ho.exists_form (f.cutBefore D)
  let w' : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := w
  have hw' : w' (trivialisingVector t (A.chain.cutBundle (f.cutBefore D).1 (f.cutBefore D).2)) =
      trivialisingVector t (A.chain.cutBundle (f.cutAfter D).1 (f.cutAfter D).2) := by
    exact apply_trivialisingVector hw
  refine ⟨w, ?_, hw⟩
  have h : w' (A.square (f.cutBefore D) (o _) (o _)) =
      A.square (f.cutAfter D) (unitRatio ho f D (o _)) (unitRatio ho f D (o _)) := by
    rw [unitRatio_apply, ho, ho]
    exact hw'
  exact apply_form_eq_of_form (M := A.rootModule (f.cutBefore D))
    (M' := A.rootModule (f.cutAfter D)) (N := A.lineModule (f.cutBefore D))
    (N' := A.lineModule (f.cutAfter D)) g hg (p := A.square (f.cutBefore D))
    (q := A.square (f.cutAfter D)) h

section Run

variable {χ : RatioFamily.{u, w} L} {B B' : RootedColourChain.{u, w} k H X}
  (x : RootedCrossChain χ A B)

/-- **The vector of the root of a run.** -/
def runVector (D : RootSet B.colourChain.chain.operation) : B.rootModule D :=
  x.root D (unitRatio ho x.chain D)

/-- Its square has scalar one. -/
theorem runScalar_square_runVector [Coalgebra.IsCocomm k H]
    (hχt : ∀ {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
      (f : CrossChain A B) (D : RootSet B.chain.operation)
      (a : f.LineRatio L D.before D.after rfl rfl),
        runScalar B.chain D (χ f D a) = f.map.hom (lineScalar t f a))
    (D : RootSet B.colourChain.chain.operation) :
    runScalar B.colourChain.chain D (B.square D (runVector ho x D ⊗ₜ runVector ho x D)) = 1 := by
  obtain ⟨w, hw, hw'⟩ := exists_isRatioProduct_unitRatio ho x.chain D
  refine (congrArg (runScalar B.colourChain.chain D) (x.root_square D _ _ w hw)).trans ?_
  rw [hχt, hw', map_one]

/-- It is kept by maps of chains on discs. -/
theorem runVector_postcomp (hχ : IsDetRatio χ) (h : B ⟶ B')
    {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain) D D') :
    runVector ho (x.postcomp hχ h) D' =
      RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) hD (runVector ho x D) := by
  refine (x.postcomp_root hχ h hD _).trans (congrArg _ (congrArg (x.root D) ?_))
  refine eq_unitRatio ho x.chain D ?_
  have hc : ∀ {c c' : GlobalCut A.chain.operation} (e : c = c'), A.rootCast e (o c) = o c' := by
    rintro c _ rfl
    rfl
  rw [CrossChain.pullRatio_apply, hc, unitRatio_apply, hc]

variable {o' : ∀ c, A'.rootModule c} (ho' : IsTrivialVector t o')

/-- It is kept by maps of chains on the curve that keep the vectors at the cuts. -/
theorem runVector_precomp (hχ : IsDetRatio χ) (g : A' ⟶ A)
    (hg : ∀ {D : GlobalCut A'.chain.operation} {c : GlobalCut A.chain.operation}
      (e : D = c.lift g.chain.operation), g.rootMap e (o' D) = o c)
    (D : RootSet B.colourChain.chain.operation) :
    runVector ho' (x.precomp g hχ) D = runVector ho x D := by
  refine (x.precomp_root g hχ D _).trans (congrArg (x.root D) ?_)
  refine eq_unitRatio ho x.chain D ?_
  rw [← hg (x.chain.cutBefore_precomp g D), CrossChain.transferRatio_apply, unitRatio_apply, hg]

end Run

end SatakeTheory.Tori
