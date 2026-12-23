import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.RunScalar

/-!
# The determinant line of a commutative group has ratios

For a commutative group the determinant line is trivial and the relative determinant of every run
is the algebra.  So a map between the values of the line and an element of a relative determinant
are both scalars, and equal scalars correspond.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main definitions

* `SatakeTheory.Tori.lineScalar`: the scalar of a map between the values of a trivial line.

## Main results

* `SatakeTheory.Tori.exists_runScalar_eq`: maps of equal scalars identify the ratios.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace SatakeTheory.Tori

/-- The semilinear map with given scalars to a module that is the ring. -/
def scalarMap {R S M N : Type u} [CommRing R] [CommRing S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] (σ : R →+* S) {s : N →ₗ[S] S} (hs : Function.Bijective s)
    (l : M →ₗ[R] R) : M →ₛₗ[σ] N :=
  (LinearEquiv.ofBijective s hs).symm.toLinearMap.comp (σ.toSemilinearMap.comp l)

/-- It has these scalars. -/
theorem apply_scalarMap {R S M N : Type u} [CommRing R] [CommRing S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] (σ : R →+* S) {s : N →ₗ[S] S} (hs : Function.Bijective s)
    (l : M →ₗ[R] R) (a : M) : s (scalarMap σ hs l a) = σ (l a) :=
  LinearEquiv.apply_ofBijective_symm_apply s (h := hs) _

/-- Corresponding maps between the values of a trivial line have corresponding scalars. -/
theorem symm_apply_of_carries {k : Type u} [CommRing k] {Z : DerivedGeometry.ClassicalPrestack k}
    {L : StackLine Z} (e : StackLine.Iso (StackLine.trivial Z) L) {P P' Q Q' : Z.obj} {φ : P ⟶ Q}
    {ψ : P' ⟶ Q'} {a : L.module P → L.module P'} {b : L.module Q → L.module Q'}
    (h : L.Carries φ ψ a b) : (e.app Q').symm (b (e.app Q (1 : Z.p.obj Q))) =
      (Z.p.map ψ).hom ((e.app P').symm (a (e.app P (1 : Z.p.obj P)))) := by
  have h₁ : e.app Q (1 : Z.p.obj Q) = L.map φ (e.app P (1 : Z.p.obj P)) :=
    (congrArg (e.app Q) (map_one (Z.p.map φ).hom).symm).trans (e.naturality φ _)
  have h₂ := e.naturality ψ ((e.app P').symm (a (e.app P (1 : Z.p.obj P))))
  rw [LinearEquiv.apply_symm_apply, ← h, ← h₁] at h₂
  exact (congrArg (e.app Q').symm h₂.symm).trans ((e.app Q').symm_apply_apply _)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Line

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The scalar of a map between the values of a trivial line. -/
def lineScalar (f : CrossChain A B) {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {hn' : n'.punctured = ∅} : f.LineRatio L n n' hn hn' →ₗ[A.algebra] A.algebra where
  toFun a := (e.app (f.cutPoint n' hn')).symm (a (e.app (f.cutPoint n hn) (1 : A.algebra)))
  map_add' _ _ := map_add (e.app (f.cutPoint n' hn')).symm _ _
  map_smul' c _ := (e.app (f.cutPoint n' hn')).symm.map_smul c _

omit [Algebra.FiniteType k H] in
/-- Some map has scalar one. -/
theorem exists_lineScalar_eq_one (f : CrossChain A B) {n n' : ChainNode B.chain.operation}
    {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} :
    ∃ a : f.LineRatio L n n' hn hn', lineScalar e f a = 1 :=
  ⟨{ toFun := fun x => e.app (f.cutPoint n' hn') ((e.app (f.cutPoint n hn)).symm x)
     map_add' := fun x y => (congrArg _ (map_add (e.app (f.cutPoint n hn)).symm x y)).trans
      (map_add (e.app (f.cutPoint n' hn')) _ _)
     map_smul' := fun c x => (congrArg _ ((e.app (f.cutPoint n hn)).symm.map_smul c x)).trans
      ((e.app (f.cutPoint n' hn')).map_smul c _) },
    ((e.app (f.cutPoint n' hn')).symm_apply_apply _).trans
      ((e.app (f.cutPoint n hn)).symm_apply_apply _)⟩

omit [Algebra.FiniteType k H] in
/-- Composing multiplies scalars. -/
theorem lineScalar_comp (f : CrossChain A B) {n n' n'' : ChainNode B.chain.operation}
    {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} {hn'' : n''.punctured = ∅}
    (a : f.LineRatio L n n' hn hn') (b : f.LineRatio L n' n'' hn' hn'') :
    lineScalar e f (b ∘ₗ a) = lineScalar e f a * lineScalar e f b := by
  have h : a (e.app (f.cutPoint n hn) (1 : A.algebra)) =
      lineScalar e f a • (show f.cutLine L n' hn' from e.app (f.cutPoint n' hn') (1 : A.algebra)) :=
    ((e.app (f.cutPoint n' hn')).apply_symm_apply _).symm.trans
      ((congrArg (e.app (f.cutPoint n' hn')) (mul_one (lineScalar e f a)).symm).trans
        ((e.app (f.cutPoint n' hn')).map_smul (lineScalar e f a) (1 : A.algebra)))
  exact (congrArg (fun x => (e.app (f.cutPoint n'' hn'')).symm (b x)) h).trans
    ((congrArg (e.app (f.cutPoint n'' hn'')).symm (b.map_smul _ _)).trans
      ((e.app (f.cutPoint n'' hn'')).symm.map_smul (lineScalar e f a) _))

end Line

variable [Coalgebra.IsCocomm k H] [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (hH : IsReductive k H) (e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)

include hH

/-- **Maps of equal scalars identify the ratios** of a trivial line with the relative determinants. -/
theorem exists_runScalar_eq : ∃ χ : RatioFamily.{u, w} L,
    ∀ {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
      (f : CrossChain A B) (D : RootSet B.chain.operation)
      (a : f.LineRatio L D.before D.after rfl rfl),
        runScalar B.chain D (χ f D a) = f.map.hom (lineScalar e f a) := by
  choose χ hχ using fun (A : GlobalChain.{u, w} X (hopfGroup k H))
      (B : ColourChain.{u, w} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation) =>
    (⟨scalarMap f.map.hom.toRingHom (runScalar_bijective hH (A := B.chain) D) (lineScalar e f),
      apply_scalarMap f.map.hom.toRingHom (runScalar_bijective hH (A := B.chain) D)
        (lineScalar e f)⟩ :
      ∃ r : f.RatioMap L D, ∀ a, runScalar B.chain D (r a) = f.map.hom (lineScalar e f a))
  refine ⟨⟨fun f D => χ _ _ f D, ?_, ?_, ?_, ?_⟩, fun f D => hχ _ _ f D⟩
  · intro A B f D
    obtain ⟨a, ha⟩ := exists_lineScalar_eq_one e f (hn := rfl) (hn' := rfl) (n := D.before)
      (n' := D.after)
    refine Submodule.eq_top_iff'.2 fun z => ?_
    have hz : z = runScalar B.chain D z • χ A B f D a := (runScalar_bijective hH D).1 (by
      rw [map_smul, hχ, ha, map_one, smul_eq_mul, mul_one])
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · exact fun f g D a b hab => (runScalar_bijective hH D).1 (by
      rw [hχ, hχ]
      exact (congrArg f.map.hom (symm_apply_of_carries e hab)).symm)
  · intro A B B' f h D D' hD a a' haa z
    obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH (ColourChain.Hom.chain h) hD
    have h₁ := runScalar_of_isRunPushed hH (ColourChain.Hom.chain h) hD
      ((hp (χ A B f D a) _).2 rfl)
    have h₂ : lineScalar e (f.postcomp h) a' = lineScalar e f a := symm_apply_of_carries e haa
    have h₃ : p (χ A B f D a) = χ A B' (f.postcomp h) D' a' := (runScalar_bijective hH D').1 (by
      rw [h₁, hχ, hχ, h₂]
      rfl)
    exact (hp _ _).trans (by rw [h₃])
  · intro A B f D₁ D₂ D₃ h a₀ b₀ a b ha hb
    have h₁ : lineScalar e f a = lineScalar e f a₀ := symm_apply_of_carries e ha
    have h₂ : lineScalar e f b = lineScalar e f b₀ := symm_apply_of_carries e hb
    exact isRunComposite_of_runScalar_eq_mul hH h (by
      rw [hχ, hχ, hχ, h₁, h₂]
      exact (congrArg f.map.hom (lineScalar_comp e f a₀ b₀)).trans (map_mul f.map.hom _ _))

end SatakeTheory.Tori

end
