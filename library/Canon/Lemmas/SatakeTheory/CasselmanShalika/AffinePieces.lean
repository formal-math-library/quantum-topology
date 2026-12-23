import Canon.Lemmas.SatakeTheory.CasselmanShalika.FirstFactor
import Canon.Lemmas.SatakeTheory.CasselmanShalika.NonDominant
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Residues
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Strata

/-!
# Cohomology of twisted products on affine pieces

The twisted cohomology in the second factor of a twisted product is restricted to an affine piece of
the lattices in the first factor.  Its cohomology on the piece is bounded below by the costalks of
the first factor, and by one degree more if the first factor is constant there and the residues of
the arcs are not.

## Main results

* `SatakeTheory.isGE_push_arcCohomology_of_costalk`: the bound from the costalks.
* `SatakeTheory.isGE_push_arcCohomology_of_constant`: one degree more.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison PositiveGradedBialgebra
  DerivedCategory
open SatakeTheory.OneLabel

namespace SatakeTheory

section Affine

variable {k : Type u} [Field k]

/-- Affine smooth varieties are spectra of smooth algebras. -/
theorem exists_algebraVariety_iso (Y : SmoothVariety k) [IsAffine Y.obj.left] :
    ∃ (R : CommAlgCat.{u} k) (_ : Algebra.Smooth k R), Nonempty (algebraVariety R ≅ Y) := by
  have := Y.property.1
  let ψ : CommRingCat.of k ⟶ Γ(Y.obj.left, ⊤) := Spec.preimage (Y.obj.left.isoSpec.inv ≫ Y.obj.hom)
  have hψ : Spec.map ψ = Y.obj.left.isoSpec.inv ≫ Y.obj.hom := Spec.map_preimage _
  let : Algebra k Γ(Y.obj.left, ⊤) := ψ.hom.toAlgebra
  have hsm : Algebra.Smooth k Γ(Y.obj.left, ⊤) :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u}) (φ := ψ)).1
      (hψ ▸ inferInstance))
  refine ⟨.of k Γ(Y.obj.left, ⊤), hsm, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact Over.isoMk Y.obj.left.isoSpec.symm hψ.symm

variable [CharZero k] [IsAlgClosed k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q)

include I in
/-- Cohomology on isomorphic varieties. -/
theorem nonempty_push_pull_iso_of_iso {Y Z : SmoothVariety k} (e : Z ≅ Y) (K : Hol.{w} Y) :
    Nonempty ((Q.holPush (toPoint Z)).obj ((Q.holPull e.hom).obj K) ≅
      (Q.holPush (toPoint Y)).obj K) := by
  have : IsIso (toSchemeHom e.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have h : IsPullback (toSchemeHom e.hom) (toSchemeHom (toPoint Z)) (toSchemeHom (toPoint Y))
      (toSchemeHom (𝟙 (point (k := k)))) := by
    have : IsIso (toSchemeHom (𝟙 (point (k := k)))) := inferInstanceAs (IsIso (𝟙 _))
    exact IsPullback.of_horiz_isIso
      ⟨congrArg toSchemeHom (hom_ext_point (e.hom ≫ toPoint Y) (toPoint Z ≫ 𝟙 _))⟩
  obtain ⟨b⟩ := I.operations.baseChange e.hom (toPoint Z) (toPoint Y) (𝟙 _) h
  obtain ⟨i⟩ := I.operations.pull_id (point (k := k))
  exact ⟨b.symm.app K ≪≫ i.app _⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Smaller lower bounds. -/
theorem isGE_hol_of_le {Y : SmoothVariety k} {K : Hol.{w} Y} {m n : ℤ} (h : K.obj.IsGE n)
    (hmn : m ≤ n) : K.obj.IsGE m :=
  TStructure.t.isGE_of_ge K.obj m n hmn

omit [IsAlgClosed k] in
/-- Lower bounds of shifted complexes. -/
theorem isGE_hol_shift {Y : SmoothVariety k} {K : Hol.{w} Y} {n : ℤ}
    (h : K.obj.IsGE n) (m : ℤ) : (K⟦m⟧).obj.IsGE (n - m) :=
  @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    (((holonomicComplexes Y.obj).ι.commShiftIso m).app K).symm (n - m)
    (have : TStructure.t.IsGE K.obj n := h
    TStructure.t.isGE_shift K.obj n m (n - m) (by omega))

omit [IsAlgClosed k] in
/-- Lower bounds for the cohomology of a shifted complex. -/
theorem isGE_push_of_iso_shift {Y : SmoothVariety k} {K L : Hol.{w} Y} {m n : ℤ} (i : K ≅ L⟦m⟧)
    (h : ((Q.holPush (toPoint Y)).obj L).obj.IsGE n) :
    ((Q.holPush (toPoint Y)).obj K).obj.IsGE (n - m) :=
  isGE_of_hol_iso (((Q.holPush (toPoint Y)).commShiftIso m).symm.app L ≪≫
    (Q.holPush (toPoint Y)).mapIso i.symm) (isGE_hol_shift h m)

end Affine

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_algebraVariety

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.Smooth k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) (E : ExponentialTwists Q)
  {ρ : MatrixRealisation k H} {A R : CommAlgCat.{u} k} {l μ : X →+ ℤ} {a N : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries A)} (hu : IsUniversalArc P.radicalGrading l u)
  {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1)
  (hl : P.IsDominant l) [Algebra.Smooth k A] [Algebra.Smooth k R]
  (h₀ : HasLevel ρ (a + N) (P.movedArc l 0 u))
  (hμ : ∀ (S : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries S)),
    HasLevel ρ a (P.movedArc l μ n))
  {V : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hV : IsHolonomicDModule V)
  (hV₀ : IsZeroOn V ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)
  {W : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hW : IsHolonomicDModule W)
  (hinv : IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) W)
  (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj V).obj W))
  {c : PairChart ρ a N} (hc : c.IsProductChart) {n : Points k (H ⧸ P.radical) (PowerSeries R)}
  (hg : HasLevel ρ N (P.movedArc (l + μ) (-μ) n)) (t : algebraVariety R ⟶ c.baseVariety)
  (ht : t.hom ≫ c.lattice = loopPointOver (hg.mono (Nat.le_add_left N a)))
  {y : algebraVariety R ⟶ ambientVariety ρ (a + N)}
  (hy : y.hom = loopPointOver (hg.mono (Nat.le_add_left N a))) {b : ℤ}
  (hb : ((coefficient E (BorelTorus.arcResidue f l u) (hμ A u)).obj
    (moduleComplex (ambientVariety ρ a) hW)).obj.IsGE b)

include hH hu hf hl hV₀ hinv I hc ht hy hb in
/-- **Cohomology on a piece** from the costalks of the first factor. -/
theorem isGE_push_arcCohomology_of_costalk {d : ℕ}
    (hd : topologicalKrullDim (algebraVariety R).obj.left ≤ d) {m : ℤ}
    (hm : ∀ s : point ⟶ algebraVariety R,
      ((Q.holPull (s ≫ y)).obj (moduleComplex (ambientVariety ρ (a + N)) hV)).obj.IsGE m) :
    ((Q.holPush (toPoint (algebraVariety R))).obj ((Q.holPull y).obj
      ((arcCohomology E f h₀).obj (pairComplex hE)))).obj.IsGE (m + b - 2 * d) := by
  refine isGE_push_point_of_costalk Q I _ (fun _ : Unit => Set.univ) (fun _ => d) (fun _ => m + b)
    (fun _ => ?_) (fun s => Or.inr ⟨(), trivial, ?_⟩) _ fun _ => le_rfl
  · rw [closure_univ]
    exact ((Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq).le.trans hd
  · obtain ⟨g⟩ := Q.nonempty_holPullComp s y
    exact isGE_of_hol_iso (g.symm.app _)
      (isGE_holPull_arcCohomology hH I E hu hf hl h₀ hμ hV hV₀ hW hinv hE hc hg t ht hy s (hm s) hb)

include hH hu hf hl hV₀ hinv I hc ht hy hb in
/-- **Cohomology on a piece** where the first factor is constant and the residues are not. -/
theorem isGE_push_arcCohomology_of_constant [IrreducibleSpace (algebraVariety A).obj.left]
    [IrreducibleSpace (algebraVariety R).obj.left] {d : ℕ}
    [SmoothOfRelativeDimension d (algebraVariety R).obj.hom]
    (hF : BorelTorus.arcResidue f l n ∉ Set.range (algebraMap k R)) {r : ℤ}
    (he : ∀ (e : ℕ) (T : SmoothVariety k) [SmoothOfRelativeDimension e (toSchemeHom (toPoint T))]
      (s : T ⟶ algebraVariety R),
      Nonempty (((Q.holPull (s ≫ y)).obj (moduleComplex (ambientVariety ρ (a + N)) hV)).obj ≅
        (singleFunctor _ (r - e)).obj (structureModule T.obj))) :
    ((Q.holPush (toPoint (algebraVariety R))).obj ((Q.holPull y).obj
      ((arcCohomology E f h₀).obj (pairComplex hE)))).obj.IsGE (r + b - 2 * d + 1) := by
  obtain ⟨m, hm⟩ := exists_smoothOfRelativeDimension_hom (algebraVariety A).obj
  have : SmoothOfRelativeDimension (m + d)
      (toSchemeHom (toPoint (algebraVariety (algebraTensor A R)))) := by
    have h₁ := smoothOfRelativeDimension_toPoint (algebraVariety A) m
    have h₂ := smoothOfRelativeDimension_toPoint (algebraVariety R) d
    have h₃ := (smoothOfRelativeDimension_isStableUnderBaseChange (n := m)).of_isPullback
      (isPullback_algebraTensor A R).flip h₁
    rw [← ProperComparison.eq_toPoint (algebraVarietyMap (tensorInr A R) ≫ toPoint _)]
    exact smoothOfRelativeDimension_comp m d _ _
  have hty : (algebraVarietyMap (tensorInr A R) ≫ t) ≫ ObjectProperty.homMk c.lattice =
      algebraVarietyMap (tensorInr A R) ≫ y := by
    rw [Category.assoc, show t ≫ ObjectProperty.homMk c.lattice = y from
      ObjectProperty.hom_ext _ (ht.trans hy.symm)]
  obtain ⟨e⟩ := he (m + d) (algebraVariety (algebraTensor A R))
    (algebraVarietyMap (tensorInr A R))
  rw [← hty] at e
  obtain ⟨i⟩ := nonempty_holPull_arcCohomology_iso (d := m + d) hH I E hu hf hl h₀ hμ hV hV₀ hW hinv
    hE hc hg t ht e
  obtain rfl : y = ObjectProperty.homMk (loopPointOver (hg.mono (Nat.le_add_left N a))) :=
    ObjectProperty.hom_ext _ hy
  have h := isGE_push_of_iso_shift i
    (isGE_push_twist_pull_point (d := d) E (algebraFunction_notMem_range hF) hb)
  rwa [show r + b - 2 * d + 1 = b - 2 * d + 1 - -(r - (m + d : ℕ) + (m + d : ℕ)) by ring]

end SatakeTheory

end
