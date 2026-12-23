import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Covectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.CompatibleModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IsolatedModifications

/-!
# Compatible points of isolated modifications

A covector of the parameters of a versal bundle may be that of a modification which is singled out
by its Higgs field.  Then all modifications with a compatible covector at the source have the same
lattice.

## Main results

* `SatakeTheory.HeckeSlices.latticePoint_eq_iff`: lattices are constant exactly for modifications of
  constant class.
* `SatakeTheory.HeckeSlices.HasExtendedValues.image_support_subset`: the lattices of the compatible
  modifications.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms SatakeTheory.OpenWindow
open scoped LaurentSeries

namespace SatakeTheory.HeckeSlices

section Constant

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {B C : CommAlgCat.{u} k}

/-- A loop over the ground field is constant. -/
theorem pointsMap_ofId (f : B ⟶ C) (g₀ : LoopGroup k H k) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k B)) g₀) =
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k C)) g₀ := by
  let u (A : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have hu : u C = u B ≫ f := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  change (loopGroupPresheaf k H).map f ((loopGroupPresheaf k H).map (u B) g₀) =
    (loopGroupPresheaf k H).map (u C) g₀
  rw [hu, Functor.map_comp]
  rfl

/-- A class over the ground field is constant. -/
theorem map_loopTorsorClass_ofId [Algebra.FinitePresentation k H] (f : B ⟶ C)
    (g₀ : LoopGroup k H k) :
    (torsorGrassmannian (hopfGroup k H)).map f (loopTorsorClass k H B
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k B)) g₀)) =
    (torsorGrassmannian (hopfGroup k H)).map (CommAlgCat.ofHom (Algebra.ofId k C))
      (loopTorsorClass k H (.of k k) g₀) := by
  rw [OneLabel.map_loopTorsorClass, pointsMap_ofId, OneLabel.map_loopTorsorClass]
  rfl

end Constant

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} {L : StackLine (bunStack X (hopfGroup k H))}

omit [IsClosedImmersion i.left] in
/-- The lattice of a modification is that of a loop. -/
theorem exists_windowPoint_eq (z : (typedSlice σ i U).obj) :
    ∃ (γ : LoopGroup k H (Hecke.heckePt z.obj).algebra) (hγ : HasLevel ρ N γ),
      modificationClass σ (Hecke.modification z.obj) = loopTorsorClass k H _ γ ∧
        windowPoint hγ = (latticePoint σ i U z ≫ openPartι U ≫ i).left := by
  obtain ⟨γ, hγ, h⟩ := z.property.choose
  refine ⟨γ, hγ, h.symm, ?_⟩
  rw [latticePoint_comp]
  exact (classWindow_left _ hγ h).symm

/-- Lattices are constant exactly for modifications of constant class. -/
theorem latticePoint_eq_iff {z : (typedSlice σ i U).obj} {g₀ : LoopGroup k H k}
    {h₀ : IsLoopClass ρ N (loopTorsorClass k H (.of k k) g₀)} {y₀ : testScheme (.of k k) ⟶ Γ}
    (hy₀ : y₀ ≫ i = classWindow h₀) :
    latticePoint σ i U z ≫ openPartι U =
      testHom (CommAlgCat.ofHom (Algebra.ofId k (Hecke.heckePt z.obj).algebra)) ≫ y₀ ↔
    modificationClass σ (Hecke.modification z.obj) =
      (torsorGrassmannian (hopfGroup k H)).map (CommAlgCat.ofHom (Algebra.ofId k _))
        (loopTorsorClass k H (.of k k) g₀) := by
  have : Mono i := Over.mono_of_mono_left _
  rw [← cancel_mono i, Category.assoc, latticePoint_comp, Category.assoc, hy₀]
  have h := map_classWindow h₀ (CommAlgCat.ofHom (Algebra.ofId k (Hecke.heckePt z.obj).algebra))
  exact ⟨fun h' ↦ (classWindow_eq_iff z.property.choose (h₀.map _)).1 (h'.trans h),
    fun h' ↦ ((classWindow_eq_iff z.property.choose (h₀.map _)).2 h').trans h.symm⟩

/-- The parameters of a modification with a root. -/
theorem testHom_modification_map (w : (typedRoots σ i U L).obj) :
    testHom (CommAlgCat.ofHom (Hecke.modification w.point.obj).map) =
      ((typedBase σ i U L).obj w).2 := by
  have h : (prod.lift (testHom (Hecke.paramHom w.point.obj)) (latticePoint σ i U w.point) ≫
      prod.map (𝟙 _) (openPartι U)) ≫ prod.fst = testHom (Hecke.paramHom w.point.obj) := by
    rw [prod.lift_map, prod.lift_fst, Category.comp_id]
  exact h.symm

/-- The support of the lattice of a modification with a root. -/
theorem image_support_typedKind_subset (w : (typedRoots σ i U L).obj) {B : CommAlgCat.{u} k}
    {y₀ : testScheme B ⟶ Γ} {q : testScheme (Hecke.heckePt w.point.obj).algebra ⟶ testScheme B}
    (h : latticePoint σ i U w.point ≫ openPartι U = q ≫ y₀) :
    U.ι '' support ((typedKind σ i U L).obj w) ⊆ Set.range y₀.left := by
  have h₁ : prod.lift (testHom (Hecke.paramHom w.point.obj)) (latticePoint σ i U w.point) ≫
      prod.snd = latticePoint σ i U w.point := prod.lift_snd _ _
  have h₂ : support ((typedKind σ i U L).obj w) = Set.range (latticePoint σ i U w.point).left :=
    congrArg (fun f : testScheme (Hecke.heckePt w.point.obj).algebra ⟶ openPart U ↦
      Set.range f.left) h₁
  rw [h₂, ← Set.range_comp]
  exact (congrArg (fun f : testScheme (Hecke.heckePt w.point.obj).algebra ⟶ Γ ↦
    Set.range f.left) h).le.trans (Set.range_comp_subset_range q.left y₀.left)

variable [CharZero k]

/-- A covector of the parameters that is compatible with one at the source of a modification has its
values, over a larger field. -/
theorem exists_hasModifiedValues_of_isCompatible {w : (typedRoots σ i U L).obj}
    (hw : IsField (Hecke.heckePt w.point.obj).algebra)
    {y : (schemePoints (testScheme b.algebra)).obj} {ξ : Covector y}
    {m : y ⟶ (typedBase σ i U L).obj w} {ν : Covector ((typedResult σ i U L).obj w)}
    (h : IsCompatible (typedBase σ i U L) (typedKind σ i U L) (typedResult σ i U L) ξ m ν) :
    ∃ ξ' : Covector ((typedBase σ i U L).obj w), ξ.IsExtension m ξ' ∧
      ∃ η : Covector (X := bunStack X (hopfGroup k H))
        (bunPoint _ (Hecke.modification w.point.obj).source),
        HasModifiedValues σ ξ' (M := Hecke.modification w.point.obj) η := by
  obtain ⟨ξ', h₁, h₂⟩ := h
  obtain ⟨η, hη⟩ := exists_covector_point (x := (typedResult σ i U L).obj w) hw ν
  exact ⟨ξ', h₁, η, fun g d hd M' hM' hc hp n hn =>
    toFun_eq_deformationValue h₂ hη g hd hM' hc hp n hn⟩

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l m : Λ →+ ℤ}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {c : FramedPoint hV hs (squareRootGerbeProj L)} {A : Type u} [CommRing A] [Algebra k A]
  {F : Crystals (squareRootGerbe L)} {α : A →ₐ[k] End F}

/-- **Isolated compatible points**: the modifications that are compatible with a covector lie over
one point, if this covector is that of a modification which is singled out by its Higgs field. -/
theorem HasExtendedValues.image_support_subset (hH : IsReductive k H) (hc : c.IsVersal (2 * N))
    {y : (schemePoints (testScheme (BunPoint.algebra
      ((squareRootGerbeProj L).obj c.point)))).obj} (hy : IsField y.1)
    (hy' : letI := hy.toField; IsAlgClosed y.1) {ξ : Covector y}
    {M : Modification y.1 (oneTuple c.position)
      (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)}
    (hξ : HasExtendedValues c.frame ξ η) (hM : testHom (CommAlgCat.ofHom M.map) = y.2)
    {g₀ : LoopGroup k H k} (hg₀ : HasLevel ρ N g₀) {τ : discOver k y.1 ⟶ M.source.tot}
    (hτ : IsLoopFrame c.frame M
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k y.1)) g₀) τ)
    (hθ : T.SinglesOut l (pointForm hV hs (le_preimage_paramTuple c.le_preimage M.map)
      hτ.comp_proj η) (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k y.1)) g₀))
    (hl : T.IsDominant l) (hm : T.grassmannianPoint m ∈ T.arcOrbit l)
    (hi : Set.range i.left ⊆ ρ.schubertVariety T N m)
    {h₀ : IsLoopClass ρ N (loopTorsorClass k H (.of k k) g₀)} {y₀ : testScheme (.of k k) ⟶ Γ}
    (hy₀ : y₀ ≫ i = classWindow h₀) {χ : A →ₐ[k] (schemePoints (testScheme (BunPoint.algebra
      ((squareRootGerbeProj L).obj c.point)))).p.obj y} {w : (typedRoots c.frame i U L).obj}
    (hw : IsCompatiblePoint (typedBase c.frame i U L) (typedKind c.frame i U L)
      (typedResult c.frame i U L) α χ ξ w) :
    U.ι '' support ((typedKind c.frame i U L).obj w) ⊆ Set.range y₀.left := by
  obtain ⟨e, hw, -, -, ν, h, -⟩ := hw
  obtain ⟨ξ', h₁, η', h₂⟩ := exists_hasModifiedValues_of_isCompatible hw h
  obtain ⟨γ, hγ, h₃, h₄⟩ := exists_windowPoint_eq w.point
  have h₅ : Set.range (windowPoint hγ) ⊆ ρ.schubertVariety T N m := by
    rw [h₄]
    exact (Set.range_comp_subset_range ((latticePoint c.frame i U w.point).left ≫ U.ι)
      i.left).trans hi
  have h₅ := hξ.map_modificationClass_eq hH hc hy hy' (z := (typedBase c.frame i U L).obj w) hw e hM
    (hg₀.map _) hτ hθ hl hm h₁ (testHom_modification_map w) h₂ hγ h₃ h₅
  have h₆ := (latticePoint_eq_iff (z := w.point) hy₀).2 (h₅.symm.trans ((congrArg _
    ((exists_isLoopFrame_iff _ _).1 ⟨τ, hτ⟩)).trans (map_loopTorsorClass_ofId e.1 g₀)))
  exact image_support_typedKind_subset w h₆

end SatakeTheory.HeckeSlices

end
