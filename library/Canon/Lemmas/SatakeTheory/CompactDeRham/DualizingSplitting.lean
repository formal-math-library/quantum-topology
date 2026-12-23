import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.SatakeTheory.CompactDeRham.FiniteSplitting

/-!
# The dualising complex over the point

For a smooth `X` of finite type over a field, possibly with components of several dimensions, let
`O_n` be the part of the structure module of dimension `n`. The extraordinary inverse image of the
structure module of the point is the sum of the complexes `O_n⟦n⟧`.

## Main results

* `ClassicalLanglands.PartRetract.nonempty_finiteSplitting`: retracts on disjoint opens.
* `SatakeTheory.nonempty_finiteSplitting_shriekPullback`: the splitting of `p^! O`.
* `SatakeTheory.nonempty_finiteSplitting_shift`: the splitting of `p^! O⟦-j⟧`.
-/

universe w w' u t

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace CategoryTheory

/-- A functor commuting with shifts that keeps the scalars on an object keeps them on its shifts. -/
theorem map_smul_id_shift {k : Type t} [CommRing k] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] [HasShift C ℤ] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] (a : ℤ) [(shiftFunctor C a).Additive] [(shiftFunctor D a).Additive]
    [(shiftFunctor C a).Linear k] [(shiftFunctor D a).Linear k] {U : C} {c : k}
    (h : F.map (c • 𝟙 U) = c • 𝟙 (F.obj U)) : F.map (c • 𝟙 (U⟦a⟧)) = c • 𝟙 (F.obj (U⟦a⟧)) := by
  have h₁ : c • 𝟙 (U⟦a⟧) = (c • 𝟙 U)⟦a⟧' := by simp
  rw [h₁, ← cancel_mono ((F.commShiftIso a).hom.app U)]
  have h₂ := (F.commShiftIso a).hom.naturality (c • 𝟙 U)
  simp only [Functor.comp_map] at h₂
  rw [h₂, h]
  simp

end CategoryTheory

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

include hdisj hcov in
/-- Retracts on all non-empty members of a cover by disjoint opens split an object. -/
theorem PartRetract.nonempty_finiteSplitting {κ : Type*} {g : κ → ι} (hg : Function.Injective g)
    (hW : ∀ i, i ∉ Set.range g → W i = ⊥) {A : DerivedCategory (SheafOfModules.{u} R)}
    {a : κ → DerivedCategory (SheafOfModules.{u} R)}
    (r : ∀ n, PartRetract (W := W) (g n) A (a n)) : Nonempty (FiniteSplitting A a) := by
  classical
  have := finite_nonempty_of_cover hdisj hcov
  have hfin : {i | W i ≠ ⊥}.Finite := Set.finite_coe_iff.1 this
  have hF : {n : κ | W (g n) ≠ ⊥}.Finite :=
    Set.Finite.of_finite_image (f := g)
      (hfin.subset (Set.image_subset_iff.2 fun n hn => hn)) hg.injOn
  have hzero : ∀ m n, m ≠ n → ∀ l, IsZero ((restrictModules (W l) R).mapDerivedCategory.obj (a m)) ∨
      IsZero ((restrictModules (W l) R).mapDerivedCategory.obj (a n)) := fun m n hmn l => by
    by_cases h : l = g m
    · exact .inr ((r n).isZero_restrict l fun h' => hmn (hg (h.symm.trans h')))
    · exact .inl ((r m).isZero_restrict l h)
  refine ⟨{
    incl := fun n => (r n).incl
    proj := fun n => (r n).proj
    incl_proj := fun n => (r n).incl_proj
    incl_proj_of_ne := fun m n hmn =>
      (nonemptyPartsSplitFamily (R := R) hdisj hcov).hom_ext fun l =>
        (hzero m n hmn l.1).elim (fun h => h.eq_of_src _ _) fun h => h.eq_of_tgt _ _
    support := hF.toFinset
    sum_proj_incl := (nonemptyPartsSplitFamily (R := R) hdisj hcov).hom_ext fun l => ?_ }⟩
  obtain ⟨l, hl⟩ := l
  obtain ⟨n, rfl⟩ : l ∈ Set.range g := by_contra fun h => hl (hW l h)
  let F := (restrictModules (W (g n)) R).mapDerivedCategory
  change F.map _ = F.map _
  rw [F.map_sum, F.map_id]
  refine (Finset.sum_eq_single n (fun m _ hm => ?_) fun h => (h (hF.mem_toFinset.2 hl)).elim).trans
    (r n).map_proj_incl
  have h0 : IsZero (F.obj (a m)) := (r m).isZero_restrict (g n) fun h => hm (hg h).symm
  rw [F.map_comp, h0.eq_of_tgt (F.map (r m).proj) 0, zero_comp]

end ClassicalLanglands

namespace SatakeTheory

open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [QuasiCompact X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (p : X ⟶ Point.point k)

omit [Smooth X.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Over the point the part of the dimensions `(n, m)` is empty for `m ≠ 0`. -/
theorem dimensionPairLocus_eq_bot {q : ℕ × ℕ} (hq : q ∉ Set.range fun n : ℕ => (n, 0)) :
    dimensionPairLocus p q = ⊥ := by
  have : SmoothOfRelativeDimension 0 (Point.point k).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of k))))
  refine eq_bot_iff.2 fun x hx => ?_
  have h := (dimensionLocus_eq_bot (Point.point k) 0 (n := q.2) fun h => hq ⟨q.1, by simp [← h]⟩).le
    hx.2
  exact h.elim

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))]

/-- `p^! O` of the point is the sum of the parts `O_n⟦n⟧`. -/
theorem nonempty_finiteSplitting_shriekPullback :
    Nonempty (FiniteSplitting
      ((shriekPullback p).obj ((singleFunctor _ 0).obj (structureModule (Point.point k))))
      fun n : ℕ => ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ)⟧) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  let _ : ∀ q, HasDerivedCategory (SheafOfModules.{u}
      (restrictSheafRing (dimensionPairLocus p q) (differentialOperatorSheaf X))) :=
    fun q => HasDerivedCategory.standard _
  have e : ∀ n, (extendFromOpen (dimensionPairLocus p (n, 0)) (differentialOperatorSheaf X)).obj
      (structureModule X) ≅ structureModuleOfDim X n := fun n =>
    eqToIso (by rw [dimensionPairLocus_point]) ≪≫ extendFromOpenSupportedIso
      (isClosed_of_cover (pairwise_disjoint_dimensionLocus X) (iSup_dimensionLocus X) n)
      (structureModule X)
  have r := fun n : ℕ => (exists_componentShift_retract (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) (fun q => (q.1 : ℤ) - q.2) (n, 0) (e n)).some
  obtain ⟨s⟩ := PartRetract.nonempty_finiteSplitting (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) (g := fun n : ℕ => (n, 0)) (fun m n h => congrArg Prod.fst h)
    (fun q hq => dimensionPairLocus_eq_bot p hq) r
  exact ⟨s.ofIso (shriekPullbackStructureIso p).symm fun n =>
    eqToIso (by simp)⟩

omit p [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))] in
/-- Over a scheme `Y` equal to the point `p^! O⟦-j⟧` is the sum of the parts `O_n⟦n - j⟧`. -/
theorem nonempty_finiteSplitting_shift {Y : Over (Spec (CommRingCat.of k))} (hY : Y = Point.point k)
    [Smooth Y.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (p : X ⟶ Y) (j : ℤ) : Nonempty (FiniteSplitting
      ((shriekPullback p).obj (((singleFunctor _ 0).obj (structureModule Y))⟦-j⟧))
      fun n : ℕ => ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ) - j⟧) := by
  subst hY
  exact (nonempty_finiteSplitting_shriekPullback p).map fun s =>
    (s.map (shiftFunctor _ (-j))).ofIso (((shriekPullback p).commShiftIso (-j)).symm.app _)
      fun n => ((shiftFunctorAdd' _ (n : ℤ) (-j) (n - j) (sub_eq_add_neg _ _).symm).app _).symm

end SatakeTheory
