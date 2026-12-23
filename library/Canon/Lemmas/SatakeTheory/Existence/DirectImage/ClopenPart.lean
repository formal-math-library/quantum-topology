import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitOpen

/-!
# Modules supported on an open and closed part

## Main results

* `SatakeTheory.nonempty_directImage_clopen_iso`: a D-module supported on an open and closed part is
  the direct image of its restriction.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory

namespace SatakeTheory

/-- An object all of whose other parts vanish is its part. -/
theorem isIso_unit_of_isZero {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {D : ι → Type*}
    [∀ i, Category* (D i)] [∀ i, Preadditive (D i)] {r : ∀ i, C ⥤ D i} {e : ∀ i, D i ⥤ C}
    (S : SplitFamily r e) (i : ι) {M : C} (h : ∀ j, j ≠ i → IsZero ((r j).obj M)) :
    IsIso ((S.adj i).unit.app M) := by
  refine S.isIso _ fun j => ?_
  by_cases hj : j = i
  · subst hj
    exact S.isIso_map_unit j M
  · exact ⟨0, (h j hj).eq_of_src _ _, (S.isZero i j (Ne.symm hj) _).eq_of_src _ _⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **A module supported on one member of a cover by disjoint open subschemes** is the direct image
of its restriction. -/
theorem nonempty_directImage_part_iso {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    {ι : Type*} [Finite ι] {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (j i).left] [∀ i, Smooth (V i).hom] [∀ i, QuasiCompact (V i).hom]
    (hdisj : Pairwise fun i i' => (j i).left.opensRange ⊓ (j i').left.opensRange = ⊥)
    (hcov : ⨆ i, (j i).left.opensRange = ⊤) (i : ι)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : ∀ i', i' ≠ i → IsZeroOn M (j i').left.opensRange) (n : ℤ) :
    Nonempty ((directImage (j i)).obj ((derivedInverseImage (j i)).obj
      ((singleFunctor _ n).obj M)) ≅ (singleFunctor _ n).obj M) := by
  let S := shriekPullbackSplitFamily j hdisj hcov
  have hz (i' : ι) (h : i' ≠ i) :
      IsZero ((shriekPullback.{w, w, u} (j i')).obj ((singleFunctor _ n).obj M)) :=
    IsZero.of_iso ((singleFunctor _ n).map_isZero ((isZero_restrictDModules_iff (j i') M).2
      fun W hW s => (hM i' h W hW).elim _ _)) ((shriekPullbackOpenIso (j i')).app _ ≪≫
        ((restrictDModules (j i')).mapDerivedCategorySingleFunctor n).app M)
  have := isIso_unit_of_isZero S i hz
  exact ⟨(directImage (j i)).mapIso
    ((derivedInverseImageOpenIso (j i)).app _ ≪≫ (shriekPullbackOpenIso (j i)).symm.app _) ≪≫
      (asIso ((S.adj i).unit.app ((singleFunctor _ n).obj M))).symm⟩

/-- The module in degree `n` is the direct image of its restriction. -/
private structure IsImage {Z Y : Over (Spec (CommRingCat.of k))} (j : Z ⟶ Y) [Smooth Y.hom]
    [Smooth Z.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (n : ℤ) : Prop where
  nonempty_iso : Nonempty ((directImage j).obj ((derivedInverseImage j).obj
    ((singleFunctor _ n).obj M)) ≅ (singleFunctor _ n).obj M)

/-- **A module supported on an open and closed part** is the direct image of its restriction. -/
theorem nonempty_directImage_clopen_iso {Z Y : Over (Spec (CommRingCat.of k))} (j : Z ⟶ Y)
    [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact Y.hom] [QuasiCompact Z.hom]
    [IsOpenImmersion j.left] (hj : IsClosed (j.left.opensRange : Set Y.left))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsZeroOn M ⟨_, hj.isOpen_compl⟩) (n : ℤ) :
    Nonempty ((directImage j).obj ((derivedInverseImage j).obj ((singleFunctor _ n).obj M)) ≅
      (singleFunctor _ n).obj M) := by
  let U : Y.left.Opens := ⟨_, hj.isOpen_compl⟩
  let W : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ Y.hom)
  let V : Option PUnit.{1} → Over (Spec (CommRingCat.of k)) := fun o => o.elim Z fun _ => W
  let f : ∀ o, V o ⟶ Y := fun o => match o with
    | none => j
    | some _ => Over.homMk U.ι
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have hf (o : Option PUnit.{1}) : IsOpenImmersion (f o).left := match o with
    | none => ‹_›
    | some _ => inferInstanceAs (IsOpenImmersion U.ι)
  have (o : Option PUnit.{1}) : Smooth (V o).hom := match o with
    | none => ‹_›
    | some _ => inferInstanceAs (Smooth (U.ι ≫ Y.hom))
  have (o : Option PUnit.{1}) : QuasiCompact (V o).hom := match o with
    | none => ‹_›
    | some _ => inferInstanceAs (QuasiCompact (U.ι ≫ Y.hom))
  have hU (o : PUnit.{1}) : @Scheme.Hom.opensRange _ _ (f (some o)).left (hf (some o)) = U :=
    U.opensRange_ι
  have hUj : U ⊓ j.left.opensRange = ⊥ := Opens.ext (Set.compl_inter_self _)
  suffices h : IsImage (f none) M n from (@id (IsImage j M n) h).nonempty_iso
  refine ⟨nonempty_directImage_part_iso f (fun o o' h => ?_) ?_ none (fun o h => ?_) n⟩
  · match o, o' with
    | none, none => exact (h rfl).elim
    | some o, none => exact (congrArg (· ⊓ _) (hU o)).trans hUj
    | none, some o => exact (inf_comm _ _).trans ((congrArg (· ⊓ _) (hU o)).trans hUj)
    | some _, some _ => exact (h rfl).elim
  · refine eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ?_
    by_cases hx : x ∈ j.left.opensRange
    · exact ⟨none, hx⟩
    · exact ⟨some PUnit.unit, (hU _).ge hx⟩
  · match o with
    | none => exact (h rfl).elim
    | some o => exact (hU o).symm ▸ hM

end SatakeTheory

end
