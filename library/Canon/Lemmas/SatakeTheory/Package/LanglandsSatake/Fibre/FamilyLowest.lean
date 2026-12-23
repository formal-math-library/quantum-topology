import Canon.Lemmas.LanglandsSatake.Fibre.LowestTruncation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DegreeBounds

/-!
# The lowest cohomology of a family restricts to the fibres

Let `i : T₀ ⟶ T` be a fibre of a family and `M` a holonomic complex on `T` in degrees at least
`n`. Suppose that over the opens of a finite cover `M` is zero or the direct image from a product
`T₁` of an inverse image from `V`, the fibre of `T₁` being `V`. Then `i^!` of the lowest truncation
of `M` is in the single degree `n + c`, `c` the dimension of the base, and is the lowest
truncation of `i^! M`.

## Main results

* `LanglandsSatake.exists_lowestTruncation_triangle`
* `LanglandsSatake.bounds_pull_of_chart`: the fibre over one chart.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

omit [IsAlgClosed k] in
/-- Holonomic complexes in degrees at least `n` have holonomic truncations at `n`. -/
theorem exists_lowestTruncation_triangle {X : SmoothVariety k} (M : Hol.{w} X) (n : ℤ)
    (hn : M.obj.IsGE n) :
    ∃ (hL : holonomicComplexes X.obj ((TStructure.t.truncLE n).obj M.obj)) (G : Hol.{w} X)
      (b : M ⟶ G) (c : G ⟶ (⟨_, hL⟩ : Hol.{w} X)⟦(1 : ℤ)⟧),
      Triangle.mk (ObjectProperty.homMk ((TStructure.t.truncLEι n).app M.obj) :
        (⟨_, hL⟩ : Hol.{w} X) ⟶ M) b c ∈ distTriang _ ∧ G.obj.IsGE (n + 1) := by
  obtain ⟨⟨-, u, hu⟩, hM⟩ := M.property
  let T := (TStructure.t.triangleLEGT n).obj M.obj
  have hT : T ∈ distTriang (DerivedCategory _) := lowestTriangle_mem
  have : TStructure.t.IsGE M.obj n := hn
  have h₁ : T.obj₁.IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj M.obj) n)
  have h₁' : T.obj₁.IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj M.obj) n)
  have h₃ : T.obj₃.IsGE (n + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGT n).obj M.obj) (n + 1))
  have hmem := fun i => homology_truncLE_mem (S := IsHolonomicDModule)
    (fun Z hZ => isHolonomicDModule_of_isZero X hZ) hn hM i
  have h₃' : T.obj₃.IsLE (max u n) := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE M.obj u i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE T.obj₁ n (i + 1) (by omega)).eq_of_tgt _ _)
  let L : Hol.{w} X := ⟨T.obj₁, ⟨⟨n, h₁'⟩, ⟨n, h₁⟩⟩, fun i => (hmem i).1⟩
  let G : Hol.{w} X := ⟨T.obj₃, ⟨⟨n + 1, h₃⟩, ⟨max u n, h₃'⟩⟩, fun i => (hmem i).2⟩
  refine ⟨L.property, G, ObjectProperty.homMk T.mor₂,
    ObjectProperty.homMk (T.mor₃ ≫ ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).inv.app L),
    ?_, h₃⟩
  refine isomorphic_distinguished _ hT _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  show ((T.mor₃ ≫ ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).inv.app L) ≫
    ((holonomicComplexes X.obj).ι.commShiftIso (1 : ℤ)).hom.app L) ≫
      (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = 𝟙 T.obj₃ ≫ T.mor₃
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_app]
  exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((shiftFunctor _ (1 : ℤ)).map_id _))).trans (Category.comp_id _)

section Chart

variable {T T₁ V T₀ V₀ : SmoothVariety k} (j : T₁ ⟶ T) [IsClosedImmersion (toSchemeHom j)]
  (q : T₁ ⟶ V) {c : ℕ} [SmoothOfRelativeDimension c q.hom.left] (i : T₀ ⟶ T) (i₁ : V₀ ⟶ T₁)
  (j₀ : V₀ ⟶ T₀) [IsClosedImmersion (toSchemeHom j₀)]
  (hsq : IsPullback (toSchemeHom i₁) (toSchemeHom j₀) (toSchemeHom j) (toSchemeHom i))
  [SmoothOfRelativeDimension 0 (i₁ ≫ q).hom.left]
  (Δ : Triangle (Hol.{w} T)) (hΔ : Δ ∈ distTriang _) (n : ℤ)
  (h₁ : Δ.obj₁.obj.IsLE n) (h₃ : Δ.obj₃.obj.IsGE (n + 1))
  (Z : Hol.{w} V) (e : Δ.obj₂ ≅ (P.holPush j).obj ((P.holPull q).obj Z))
  (hZ : Z.obj.IsGE (n + c))

include I hsq hΔ h₁ h₃ e hZ in
/-- **The fibre over one chart.** If the middle term of a truncation triangle at `n` is the direct
image of an inverse image from `V`, the fibres of the outer terms are in degree `n + c` and in
degrees above it. -/
theorem bounds_pull_of_chart :
    ((P.holPull i).obj Δ.obj₁).obj.IsLE (n + c) ∧ ((P.holPull i).obj Δ.obj₁).obj.IsGE (n + c) ∧
      ((P.holPull i).obj Δ.obj₃).obj.IsGE (n + c + 1) := by
  obtain ⟨hLZ, G, b, d, hd, hG⟩ := exists_lowestTruncation_triangle Z (n + c) hZ
  let L : Hol.{w} V := ⟨_, hLZ⟩
  let a : L ⟶ Z := ObjectProperty.homMk ((TStructure.t.truncLEι (n + (c : ℤ))).app Z.obj)
  have hL : L.obj.IsLE (n + c) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (n + (c : ℤ))).obj Z.obj) (n + c))
  have hL' : L.obj.IsGE (n + c) :=
    haveI : TStructure.t.IsGE Z.obj (n + (c : ℤ)) := hZ
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE (n + (c : ℤ))).obj Z.obj) (n + c))
  let F := P.holPull q ⋙ P.holPush j
  let Δ' := F.mapTriangle.obj (Triangle.mk a b d)
  have hΔ' : Δ' ∈ distTriang _ := F.map_distinguished _ hd
  have k₁ : Δ'.obj₁.obj.IsLE (n + c + -(c : ℤ) + 0) := isLE_holPush_of_closedImmersion P j _ _
    (isLE_holPull_of_smooth P q c L _ hL)
  have k₃ : Δ'.obj₃.obj.IsGE (n + c + 1 + -(c : ℤ) + 0) := isGE_holPush_of_closedImmersion P j _ _
    (isGE_holPull_of_smooth P q c G _ hG)
  rw [show n + c + -(c : ℤ) + 0 = n by omega] at k₁
  rw [show n + c + 1 + -(c : ℤ) + 0 = n + 1 by omega] at k₃
  let ι := (holonomicComplexes T.obj).ι
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t
    (ι.map_distinguished _ hΔ) (ι.map_distinguished _ hΔ') (ι.mapIso e) n (n + 1) h₁ h₃ k₁ k₃
  let e₁ : Δ.obj₁ ≅ Δ'.obj₁ := ι.preimageIso (Triangle.π₁.mapIso φ)
  let e₃ : Δ.obj₃ ≅ Δ'.obj₃ := ι.preimageIso (Triangle.π₃.mapIso φ)
  obtain ⟨bc⟩ := I.operations.baseChange i₁ j₀ j i hsq
  obtain ⟨cp⟩ := I.operations.pullComp i₁ q
  have key : ∀ (A : Hol.{w} V), Nonempty ((P.holPull i).obj (F.obj A) ≅
      (P.holPush j₀).obj ((P.holPull (i₁ ≫ q)).obj A)) := fun A =>
    ⟨bc.app ((P.holPull q).obj A) ≪≫ (P.holPush j₀).mapIso (cp.app A)⟩
  obtain ⟨f₁⟩ := key L
  obtain ⟨f₃⟩ := key G
  have m₁ := isLE_holPush_of_closedImmersion P j₀ _ _ (isLE_holPull_of_smooth P (i₁ ≫ q) 0 L _ hL)
  have m₁' := isGE_holPush_of_closedImmersion P j₀ _ _ (isGE_holPull_of_smooth P (i₁ ≫ q) 0 L _ hL')
  have m₃ := isGE_holPush_of_closedImmersion P j₀ _ _ (isGE_holPull_of_smooth P (i₁ ≫ q) 0 G _ hG)
  simp only [Nat.cast_zero, neg_zero, add_zero] at m₁ m₁' m₃
  let g₁ := (holonomicComplexes T₀.obj).ι.mapIso ((P.holPull i).mapIso e₁ ≪≫ f₁)
  let g₃ := (holonomicComplexes T₀.obj).ι.mapIso ((P.holPull i).mapIso e₃ ≪≫ f₃)
  exact ⟨@Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₁.symm _ m₁,
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₁.symm _ m₁',
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ g₃.symm _ m₃⟩

end Chart

/-- The opens of a fibre lying over the members of a cover. -/
abbrev fibreOpen {T T₀ : SmoothVariety k} (i : T₀ ⟶ T) (W : T.obj.left.Opens) :
    T₀.obj.left.Opens :=
  toSchemeHom i ⁻¹ᵁ W

end SatakePackage.LanglandsSatake

end
