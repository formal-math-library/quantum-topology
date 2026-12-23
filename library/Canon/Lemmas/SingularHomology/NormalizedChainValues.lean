import Canon.AlgebraicTopology.SingularHomology.Cochain

/-!
# Values of the normalized singular chain complex

Lemmas on `TopCat.normalizedSingularChains`: the chain map of a continuous map sends the
chain of a singular simplex to the chain of the composite simplex; the complex vanishes in
negative degrees, for an empty space, and in positive degrees for a space with at most one
point; in degree `0` of a one-point space it is the ring of coefficients.
-/

universe u

open CategoryTheory Limits Simplicial

namespace TopCat

variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- The chain map of a continuous map `f` sends the chain of a singular simplex `σ` to the chain
of `f ∘ σ`. -/
theorem extendMap_normalizedChainComplexMap_normalizedSimplexChain {X Y : TopCat.{u}} (f : X ⟶ Y)
    {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    ((HomologicalComplex.extendMap
        (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R))
        ComplexShape.embeddingDownNatToInt).f n).hom (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R Y ((toSSet.map f).app _ σ) := by
  have key : (toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ ≫
      (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).inv ≫
      (HomologicalComplex.extendMap
        (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R))
        ComplexShape.embeddingDownNatToInt).f n =
      (toSSet.obj Y).ιNormalizedChainComplex ((toSSet.map f).app _ σ) ≫
        (((toSSet.obj Y).normalizedChainComplex (ModuleCat.of R R)).extendXIso
          ComplexShape.embeddingDownNatToInt (i := n) rfl).inv := by
    rw [HomologicalComplex.extendMap_f
      (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R))
      ComplexShape.embeddingDownNatToInt (i := n) (i' := (n : ℤ)) rfl, Iso.inv_hom_id_assoc,
      SSet.ι_normalizedChainComplexMap_f_assoc]
  exact congrArg (fun g ↦ g.hom (1 : R)) key

/-- The normalized singular chain complex vanishes in negative degrees. -/
theorem isZero_normalizedSingularChainComplex_X_of_neg (X : TopCat.{u}) {i : ℤ} (hi : i < 0) :
    IsZero ((normalizedSingularChains R X).X i) :=
  HomologicalComplex.isZero_extend_X _ _ _ fun n h ↦ by
    have h' : (n : ℤ) = i := h
    omega

/-- A space with no point has no singular simplex. -/
theorem isEmpty_toSSet_obj_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (n : ℕ) :
    IsEmpty ((toSSet.obj X) _⦋n⦌) :=
  ⟨fun x ↦ isEmptyElim (toSSetObjEquiv X _ x (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))))⟩

/-- The normalized singular chain complex of the empty space is zero in each degree. -/
theorem isZero_normalizedSingularChainComplex_X_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (i : ℤ) :
    IsZero ((normalizedSingularChains R X).X i) := by
  rcases lt_or_ge i 0 with hi | hi
  · exact isZero_normalizedSingularChainComplex_X_of_neg R X hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    refine IsZero.of_iso ?_ (((toSSet.obj X).normalizedChainComplex
      (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl)
    rw [IsZero.iff_id_eq_zero]
    exact SSet.normalizedChainComplex_hom_ext _ fun x _ ↦
      (isEmpty_toSSet_obj_of_isEmpty X n).elim x

/-- The normalized singular chain complex of the empty space is zero. -/
theorem isZero_normalizedSingularChainComplex_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    IsZero (normalizedSingularChains R X) := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (isZero_normalizedSingularChainComplex_X_of_isEmpty R X i).eq_of_src _ _

/-- Any two singular simplices of a space with at most one point agree. -/
theorem toSSet_obj_simplex_eq_of_subsingleton (X : TopCat.{u}) [Subsingleton X] {n : ℕ}
    (x y : (toSSet.obj X) _⦋n⦌) : x = y :=
  (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- The normalized singular chains of a space with at most one point vanish in every positive
degree: every simplex of positive dimension is degenerate. -/
theorem isZero_normalizedSingularChainComplex_X_succ_of_subsingleton (X : TopCat.{u})
    [Subsingleton X] (n : ℕ) :
    IsZero ((normalizedSingularChains R X).X ((n + 1 : ℕ) : ℤ)) := by
  refine IsZero.of_iso ?_ (((toSSet.obj X).normalizedChainComplex
    (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt (i := n + 1) rfl)
  rw [IsZero.iff_id_eq_zero]
  refine SSet.normalizedChainComplex_hom_ext _ fun x hx ↦ ?_
  exfalso
  have hd := SSet.σ_mem_degenerate (X := toSSet.obj X) 0 ((toSSet.obj X).δ 0 x)
  rw [toSSet_obj_simplex_eq_of_subsingleton X ((toSSet.obj X).σ 0 ((toSSet.obj X).δ 0 x)) x] at hd
  exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 hd hx

/-- The normalized singular `0`-chains of a one-point space are the ring of coefficients. -/
noncomputable def normalizedSingularChainComplexXZeroIso (X : TopCat.{u}) [Unique X] :
    (normalizedSingularChains R X).X 0 ≅ ModuleCat.of R R :=
  have : Unique ((toSSet.obj X).nonDegenerate 0) :=
    { default := ⟨(toSSetObjEquiv _ _).symm (ContinuousMap.const _ default), by
        rw [SSet.nondegenerate_zero]; trivial⟩
      uniq := fun _ ↦ Subtype.ext (toSSet_obj_simplex_eq_of_subsingleton X _ _) }
  ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
      coproductUniqueIso (fun _ : (toSSet.obj X).nonDegenerate 0 ↦ ModuleCat.of R R)

/-- The normalized singular homology of a space with at most one point vanishes in every degree
other than `0`. -/
theorem isZero_normalizedSingularChainComplex_homology_of_ne_zero (X : TopCat.{u})
    [Subsingleton X] {n : ℤ} (hn : n ≠ 0) :
    IsZero ((normalizedSingularChains R X).homology n) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  rcases lt_or_gt_of_ne hn with h | h
  · exact isZero_normalizedSingularChainComplex_X_of_neg R X h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isZero_normalizedSingularChainComplex_X_succ_of_subsingleton R X k

/-- The normalized singular homology of a one-point space in degree `0` is the ring of
coefficients. -/
noncomputable def normalizedSingularChainComplexHomologyZeroIso (X : TopCat.{u}) [Unique X] :
    (normalizedSingularChains R X).homology 0 ≅ ModuleCat.of R R :=
  ((normalizedSingularChains R X).isoHomologyπ 1 0 (by simp)
      ((isZero_normalizedSingularChainComplex_X_succ_of_subsingleton R X 0).eq_of_src _ _)).symm ≪≫
    (normalizedSingularChains R X).iCyclesIso 0 (-1) (by simp)
      ((isZero_normalizedSingularChainComplex_X_of_neg R X (by norm_num)).eq_of_tgt _ _) ≪≫
    normalizedSingularChainComplexXZeroIso R X

/-- The cochains `Hom(C_p, π)` vanish in a degree where the chains do. -/
theorem isZero_homCochainComplex_X (C : ChainComplex (ModuleCat.{u} R) ℤ) (π : ModuleCat.{u} R)
    {p : ℤ} (h : IsZero (C.X p)) : IsZero ((C.homCochainComplex π).X p) := by
  have : Subsingleton (C.X p) := ModuleCat.subsingleton_of_isZero h
  have : Subsingleton (C.X p →ₗ[R] π) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (C.X p →ₗ[R] π))

/-- The singular cohomology with coefficients in `π` of a space with at most one point vanishes
in every degree other than `0`. -/
theorem isZero_normalizedSingularChainComplex_homCochainComplex_homology_of_ne_zero
    (X : TopCat.{u}) [Subsingleton X] (π : ModuleCat.{u} R) {n : ℤ} (hn : n ≠ 0) :
    IsZero (((normalizedSingularChains R X).homCochainComplex π).homology n) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_homCochainComplex_X R _ π ?_)
  rcases lt_or_gt_of_ne hn with h | h
  · exact isZero_normalizedSingularChainComplex_X_of_neg R X h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isZero_normalizedSingularChainComplex_X_succ_of_subsingleton R X k

/-- The singular cohomology with coefficients in `π` of a one-point space in degree `0` is
`π`. -/
noncomputable def normalizedSingularChainComplexHomCochainHomologyZeroIso (X : TopCat.{u})
    [Unique X] (π : ModuleCat.{u} R) :
    ((normalizedSingularChains R X).homCochainComplex π).homology 0 ≅ π :=
  (((normalizedSingularChains R X).homCochainComplex π).isoHomologyπ (-1) 0 (by simp)
      ((isZero_homCochainComplex_X R _ π
        (isZero_normalizedSingularChainComplex_X_of_neg R X (by norm_num))).eq_of_src _ _)).symm ≪≫
    ((normalizedSingularChains R X).homCochainComplex π).iCyclesIso 0 1 (by simp)
      ((isZero_homCochainComplex_X R _ π
        (isZero_normalizedSingularChainComplex_X_succ_of_subsingleton R X 0)).eq_of_tgt _ _) ≪≫
    ((LinearEquiv.congrLeft π R
      (normalizedSingularChainComplexXZeroIso R X).toLinearEquiv).trans
        (LinearMap.ringLmapEquivSelf R R π)).toModuleIso

end TopCat
