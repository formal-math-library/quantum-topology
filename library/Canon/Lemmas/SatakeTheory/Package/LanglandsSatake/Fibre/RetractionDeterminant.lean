import Canon.Lemmas.LanglandsSatake.Fibre.AmbientRetraction
import Canon.Lemmas.LanglandsSatake.Fibre.FramePairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MinorFrames

/-!
# The determinant class near one lattice ambient inside the next

Adding the new top slots changes a change of basis by a triangular block with `1` in the corner, so
on the retraction neighbourhood the determinant line of level `N + 1` and that of level `N` pulled
back along the retraction have frames with the same transitions, hence one Chern class.

## Main results

* `LanglandsSatake.chernClass_pulledDeterminantLine_retraction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
  DerivedGeometry LanglandsStatement CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt
  MatrixRealisation.isOpenImmersion_factorInjection

variable {k : Type u} [Field k] [CharZero k]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (j : Fin ρ.count)

omit [CharZero k] in
/-- On an open inside a chart of the neighbourhood the inclusion and the retraction are the points
of a normalised matrix and of its old block. -/
theorem exists_isMatrixOn_retraction (N : ℕ) (a : ρ.ChartColumns N)
    {U : (ρ.retractionSource N k).left.Opens} (hU : IsAffineOpen U)
    (hUa : U ≤ (ρ.openChart N k a).opensRange) :
    ∃ M : Matrix (Fin ((a.1 j : ℕ) + ρ.size j)) (ρ.Slots j (N + 1))
        Γ((ρ.retractionSource N k).left, U),
      M.submatrix id (Grassmannian.extendedColumns (ρ.slotInclusion j N) (a.2.1 j)) = 1 ∧
        IsMatrixOn (ρ.retractionSourceι N k) hU (ρ.extendDim N a.1 j) M ∧
        IsMatrixOn (ρ.retraction N k) hU (a.1 j)
          (Grassmannian.upperBlock (ρ.slotInclusion j N) M) := by
  obtain ⟨d, J, hJ⟩ := a
  have hrange : Set.range hU.fromSpec ⊆ Set.range (ρ.openChart N k ⟨d, J, hJ⟩) := by
    rw [hU.range_fromSpec]
    exact hUa
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ ≫ ρ.openChart N k ⟨d, J, hJ⟩ = hU.fromSpec :=
    ⟨Spec.preimage (IsOpenImmersion.lift _ _ hrange),
      (congrArg (· ≫ _) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ hrange)⟩
  have hC : φ.hom.comp MvPolynomial.C =
      algebraMap k Γ((ρ.retractionSource N k).left, U) := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective
      (a₁ := CommRingCat.ofHom MvPolynomial.C ≫ φ)
      (a₂ := CommRingCat.ofHom (algebraMap k Γ((ρ.retractionSource N k).left, U))) ?_)
    refine Eq.trans ?_ (fromSpec_comp_hom (ρ.retractionSource N k) hU)
    rw [← hφ, Spec.map_comp, Category.assoc]
    congr 1
    show _ = ρ.openChart N k _ ≫ (ρ.retractionOpen N k).ι ≫ (ρ.latticeAmbient (N + 1) k).hom
    rw [← Category.assoc, MatrixRealisation.openChart_ι, MatrixRealisation.retractionChart,
      MatrixRealisation.standardChart_hom]
  let f : MvPolynomial (Grassmannian.ProductVariables (ρ.extendColumns N J)) k →ₐ[k]
      Γ((ρ.retractionSource N k).left, U) :=
    { φ.hom with commutes' := fun r => RingHom.congr_fun hC r }
  have hφ' : φ = CommRingCat.ofHom f.toRingHom := rfl
  refine ⟨(Grassmannian.productNormal (ρ.extendColumns N J) k j).map f,
    ρ.map_productNormal_submatrix N k hJ f j,
    ⟨ρ.extendColumns N J j,
      ρ.isUnit_det_map_productNormal (N + 1) k (ρ.injective_extendColumns N hJ) f j, ?_⟩,
    ⟨J j, ?_, ?_⟩⟩
  · rw [← hφ, hφ', Category.assoc]
    refine (congrArg (Spec.map _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ρ.factorProjection j (N + 1)) (ρ.openChart_ι N k ⟨d, J, hJ⟩)))).trans ?_
    rw [MatrixRealisation.retractionChart, MatrixRealisation.standardChart, ← Category.assoc,
      ρ.map_ambientPoint (N + 1) _ _ _ f
        (ρ.isUnit_det_map_productNormal (N + 1) k (ρ.injective_extendColumns N hJ) f)]
    exact ρ.ambientPoint_factor (N + 1) _ _ _ j
  · rw [Grassmannian.upperBlock_submatrix (ρ.slotInclusion j N)
      (ρ.map_productNormal_submatrix N k hJ f j), Matrix.det_one]
    exact isUnit_one
  · rw [← hφ, hφ', Category.assoc]
    refine (congrArg (Spec.map _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ρ.factorProjection j N) (ρ.openChart_retractionMap N k ⟨d, J, hJ⟩)))).trans ?_
    rw [MatrixRealisation.chartRetraction, MatrixRealisation.standardChart, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    show (Spec.map (CommRingCat.ofHom
      (f.comp (MvPolynomial.rename (ρ.entryInclusion N J))).toRingHom) ≫ _) ≫ _ = _
    rw [ρ.map_ambientPoint N _ _ _ _ (ρ.isUnit_det_map_productNormal N k hJ _)]
    refine (ρ.ambientPoint_factor N _ _ _ j).trans ?_
    simp only [AlgHom.coe_comp, ← Matrix.map_map, ρ.map_rename_productNormal N k hJ]
    rfl

variable {ρ j} {N : ℕ} {U U' T : (ρ.retractionSource N k).left.Opens} {hU : IsAffineOpen U}
  {hU' : IsAffineOpen U'} {d d' : Fin (Fintype.card (ρ.Slots j N) + 1)}
  {M : Matrix (Fin ((d : ℕ) + ρ.size j)) (ρ.Slots j (N + 1))
    Γ((ρ.retractionSource N k).left, U)}
  {M' : Matrix (Fin ((d' : ℕ) + ρ.size j)) (ρ.Slots j (N + 1))
    Γ((ρ.retractionSource N k).left, U')}
  {J : Fin d → ρ.Slots j N} {J' : Fin d' → ρ.Slots j N}

omit [CharZero k] in
/-- Where the frames of the old blocks differ by `u`, so do those of the matrices. -/
theorem map_eq_smul_of_upperBlock
    (hn : M.submatrix id (Grassmannian.extendedColumns (ρ.slotInclusion j N) J) = 1)
    (hn' : M'.submatrix id (Grassmannian.extendedColumns (ρ.slotInclusion j N) J') = 1)
    (h : IsMatrixOn (ρ.retractionSourceι N k) hU ⟨(d : ℕ) + ρ.size j, ρ.add_size_lt N j d⟩ M)
    (h' : IsMatrixOn (ρ.retractionSourceι N k) hU' ⟨(d' : ℕ) + ρ.size j, ρ.add_size_lt N j d'⟩ M')
    (h₀ : IsMatrixOn (ρ.retraction N k) hU d (Grassmannian.upperBlock (ρ.slotInclusion j N) M))
    {e : cocycleSections (fun a => (ρ.retraction N k).left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle (ρ.retraction N k).left (ρ.determinantCocycle j N)) U}
    (he : IsFrame (pulledDeterminantLine j (ρ.retraction N k))
      (show Γ(pulledDeterminantLine j (ρ.retraction N k), U) from e))
    (hec : ∀ l, e.1 ⟨⟨d⟩, l⟩ = restrictFun inf_le_left
      ((Grassmannian.upperBlock (ρ.slotInclusion j N) M).submatrix id l).det)
    {e₁ : cocycleSections (fun a => (ρ.retraction N k).left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle (ρ.retraction N k).left (ρ.determinantCocycle j N)) U'}
    (hec₁ : ∀ l, e₁.1 ⟨⟨d'⟩, l⟩ = restrictFun inf_le_left
      ((Grassmannian.upperBlock (ρ.slotInclusion j N) M').submatrix id l).det)
    {e' : cocycleSections (fun a => (ρ.retractionSourceι N k).left ⁻¹ᵁ ρ.ambientChart j (N + 1) a)
      (preimageCocycle (ρ.retractionSourceι N k).left (ρ.determinantCocycle j (N + 1))) U}
    (he'c : ∀ l, e'.1 ⟨⟨⟨(d : ℕ) + ρ.size j, ρ.add_size_lt N j d⟩⟩, l⟩ =
      restrictFun inf_le_left (M.submatrix id l).det)
    {e'₁ : cocycleSections (fun a => (ρ.retractionSourceι N k).left ⁻¹ᵁ ρ.ambientChart j (N + 1) a)
      (preimageCocycle (ρ.retractionSourceι N k).left (ρ.determinantCocycle j (N + 1))) U'}
    (he'c₁ : ∀ l, e'₁.1 ⟨⟨⟨(d' : ℕ) + ρ.size j, ρ.add_size_lt N j d'⟩⟩, l⟩ =
      restrictFun inf_le_left (M'.submatrix id l).det)
    (hT : T ≤ U) (hT' : T ≤ U') (hTaff : IsAffineOpen T)
    (u : Γ((ρ.retractionSource N k).left, T))
    (hu : (pulledDeterminantLine j (ρ.retraction N k)).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j (ρ.retraction N k), U') from e₁) =
      u • (pulledDeterminantLine j (ρ.retraction N k)).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j (ρ.retraction N k), U) from e)) :
    (pulledDeterminantLine j (ρ.retractionSourceι N k)).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j (ρ.retractionSourceι N k), U') from e'₁) =
      u • (pulledDeterminantLine j (ρ.retractionSourceι N k)).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j (ρ.retractionSourceι N k), U) from e') := by
  obtain hsub | hnt := subsingleton_or_nontrivial Γ((ρ.retractionSource N k).left, T)
  · have : Subsingleton Γ(pulledDeterminantLine j (ρ.retractionSourceι N k), T) :=
      Module.subsingleton Γ((ρ.retractionSource N k).left, T) _
    exact Subsingleton.elim _ _
  obtain ⟨hd, g, -, hg⟩ := exists_mul_eq_of_chartPoint_eq (h.map hTaff hT) (h'.map hTaff hT')
  obtain rfl : d = d' := Fin.ext (Nat.add_right_cancel (congrArg Fin.val hd))
  have hres : ∀ {W : (ρ.retractionSource N k).left.Opens} (hW : T ≤ W) {J : Fin d → ρ.Slots j N}
      {A : Matrix (Fin ((d : ℕ) + ρ.size j)) (ρ.Slots j (N + 1))
        Γ((ρ.retractionSource N k).left, W)},
      A.submatrix id (Grassmannian.extendedColumns (ρ.slotInclusion j N) J) = 1 →
        (A.map (restrictFun hW)).submatrix id
          (Grassmannian.extendedColumns (ρ.slotInclusion j N) J) = 1 := by
    intro W hW J A hA
    rw [Matrix.submatrix_map, hA, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨hdet, hA⟩ := Grassmannian.upperBlock_eq_mul (ρ.slotInclusion j N) (hres hT' hn')
    (hres hT hn) (g := g) hg
  have key : ∀ {n : ℕ} {ι : Type u}
      (g : Matrix (Fin n) (Fin n) Γ((ρ.retractionSource N k).left, T))
      {A : Matrix (Fin n) ι Γ((ρ.retractionSource N k).left, U)}
      {B : Matrix (Fin n) ι Γ((ρ.retractionSource N k).left, U')},
      B.map (restrictFun hT') = g * A.map (restrictFun hT) → ∀ l,
        restrictFun hT' (B.submatrix id l).det =
          g.det * restrictFun hT (A.submatrix id l).det := by
    intro n ι g A B hAB l
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map, ← Matrix.submatrix_map, hAB,
      Matrix.submatrix_mul _ _ id id l Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
  have hu' := map_eq_smul_of_minors h₀ hec hec₁ hT hT' _ (key _ hA)
  obtain rfl := (he T hT).1 (hu'.symm.trans hu)
  exact map_eq_smul_of_minors h he'c he'c₁ hT hT' _ fun l => hdet ▸ key g hg l

variable (ρ j N)

/-- **One class near the ambient of level `N`:** the determinant line of level `N + 1` and that of
level `N` pulled back along the retraction have the same class on the neighbourhood. -/
theorem chernClass_pulledDeterminantLine_retraction :
    chernClass (ρ.retractionSource N k) (pulledDeterminantLine j (ρ.retractionSourceι N k))
        (hasFrames_pulledDeterminantLine j _) =
      chernClass (ρ.retractionSource N k) (pulledDeterminantLine j (ρ.retraction N k))
        (hasFrames_pulledDeterminantLine j _) := by
  have near : ∀ x : (ρ.retractionSource N k).left, ∃ (a : ρ.ChartColumns N)
      (U : (ρ.retractionSource N k).left.Opens) (_ : IsAffineOpen U),
      x ∈ U ∧ U ≤ (ρ.openChart N k a).opensRange := by
    intro x
    obtain ⟨a, y, hy⟩ : ∃ (a : ρ.ChartColumns N), ∃ y, ρ.openChart N k a y = x :=
      ⟨_, (ρ.openChartCover N k).covers x⟩
    obtain ⟨U, hU, hxU, hle⟩ := Opens.isBasis_iff_nbhd.1
      (ρ.retractionSource N k).left.isBasis_affineOpens
      (U := (ρ.openChart N k a).opensRange) (x := x) ⟨y, hy⟩
    exact ⟨_, U, hU, hxU, hle⟩
  choose a U hU hxU hle using near
  choose M hn h h₀ using fun x => exists_isMatrixOn_retraction ρ j N (a x) (hU x) (hle x)
  choose e he hec using fun x => exists_frame_chartPoint (h₀ x)
  choose e' he' he'c using fun x => exists_frame_chartPoint (h x)
  exact chernClass_eq_of_frames (U := U)
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) he he'
    (fun x y T hTx hTy hT u hu => map_eq_smul_of_upperBlock (hn x) (hn y) (h x) (h y) (h₀ x)
      (he x) (hec x) (hec y) (he'c x) (he'c y) hTx hTy hT u hu) _ _

end SatakePackage.LanglandsSatake

end
