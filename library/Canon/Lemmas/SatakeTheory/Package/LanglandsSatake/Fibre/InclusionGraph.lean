import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps

/-!
# Inclusions of lattice ambients as actions of constant graphs

The inclusion of the ambient of level `N` in that of level `N + 1` moves a subspace to the new
slots and adds the top ones: it is the action of the constant graph of its slot matrix.  So the
composite of `c` inclusions is the action of the constant graph of the inclusion of the windows of
`tᴺ` in those of `tᴺ⁺ᶜ`.

## Main definitions

* `LanglandsSatake.constantAct`: the action of the constant graph of a matrix over the field.
* `LanglandsSatake.windowLevelHom`: the composite of `c` inclusions of ambients.

## Main results

* `LanglandsSatake.factorInclusion_eq_constantAct`.
* `LanglandsSatake.windowLevelHom_proj`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Constant

variable {k : Type u} [Field k] {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] {r : Type}
  [Fintype r] [DecidableEq r]

/-- The action of the constant graph of a matrix. -/
def constantAct (G : Matrix (ι ⊕ r) κ k) (hG : ∃ D : Matrix κ (ι ⊕ r) k, G * D = 1) :
    latticeFactor k ι ⟶ latticeFactor k κ :=
  prod.lift (toBaseOver _ ≫ matrixGraphHom G hG) (𝟙 _) ≫ imageHom k ι κ

/-- The values of the action of a constant graph. -/
theorem isPointOf_constantAct (G : Matrix (ι ⊕ r) κ k)
    (hG : ∃ D : Matrix κ (ι ⊕ r) k, G * D = 1) {A : Type u} [CommRing A] [Algebra k A]
    {x : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left} {V : Submodule A (ι → A)}
    (hV : IsPointOf x V) :
    IsPointOf (x ≫ (constantAct G hG).left) (matrixImage (G.map (algebraMap k A)) V) := by
  rw [← relationImage_matrixGraph _ (hG.choose.map (algebraMap k A))
      (by rw [← Matrix.map_mul, hG.choose_spec, Matrix.map_one _ (map_zero _) (map_one _)]) V]
  refine isPointOf_lift_imageHom ?_ (by simpa using hV)
  rw [Category.assoc, Over.comp_left, ← Category.assoc,
    show x ≫ (toBaseOver (latticeFactor k ι)).left = _ from hV.comp_hom]
  exact isPointOf_matrixGraphHom_map G hG

omit [DecidableEq ι] in
/-- Maps out of a union of Grassmannians agree if they agree at the points of subspaces. -/
theorem latticeFactor_hom_ext_of_isPointOf {Z : Over (Spec (CommRingCat.of k))}
    {f g : latticeFactor k ι ⟶ Z}
    (h : ∀ (A : CommRingCat.{u}) (_ : Algebra k A) (x : Spec A ⟶ (latticeFactor k ι).left)
      (V : Submodule A (ι → A)), IsPointOf x V → x ≫ f.left = x ≫ g.left) : f = g := by
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (V : Submodule A (ι → A)),
    IsPointOf x V) (fun y => ?_) fun A x ⟨i, V, hV⟩ => h A i x V hV
  obtain ⟨A, x, hx, hy, i, V, V', hV, -⟩ := exists_nhd_isPointOf (𝟙 (latticeFactor k ι)) (𝟙 _) y
  exact ⟨A, x, hx, hy, i, V, by simpa using hV⟩

end Constant

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The equations of a block matrix moved by the matrix of slots. -/
theorem matrixImage_slotMatrix (j : Fin ρ.count) (N : ℕ) {A : Type u} [CommRing A] {d : ℕ}
    (M : Matrix (Fin d) (ρ.Slots j N) A) :
    matrixImage (ρ.slotMatrix j N A) (LinearMap.ker M.mulVecLin) =
      LinearMap.ker (blockMatrix M (ρ.size j) * ρ.slotMatrix j N A).mulVecLin := by
  ext η
  have hb : ∀ w, blockMatrix M (ρ.size j) *ᵥ w =
      Sum.elim (M *ᵥ (w ∘ Sum.inl)) (w ∘ Sum.inr) ∘ finSumFinEquiv.symm := fun w =>
    funext fun x => by
      show (Matrix.fromBlocks M 0 0 1 *ᵥ w) (finSumFinEquiv.symm x) = _
      simp [Matrix.fromBlocks_mulVec]
  have hrows : ρ.slotMatrix j N A *ᵥ η =
      Sum.elim ((ρ.slotMatrix j N A).toRows₁ *ᵥ η) ((ρ.slotMatrix j N A).toRows₂ *ᵥ η) := by
    rw [← Matrix.fromRows_mulVec, Matrix.fromRows_toRows]
  rw [mem_matrixImage, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hb, hrows, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  exact ⟨fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]; funext x; rcases finSumFinEquiv.symm x with y | y <;> simp,
    fun h => ⟨funext fun y => by simpa using congrFun h (finSumFinEquiv (Sum.inl y)),
      funext fun y => by simpa using congrFun h (finSumFinEquiv (Sum.inr y))⟩⟩

/-- One factor of the inclusion of ambients is the action of the constant graph of the slots. -/
theorem factorInclusion_eq_constantAct (j : Fin ρ.count) (N : ℕ) :
    ρ.factorInclusion j N k = constantAct (ρ.slotMatrix j N k) (ρ.slotMatrix_rightInverse j N k) :=
        by
  classical
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) 
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d.1) (ρ.Slots j N) A)
    (J : Fin d.1 → ρ.Slots j N) (h : IsUnit (M.submatrix id J).det),
      x = chartPoint (k := k) M J h ≫ latticeFactorι k (ρ.Slots j N) d) (fun y => ?_) ?_
  · obtain ⟨A, t, ht, ⟨p, hp⟩⟩ : ∃ (A : CommRingCat.{u})
        (t : Spec A ⟶ (latticeFactor k (ρ.Slots j N)).left), IsOpenImmersion t ∧ y ∈ Set.range t :=
      ⟨_, (latticeFactor k (ρ.Slots j N)).left.affineCover.f _,
        (latticeFactor k (ρ.Slots j N)).left.affineCover.map_prop _,
        (latticeFactor k (ρ.Slots j N)).left.affineCover.covers y⟩
    let _ : Algebra k A := (Spec.preimage (t ≫ (latticeFactor k (ρ.Slots j N)).hom)).hom.toAlgebra
    obtain ⟨g, hg, d, M, J, h, e, -⟩ := exists_away_isPointOf t (Spec.map_preimage _).symm p
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) :=
      IsOpenImmersion.of_isLocalization g
    obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hg
    exact ⟨.of (Localization.Away g), _, inferInstance, ⟨q, (congrArg t hq).trans hp⟩,
      inferInstance, d, M, J, h, e⟩
  rintro A x ⟨i, d, M, J, hJ, rfl⟩
  have hmap : (ρ.slotMatrix j N k).map (algebraMap k A) = ρ.slotMatrix j N A := by
    ext a b
    simp [MatrixRealisation.slotMatrix, apply_ite (algebraMap k A)]
  have hblock : IsUnit ((blockMatrix M (ρ.size j)).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by rwa [det_blockMatrix_submatrix]
  have hJ' : IsUnit (((blockMatrix M (ρ.size j) * (ρ.slotMatrix j N k).map (algebraMap k A))
      ).submatrix id (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [hmap, show (blockMatrix M (ρ.size j) * ρ.slotMatrix j N A).submatrix id
        (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) =
        (blockMatrix M (ρ.size j)).submatrix id (Sum.map J id ∘ finSumFinEquiv.symm) from
      Matrix.ext fun a l => ρ.mul_slotMatrix_slotInclusion N A j _ a _]
  have hv := isPointOf_constantAct (ρ.slotMatrix j N k) (ρ.slotMatrix_rightInverse j N k)
    (isPointOf_chartPoint (k := k) d M J hJ)
  rw [hmap, matrixImage_slotMatrix, ← hmap] at hv
  refine IsPointOf.unique ?_ hv
  rw [Category.assoc, MatrixRealisation.latticeFactorι_factorInclusion, ← Category.assoc,
    ← Category.assoc, chartPoint_extend M J hJ _ hblock,
    chartPoint_substitution (RingHom.comp_id _) (ρ.slotMatrix j N k)
      (ρ.slotMatrix_rightInverse j N k) _ _ hblock _ hJ']
  exact isPointOf_chartPoint ⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩ _ _ hJ'

/-- The composite of `c` inclusions of ambients. -/
def windowLevelHom (N : ℕ) : ∀ c : ℕ, ρ.latticeAmbient N k ⟶ ρ.latticeAmbient (N + c) k
  | 0 => 𝟙 _
  | c + 1 => windowLevelHom N c ≫ ρ.ambientInclusion (N + c) k

/-- The slot of the larger window to which a row of the inclusion goes. -/
def slotInsertion (j : Fin ρ.count) (N c : ℕ) :
    ρ.Slots j N ⊕ Fin (ρ.size j) × Fin c → ρ.Slots j (N + c) :=
  Sum.elim (fun p => ⟨p.down.1, ⟨p.down.2 + c, by omega⟩⟩)
    fun p => ⟨p.1, ⟨2 * N + c + p.2, by omega⟩⟩

/-- For powers of `t` the inclusion of windows selects slots. -/
theorem slotWindowInclusion_X_pow_mulVec (j : Fin ρ.count) (N c : ℕ) {A : Type u} [CommRing A]
    [Algebra k A] (η : ρ.Slots j (N + c) → A) :
    (slotWindowInclusion ρ rfl (X ^ N : k[X]) (X ^ c) j).map (algebraMap k A) *ᵥ η =
      η ∘ slotInsertion ρ j N c := by
  funext r
  have hrow : ∀ q : ρ.Slots j (N + c), slotWindowInclusion ρ rfl (X ^ N : k[X]) (X ^ c) j r q =
      if q = slotInsertion ρ j N c r then 1 else 0 := fun q => by
    show (windowInclusion (ρ.size j) N c _ _).row (Sum.map ULift.down id r) q.down = _
    rw [windowInclusion_X_pow (w := 0) (L := 0) (G := (0 : k[X])) (g := 0), Pi.single_apply]
    rcases r with p | p <;> simp [slotInsertion, ULift.ext_iff] <;> congr
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hrow, apply_ite (algebraMap k A),
    map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Function.comp_apply]

/-- Membership in the image under the inclusion of windows of powers of `t`. -/
theorem mem_matrixImage_slotWindowInclusion (j : Fin ρ.count) (N c : ℕ) {A : Type u} [CommRing A]
    [Algebra k A] {V : Submodule A (ρ.Slots j N → A)} {η : ρ.Slots j (N + c) → A} :
    η ∈ matrixImage ((slotWindowInclusion ρ rfl (X ^ N : k[X]) (X ^ c) j).map (algebraMap k A)) V ↔
      η ∘ slotInsertion ρ j N c ∘ Sum.inl ∈ V ∧ ∀ p, η (slotInsertion ρ j N c (Sum.inr p)) = 0 := by
  have e := slotWindowInclusion_X_pow_mulVec ρ j N c (A := A) η
  rw [← Matrix.fromRows_toRows ((slotWindowInclusion ρ rfl _ _ j).map _),
    Matrix.fromRows_mulVec] at e
  rw [mem_matrixImage,
    show _ *ᵥ η = η ∘ slotInsertion ρ j N c ∘ Sum.inl from funext fun p => congrFun e (Sum.inl p),
    funext_iff]
  exact and_congr_right fun _ => forall_congr' fun p => by
    rw [show (_ *ᵥ η) p = _ from congrFun e (Sum.inr p)]
    rfl

/-- **The composite of inclusions of ambients is the action of the constant graph of the inclusion
of windows of powers of `t`.** -/
theorem windowLevelHom_proj (N c : ℕ) (j : Fin ρ.count) :
    windowLevelHom ρ N c ≫ latticeProj ρ (N + c) j = latticeProj ρ N j ≫
      constantAct (slotWindowInclusion ρ rfl (X ^ N : k[X]) (X ^ c) j)
        (exists_rightInverse_slotWindowInclusion ρ rfl (monic_X_pow N) (natDegree_X_pow N)
          (monic_X_pow c) (natDegree_X_pow c) j) := by
  induction c with
  | zero =>
    show 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    refine ((congrArg (latticeProj ρ N j ≫ ·) ?_).trans (Category.comp_id _)).symm
    refine latticeFactor_hom_ext_of_isPointOf fun A i x V hV => IsPointOf.unique
      (isPointOf_constantAct _ _ hV) ?_
    rw [Over.id_left, Category.comp_id]
    refine Eq.mp (congrArg (IsPointOf x) (Submodule.ext fun η => ?_)) hV
    exact Iff.trans ⟨fun h => ⟨h, fun p => p.2.elim0⟩, fun h => h.1⟩
      (mem_matrixImage_slotWindowInclusion ρ j N 0).symm
  | succ c ih =>
    show (_ ≫ ρ.ambientInclusion (N + c) k) ≫ _ = _
    rw [Category.assoc,
      show ρ.ambientInclusion (N + c) k ≫ latticeProj ρ (N + (c + 1)) j =
        latticeProj ρ (N + c) j ≫ ρ.factorInclusion j (N + c) k from Pi.map_π _ j,
      ← Category.assoc, ih, Category.assoc, factorInclusion_eq_constantAct]
    refine congrArg (latticeProj ρ N j ≫ ·) ?_
    refine latticeFactor_hom_ext_of_isPointOf fun A i x V hV => ?_
    rw [Over.comp_left, ← Category.assoc]
    have hl := isPointOf_constantAct (ρ.slotMatrix j (N + c) k)
      (ρ.slotMatrix_rightInverse j (N + c) k) (isPointOf_constantAct _
        (exists_rightInverse_slotWindowInclusion ρ rfl (monic_X_pow N) (natDegree_X_pow N)
          (monic_X_pow c) (natDegree_X_pow c) j) hV)
    refine IsPointOf.unique ?_ (isPointOf_constantAct _ _ hV)
    refine Eq.mp (congrArg (IsPointOf _) (Submodule.ext fun η => Iff.symm ?_)) hl
    have hslot : ∀ x, ((ρ.slotMatrix j (N + c) k).map (algebraMap k A) *ᵥ η) x =
        η (ρ.slotInclusion j (N + c) x) := fun x => by
      simp [Matrix.mulVec, dotProduct, MatrixRealisation.slotMatrix, apply_ite (algebraMap k A)]
    refine Iff.trans ?_ mem_matrixImage.symm
    rw [mem_matrixImage_slotWindowInclusion ρ j N c, funext_iff]
    refine (mem_matrixImage_slotWindowInclusion ρ j N (c + 1)).trans ?_
    have h₁ : ∀ p, η (slotInsertion ρ j N (c + 1) (Sum.inl p)) =
        (((ρ.slotMatrix j (N + c) k).map (algebraMap k A)).toRows₁ *ᵥ η)
          (slotInsertion ρ j N c (Sum.inl p)) := fun p => by
      refine Eq.trans ?_ (hslot (Sum.inl _)).symm
      exact congrArg η (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
        simp [slotInsertion, MatrixRealisation.slotInclusion]; omega))))
    constructor
    · rintro ⟨hv, htop⟩
      refine ⟨⟨?_, fun p => ?_⟩, fun b => ?_⟩
      · convert hv using 1
        exact funext fun p => (h₁ p).symm
      · refine (hslot (Sum.inl _)).trans (Eq.trans ?_ (htop (p.1, p.2.castSucc)))
        exact congrArg η (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
          simp [slotInsertion, MatrixRealisation.slotInclusion]; omega))))
      · refine (hslot (Sum.inr b)).trans (Eq.trans ?_ (htop (b, Fin.last c)))
        exact congrArg η (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
          simp [slotInsertion, MatrixRealisation.slotInclusion]; omega))))
    · rintro ⟨⟨hv, htop⟩, hlast⟩
      refine ⟨?_, ?_⟩
      · convert hv using 1
        exact funext h₁
      · rintro ⟨b, t⟩
        induction t using Fin.lastCases with
        | last =>
          refine Eq.trans ?_ ((hslot (Sum.inr b)).symm.trans (hlast b))
          exact congrArg η (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
            simp [slotInsertion, MatrixRealisation.slotInclusion]; omega))))
        | cast t =>
          refine Eq.trans ?_ ((hslot (Sum.inl _)).symm.trans (htop (b, t)))
          exact congrArg η (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
            simp [slotInsertion, MatrixRealisation.slotInclusion]; omega))))

end SatakePackage.LanglandsSatake

end
