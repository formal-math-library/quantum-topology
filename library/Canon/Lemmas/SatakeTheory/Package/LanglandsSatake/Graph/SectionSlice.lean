import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionChart

/-!
# The slice of a local section

On a principal open of the chart round the point of a loop the matrices of the local section of
loops are slice data: the non-negative rows and those of the image of zero span the point of the
open, and at a point of the affine Grassmannian the rows are classes of a loop with that class.

## Main results

* `LanglandsSatake.exists_sectionSlice`: the open and its slice data.
-/

attribute [local instance low] OreLocalization.instSemiring

noncomputable section

universe u

open Matrix LaurentSeries LanglandsStatement MvPolynomial CategoryTheory

open AlgebraicGeometry (LoopGroup ArcGroup Spec IsOpenImmersion)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N M : ℕ} {μ : H →ₗ[k] k} {g : LoopGroup k H k}

/-- An algebra-valued point of a frame chart is the point of its matrices. -/
theorem map_frameChart {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)
    {R : Type u} [CommRing R] [Algebra k R] (φ : ChartRing ρ J →ₐ[k] R)
    (J' : ∀ j, Fin (d j) → ρ.Slots j N)
    (h : ∀ j, IsUnit (((chartFrame ρ J G j).map φ).submatrix id (J' j)).det) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ρ.frameChart N k hJ G =
      ρ.ambientPoint N (fun j => (chartFrame ρ J G j).map φ) J' h := by
  have hG : ∀ j, (Grassmannian.productNormal J k j).map φ *
      ((G j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map (algebraMap k k)).map (algebraMap k R) =
        (chartFrame ρ J G j).map φ := fun j => by
    rw [chartFrame, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    exact congrArg _ (congrArg _ (funext fun c => (φ.commutes c).symm))
  rw [MatrixRealisation.frameChart, ← Category.assoc, MatrixRealisation.standardChart,
    ρ.map_ambientPoint (K := k) N _ _ _ _ fun j => ρ.isUnit_det_map_productNormal N k hJ φ j,
    MatrixRealisation.frameMap, ρ.ambientPoint_ambientMap N (RingHom.id k) _ _ (RingHom.comp_id _)
      _ _ J' _ fun j => by rw [hG]; exact h j]
  congr 1
  exact funext hG

/-- **The open round the point of a loop with the slice data of a local section.** -/
theorem exists_sectionSlice (hμ : RightComodule.IsNormalizedIntegral μ) (hg : ρ.IsBounded N g) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (D : SliceData ρ M (M + N) R)
      (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left),
      IsOpenImmersion u ∧
      u ≫ (ρ.latticeAmbient (M + N) k).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
      (∀ j, IsPointOf (u ≫ ρ.ambientFactor (M + N) k j) (LinearMap.ker (Matrix.fromRows
        ((D.image j).submatrix (Subtype.val : NonnegSlot ρ M j → _) id)
        (D.upper j)).mulVecLin)) ∧
      (∃ ψ : R →ₐ[k] k, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u =
        (ρ.loopPoint (M + N) g).left) ∧
      ∀ (ψ : R →ₐ[k] k) (γ : LoopGroup k H k), ρ.IsBounded N γ →
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u = (ρ.loopPoint (M + N) γ).left →
        ∃ y : LoopGroup k H k, γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range ∧
          ρ.IsBounded N y ∧
          (∀ j p, (fun q => ψ (D.image j p q)) = translateClass ρ y j (M + N)
            (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1))) ∧
          ∀ j, Submodule.span k (Set.range ((D.upper j).map ψ).row) =
            upperImage ρ y j M (M + N) := by
  classical
  obtain ⟨d, J, G, d', X, Y, f, hJ, hwin, hf, hframe, hcols, hsec⟩ :=
    exists_sectionChart ρ (a := M) (b := M + N) hμ hg le_rfl
  choose e Q hQf hQ using hframe
  choose m σ K hKf using hcols
  -- minors of the image of zero and of the frame that do not vanish at the centre
  have hrows : ∀ j, LinearIndependent k
      ((Matrix.fromRows (X j) (Y j)).map (eval (0 : Grassmannian.ProductVariables J → k))).row :=
    fun j => by
    have h0 : IsUnit ((((Matrix.fromRows (X j) (Y j)).map (eval 0)).submatrix
        (σ j) (K j))).det := by
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.2 fun h => hf (by
        obtain ⟨c, hc⟩ := hKf j
        rw [hc, map_mul, h, zero_mul])
    have h1 := (Matrix.linearIndependent_rows_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 h0)).comp _ (σ j).symm.injective
    refine LinearIndependent.of_comp (LinearMap.funLeft k k (K j)) ?_
    have e₂ : (LinearMap.funLeft k k (K j)) ∘
        ((Matrix.fromRows (X j) (Y j)).map (eval 0)).row =
        (((Matrix.fromRows (X j) (Y j)).map (eval 0)).submatrix (σ j) (K j)).row ∘ (σ j).symm := by
      funext r p
      change ((Matrix.fromRows (X j) (Y j)).map (eval 0)) r (K j p) =
        ((Matrix.fromRows (X j) (Y j)).map (eval 0)) (σ j ((σ j).symm r)) (K j p)
      rw [Equiv.apply_symm_apply]
    exact e₂ ▸ h1
  have hYminor : ∀ j, ∃ K' : Fin (d' j) → ρ.Slots j (M + N),
      eval (0 : Grassmannian.ProductVariables J → k) ((Y j).submatrix id K').det ≠ 0 := fun j => by
    obtain ⟨K', hK'⟩ := Grassmannian.exists_minor_isUnit (M := (Y j).map (eval 0))
      ((hrows j).comp Sum.inr Sum.inr_injective)
    exact ⟨K', by rw [RingHom.map_det, RingHom.mapMatrix_apply]; exact hK'.ne_zero⟩
  choose K' hK' using hYminor
  obtain ⟨J', hJ'⟩ := ρ.exists_minor_pointMatrix_mul hJ G
    (0 : Grassmannian.ProductVariables J → k)
  let δ : Fin ρ.count → ChartRing ρ J := fun j =>
    ((Y j).submatrix id (K' j)).det * ((chartFrame ρ J G j).submatrix id (J' j)).det
  let f' := f * ∏ j, δ j
  have hf' : eval (0 : Grassmannian.ProductVariables J → k) f' ≠ 0 := by
    simp only [f', map_mul, map_prod, δ]
    refine mul_ne_zero hf (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (hK' j) ?_)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_chartFrame]
    exact (hJ' j).ne_zero
  let R := Localization.Away f'
  let φ : ChartRing ρ J →ₐ[k] R := IsScalarTower.toAlgHom k (ChartRing ρ J) R
  have hunit : ∀ {p : ChartRing ρ J}, p ∣ f' → IsUnit (φ p) := fun hp =>
    isUnit_of_dvd_unit (map_dvd φ hp) (IsLocalization.Away.algebraMap_isUnit f')
  have hdet : ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n (ChartRing ρ J)),
      A.det ∣ f' → IsUnit (A.map φ).det := fun A hA => by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact hunit hA
  have hdet' : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ChartRing ρ J)),
      A.det ∣ f' → IsUnit (A.map φ).det := fun A hA => by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact hunit hA
  have hfd : ∀ j, ((Y j).submatrix id (K' j)).det ∣ f' ∧
      ((chartFrame ρ J G j).submatrix id (J' j)).det ∣ f' := fun j =>
    ⟨((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem δ (Finset.mem_univ j))).trans
      (dvd_mul_left _ _),
     ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem δ (Finset.mem_univ j))).trans
      (dvd_mul_left _ _)⟩
  have hinj : ∀ {n : ℕ} {ι : Type u} (A : Matrix (Fin n) ι R) (c : Fin n → ι),
      IsUnit (A.submatrix id c).det → Nontrivial R → Function.Injective c :=
    fun A c hc _ x y hxy => by
      by_contra hne
      have h0 : (A.submatrix id c).det = 0 := Matrix.det_zero_of_column_eq hne fun i => by
        simp [hxy]
      exact not_isUnit_zero (h0 ▸ hc)
  let ψ₀ : R →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers f')
    (f := aeval (R := k) (0 : Grassmannian.ProductVariables J → k)) (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow]
      exact (isUnit_iff_ne_zero.2 (by rwa [← coe_aeval_eq_eval] at hf')).pow n)
  have hψ₀ : ψ₀.comp φ = aeval (R := k) (0 : Grassmannian.ProductVariables J → k) :=
    AlgHom.ext fun x => IsLocalization.lift_eq _ x
  have : Nontrivial R := RingHom.domain_nontrivial ψ₀.toRingHom
  let cols : ∀ j, ρ.Slots j M ⊕ Fin (d' j) → ρ.Slots j (M + N) := fun j => K j ∘ (σ j).symm
  have hKu : ∀ j, IsUnit ((((Matrix.fromRows (X j) (Y j)).map φ).submatrix (σ j) (K j))).det :=
    fun j => by
    rw [Matrix.submatrix_map]
    exact hdet' _ ((hKf j).trans (dvd_mul_right _ _))
  let D : SliceData ρ M (M + N) R :=
    { rank := d'
      image := fun j => (X j).map φ
      upper := fun j => (Y j).map φ
      upperColumns := K'
      upperColumns_injective := fun j => hinj ((Y j).map φ) (K' j)
        (by rw [Matrix.submatrix_map]; exact hdet' _ (hfd j).1) inferInstance
      isUnit_upper := fun j => by rw [Matrix.submatrix_map]; exact hdet' _ (hfd j).1
      columns := cols
      columns_injective := fun j => (hinj (((Matrix.fromRows (X j) (Y j)).map φ).submatrix (σ j) id)
        (K j) (by simpa using hKu j) inferInstance).comp (σ j).symm.injective
      isUnit_columns := fun j => by
        have h := hKu j
        rw [← Matrix.det_submatrix_equiv_self (σ j)]
        refine (congrArg IsUnit (congrArg Matrix.det (Matrix.ext fun i c => ?_))).mpr h
        simp only [cols, Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply,
          Matrix.map_apply, id]
        generalize σ j i = t
        rcases t with p | p <;> rfl }
  -- the open is given by the frame
  let u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ρ.frameChart (M + N) k hJ G
  have hP : ∀ j, IsUnit (((chartFrame ρ J G j).map φ).submatrix id (J' j)).det := fun j => by
    rw [Matrix.submatrix_map]
    exact hdet' _ (hfd j).2
  have hu : u = ρ.ambientPoint (M + N) (fun j => (chartFrame ρ J G j).map φ) J' hP :=
    map_frameChart ρ hJ G φ J' hP
  have hopen : IsOpenImmersion u := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      IsOpenImmersion.of_isLocalization f'
    infer_instance
  have hker : ∀ j, IsPointOf (u ≫ ρ.ambientFactor (M + N) k j) (LinearMap.ker (Matrix.fromRows
      ((D.image j).submatrix (Subtype.val : NonnegSlot ρ M j → _) id) (D.upper j)).mulVecLin) :=
    fun j => by
    have h2 : Matrix.fromRows ((D.image j).submatrix (Subtype.val : NonnegSlot ρ M j → _) id)
        (D.upper j) = (((Q j).map φ) * (chartFrame ρ J G j).map φ).submatrix (e j).symm id := by
      rw [← Matrix.map_mul, ← hQ j]
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.map_apply, id, Equiv.apply_symm_apply]
      rcases r with q | i <;> rfl
    have hk : LinearMap.ker ((chartFrame ρ J G j).map φ).mulVecLin =
        LinearMap.ker (((Q j).map φ) * (chartFrame ρ J G j).map φ).mulVecLin := by
      have hQu : IsUnit ((Q j).map φ) := (Matrix.isUnit_iff_isUnit_det _).2
        (hdet' _ ((hQf j).trans (dvd_mul_right _ _)))
      have hi := Matrix.mulVec_injective_of_isUnit hQu
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      exact ⟨fun h => by rw [h, Matrix.mulVec_zero],
        fun h => hi (h.trans (Matrix.mulVec_zero _).symm)⟩
    rw [h2, ker_mulVecLin_submatrix_equiv, ← hk, hu, MatrixRealisation.ambientPoint_factor]
    exact isPointOf_chartPoint (d j) _ _ _
  have hpoint : ∀ (x : Grassmannian.ProductVariables J → k) (γ : LoopGroup k H k),
      (Spec.map (CommRingCat.ofHom (aeval (R := k) x).toRingHom) ≫
          ρ.frameChart (M + N) k hJ G = (ρ.loopPoint (M + N) γ).left) ↔
        ∀ j, ρ.window (M + N) γ j = Submodule.span k (Set.range (ρ.pointMatrix J x j *
          (G j : Matrix (ρ.Slots j (M + N)) (ρ.Slots j (M + N)) k)).row) := fun x γ => by
    obtain ⟨J₁, hJ₁⟩ := ρ.exists_minor_pointMatrix_mul hJ G x
    rw [ρ.map_aeval_frameChart hJ G x hJ₁, eq_comm]
    exact ρ.loopPoint_left_eq_ambientPoint_iff hJ₁ γ
  have hcomp : ∀ ψ : R →ₐ[k] k, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u =
      Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) ≫ ρ.frameChart (M + N) k hJ G := fun ψ => by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨R, inferInstance, inferInstance, D, u, hopen, ?_, hker, ⟨ψ₀, ?_⟩, fun ψ γ hγ hψ => ?_⟩
  · rw [Category.assoc, MatrixRealisation.frameChart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) φ.comp_algebraMap
  · rw [hcomp, hψ₀]
    exact (hpoint 0 g).2 hwin
  let x : Grassmannian.ProductVariables J → k := fun p => ψ (φ (MvPolynomial.X p))
  have hx : ψ.comp φ = aeval (R := k) x := (aeval_unique (ψ.comp φ)).trans rfl
  have hxe : ∀ p, ψ (φ p) = eval x p := fun p => by
    rw [← coe_aeval_eq_eval, ← hx]
    rfl
  rw [hcomp, hx] at hψ
  obtain ⟨y, hy, hyN, hX, hY⟩ := hsec x γ hγ ((hpoint x γ).1 hψ) (by
    have h := (hunit (p := f) (dvd_mul_right _ _)).map ψ
    rw [hxe] at h
    exact h.ne_zero)
  refine ⟨y, hy, hyN, fun j p => ?_, fun j => ?_⟩
  · rw [← hX j p]
    exact funext fun q => hxe _
  · rw [hY j]
    change Submodule.span k (Set.range (((Y j).map φ).map ψ).row) = _
    rw [Matrix.map_map, show (ψ : R → k) ∘ (φ : ChartRing ρ J → R) = eval x from funext hxe]

end SatakePackage.LanglandsSatake

end
