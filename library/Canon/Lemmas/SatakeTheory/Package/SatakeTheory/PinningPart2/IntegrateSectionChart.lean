import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.RootFlow
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSectionLoops

/-!
# Translating along the cell of a translation

Let `h` be an arc conjugated by `t^l` into the negative loops, as a product of root points moving
`t^l`. The point of `h t^l` lies in the chart of `t^l`, and its coordinates on the lowest slot of
each weight are the coefficients of the matrices of `h` in weight bases. So the coefficients of
`h` are polynomials in the coordinates of `h t^l`, and on an open of the chart the point of
`h t^a`, for any bounded translation `t^a`, depends algebraically on that of `h t^l`.

## Main results

* `SatakeTheory.exists_cellChartPoint_coeff`: the coordinates of `h t^l`.
* `SatakeTheory.exists_jetMatrix_polynomial`: the jets of `h` are polynomials in them.
* `SatakeTheory.exists_cellTranslate`: the morphism taking `h t^l` to `h t^a`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra

open scoped Matrix

open LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

universe u

namespace SatakePackage.SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}

section

variable (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {l : X →+ ℤ}

/-- The matrix of an arc in a weight basis has no terms of negative degree. -/
theorem coeff_pointMatrix_arc (h : ArcGroup k H k) (j : Fin ρ.count) (a b : Fin (ρ.size j))
    {e : ℤ} (he : e < 0) :
    ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h) a b).coeff e = 0 := by
  rw [FDComod.WeightFrame.pointMatrix_apply]
  change (HahnSeries.ofPowerSeries ℤ k _).coeff e = 0
  rw [PowerSeries.coeff_coe, if_pos he]

/-- An arc conjugated by `t^l` into the negative loops raises `l`. -/
theorem isRaising_pointMatrix_arc {h : ArcGroup k H k}
    (hh : (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops)
    (j : Fin ρ.count) :
    ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h)).IsRaising
      fun a => l ((F j).weight a) := by
  intro a b hab
  simp only at hab
  refine HahnSeries.ext (funext fun e => ?_)
  rcases lt_or_ge e 0 with he | he
  · rw [coeff_pointMatrix_arc F h j a b he]
    rcases eq_or_ne a b with rfl | hne
    · rw [Matrix.one_apply_eq, HahnSeries.coeff_one, if_neg he.ne]
    · rw [Matrix.one_apply_ne hne, HahnSeries.coeff_zero]
  · exact coeff_pointMatrix_eq_one F hh j a b (by omega)

/-- **The coordinates of `h t^l`**: in the chart of `t^l`, on the lowest slot of each weight they
are the coefficients of the matrix of `h`. -/
theorem exists_cellChartPoint_coeff {N : ℕ} (hb : ρ.IsBounded N (P.loopPoint l))
    {h : ArcGroup k H k}
    (hh : (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops)
    (hh' : (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops) :
    ∃ y : (Σ j, LatticeSlot F l N j × OtherSlot F l N j) → k,
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) =
        cellChartPoint N F l y ∧
      ∀ j (p : LatticeSlot F l N j) (q : OtherSlot F l N j),
        ((p.1.down.2 : ℕ) : ℤ) = l ((F j).weight p.1.down.1) + N →
        y ⟨j, p, q⟩ = ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h) q.1.down.1
          p.1.down.1).coeff ((q.1.down.2 : ℕ) - (p.1.down.2 : ℕ) : ℤ) := by
  classical
  set g := ArcGroup.toLoopGroup k H k h * P.loopPoint l with hgdef
  have hg : ρ.IsBounded N g := by
    have := hb.arc_mul_mul_arc h 1
    rwa [map_one, mul_one] at this
  have hu : ∀ j, ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h)).IsRaising
      (fun a => l ((F j).weight a)) ∧ ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h)⁻¹).IsRaising
      (fun a => l ((F j).weight a)) := fun j =>
    ⟨isRaising_pointMatrix_arc F hh j, by rw [← map_inv]; exact isRaising_pointMatrix_arc F hh' j⟩
  choose M hM1 hM0 _ hspan using exists_cellMatrix F hu hg
  refine ⟨fun i => M i.1 i.2.1 i.2.2.1, ?_, fun j p q hp => ?_⟩
  · refine (ρ.loopClosedPoint_eq_frameChart_iff _ _ _ _).2 fun j => ?_
    set y : (Σ j, LatticeSlot F l N j × OtherSlot F l N j) → k :=
      fun i => M i.1 i.2.1 i.2.2.1 with hy
    have hrow : ρ.pointMatrix (cellColumns F l N) (y ∘ cellVariables F l N) j =
        Matrix.of fun i => M j ((Fintype.equivFin (LatticeSlot F l N j)).symm i) := by
      ext i q
      set a := (Fintype.equivFin (LatticeSlot F l N j)).symm i
      have e := fun c => congrFun (congrFun (submatrix_pointMatrix_cellColumns F l y j) a) c
      have hi : cellRows N F l j a = i := Equiv.apply_symm_apply _ i
      by_cases hq : InLatticeSlot l (F j).weight N q
      · have := e (Sum.inl ⟨q, hq⟩)
        simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, hi,
          Matrix.fromCols_apply_inl] at this
        refine this.trans ?_
        change _ = M j a q
        rw [Matrix.one_apply]
        split_ifs with h'
        · rw [show q = a.1 from (congrArg Subtype.val h').symm]
          exact (hM1 j a).symm
        · exact (hM0 j a ⟨q, hq⟩ h').symm
      · have := e (Sum.inr ⟨q, hq⟩)
        simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inr, hi,
          Matrix.fromCols_apply_inr] at this
        exact this
    rw [hrow, window_eq_map_frameWindow F N g j, hspan, Submodule.map_span]
    refine congrArg (Submodule.span k) ?_
    rw [← Set.range_comp]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      refine ⟨Fintype.equivFin (LatticeSlot F l N j) a, funext fun c => ?_⟩
      refine Matrix.mul_apply.trans (Finset.sum_congr rfl fun x _ => ?_)
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      rfl
    · rintro ⟨i, rfl⟩
      refine ⟨(Fintype.equivFin (LatticeSlot F l N j)).symm i, funext fun c => ?_⟩
      exact Matrix.mul_apply.symm
  · obtain ⟨⟨⟨a, s⟩⟩, hps⟩ := p
    simp only at hp
    set v : ρ.Slots j N → k := fun c =>
      ((F j).pointMatrix g c.down.1 a).coeff ((c.down.2 : ℤ) - N - (0 : ℕ)) with hv
    have hvc : ∀ c : ρ.Slots j N, v c = ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h) c.down.1
        a).coeff ((c.down.2 : ℕ) - (s : ℕ) : ℤ) := fun c => by
      simp only [hv]
      rw [hgdef, (F j).pointMatrix_mul (ρ.isComatrix j), (F j).pointMatrix_loopPoint,
        Matrix.mul_diagonal, mul_comm, HahnSeries.coeff_single_mul, one_mul]
      congr 1
      omega
    have hmem : v ∈ Submodule.span k (Set.range (M j)) := hspan j ▸ frameColumn_mem F N g j a 0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
    have hcp : ∀ p', c p' = if p' = (⟨⟨⟨a, s⟩⟩, hps⟩ : LatticeSlot F l N j) then 1 else 0 := by
      intro p'
      have hp' := congrFun hc p'.1
      rw [Finset.sum_apply, Finset.sum_eq_single p' (fun q _ hq => by simp [hM0 j q p' hq])
        (by simp), Pi.smul_apply, hM1, smul_eq_mul, mul_one] at hp'
      obtain ⟨⟨⟨a', s'⟩⟩, hs'⟩ := p'
      rw [hp', hvc, coeff_pointMatrix_eq_one F hh j _ _ (by
        have : l ((F j).weight a') + N ≤ ((s' : ℕ) : ℤ) := hs'
        simp only
        omega)]
      rcases eq_or_ne a' a with rfl | hne
      · rw [Matrix.one_apply_eq, HahnSeries.coeff_one]
        split_ifs with h₁ h₂ h₂ <;> try rfl
        · refine absurd ?_ h₂
          refine Subtype.ext (ULift.ext _ _ (Prod.ext rfl (Fin.ext ?_)))
          simp only at h₁ ⊢
          omega
        · have := congrArg (fun x : LatticeSlot F l N j => ((x.1.down.2 : ℕ) : ℤ)) h₂
          simp only at this h₁
          omega
      · rw [Matrix.one_apply_ne hne, HahnSeries.coeff_zero, if_neg]
        exact fun h0 => hne (congrArg (fun x : LatticeSlot F l N j => x.1.down.1) h0)
    have h0 := congrFun hc q.1
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨⟨⟨a, s⟩⟩, hps⟩ : LatticeSlot F l N j)
      (fun q' _ hq' => by simp [hcp q', hq']) (by simp), Pi.smul_apply, hcp, if_pos rfl,
      one_smul, hvc] at h0
    exact h0

variable (l) in
/-- **The jets of `h` are polynomials in the coordinates of `h t^l`.** -/
theorem exists_jetMatrix_polynomial {N : ℕ} (hb : ρ.IsBounded N (P.loopPoint l)) (M : ℕ) :
    ∃ C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M)
        (MvPolynomial (Σ j, LatticeSlot F l N j × OtherSlot F l N j) k),
      ∀ h : ArcGroup k H k,
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops →
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops →
        ∃ y, ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) =
            cellChartPoint N F l y ∧
          ∀ j, (C j).map (MvPolynomial.eval y) =
            (ρ.jetMatrix j M).map (ArcGroup.jetPoint h (2 * M)) := by
  classical
  let σ := Σ j, LatticeSlot F l N j × OtherSlot F l N j
  have key : ∀ (j : Fin ρ.count) (a b : Fin (ρ.size j)) (n : ℕ),
      ∃ π : MvPolynomial σ k, ∀ (h : ArcGroup k H k) (y : σ → k),
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops →
        (∀ (p : LatticeSlot F l N j) (q : OtherSlot F l N j),
          ((p.1.down.2 : ℕ) : ℤ) = l ((F j).weight p.1.down.1) + N →
          y ⟨j, p, q⟩ = ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h) q.1.down.1
            p.1.down.1).coeff ((q.1.down.2 : ℕ) - (p.1.down.2 : ℕ) : ℤ)) →
        MvPolynomial.eval y π =
          ((F j).pointMatrix (ArcGroup.toLoopGroup k H k h) a b).coeff (n : ℤ) := by
    intro j a b n
    by_cases hn : l ((F j).weight a) - l ((F j).weight b) ≤ (n : ℤ)
    · refine ⟨MvPolynomial.C (((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k))
        a b).coeff (n : ℤ)), fun h y hh _ => ?_⟩
      rw [MvPolynomial.eval_C, coeff_pointMatrix_eq_one F hh j a b hn]
    · obtain ⟨hb₁, -⟩ := weight_bounds F l hb j b
      obtain ⟨-, ha₂⟩ := weight_bounds F l hb j a
      let s : ℕ := (l ((F j).weight b) + N).toNat
      have hs : ((s : ℕ) : ℤ) = l ((F j).weight b) + N := Int.toNat_of_nonneg (by omega)
      let p : LatticeSlot F l N j := ⟨⟨b, ⟨s, by omega⟩⟩, by
        change l ((F j).weight b) + N ≤ ((s : ℕ) : ℤ)
        omega⟩
      let q : OtherSlot F l N j := ⟨⟨a, ⟨s + n, by omega⟩⟩, by
        change ¬(l ((F j).weight a) + N ≤ ((s + n : ℕ) : ℤ))
        omega⟩
      refine ⟨MvPolynomial.X ⟨j, p, q⟩, fun h y _ hy => ?_⟩
      rw [MvPolynomial.eval_X, hy p q hs]
      congr 1
      change ((s + n : ℕ) : ℤ) - ((s : ℕ) : ℤ) = (n : ℤ)
      omega
  choose π hπ using key
  refine ⟨fun j => Matrix.of fun p q => if p.down.2 ≤ q.down.2 then
      ∑ a, ∑ b, MvPolynomial.C ((F j).basis q.down.1 a * (F j).inv b p.down.1) *
        π j a b (q.down.2.1 - p.down.2.1) else 0, fun h hh hh' => ?_⟩
  obtain ⟨y, hy, hcoeff⟩ := exists_cellChartPoint_coeff F hb hh hh'
  refine ⟨y, hy, fun j => Matrix.ext fun p q => ?_⟩
  simp only [Matrix.map_apply, Matrix.of_apply, jetMatrix]
  split_ifs with hpq
  · rw [map_sum, ArcGroup.jetPoint_coordinate h (by omega)]
    set n := q.down.2.1 - p.down.2.1
    have e : ρ.matrix (ArcGroup.toLoopGroup k H k h) j =
        (F j).basis.map (algebraMap k (LaurentSeries k)) *
          (F j).pointMatrix (ArcGroup.toLoopGroup k H k h) *
          (F j).inv.map (algebraMap k (LaurentSeries k)) := by
      simp only [FDComod.WeightFrame.pointMatrix, ← Matrix.mul_assoc,
        FDComod.WeightFrame.mul_inv_map, Matrix.one_mul]
      rw [Matrix.mul_assoc, FDComod.WeightFrame.mul_inv_map, Matrix.mul_one]
      rfl
    have e1 := congrArg (fun r : LaurentSeries k => r.coeff (n : ℤ))
      (congrFun (congrFun e q.down.1) p.down.1)
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, HahnSeries.coeff_sum,
      LaurentSeries.algebraMap_apply] at e1
    simp only [mul_comm _ (HahnSeries.C ((F j).inv _ _)), HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul] at e1
    rw [matrix_arc] at e1
    change (HahnSeries.ofPowerSeries ℤ k _).coeff ((n : ℕ) : ℤ) = _ at e1
    rw [HahnSeries.ofPowerSeries_apply_coeff] at e1
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, MvPolynomial.eval_C, hπ j _ _ n h y hh (hcoeff j)]
    ring
  · rw [map_zero, map_zero]

end

/-- **The morphism taking `h t^l` to `h t^a`** on an open of the chart of `t^l`. -/
theorem exists_cellTranslate {l : X →+ ℤ} {N M : ℕ} (hb : ρ.IsBounded N (P.loopPoint l))
    {a : X →+ ℤ}
    (ha : ρ.IsBounded M (P.loopPoint a)) :
    ∃ (Ω : (ρ.latticeAmbient N k).left.Opens) (g : Ω.toScheme ⟶ (ρ.latticeAmbient M k).left),
      g ≫ (ρ.latticeAmbient M k).hom = Ω.ι ≫ (ρ.latticeAmbient N k).hom ∧
      ∀ h : ArcGroup k H k,
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops →
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops →
        ∃ z : Ω.toScheme,
          Ω.ι z = ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) ∧
          g z = ρ.loopClosedPoint M (ArcGroup.toLoopGroup k H k h * P.loopPoint a) := by
  classical
  have F := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨C₀, hC₀⟩ := exists_jetMatrix_polynomial F l hb M
  let R := MvPolynomial (Grassmannian.ProductVariables (cellColumns F l N)) k
  let τ : MvPolynomial (Σ j, LatticeSlot F l N j × OtherSlot F l N j) k →ₐ[k] R :=
    MvPolynomial.rename (cellVariables F l N).symm
  let f : R := ∏ j, τ (C₀ j).det
  let S := Localization.Away f
  let φ : R →ₐ[k] S := IsScalarTower.toAlgHom k R S
  let C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M) S := fun j => ((C₀ j).map τ).map φ
  have hC : ∀ j, ∃ D, C j * D = 1 := fun j => by
    have hunit : IsUnit (C j).det := by
      have e : (C j).det = φ (τ (C₀ j).det) := by
        rw [τ.map_det, φ.map_det]
        rfl
      rw [e]
      exact isUnit_of_dvd_unit
          (map_dvd φ (Finset.dvd_prod_of_mem (fun j => τ (C₀ j).det) (Finset.mem_univ j)))
        (IsLocalization.Away.algebraMap_isUnit f)
    exact ⟨(C j)⁻¹, Matrix.mul_nonsing_inv _ hunit⟩
  obtain ⟨d, J₀, hJ₀, x₀, hx₀⟩ := ρ.exists_pointMatrix (P.loopPoint a) M
  let M₀ : ∀ j, Matrix (Fin (d j)) (ρ.Slots j M) k := fun j => ρ.pointMatrix J₀ x₀ j
  have h₀ : ∀ j, IsUnit (((M₀ j).map (algebraMap k S)).submatrix id (J₀ j)).det := fun j => by
    rw [Matrix.submatrix_map, ρ.pointMatrix_submatrix hJ₀,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
    exact isUnit_one
  let g₀ : Spec (CommRingCat.of S) ⟶ (ρ.latticeAmbient M k).left :=
    ρ.ambientPoint (K := S) M (fun j => (M₀ j).map (algebraMap k S)) J₀ h₀ ≫
      ρ.ambientMap M (algebraMap k S) C hC
  let c : Spec (CommRingCat.of S) ⟶ (ρ.latticeAmbient N k).left :=
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫
      ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    IsOpenImmersion.of_isLocalization f
  have : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (_ ≫ _))
  have hc : c ≫ (ρ.latticeAmbient N k).hom = Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
    rw [Category.assoc, frameChart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  refine ⟨c.opensRange, c.isoOpensRange.inv ≫ g₀, ?_, fun h hh hh' => ?_⟩
  · rw [Category.assoc, Category.assoc, ambientMap_hom, ← Category.assoc, ← Category.assoc,
      Category.assoc c.isoOpensRange.inv, ambientPoint_hom, Algebra.algebraMap_self,
      show CommRingCat.ofHom (RingHom.id S) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id,
      ← hc, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  · obtain ⟨y, hy, hCy⟩ := hC₀ h hh hh'
    let y' : Grassmannian.ProductVariables (cellColumns F l N) → k := y ∘ cellVariables F l N
    have hτ : ∀ p, MvPolynomial.eval y' (τ p) = MvPolynomial.eval y p := fun p => by
      refine (MvPolynomial.eval_rename _ _ _).trans ?_
      rw [show y' ∘ (cellVariables F l N).symm = y from funext fun i =>
        congrArg y ((cellVariables F l N).apply_symm_apply i)]
    have hdet : ∀ j, IsUnit ((C₀ j).map (MvPolynomial.eval y)).det := fun j => by
      rw [hCy]
      obtain ⟨D, hD⟩ := ρ.jetMatrix_rightInverse j M
      have hD' := congrArg (fun A => Matrix.map A (ArcGroup.jetPoint h (2 * M))) hD
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hD'
      exact Matrix.isUnit_det_of_right_inverse hD'
    have hf : IsUnit (MvPolynomial.eval y' f) := by
      simp only [f, map_prod, hτ]
      refine IsUnit.prod_iff.2 fun j _ => ?_
      rw [RingHom.map_det]
      exact hdet j
    let ε : S →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers f)
      (f := (MvPolynomial.aeval (R := k) y' : R →ₐ[k] k)) (by
        rintro ⟨_, n, rfl⟩
        rw [map_pow, MvPolynomial.aeval_eq_eval]
        exact hf.pow n)
    have hε : ∀ r, ε (algebraMap R S r) = MvPolynomial.eval y' r := fun r => by
      simp only [ε, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      exact MvPolynomial.aeval_eq_eval y' ▸ rfl
    let x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of S) :=
      Spec.map (CommRingCat.ofHom ε.toRingHom)
    let z₀ : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    refine ⟨c.isoOpensRange.hom.base (x.base z₀), ?_, ?_⟩
    · change (x ≫ c.isoOpensRange.hom ≫ c.opensRange.ι).base z₀ = _
      rw [Scheme.Hom.isoOpensRange_hom_ι, hy, cellChartPoint, ← ρ.aeval_closedPoint]
      change (x ≫ c).base z₀ = (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (R := k) y').toRingHom) ≫
          ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)).base z₀
      refine congrArg (fun q : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient N k).left => q.base z₀)
        ((Category.assoc x (Spec.map _) _).symm.trans ?_)
      refine congrArg (· ≫ _) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_))
      exact CommRingCat.hom_ext (RingHom.ext fun r =>
        (hε r).trans (congrFun (MvPolynomial.aeval_eq_eval y') r).symm)
    · let algS : Algebra S k := ε.toRingHom.toAlgebra
      have hcomp : (algebraMap S k).comp (algebraMap k S) = algebraMap k k := ε.comp_algebraMap
      have hM₀ : ∀ j, ((M₀ j).map (algebraMap k S)).map (algebraMap S k) = M₀ j := fun j =>
        Matrix.ext fun p q => ε.commutes (M₀ j p q)
      have hCε : ∀ j, (C j).map (algebraMap S k) =
          (ρ.jetMatrix j M).map (ArcGroup.jetPoint h (2 * M)) := fun j => by
        rw [← hCy]
        exact Matrix.ext fun p q => (hε _).trans (hτ _)
      have hli : ∀ j, LinearIndependent k
          (M₀ j * (C j).map (algebraMap S k) : Matrix (Fin (d j)) (ρ.Slots j M) k).row := by
        intro j
        refine Fintype.linearIndependent_iff.2 fun w hw i => ?_
        obtain ⟨D, hD⟩ := hC j
        have h1 : w ᵥ* (M₀ j * (C j).map (algebraMap S k)) = 0 := by
          funext q
          simpa [Matrix.vecMul, dotProduct, Matrix.row] using congrFun hw q
        have h2 := congrArg (fun v => v ᵥ* D.map (algebraMap S k)) h1
        simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.map_mul, hD,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.zero_vecMul] at h2
        have h3 := congrFun h2 (J₀ j i)
        have hone := fun b => congrFun (congrFun (ρ.pointMatrix_submatrix hJ₀ x₀ j) b) i
        simp only [Matrix.submatrix_apply, id] at hone
        simpa [Matrix.vecMul, dotProduct, M₀, hone, Matrix.one_apply] using h3
      choose J' hJ' using fun j => Grassmannian.exists_minor_isUnit (hli j)
      have hpt : x ≫ g₀ = ρ.ambientPoint (K := k) M
          (fun j => M₀ j * (C j).map (algebraMap S k)) J' hJ' := by
        have h₁ : ∀ j, IsUnit ((((M₀ j).map (algebraMap k S)).map
            (Algebra.ofId S k)).submatrix id (J₀ j)).det := fun j => by
          rw [show ((M₀ j).map (algebraMap k S)).map (Algebra.ofId S k) = M₀ j from hM₀ j,
            ρ.pointMatrix_submatrix hJ₀, Matrix.det_one]
          exact isUnit_one
        rw [show x = Spec.map (CommRingCat.ofHom (Algebra.ofId S k).toRingHom) from rfl,
          ← Category.assoc, ρ.map_ambientPoint M _ J₀ h₀ (Algebra.ofId S k) h₁,
          ρ.ambientPoint_ambientMap M (algebraMap k S) C hC hcomp _ J₀ J' h₁ (fun j => by
            rw [show ((M₀ j).map (algebraMap k S)).map (Algebra.ofId S k) = M₀ j from hM₀ j]
            exact hJ' j)]
        congr 1
        funext j
        rw [show ((M₀ j).map (algebraMap k S)).map (Algebra.ofId S k) = M₀ j from hM₀ j]
      change (x ≫ c.isoOpensRange.hom ≫ c.isoOpensRange.inv ≫ g₀).base z₀ = _
      rw [Iso.hom_inv_id_assoc, hpt, loopClosedPoint]
      refine congrArg (fun q => q.base (IsLocalRing.closedPoint k))
        ((ρ.loopPoint_left_eq_ambientPoint_iff hJ' _).2 fun j => ?_).symm
      rw [ρ.window_arc_mul M j (((ρ.isBounded_iff M).1 ha j).1) h, hx₀ j, Submodule.map_span,
        ← Set.range_comp, hCε]
      refine congrArg (Submodule.span k) (congrArg Set.range (funext fun i => funext fun q => ?_))
      exact Matrix.mul_apply.symm

end SatakePackage.SatakeTheory
