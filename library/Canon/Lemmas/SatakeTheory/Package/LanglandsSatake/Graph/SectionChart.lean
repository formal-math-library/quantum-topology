import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionMatrices
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Local sections of loops over the affine Grassmannian

Near the point of a loop of level `N` the ambient of level `b ≥ a + N` has an open piece of a
chart with matrices `X`, from the window of radius `a` to that of radius `b`, and `Y`, regular
on it: the rows of `X` and `Y` are independent, those of `X` in degrees `≥ 0` and those of `Y`
span the point of the chart, and at a point of the affine Grassmannian they are the classes of
`y tⁱ e_c`, `-a ≤ i < a`, and a frame of those of `y tᵃ Λ₀`, for a loop `y` with that class.

## Main results

* `LanglandsSatake.exists_sectionChart`: the chart.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement MvPolynomial

open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a b : ℕ} {μ : H →ₗ[k] k} {g : LoopGroup k H k}

/-- A frame of the window with the identity in the columns of a chart at the centre. -/
theorem window_eq_span_pointMatrix_zero {d : ρ.AmbientDim b}
    (J : ∀ j, Fin (d j) → ρ.Slots j b) (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j b) k)
    (j : Fin ρ.count) {W : Submodule k (ρ.Slots j b → k)}
    (hW : W = Submodule.span k
      (Set.range ((G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k).submatrix (J j) id).row)) :
    W = Submodule.span k
      (Set.range (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row) := by
  classical
  refine hW.trans (congrArg (fun M : Matrix (Fin (d j)) (ρ.Slots j b) k =>
    Submodule.span k (Set.range M.row)) ?_)
  ext i q
  have hpm : ∀ p, ρ.pointMatrix J 0 j i p = if J j i = p then 1 else 0 := fun p => by
    simp only [MatrixRealisation.pointMatrix, Grassmannian.productNormal,
      Grassmannian.normalMatrix, Matrix.map_apply, Matrix.of_apply]
    by_cases hp : p ∈ Set.range (J j)
    · rw [dif_pos hp]
      split_ifs <;> simp
    · rw [dif_neg hp, if_neg fun h => hp ⟨i, h⟩]
      simp
  simp [Matrix.mul_apply, hpm]

/-- Where the change of frames is invertible, the changed frame spans as much. -/
theorem le_span_of_det_ne_zero {ι κ : Type*} [Fintype ι] {m : ℕ} {A : Matrix (Fin m) ι k}
    {Q : Matrix (Fin m) (Fin m) k} (hQ : Q.det ≠ 0) {T : Matrix κ ι k} (e : Fin m ≃ κ)
    (h : T.submatrix e id = Q * A) :
    Submodule.span k (Set.range A.row) ≤ Submodule.span k (Set.range T.row) := by
  intro u hu
  rw [← range_vecMulLinear] at hu
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨c, rfl⟩ := (Matrix.vecMul_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ))) z
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← h, Matrix.vecMul_eq_sum]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩)

/-- An invertible change of frames from an independent one. -/
theorem det_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι] {m : ℕ}
    {A : Matrix (Fin m) ι k} {Q : Matrix (Fin m) (Fin m) k}
    (h : LinearIndependent k (Q * A).row) : Q.det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcQ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc (funext (Fintype.linearIndependent_iff.1 h c ?_))
  have h2 : c ᵥ* (Q * A) = 0 := by rw [← Matrix.vecMul_vecMul, hcQ, Matrix.zero_vecMul]
  rw [Matrix.vecMul_eq_sum] at h2
  exact h2

/-- Indices of slots of non-negative degree. -/
theorem range_upper (j : Fin ρ.count) (a : ℕ) {V : Type*}
    (f : Fin (ρ.size j) × Fin (2 * a) → V) :
    Set.range (fun q : UpperSlots ρ j a => f q.1.down) =
      Set.range fun q : {q : Fin (ρ.size j) × Fin (2 * a) // a ≤ q.2.1} => f q.1 :=
  Set.ext fun _ => ⟨fun ⟨q, hq⟩ => ⟨⟨q.1.down, q.2⟩, hq⟩, fun ⟨q, hq⟩ => ⟨⟨⟨q.1⟩, q.2⟩, hq⟩⟩

variable {ρ} in
/-- The rows of non-negative degree are combinations of the rows of the universal matrix. -/
theorem exists_mul_chartFrame {d : ρ.AmbientDim b} {J : ∀ j, Fin (d j) → ρ.Slots j b}
    {G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j b) k} (hg : ρ.IsBounded N g) (hN : N ≤ b)
    {j : Fin ρ.count} {e m : ℕ} (s : Fin e → Fin (ρ.size j) × ℤ)
    (σ : Fin m → UpperSlots ρ j a ⊕ Fin e) :
    ∃ Q : Matrix (Fin m) (Fin (d j)) (ChartRing ρ J),
      (Matrix.fromRows
        ((sectionUpper ρ J G j hg hN a).submatrix (Subtype.val : UpperSlots ρ j a → _) id)
        (sectionFrame ρ J G j hg hN s)).submatrix σ id = Q * chartFrame ρ J G j := by
  have h : ∀ r, ∃ z, Matrix.fromRows
      ((sectionUpper ρ J G j hg hN a).submatrix (Subtype.val : UpperSlots ρ j a → _) id)
      (sectionFrame ρ J G j hg hN s) r = z ᵥ* chartFrame ρ J G j := by
    rintro (q | i)
    · exact ⟨_, if_pos q.2⟩
    · exact ⟨_, rfl⟩
  choose z hz using h
  refine ⟨Matrix.of fun i => z (σ i), Matrix.ext fun i q => ?_⟩
  rw [Matrix.mul_apply_eq_vecMul]
  exact congrFun (hz (σ i)) q

/-- **Local sections**: a chart round the point of a loop with the regular matrices of a loop. -/
theorem exists_sectionChart (hμ : RightComodule.IsNormalizedIntegral μ) (hg : ρ.IsBounded N g)
    (hab : a + N ≤ b) :
    ∃ (d : ρ.AmbientDim b) (J : ∀ j, Fin (d j) → ρ.Slots j b)
      (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j b) k) (d' : Fin ρ.count → ℕ)
      (X : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j b) (ChartRing ρ J))
      (Y : ∀ j, Matrix (Fin (d' j)) (ρ.Slots j b) (ChartRing ρ J)) (f : ChartRing ρ J),
      (∀ j, Function.Injective (J j)) ∧
      (∀ j, ρ.window b g j = Submodule.span k
        (Set.range (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row)) ∧
      eval 0 f ≠ 0 ∧
      (∀ j, ∃ (e : Fin (d j) ≃ UpperSlots ρ j a ⊕ Fin (d' j))
        (Q : Matrix (Fin (d j)) (Fin (d j)) (ChartRing ρ J)), Q.det ∣ f ∧
        (Matrix.fromRows ((X j).submatrix Subtype.val id) (Y j)).submatrix e id =
          Q * chartFrame ρ J G j) ∧
      (∀ j, ∃ (m : ℕ) (e : Fin m ≃ ρ.Slots j a ⊕ Fin (d' j)) (K : Fin m → ρ.Slots j b),
        ((Matrix.fromRows (X j) (Y j)).submatrix e K).det ∣ f) ∧
      ∀ (x : Grassmannian.ProductVariables J → k) (γ : LoopGroup k H k), ρ.IsBounded N γ →
        (∀ j, ρ.window b γ j = Submodule.span k
          (Set.range (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row)) →
        eval x f ≠ 0 →
        ∃ y : LoopGroup k H k, γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range ∧
          ρ.IsBounded N y ∧
          (∀ j q, eval x ∘ X j q = translateClass ρ y j b
            (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1))) ∧
          ∀ j, upperImage ρ y j a b =
            Submodule.span k (Set.range ((Y j).map (eval x)).row) := by
  classical
  have hN : N ≤ b := by omega
  choose J₀ hJ₀ G hW hB using fun j =>
    exists_adaptedFrame (isCompl_window_oppositeClasses ρ (g := g) (b := b) j hg hN)
  let d : ρ.AmbientDim b := fun j => ⟨_, ρ.finrank_window_lt b g j⟩
  let J : ∀ j, Fin (d j) → ρ.Slots j b := J₀
  have hJ : ∀ j, Function.Injective (J j) := hJ₀
  have hwin0 : ∀ j, ρ.window b g j = Submodule.span k
      (Set.range (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row) :=
    fun j => window_eq_span_pointMatrix_zero ρ J G j (hW j)
  choose d' s hs hsli hsspan using fun j => exists_upperBasis (ρ := ρ) (j := j) (b := b) hg hab
  let X := fun j => sectionUpper ρ J G j hg hN a
  let Y := fun j => sectionFrame ρ J G j hg hN (s j)
  have hrow₀ := fun j => eval_sectionRow_zero (j := j) hg hN hJ hB (hwin0 j)
  have hX₀ : ∀ j (q : ρ.Slots j a), eval 0 ∘ X j q = translateClass ρ g j b
      (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1)) :=
    fun j q => eval_sectionUpper hg hN hJ hB hg (hwin0 j) (hrow₀ j) q
  have hY₀ : ∀ j i, eval 0 ∘ Y j i = translateClass ρ g j b
      (Pi.single (s j i).1 (HahnSeries.single (s j i).2 1)) :=
    fun j i => eval_sectionFrame hg hN hJ hB hg (hwin0 j) (hrow₀ j) (s j) i
      (by have := hs j i; omega)
  -- the rows are independent at the centre
  have hT : ∀ j, LinearIndependent k ((Matrix.fromRows (X j) (Y j)).map (eval 0)).row := fun j => by
    have hli := linearIndependent_classes hg hab (hsli j)
      fun i => (hsspan j).le (Submodule.subset_span ⟨i, rfl⟩)
    convert hli using 1
    funext r
    rcases r with q | i
    · exact hX₀ j q
    · exact hY₀ j i
  have hT' : ∀ j, LinearIndependent k
      ((Matrix.fromRows ((X j).submatrix (Subtype.val : UpperSlots ρ j a → _) id) (Y j)).map
        (eval 0)).row := fun j => by
    convert (hT j).comp (Sum.map Subtype.val id)
        (Subtype.val_injective.sumMap Function.injective_id)
      using 1
    funext r
    rcases r with q | i <;> rfl
  have hcard : ∀ j, Fintype.card (UpperSlots ρ j a ⊕ Fin (d' j)) = d j := fun j => by
    refine (finrank_span_eq_card (hT' j)).symm.trans ?_
    change _ = Module.finrank k (ρ.window b g j)
    rw [window_eq_sup (ρ := ρ) (y := g) j hg hab, ← hsspan]
    have e : ((Matrix.fromRows ((X j).submatrix (Subtype.val : UpperSlots ρ j a → _) id) (Y j)).map
        (eval 0)).row = Sum.elim
        (fun q : UpperSlots ρ j a => translateClass ρ g j b (Pi.single q.1.down.1
          (HahnSeries.single ((q.1.down.2.1 : ℤ) - a) 1)))
        fun i => translateClass ρ g j b (Pi.single (s j i).1 (HahnSeries.single (s j i).2 1)) :=
      funext fun r => by
        rcases r with q | i
        · exact hX₀ j q.1
        · exact hY₀ j i
    rw [e, Set.Sum.elim_range, Submodule.span_union]
    rw [range_upper ρ j a fun q => translateClass ρ g j b
      (Pi.single q.1 (HahnSeries.single ((q.2.1 : ℤ) - a) 1))]
  let e : ∀ j, Fin (d j) ≃ UpperSlots ρ j a ⊕ Fin (d' j) := fun j =>
    (Fintype.equivFinOfCardEq (hcard j)).symm
  choose Q hQ using fun j => exists_mul_chartFrame (J := J) (G := G) hg hN (s j) (e j)
  have hQ₀ : ∀ j, eval 0 (Q j).det ≠ 0 := fun j => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    refine det_ne_zero_of_linearIndependent (A := (chartFrame ρ J G j).map (eval 0)) ?_
    rw [← Matrix.map_mul, ← hQ]
    exact (hT' j).comp _ (e j).injective
  have hminor : ∀ j, ∃ (m : ℕ) (e : Fin m ≃ ρ.Slots j a ⊕ Fin (d' j))
      (K : Fin m → ρ.Slots j b),
      eval 0 ((Matrix.fromRows (X j) (Y j)).submatrix e K).det ≠ 0 := fun j => by
    let σ := (Fintype.equivFin (ρ.Slots j a ⊕ Fin (d' j))).symm
    obtain ⟨K, hK⟩ := Grassmannian.exists_minor_isUnit
      (M := ((Matrix.fromRows (X j) (Y j)).map (eval 0)).submatrix σ id)
      ((hT j).comp σ σ.injective)
    refine ⟨_, σ, K, ?_⟩
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hK.ne_zero
  choose m σ K hK using hminor
  let δ := fun j => (Q j).det * ((Matrix.fromRows (X j) (Y j)).submatrix (σ j) (K j)).det
  have hδ : ∀ j, δ j ∣ ∏ j, δ j := fun j => Finset.dvd_prod_of_mem δ (Finset.mem_univ j)
  refine ⟨d, J, G, d', X, Y, ∏ j, δ j, hJ, hwin0, ?_,
    fun j => ⟨e j, Q j, (dvd_mul_right _ _).trans (hδ j), hQ j⟩,
    fun j => ⟨m j, σ j, K j, (dvd_mul_left _ _).trans (hδ j)⟩, fun x γ hγ hx hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by
      rw [map_mul]
      exact mul_ne_zero (hQ₀ j) (hK j)
  obtain ⟨y, harc, hyN, -, hw, -, hrow⟩ := exists_loop_sectionRow ρ J G hg hN hμ hJ hB x hγ hx
  have hxy : ∀ j, ρ.window b y j = _ := fun j => (hw j).trans (hx j)
  refine ⟨y, harc, hyN, fun j q => eval_sectionUpper hg hN hJ hB hyN (hxy j) (hrow j) q,
    fun j => ?_⟩
  refine span_eq_upperImage hyN hab (Xx := (X j).map (eval x)) (fun i => ?_)
    (fun q => eval_sectionUpper hg hN hJ hB hyN (hxy j) (hrow j) q) ?_
  · change eval x ∘ Y j i ∈ _
    rw [eval_sectionFrame hg hN hJ hB hyN (hxy j) (hrow j) (s j) i (by have := hs j i; omega)]
    exact translateClass_mem_upperImage y (s j i).1 (hs j i)
  · rw [hxy]
    refine le_span_of_det_ne_zero (Q := (Q j).map (eval x)) ?_ (e j) ?_
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rw [map_prod] at hf
      have := Finset.prod_ne_zero_iff.1 hf j (Finset.mem_univ j)
      rw [map_mul] at this
      exact left_ne_zero_of_mul this
    · rw [← map_chartFrame, ← Matrix.map_mul, ← hQ]
      exact Matrix.ext fun i q => by
        simp only [Matrix.submatrix_apply, Matrix.map_apply, id]
        generalize e j i = r
        rcases r with q' | i' <;> rfl

end SatakePackage.LanglandsSatake
