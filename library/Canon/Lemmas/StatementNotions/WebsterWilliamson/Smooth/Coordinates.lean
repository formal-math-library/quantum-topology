import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.CoordinateLift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.HomogeneousFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumLoci
import Canon.StatementNotions.WebsterWilliamson.OpenCell
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Unramified.Field

/-!
# Homogeneous functions with an invertible minor are smooth coordinates

The charts of the quotient stack of a closed braid have lifts along ideals of square zero. So
homogeneous polynomials in the entries of the matrices are smooth coordinates where a minor of their
Jacobian matrix is invertible, also on the zeros of the entries of letters that the minor does not
contain.

## Main results

* `MvPolynomial.aeval_add_sum_single`: the formula of Taylor up to products of increments.
* `WebsterWilliamson.braidStack.isSmoothCoordinate_of_isUnit_det`: the smooth coordinates.
-/

open Matrix MvPolynomial StatementNotions.EtaleCohomology

noncomputable section

/-- The formula of Taylor for polynomials in several variables, up to products of increments. -/
theorem MvPolynomial.aeval_add_sum_single {R A σ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq σ] [Fintype ι] {I : Ideal A} (hI : I ^ 2 = ⊥) (v : σ → A) (e : ι → σ) {d : ι → A}
    (hd : ∀ j, d j ∈ I) (p : MvPolynomial σ R) :
    aeval (v + ∑ j, Pi.single (e j) (d j)) p =
      aeval v p + ∑ j, aeval v (pderiv (e j) p) * d j := by
  have h0 (x y : A) (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have := Ideal.mul_mem_mul hx hy
    rwa [← sq, hI] at this
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p s hp =>
    have h1 : ∑ j, aeval v (pderiv (e j) p) * d j ∈ I :=
      I.sum_mem fun j _ ↦ I.mul_mem_left _ (hd j)
    have h2 : (∑ j, Pi.single (e j) (d j) : σ → A) s ∈ I := by
      rw [Finset.sum_apply]
      refine I.sum_mem fun j _ ↦ ?_
      rw [Pi.single_apply]
      split_ifs
      exacts [hd j, I.zero_mem]
    have h3 (j : ι) : aeval v (pderiv (e j) (p * X s)) * d j =
        v s * (aeval v (pderiv (e j) p) * d j) + aeval v p * (Pi.single (e j) (d j) : σ → A) s := by
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp [add_mul] <;> ring
    rw [map_mul, hp, aeval_X, map_mul, aeval_X, Pi.add_apply]
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_apply]
    linear_combination h0 _ _ h1 h2

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k]

/-- A point that is equivalent to the one of a chart lifts with it along an ideal of square zero. -/
theorem QuotientStack.Chart.exists_algHom_lift [Fintype k] {F : Type} [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {S : QuotientStack k} (p : Chart S F) {B : Type} [CommRing B]
    [Algebra k B] [Algebra F B] [IsScalarTower k F B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    (f : p.ring →ₐ[F] B ⧸ I) (g : S.Group (B ⧸ I)) (y : S.Points B)
    (h : mapPoint (Ideal.Quotient.mkₐ k I) y = g • mapPoint (f.restrictScalars k) p.point) :
    ∃ (f' : p.ring →ₐ[F] B) (g' : S.Group B), (Ideal.Quotient.mkₐ F I).comp f' = f ∧
      mapGroup (Ideal.Quotient.mkₐ k I) g' = g ∧
        g' • mapPoint (f'.restrictScalars k) p.point = y := by
  obtain ⟨f₁, g₁, h₁, h₂, h₃⟩ := p.isSmooth B I hI y (f.restrictScalars k) g h.symm
  have := Algebra.IsAlgebraic.isSeparable_of_perfectField (K := k) (L := F)
  have := Algebra.FormallyUnramified.of_isSeparable k F
  have h₄ : f₁.comp (IsScalarTower.toAlgHom k F p.ring) = IsScalarTower.toAlgHom k F B :=
    Algebra.FormallyUnramified.ext I ⟨2, hI⟩ fun c ↦
      congr($h₁ (algebraMap F p.ring c)).trans (f.commutes c)
  exact ⟨⟨f₁.toRingHom, fun c ↦ congr($h₄ c)⟩, g₁, AlgHom.ext fun c ↦ congr($h₁ c), h₂, h₃⟩

namespace braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}

/-- Matrices of a closed braid lift along a nilpotent ideal, with given entries. -/
theorem exists_entries_eq (hI : IsNilpotent I) (y : (braidStack w k).Points (B ⧸ I))
    {v : Place w → B} (hv : ∀ i, Ideal.Quotient.mk I (v i) = entries y i) :
    ∃ y' : (braidStack w k).Points B,
      mapPoint (Ideal.Quotient.mkₐ k I) y' = y ∧ entries y' = v := by
  have h₁ (a) : (blockMatrix v a).map (Ideal.Quotient.mk I) = ((y : LevelMatrices w _) a).1.1 := by
    rw [map_blockMatrix]
    simp_rw [hv]
    exact blockMatrix_entries (y : LevelMatrices w _) a
  have h₂ (a) : IsUnit (blockMatrix v a).det := by
    rw [← hI.isUnit_quotient_mk_iff, RingHom.map_det, RingHom.mapMatrix_apply, h₁]
    exact (Matrix.isUnit_iff_isUnit_det _).1 ((y : LevelMatrices w _) a).1.isUnit
  exact ⟨fun a ↦ ⟨GeneralLinearGroup.mk'' _ (h₂ a), blockMatrix_eq_zero v a⟩,
    funext fun a ↦ Subtype.ext (Units.ext (h₁ a)), funext fun i ↦ dif_pos i.2⟩

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {r : ℕ}

/-- **Smooth coordinates**: homogeneous functions with an invertible minor of the Jacobian matrix
are smooth coordinates, also on the zeros of entries of letters that the minor does not contain. -/
theorem isSmoothCoordinate_of_isUnit_det {c : Fin r → MvPolynomial (Place w) k}
    {m : Fin r → Fin (w.length + 1) × Fin n → ℤ}
    (hc : ∀ i, (c i).IsWeightedHomogeneous placeWeight (m i)) {e : Fin r → Place w}
    {J : Finset (Fin w.length)} (he : ∀ i, ∀ a ∈ J, e i ≠ entryPlace a)
    (p : Chart (braidStack w k) F) (hp : IsUnit (aeval (entries p.point)
      (Matrix.of fun i j ↦ pderiv (e j) (c i)).det)) (i : Fin r) :
    IsSmoothCoordinate F (Ideal.Quotient.mk
      (p.locusIdeal (letter w k '' J ∪ (fun j ↦ homogeneousFunction (hc j)) '' Set.Iio i))
        ((homogeneousFunction (hc i)).value p.point)) := by
  classical
  set Z := letter w k '' J ∪ (fun j ↦ homogeneousFunction (hc j)) '' Set.Iio i
  refine .of_lift _ fun B _ _ I hI f t b hb ↦ ?_
  let : Algebra k B := Algebra.compHom B (algebraMap k F)
  have : IsScalarTower k F B := .of_algebraMap_eq fun _ ↦ rfl
  have hI' : IsNilpotent I := ⟨2, hI⟩
  let f₀ : p.ring →ₐ[F] B ⧸ I := f.comp (Ideal.Quotient.mkₐ F (p.locusIdeal Z))
  let y := mapPoint (f₀.restrictScalars k) p.point
  have hZ (s : SemiInvariant (braidStack w k)) (hs : s ∈ Z) : f₀ (s.value p.point) = 0 :=
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (p.value_mem_locusIdeal hs))).trans (map_zero f)
  choose u hu using fun s ↦ Ideal.Quotient.mk_surjective (entries y s)
  let v (s : Place w) : B := if ∃ a ∈ J, entryPlace a = s then 0 else u s
  have hv (s) : Ideal.Quotient.mk I (v s) = entries y s := by
    simp only [v]
    split_ifs with h
    · obtain ⟨a, ha, rfl⟩ := h
      exact (map_zero _).trans (hZ _ (.inl ⟨a, ha, rfl⟩)).symm
    · exact hu s
  have hmk (x : MvPolynomial (Place w) k) :
      Ideal.Quotient.mk I (aeval v x) = f₀ (aeval (entries p.point) x) := by
    refine .trans ?_ (aeval_entries_mapPoint x (f₀.restrictScalars k) p.point)
    rw [← funext hv]
    exact comp_aeval_apply (R := k) v (Ideal.Quotient.mkₐ k I) x
  let M : Matrix (Fin r) (Fin r) B := .of fun i j ↦ aeval v (pderiv (e j) (c i))
  have hM : IsUnit M.det := by
    have h : M.det = aeval v (Matrix.of fun i j ↦ pderiv (e j) (c i)).det := by
      rw [AlgHom.map_det]
      rfl
    rw [← hI'.isUnit_quotient_mk_iff, h, hmk]
    exact hp.map f₀
  obtain ⟨t', ht⟩ : ∃ t' : Bˣ, Ideal.Quotient.mk I t' = t := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective t.1
    exact ⟨(hI'.isUnit_quotient_mk_iff.1 (hx ▸ t.isUnit)).unit, hx⟩
  let x (j : Fin r) : B := if j < i then 0 else if j = i then ↑t'⁻¹ * b else aeval v (c j)
  have hx (j) : x j - aeval v (c j) ∈ I := by
    rw [← Ideal.Quotient.eq, hmk]
    simp only [x]
    split_ifs with h₁ h₂
    · exact (map_zero _).trans (hZ _ (.inr ⟨j, h₁, rfl⟩)).symm
    · subst h₂
      rw [map_mul, ← hb, ← mul_assoc, ← ht, ← map_mul, Units.inv_mul, map_one, one_mul]
      rfl
    · exact hmk _
  let d := M⁻¹ *ᵥ fun j ↦ x j - aeval v (c j)
  have hd (j) : d j ∈ I := by
    change ∑ l, M⁻¹ j l * (x l - aeval v (c l)) ∈ I
    exact I.sum_mem fun l _ ↦ I.mul_mem_left _ (hx l)
  have hv' (s) : Ideal.Quotient.mk I ((v + ∑ j, Pi.single (e j) (d j) : Place w → B) s) =
      entries y s := by
    rw [← hv, Ideal.Quotient.eq, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply]
    refine I.sum_mem fun j _ ↦ ?_
    rw [Pi.single_apply]
    split_ifs
    exacts [hd j, I.zero_mem]
  obtain ⟨y', h₁, h₂⟩ := exists_entries_eq hI' y hv'
  have h₃ (j) : aeval (entries y') (c j) = x j := by
    have h : M *ᵥ d = fun j ↦ x j - aeval v (c j) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    rw [h₂, aeval_add_sum_single hI v e hd]
    exact (congrArg (_ + ·) (congrFun h j)).trans (add_sub_cancel _ _)
  obtain ⟨f', g, h₄, h₅, h₆⟩ := p.exists_algHom_lift hI f₀ 1 y' (h₁.trans (one_smul _ _).symm)
  have h₇ (j) : edgeCharacter (m j) g * f' (aeval (entries p.point) (c j)) = x j := by
    rw [← h₃, ← h₆, aeval_entries_smul (hc j), aeval_entries_mapPoint]
    rfl
  have h₈ : ∀ a ∈ p.locusIdeal Z, f' a = 0 := by
    refine fun a ha ↦ (show p.locusIdeal Z ≤ RingHom.ker f' from Ideal.span_le.2 ?_) ha
    rintro _ ⟨_, ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩
    · refine (edgeCharacter (placeWeight (entryPlace a)) g).isUnit.mul_right_eq_zero.1
        ((entries_smul g (mapPoint (f'.restrictScalars k) p.point) (entryPlace a)).symm.trans ?_)
      have h₉ : v (entryPlace a) = 0 := if_pos ⟨a, ha, rfl⟩
      rw [h₆, h₂, Pi.add_apply, h₉, Finset.sum_apply, zero_add]
      exact Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne (he j a ha).symm _
    · exact (edgeCharacter (m j) g).isUnit.mul_right_eq_zero.1 ((h₇ j).trans (if_pos hj))
  refine ⟨Ideal.Quotient.liftₐ _ f' h₈, t' * edgeCharacter (m i) g, Ideal.Quotient.algHom_ext _ h₄,
    ?_, ?_⟩
  · have h₉ := (map_edgeCharacter (Ideal.Quotient.mkₐ k I) (m i) g).trans (congrArg _ h₅)
    have h₁₀ : edgeCharacter (k := k) (A := B ⧸ I) (m i) (1 : (braidStack w k).Group _) = 1 :=
      Finset.prod_eq_one fun j _ ↦ one_zpow _
    rw [Units.val_mul, map_mul, ht]
    exact (congrArg (fun s : (B ⧸ I)ˣ ↦ t.val * s.val) (h₉.trans h₁₀)).trans (mul_one _)
  · have h₉ : x i = ↑t'⁻¹ * b := (if_neg (lt_irrefl i)).trans (if_pos rfl)
    rw [Units.val_mul, mul_assoc]
    exact (congrArg (t'.val * ·) ((h₇ i).trans h₉)).trans (Units.mul_inv_cancel_left _ _)

end braidStack

end WebsterWilliamson
