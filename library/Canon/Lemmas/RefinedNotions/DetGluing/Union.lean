/-
The gluing isomorphism of determinant lines for disjoint unions of surfaces.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.DisjointPieces
import Canon.Lemmas.RefinedNotions.DetGluing.Sequence
import Canon.StatementNotions.OpenModuli.SurfaceChains

/-!
# Determinant lines of disjoint unions

The cohomology of a disjoint union of surfaces is the product of those of its pieces, so its
determinant line is the tensor product of theirs.  Up to a rescaling of the lines by signs this is
the gluing isomorphism of surfaces.

## Main statements

* `RefinedNotions.DetGluing.isDirectSum_lineEquiv_iff`: comparison with the gluing isomorphism.
* `RefinedNotions.DetGluing.existsUnique_isDirectSum`: the isomorphism that the cohomology gives exists
  and is unique.
-/

open AlgebraicTopology hiding restrictPair
open ChainFactorization Equiv Function Module StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DetGluing

namespace DisjointPieces

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)} {K : Type v} [CommRing K] {d : ℤ}
  {p q r u p' q' r' u' : ℕ}

theorem units_zpow_eq (n : ℕ) : ((-1 : ℤˣ) ^ n) ^ d = (d * n).negOnePow := by
  rw [Int.negOnePow_def, mul_comm, zpow_mul, zpow_natCast]

theorem smul_rescale (k n : ℤ) (x : K) :
    (d * n).negOnePow • (d * (k + n)).negOnePow • x = (d * k).negOnePow • x := by
  rw [smul_smul, ← Int.negOnePow_add, (Int.negOnePow_eq_iff _ (d * k)).2 ⟨d * n, by ring⟩]

theorem lineSign_eq (b : AdaptedBases A p q r u) : lineSign A = p * u := by
  rw [lineSign, finrank_eq_card_basis b.relZero, finrank_eq_card_basis b.one, Fintype.card_fin,
    Fintype.card_fin]

theorem exists_isRelative (s : surfaceLine K d C) (b : AdaptedBases C p q r u) :
    ∃ t : pairLine K d C, surfaceLine.IsRelative s t ∧ t.1 _ _ b.relZero b.relOne =
      s.1 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) b.one :=
  (linePower.exists_apply_eq b.relZero b.relOne _).imp fun _ ht =>
    ⟨surfaceLine.isRelative_iff.2 ⟨p, q, r, u, b, ht.symm⟩, ht⟩

variable (h : IsPairGluing A B C f g) (hd : ∀ x y, f x ≠ g y)

/-- If coordinates of elements of the lines of the pieces multiply at some bases, then at all. -/
theorem apply_eq_of_apply_eq {w : surfaceLine K d C} {t : surfaceLine K d B} {s : surfaceLine K d A}
    {a : ℤˣ} {m₀ m₁ n₀ n₁ k l : ℕ} {t₀ t₀' : Basis (Fin m₀) ℤ (Cohomology T 0)}
    {t₁ t₁' : Basis (Fin m₁) ℤ (Cohomology T 1)} {s₀ s₀' : Basis (Fin n₀) ℤ (Cohomology S 0)}
    {s₁ s₁' : Basis (Fin n₁) ℤ (Cohomology S 1)} {y y' : Basis (Fin k) ℤ (Cohomology B 0)}
    {x x' : Basis (Fin l) ℤ (Cohomology A 0)}
    (ha : w.1 _ _ (((unionBasis (isPairGluing_empty h hd) hd two_pos t₀ s₀).prod
      (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y x)).reindex
        finSumFinEquiv) (unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁ s₁) =
      a • (t.1 _ _ ((t₀.prod y).reindex finSumFinEquiv) t₁ *
        s.1 _ _ ((s₀.prod x).reindex finSumFinEquiv) s₁)) :
    w.1 _ _ (((unionBasis (isPairGluing_empty h hd) hd two_pos t₀' s₀').prod
      (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y' x')).reindex
        finSumFinEquiv) (unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁' s₁') =
      a • (t.1 _ _ ((t₀'.prod y').reindex finSumFinEquiv) t₁' *
        s.1 _ _ ((s₀'.prod x').reindex finSumFinEquiv) s₁') := by
  refine linePower.apply_eq_smul_mul (((congrArg₂ (· * ·) ((unit_det_prod _ _ _ _).trans
    (congrArg₂ (· * ·) (unit_det_unionBasis (isPairGluing_empty h hd) hd two_pos t₀ s₀ t₀' s₀')
      (unit_det_unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y x y' x')))
    (unit_det_unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁ s₁ t₁' s₁')).trans ?_).trans
      (congrArg₂ (· * ·) (congrArg (· * _) (unit_det_prod _ _ _ _).symm)
        (congrArg (· * _) (unit_det_prod _ _ _ _).symm))) ha
  rw [mul_mul_mul_comm (IsUnit.unit _), mul_mul_mul_comm]

section Adapted

variable (b : AdaptedBases B p q r u) (b' : AdaptedBases A p' q' r' u')

theorem apply_unionBases (s : surfaceLine K d C) : s.1 _ _
    (((unionBases h hd b b').zero.prod (unionBases h hd b b').part).reindex finSumFinEquiv)
      (unionBases h hd b b').one = (d * (q * p' + q * r' : ℕ)).negOnePow • s.1 _ _
        (((unionBasis (isPairGluing_empty h hd) hd two_pos b.zero b'.zero).prod
          (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos b.part
            b'.part)).reindex finSumFinEquiv)
        (unionBasis (isPairGluing_empty h hd) hd one_lt_two b.one b'.one) := by
  rw [← units_zpow_eq, pow_add, ← sign_columns p q p' q' (by omega),
    ← sign_columns r q r' q' (by omega)]
  exact apply_prod_reindex s
    ((b.zero.prod b'.zero).map (unionEquiv (isPairGluing_empty h hd) hd two_pos))
    ((b.part.prod b'.part).map (unionEquiv (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos))
    _ finSumFinEquiv (columns p q p' q') finSumFinEquiv (columns r q r' q') _ _

theorem apply_relZero_unionBases (s : pairLine K d C) :
    s.1 _ _ (unionBases h hd b b').relZero (unionBases h hd b b').relOne =
      (d * (u * r' + (p * p' + (r + u) * (r' + u')) : ℕ)).negOnePow • s.1 _ _
        (((b.relZero.prod b'.relZero).reindex ((sumComm _ _).trans finSumFinEquiv)).map
          (unionEquiv h hd two_pos))
        (((b.relOne.prod b'.relOne).reindex ((sumComm _ _).trans finSumFinEquiv)).map
          (unionEquiv h hd one_lt_two)) := by
  have h₁ := apply_reindex (d := d) s ((b.relZero.prod b'.relZero).map (unionEquiv h hd two_pos))
    ((b.relOne.prod b'.relOne).map (unionEquiv h hd one_lt_two)) finSumFinEquiv finSumFinEquiv
    finSumFinEquiv (columns r u r' u') rfl (by omega)
  have h₂ := apply_reindex (d := d) s ((b.relZero.prod b'.relZero).map (unionEquiv h hd two_pos))
    ((b.relOne.prod b'.relOne).map (unionEquiv h hd one_lt_two)) finSumFinEquiv
    ((sumComm _ _).trans finSumFinEquiv) finSumFinEquiv ((sumComm _ _).trans finSumFinEquiv)
    (by omega) (by omega)
  have hs (m n : ℕ) (h : n + m = m + n) : Perm.sign (finSumFinEquiv.symm.trans
      (((sumComm (Fin m) (Fin n)).trans finSumFinEquiv).trans (finCongr h))) = (-1) ^ (m * n) :=
    sign_swapSum m n h
  rw [sign_columns, finCongr_refl, Equiv.trans_refl, Equiv.symm_trans_self, ← Perm.one_def, map_one,
    one_mul, units_zpow_eq] at h₁
  rw [hs, hs, ← pow_add, units_zpow_eq] at h₂
  refine h₁.trans ?_
  rw [Nat.cast_add, mul_add, Int.negOnePow_add, mul_smul]
  refine congrArg _ ((eq_inv_smul_iff.2 h₂.symm).trans ?_)
  rw [Int.units_inv_eq_self]
  rfl

/-- At bases for the pieces that are adapted to their exact sequences the gluing isomorphism
multiplies coordinates up to sign. -/
theorem apply_tmul_of_adapted {φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C}
    (hφ : surfaceLine.IsGluing f g φ) (t : surfaceLine K d B) (s : surfaceLine K d A) :
    (φ (t ⊗ₜ s)).1 _ _ (((unionBasis (isPairGluing_empty h hd) hd two_pos b.zero b'.zero).prod
      (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos b.part b'.part)).reindex
        finSumFinEquiv) (unionBasis (isPairGluing_empty h hd) hd one_lt_two b.one b'.one) =
      (d * ((p' + r') * (p + q + u) + p * u' + p' * u : ℕ)).negOnePow •
        (t.1 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) b.one *
          s.1 _ _ ((b'.zero.prod b'.part).reindex finSumFinEquiv) b'.one) := by
  obtain ⟨a, ha, ha'⟩ := exists_isRelative t b
  obtain ⟨c, hc, hc'⟩ := exists_isRelative s b'
  obtain ⟨e, he, he'⟩ := exists_isRelative (φ (t ⊗ₜ s)) (unionBases h hd b b')
  have key := hφ _ _ _ _ _ _ _ _ _ _ _
    (isAdapted_union h hd b'.relZero b'.relOne b.relZero b.relOne) s t c a e hc ha he
  rw [apply_finCongr_left, apply_finCongr_right, ha', hc'] at key
  rw [apply_relZero_unionBases, key, apply_unionBases, smul_smul] at he'
  refine (eq_inv_smul_iff.2 he'.symm).trans ?_
  rw [smul_smul, Int.units_inv_eq_self, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨d * ((r + u) * (r' + u') - p' * u), by push_cast; ring⟩

include b b' in
/-- At bases for the pieces the gluing isomorphism multiplies coordinates up to sign. -/
theorem apply_tmul_of_isGluing
    {φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C}
    (hφ : surfaceLine.IsGluing f g φ) {m₀ m₁ n₀ n₁ k l : ℕ}
    (t₀ : Basis (Fin m₀) ℤ (Cohomology T 0)) (t₁ : Basis (Fin m₁) ℤ (Cohomology T 1))
    (s₀ : Basis (Fin n₀) ℤ (Cohomology S 0)) (s₁ : Basis (Fin n₁) ℤ (Cohomology S 1))
    (y : Basis (Fin k) ℤ (Cohomology B 0)) (x : Basis (Fin l) ℤ (Cohomology A 0)) (t s) :
    (φ (t ⊗ₜ s)).1 _ _ (((unionBasis (isPairGluing_empty h hd) hd two_pos t₀ s₀).prod
      (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y x)).reindex
        finSumFinEquiv) (unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁ s₁) =
      (d * (((n₀ + l) * (m₀ + m₁) : ℕ) + (lineSign C + lineSign B + lineSign A))).negOnePow •
        (t.1 _ _ ((t₀.prod y).reindex finSumFinEquiv) t₁ *
          s.1 _ _ ((s₀.prod x).reindex finSumFinEquiv) s₁) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨t₀.indexEquiv b.zero⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨t₁.indexEquiv b.one⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨s₀.indexEquiv b'.zero⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨s₁.indexEquiv b'.one⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨y.indexEquiv b.part⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv b'.part⟩
  have key := apply_tmul_of_adapted h hd b b' hφ t s
  rw [(Int.negOnePow_eq_iff _ _).2 (?_ : Even (_ - d * (((p' + q' + (r' + q')) * (p + q + m₁) : ℕ) +
    (lineSign C + lineSign B + lineSign A))))] at key
  · exact apply_eq_of_apply_eq h hd key
  · rw [lineSign_eq (unionBases h hd b b'), lineSign_eq b, lineSign_eq b']
    exact ⟨-d * (q' * (p + q + m₁) + p * m₁ + p' * n₁), by push_cast; ring⟩

end Adapted

theorem isDirectSum_iff_forall
    {φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C} :
    IsDirectSum f g φ ↔ ∀ {m₀ m₁ n₀ n₁ k l : ℕ} (t₀ : Basis (Fin m₀) ℤ (Cohomology T 0))
      (t₁ : Basis (Fin m₁) ℤ (Cohomology T 1)) (s₀ : Basis (Fin n₀) ℤ (Cohomology S 0))
      (s₁ : Basis (Fin n₁) ℤ (Cohomology S 1)) (y : Basis (Fin k) ℤ (Cohomology B 0))
      (x : Basis (Fin l) ℤ (Cohomology A 0)) (t s), (φ (t ⊗ₜ s)).1 _ _
        (((unionBasis (isPairGluing_empty h hd) hd two_pos t₀ s₀).prod
          (unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y x)).reindex
            finSumFinEquiv) (unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁ s₁) =
        (d * ((n₀ + l) * (m₀ + m₁) : ℕ)).negOnePow •
          (t.1 _ _ ((t₀.prod y).reindex finSumFinEquiv) t₁ *
            s.1 _ _ ((s₀.prod x).reindex finSumFinEquiv) s₁) := by
  refine ⟨fun hφ m₀ m₁ n₀ n₁ k l t₀ t₁ s₀ s₁ y x t s => hφ t₀ t₁ s₀ s₁ _ _ y x _ h.mapsTo_right
    (h.symm hd).mapsTo_right (map_unionBasis _ _ _ _ _) (map_unionBasis _ _ _ _ _)
    (map_unionBasis _ _ _ _ _) t s,
    fun hφ m₀ m₁ n₀ n₁ k l t₀ t₁ s₀ s₁ z₀ z₁ y x c _ _ h₁ h₂ h₃ t s => ?_⟩
  have h₁ := eq_unionBasis (isPairGluing_empty h hd) hd two_pos t₀ s₀ _ _ h₁
  have h₂ := eq_unionBasis (isPairGluing_empty h hd) hd one_lt_two t₁ s₁ _ _ h₂
  have h₃ := eq_unionBasis (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos y x _ _ h₃
  subst h₁ h₂ h₃
  exact hφ t₀ t₁ s₀ s₁ y x t s

include h hd in
/-- Up to a rescaling of the lines the gluing isomorphism is the one that the cohomology of disjoint
pieces gives. -/
theorem isDirectSum_iff (b : AdaptedBases B p q r u) (b' : AdaptedBases A p' q' r' u')
    {φ ψ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C}
    (hψ : surfaceLine.IsGluing f g ψ) : IsDirectSum f g φ ↔ ∀ t s, φ (t ⊗ₜ s) =
      (d * (lineSign C + lineSign B + lineSign A)).negOnePow • ψ (t ⊗ₜ s) := by
  refine (isDirectSum_iff_forall h hd).trans ⟨fun hφ t s => linePower.ext_apply _ _
    ((hφ b.zero b.one b'.zero b'.one b.part b'.part t s).trans ?_),
      fun hφ _ _ _ _ _ _ t₀ t₁ s₀ s₁ x y t s => ?_⟩
  · rw [unit_smul_apply, apply_tmul_of_isGluing h hd b b' hψ, smul_rescale]
  · rw [hφ, unit_smul_apply, apply_tmul_of_isGluing h hd b b' hψ, smul_rescale]

end DisjointPieces

variable {L K : Type u} [CommRing K] {d : ℤ} {n : ℕ}

theorem exists_adaptedBases {α β : OpenClosedBoundary L} (X : OpenClosedFamily α β n) :
    ∃ p q r u, Nonempty (AdaptedBases X.outgoingPart p q r u) := by
  obtain ⟨e, he⟩ := X.exists_relativeEquiv ℤ 0
  obtain ⟨p, q, r, u, b, -⟩ := surfaceLine.isRelative_iff.1 ((he 0 _).2 rfl)
  exact ⟨p, q, r, u, ⟨b⟩⟩

variable {α α' β β' : OpenBoundary L} {X : OpenClosedFamily α.1 α'.1 n}
  {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  (h : OpenClosedFamily.IsUnion X Y Z i j)

/-- Up to a rescaling of the lines the gluing isomorphism of a disjoint union of surfaces is the one
that its cohomology gives. -/
theorem isDirectSum_lineEquiv_iff {φ : surfaceLine K d X.outgoingPart ⊗[K]
      surfaceLine K d Y.outgoingPart ≃ₗ[K] surfaceLine K d Z.outgoingPart} :
    IsDirectSum (totalMap h.right.1.1) (totalMap h.left.1.1) φ ↔ ∀ t s, φ (t ⊗ₜ s) =
      (d * (lineSign Z.outgoingPart + lineSign X.outgoingPart +
        lineSign Y.outgoingPart)).negOnePow • h.lineEquiv K d (t ⊗ₜ s) := by
  obtain ⟨_, _, _, _, ⟨b⟩⟩ := exists_adaptedBases X
  obtain ⟨_, _, _, _, ⟨b'⟩⟩ := exists_adaptedBases Y
  refine DisjointPieces.isDirectSum_iff (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing ?_ b
    b' (h.existsUnique_isGluing K d).choose_spec.1
  rintro ⟨c, y⟩ ⟨c', x⟩ hxy
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
  exact (OpenClosedFamily.isUnion_toOpen_iff.2 h).ne c x y hxy.symm

/-- The cohomology of a disjoint union of surfaces gives one isomorphism of determinant lines. -/
theorem existsUnique_isDirectSum : ∃! φ : surfaceLine K d X.outgoingPart ⊗[K]
      surfaceLine K d Y.outgoingPart ≃ₗ[K] surfaceLine K d Z.outgoingPart,
    IsDirectSum (totalMap h.right.1.1) (totalMap h.left.1.1) φ :=
  ⟨(h.lineEquiv K d).trans (DistribMulAction.toLinearEquiv K _ (d * (lineSign Z.outgoingPart +
    lineSign X.outgoingPart + lineSign Y.outgoingPart)).negOnePow),
    (isDirectSum_lineEquiv_iff h).2 fun _ _ => rfl, fun _ hφ =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' ((isDirectSum_lineEquiv_iff h).1 hφ))⟩

end RefinedNotions.DetGluing

end
