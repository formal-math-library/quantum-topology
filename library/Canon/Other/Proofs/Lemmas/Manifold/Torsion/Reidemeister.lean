import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Translation

/-!
# The indeterminacy of the Reidemeister torsion

Reversing a cell negates the torsion and moving a lift multiplies it by the image of a class, so
the set of values is closed under both; in particular it holds every value of the sign-refined
torsion of an Euler structure.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

namespace BasedChainComplex

variable {F : Type*} [Field F]

theorem prod_update_scale (C : BasedChainComplex F) {n : ℕ} (hn : n ≤ C.length)
    (k : Fin (C.rank n)) (v : Fˣ) :
    ∏ i ∈ Finset.range (C.length + 1),
        (∏ j : Fin (C.rank i), ((if (⟨i, j⟩ : Σ i, Fin (C.rank i)) = ⟨n, k⟩ then v else 1 : Fˣ) :
          F)) ^ ((-1 : ℤ) ^ i) = (v : F) ^ ((-1 : ℤ) ^ n) := by
  rw [Finset.prod_eq_single n]
  · congr 1
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp), if_pos rfl]
  · intro i _ hi
    rw [Finset.prod_eq_one (fun j _ => by simp [hi]), one_zpow]
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h

/-- Rescaled bases multiply the torsion, read as `0` when the complex is not acyclic, by the
alternating product of the scalars. -/
theorem value_scale {C D : BasedChainComplex F} {u : ∀ i, Fin (C.rank i) → Fˣ} {t : F}
    (hD : D = C.scale u) (ht : (¬ C.IsAcyclic ∧ t = 0) ∨ ∃ h : C.IsAcyclic, t = h.torsion) :
    let t' := (∏ i ∈ Finset.range (C.length + 1), (∏ k, (u i k : F)) ^ ((-1 : ℤ) ^ i)) * t
    (¬ D.IsAcyclic ∧ t' = 0) ∨ ∃ h : D.IsAcyclic, t' = h.torsion := by
  subst hD
  rcases ht with ⟨hn, rfl⟩ | ⟨hac, rfl⟩
  · exact Or.inl ⟨fun h => hn ((isAcyclic_scale_iff _ u).mp h), mul_zero _⟩
  · exact Or.inr ⟨(isAcyclic_scale_iff _ u).mpr hac, (torsion_scale hac _).symm⟩

end BasedChainComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] {x : X}

namespace CellularChainComplex

variable {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

theorem exists_cell : ∃ n, n ≤ K.complex.length ∧ Nonempty (Fin (K.complex.rank n)) := by
  have hx : x ∈ (Set.univ : Set X) := Set.mem_univ x
  rw [← CWComplex.union (C := (Set.univ : Set X))] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨n, a, -⟩ := hx
  refine ⟨n, ?_, ⟨(K.order n).symm a⟩⟩
  by_contra h
  exact (Fin.cast (K.complex.rank_eq_zero n (not_le.mp h)) ((K.order n).symm a)).elim0

omit [T2Space X] in
theorem cellChain_units (ε : ℤˣ) {i : ℕ} {a : Cell X i} (L : CellLift P i a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.cellChain L ((ε : ℤ) • c) = (ε : ℤ) • P.cellChain L c :=
  map_zsmul (MaximalAbelianCover.cellChainHom P L) _ c

/-- The cellular complex with some cells given the opposite orientation. -/
def flipOrientations (ε : ∀ i, Fin (K.complex.rank i) → ℤˣ) : CellularChainComplex P where
  complex :=
    { length := K.complex.length
      rank := K.complex.rank
      rank_eq_zero := K.complex.rank_eq_zero
      differential := fun i => Matrix.of fun k j =>
        ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • K.complex.differential i k j
      differential_mul := fun i => by
        ext k j
        have h := congrFun (congrFun (K.complex.differential_mul i) k) j
        simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply] at h ⊢
        have hterm : ∀ l, ((ε i k * ε (i + 1) l : ℤˣ) : ℤ) • K.complex.differential i k l *
            ((ε (i + 1) l * ε (i + 2) j : ℤˣ) : ℤ) • K.complex.differential (i + 1) l j =
            ((ε i k * ε (i + 2) j : ℤˣ) : ℤ) •
              (K.complex.differential i k l * K.complex.differential (i + 1) l j) := fun l => by
          rw [smul_mul_smul_comm, ← Units.val_mul]
          congr 2
          rw [← mul_assoc, mul_assoc (ε i k), Int.units_mul_self, mul_one]
        simp only [hterm, ← Finset.smul_sum, h, smul_zero] }
  order := K.order
  orientation i j := ε i j * K.orientation i j
  lift := K.lift
  differential_spec i j := by
    obtain ⟨w, hw, h⟩ := K.differential_spec i j
    have key : ∀ k, ((ε i k * K.orientation i k : ℤˣ) : ℤ) • P.cellChain (K.lift i k)
          (((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • K.complex.differential i k j) =
        (ε (i + 1) j : ℤ) • (K.orientation i k : ℤ) •
          P.cellChain (K.lift i k) (K.complex.differential i k j) := fun k => by
      rw [cellChain_units, Units.val_mul, Units.val_mul, smul_smul, smul_smul]
      congr 1
      rcases Int.units_eq_one_or (ε i k) with e | e <;> rw [e] <;> simp [mul_comm]
    rcases Int.units_eq_one_or (ε (i + 1) j) with e | e
    · refine ⟨w, hw, ?_⟩
      refine Eq.mp (congrArg (· ∈ _) ?_) h
      congr 2
      · rw [e, one_mul]
      · exact Finset.sum_congr rfl fun k _ => by
          refine Eq.trans ?_ (key k).symm
          rw [e, Units.val_one, one_smul]
    · refine ⟨-w, neg_mem hw, ?_⟩
      refine Eq.mp (congrArg (· ∈ _) ?_) (neg_mem h)
      rw [map_neg, sub_neg_eq_add, neg_sub', neg_sub, sub_neg_eq_add]
      congr 1
      refine Eq.trans (neg_sub _ _).symm (neg_sub' _ _ |>.trans ?_)
      congr 1
      · rw [e, neg_one_mul, Units.val_neg]
        exact (map_neg _ _).symm.trans (congrArg _ (neg_zsmul _ _).symm)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          refine Eq.trans ?_ (key k).symm
          exact (neg_one_zsmul _).symm.trans (congrArg (fun u : ℤˣ => (u : ℤ) • _) e.symm)

end CellularChainComplex

variable {F : Type*} [Field F]
  {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F} {t : F}

/-- The negative of a value is a value. -/
theorem IsReidemeisterTorsion.neg (ht : IsReidemeisterTorsion φ t) :
    IsReidemeisterTorsion φ (-t) := by
  obtain ⟨P, K, ht⟩ := ht
  obtain ⟨n, hn, ⟨k⟩⟩ := K.exists_cell
  let u : ∀ i, Fin (K.complex.rank i) → Fˣ := fun i j =>
    if (⟨i, j⟩ : Σ i, Fin (K.complex.rank i)) = ⟨n, k⟩ then -1 else 1
  have h := BasedChainComplex.value_scale (C := K.complex.baseChange φ)
    (D := (K.flipOrientations fun i j =>
      if (⟨i, j⟩ : Σ i, Fin (K.complex.rank i)) = ⟨n, k⟩ then -1 else 1).complex.baseChange φ)
    (u := u) (by
      unfold BasedChainComplex.baseChange BasedChainComplex.scale
        CellularChainComplex.flipOrientations
      congr
      funext i
      ext l j
      simp only [Matrix.of_apply, Matrix.map_apply, u]
      split_ifs <;> simp) ht
  have hp := (K.complex.baseChange φ).prod_update_scale hn k (-1 : Fˣ)
  refine (congrArg (IsReidemeisterTorsion φ) ?_).mp ⟨P, _, h⟩
  refine (congrArg (· * t) hp).trans ?_
  rcases neg_one_pow_eq_or ℤ n with e | e <;> simp [e]

/-- A value times the image of a class is a value. -/
theorem IsReidemeisterTorsion.smul (ht : IsReidemeisterTorsion φ t)
    (g : Abelianization (FundamentalGroup X x)) :
    IsReidemeisterTorsion φ (φ (MonoidAlgebra.of ℤ _ g) * t) := by
  obtain ⟨P, K, ht⟩ := ht
  obtain ⟨n, hn, ⟨k⟩⟩ := K.exists_cell
  let χ : Abelianization (FundamentalGroup X x) →* Fˣ :=
    (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits
  let w : ∀ i, Fin (K.complex.rank i) → Abelianization (FundamentalGroup X x) := fun i j =>
    if (⟨i, j⟩ : Σ i, Fin (K.complex.rank i)) = ⟨n, k⟩ then g ^ ((-1 : ℤ) ^ n) else 1
  have h := BasedChainComplex.value_scale (C := K.complex.baseChange φ)
    (D := (K.translateLifts w).complex.baseChange φ) (u := fun i j => χ (w i j)) (by
    unfold BasedChainComplex.baseChange BasedChainComplex.scale CellularChainComplex.translateLifts
    congr
    funext i
    ext l j
    simp [← map_inv, χ]) ht
  have hw : ∀ i j, χ (w i j) =
      if (⟨i, j⟩ : Σ i, Fin (K.complex.rank i)) = ⟨n, k⟩ then χ (g ^ ((-1 : ℤ) ^ n)) else 1 :=
    fun i j => by rw [apply_ite χ, map_one]
  have hp := (K.complex.baseChange φ).prod_update_scale hn k (χ (g ^ ((-1 : ℤ) ^ n)))
  refine (congrArg (IsReidemeisterTorsion φ) ?_).mp ⟨P, _, h⟩
  refine congrArg (· * t) ?_
  refine (Finset.prod_congr rfl fun i _ =>
    congrArg (· ^ ((-1 : ℤ) ^ i)) (Finset.prod_congr rfl fun j _ => ?_)).trans (hp.trans ?_)
  · exact congrArg Units.val (hw i j)
  rw [← Units.val_zpow_eq_zpow_val, ← map_zpow, ← zpow_mul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, zpow_one]
  rfl

variable [RelCWComplex.Finite (Set.univ : Set X)] in
/-- The torsion of an Euler structure and a homology orientation is a value of the Reidemeister
torsion. -/
theorem IsTuraevTorsion.isReidemeisterTorsion [ConnectedSpace X] {e : EulerStructure X} {ω : HomologyOrientation X}
    (ht : IsTuraevTorsion φ e ω t) : IsReidemeisterTorsion φ t := by
  obtain ⟨P, x₀, s, K, -, -, ⟨hn, rfl⟩ | ⟨hac, hb, -, rfl⟩⟩ := ht
  · exact ⟨P, K, Or.inl ⟨hn, rfl⟩⟩
  · have h : IsReidemeisterTorsion φ hac.torsion := ⟨P, K, Or.inr ⟨hac, rfl⟩⟩
    have hs : SignType.sign (K.realComplex.signRefinedTorsion hb) ≠ 0 :=
      sign_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (K.realComplex.torsion_ne_zero hb))
    generalize SignType.sign (K.realComplex.signRefinedTorsion hb) = σ at hs ⊢
    cases σ with
    | zero => simp at hs
    | neg => simpa using h.neg
    | pos => simpa using h

end Canon

end
