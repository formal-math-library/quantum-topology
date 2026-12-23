import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InternalDivision

/-!
# Sums of shifted copies of one factorization

A matrix of external polynomials whose entries have the degrees by which the shifts differ gives
a map between sums of shifted copies of one factorization, and products of matrices go to
composites. Also: a sum over one index is its term, and shifts preserve isomorphisms.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky.MatrixFactorization

open GradedFreeModule

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

lemma comp_apply {M N P : MatrixFactorization n w} (f : M ⟶ N) (g : N ⟶ P) (v : M.Carrier) :
    (f ≫ g).1 v = g.1 (f.1 v) := rfl

lemma trans_hom_apply {M N P : MatrixFactorization n w} (e : M ≅ N) (e' : N ≅ P) (v : M.Carrier) :
    (e ≪≫ e').hom.1 v = e'.hom.1 (e.hom.1 v) := rfl

lemma trans_inv_apply {M N P : MatrixFactorization n w} (e : M ≅ N) (e' : N ≅ P) (v : P.Carrier) :
    (e ≪≫ e').inv.1 v = e.inv.1 (e'.inv.1 v) := rfl

/-- A shift by zero is isomorphic to the factorization, by the identity map. -/
def shiftZeroIso (M : MatrixFactorization n w) : M.shift 0 0 ≅ M where
  hom := ⟨LinearMap.id, fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_id (M := M.toGradedFreeModule) i j m h
      exact ⟨show M.parity j = M.parity i + 0 + 0 from h₁.trans (add_zero _).symm,
        show 2 * (m.degree : ℤ) + M.degree j = M.degree i + 0 + 0 by omega⟩,
    by rw [shift_differential, if_pos rfl]; rfl⟩
  inv := ⟨LinearMap.id, fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_id (M := M.toGradedFreeModule) i j m h
      exact ⟨show M.parity j + 0 = M.parity i + 0 from
          (congrArg (· + 0) h₁).trans (add_zero _),
        show 2 * (m.degree : ℤ) + (M.degree j + 0) = M.degree i + 0 by omega⟩,
    by rw [shift_differential, if_pos rfl]; rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Equal shifts of isomorphic factorizations are isomorphic. -/
def shiftIso {M N : MatrixFactorization n w} (g : M ≅ N) (p : ZMod 2) (q : ℤ) :
    M.shift p q ≅ N.shift p q where
  hom := shiftHom g.hom rfl rfl
  inv := shiftHom g.inv rfl rfl
  hom_inv_id := hom_ext (congrArg (fun f => f.1) g.hom_inv_id)
  inv_hom_id := hom_ext (congrArg (fun f => f.1) g.inv_hom_id)

/-- A sum over one index is its term. -/
def piUniqueIso {ι : Type} [Fintype ι] [Unique ι] (M : ι → MatrixFactorization n w) :
    pi M ≅ M default where
  hom := piProj M default
  inv := piLift M fun i => eqToHom (congrArg M (Unique.default_eq i))
  hom_inv_id := hom_pi_ext fun i => by
    rw [Category.assoc, piLift_piProj, piProj_eqToHom M (Unique.default_eq i), Category.id_comp]
  inv_hom_id := by rw [piLift_piProj]; rfl

variable {d d' d'' : ℕ}

/-- The map of tuples given by a linear map of coordinate tuples. -/
def tupleMap (V : Type) [AddCommGroup V] [Module (MvPolynomial σ ℚ) V]
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)) :
    (Fin d → V) →ₗ[MvPolynomial σ ℚ] (Fin d' → V) :=
  LinearMap.pi fun i => ∑ j, Φ (Pi.single j 1) i • LinearMap.proj j

lemma tupleMap_apply {V : Type} [AddCommGroup V] [Module (MvPolynomial σ ℚ) V]
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ))
    (v : Fin d → V) (i : Fin d') : tupleMap V Φ v i = ∑ j, Φ (Pi.single j 1) i • v j := by
  simp [tupleMap, LinearMap.sum_apply]

lemma apply_eq_sum_single
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ))
    (u : Fin d → MvPolynomial σ ℚ) (i : Fin d') :
    Φ u i = ∑ j, Φ (Pi.single j 1) i * u j := by
  conv_lhs => rw [pi_eq_sum_univ' u, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma tupleMap_comp (V : Type) [AddCommGroup V] [Module (MvPolynomial σ ℚ) V]
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ))
    (Ψ : (Fin d' → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d'' → MvPolynomial σ ℚ)) :
    tupleMap V Ψ ∘ₗ tupleMap V Φ = tupleMap V (Ψ ∘ₗ Φ) := by
  refine LinearMap.ext fun v => funext fun k => ?_
  simp only [LinearMap.comp_apply, tupleMap_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← apply_eq_sum_single]

lemma tupleMap_id (V : Type) [AddCommGroup V] [Module (MvPolynomial σ ℚ) V] :
    tupleMap (d := d) V (LinearMap.id : (Fin d → MvPolynomial σ ℚ) →ₗ[_] _) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [tupleMap_apply, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- A linear map of coordinate tuples has the degrees by which two families of shifts differ. -/
def HasShiftDegree (a : Fin d → ℤ) (a' : Fin d' → ℤ)
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)) : Prop :=
  ∀ j i, HasDegree (Φ (Pi.single j 1) i) (a j - a' i)

lemma HasShiftDegree.comp {a : Fin d → ℤ} {a' : Fin d' → ℤ} {a'' : Fin d'' → ℤ}
    {Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    {Ψ : (Fin d' → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d'' → MvPolynomial σ ℚ)}
    (hΦ : HasShiftDegree a a' Φ) (hΨ : HasShiftDegree a' a'' Ψ) :
    HasShiftDegree a a'' (Ψ ∘ₗ Φ) := fun j k => by
  rw [LinearMap.comp_apply, apply_eq_sum_single]
  exact Finset.sum_induction _ (HasDegree · _) (fun _ _ => HasDegree.add) (HasDegree.zero _)
    fun i _ => ((hΨ i k).mul (hΦ j i)).congr (by ring)

lemma HasShiftDegree.add {a : Fin d → ℤ} {a' : Fin d' → ℤ}
    {Φ Φ' : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    (h : HasShiftDegree a a' Φ) (h' : HasShiftDegree a a' Φ') :
    HasShiftDegree a a' (Φ + Φ') := fun j i => (h j i).add (h' j i)

lemma hasShiftDegree_zero (a : Fin d → ℤ) (a' : Fin d' → ℤ) :
    HasShiftDegree a a' (0 : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ]
      (Fin d' → MvPolynomial σ ℚ)) := fun _ _ => HasDegree.zero _

lemma hasShiftDegree_id (a : Fin d → ℤ) :
    HasShiftDegree a a (LinearMap.id : (Fin d → MvPolynomial σ ℚ) →ₗ[_] _) := fun j i => by
  rw [LinearMap.id_apply, Pi.single_apply]
  split
  · next h => exact HasDegree.one.congr (by rw [h, sub_self])
  · exact HasDegree.zero _

variable (M : MatrixFactorization n w) (p : ZMod 2)

/-- The map between two sums of shifted copies of a factorization given by a matrix. -/
def tupleHom (a : Fin d → ℤ) (a' : Fin d' → ℤ)
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ))
    (h : HasShiftDegree a a' Φ) :
    pi (fun j => M.shift p (a j)) ⟶ pi (fun i => M.shift p (a' i)) :=
  ⟨tupleMap M.Carrier Φ, by
    classical
    rintro ⟨j, (x : M.Index)⟩ ⟨i, (y : M.Index)⟩ m hm
    change ((M.basis.repr (tupleMap M.Carrier Φ
      ((Pi.basis fun _ : Fin d => M.basis) ⟨j, x⟩) i)) y).coeff m ≠ 0 at hm
    have e : tupleMap M.Carrier Φ ((Pi.basis fun _ : Fin d => M.basis) ⟨j, x⟩) i =
        Φ (Pi.single j 1) i • M.basis x := by
      rw [Pi.basis_apply, tupleMap_apply, Finset.sum_eq_single j
        (fun k _ hk => by rw [Pi.single_eq_of_ne hk, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    rw [e, map_smul, Module.Basis.repr_self] at hm
    change (Φ (Pi.single j 1) i * (Finsupp.single x (1 : MvPolynomial σ ℚ)) y).coeff m ≠ 0 at hm
    rw [Finsupp.single_apply] at hm
    split at hm
    · next hxy =>
      subst hxy
      rw [mul_one] at hm
      have hd := h j i m hm
      exact ⟨show M.parity x + p = M.parity x + p + 0 by rw [add_zero],
        show 2 * (m.degree : ℤ) + (M.degree x + a' i) = M.degree x + a j + 0 by omega⟩
    · exact absurd (by rw [mul_zero]; exact MvPolynomial.coeff_zero m) hm,
    by
    let δ : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier :=
      if p = 0 then M.differential else -M.differential
    have key : ∀ (v : Fin d → M.Carrier) (i : Fin d'),
        δ (tupleMap M.Carrier Φ v i) = tupleMap M.Carrier Φ (fun j => δ (v j)) i := fun v i => by
      rw [tupleMap_apply, tupleMap_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    exact LinearMap.ext fun v => funext fun i => key v i⟩

variable {a : Fin d → ℤ} {a' : Fin d' → ℤ} {a'' : Fin d'' → ℤ}
  {Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
  {Ψ : (Fin d' → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d'' → MvPolynomial σ ℚ)}

lemma tupleHom_comp (hΦ : HasShiftDegree a a' Φ) (hΨ : HasShiftDegree a' a'' Ψ) :
    M.tupleHom p a a' Φ hΦ ≫ M.tupleHom p a' a'' Ψ hΨ =
      M.tupleHom p a a'' (Ψ ∘ₗ Φ) (hΦ.comp hΨ) :=
  hom_ext (tupleMap_comp M.Carrier Φ Ψ)

lemma tupleHom_id : M.tupleHom p a a LinearMap.id (hasShiftDegree_id a) = 𝟙 _ :=
  hom_ext (tupleMap_id M.Carrier)

lemma tupleHom_add {Φ' : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ]
    (Fin d' → MvPolynomial σ ℚ)} (h : HasShiftDegree a a' Φ) (h' : HasShiftDegree a a' Φ') :
    M.tupleHom p a a' (Φ + Φ') (h.add h') =
      M.tupleHom p a a' Φ h + M.tupleHom p a a' Φ' h' :=
  hom_ext <| LinearMap.ext fun (v : Fin d → M.Carrier) => funext fun i => by
    show tupleMap M.Carrier (Φ + Φ') v i = tupleMap M.Carrier Φ v i + tupleMap M.Carrier Φ' v i
    simp only [tupleMap_apply, LinearMap.add_apply, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]

lemma tupleHom_zero : M.tupleHom p a a' 0 (hasShiftDegree_zero a a') = 0 :=
  hom_ext <| LinearMap.ext fun (v : Fin d → M.Carrier) => funext fun i => by
    show tupleMap M.Carrier 0 v i = 0
    simp [tupleMap_apply]

end Canon.LinkHomology.KhovanovRozansky.MatrixFactorization
