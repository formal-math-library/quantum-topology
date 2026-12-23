import Canon.Lemmas.Soergel.Rasmussen.PageCriterion
import Canon.Lemmas.Soergel.KoszulReindex

/-!
# Renaming the variables of a balanced complex of bimodules

The bigraded filtered complex `rasBFC` of a balanced complex of graded bimodules is built from
the Koszul differential, from the exterior multiplication by the operators `π_i` and from the
order of the variables. This file shows that it does not change, up to a map that is an
isomorphism on the second page, when the variables are renamed by a permutation and the
coefficients are transported by a linear isomorphism that intertwines the multiplications by the
variables, commutes with the differentials and preserves the degrees. The chain map is
`Soergel.reindexChains`, with signs that make up for the change of the order of the variables.

## Main results

* `Soergel.BimoduleComplex.koszulWedge_reindexChains`: renaming the variables commutes with the
  exterior multiplications.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_of_reindex`: renaming the variables, for the bigraded
  filtered complexes.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_of_linearEquiv`: the case of the identity permutation,
  a linear isomorphism of complexes of bimodules.
-/

noncomputable section

open KhovanovRozansky.Rasmussen

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Renaming the variables commutes with exterior multiplication. Let `e` intertwine `ρ (π i)`
with `ρ' i`, and let the signs `ε` satisfy
`ε (J ∪ {i}) (-1)^#{j ∈ J, j < i} = ε J (-1)^#{j ∈ π J, j < π i}` for `i ∉ J`. Then the map
`(Φ f)(S) = ε(S) e (f (π S))` commutes with the exterior multiplications by `ρ` and `ρ'`. -/
theorem koszulWedge_reindexChains {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Fin n → V →ₗ[k] V) (ρ' : Fin n → W →ₗ[k] W) (e : V →ₗ[k] W)
    (π : Equiv.Perm (Fin n)) (ε : Finset (Fin n) → ℤˣ)
    (hρ : ∀ i x, e (ρ (π i) x) = ρ' i (e x))
    (hε : ∀ (J : Finset (Fin n)) (i : Fin n), i ∉ J →
      ε (insert i J) * (-1) ^ (J.filter (· < i)).card =
        ε J * (-1) ^ ((J.map π.toEmbedding).filter (· < π i)).card)
    (f : Finset (Fin n) → V) :
    koszulWedge ρ' (reindexChains e π (fun S => ((ε S : ℤˣ) : ℤ)) f) =
      reindexChains e π (fun S => ((ε S : ℤˣ) : ℤ)) (koszulWedge ρ f) := by
  funext I
  rw [koszulWedge_apply, reindexChains_apply, koszulWedge_apply, map_sum, Finset.smul_sum,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmap : (I.map π.toEmbedding).erase (π.toEmbedding i) = (I.erase i).map π.toEmbedding :=
    (Finset.map_erase _ _ _).symm
  rw [reindexChains_apply, map_zsmul, ← hρ, map_zsmul, hmap, smul_smul, smul_smul]
  congr 1
  -- the signs
  have h := congrArg Units.val (hε (I.erase i) i (Finset.notMem_erase i I))
  rw [Finset.insert_erase hi] at h
  have h1 : ((-1 : ℤ) ^ ((I.erase i).filter (· < i)).card) = koszulSign I i :=
    koszulSign_erase_of_le (le_refl i)
  have h2 : ((-1 : ℤ) ^ (((I.erase i).map π.toEmbedding).filter (· < π i)).card) =
      koszulSign (I.map π.toEmbedding) (π.toEmbedding i) := by
    rw [← hmap]
    exact koszulSign_erase_of_le (le_refl _)
  push_cast at h
  rw [h1, h2] at h
  have hs := koszulSign_mul_self I i
  have hs' := koszulSign_mul_self (I.map π.toEmbedding) (π.toEmbedding i)
  linear_combination (-(koszulSign I i * koszulSign (I.map π.toEmbedding) (π.toEmbedding i))) * h +
    (((ε I : ℤˣ) : ℤ) * koszulSign (I.map π.toEmbedding) (π.toEmbedding i)) * hs -
    (((ε (I.erase i) : ℤˣ) : ℤ) * koszulSign I i) * hs'

/-- **Renaming the variables, for the bigraded filtered complexes.** Let `e` be a linear
isomorphism between two balanced complexes of graded bimodules that intertwines the left and
the right multiplications by the variable `π i` with those by the variable `i`, for a
permutation `π` of the variables, commutes with the differentials and preserves the degrees;
let `ε` be signs that make up for the change of the order of the variables. Then the bigraded
filtered complexes of the two complexes are joined by a map that is an isomorphism on the
second page. -/
theorem e2Equiv_rasBFC_of_reindex {P Q : BimoduleComplex k n} (e : P.carrier ≃ₗ[k] Q.carrier)
    (π : Equiv.Perm (Fin n)) (ε : Finset (Fin n) → ℤˣ)
    (hxl : ∀ i x, e (P.xl (π i) x) = Q.xl i (e x))
    (hxr : ∀ i x, e (P.xr (π i) x) = Q.xr i (e x))
    (hε : ∀ (J : Finset (Fin n)) (i : Fin n), i ∉ J →
      ε (insert i J) * (-1) ^ (J.filter (· < i)).card =
        ε J * (-1) ^ ((J.map π.toEmbedding).filter (· < π i)).card)
    (hd : ∀ x, e (P.d x) = Q.d (e x))
    (hpiece : ∀ a b, (P.piece a b).map e.toLinearMap = Q.piece a b)
    (N : ℕ) (hP : P.IsBalanced N) (hQ : Q.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv (P.rasBFC N hP t₀ u₀ q₀) (Q.rasBFC N hQ t₀ u₀ q₀) := by
  have he : ∀ a b, ∀ x ∈ P.piece a b, e.toLinearMap x ∈ Q.piece a b := fun a b x hx => by
    rw [← hpiece]
    exact Submodule.mem_map_of_mem hx
  have he' : ∀ a b, ∀ y ∈ Q.piece a b, e.symm.toLinearMap y ∈ P.piece a b := fun a b y hy => by
    rw [← hpiece] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : e.symm.toLinearMap (e.toLinearMap x) = x := e.symm_apply_apply x
    rw [hx']
    exact hx
  have hθ : ∀ i x, e.toLinearMap (P.theta (π i) x) =
      (((1 : ℤˣ) : ℤ)) • Q.theta i (e.toLinearMap x) := fun i x => by
    rw [Units.val_one, one_smul]
    change e (P.xl (π i) x - P.xr (π i) x) = Q.xl i (e x) - Q.xr i (e x)
    rw [map_sub, hxl, hxr]
  -- the operators `π_i`
  have hl : ∀ i (j : ℕ), (Q.xl i ^ j) ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ (P.xl (π i) ^ j) :=
    fun i j => Module.End.commute_pow_left_of_commute
      (LinearMap.ext fun x => (hxl i x).symm) j
  have hr : ∀ i (j : ℕ), (Q.xr i ^ j) ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ (P.xr (π i) ^ j) :=
    fun i j => Module.End.commute_pow_left_of_commute
      (LinearMap.ext fun x => (hxr i x).symm) j
  have harc : ∀ i x, e.toLinearMap (P.arcOp N (π i) x) = Q.arcOp N i (e.toLinearMap x) := by
    intro i x
    simp only [arcOp, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := LinearMap.congr_fun (hl i j) ((P.xr (π i) ^ (N - j)) x)
    have h2 := LinearMap.congr_fun (hr i (N - j)) x
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2]
  -- the chain map and its inverse
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = reindexChains (n := n) e.toLinearMap π
      (fun S => ((ε S : ℤˣ) : ℤ)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = reindexChains (n := n) e.symm.toLinearMap π.symm
      (fun T => (((ε (T.map π.symm.toEmbedding))⁻¹ : ℤˣ) : ℤ)) := ⟨_, rfl⟩
  have hψφ : ∀ f, ψ (φ f) = f := fun f => by
    rw [hφdef, hψdef]
    exact reindexChains_symm_reindexChains e π ε f
  have hφψ : ∀ g, φ (ψ g) = g := fun g => by
    rw [hφdef, hψdef]
    exact reindexChains_reindexChains_symm e π ε g
  have hφ : ∀ f, Q.hochschildDiff (φ f) = φ (P.hochschildDiff f) := fun f => by
    have h := koszulDiff_reindexChains P.theta Q.theta e.toLinearMap π 1 ε hθ hε f
    have hs : (fun S : Finset (Fin n) => ((ε S * 1 ^ S.card : ℤˣ) : ℤ)) =
        fun S => ((ε S : ℤˣ) : ℤ) := funext fun S => by rw [one_pow, mul_one]
    rw [hs] at h
    rw [hφdef]
    exact h
  have hφmem : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.koszulChains i p b →
      φ f ∈ Q.koszulChains (i + 0) (p + 0) (b + 0) := fun i p b f hf => by
    rw [add_zero, add_zero, add_zero, hφdef]
    exact reindexChains_mem_koszulChains _ π _ (he p b) i hf
  have hψmem : ∀ (i p b : ℤ) (g : Finset (Fin n) → Q.carrier), g ∈ Q.koszulChains i p b →
      ψ g ∈ P.koszulChains (i + 0) (p + 0) (b + 0) := fun i p b g hg => by
    rw [add_zero, add_zero, add_zero, hψdef]
    exact reindexChains_mem_koszulChains _ π.symm _ (he' p b) i hg
  have hvert : ∀ f, φ (P.vert f) = ((1 : kˣ) : k) • Q.vert (φ f) := fun f => by
    funext S
    rw [Units.val_one, one_smul, hφdef, vert_apply, reindexChains_apply, reindexChains_apply,
      vert_apply, map_zsmul]
    congr 1
    exact hd _
  have hminus : ∀ f, φ (P.dMinus N f) = Q.dMinus N (φ f) := fun f => by
    rw [hφdef]
    exact (koszulWedge_reindexChains (P.arcOp N) (Q.arcOp N) e.toLinearMap π ε harc hε f).symm
  have hsigned : ∀ f, φ (P.vertSigned f) = Q.vertSigned (φ f) := fun f => by
    funext S
    rw [hφdef, vertSigned_apply, reindexChains_apply, reindexChains_apply, vertSigned_apply,
      Finset.card_map, map_zsmul, map_zsmul, smul_comm]
    congr 2
    exact hd _
  have h0 : ∀ (X : BimoduleComplex k n) (i p b : ℤ) (x : Finset (Fin n) → X.carrier),
      x ∈ X.koszulChains i p b →
        (0 : (Finset (Fin n) → X.carrier) →ₗ[k] _) x ∈ X.koszulChains (i + 1) (p - 2) b :=
    fun X i p b x _ => by
      rw [LinearMap.zero_apply]
      exact zero_mem _
  let Φ : ChainHom P Q 0 0 0 := ⟨φ, hφmem, hφ⟩
  let Ψ : ChainHom Q P 0 0 0 := ⟨ψ, hψmem, fun g => by
    have h := hφ (ψ g)
    rw [hφψ] at h
    rw [h, hψφ]⟩
  have hiso : Φ.IsTripleIso := by
    refine Φ.isTripleIso_of_bijective 1 hvert fun i p b i' p' b' hi hp hb => ?_
    have hi' : i' + 0 = i := by omega
    have hp' : p' + 0 = p := by omega
    have hb' : b' + 0 = b := by omega
    refine ⟨Function.LeftInverse.injective (g := Ψ.hom i' p' b' hi' hp' hb') fun z =>
        Φ.hom_hom_eq Ψ 0 (h0 P) (fun f => ?_) i p b hi hp hb hi' hp' hb' z,
      Function.RightInverse.surjective (g := Ψ.hom i' p' b' hi' hp' hb') fun y =>
        Ψ.hom_hom_eq Φ 0 (h0 Q) (fun g => ?_) i' p' b' hi' hp' hb' hi hp hb y⟩
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
      exact sub_eq_zero.2 (hψφ f)
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
      exact sub_eq_zero.2 (hφψ g)
  have h := Φ.e2Equiv_rasBFC N hP hQ hminus hsigned hiso t₀ u₀ q₀
  simp only [add_zero, mul_zero, sub_zero] at h
  exact h

/-- **A linear isomorphism of complexes of bimodules, for the bigraded filtered complexes.** A
linear isomorphism between two balanced complexes of graded bimodules that commutes with the
left and the right multiplications by the variables and with the differentials and preserves the
degrees joins their bigraded filtered complexes by a map that is an isomorphism on the second
page. -/
theorem e2Equiv_rasBFC_of_linearEquiv {P Q : BimoduleComplex k n} (e : P.carrier ≃ₗ[k] Q.carrier)
    (hxl : ∀ i x, e (P.xl i x) = Q.xl i (e x)) (hxr : ∀ i x, e (P.xr i x) = Q.xr i (e x))
    (hd : ∀ x, e (P.d x) = Q.d (e x))
    (hpiece : ∀ a b, (P.piece a b).map e.toLinearMap = Q.piece a b)
    (N : ℕ) (hP : P.IsBalanced N) (hQ : Q.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv (P.rasBFC N hP t₀ u₀ q₀) (Q.rasBFC N hQ t₀ u₀ q₀) :=
  e2Equiv_rasBFC_of_reindex e 1 (fun _ => 1) hxl hxr
    (fun J i _ => by
      rw [show J.map (1 : Equiv.Perm (Fin n)).toEmbedding = J from Finset.map_refl]
      rfl)
    hd hpiece N hP hQ t₀ u₀ q₀

end BimoduleComplex

end Soergel
