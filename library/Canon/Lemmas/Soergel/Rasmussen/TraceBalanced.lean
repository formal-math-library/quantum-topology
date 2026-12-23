import Canon.Lemmas.Soergel.Rasmussen.Regular
import Canon.Lemmas.Soergel.Rasmussen.Balanced
import Canon.Lemmas.Soergel.Trace
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The trace property for the filtered complexes

The bigraded filtered complex `rasBFC` of the tensor product over the polynomial ring of two
balanced complexes of graded bimodules, the first one free as a right module, does not depend on
the order of the factors, up to maps that are isomorphisms on the second page.

The proof follows that of `Soergel.BimoduleComplex.tripleHomology_tensor_comm`, through the
tensor product over the ground ring. The complex `boxtimes M M'` in twice as many variables is
not balanced: the variables of the second block act on the left through the right action on `M`
and on the right through the left action on `M'`. Exchanging the two multiplications at the
variables of the second block (`flipLast`) gives the balanced form: there the first block acts
through the left action on `M` and the right action on `M'`, the second block through the left
action on `M'` and the right action on `M`. The operators `x ↦ x_s x - x x_s` of the second block
only change sign, so the balanced form still has the tensor product over the polynomial ring as
its quotient by a regular sequence, and the symmetry with the Koszul sign exchanges the two
blocks of the balanced form without any sign.

## Main definitions

* `Soergel.BimoduleComplex.flipLast`: the complex with the left and the right multiplications
  exchanged at the variables of the second block.

## Main results

* `Soergel.BimoduleComplex.isBalanced_flipLast_boxtimes`: the balanced form of the tensor
  product over the ground ring of two balanced complexes is balanced.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_boxtimes`: the balanced form and the tensor product
  over the polynomial ring.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_boxtimes_comm`: exchanging the factors of the balanced
  form.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_tensor_comm`: the trace property.
* `KhovanovRozansky.Rasmussen.rightFree_rouquierModel`: the model of the Rouquier complex of a
  braid word is free as a right module.
-/

open TensorProduct

noncomputable section

open KhovanovRozansky.Rasmussen

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n m : ℕ}

/-! ### Exchanging the multiplications at the variables of the second block -/

/-- The complex with the left and the right multiplications exchanged at the variables of the
second block. (For `boxtimes M M'` this is the balanced form: the first block acts through the
left action on `M` and the right action on `M'`, the second block through the left action on
`M'` and the right action on `M`.) -/
def flipLast (P : BimoduleComplex k (n + m)) : BimoduleComplex k (n + m) where
  carrier := P.carrier
  xl := Fin.addCases (fun q => P.xl (Fin.castAdd m q)) (fun q => P.xr (Fin.natAdd n q))
  xr := Fin.addCases (fun q => P.xr (Fin.castAdd m q)) (fun q => P.xl (Fin.natAdd n q))
  xl_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact P.xl_comm _ _
    · exact P.xl_xr_comm _ _
    · exact (P.xl_xr_comm _ _).symm
    · exact P.xr_comm _ _
  xr_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact P.xr_comm _ _
    · exact (P.xl_xr_comm _ _).symm
    · exact P.xl_xr_comm _ _
    · exact P.xl_comm _ _
  xl_xr_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact P.xl_xr_comm _ _
    · exact P.xl_comm _ _
    · exact P.xr_comm _ _
    · exact (P.xl_xr_comm _ _).symm
  piece := P.piece
  isInternal := P.isInternal
  xl_mem i a b x hx := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      exact P.xl_mem _ a b x hx
    · rw [Fin.addCases_right]
      exact P.xr_mem _ a b x hx
  xr_mem i a b x hx := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      exact P.xr_mem _ a b x hx
    · rw [Fin.addCases_right]
      exact P.xl_mem _ a b x hx
  d := P.d
  d_xl i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      exact P.d_xl _
    · rw [Fin.addCases_right]
      exact P.d_xr _
  d_xr i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      exact P.d_xr _
    · rw [Fin.addCases_right]
      exact P.d_xl _
  d_mem := P.d_mem
  d_comp_d := P.d_comp_d

theorem flipLast_xl_castAdd (P : BimoduleComplex k (n + m)) (q : Fin n) :
    P.flipLast.xl (Fin.castAdd m q) = P.xl (Fin.castAdd m q) :=
  Fin.addCases_left (motive := fun _ => P.carrier →ₗ[k] P.carrier)
    (left := fun q => P.xl (Fin.castAdd m q)) (right := fun q => P.xr (Fin.natAdd n q)) q

theorem flipLast_xl_natAdd (P : BimoduleComplex k (n + m)) (q : Fin m) :
    P.flipLast.xl (Fin.natAdd n q) = P.xr (Fin.natAdd n q) :=
  Fin.addCases_right (motive := fun _ => P.carrier →ₗ[k] P.carrier)
    (left := fun q => P.xl (Fin.castAdd m q)) (right := fun q => P.xr (Fin.natAdd n q)) q

theorem flipLast_xr_castAdd (P : BimoduleComplex k (n + m)) (q : Fin n) :
    P.flipLast.xr (Fin.castAdd m q) = P.xr (Fin.castAdd m q) :=
  Fin.addCases_left (motive := fun _ => P.carrier →ₗ[k] P.carrier)
    (left := fun q => P.xr (Fin.castAdd m q)) (right := fun q => P.xl (Fin.natAdd n q)) q

theorem flipLast_xr_natAdd (P : BimoduleComplex k (n + m)) (q : Fin m) :
    P.flipLast.xr (Fin.natAdd n q) = P.xl (Fin.natAdd n q) :=
  Fin.addCases_right (motive := fun _ => P.carrier →ₗ[k] P.carrier)
    (left := fun q => P.xr (Fin.castAdd m q)) (right := fun q => P.xl (Fin.natAdd n q)) q

/-- The operators `x ↦ x_q x - x x_q` of the variables of the second block change sign. -/
theorem flipLast_theta_natAdd (P : BimoduleComplex k (n + m)) (q : Fin m) :
    P.flipLast.theta (Fin.natAdd n q) = -P.theta (Fin.natAdd n q) := by
  rw [theta, theta, flipLast_xl_natAdd, flipLast_xr_natAdd, neg_sub]
  rfl

/-! ### The multiplications of the tensor product over the ground ring -/

theorem boxtimes_xl_castAdd (M M' : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M M').xl (Fin.castAdd n q) = TensorProduct.map (M.xl q) LinearMap.id :=
  Fin.addCases_left
    (motive := fun _ => M.carrier ⊗[k] M'.carrier →ₗ[k] M.carrier ⊗[k] M'.carrier)
    (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
    (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) q

theorem boxtimes_xl_natAdd (M M' : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M M').xl (Fin.natAdd n q) = TensorProduct.map (M.xr q) LinearMap.id :=
  Fin.addCases_right
    (motive := fun _ => M.carrier ⊗[k] M'.carrier →ₗ[k] M.carrier ⊗[k] M'.carrier)
    (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
    (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) q

theorem boxtimes_xr_castAdd (M M' : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M M').xr (Fin.castAdd n q) = TensorProduct.map LinearMap.id (M'.xr q) :=
  Fin.addCases_left
    (motive := fun _ => M.carrier ⊗[k] M'.carrier →ₗ[k] M.carrier ⊗[k] M'.carrier)
    (left := fun q => TensorProduct.map LinearMap.id (M'.xr q))
    (right := fun q => TensorProduct.map LinearMap.id (M'.xl q)) q

theorem boxtimes_xr_natAdd (M M' : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M M').xr (Fin.natAdd n q) = TensorProduct.map LinearMap.id (M'.xl q) :=
  Fin.addCases_right
    (motive := fun _ => M.carrier ⊗[k] M'.carrier →ₗ[k] M.carrier ⊗[k] M'.carrier)
    (left := fun q => TensorProduct.map LinearMap.id (M'.xr q))
    (right := fun q => TensorProduct.map LinearMap.id (M'.xl q)) q

/-- The balanced form of the tensor product over the ground ring of two balanced complexes is
balanced. -/
theorem isBalanced_flipLast_boxtimes (M M' : BimoduleComplex k n) (N : ℕ)
    (hM : M.IsBalanced N) (hM' : M'.IsBalanced N) : (boxtimes M M').flipLast.IsBalanced N := by
  rw [isBalanced_iff] at hM hM'
  have h1 : ∀ (f : M.carrier →ₗ[k] M.carrier) (j : ℕ) (x : M.carrier) (x' : M'.carrier),
      ((TensorProduct.map f (LinearMap.id : M'.carrier →ₗ[k] M'.carrier)) ^ j) (x ⊗ₜ[k] x') =
        (f ^ j) x ⊗ₜ[k] x' := by
    intro f j x x'
    rw [TensorProduct.map_pow, TensorProduct.map_tmul, ← Module.End.one_eq_id, one_pow,
      Module.End.one_apply]
  have h2 : ∀ (f : M'.carrier →ₗ[k] M'.carrier) (j : ℕ) (x : M.carrier) (x' : M'.carrier),
      ((TensorProduct.map (LinearMap.id : M.carrier →ₗ[k] M.carrier) f) ^ j) (x ⊗ₜ[k] x') =
        x ⊗ₜ[k] (f ^ j) x' := by
    intro f j x x'
    rw [TensorProduct.map_pow, TensorProduct.map_tmul, ← Module.End.one_eq_id, one_pow,
      Module.End.one_apply]
  have key : ∑ q : Fin n, ((TensorProduct.map (M.xl q) LinearMap.id :
        Module.End k (M.carrier ⊗[k] M'.carrier)) ^ (N + 1) -
        (TensorProduct.map LinearMap.id (M'.xr q)) ^ (N + 1)) +
      ∑ q : Fin n, ((TensorProduct.map LinearMap.id (M'.xl q) :
        Module.End k (M.carrier ⊗[k] M'.carrier)) ^ (N + 1) -
        (TensorProduct.map (M.xr q) LinearMap.id) ^ (N + 1)) = 0 := by
    refine TensorProduct.ext' fun x x' => ?_
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, h1, h2,
      LinearMap.zero_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← TensorProduct.sum_tmul,
      ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum, hM x, hM' x']
    abel
  have e1 : ∀ q : Fin n, (boxtimes M M').flipLast.xl (Fin.castAdd n q) =
      TensorProduct.map (M.xl q) LinearMap.id :=
    fun q => (flipLast_xl_castAdd _ q).trans (boxtimes_xl_castAdd M M' q)
  have e2 : ∀ q : Fin n, (boxtimes M M').flipLast.xr (Fin.castAdd n q) =
      TensorProduct.map LinearMap.id (M'.xr q) :=
    fun q => (flipLast_xr_castAdd _ q).trans (boxtimes_xr_castAdd M M' q)
  have e3 : ∀ q : Fin n, (boxtimes M M').flipLast.xl (Fin.natAdd n q) =
      TensorProduct.map LinearMap.id (M'.xl q) :=
    fun q => (flipLast_xl_natAdd _ q).trans (boxtimes_xr_natAdd M M' q)
  have e4 : ∀ q : Fin n, (boxtimes M M').flipLast.xr (Fin.natAdd n q) =
      TensorProduct.map (M.xr q) LinearMap.id :=
    fun q => (flipLast_xr_natAdd _ q).trans (boxtimes_xl_natAdd M M' q)
  rw [IsBalanced, Fin.sum_univ_add]
  simp only [e1, e2, e3, e4]
  exact key

/-! ### The balanced form and the tensor product over the polynomial ring -/

/-- The balanced tensor product over the ground ring of two balanced complexes, the first one
free as a right module, and their tensor product over the polynomial ring have filtered
complexes that are isomorphic from the second page on. -/
theorem e2Equiv_rasBFC_boxtimes (M M' : BimoduleComplex k n) (hM : M.RightFree) (N : ℕ)
    (hB : M.IsBalanced N) (hB' : M'.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((boxtimes M M').flipLast.rasBFC N (isBalanced_flipLast_boxtimes M M' N hB hB')
      t₀ u₀ q₀) ((M.tensor M').rasBFC N (hB.tensor hB') t₀ u₀ q₀) := by
  have hθ : ∀ s : Fin n, (boxtimes M M').flipLast.theta (Fin.natAdd n s) = -innerTheta M M' s :=
    fun s => by
      rw [flipLast_theta_natAdd, boxtimes_theta_natAdd]
      rfl
  have hr : ∀ s : Fin n, LinearMap.range ((boxtimes M M').flipLast.theta (Fin.natAdd n s)) =
      LinearMap.range (innerTheta M M' s) := fun s => by
    rw [hθ]
    exact LinearMap.range_neg (innerTheta M M' s)
  refine e2Equiv_rasBFC_of_regular (boxtimes M M').flipLast (M.tensor M') (tensorKer M M').mkQ
    (Submodule.mkQ_surjective (tensorKer M M')) ?_ ?_ ?_ ?_ ?_ ?_ N _ _ t₀ u₀ q₀
  · simp only [hr]
    exact (Submodule.ker_mkQ (tensorKer M M')).trans (tensorKer_eq_iSup_range_innerTheta M M')
  · intro q x
    rw [flipLast_xl_castAdd, boxtimes_xl_castAdd]
    rfl
  · intro q x
    rw [flipLast_xr_castAdd, boxtimes_xr_castAdd]
    rfl
  · intro x
    rfl
  · intro a b
    exact (tensorPiece_eq_map M M' a b).symm
  · intro j g hg
    simp only [hr] at hg ⊢
    rw [hθ] at hg
    exact innerTheta_regular M M' hM j g (neg_mem_iff.mp hg)

/-! ### Exchanging the factors of the balanced form -/

/-- The symmetry with the Koszul sign carries an operator of the first factor that preserves the
homological degree to the same operator of the second factor. -/
theorem signedSwap_map_left (M M' : BimoduleComplex k n) (f : M.carrier →ₗ[k] M.carrier) (c : ℤ)
    (hf : ∀ a b x, x ∈ M.piece a b → f x ∈ M.piece (a + c) b) (t : M.carrier ⊗[k] M'.carrier) :
    signedSwap M M' (TensorProduct.map f LinearMap.id t) =
      TensorProduct.map LinearMap.id f (signedSwap M M' t) := by
  have h : (signedSwap M M').toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
      TensorProduct.map LinearMap.id f ∘ₗ (signedSwap M M').toLinearMap := by
    refine tensor_ext_of_piece M M' ?_
    intro a b a' b' x x' hx hx'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, signedSwap_tmul M M' (hf a b x hx) hx', signedSwap_tmul M M' hx hx',
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
  exact LinearMap.congr_fun h t

/-- The symmetry with the Koszul sign carries an operator of the second factor that preserves
the homological degree to the same operator of the first factor. -/
theorem signedSwap_map_right (M M' : BimoduleComplex k n) (g : M'.carrier →ₗ[k] M'.carrier)
    (c : ℤ) (hg : ∀ a b x, x ∈ M'.piece a b → g x ∈ M'.piece (a + c) b)
    (t : M.carrier ⊗[k] M'.carrier) :
    signedSwap M M' (TensorProduct.map LinearMap.id g t) =
      TensorProduct.map g LinearMap.id (signedSwap M M' t) := by
  have h : (signedSwap M M').toLinearMap ∘ₗ TensorProduct.map LinearMap.id g =
      TensorProduct.map g LinearMap.id ∘ₗ (signedSwap M M').toLinearMap := by
    refine tensor_ext_of_piece M M' ?_
    intro a b a' b' x x' hx hx'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, signedSwap_tmul M M' hx (hg a' b' x' hx'), signedSwap_tmul M M' hx hx',
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
  exact LinearMap.congr_fun h t

/-- Exchanging the factors of the balanced tensor product over the ground ring of two balanced
complexes does not change the filtered complex from the second page on. -/
theorem e2Equiv_rasBFC_boxtimes_comm (M M' : BimoduleComplex k n) (N : ℕ)
    (hB : M.IsBalanced N) (hB' : M'.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((boxtimes M M').flipLast.rasBFC N (isBalanced_flipLast_boxtimes M M' N hB hB')
      t₀ u₀ q₀)
      ((boxtimes M' M).flipLast.rasBFC N (isBalanced_flipLast_boxtimes M' M N hB' hB) t₀ u₀
        q₀) := by
  refine e2Equiv_rasBFC_of_reindex (P := (boxtimes M M').flipLast)
    (Q := (boxtimes M' M).flipLast) (signedSwap M M') (finAddFlip : Equiv.Perm (Fin (n + n)))
    blockSign ?_ ?_ blockSign_insert ?_ ?_ N _ _ t₀ u₀ q₀
  · intro i x
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · rw [finAddFlip_apply_castAdd, flipLast_xl_natAdd, boxtimes_xr_natAdd, flipLast_xl_castAdd,
        boxtimes_xl_castAdd]
      exact signedSwap_map_right M M' (M'.xl q) 2 (M'.xl_mem q) x
    · rw [finAddFlip_apply_natAdd, flipLast_xl_castAdd, boxtimes_xl_castAdd, flipLast_xl_natAdd,
        boxtimes_xr_natAdd]
      exact signedSwap_map_left M M' (M.xl q) 2 (M.xl_mem q) x
  · intro i x
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · rw [finAddFlip_apply_castAdd, flipLast_xr_natAdd, boxtimes_xl_natAdd, flipLast_xr_castAdd,
        boxtimes_xr_castAdd]
      exact signedSwap_map_left M M' (M.xr q) 2 (M.xr_mem q) x
    · rw [finAddFlip_apply_natAdd, flipLast_xr_castAdd, boxtimes_xr_castAdd, flipLast_xr_natAdd,
        boxtimes_xl_natAdd]
      exact signedSwap_map_right M M' (M'.xr q) 2 (M'.xr_mem q) x
  · intro x
    exact LinearMap.congr_fun (signedSwap_comp_tensorD M M') x
  · intro a b
    exact signedSwap_map_tensorPiece M M' (a, b)

/-! ### The trace property -/

/-- **The trace property for the filtered complexes.** For balanced complexes of graded
bimodules that are free as right modules, the filtered complex of the tensor product over the
polynomial ring does not depend on the order of the factors, from the second page on. -/
theorem e2Equiv_rasBFC_tensor_comm (M M' : BimoduleComplex k n) (hM : M.RightFree)
    (hM' : M'.RightFree) (N : ℕ) (hB : M.IsBalanced N) (hB' : M'.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((M.tensor M').rasBFC N (hB.tensor hB') t₀ u₀ q₀)
      ((M'.tensor M).rasBFC N (hB'.tensor hB) t₀ u₀ q₀) :=
  ((e2Equiv_rasBFC_boxtimes M M' hM N hB hB' t₀ u₀ q₀).symm.trans
    (e2Equiv_rasBFC_boxtimes_comm M M' N hB hB' t₀ u₀ q₀)).trans
    (e2Equiv_rasBFC_boxtimes M' M hM' N hB' hB t₀ u₀ q₀)

end BimoduleComplex

end Soergel

namespace KhovanovRozansky.Rasmussen

open Soergel Soergel.BimoduleComplex

/-- The model of the Rouquier complex of a word is free as a right module. -/
theorem rightFree_rouquierModel {k : Type} [CommRing k] {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    (rouquierModel k m w).RightFree := by
  induction w with
  | nil => exact RightFree.regular
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    cases b
    · exact RightFree.Fm ih _ _
    · exact RightFree.Fp ih _ _

end KhovanovRozansky.Rasmussen
