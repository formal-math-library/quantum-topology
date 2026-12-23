import Canon.Lemmas.Soergel.Extension
import Canon.Soergel.TwistedAction
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Twisted actions on a complex with a variable added

When the symmetric polynomials act alike on both sides of `M`, they do so on `M[y]`, as the
elementary symmetric polynomials in one variable more are `e j + y e (j - 1)`. A twisted action
on `M` therefore gives one on `M[y]`: the homotopies act on the coefficients and that of the new
strand is zero.

## Main definitions

* `Soergel.TwistedAction.extend`: the action on `M[y]`.

## Main results

* `Soergel.BimoduleComplex.lact_extend_eq_ract`: the symmetric polynomials on `M[y]`.
-/

noncomputable section

namespace Soergel

/-- An elementary symmetric polynomial in one variable more. -/
theorem esymm_fin_succ (R : Type*) [CommSemiring R] (n j : ℕ) :
    MvPolynomial.esymm (Fin (n + 1)) R (j + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R (j + 1)) +
        MvPolynomial.X (Fin.last n) *
          MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R j) := by
  classical
  have hmap : ∀ d, (Finset.univ.map Fin.castSuccEmb).powersetCard d =
      ((Finset.univ : Finset (Fin n)).powersetCard d).map
        (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding :=
    fun d => Finset.powersetCard_map _ _ _
  have hlast : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by simp
  rw [MvPolynomial.esymm, Fin.univ_castSuccEmb, Finset.cons_eq_insert,
    Finset.powersetCard_succ_insert hlast, Finset.sum_union ?_, Finset.sum_image ?_]
  · simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X, Finset.mul_sum,
      hmap, Finset.sum_map]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_)
      (Finset.sum_congr rfl fun t _ => ?_)
    · simp [Finset.mapEmbedding_apply]
    · simp [Finset.mapEmbedding_apply]
  · intro s hs t ht hst
    have h : ∀ u ∈ ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb).powersetCard j,
        Fin.last n ∉ u := fun u hu hc => hlast ((Finset.mem_powersetCard.mp hu).1 hc)
    simpa [Finset.erase_insert (h s hs), Finset.erase_insert (h t ht)] using
      congrArg (Finset.erase · (Fin.last n)) hst
  · rw [Finset.disjoint_left]
    intro t ht h
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
    exact hlast ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- Applying an operator of `M` to the coefficients. -/
def extendEnd : Module.End k M.carrier →+* Module.End k M.extend.carrier where
  toFun f := Finsupp.mapRange.linearMap f
  map_one' := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl

theorem extend_xl_castSucc_eq_extendEnd (i : Fin n) :
    M.extend.xl i.castSucc = M.extendEnd (M.xl i) :=
  M.extend_xl_castSucc i

theorem extend_xr_castSucc_eq_extendEnd (i : Fin n) :
    M.extend.xr i.castSucc = M.extendEnd (M.xr i) :=
  M.extend_xr_castSucc i

theorem commute_extend_xl_last (f : Module.End k M.carrier) :
    Commute (M.extend.xl (Fin.last n) : Module.End k M.extend.carrier) (M.extendEnd f) := by
  rw [extend_xl_last]
  exact LinearMap.ext fun u => mulVar_mapRange f u

theorem lact_extend_rename (f : MvPolynomial (Fin n) k) :
    lact M.extend (MvPolynomial.rename Fin.castSucc f) =
      Finsupp.mapRange.linearMap (lact M f) := by
  refine LinearMap.ext fun u => ?_
  induction f using MvPolynomial.induction_on generalizing u with
  | C a =>
    rw [MvPolynomial.rename_C, lact_C]
    exact Finsupp.ext fun p => (lact_C M a _).symm
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hp, hq]
    exact Finsupp.ext fun _ => rfl
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, lact_mul_X, hp, extend_xl_castSucc]
    exact Finsupp.ext fun q => (lact_mul_X M i p _).symm

theorem ract_extend_rename (f : MvPolynomial (Fin n) k) :
    ract M.extend (MvPolynomial.rename Fin.castSucc f) =
      Finsupp.mapRange.linearMap (ract M f) := by
  refine LinearMap.ext fun u => ?_
  induction f using MvPolynomial.induction_on generalizing u with
  | C a =>
    rw [MvPolynomial.rename_C, ract_C]
    exact Finsupp.ext fun p => (ract_C M a _).symm
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hp, hq]
    exact Finsupp.ext fun _ => rfl
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, ract_mul_X, hp, extend_xr_castSucc]
    exact Finsupp.ext fun q => (ract_mul_X M i p _).symm

theorem lact_extend_esymm
    (h : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (j : ℕ) :
    lact M.extend (MvPolynomial.esymm (Fin (n + 1)) k j) =
      ract M.extend (MvPolynomial.esymm (Fin (n + 1)) k j) := by
  rcases j with - | j
  · simp only [MvPolynomial.esymm_zero, map_one]
  · rw [esymm_fin_succ, map_add, map_add, map_mul, map_mul, lact_extend_rename,
      lact_extend_rename, ract_extend_rename, ract_extend_rename,
      h _ (MvPolynomial.esymm_isSymmetric _ _ _), h _ (MvPolynomial.esymm_isSymmetric _ _ _),
      show lact M.extend (MvPolynomial.X (Fin.last n)) =
        ract M.extend (MvPolynomial.X (Fin.last n)) from
        (polyAct_X _ _ _).trans (M.extend_xl_last_eq_xr_last.trans (polyAct_X _ _ _).symm)]

theorem lact_extend_eq_ract
    (h : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f)
    (f : MvPolynomial (Fin (n + 1)) k) (hf : f.IsSymmetric) :
    lact M.extend f = ract M.extend f := by
  obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin (n + 1)) (n := n + 1) k
    (le_of_eq (Fintype.card_fin _)) ⟨f, hf⟩
  have hfg : MvPolynomial.aeval (fun i : Fin (n + 1) => MvPolynomial.esymm _ k (i + 1)) g = f :=
    (MvPolynomial.esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hg)
  have key : (lact M.extend).comp (MvPolynomial.aeval fun i : Fin (n + 1) =>
      MvPolynomial.esymm (Fin (n + 1)) k (i + 1)) =
      (ract M.extend).comp (MvPolynomial.aeval fun i : Fin (n + 1) =>
        MvPolynomial.esymm (Fin (n + 1)) k (i + 1)) :=
    MvPolynomial.algHom_ext fun i => by simp [M.lact_extend_esymm h]
  rw [← hfg]
  exact DFunLike.congr_fun key g

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The action on `M[y]`, twisted by a permutation that extends `σ` and fixes the new strand. -/
def extend (T : TwistedAction M σ) (τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, τ i.castSucc = (σ i).castSucc) (hlast : τ (Fin.last n) = Fin.last n) :
    TwistedAction M.extend τ where
  ξ := Fin.lastCases (motive := fun _ => Module.End k M.extend.carrier) 0
    fun i => M.extendEnd (T.ξ i)
  u l := M.extendEnd (T.u l)
  isTwistedAction := by
    have hA := T.isTwistedAction
    have hy : ∀ f : Module.End k M.carrier,
        Commute (M.extend.xr (Fin.last n) : Module.End k M.extend.carrier) (M.extendEnd f) := by
      rw [← M.extend_xl_last_eq_xr_last]
      exact M.commute_extend_xl_last
    refine
      { x_x := fun i j => M.extend.xl_comm i j
        y_y := fun i j => M.extend.xr_comm i j
        x_y := fun i j => M.extend.xl_xr_comm i j
        map_symmetric := fun φ ψ hφ hψ p hp => by
          rw [ringHom_eq_of_X (φ := φ)
              (ψ := (lact M.extend).toRingHom.comp (MvPolynomial.map (Int.castRingHom k)))
              fun i => by simp [hφ, lact],
            ringHom_eq_of_X (φ := ψ)
              (ψ := (ract M.extend).toRingHom.comp (MvPolynomial.map (Int.castRingHom k)))
              fun i => by simp [hψ, ract]]
          exact M.lact_extend_eq_ract T.lact_eq_ract _ (hp.map _)
        x_d := fun i => (M.extend.d_xl i).symm
        y_d := fun i => (M.extend.d_xr i).symm
        x_ξ := fun i j => ?_
        y_ξ := fun i j => ?_
        x_u := fun i l => ?_
        y_u := fun i l => ?_
        u_u := fun l p => (hA.u_u l p).map M.extendEnd
        u_ξ := fun l i => ?_
        d_d := M.extend.d_comp_d
        ξ_sq := fun i => ?_
        ξ_ξ := fun i j => ?_
        d_ξ := fun i => ?_
        u_zero := by rw [hA.u_zero, map_zero]
        u_eq_zero := fun l hl => absurd hl not_top_lt
        x_deg := fun _ => trivial
        y_deg := fun _ => trivial
        d_deg := trivial
        ξ_deg := fun _ => trivial
        u_deg := fun _ => trivial
        d_u := fun l _ => ?_ }
    · induction j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact Commute.zero_right _
      | cast j =>
        rw [Fin.lastCases_castSucc]
        induction i using Fin.lastCases with
        | last => exact M.commute_extend_xl_last _
        | cast i => rw [extend_xl_castSucc_eq_extendEnd]; exact (hA.x_ξ i j).map _
    · induction j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact Commute.zero_right _
      | cast j =>
        rw [Fin.lastCases_castSucc]
        induction i using Fin.lastCases with
        | last => exact hy _
        | cast i => rw [extend_xr_castSucc_eq_extendEnd]; exact (hA.y_ξ i j).map _
    · induction i using Fin.lastCases with
      | last => exact M.commute_extend_xl_last _
      | cast i => rw [extend_xl_castSucc_eq_extendEnd]; exact (hA.x_u i l).map _
    · induction i using Fin.lastCases with
      | last => exact hy _
      | cast i => rw [extend_xr_castSucc_eq_extendEnd]; exact (hA.y_u i l).map _
    · induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact Commute.zero_right _
      | cast i => rw [Fin.lastCases_castSucc]; exact (hA.u_ξ l i).map _
    · induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact mul_zero _
      | cast i => rw [Fin.lastCases_castSucc, ← map_mul, hA.ξ_sq, map_zero]
    · induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last, zero_mul, mul_zero, neg_zero]
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [Fin.lastCases_last, zero_mul, mul_zero, neg_zero]
        | cast j =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, ← map_mul, ← map_mul, hA.ξ_ξ,
            map_neg]
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last, mul_zero, zero_mul, add_zero, hlast, extend_xl_last_eq_xr_last]
        exact (sub_self _).symm
      | cast i =>
        rw [Fin.lastCases_castSucc, h, extend_xl_castSucc_eq_extendEnd,
          extend_xr_castSucc_eq_extendEnd, ← map_sub, ← hA.d_ξ i, map_add, map_mul, map_mul]
        rfl
    · have hd : (M.extend.d : Module.End k M.extend.carrier) = M.extendEnd M.d := rfl
      rw [Fin.sum_univ_castSucc, Fin.lastCases_last, mul_zero, add_zero, hd, ← map_mul, ← map_mul,
        ← map_sub, hA.d_u l le_top, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.lastCases_castSucc, h, map_mul, map_hTwo, extend_xl_castSucc_eq_extendEnd,
        extend_xr_castSucc_eq_extendEnd]
  hasBidegree_ξ i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hasBidegree_zero
    | cast i =>
      rw [Fin.lastCases_castSucc]
      exact fun a b _ hu => M.mapRange_mem_extendPiece (T.hasBidegree_ξ i) hu
  hasBidegree_u l := fun _ _ _ hu => M.mapRange_mem_extendPiece (T.hasBidegree_u l) hu

@[simp]
theorem extend_ξ_last (T : TwistedAction M σ) (τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, τ i.castSucc = (σ i).castSucc) (hlast : τ (Fin.last n) = Fin.last n) :
    (T.extend τ h hlast).ξ (Fin.last n) = 0 := by
  simp [extend]

@[simp]
theorem extend_ξ_castSucc (T : TwistedAction M σ) (τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, τ i.castSucc = (σ i).castSucc) (hlast : τ (Fin.last n) = Fin.last n) (i : Fin n) :
    (T.extend τ h hlast).ξ i.castSucc = M.extendEnd (T.ξ i) := by
  simp [extend]

@[simp]
theorem extend_u (T : TwistedAction M σ) (τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, τ i.castSucc = (σ i).castSucc) (hlast : τ (Fin.last n) = Fin.last n) (l : ℕ) :
    (T.extend τ h hlast).u l = M.extendEnd (T.u l) :=
  rfl

end TwistedAction

end Soergel
