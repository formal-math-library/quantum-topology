import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.CrossingChange
import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.TwistedCoordinates
import Canon.Lemmas.Soergel.Yified.HochschildHom
import Canon.Soergel.TwistedAction

/-!
# The maps between the complexes of the two crossings in front of a complex

For a complex `M` with a twisted action, the maps between `positiveEH ⊗ M`, `negativeEH ⊗ M` and
`M` that contract the cone of the crossing change onto two copies of `M`: the crossing change,
the identity `R(1) → R(-1)`, the identity of `B` backwards, the projections onto the components
and the inclusions of `1` and of `x_lo ⊗ 1 - 1 ⊗ x_hi`; with their commutation rules with the
differentials and the dot-sliding homotopies.

## Main definitions

* `Soergel.CrossingMaps.changeMap`, `raiseMap`, `backMap`.
* `Soergel.CrossingMaps.posContract`, `negContract`, `mulContract`.
* `Soergel.CrossingMaps.posInclusion`, `negInclusion`, `unitInclusion`.
-/

open scoped TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The tensor product of a map with the identity of the second factor. -/
def mapLeft {A B : BimoduleComplex k n} (M : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : ∀ j m, f (A.xr j m) = B.xr j (f m)) :
    (A.tensor M).carrier →ₗ[k] (B.tensor M).carrier :=
  tensorMap f LinearMap.id hf fun _ _ => rfl

/-- The map `mapLeft M f` on a pure tensor. -/
theorem mapLeft_tmul {A B : BimoduleComplex k n} (M : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : ∀ j m, f (A.xr j m) = B.xr j (f m)) (m : A.carrier)
    (m' : M.carrier) : mapLeft M f hf (tmul A M m m') = tmul B M (f m) m' :=
  rfl

/-- If `f` is a map of bimodules of some bidegree, so is `mapLeft M f`. -/
theorem isBimodHom_mapLeft {A B : BimoduleComplex k n} (M : BimoduleComplex k n) {a b : ℤ}
    {f : A.carrier →ₗ[k] B.carrier} (hf : IsBimodHom A B a b f) :
    IsBimodHom (A.tensor M) (B.tensor M) a b (mapLeft M f hf.xr) :=
  (hf.tensorMap (IsBimodHom.id M)).congr_deg (add_zero _) (add_zero _)

/-- An integer can be pulled out of the first factor of a pure tensor. -/
theorem zsmul_tmul (A M : BimoduleComplex k n) (c : ℤ) (m : A.carrier) (m' : M.carrier) :
    tmul A M (c • m) m' = c • tmul A M m m' :=
  map_zsmul ((tmulₗ A M).flip m') c m

/-- An element of the first factor whose values on polynomials are balanced: it can take up the
left action of a polynomial on the second factor. -/
theorem tmul_lact (A M : BimoduleComplex k n) (g : MvPolynomial (Fin n) k →ₗ[k] A.carrier)
    (hg : ∀ j f, g (MvPolynomial.X j * f) = A.xr j (g f)) (f : MvPolynomial (Fin n) k)
    (m : M.carrier) : tmul A M (g 1) (lact M f m) = tmul A M (g f) m := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [lact_C, tmul_smul, ← mul_one (MvPolynomial.C a), MvPolynomial.C_mul', map_smul, smul_tmul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, tmul_add, hp, hq, map_add, add_tmul]
  | mul_X p j hp => rw [lact_mul_X, hp, mul_comm, hg, xr_tmul]

/-- Contraction of the first factor with a polynomial-valued map. -/
def contractLeft {A : BimoduleComplex k n} (M : BimoduleComplex k n)
    (g : A.carrier →ₗ[k] MvPolynomial (Fin n) k)
    (hg : ∀ j m, g (A.xr j m) = MvPolynomial.X j * g m) :
    (A.tensor M).carrier →ₗ[k] M.carrier :=
  tensorLift A M ((lact M).toLinearMap ∘ₗ g) fun j m m' => by
    change lact M (g (A.xr j m)) m' = lact M (g m) (M.xl j m')
    rw [hg, mul_comm, lact_mul_X]

/-- The contraction of a pure tensor: the polynomial of the first factor acts on the second. -/
theorem contractLeft_tmul {A : BimoduleComplex k n} (M : BimoduleComplex k n)
    (g : A.carrier →ₗ[k] MvPolynomial (Fin n) k)
    (hg : ∀ j m, g (A.xr j m) = MvPolynomial.X j * g m) (m : A.carrier) (m' : M.carrier) :
    contractLeft M g hg (tmul A M m m') = lact M (g m) m' :=
  rfl

/-- The contraction with a map of bimodules to the polynomials is a map of bimodules, of the
bidegree that it has on pure tensors. -/
theorem isBimodHom_contractLeft {A : BimoduleComplex k n} (M : BimoduleComplex k n) {a b : ℤ}
    (g : A.carrier →ₗ[k] MvPolynomial (Fin n) k)
    (hgl : ∀ j m, g (A.xl j m) = MvPolynomial.X j * g m)
    (hgr : ∀ j m, g (A.xr j m) = MvPolynomial.X j * g m)
    (hdeg : ∀ p q m m' p' q', m ∈ A.piece p q → m' ∈ M.piece p' q' →
      lact M (g m) m' ∈ M.piece (p + p' + a) (q + q' + b)) :
    IsBimodHom (A.tensor M) M a b (contractLeft M g hgr) where
  xl j t := by
    induction t using tensor_induction with
    | tmul m m' => rw [tensor_xl_tmul, contractLeft_tmul, contractLeft_tmul, hgl, lact_X_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  xr j t := by
    induction t using tensor_induction with
    | tmul m m' =>
      rw [tensor_xr_tmul, contractLeft_tmul, contractLeft_tmul,
        comp_lact M M (M.xr j) fun l v => (M.xl_xr_comm_apply l j v).symm]
    | add x y hx hy => simp only [map_add, hx, hy]
  mem p q t ht := by
    refine tensor_piece_induction A M
      (motive := fun t => contractLeft M g hgr t ∈ M.piece (p + a) (q + b)) ?_ ?_ ?_ ?_ t ht
    · intro p' q' m m' hm hm'
      have := hdeg _ _ m m' _ _ hm hm'
      rwa [add_sub_cancel, add_sub_cancel] at this
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
    · intro c x hx
      rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Pairing with a fixed element on which the two actions agree is a map of bimodules. -/
theorem isBimodHom_tmul (A M : BimoduleComplex k n) {a b : ℤ} {t : A.carrier}
    (ht : ∀ j, A.xl j t = A.xr j t) (hmem : t ∈ A.piece a b) :
    IsBimodHom M (A.tensor M) a b (tmulₗ A M t) where
  xl j m := by
    change tmul A M t (M.xl j m) = (A.tensor M).xl j (tmul A M t m)
    rw [tensor_xl_tmul, ht, xr_tmul]
  xr j m := rfl
  mem p q m hm := by
    have := tmul_mem_piece A M hmem hm
    rwa [add_comm a, add_comm b] at this

/-- A polynomial of one degree acts by that degree. -/
theorem lact_mem_piece (M : BimoduleComplex k n) {d p q : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n d) {m : M.carrier} (hm : m ∈ M.piece p q) :
    lact M f m ∈ M.piece (p + d) q := by
  have key : ∀ e : Fin n →₀ ℕ, ∀ c : k,
      lact M (MvPolynomial.monomial e c) m ∈ M.piece (p + 2 * e.degree) q := by
    intro e
    induction e using Finsupp.induction with
    | zero => intro c; simpa [lact_C] using Submodule.smul_mem _ c hm
    | single_add j b e hj hb ih =>
      intro c
      rw [MvPolynomial.monomial_single_add, map_add, Finsupp.degree_single]
      clear hb
      induction b with
      | zero => simpa using ih c
      | succ b ihb =>
        rw [pow_succ', mul_assoc, lact_X_mul]
        have := M.xl_mem j _ _ _ ihb
        convert this using 2
        push_cast
        ring
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun e he => ?_
  rw [← (mem_polyPiece_iff k n).mp hf e (MvPolynomial.mem_support_iff.mp he)]
  exact key e _

end BimoduleComplex

open BimoduleComplex

namespace CrossingMaps

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1)) (M : BimoduleComplex k n)

/-- The identity `R(1) → R(-1)` as a map of the complexes of the two crossings. -/
def raise : (positiveEH k n i).carrier →ₗ[k] (negativeEH k n i).carrier :=
  negInl k n i ∘ₗ posSnd k n i

/-- The identity of `B` from the complex of the negative to that of the positive crossing. -/
def back : (negativeEH k n i).carrier →ₗ[k] (positiveEH k n i).carrier :=
  posInl k n i ∘ₗ negSnd k n i

/-- The identity `R(1) → R(-1)` is a map of bimodules of bidegree `(2, -2)`. -/
theorem isBimodHom_raise :
    IsBimodHom (positiveEH k n i) (negativeEH k n i) 2 (-2) (raise i) where
  xl j m := neg_ext k n i (posSnd_xl k n i j m) (mul_zero _).symm
  xr j m := neg_ext k n i (posSnd_xr k n i j m) (mul_zero _).symm
  mem p q m hm := by
    rw [mem_negativeEH_piece_iff]
    refine ⟨?_, zero_mem _⟩
    have h := ((mem_positiveEH_piece_iff k n i p q m).mp hm).2
    simp only [show (q + -2 = -1) ↔ q = 1 by omega, show p + 2 - 1 = p + 1 by ring]
    exact h

/-- The identity of `B` backwards is a map of bimodules of bidegree zero. -/
theorem isBimodHom_back : IsBimodHom (negativeEH k n i) (positiveEH k n i) 0 0 (back i) where
  xl j m := pos_ext k n i (negSnd_xl k n i j m) (mul_zero _).symm
  xr j m := pos_ext k n i (negSnd_xr k n i j m) (mul_zero _).symm
  mem p q m hm := by
    rw [mem_positiveEH_piece_iff, add_zero, add_zero]
    exact ⟨((mem_negativeEH_piece_iff k n i p q m).mp hm).2, zero_mem _⟩

/-- The crossing change is a map of bimodules of bidegree zero. -/
theorem isBimodHom_crossingChange :
    IsBimodHom (positiveEH k n i) (negativeEH k n i) 0 0 (crossingChange k n i) where
  xl j m := (crossingChange_isChainMap k n i).toIsBimodHom.xl j m
  xr j m := (crossingChange_isChainMap k n i).toIsBimodHom.xr j m
  mem p q m hm := (crossingChange_isChainMap k n i).toIsBimodHom.mem p q m hm

/-- The crossing change in front of `M`. -/
def changeMap : ((positiveEH k n i).tensor M).carrier →ₗ[k] ((negativeEH k n i).tensor M).carrier :=
  mapLeft M (crossingChange k n i) (isBimodHom_crossingChange i).xr

/-- The identity `R(1) → R(-1)` in front of `M`. -/
def raiseMap : ((positiveEH k n i).tensor M).carrier →ₗ[k] ((negativeEH k n i).tensor M).carrier :=
  mapLeft M (raise i) (isBimodHom_raise i).xr

/-- The identity of `B` backwards in front of `M`. -/
def backMap : ((negativeEH k n i).tensor M).carrier →ₗ[k] ((positiveEH k n i).tensor M).carrier :=
  mapLeft M (back i) (isBimodHom_back i).xr

/-- The component in `R(1) ⊗ M`. -/
def posContract : ((positiveEH k n i).tensor M).carrier →ₗ[k] M.carrier :=
  contractLeft M (posSnd k n i) (posSnd_xr k n i)

/-- The component in `R(-1) ⊗ M`. -/
def negContract : ((negativeEH k n i).tensor M).carrier →ₗ[k] M.carrier :=
  contractLeft M (negFst k n i) (negFst_xr k n i)

/-- The right action of a variable on the component in `B` becomes its product when this component
is multiplied out. -/
theorem mulMap_negSnd_xr (j : Fin n) (m : (negativeEH k n i).carrier) :
    mulMap k n i (negSnd k n i ((negativeEH k n i).xr j m)) =
      MvPolynomial.X j * mulMap k n i (negSnd k n i m) := by
  rw [negSnd_xr, mulMap_mul, mulMap_tmul, one_mul]

/-- The component in `B ⊗ M` of the negative crossing, multiplied out. -/
def mulContract : ((negativeEH k n i).tensor M).carrier →ₗ[k] M.carrier :=
  contractLeft M (mulMap k n i ∘ₗ negSnd k n i) (mulMap_negSnd_xr i)

/-- The inclusion of `M` as `R(1) ⊗ M`. -/
def posInclusion : M.carrier →ₗ[k] ((positiveEH k n i).tensor M).carrier :=
  tmulₗ (positiveEH k n i) M (posInr k n i 1)

/-- The inclusion of `M` as `R(-1) ⊗ M`. -/
def negInclusion : M.carrier →ₗ[k] ((negativeEH k n i).tensor M).carrier :=
  tmulₗ (negativeEH k n i) M (negInl k n i 1)

/-- The inclusion of `M` into `B ⊗ M` by `x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
def unitInclusion : M.carrier →ₗ[k] ((positiveEH k n i).tensor M).carrier :=
  tmulₗ (positiveEH k n i) M (posInl k n i (unitMap k n i 1))

/-- The crossing change in front of `M` is a map of bimodules of bidegree zero. -/
theorem isBimodHom_changeMap : IsBimodHom ((positiveEH k n i).tensor M)
    ((negativeEH k n i).tensor M) 0 0 (changeMap i M) :=
  isBimodHom_mapLeft M (isBimodHom_crossingChange i)

/-- The identity `R(1) → R(-1)` in front of `M` is a map of bimodules of bidegree `(2, -2)`. -/
theorem isBimodHom_raiseMap : IsBimodHom ((positiveEH k n i).tensor M)
    ((negativeEH k n i).tensor M) 2 (-2) (raiseMap i M) :=
  isBimodHom_mapLeft M (isBimodHom_raise i)

/-- The identity of `B` backwards in front of `M` is a map of bimodules of bidegree zero. -/
theorem isBimodHom_backMap : IsBimodHom ((negativeEH k n i).tensor M)
    ((positiveEH k n i).tensor M) 0 0 (backMap i M) :=
  isBimodHom_mapLeft M (isBimodHom_back i)

/-- The component in `R(1) ⊗ M` is a map of bimodules of bidegree `(1, -1)`. -/
theorem isBimodHom_posContract :
    IsBimodHom ((positiveEH k n i).tensor M) M 1 (-1) (posContract i M) :=
  isBimodHom_contractLeft M _ (posSnd_xl k n i) (posSnd_xr k n i)
    fun p q m m' p' q' hm hm' => by
      obtain ⟨-, h⟩ := (mem_positiveEH_piece_iff k n i p q m).mp hm
      by_cases hq : q = 1
      · subst hq
        rw [if_pos rfl] at h
        rw [show p + p' + 1 = p' + (p + 1) by ring, show 1 + q' + -1 = q' by ring]
        exact lact_mem_piece M h hm'
      · rw [if_neg hq, Submodule.mem_bot] at h
        rw [h, map_zero, LinearMap.zero_apply]
        exact zero_mem _

/-- The component in `R(-1) ⊗ M` is a map of bimodules of bidegree `(-1, 1)`. -/
theorem isBimodHom_negContract :
    IsBimodHom ((negativeEH k n i).tensor M) M (-1) 1 (negContract i M) :=
  isBimodHom_contractLeft M _ (negFst_xl k n i) (negFst_xr k n i)
    fun p q m m' p' q' hm hm' => by
      obtain ⟨h, -⟩ := (mem_negativeEH_piece_iff k n i p q m).mp hm
      by_cases hq : q = -1
      · subst hq
        rw [if_pos rfl] at h
        rw [show p + p' + -1 = p' + (p - 1) by ring, show -1 + q' + 1 = q' by ring]
        exact lact_mem_piece M h hm'
      · rw [if_neg hq, Submodule.mem_bot] at h
        rw [h, map_zero, LinearMap.zero_apply]
        exact zero_mem _

/-- The component in `B ⊗ M`, multiplied out, is a map of bimodules of bidegree `(1, 0)`. -/
theorem isBimodHom_mulContract :
    IsBimodHom ((negativeEH k n i).tensor M) M 1 0 (mulContract i M) :=
  isBimodHom_contractLeft M _
    (fun j m => by
      change mulMap k n i (negSnd k n i _) = MvPolynomial.X j * mulMap k n i (negSnd k n i m)
      rw [negSnd_xl, mulMap_mul, mulMap_tmul, mul_one])
    (mulMap_negSnd_xr i)
    fun p q m m' p' q' hm hm' => by
      obtain ⟨-, h⟩ := (mem_negativeEH_piece_iff k n i p q m).mp hm
      by_cases hq : q = 0
      · subst hq
        rw [if_pos rfl] at h
        rw [show p + p' + 1 = p' + (p + 1) by ring, show 0 + q' + 0 = q' by ring]
        exact lact_mem_piece M (Crossing.mulMap_mem_polyPiece k n i h) hm'
      · rw [if_neg hq, Submodule.mem_bot] at h
        rw [LinearMap.comp_apply, h, map_zero, map_zero, LinearMap.zero_apply]
        exact zero_mem _

/-- The left and the right action of a variable agree on the element `1` of `R(1)`. -/
theorem xl_posInr_one (j : Fin n) :
    (positiveEH k n i).xl j (posInr k n i 1) = (positiveEH k n i).xr j (posInr k n i 1) := by
  refine pos_ext k n i ?_ ?_
  · rw [posFst_xl, posFst_xr, posFst_posInr, mul_zero, mul_zero]
  · rw [posSnd_xl, posSnd_xr]

/-- The inclusion of `M` as `R(1) ⊗ M` is a map of bimodules of bidegree `(-1, 1)`. -/
theorem isBimodHom_posInclusion :
    IsBimodHom M ((positiveEH k n i).tensor M) (-1) 1 (posInclusion i M) :=
  isBimodHom_tmul _ M (xl_posInr_one i) <| by
    rw [mem_positiveEH_piece_iff, posFst_posInr, posSnd_posInr, if_pos rfl]
    exact ⟨zero_mem _, one_mem_polyPiece k n⟩

/-- The left and the right action of a variable agree on the element `1` of `R(-1)`. -/
theorem xl_negInl_one (j : Fin n) :
    (negativeEH k n i).xl j (negInl k n i 1) = (negativeEH k n i).xr j (negInl k n i 1) := by
  refine neg_ext k n i ?_ ?_
  · rw [negFst_xl, negFst_xr]
  · rw [negSnd_xl, negSnd_xr, negSnd_negInl, mul_zero, mul_zero]

/-- The inclusion of `M` as `R(-1) ⊗ M` is a map of bimodules of bidegree `(1, -1)`. -/
theorem isBimodHom_negInclusion :
    IsBimodHom M ((negativeEH k n i).tensor M) 1 (-1) (negInclusion i M) :=
  isBimodHom_tmul _ M (xl_negInl_one i) <| by
    rw [mem_negativeEH_piece_iff, negFst_negInl, negSnd_negInl, if_pos rfl, sub_self]
    exact ⟨one_mem_polyPiece k n, zero_mem _⟩

/-- The left and the right action of a variable agree on the element `x_lo ⊗ 1 - 1 ⊗ x_hi` of
`B`. -/
theorem xl_posInl_unitMap (j : Fin n) :
    (positiveEH k n i).xl j (posInl k n i (unitMap k n i 1)) =
      (positiveEH k n i).xr j (posInl k n i (unitMap k n i 1)) := by
  refine pos_ext k n i ?_ ?_
  · rw [posFst_xl, posFst_xr, posFst_posInl, ← unitMap_X_mul, ← unitMap_X_mul']
  · rw [posSnd_xl, posSnd_xr]

/-- The element `x_lo ⊗ 1 - 1 ⊗ x_hi` of `B` has bidegree `(1, 0)`. -/
theorem posInl_unitMap_mem :
    posInl k n i (unitMap k n i 1) ∈ (positiveEH k n i).piece 1 0 := by
  rw [mem_positiveEH_piece_iff, posFst_posInl, posSnd_posInl, if_pos rfl]
  refine ⟨?_, zero_mem _⟩
  have h := Crossing.unitMap_mem_soergelPiece k n i (one_mem_polyPiece k n)
  rw [show (0 : ℤ) + 2 = 1 + 1 by ring] at h
  exact h

/-- The inclusion of `M` into `B ⊗ M` is a map of bimodules of bidegree `(1, 0)`. -/
theorem isBimodHom_unitInclusion :
    IsBimodHom M ((positiveEH k n i).tensor M) 1 0 (unitInclusion i M) :=
  isBimodHom_tmul _ M (xl_posInl_unitMap i) (posInl_unitMap_mem i)

section Coordinates

/-- The sign operator of the complex of a positive crossing. -/
theorem sign_posFst (m : (positiveEH k n i).carrier) :
    posFst k n i ((positiveEH k n i).sign m) = posFst k n i m := by
  refine LinearMap.congr_fun (f := posFst k n i ∘ₗ (positiveEH k n i).sign)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => (positiveEH k n i).piece p.1 p.2)
      (positiveEH k n i).isInternal ?_) m
  rintro ⟨a, b⟩ v hv
  rw [LinearMap.comp_apply, (positiveEH k n i).sign_of_mem hv, map_smul]
  obtain ⟨h, -⟩ := (mem_positiveEH_piece_iff k n i a b v).mp hv
  by_cases hb : b = 0
  · simp [hb]
  · rw [if_neg hb, Submodule.mem_bot] at h
    rw [h, smul_zero]

/-- The sign operator of a positive crossing is `-1` on the component in `R(1)`. -/
theorem sign_posSnd (m : (positiveEH k n i).carrier) :
    posSnd k n i ((positiveEH k n i).sign m) = -posSnd k n i m := by
  refine LinearMap.congr_fun (f := posSnd k n i ∘ₗ (positiveEH k n i).sign)
    (g := -posSnd k n i)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => (positiveEH k n i).piece p.1 p.2)
      (positiveEH k n i).isInternal ?_) m
  rintro ⟨a, b⟩ v hv
  rw [LinearMap.comp_apply, (positiveEH k n i).sign_of_mem hv, map_smul, LinearMap.neg_apply]
  obtain ⟨-, h⟩ := (mem_positiveEH_piece_iff k n i a b v).mp hv
  by_cases hb : b = 1
  · simp [hb]
  · rw [if_neg hb, Submodule.mem_bot] at h
    rw [h, smul_zero, neg_zero]

/-- The sign operator of a negative crossing is `-1` on the component in `R(-1)`. -/
theorem sign_negFst (m : (negativeEH k n i).carrier) :
    negFst k n i ((negativeEH k n i).sign m) = -negFst k n i m := by
  refine LinearMap.congr_fun (f := negFst k n i ∘ₗ (negativeEH k n i).sign)
    (g := -negFst k n i)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => (negativeEH k n i).piece p.1 p.2)
      (negativeEH k n i).isInternal ?_) m
  rintro ⟨a, b⟩ v hv
  rw [LinearMap.comp_apply, (negativeEH k n i).sign_of_mem hv, map_smul, LinearMap.neg_apply]
  obtain ⟨h, -⟩ := (mem_negativeEH_piece_iff k n i a b v).mp hv
  by_cases hb : b = -1
  · simp [hb]
  · rw [if_neg hb, Submodule.mem_bot] at h
    rw [h, smul_zero, neg_zero]

/-- The sign operator of a negative crossing is `1` on the component in `B`. -/
theorem sign_negSnd (m : (negativeEH k n i).carrier) :
    negSnd k n i ((negativeEH k n i).sign m) = negSnd k n i m := by
  refine LinearMap.congr_fun (f := negSnd k n i ∘ₗ (negativeEH k n i).sign)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => (negativeEH k n i).piece p.1 p.2)
      (negativeEH k n i).isInternal ?_) m
  rintro ⟨a, b⟩ v hv
  rw [LinearMap.comp_apply, (negativeEH k n i).sign_of_mem hv, map_smul]
  obtain ⟨-, h⟩ := (mem_negativeEH_piece_iff k n i a b v).mp hv
  by_cases hb : b = 0
  · simp [hb]
  · rw [if_neg hb, Submodule.mem_bot] at h
    rw [h, smul_zero]

/-- The dot-sliding homotopies of a positive crossing lead from `R(1)` to `B`, by multiples of the
map that sends `1` to `x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem positive_xi_posFst (j : Fin n) (m : (positiveEH k n i).carrier) :
    posFst k n i ((TwistedAction.positive k n i).ξ j m) =
      crossingCoeff i j • unitMap k n i (posSnd k n i m) :=
  rfl

/-- The dot-sliding homotopies of a positive crossing have no component in `R(1)`. -/
theorem positive_xi_posSnd (j : Fin n) (m : (positiveEH k n i).carrier) :
    posSnd k n i ((TwistedAction.positive k n i).ξ j m) = 0 :=
  zsmul_zero _

/-- The dot-sliding homotopies of a negative crossing lead from `B` to `R(-1)`, by multiples of the
multiplication. -/
theorem negative_xi_negFst (j : Fin n) (m : (negativeEH k n i).carrier) :
    negFst k n i ((TwistedAction.negative k n i).ξ j m) =
      crossingCoeff i j • mulMap k n i (negSnd k n i m) :=
  rfl

/-- The dot-sliding homotopies of a negative crossing have no component in `B`. -/
theorem negative_xi_negSnd (j : Fin n) (m : (negativeEH k n i).carrier) :
    negSnd k n i ((TwistedAction.negative k n i).ξ j m) = 0 :=
  zsmul_zero _

/-- The dot-sliding homotopies of a tensor product on a pure tensor. -/
theorem tensor_xi_tmul {A : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction A σ) (T : TwistedAction M τ) (j : Fin n) (m : A.carrier) (m' : M.carrier) :
    (S.tensor T).ξ j (tmul A M m m') =
      tmul A M (S.ξ j m) m' + tmul A M (A.sign m) (T.ξ (σ j) m') :=
  rfl

/-- The operator `u 2` of a tensor product on a pure tensor. -/
theorem tensor_u_two_tmul {A : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction A σ) (T : TwistedAction M τ) (m : A.carrier) (m' : M.carrier) :
    (S.tensor T).u 2 (tmul A M m m') = tmul A M (S.u 2 m) m' + tmul A M m (T.u 2 m') +
      ∑ j, tmul A M (S.ξ j (A.sign m)) (T.ξ (σ j) m') := by
  rw [TwistedAction.tensor_u S T le_top]
  simp only [tensorHigher, hThree_two, one_mul, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

end Coordinates

section Relations

/-- The action on the complex of the positive crossing in front of `M`. -/
abbrev posAction {M : BimoduleComplex k n} {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ) :
    TwistedAction ((positiveEH k n i).tensor M) (τ * Braid.BraidGroup.adjSwap n i) :=
  (TwistedAction.positive k n i).tensor T

/-- The action on the complex of the negative crossing in front of `M`. -/
abbrev negAction {M : BimoduleComplex k n} {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ) :
    TwistedAction ((negativeEH k n i).tensor M) (τ * Braid.BraidGroup.adjSwap n i) :=
  (TwistedAction.negative k n i).tensor T

variable {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ) (j : Fin n)

/-- The dot-sliding homotopies commute with the left action of polynomials. -/
theorem xi_lact (l : Fin n) (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    T.ξ l (lact M f m) = lact M f (T.ξ l m) :=
  comp_lact M M (T.ξ l) (fun a v => LinearMap.congr_fun (T.isTwistedAction.x_ξ a l).eq.symm v) f m

/-- The operator `u 2` commutes with the left action of polynomials. -/
theorem u_lact (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    T.u 2 (lact M f m) = lact M f (T.u 2 m) :=
  comp_lact M M (T.u 2) (fun a v => LinearMap.congr_fun (T.isTwistedAction.x_u a 2).eq.symm v) f m

/-- The map `raiseMap` vanishes on `B ⊗ M`, the image of `backMap`. -/
theorem raiseMap_comp_backMap : raiseMap i M ∘ₗ backMap i M = 0 :=
  tensor_ext _ _ fun _ m' => (congrArg (fun t => tmul _ M t m')
    (map_zero (negInl k n i))).trans (zero_tmul _ _ _)

/-- The map `backMap` vanishes on `R(-1) ⊗ M`, the image of `raiseMap`. -/
theorem backMap_comp_raiseMap : backMap i M ∘ₗ raiseMap i M = 0 :=
  tensor_ext _ _ fun _ m' => (congrArg (fun t => tmul _ M t m')
    (map_zero (posInl k n i))).trans (zero_tmul _ _ _)

/-- The crossing change commutes with the differentials. -/
theorem changeMap_comp_d :
    changeMap i M ∘ₗ ((positiveEH k n i).tensor M).d =
      ((negativeEH k n i).tensor M).d ∘ₗ changeMap i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, changeMap, tensor_d_tmul, mapLeft_tmul, map_add]
  rw [(isBimodHom_crossingChange i).sign_apply_zero]
  refine congrArg₂ (· + ·) (congrArg (fun t => tmul _ M t m') ?_) rfl
  refine neg_ext k n i ?_ ?_
  · rw [negFst_crossingChange, negFst_d]
  · rw [negSnd_crossingChange, posFst_d, negSnd_d, negFst_crossingChange, map_zero]

/-- The crossing change commutes with the dot-sliding homotopies up to multiples of the commutator
of `raiseMap` with the differentials. -/
theorem changeMap_comp_xi :
    (negAction i T).ξ j ∘ₗ changeMap i M +
        crossingCoeff i j • (((negativeEH k n i).tensor M).d ∘ₗ raiseMap i M) =
      changeMap i M ∘ₗ (posAction i T).ξ j +
          crossingCoeff i j • (raiseMap i M ∘ₗ ((positiveEH k n i).tensor M).d) := by
  refine tensor_ext _ _ fun m m' => ?_
  have hs : (negativeEH k n i).sign (raise i m) = raise i ((positiveEH k n i).sign m) := by
    rw [(isBimodHom_raise i).sign_apply]
    simp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, changeMap, raiseMap,
    tensor_xi_tmul, tensor_d_tmul, mapLeft_tmul, map_add]
  rw [(isBimodHom_crossingChange i).sign_apply_zero, hs]
  simp only [smul_add]
  rw [add_add_add_comm, add_add_add_comm (b := tmul _ M (crossingChange k n i _) (T.ξ _ _))]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [← zsmul_tmul, ← add_tmul]
  refine congrArg (fun t => tmul _ M t m') (neg_ext k n i ?_ ?_)
  · simp only [map_add, map_zsmul, negative_xi_negFst, negSnd_crossingChange,
      negFst_crossingChange, negFst_d, zsmul_zero, add_zero, zero_add, raise, LinearMap.comp_apply,
      negFst_negInl, posSnd_d]
  · simp only [map_add, map_zsmul, negative_xi_negSnd, negSnd_crossingChange, negSnd_d,
      raise, LinearMap.comp_apply, negFst_negInl, negSnd_negInl, positive_xi_posFst, zsmul_zero,
      zero_add, add_zero]

/-- The map `raiseMap` commutes with the dot-sliding homotopies. -/
theorem raiseMap_comp_xi :
    (negAction i T).ξ j ∘ₗ raiseMap i M = raiseMap i M ∘ₗ (posAction i T).ξ j := by
  refine tensor_ext _ _ fun m m' => ?_
  have hs : (negativeEH k n i).sign (raise i m) = raise i ((positiveEH k n i).sign m) := by
    rw [(isBimodHom_raise i).sign_apply]
    simp
  simp only [LinearMap.comp_apply, raiseMap, tensor_xi_tmul, mapLeft_tmul, map_add, hs]
  refine congrArg₂ (· + ·) (congrArg (fun t => tmul _ M t m') (neg_ext k n i ?_ ?_)) rfl
  · simp only [raise, negative_xi_negFst, LinearMap.comp_apply, negSnd_negInl, map_zero,
      zsmul_zero, positive_xi_posSnd]
  · simp only [raise, negative_xi_negSnd, LinearMap.comp_apply, negSnd_negInl]

/-- The map `backMap` commutes with the dot-sliding homotopies. -/
theorem backMap_comp_xi :
    (posAction i T).ξ j ∘ₗ backMap i M = backMap i M ∘ₗ (negAction i T).ξ j := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, backMap, tensor_xi_tmul, mapLeft_tmul, map_add,
    (isBimodHom_back i).sign_apply_zero]
  refine congrArg₂ (· + ·) (congrArg (fun t => tmul _ M t m') (pos_ext k n i ?_ ?_)) rfl
  · simp only [back, positive_xi_posFst, LinearMap.comp_apply, posSnd_posInl, map_zero,
      zsmul_zero, negative_xi_negSnd]
  · simp only [back, positive_xi_posSnd, LinearMap.comp_apply, posSnd_posInl]

/-- The crossing change has no component in `R(-1) ⊗ M`. -/
theorem negContract_comp_changeMap : negContract i M ∘ₗ changeMap i M = 0 := by
  refine tensor_ext _ _ fun m m' => ?_
  simp [negContract, changeMap, mapLeft_tmul, contractLeft_tmul]

/-- The component of `raiseMap` in `R(-1) ⊗ M` is that of the argument in `R(1) ⊗ M`. -/
theorem negContract_comp_raiseMap : negContract i M ∘ₗ raiseMap i M = posContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp [negContract, posContract, raiseMap, raise, mapLeft_tmul, contractLeft_tmul]

/-- The map `raiseMap` has no component in `B ⊗ M`. -/
theorem mulContract_comp_raiseMap : mulContract i M ∘ₗ raiseMap i M = 0 := by
  refine tensor_ext _ _ fun m m' => ?_
  simp [mulContract, raiseMap, raise, mapLeft_tmul, contractLeft_tmul]

/-- The map `backMap` has no component in `R(1) ⊗ M`. -/
theorem posContract_comp_backMap : posContract i M ∘ₗ backMap i M = 0 := by
  refine tensor_ext _ _ fun m m' => ?_
  simp [posContract, backMap, back, mapLeft_tmul, contractLeft_tmul]

/-- The component in `R(-1) ⊗ M` anticommutes with the differentials. -/
theorem negContract_comp_d :
    negContract i M ∘ₗ ((negativeEH k n i).tensor M).d = -(M.d ∘ₗ negContract i M) := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, negContract, tensor_d_tmul, map_add,
    contractLeft_tmul, negFst_d, sign_negFst, map_zero, map_neg, LinearMap.zero_apply, zero_add,
    comp_lact M M M.d M.d_xl_apply]

/-- The component in `R(-1) ⊗ M` anticommutes with the dot-sliding homotopies up to multiples of
`mulContract`. -/
theorem negContract_comp_xi :
    negContract i M ∘ₗ (negAction i T).ξ j =
      crossingCoeff i j • mulContract i M -
          T.ξ (Braid.BraidGroup.adjSwap n i j) ∘ₗ negContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, negContract,
    mulContract, tensor_xi_tmul, map_add, contractLeft_tmul, negative_xi_negFst, sign_negFst,
    map_neg, map_zsmul, LinearMap.neg_apply, ← sub_eq_add_neg,
    xi_lact]

/-- The component in `R(1) ⊗ M` anticommutes with the differentials up to the component in `B ⊗ M`,
multiplied out. -/
theorem posContract_comp_d :
    posContract i M ∘ₗ ((positiveEH k n i).tensor M).d =
      mulContract i M ∘ₗ changeMap i M - M.d ∘ₗ posContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, posContract, mulContract, changeMap,
    tensor_d_tmul, mapLeft_tmul, map_add, contractLeft_tmul, posSnd_d, sign_posSnd,
    negSnd_crossingChange, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg,
    comp_lact M M M.d M.d_xl_apply]

/-- The component in `R(1) ⊗ M` anticommutes with the dot-sliding homotopies. -/
theorem posContract_comp_xi :
    posContract i M ∘ₗ (posAction i T).ξ j =
      -(T.ξ (Braid.BraidGroup.adjSwap n i j) ∘ₗ posContract i M) := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, posContract, tensor_xi_tmul, map_add,
    contractLeft_tmul, positive_xi_posSnd, sign_posSnd, map_zero, map_neg, LinearMap.zero_apply,
    zero_add,
    xi_lact]

/-- The map `mulContract` commutes with the differentials up to `x_lo - x_hi` times the component in
`R(-1) ⊗ M`. -/
theorem mulContract_comp_d :
    mulContract i M ∘ₗ ((negativeEH k n i).tensor M).d =
      (M.xl (lo n i) - M.xl (hi n i)) ∘ₗ negContract i M + M.d ∘ₗ mulContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, mulContract, negContract, tensor_d_tmul,
    map_add, contractLeft_tmul, negSnd_d, sign_negSnd, Crossing.mulMap_unitMap, map_mul, map_sub,
    Module.End.mul_apply, LinearMap.sub_apply, lact_X, comp_lact M M M.d M.d_xl_apply,
    comp_lact M M (M.xl (lo n i)) fun l v => M.xl_comm_apply (lo n i) l v,
    comp_lact M M (M.xl (hi n i)) fun l v => M.xl_comm_apply (hi n i) l v]

/-- The map `mulContract` commutes with the dot-sliding homotopies. -/
theorem mulContract_comp_xi :
    mulContract i M ∘ₗ (negAction i T).ξ j =
      T.ξ (Braid.BraidGroup.adjSwap n i j) ∘ₗ mulContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, mulContract, tensor_xi_tmul, map_add, contractLeft_tmul,
    negative_xi_negSnd, sign_negSnd, map_zero, LinearMap.zero_apply, zero_add,
    xi_lact]

/-- The inclusion of `M` as `R(1) ⊗ M`, followed by the component there, is the identity. -/
theorem posContract_comp_posInclusion : posContract i M ∘ₗ posInclusion i M = LinearMap.id :=
  LinearMap.ext fun m => by
    change lact M (posSnd k n i (posInr k n i 1)) m = m
    rw [posSnd_posInr, map_one, Module.End.one_apply]

/-- The inclusion of `M` into `B ⊗ M` has no component in `R(1) ⊗ M`. -/
theorem posContract_comp_unitInclusion : posContract i M ∘ₗ unitInclusion i M = 0 :=
  LinearMap.ext fun m => by
    change lact M (posSnd k n i (posInl k n i (unitMap k n i 1))) m = 0
    rw [posSnd_posInl, map_zero, LinearMap.zero_apply]

/-- The inclusion of `M` as `R(-1) ⊗ M`, followed by the component there, is the identity. -/
theorem negContract_comp_negInclusion : negContract i M ∘ₗ negInclusion i M = LinearMap.id :=
  LinearMap.ext fun m => by
    change lact M (negFst k n i (negInl k n i 1)) m = m
    rw [negFst_negInl, map_one, Module.End.one_apply]

/-- The inclusion of `M` as `R(-1) ⊗ M` has no component in `B ⊗ M`. -/
theorem mulContract_comp_negInclusion : mulContract i M ∘ₗ negInclusion i M = 0 :=
  LinearMap.ext fun m => by
    change lact M (mulMap k n i (negSnd k n i (negInl k n i 1))) m = 0
    rw [negSnd_negInl, map_zero, map_zero, LinearMap.zero_apply]

/-- The crossing change vanishes on `R(1) ⊗ M`. -/
theorem changeMap_comp_posInclusion : changeMap i M ∘ₗ posInclusion i M = 0 :=
  LinearMap.ext fun m => (congrArg (fun t => tmul _ M t m) (neg_ext k n i (by simp) (by simp) :
    crossingChange k n i (posInr k n i 1) = 0)).trans (zero_tmul _ _ _)

/-- The map `raiseMap` takes the inclusion of `M` as `R(1) ⊗ M` to that as `R(-1) ⊗ M`. -/
theorem raiseMap_comp_posInclusion : raiseMap i M ∘ₗ posInclusion i M = negInclusion i M :=
  rfl

/-- The map `raiseMap` vanishes on the image of `M` in `B ⊗ M`. -/
theorem raiseMap_comp_unitInclusion : raiseMap i M ∘ₗ unitInclusion i M = 0 :=
  LinearMap.ext fun m => (congrArg (fun t => tmul _ M t m)
    (map_zero (negInl k n i))).trans (zero_tmul _ _ _)

/-- The sign operator of a positive crossing is `-1` on `R(1)`. -/
theorem sign_posInr (f : MvPolynomial (Fin n) k) :
    (positiveEH k n i).sign (posInr k n i f) = -posInr k n i f :=
  pos_ext k n i (by simp [sign_posFst]) (by simp [sign_posSnd])

/-- The sign operator of a positive crossing is `1` on `B`. -/
theorem sign_posInl (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (positiveEH k n i).sign (posInl k n i t) = posInl k n i t :=
  pos_ext k n i (by simp [sign_posFst]) (by simp [sign_posSnd])

/-- The sign operator of a negative crossing is `-1` on `R(-1)`. -/
theorem sign_negInl (f : MvPolynomial (Fin n) k) :
    (negativeEH k n i).sign (negInl k n i f) = -negInl k n i f :=
  neg_ext k n i (by simp [sign_negFst]) (by simp [sign_negSnd])

/-- The inclusion of `M` as `R(1) ⊗ M` anticommutes with the differentials. -/
theorem d_comp_posInclusion :
    ((positiveEH k n i).tensor M).d ∘ₗ posInclusion i M = -(posInclusion i M ∘ₗ M.d) := by
  refine LinearMap.ext fun m => ?_
  change ((positiveEH k n i).tensor M).d (tmul _ M (posInr k n i 1) m) =
      -tmul _ M (posInr k n i 1) (M.d m)
  rw [tensor_d_tmul, sign_posInr, neg_tmul,
    show (positiveEH k n i).d (posInr k n i 1) = 0 from pos_ext k n i (posFst_d k n i _)
      ((posSnd_d k n i _).trans (by simp)), zero_tmul, zero_add]

/-- The inclusion of `M` into `B ⊗ M` commutes with the differentials up to `x_lo - x_hi` times the
inclusion as `R(1) ⊗ M`. -/
theorem d_comp_unitInclusion :
    ((positiveEH k n i).tensor M).d ∘ₗ unitInclusion i M =
      posInclusion i M ∘ₗ (M.xl (lo n i) - M.xl (hi n i)) + unitInclusion i M ∘ₗ M.d := by
  refine LinearMap.ext fun m => ?_
  change ((positiveEH k n i).tensor M).d (tmul _ M (posInl k n i (unitMap k n i 1)) m) =
    tmul _ M (posInr k n i 1) (M.xl (lo n i) m - M.xl (hi n i) m) +
      tmul _ M (posInl k n i (unitMap k n i 1)) (M.d m)
  rw [tensor_d_tmul, sign_posInl, tmul_sub, ← xr_tmul, ← xr_tmul, ← sub_tmul]
  refine congrArg₂ (· + ·) (congrArg (fun t => tmul _ M t m) (pos_ext k n i ?_ ?_)) rfl
  · rw [posFst_d, map_sub, posFst_xr, posFst_xr, posFst_posInr, mul_zero, mul_zero, sub_zero]
  · rw [posSnd_d, posFst_posInl, Crossing.mulMap_unitMap, map_sub, posSnd_xr, posSnd_xr,
      posSnd_posInr, one_mul, mul_one, mul_one]

/-- The inclusion of `M` as `R(-1) ⊗ M` anticommutes with the differentials up to the inclusion into
`B ⊗ M`. -/
theorem d_comp_negInclusion :
    ((negativeEH k n i).tensor M).d ∘ₗ negInclusion i M =
        changeMap i M ∘ₗ unitInclusion i M - negInclusion i M ∘ₗ M.d := by
  refine LinearMap.ext fun m => ?_
  change ((negativeEH k n i).tensor M).d (tmul _ M (negInl k n i 1) m) =
    tmul _ M (crossingChange k n i (posInl k n i (unitMap k n i 1))) m -
      tmul _ M (negInl k n i 1) (M.d m)
  rw [tensor_d_tmul, sign_negInl, neg_tmul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) (congrArg (fun t => tmul _ M t m) (neg_ext k n i ?_ ?_)) rfl
  · rw [negFst_d, negFst_crossingChange]
  · rw [negSnd_d, negSnd_crossingChange, posFst_posInl, negFst_negInl]

/-- The inclusion of `M` as `R(1) ⊗ M` anticommutes with the dot-sliding homotopies up to multiples
of the inclusion into `B ⊗ M`. -/
theorem xi_comp_posInclusion :
    (posAction i T).ξ j ∘ₗ posInclusion i M =
      crossingCoeff i j • unitInclusion i M -
          posInclusion i M ∘ₗ T.ξ (Braid.BraidGroup.adjSwap n i j) := by
  refine LinearMap.ext fun m => ?_
  change (posAction i T).ξ j (tmul _ M (posInr k n i 1) m) =
    crossingCoeff i j • tmul _ M (posInl k n i (unitMap k n i 1)) m -
      tmul _ M (posInr k n i 1) (T.ξ (Braid.BraidGroup.adjSwap n i j) m)
  rw [tensor_xi_tmul, sign_posInr, neg_tmul, ← sub_eq_add_neg, tmul, tmul, tmul,
    ← LinearMap.smul_apply, ← map_zsmul]
  refine congrArg₂ (· - ·) (congrArg (fun t => tmul _ M t m) (pos_ext k n i ?_ ?_)) rfl
  · rw [positive_xi_posFst, posSnd_posInr, map_zsmul, posFst_posInl]
  · rw [positive_xi_posSnd, map_zsmul, posSnd_posInl, zsmul_zero]

/-- The inclusion of `M` into `B ⊗ M` commutes with the dot-sliding homotopies. -/
theorem xi_comp_unitInclusion :
    (posAction i T).ξ j ∘ₗ unitInclusion i M =
      unitInclusion i M ∘ₗ T.ξ (Braid.BraidGroup.adjSwap n i j) := by
  refine LinearMap.ext fun m => ?_
  change (posAction i T).ξ j (tmul _ M (posInl k n i (unitMap k n i 1)) m) =
    tmul _ M (posInl k n i (unitMap k n i 1)) (T.ξ (Braid.BraidGroup.adjSwap n i j) m)
  rw [tensor_xi_tmul, sign_posInl,
    show (TwistedAction.positive k n i).ξ j (posInl k n i (unitMap k n i 1)) = 0 from
      pos_ext k n i ((positive_xi_posFst i j _).trans (by simp)) (positive_xi_posSnd i j _),
    zero_tmul, zero_add]

/-- The inclusion of `M` as `R(-1) ⊗ M` anticommutes with the dot-sliding homotopies. -/
theorem xi_comp_negInclusion :
    (negAction i T).ξ j ∘ₗ negInclusion i M =
        -(negInclusion i M ∘ₗ T.ξ (Braid.BraidGroup.adjSwap n i j)) := by
  refine LinearMap.ext fun m => ?_
  change (negAction i T).ξ j (tmul _ M (negInl k n i 1) m) =
      -tmul _ M (negInl k n i 1) (T.ξ (Braid.BraidGroup.adjSwap n i j) m)
  rw [tensor_xi_tmul, sign_negInl, neg_tmul,
    show (TwistedAction.negative k n i).ξ j (negInl k n i 1) = 0 from
      neg_ext k n i ((negative_xi_negFst i j _).trans (by simp)) (negative_xi_negSnd i j _),
    zero_tmul, zero_add]

/-- The two components of the source: `R(1) ⊗ M` and `B ⊗ M`. -/
theorem posInclusion_add_backMap :
    posInclusion i M ∘ₗ posContract i M + backMap i M ∘ₗ changeMap i M = LinearMap.id := by
  refine tensor_ext _ _ fun m m' => ?_
  change tmul _ M (posInr k n i 1) (lact M (posSnd k n i m) m') +
    tmul _ M (back i (crossingChange k n i m)) m' = tmul _ M m m'
  rw [tmul_lact (positiveEH k n i) M (posInr k n i) (fun l f => pos_ext k n i
    ((mul_zero _).symm) rfl), ← add_tmul]
  exact congrArg (fun t => tmul _ M t m') (pos_ext k n i (by simp [back]) (by simp [back]))

/-- The two components of the target: `R(-1) ⊗ M` and `B ⊗ M`. -/
theorem negInclusion_add_changeMap :
    negInclusion i M ∘ₗ negContract i M + changeMap i M ∘ₗ backMap i M = LinearMap.id := by
  refine tensor_ext _ _ fun m m' => ?_
  change tmul _ M (negInl k n i 1) (lact M (negFst k n i m) m') +
    tmul _ M (crossingChange k n i (back i m)) m' = tmul _ M m m'
  rw [tmul_lact (negativeEH k n i) M (negInl k n i) (fun l f => neg_ext k n i rfl
    ((mul_zero _).symm)), ← add_tmul]
  exact congrArg (fun t => tmul _ M t m') (neg_ext k n i (by simp [back]) (by simp [back]))

/-- The two maps from the complex of the negative crossing through `M` to that of the positive
crossing are homotopic by `backMap`. -/
theorem unitInclusion_sub_posInclusion :
    unitInclusion i M ∘ₗ negContract i M - posInclusion i M ∘ₗ mulContract i M =
      backMap i M ∘ₗ ((negativeEH k n i).tensor M).d -
          ((positiveEH k n i).tensor M).d ∘ₗ backMap i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, negContract, mulContract, backMap,
    contractLeft_tmul, mapLeft_tmul, tensor_d_tmul, map_add, (isBimodHom_back i).sign_apply_zero,
    add_sub_add_right_eq_sub]
  change tmul _ M ((posInl k n i ∘ₗ unitMap k n i) 1) _ - tmul _ M (posInr k n i 1) _ = _
  rw [tmul_lact (positiveEH k n i) M (posInl k n i ∘ₗ unitMap k n i) (fun l f => pos_ext k n i
      (by simp [posFst_xr, unitMap_X_mul']) (by simp [posSnd_xr])),
    tmul_lact (positiveEH k n i) M (posInr k n i) (fun l f => pos_ext k n i
      ((mul_zero _).symm) rfl), ← sub_tmul, ← sub_tmul]
  refine congrArg (fun t => tmul _ M t m') (pos_ext k n i ?_ ?_)
  · simp [back, posFst_d, negSnd_d]
  · simp [back, posSnd_d]

/-- The inclusion of `M` into `B ⊗ M`, followed by the component there, multiplied out, is
`x_lo - x_hi`. -/
theorem mulContract_comp_changeMap_comp_unitInclusion :
    mulContract i M ∘ₗ changeMap i M ∘ₗ unitInclusion i M = M.xl (lo n i) - M.xl (hi n i) :=
  LinearMap.ext fun m => by
    change lact M (mulMap k n i (negSnd k n i (crossingChange k n i
      (posInl k n i (unitMap k n i 1))))) m = _
    rw [negSnd_crossingChange, posFst_posInl, Crossing.mulMap_unitMap, one_mul, map_sub,
      LinearMap.sub_apply, lact_X, lact_X, LinearMap.sub_apply]

section Higher

/-- The operator `u 2` of a positive crossing in front of `M` on a pure tensor. -/
theorem u_two_positive_tmul (m : (positiveEH k n i).carrier) (m' : M.carrier) :
    (posAction i T).u 2 (tmul _ M m m') =
      tmul _ M m (T.u 2 m') +
        tmul _ M (posInl k n i (unitMap k n i (posSnd k n i m)))
          (T.ξ (lo n i) m' - T.ξ (hi n i) m') := by
  rw [tensor_u_two_tmul, show (TwistedAction.positive k n i).u 2 m = 0 from rfl, zero_tmul,
    zero_add]
  congr 1
  rw [Finset.sum_eq_add (lo n i) (hi n i) (Crossing.lo_ne_hi n i) (fun c _ hc => ?_) (by simp)
    (by simp)]
  · have h1 : (TwistedAction.positive k n i).ξ (lo n i) ((positiveEH k n i).sign m) =
        -posInl k n i (unitMap k n i (posSnd k n i m)) := by
      refine pos_ext k n i ?_ ?_
      · simp [positive_xi_posFst, sign_posSnd, crossingCoeff]
      · simp [positive_xi_posSnd]
    have h2 : (TwistedAction.positive k n i).ξ (hi n i) ((positiveEH k n i).sign m) =
        posInl k n i (unitMap k n i (posSnd k n i m)) := by
      refine pos_ext k n i ?_ ?_
      · simp [positive_xi_posFst, sign_posSnd, crossingCoeff, (Crossing.lo_ne_hi n i).symm]
      · simp [positive_xi_posSnd]
    rw [h1, h2, show Braid.BraidGroup.adjSwap n i = Equiv.swap (lo n i) (hi n i) from rfl,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      neg_tmul, tmul_sub]
    abel
  · rw [show (TwistedAction.positive k n i).ξ c ((positiveEH k n i).sign m) = 0 from
      pos_ext k n i (by simp [positive_xi_posFst, crossingCoeff, hc.1, hc.2])
        (positive_xi_posSnd i c _), zero_tmul]

/-- The operator `u 2` of a negative crossing in front of `M` on a pure tensor. -/
theorem u_two_negative_tmul (m : (negativeEH k n i).carrier) (m' : M.carrier) :
    (negAction i T).u 2 (tmul _ M m m') =
      tmul _ M m (T.u 2 m') +
        tmul _ M (negInl k n i (mulMap k n i (negSnd k n i m)))
          (T.ξ (hi n i) m' - T.ξ (lo n i) m') := by
  rw [tensor_u_two_tmul, show (TwistedAction.negative k n i).u 2 m = 0 from rfl, zero_tmul,
    zero_add]
  congr 1
  rw [Finset.sum_eq_add (lo n i) (hi n i) (Crossing.lo_ne_hi n i) (fun c _ hc => ?_) (by simp)
    (by simp)]
  · have h1 : (TwistedAction.negative k n i).ξ (lo n i) ((negativeEH k n i).sign m) =
        negInl k n i (mulMap k n i (negSnd k n i m)) := by
      refine neg_ext k n i ?_ ?_
      · simp [negative_xi_negFst, sign_negSnd, crossingCoeff]
      · simp [negative_xi_negSnd]
    have h2 : (TwistedAction.negative k n i).ξ (hi n i) ((negativeEH k n i).sign m) =
        -negInl k n i (mulMap k n i (negSnd k n i m)) := by
      refine neg_ext k n i ?_ ?_
      · simp [negative_xi_negFst, sign_negSnd, crossingCoeff, (Crossing.lo_ne_hi n i).symm]
      · simp [negative_xi_negSnd]
    rw [h1, h2, show Braid.BraidGroup.adjSwap n i = Equiv.swap (lo n i) (hi n i) from rfl,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      neg_tmul, tmul_sub, ← sub_eq_add_neg]
  · rw [show (TwistedAction.negative k n i).ξ c ((negativeEH k n i).sign m) = 0 from
      neg_ext k n i (by simp [negative_xi_negFst, crossingCoeff, hc.1, hc.2])
        (negative_xi_negSnd i c _), zero_tmul]

/-- The component in `R(1) ⊗ M` commutes with `u 2`. -/
theorem posContract_comp_u : posContract i M ∘ₗ (posAction i T).u 2 = T.u 2 ∘ₗ posContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, u_two_positive_tmul, map_add, posContract, contractLeft_tmul,
    posSnd_posInl, map_zero, LinearMap.zero_apply, add_zero,
    u_lact]

/-- The component in `R(-1) ⊗ M` commutes with `u 2` up to the difference of two dot-sliding
homotopies after `mulContract`. -/
theorem negContract_comp_u : negContract i M ∘ₗ (negAction i T).u 2 =
    T.u 2 ∘ₗ negContract i M + (T.ξ (hi n i) - T.ξ (lo n i)) ∘ₗ mulContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, u_two_negative_tmul,
    map_add, map_sub, negContract, mulContract, contractLeft_tmul, negFst_negInl,
    u_lact,
    xi_lact]

/-- The map `mulContract` commutes with `u 2`. -/
theorem mulContract_comp_u : mulContract i M ∘ₗ (negAction i T).u 2 = T.u 2 ∘ₗ mulContract i M := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, u_two_negative_tmul, map_add, mulContract, contractLeft_tmul,
    negSnd_negInl, map_zero, LinearMap.zero_apply, add_zero,
    u_lact]

/-- The map `backMap` commutes with `u 2`. -/
theorem backMap_comp_u :
    (posAction i T).u 2 ∘ₗ backMap i M = backMap i M ∘ₗ (negAction i T).u 2 := by
  refine tensor_ext _ _ fun m m' => ?_
  simp only [LinearMap.comp_apply, u_two_positive_tmul, u_two_negative_tmul, map_add, backMap,
    mapLeft_tmul, back, posSnd_posInl, negSnd_negInl, map_zero, zero_tmul]

/-- The inclusion of `M` as `R(1) ⊗ M` commutes with `u 2` up to the difference of two dot-sliding
homotopies, followed by the inclusion into `B ⊗ M`. -/
theorem u_comp_posInclusion : (posAction i T).u 2 ∘ₗ posInclusion i M =
    posInclusion i M ∘ₗ T.u 2 + unitInclusion i M ∘ₗ (T.ξ (lo n i) - T.ξ (hi n i)) :=
  LinearMap.ext fun m => (u_two_positive_tmul i M T (posInr k n i 1) m).trans rfl

/-- The inclusion of `M` as `R(-1) ⊗ M` commutes with `u 2`. -/
theorem u_comp_negInclusion : (negAction i T).u 2 ∘ₗ negInclusion i M = negInclusion i M ∘ₗ T.u 2 :=
  LinearMap.ext fun m => (u_two_negative_tmul i M T _ m).trans (by simp; rfl)

end Higher

end Relations

end CrossingMaps

end Soergel
