import Canon.Lemmas.Soergel.RouquierModel

/-!
# The model of a Rouquier complex

Some proofs compute with a model `Soergel.rouquierModel k n w` of the Rouquier complex of a braid
word `w`, in which tensoring with the complex of a letter is written out on pairs and triples of
elements.  It is isomorphic to the official complex `Soergel.rouquierEH k n w`.

## Main results

* `Published3.Links.RouquierModel.exists_equiv_rouquierModel`: the isomorphism of complexes of
  graded bimodules.
-/

noncomputable section

open TensorProduct
open Soergel BimoduleComplex

namespace Published3.Links.RouquierModel

variable {k : Type} [CommRing k] {n : ℕ} {M N P X Y : BimoduleComplex k n}

/-- The complexes `M` and `N` of graded bimodules are isomorphic: a linear equivalence is a map of
bimodules, preserves both degrees and commutes with the differentials. -/
def Isomorphic (M N : BimoduleComplex k n) : Prop :=
  ∃ e : M.carrier ≃ₗ[k] N.carrier, IsBimodHom M N 0 0 e.toLinearMap ∧ ∀ m, e (M.d m) = N.d (e m)

/-- Isomorphism of complexes is transitive. -/
theorem Isomorphic.trans (h : Isomorphic M N) (h' : Isomorphic N P) : Isomorphic M P := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨e', he', hd'⟩ := h'
  exact ⟨e.trans e', (he'.comp he).congr_deg (by simp) (by simp), fun m => by simp [hd, hd']⟩

/-- Tensoring with a complex respects isomorphisms. -/
theorem Isomorphic.tensor (P : BimoduleComplex k n) (h : Isomorphic X Y) :
    Isomorphic (P.tensor X) (P.tensor Y) := by
  obtain ⟨e, he, hd⟩ := h
  have he' := IsBimodHom.symm e he
  refine ⟨LinearEquiv.ofLinearMap
    (tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl)
    (tensorMap LinearMap.id e.symm.toLinearMap (fun _ _ => rfl) he'.xl)
    (tensor_ext P Y fun p y => by simp) (tensor_ext P X fun p x => by simp),
    ((IsBimodHom.id P).tensorMap he).congr_deg (by simp) (by simp), fun t => ?_⟩
  change tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl _ =
    (P.tensor Y).d (tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl t)
  induction t using tensor_induction with
  | tmul p x => simp [tensor_d_tmul, hd]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A cone tensored with a complex `X` is isomorphic to a twisted direct sum as soon as its two
terms tensored with `X` are isomorphic to those of the sum, compatibly with the connecting maps. -/
theorem isomorphic_cone_tensor {A B A' B' : BimoduleComplex k n}
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (φ : TwistMap A' B') (eA : (A.tensor X).carrier ≃ₗ[k] A'.carrier)
    (eB : (B.tensor X).carrier ≃ₗ[k] B'.carrier)
    (hA : IsBimodHom (A.tensor X) A' 0 0 eA.toLinearMap)
    (hB : IsBimodHom (B.tensor X) B' 0 0 eB.toLinearMap)
    (hAd : ∀ m, eA ((A.tensor X).d m) = A'.d (eA m))
    (hBd : ∀ m, eB ((B.tensor X).d m) = B'.d (eB m))
    (hφ : ∀ a x, φ.toFun (eA (tmul A X a x)) = eB (tmul B X (f a) x)) :
    Isomorphic ((cone A B f hf hd).tensor X) (twist A' B' φ) := by
  have key : φ.toFun ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ tensorRightMap A B X f hf :=
    tensor_ext A X fun a x => by simp [hφ]
  exact Isomorphic.trans
    ⟨_, coneTensorEquiv_isBimodHom A B X f hf hd, coneTensorEquiv_d A B X f hf hd⟩
    ⟨_, coneTwistEquiv_isBimodHom _ _ _ φ eA eB hA hB, coneTwistEquiv_d _ _ _ φ eA eB hAd hBd
      fun m => LinearMap.congr_fun key m⟩

/-- Tensoring the complex `B_i → R(1)` of a positive crossing with `X`. -/
theorem isomorphic_positiveEH_tensor (i : Fin (n - 1)) (X : BimoduleComplex k n) :
    Isomorphic ((positiveEH k n i).tensor X) (Fp (lo n i) (hi n i) X) := by
  refine isomorphic_cone_tensor _ _ _ (fpMap (lo n i) (hi n i) X)
    (soergelTensorEquiv i X).symm (shiftRegularTensorEquiv X (-1) 1)
    (IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i X))
    (shiftRegularTensorEquiv_isBimodHom X (-1) 1) (fun m => ?_) (shiftRegularTensorEquiv_d X (-1) 1)
    fun t x => ?_
  · rw [LinearEquiv.symm_apply_eq, soergelTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
    refine Eq.trans ?_ (congrArg (shiftRegularTensorEquiv X (-1) 1)
      (show tmul ((regular k n).shift (-1) 1) X
        ((unshift (regular k n) (-1) 1).symm (ofPoly (mulMap k n i t))) x = _ from rfl))
    rw [soergelTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul, mulMap_eq_kappa]
    simp only [fpMap, map_add, LinearMap.comp_apply, LinearMap.add_apply, Bfun.fst_inl,
      Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr, map_zero, add_zero, zero_add, lact_X_mul]
    rfl

/-- Tensoring the complex `R(-1) → B_i` of a negative crossing with `X`. -/
theorem isomorphic_negativeEH_tensor (i : Fin (n - 1)) (X : BimoduleComplex k n) :
    Isomorphic ((negativeEH k n i).tensor X) (Fm (lo n i) (hi n i) X) := by
  refine isomorphic_cone_tensor _ _ _ (fmMap (lo n i) (hi n i) X)
    (shiftRegularTensorEquiv X 1 (-1)) (soergelTensorEquiv i X).symm
    (shiftRegularTensorEquiv_isBimodHom X 1 (-1))
    (IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i X)) (shiftRegularTensorEquiv_d X 1 (-1))
    (fun m => ?_) fun r x => ?_
  · rw [LinearEquiv.symm_apply_eq, soergelTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · obtain ⟨r, rfl⟩ := (unshift (regular k n) 1 (-1)).symm.surjective r
    obtain ⟨r, rfl⟩ := (ofPoly (k := k) (n := n)).surjective r
    refine Eq.trans ?_ (congrArg (soergelTensorEquiv i X).symm
      (show tmul (soergel k n i) X (ofTensor i (unitMap k n i r)) x = _ from rfl))
    rw [soergelTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul, kappaZero_unitMap,
      kappaOne_unitMap, map_neg, LinearMap.neg_apply, lact_X_mul, map_neg]
    rfl

/-- **The model of a Rouquier complex** is isomorphic to the official Rouquier complex of the same
braid word: a linear equivalence is a map of bimodules, preserves both degrees and commutes with the
differentials. -/
theorem exists_equiv_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    ∃ e : (rouquierEH k n w).carrier ≃ₗ[k] (rouquierModel k n w).carrier,
      IsBimodHom (rouquierEH k n w) (rouquierModel k n w) 0 0 e.toLinearMap ∧
        ∀ m, e ((rouquierEH k n w).d m) = (rouquierModel k n w).d (e m) := by
  change Isomorphic _ _
  induction w with
  | nil => exact ⟨LinearEquiv.refl _ _, IsBimodHom.id _, fun _ => rfl⟩
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact (ih.tensor _).trans (isomorphic_negativeEH_tensor i _)
    · exact (ih.tensor _).trans (isomorphic_positiveEH_tensor i _)

end Published3.Links.RouquierModel
