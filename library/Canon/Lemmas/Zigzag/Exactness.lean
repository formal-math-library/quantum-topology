import Canon.Lemmas.Zigzag.Splittings

/-!
# Exactness and vanishing of the tensor functors of the zigzag algebra

The functor `Q_i` has the maps of `P_i ⊗ₖ e_i -`, so it is exact, and for distant vertices the
composite of the two functors `P ⊗ₖ e -` vanishes.

* `ZigzagAlgebra.isZero_projectiveTensor_comp`: the composite for distant vertices is zero.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ} {i j : Fin m}

/-- For distant vertices the composite of the two tensor functors vanishes. -/
theorem isZero_projectiveTensor_comp (hji : j ≠ i)
    (h : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) (M : ModuleCat k m) :
    IsZero ((projectiveTensor (k := k) j).obj ((projectiveTensor i).obj M)) :=
  (IsZero.iff_id_eq_zero _).2 <| projectiveTensor_hom_ext j fun p hp v => by
    change tmulP p hp v = 0
    rw [idemPart_projectiveTensorObj_eq_zero hji h v]
    exact tmulP_zero p hp

/-- `Q_i` carries short exact sequences to short exact sequences. -/
theorem shortExact_coevalTensor (S : ShortComplex (ModuleCat k m)) (hS : S.ShortExact) :
    (S.map (coevalTensor i)).ShortExact := by
  have h := shortExact_projectiveTensor S i hS
  have hf : Function.Injective (projectiveTensorMap i S.f.hom) :=
    injective_of_shortExact (S.map (projectiveTensor i)) h
  have hg : Function.Surjective (projectiveTensorMap i S.g.hom) :=
    surjective_of_shortExact (S.map (projectiveTensor i)) h
  have he : ∀ x, projectiveTensorMap i S.g.hom x = 0 → ∃ y, projectiveTensorMap i S.f.hom y = x :=
    exists_of_shortExact (S.map (projectiveTensor i)) h
  exact shortExact_of_functions (S.map (coevalTensor i)) hf hg he

instance (i : Fin m) : (coevalTensor (k := k) i).PreservesHomology :=
  ((Functor.exact_tfae (coevalTensor (k := k) i)).out 0 2).1 shortExact_coevalTensor

end ZigzagAlgebra
