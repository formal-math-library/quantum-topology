import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists

/-!
# Bilinear maps of complexes from products of their terms

Products of the terms of two complexes of modules on a scheme with values in the terms of a third
one are a bilinear map of complexes if they obey the Leibniz rule.  It is universal if the terms of
the third complex are the direct sums of the tensor products of the terms.

## Main definitions and results

* `SatakeTheory.sectionProduct`: the product of sections of a map out of a tensor product.
* `SatakeTheory.TermProducts`: products of terms that obey the Leibniz rule.
* `SatakeTheory.TermProducts.multilinear`, `SatakeTheory.TermProducts.isUniversal_multilinear`: the
  bilinear map of complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap DegreeMultilinearMap)
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace SatakeTheory

variable {X : Scheme.{u}}

section Sections

variable {M N P : X.Modules}

/-- The product of sections of a map out of a tensor product of modules. -/
def sectionProduct (f : tensorObj M N ⟶ P) (U : X.Opens) : Γ(M, U) →+ Γ(N, U) →+ Γ(P, U) :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun n => f.app U (tensorProductSection M N U (m ⊗ₜ n)))
      fun n n' => by rw [TensorProduct.tmul_add, map_add, map_add])
    fun m m' => AddMonoidHom.ext fun n => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [TensorProduct.add_tmul, map_add, map_add]

variable (f : tensorObj M N ⟶ P) {U : X.Opens}

/-- Products of sections commute with restriction. -/
theorem res_sectionProduct {V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) (n : Γ(N, U)) :
    P.res h (sectionProduct f U m n) = sectionProduct f V (M.res h m) (N.res h n) :=
  (res_app f h _).trans (congrArg (f.app V) (res_tensorProductSection_tmul M N h m n))

/-- Functions move out of the first factor. -/
theorem sectionProduct_smul_left (a : Γ(X, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    sectionProduct f U (a • m) n = a • sectionProduct f U m n :=
  (congrArg (f.app U) (tensorProductSection_smul M N U a (m ⊗ₜ n))).trans (Hom.app_smul f a _)

/-- Functions move out of the second factor. -/
theorem sectionProduct_smul_right (a : Γ(X, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    sectionProduct f U m (a • n) = a • sectionProduct f U m n :=
  (congrArg (fun t => f.app U (tensorProductSection M N U t)) (TensorProduct.tmul_smul a m n)).trans
    (sectionProduct_smul_left f a m n)

/-- The product of the images of two sections. -/
theorem sectionProduct_tensorMap {M' N' : X.Modules} (a : M' ⟶ M) (b : N' ⟶ N) (m : Γ(M', U))
    (n : Γ(N', U)) : sectionProduct (tensorMap a b ≫ f) U m n =
      sectionProduct f U (a.app U m) (b.app U n) :=
  congrArg (f.app U) (tensorMap_tensorProductSection a b U m n)

end Sections

/-- Products of the terms of two complexes of modules, with values in a third complex, that obey the
Leibniz rule. -/
structure TermProducts (K : Fin 2 → CochainComplex X.Modules ℤ) (L : CochainComplex X.Modules ℤ)
    where
  /-- The product of two terms. -/
  hom (p q n : ℤ) (h : p + q = n) : tensorObj ((K 0).X p) ((K 1).X q) ⟶ L.X n
  /-- The Leibniz rule. -/
  hom_d (p q : ℤ) : hom p q (p + q) rfl ≫ L.d (p + q) (p + q + 1) =
    tensorMap ((K 0).d p (p + 1)) (𝟙 _) ≫ hom (p + 1) q (p + q + 1) (by omega) +
      p.negOnePow • (tensorMap (𝟙 _) ((K 1).d q (q + 1)) ≫ hom p (q + 1) (p + q + 1) (by omega))

namespace TermProducts

variable {K : Fin 2 → CochainComplex X.Modules ℤ} {L : CochainComplex X.Modules ℤ}
  (μ : TermProducts K L)

/-- The product of sections of two terms, in a given degree. -/
def value (p q n : ℤ) (U : X.Opens) : Γ((K 0).X p, U) →+ Γ((K 1).X q, U) →+ Γ(L.X n, U) :=
  if h : p + q = n then sectionProduct (μ.hom p q n h) U else 0

variable {p q n : ℤ} {U : X.Opens}

/-- The value in the right degree. -/
theorem value_of_eq (h : p + q = n) (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    μ.value p q n U m m' = sectionProduct (μ.hom p q n h) U m m' := by
  rw [value, dif_pos h]

/-- The values in other degrees. -/
theorem value_of_ne (h : p + q ≠ n) (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    μ.value p q n U m m' = 0 := by
  rw [value, dif_neg h]
  rfl

/-- Functions move out of the first factor. -/
theorem value_smul_left (a : Γ(X, U)) (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    μ.value p q n U (a • m) m' = a • μ.value p q n U m m' := by
  by_cases h : p + q = n
  · rw [μ.value_of_eq h, μ.value_of_eq h, sectionProduct_smul_left]
  · rw [μ.value_of_ne h, μ.value_of_ne h, smul_zero]

/-- Functions move out of the second factor. -/
theorem value_smul_right (a : Γ(X, U)) (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    μ.value p q n U m (a • m') = a • μ.value p q n U m m' := by
  by_cases h : p + q = n
  · rw [μ.value_of_eq h, μ.value_of_eq h, sectionProduct_smul_right]
  · rw [μ.value_of_ne h, μ.value_of_ne h, smul_zero]

/-- Values commute with restriction. -/
theorem res_value {V : X.Opens} (h : V ≤ U) (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    (L.X n).res h (μ.value p q n U m m') =
      μ.value p q n V (((K 0).X p).res h m) (((K 1).X q).res h m') := by
  by_cases hn : p + q = n
  · rw [μ.value_of_eq hn, μ.value_of_eq hn, res_sectionProduct]
  · rw [μ.value_of_ne hn, μ.value_of_ne hn]
    exact map_zero _

/-- The differential of a value. -/
theorem d_value (m : Γ((K 0).X p, U)) (m' : Γ((K 1).X q, U)) :
    (L.d n (n + 1)).app U (μ.value p q n U m m') =
      μ.value (p + 1) q (n + 1) U (((K 0).d p (p + 1)).app U m) m' +
        p.negOnePow • μ.value p (q + 1) (n + 1) U m (((K 1).d q (q + 1)).app U m') := by
  by_cases h : p + q = n
  · subst h
    rw [μ.value_of_eq rfl, μ.value_of_eq (by omega), μ.value_of_eq (by omega)]
    let E : (tensorObj ((K 0).X p) ((K 1).X q) ⟶ L.X (p + q + 1)) →+ Γ(L.X (p + q + 1), U) :=
      AddMonoidHom.mk' (fun f => sectionProduct f U m m') fun _ _ => rfl
    refine (congrArg E (μ.hom_d p q)).trans ((map_add E _ _).trans (congrArg₂ (· + ·)
      (sectionProduct_tensorMap _ _ (𝟙 _) m m') ?_))
    exact (map_zsmul E _ _).trans (congrArg (_ • ·) (sectionProduct_tensorMap _ (𝟙 _) _ m m'))
  · rw [μ.value_of_ne h, μ.value_of_ne (by omega), μ.value_of_ne (by omega), map_zero, smul_zero,
      add_zero]

/-- The bilinear map of complexes. -/
def multilinear : ComplexMultilinearMap (𝟙 X) K L where
  app U x n := μ.value (x 0).1 (x 1).1 n U (x 0).2 (x 1).2
  app_eq_zero U x n h := μ.value_of_ne ((Fin.sum_univ_two _).symm.trans_ne h) _ _
  map_add U x a m v w n := by
    fin_cases a
    · exact DFunLike.congr_fun (map_add (μ.value m (x 1).1 n U) v w) (x 1).2
    · exact map_add (μ.value (x 0).1 m n U (x 0).2) v w
  map_smul U x a m r v n := by
    have hr : (𝟙 X : X ⟶ X).app U r = r := ConcreteCategory.congr_hom (Scheme.Hom.id_app U) r
    rw [hr]
    fin_cases a
    · exact μ.value_smul_left r v (x 1).2
    · exact μ.value_smul_right r (x 0).2 v
  naturality {U V} i x n := μ.res_value i.le (x 0).2 (x 1).2
  leibniz U x n := by
    refine (μ.d_value (x 0).2 (x 1).2).trans ?_
    rw [Fin.sum_univ_two, show Finset.univ.filter (· < (0 : Fin 2)) = ∅ from by decide,
      show Finset.univ.filter (· < (1 : Fin 2)) = {0} from by decide, Finset.sum_empty,
      Finset.sum_singleton, Int.negOnePow_zero]
    exact congrArg (· + _) (one_smul ℤˣ _).symm

/-- Maps of complexes that commute with the products of terms commute with the bilinear maps. -/
theorem multilinear_naturality {K' : Fin 2 → CochainComplex X.Modules ℤ}
    {L' : CochainComplex X.Modules ℤ} (ν : TermProducts K' L') (φ : ∀ a, K a ⟶ K' a) (ψ : L ⟶ L')
    (e : ∀ p q n h, μ.hom p q n h ≫ ψ.f n =
      tensorMap ((φ 0).f p) (𝟙 _) ≫ tensorMap (𝟙 _) ((φ 1).f q) ≫ ν.hom p q n h) {U : X.Opens}
    (x : ∀ a, GradedSection (K a) U) (n : ℤ) : (ψ.f n).app U (μ.multilinear.app U x n) =
      ν.multilinear.app U (fun a => (x a).mapHom (φ a)) n := by
  by_cases h : (x 0).1 + (x 1).1 = n
  · refine (congrArg ((ψ.f n).app U) (μ.value_of_eq h _ _)).trans (Eq.trans ?_
      (ν.value_of_eq h _ _).symm)
    exact congr(sectionProduct $(e _ _ n h) U (x 0).2 (x 1).2).trans
      ((sectionProduct_tensorMap _ _ (𝟙 _) _ _).trans (sectionProduct_tensorMap _ (𝟙 _) _ _ _))
  · exact (congrArg ((ψ.f n).app U) (μ.value_of_ne h _ _)).trans
      ((map_zero _).trans (ν.value_of_ne h _ _).symm)

/-- The bilinear map is universal if the terms of the third complex are the direct sums of the
tensor products of the terms. -/
theorem isUniversal_multilinear
    (hμ : ∀ (n : ℤ) (G : X.Modules) (f : ∀ p q, p + q = n →
      (tensorObj ((K 0).X p) ((K 1).X q) ⟶ G)), ∃! H : L.X n ⟶ G,
        ∀ p q h, μ.hom p q n h ≫ H = f p q h) : μ.multilinear.IsUniversal := by
  intro n G φ
  obtain ⟨H₀, hH₀, -⟩ := ComplexMultilinearMap.isUniversal_toTensor K n G φ
  let f p q (h : p + q = n) : tensorObj ((K 0).X p) ((K 1).X q) ⟶ G :=
    ComplexMultilinearMap.tensorInclusion (K 0) (K 1) p q n h ≫ H₀
  have hf {U : X.Opens} (x : ∀ a, GradedSection (K a) U) (h : (x 0).1 + (x 1).1 = n) :
      sectionProduct (f _ _ h) U (x 0).2 (x 1).2 = φ.app U x :=
    (congrArg (H₀.app U) (ComplexMultilinearMap.tensorValue_eq (x 0).1 (x 1).1 (x 0).2 (x 1).2 n
      h).symm).trans (hH₀ U x)
  obtain ⟨H, hH, huniq⟩ := hμ n G f
  refine ⟨H, fun U x => ?_, fun H' hH' => huniq H' fun p q h => tensor_hom_ext fun U m m' => ?_⟩
  · by_cases h : (x 0).1 + (x 1).1 = n
    · exact (congrArg (H.app U) (μ.value_of_eq h _ _)).trans
        (congr(sectionProduct $(hH _ _ h) U (x 0).2 (x 1).2).trans (hf x h))
    · exact (congrArg (H.app U) (μ.value_of_ne h _ _)).trans ((map_zero _).trans
        (φ.app_eq_zero U x ((Fin.sum_univ_two _).trans_ne h)).symm)
  · let x : ∀ a, GradedSection (K a) U := Fin.cons (α := fun a => GradedSection (K a) U) ⟨p, m⟩
      (Fin.cons (α := fun a : Fin 1 => GradedSection (K a.succ) U) ⟨q, m'⟩ fun a => a.elim0)
    exact ((congrArg (H'.app U) (μ.value_of_eq h m m').symm).trans (hH' U x)).trans (hf x h).symm

end TermProducts

end SatakeTheory

end
