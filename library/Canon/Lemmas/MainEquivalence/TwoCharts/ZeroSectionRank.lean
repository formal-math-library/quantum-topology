import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The number of variables of contracting charts

If the zero sections of two contracting charts have the same points on a smooth cover of both, which
are not none, then the charts have the same number of variables: the derivatives of the variables of
one chart are independent along the zero section.

## Main results

* `SatakeTheory.MainEquivalence.isRadical_map_of_smooth`: radical ideals and smooth algebras.
* `SatakeTheory.MainEquivalence.card_le_of_variables`: variables of two polynomial rings.
* `DerivedGeometry.ClassicalPrestack.ContractingChart.n_le_of_radical_eq`: contracting charts.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Radical ideals generate radical ideals of smooth algebras. -/
theorem isRadical_map_of_smooth {A W : Type u} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {J : Ideal A} (hJ : J.IsRadical) :
    (J.map (algebraMap A W)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hJ ⊢
  have := isReduced_of_smooth (A ⧸ J) ((A ⧸ J) ⊗[A] W)
  exact isReduced_of_injective (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J)
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J).injective

/-- The variables of a polynomial ring over a reduced ring generate a radical ideal. -/
theorem isRadical_span_X {σ B : Type*} [CommRing B] [IsReduced B] :
    (Ideal.span (Set.range (X : σ → MvPolynomial σ B))).IsRadical := by
  have h : Ideal.span (Set.range (X : σ → MvPolynomial σ B)) = RingHom.ker constantCoeff := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun p hp => ?_
    · rintro _ ⟨i, rfl⟩
      exact constantCoeff_X B i
    · rw [← Set.image_univ, mem_ideal_span_X_image]
      intro m hm
      obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (show m ≠ 0 by
        rintro rfl
        exact mem_support_iff.1 hm hp)
      exact ⟨i, trivial, hi⟩
  exact h ▸ (RingHom.ker_isRadical_iff_reduced_of_surjective
    fun b => ⟨C b, constantCoeff_C _ b⟩).2 ‹_›

/-- **The variables of two polynomial rings** in an algebra that is smooth over both: if those of
the second one have common zeros, and those of the first one vanish there, these are not more. -/
theorem card_le_of_variables {k B B' W : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [CommRing B'] [IsReduced B'] [CommRing W] [Algebra k W] {n n' : ℕ}
    {f : MvPolynomial (Fin n) B →ₐ[k] W} {f' : MvPolynomial (Fin n') B' →+* W}
    (hf : f.toRingHom.Smooth) (hf' : f'.Smooth)
    (h : ∀ i, f (X i) ∈ (Ideal.span (Set.range fun i => f' (X i))).radical)
    (hne : Ideal.span (Set.range fun i => f' (X i)) ≠ ⊤) : n ≤ n' := by
  let _ := f.toRingHom.toAlgebra
  let _ := f'.toAlgebra
  have : Algebra.Smooth (MvPolynomial (Fin n) B) W := hf
  have : Algebra.Smooth (MvPolynomial (Fin n') B') W := hf'
  have : IsScalarTower k (MvPolynomial (Fin n) B) W :=
    .of_algebraMap_eq fun r => (f.commutes r).symm
  set I := Ideal.span (Set.range fun i => f' (X i))
  have hI : I.IsRadical := by
    have h := isRadical_map_of_smooth (W := W) (isRadical_span_X (σ := Fin n') (B := B'))
    rwa [Ideal.map_span, ← Set.range_comp] at h
  choose C hC using fun i => Ideal.mem_span_range_iff_exists_fun.1 (hI.radical ▸ h i)
  choose D hD using fun l : Fin n => exists_derivation_algebraMap (k := k) (B := W)
    ((pderiv (R := B) l).restrictScalars k)
  have : Nontrivial (W ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  let M : Matrix (Fin n) (Fin n') (W ⧸ I) := fun i j => Ideal.Quotient.mk I (C i j)
  let N : Matrix (Fin n') (Fin n) (W ⧸ I) := fun j l => Ideal.Quotient.mk I (D l (f' (X j)))
  have hMN : M * N = 1 := by
    ext i l
    have h := congrArg (fun x => Ideal.Quotient.mk I (D l x)) (hC i)
    have hX (j) : Ideal.Quotient.mk I (f' (X j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, zero_mul,
      add_zero] at h
    refine (Matrix.mul_apply ..).trans (h.trans ((congrArg _ (hD l (X i))).trans ?_))
    simp [Matrix.one_apply, pderiv_X, Pi.single_apply]
  simpa using card_le_of_surjective (W ⧸ I) M.mulVecLin fun v => ⟨N.mulVec v, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]⟩

end SatakeTheory.MainEquivalence

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth

/-- **Two contracting charts** whose zero sections agree somewhere: the first one does not have more
variables. -/
theorem ContractingChart.n_le_of_radical_eq {k : Type u} [Field k] [CharZero k]
    {X : ClassicalPrestack k} {c c' : X.ContractingChart} {w : X.obj} {m : c.point ⟶ w}
    {n : c'.point ⟶ w} (hm : (X.p.map m).hom.toRingHom.Smooth)
    (hn : (X.p.map n).hom.toRingHom.Smooth)
    (h : (c.zeroIdeal.map (X.p.map m).hom).radical = (c'.zeroIdeal.map (X.p.map n).hom).radical)
    (hne : c.zeroIdeal.map (X.p.map m).hom ≠ ⊤) : c.n ≤ c'.n := by
  have : IsReduced c'.base := Algebra.Smooth.isReduced_of_field k
  let f (c : X.ContractingChart) (m : c.point ⟶ w) :=
    (X.p.map m).hom.comp c.coordinates.symm.toAlgHom
  have hf (c : X.ContractingChart) (m : c.point ⟶ w) : c.zeroIdeal.map (X.p.map m).hom =
      Ideal.span (Set.range fun i => f c m (MvPolynomial.X i)) := by
    refine (Ideal.map_span _ _).trans (congrArg _ ?_)
    rw [← Set.range_comp]
    rfl
  have hs {c : X.ContractingChart} {m : c.point ⟶ w} (hm : (X.p.map m).hom.toRingHom.Smooth) :
      (f c m).toRingHom.Smooth := (RingHom.Smooth.of_bijective c.coordinates.symm.bijective).comp hm
  refine SatakeTheory.MainEquivalence.card_le_of_variables (hs hm) (hs hn) (fun i => ?_) fun h' =>
    hne (Ideal.radical_eq_top.1 (h.trans (Ideal.radical_eq_top.2 ((hf c' n).trans h'))))
  refine (hf c' n ▸ h ▸ Ideal.le_radical) ?_
  rw [hf]
  exact Ideal.subset_span ⟨i, rfl⟩

end DerivedGeometry.ClassicalPrestack

end
