import Canon.MainEquivalence.BoundedPart
import Canon.MainEquivalence.ContractingChart
import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Bounds for the fibre products of charts

Finitely many charts of finite type have finitely many fibre products, and each of them has finite
dimension.  Such a bound passes along equivalences that keep the functions of the points.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsQuasiCompactPart.exists_isBoundedPart`: quasi-compact classes
  of points have a bound.
* `DerivedGeometry.ClassicalPrestack.IsBoundedPart.of_equivalence`: equivalences.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X Y : ClassicalPrestack k} {r : ℕ}

/-- **Quasi-compact classes of points have bounded fibre products** if the diagonal is affine. -/
theorem IsQuasiCompactPart.exists_isBoundedPart (hX : X.HasAffineDiagonal)
    {U : ObjectProperty X.obj} (hU : X.IsQuasiCompactPart U) : ∃ r, X.IsBoundedPart r U := by
  obtain ⟨m, a, ha, hr⟩ := hU
  have h (i j) : ∃ (y : X.obj) (p : a i ⟶ y) (q : a j ⟶ y) (d : ℕ),
      Algebra.FiniteType k (X.p.obj y) ∧ ringKrullDim (X.p.obj y) ≤ d ∧
      ∀ {z : X.obj} (f : a i ⟶ z) (g : a j ⟶ z), ∃! t : y ⟶ z, p ≫ t = f ∧ q ≫ t = g := by
    obtain ⟨y, p, q, hy, hf⟩ := hX (a i) (a j)
    have := (ha i).1
    have := (ha j).1
    have := hf inferInstance inferInstance
    obtain ⟨n, f, hf'⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
    refine ⟨y, p, q, n, this, (ringKrullDim_le_of_surjective f.toRingHom hf').trans ?_, hy⟩
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  choose y p q d hf hd hy using h
  refine ⟨Finset.univ.sup fun i : Fin m × Fin m => d i.1 i.2, m, a,
    fun i => ⟨(ha i).1, (ha i).2.1⟩, fun i j => ⟨y i j, p i j, q i j, hf i j, (hd i j).trans ?_,
      hy i j⟩, hr⟩
  exact_mod_cast Finset.le_sup (f := fun i : Fin m × Fin m => d i.1 i.2) (Finset.mem_univ (i, j))

/-- **Bounds pass along equivalences** that keep the functions of the points. -/
theorem IsBoundedPart.of_equivalence (Θ : X.obj ≌ Y.obj) (e : Θ.functor ⋙ Y.p ≅ X.p)
    {U : ObjectProperty Y.obj} (hU : Y.IsBoundedPart r U) :
    X.IsBoundedPart r fun x ↦ U (Θ.functor.obj x) := by
  obtain ⟨m, a, ha, hy, hr⟩ := hU
  let E (x : X.obj) : Y.p.obj (Θ.functor.obj x) ≃ₐ[k] X.p.obj x :=
    CommAlgCat.algEquivOfIso (e.app x)
  let I (b : Y.obj) : Y.p.obj b ≃ₐ[k] X.p.obj (Θ.inverse.obj b) :=
    (CommAlgCat.algEquivOfIso (Y.p.mapIso (Θ.counitIso.app b))).symm.trans (E _)
  let A := Θ.symm.toAdjunction
  refine ⟨m, fun i => Θ.inverse.obj (a i), fun i => ⟨?_, fun t t₀ p hp hp₀ f => ?_⟩, fun i j => ?_,
    fun x hx hUx => ?_⟩
  · have := (ha i).1
    exact .of_equiv (I (a i))
  · have h (z) : E t₀ ((Y.p.map (Θ.functor.map p)).hom z) = (X.p.map p).hom (E t z) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (e.hom.naturality p)) z
    have hs : Function.Surjective (Y.p.map (Θ.functor.map p)).hom := fun z => by
      obtain ⟨x, hx⟩ := hp (E t₀ z)
      exact ⟨(E t).symm x, (E t₀).injective (by rw [h, AlgEquiv.apply_symm_apply, hx])⟩
    obtain ⟨g, hg⟩ := (ha i).2 (Θ.functor.map p) hs (fun x y hx hy => (E t).injective (by
      rw [map_mul, map_zero]
      exact hp₀ _ _ (by rw [← h, hx, map_zero]) (by rw [← h, hy, map_zero]))) (A.homEquiv _ _ f)
    refine ⟨(A.homEquiv _ _).symm g, ?_⟩
    rw [← A.homEquiv_naturality_right_symm]
    exact (Equiv.symm_apply_eq _).2 hg
  · obtain ⟨y, p, q, hf, hd, hy⟩ := hy i j
    refine ⟨Θ.inverse.obj y, Θ.inverse.map p, Θ.inverse.map q, hf.equiv (I y),
      (ringKrullDim_eq_of_ringEquiv (I y).toRingEquiv).symm.trans_le hd, fun {z} f g => ?_⟩
    obtain ⟨t, ht, ht'⟩ := hy (A.homEquiv _ _ f) (A.homEquiv _ _ g)
    have h {i} (p : a i ⟶ y) (t : Θ.inverse.obj y ⟶ z) (f : Θ.inverse.obj (a i) ⟶ z) :
        Θ.inverse.map p ≫ t = f ↔ p ≫ A.homEquiv _ _ t = A.homEquiv _ _ f := by
      rw [← A.homEquiv_naturality_left]
      exact (A.homEquiv _ _).injective.eq_iff.symm
    refine ⟨(A.homEquiv _ _).symm t, ?_, fun s hs => (Equiv.eq_symm_apply _).2 (ht' _ ?_)⟩
    · simpa [h] using ht
    · exact ⟨(h p s f).1 hs.1, (h q s g).1 hs.2⟩
  · have : Function.Bijective (algebraMap k (Y.p.obj (Θ.functor.obj x))) := by
      convert (E x).symm.bijective.comp hx
      exact funext fun c => ((E x).symm.commutes c).symm
    obtain ⟨i, ⟨f⟩⟩ := hr _ this hUx
    exact ⟨i, ⟨(A.homEquiv _ _).symm f⟩⟩

end DerivedGeometry.ClassicalPrestack

end
