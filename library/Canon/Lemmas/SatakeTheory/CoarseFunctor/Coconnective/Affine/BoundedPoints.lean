import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Points

/-!
# Points with bounded poles

Let `O` be an algebra over a field with a basis, for example the functions on an affine curve, and
`B` an algebra of finite type over `R ⊗ O`.  The points of `B` with values in `S ⊗ O`, for algebras
`S` over `R`, whose values at generators of `B` have their coordinates in a finite part of the basis
are represented by an algebra of finite type over `R`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HasCoordsIn`: the elements of `S ⊗ O` with coordinates in a part.
* `SatakeTheory.CoarseFunctor.exists_boundedPointsAlgebra`: the representing algebra.
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.BunG (chartEval exists_point_of_coords_mem map_chartEval repr_map_apply)

namespace SatakeTheory.CoarseFunctor

variable {k O ι : Type u} [Field k] [CommRing O] [Algebra k O] (b : Module.Basis ι k O)

/-- The coordinates of an element of `S ⊗ O` outside a part of the basis vanish. -/
def HasCoordsIn {S : Type u} [CommRing S] [Algebra k S] (F : Finset ι) (z : S ⊗[k] O) : Prop :=
  ∀ i ∉ F, (Algebra.TensorProduct.basis S b).repr z i = 0

variable {b} in
/-- An element with coordinates in a finite part is the sum of the terms there. -/
theorem HasCoordsIn.sum_eq {S : Type u} [CommRing S] [Algebra k S] {F : Finset ι} {z : S ⊗[k] O}
    (h : HasCoordsIn b F z) :
    ∑ a : F, (Algebra.TensorProduct.basis S b).repr z a ⊗ₜ[k] b a = z := by
  have hz := (Algebra.TensorProduct.basis S b).linearCombination_repr z
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := F) _ _ (by simp)] at hz
  · rw [Finset.sum_coe_sort F fun i => (Algebra.TensorProduct.basis S b).repr z i ⊗ₜ[k] b i]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · exact fun i hi => by_contra fun hF => Finsupp.mem_support_iff.1 hi (h i hF)

/-- The coordinates of a sum of terms of the basis are the coefficients. -/
theorem repr_sum_tmul {S : Type u} [CommRing S] [Algebra k S] {F : Finset ι} (s : F → S) :
    HasCoordsIn b F (∑ a : F, s a ⊗ₜ[k] b a) ∧
      ∀ a : F, (Algebra.TensorProduct.basis S b).repr (∑ a : F, s a ⊗ₜ[k] b a) a = s a := by
  classical
  have h : ∀ i, (Algebra.TensorProduct.basis S b).repr (∑ a : F, s a ⊗ₜ[k] b a) i =
      ∑ a : F, if (a : ι) = i then s a else 0 := fun i => by
    simp [Finsupp.finsetSum_apply, Algebra.TensorProduct.basis_repr_tmul, Finsupp.single_apply]
  refine ⟨fun i hi => (h i).trans (Finset.sum_eq_zero fun a _ =>
      if_neg fun (e : (a : ι) = i) => hi (e ▸ a.2)),
    fun a => (h a).trans ?_⟩
  rw [Finset.sum_eq_single a (fun c _ hc => if_neg fun e => hc (Subtype.ext e)) (by simp),
    if_pos rfl]

variable {R B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra (R ⊗[k] O) B]

open Classical in
/-- Finitely many functions vanish at a point under a given one exactly when elements have their
coordinates in a part there. -/
theorem exists_coords_outside {S : Type u} [CommRing S] [Algebra k S] {r : ℕ} (F : Finset ι)
    (z : Fin r → S ⊗[k] O) : ∃ t : Finset S, ∀ (T : Type u) [CommRing T] [Algebra k T]
      (h : S →ₐ[k] T), (∀ l, HasCoordsIn b F (Algebra.TensorProduct.map h (AlgHom.id k O) (z l))) ↔
        ∀ a ∈ t, h a = 0 := by
  let c (l : Fin r) := (Algebra.TensorProduct.basis S b).repr (z l)
  refine ⟨Finset.univ.biUnion fun l => ((c l).support \ F).image (c l), fun T _ _ h =>
    ⟨fun hz a ha => ?_, fun ht l i hi => ?_⟩⟩
  · obtain ⟨l, -, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact (repr_map_apply b h (z l) i).symm.trans (hz l i (Finset.mem_sdiff.1 hi).2)
  · rw [repr_map_apply]
    by_cases h0 : c l i = 0
    · exact (congrArg h h0).trans (map_zero h)
    · exact ht _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _
        (Finset.mem_sdiff.2 ⟨Finsupp.mem_support_iff.2 h0, hi⟩)⟩)

/-- **The points of an algebra over `R ⊗ O` with bounded values at generators** are represented by
an algebra of finite type over `R`. -/
theorem exists_boundedPointsAlgebra {r : ℕ} (x : Fin r → B)
    (hx : Algebra.adjoin (R ⊗[k] O) (Set.range x) = ⊤) (F : Finset ι) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra k W) (j : R →ₐ[k] W) (e : B →+* W ⊗[k] O),
      j.toRingHom.FiniteType ∧
      (∀ a, e (algebraMap _ B a) = Algebra.TensorProduct.map j (AlgHom.id k O) a) ∧
      (∀ l, HasCoordsIn b F (e (x l))) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (g : B →+* S ⊗[k] O),
        (∀ a, g (algebraMap _ B a) = Algebra.TensorProduct.map f (AlgHom.id k O) a) →
        (∀ l, HasCoordsIn b F (g (x l))) →
        ∃! h : W →ₐ[k] S, h.comp j = f ∧
          ∀ c, Algebra.TensorProduct.map h (AlgHom.id k O) (e c) = g c := by
  let P := MvPolynomial (Fin r × F) R
  let c : R →ₐ[k] P := IsScalarTower.toAlgHom k R P
  let z (l : Fin r) : P ⊗[k] O := ∑ a : F, MvPolynomial.X (l, a) ⊗ₜ[k] b a
  let I : Ideal P := Ideal.span {p | ∃ q, MvPolynomial.aeval x q = 0 ∧
    ∃ i, (Algebra.TensorProduct.basis P b).repr (chartEval c z q) i = p}
  obtain ⟨e, hC, hX⟩ := exists_point_of_coords_mem b c z x hx I
    fun q hq i ↦ Ideal.subset_span ⟨q, hq, i, rfl⟩
  let mk : P →ₐ[k] P ⧸ I := Ideal.Quotient.mkₐ k I
  have hfin : (mk.comp c).toRingHom.FiniteType := RingHom.FiniteType.comp_surjective
    (f := c.toRingHom) (g := mk.toRingHom) (RingHom.finiteType_algebraMap.2 inferInstance)
    Ideal.Quotient.mk_surjective
  refine ⟨P ⧸ I, inferInstance, inferInstance, mk.comp c, e, hfin, hC, fun l i hi ↦ ?_,
    fun S _ _ f g hg hgF ↦ ?_⟩
  · rw [hX, repr_map_apply, (repr_sum_tmul b fun a : F => MvPolynomial.X (l, a)).1 i hi, map_zero]
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let s (l : Fin r) (a : F) : S := (Algebra.TensorProduct.basis S b).repr (g (x l)) a
  let g' : P →ₐ[k] S := (MvPolynomial.aeval fun p ↦ s p.1 p.2).restrictScalars k
  have hg'C : g'.comp c = f := AlgHom.ext fun x ↦ MvPolynomial.aeval_C _ x
  have hg'X : ∀ l a, g' (MvPolynomial.X (l, a)) = s l a := fun l a ↦ MvPolynomial.aeval_X _ _
  have hz := map_chartEval c z x g' hg'C g hg fun l ↦ by
    simpa [z, hg'X] using (hgF l).sum_eq
  have hI : I ≤ RingHom.ker g' := by
    refine Ideal.span_le.2 ?_
    rintro p ⟨q, hq, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [← repr_map_apply, hz, hq]
  let h : P ⧸ I →ₐ[k] S := Ideal.Quotient.liftₐ I g' fun p hp ↦ hI hp
  have hmk : h.comp mk = g' := AlgHom.ext fun _ ↦ rfl
  have hι : h.comp (mk.comp c) = f := by rw [← AlgHom.comp_assoc, hmk, hg'C]
  refine ⟨h, ⟨hι, fun y ↦ ?_⟩, fun h' ⟨hh, hh'⟩ ↦ ?_⟩
  · have hy : y ∈ Algebra.adjoin (R ⊗[k] O) (Set.range x) := hx ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | algebraMap a =>
      rw [hC, hg, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hι]
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      rw [hX, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hmk]
      simpa [z, hg'X] using (hgF l).sum_eq
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  refine Ideal.Quotient.algHom_ext k (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext
    (fun x ↦ ?_) fun ⟨l, a⟩ ↦ ?_))
  · calc h' (mk (MvPolynomial.C x)) = f x := DFunLike.congr_fun hh x
      _ = h (mk (MvPolynomial.C x)) := (DFunLike.congr_fun hι x).symm
  · refine Eq.trans ?_ (hg'X l a).symm
    show _ = (Algebra.TensorProduct.basis S b).repr (g (x l)) a
    rw [← hh', repr_map_apply, hX, repr_map_apply,
      (repr_sum_tmul b fun a : F => (MvPolynomial.X (l, a) : P)).2 a]
    rfl

end SatakeTheory.CoarseFunctor
