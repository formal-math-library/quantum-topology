import Canon.Lemmas.RepC3Real.Classification
import Canon.Lemmas.RepS3.Dimension

/-!
# Frobenius–Perron dimensions of the real representations of the cyclic group of order three

The two simple objects of `FDRep ℝ (Multiplicative (ZMod 3))`, the trivial representation and
the plane of the rotation, have Frobenius–Perron dimensions `1` and `2`, and the sum of the
squares of these dimensions over the classes of simple objects is `5`, not the order `3` of
the group: the plane has a plane of endomorphisms, so the real numbers are not a splitting
field.
-/

namespace CategoryTheory.RepC3Real

open MonoidalCategory Module

/-- The multiplicities of the simple objects in the products of the simple objects: the unit
is the unit, and the square of the plane holds the trivial representation twice and the plane
once. -/
def fusion : Fin 2 → Fin 2 → Fin 2 → ℕ := ![![![1, 0], ![0, 1]], ![![0, 1], ![2, 1]]]

/-- The Frobenius–Perron dimensions `1, 2` of the two simple objects. -/
def fpdims : Fin 2 → ℕ := ![1, 2]

/-- The multiplicity is the dimension of the space of morphisms divided by the dimension of
the space of endomorphisms. -/
theorem fusionHom_div : ∀ i j l : Fin 2, fusionHom i j l / homDim l l = fusion i j l := by decide

/-- The rows of the matrix of multiplicities of the `i`-th simple object all have the sum
`dᵢ`. -/
theorem fusion_sum : ∀ i l : Fin 2, ∑ j, fusion i j l = fpdims i := by decide

/-- The spaces of morphisms between the two simple objects tell them apart. -/
theorem homDim_ne : ∀ i j : Fin 2, i ≠ j → homDim i i ≠ homDim i j := by decide

/-- The trivial representation and the plane are not isomorphic. -/
theorem not_iso_simples {i j : Fin 2} (hij : i ≠ j) : ¬ Nonempty (simples i ≅ simples j) :=
  fun ⟨e⟩ => by
    have h := (Linear.homCongr ℝ (Iso.refl (simples i)) e).finrank_eq
    rw [finrank_hom_simples, finrank_hom_simples] at h
    exact homDim_ne i j hij h

/-- The isomorphism class of the `i`-th simple object. -/
noncomputable def toClass (i : Fin 2) : SimpleClass RepC3Real :=
  ⟨⟦simples i⟧, by
    have := simple_simples i
    exact Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (simples i)).some⟩

/-- The representative of the class of the `i`-th simple object is isomorphic to it. -/
theorem nonempty_out_iso (i : Fin 2) : Nonempty ((toClass i).1.out ≅ simples i) :=
  Quotient.mk_out (s := isIsomorphicSetoid _) (simples i)

/-- Every isomorphism class of simple objects is the class of exactly one `simples i`. -/
theorem toClass_bijective : Function.Bijective toClass :=
  ⟨fun i j h => by
    by_contra hij
    exact not_iso_simples hij ⟨(nonempty_out_iso i).some.symm ≪≫
      eqToIso (by rw [h]) ≪≫ (nonempty_out_iso j).some⟩,
    fun x => by
      obtain ⟨i, ⟨e⟩⟩ := exists_iso_simples x.1.out x.2
      refine ⟨i, Subtype.ext ?_⟩
      change ⟦simples i⟧ = x.1
      rw [← Quotient.out_eq x.1]
      exact _root_.Quotient.sound ⟨e.symm⟩⟩

/-- The classes of simple objects are those of the trivial representation and of the plane. -/
noncomputable def simpleClassEquiv : Fin 2 ≃ SimpleClass RepC3Real :=
  Equiv.ofBijective toClass toClass_bijective

/-- There are finitely many classes of simple objects. -/
noncomputable instance fintypeSimpleClass : Fintype (SimpleClass RepC3Real) :=
  Fintype.ofEquiv _ simpleClassEquiv

/-- There is a simple object. -/
instance nonemptySimpleClass : Nonempty (SimpleClass RepC3Real) := ⟨toClass 0⟩

/-- The multiplicity of a simple object in the product of a simple object and a representative
of a class. -/
theorem multiplicity_toClass (i j l : Fin 2) :
    Linear.multiplicity ℝ (toClass l).1.out (simples i ⊗ (toClass j).1.out) = fusion i j l := by
  obtain ⟨el⟩ := nonempty_out_iso l
  obtain ⟨ej⟩ := nonempty_out_iso j
  rw [Linear.multiplicity, (Linear.homCongr ℝ el (whiskerLeftIso (simples i) ej)).finrank_eq,
    (Linear.homCongr ℝ el el).finrank_eq, finrank_hom_tensor, finrank_hom_simples, fusionHom_div]

/-- The Frobenius–Perron dimensions of the trivial representation and of the plane are `1`
and `2`: the vector `(1, 1)` is an eigenvector of both matrices of multiplicities. -/
theorem frobeniusPerronDim_simples (i : Fin 2) :
    frobeniusPerronDim ℝ (simples i) = fpdims i := by
  unfold frobeniusPerronDim
  refine RepS3.perronRoot_eq_of_pos_eigenvector _ (fun _ _ => Nat.cast_nonneg _)
    (fun _ => (1 : ℝ)) (fun _ => one_pos) _ (fun Z => ?_)
  obtain ⟨l, rfl⟩ := simpleClassEquiv.surjective Z
  rw [← simpleClassEquiv.sum_comp]
  change ∑ j, (Linear.multiplicity ℝ (toClass l).1.out (simples i ⊗ (toClass j).1.out) : ℝ) * 1
    = _
  simp only [multiplicity_toClass, mul_one]
  exact_mod_cast fusion_sum i l

/-- The Frobenius–Perron dimension of an object isomorphic to the `i`-th simple object. -/
theorem frobeniusPerronDim_of_iso {X : RepC3Real} {i : Fin 2} (e : X ≅ simples i) :
    frobeniusPerronDim ℝ X = fpdims i := by
  rw [RepS3.frobeniusPerronDim_congr e, frobeniusPerronDim_simples]

/-- The plane of the rotation has Frobenius–Perron dimension `2`. -/
theorem frobeniusPerronDim_rot : frobeniusPerronDim ℝ rot = 2 := by
  simpa [simples, fpdims] using frobeniusPerronDim_simples 1

/-- Every simple object has Frobenius–Perron dimension `1` or `2`. -/
theorem exists_frobeniusPerronDim_eq (X : RepC3Real) (hX : Simple X) :
    ∃ i, frobeniusPerronDim ℝ X = fpdims i := by
  obtain ⟨i, ⟨e⟩⟩ := exists_iso_simples X hX
  exact ⟨i, frobeniusPerronDim_of_iso e⟩

/-- The sum of the squares of the Frobenius–Perron dimensions over the classes of simple
objects is `1² + 2² = 5`. -/
theorem finsum_frobeniusPerronDim_sq :
    ∑ᶠ Z : SimpleClass RepC3Real, frobeniusPerronDim ℝ Z.1.out ^ 2 = 5 := by
  rw [← finsum_comp_equiv simpleClassEquiv, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  change frobeniusPerronDim ℝ (toClass 0).1.out ^ 2 + frobeniusPerronDim ℝ (toClass 1).1.out ^ 2
    = 5
  rw [frobeniusPerronDim_of_iso (nonempty_out_iso 0).some,
    frobeniusPerronDim_of_iso (nonempty_out_iso 1).some]
  norm_num [fpdims]

end CategoryTheory.RepC3Real
