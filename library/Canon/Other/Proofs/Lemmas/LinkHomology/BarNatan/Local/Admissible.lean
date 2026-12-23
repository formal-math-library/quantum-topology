import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic

/-!
# Generating maps of a degree

Between the brackets of two trivial tangles the homogeneous chain maps of the degree that belongs
to a move or a Morse modification form, up to homotopy, a copy of the integers. A generator of it
is determined up to sign, which is how functoriality up to sign sees the map of a small piece of a
cobordism.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {n : ℕ} {K L : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ} {d : ℤ}

/-- The homogeneous maps of degree `d` are, up to homotopy, the multiples of `f`, each once. -/
structure IsDegreeGenerator (d : ℤ) (f : K ⟶ L) : Prop where
  /-- The generator has that degree. -/
  isHomogeneous : IsHomogeneousMap d f
  /-- Every map of that degree is a multiple. -/
  exists_zsmul : ∀ g : K ⟶ L, IsHomogeneousMap d g → ∃ c : ℤ, Nonempty (Homotopy g (c • f))
  /-- No multiple but zero vanishes. -/
  eq_zero_of_homotopy : ∀ c : ℤ, Nonempty (Homotopy (c • f) 0) → c = 0

/-- Two generators agree up to homotopy and sign. -/
theorem IsDegreeGenerator.homotopic_or_homotopic_neg {f g : K ⟶ L} (hf : IsDegreeGenerator d f)
    (hg : IsDegreeGenerator d g) : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) := by
  obtain ⟨a, ⟨ha⟩⟩ := hg.exists_zsmul f hf.isHomogeneous
  obtain ⟨b, ⟨hb⟩⟩ := hf.exists_zsmul g hg.isHomogeneous
  have h : a * b - 1 = 0 := hf.eq_zero_of_homotopy _
    ⟨(Homotopy.ofEq (by rw [sub_smul, one_smul, mul_smul])).trans
      (Homotopy.equivSubZero ((hb.symm.smul a).trans ha.symm))⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (show a * b = 1 by linarith) with rfl | rfl
  · exact .inl ⟨ha.trans (Homotopy.ofEq (one_smul _ _))⟩
  · exact .inr ⟨ha.trans (Homotopy.ofEq (neg_one_smul _ _))⟩

end Canon.BarNatan
