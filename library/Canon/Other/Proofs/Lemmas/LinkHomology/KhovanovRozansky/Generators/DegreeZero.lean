import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.ShiftedMaps
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lines of maps in the homotopy category

When the maps of two factorizations up to homotopy form a line, the classes in `hmf_w` form a
copy of `ℚ`; and the maps up to homotopy between two complexes concentrated in degree `0` are the
maps of their terms there.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {M N : MatrixFactorization n w}
  (hM : M.HasFiniteCohomology) (hN : N.HasFiniteCohomology)

lemma mapOfHom_eq_zero_iff (f : M ⟶ N) :
    HMF.mapOfHomAdd hM hN f = 0 ↔ IsNullHomotopic f := by
  have h := Quotient.functor_map_eq_iff (homotopic n w) f 0
  have h0 : (CategoryTheory.Quotient.functor (homotopic n w)).map (0 : M ⟶ N) = 0 :=
    (CategoryTheory.Quotient.functor (homotopic n w)).map_zero M N
  rw [h0] at h
  have e : homotopic n w f 0 ↔ IsNullHomotopic f := by
    show IsNullHomotopic (f - 0) ↔ _
    rw [sub_zero]
  exact ⟨fun hf => e.1 (h.1 (congrArg (fun g : (⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩ => g.hom) hf)),
    fun hf => ObjectProperty.hom_ext _ (h.2 (e.2 hf))⟩

lemma mapOfHomAdd_surjective : Function.Surjective (HMF.mapOfHomAdd hM hN) := fun g => by
  obtain ⟨g⟩ := g
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
  exact ⟨f, rfl⟩

/-- The classes of maps of a line form a copy of `ℚ`. -/
theorem HasLine.nonempty_addEquiv (h : HasLine M N) :
    Nonempty (((⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩) ≃+ ℚ) := by
  obtain ⟨top, hsurj, htop⟩ := h
  have hker : (HMF.mapOfHomAdd hM hN).ker = top.ker := AddSubgroup.ext fun f =>
    (mapOfHom_eq_zero_iff hM hN f).trans (htop f).symm
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _
    (mapOfHomAdd_surjective hM hN)).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective top hsurj)⟩

/-- Without maps all classes are zero. -/
theorem HasNone.subsingleton (h : HasNone M N) :
    Subsingleton ((⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩) :=
  subsingleton_of_forall_eq 0 fun g => by
    obtain ⟨f, rfl⟩ := mapOfHomAdd_surjective hM hN g
    exact (mapOfHom_eq_zero_iff hM hN f).2 (h f)

end MatrixFactorization

section Complexes

variable {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ}

/-- The maps up to homotopy between complexes concentrated in degree `0` are those of the terms
there. -/
theorem nonempty_addEquiv_of_degreeZero (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (hL : ∀ i, i ≠ 0 → IsZero (L.X i)) :
    Nonempty (((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L) ≃+ (K.X 0 ⟶ L.X 0)) := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let R : (K ⟶ L) →+ (K.X 0 ⟶ L.X 0) :=
    AddMonoidHom.mk' (fun f => f.f 0) fun _ _ => HomologicalComplex.add_f_apply _ _ 0
  let q : (K ⟶ L) →+ (Q.obj K ⟶ Q.obj L) :=
    AddMonoidHom.mk' (fun f => Q.map f) fun f g => Q.map_add
  have hext : ∀ f : K ⟶ L, f.f 0 = 0 → f = 0 := fun f hf => by
    ext i
    by_cases hi : i = 0
    · subst hi
      exact hf
    · exact (hK i hi).eq_of_src _ _
  have hR : Function.Bijective R := by
    refine ⟨fun f g h => sub_eq_zero.1 (hext _ ?_), fun u => ?_⟩
    · exact (HomologicalComplex.sub_f_apply _ _ 0).trans (sub_eq_zero.2 h)
    · refine ⟨⟨fun i => if h : i = 0 then
        (eqToHom (congrArg K.X h)) ≫ u ≫ eqToHom (congrArg L.X h.symm) else 0, ?_⟩, by simp [R]⟩
      rintro i j (rfl : i + 1 = j)
      by_cases hi : i = 0
      · subst hi
        exact (hL _ (by omega)).eq_of_tgt _ _
      · exact (hK i hi).eq_of_src _ _
  have hq : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun f hf => hext f ?_,
      fun g => Q.map_surjective g⟩
    obtain ⟨h⟩ : Nonempty (Homotopy f 0) :=
      ⟨HomotopyCategory.homotopyOfEq f 0 (hf.trans (Q.map_zero K L).symm)⟩
    have := h.comm 0
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      (hK 1 one_ne_zero).eq_of_src (h.hom 1 0) 0,
      (hL (-1) (by simp)).eq_of_tgt (h.hom 0 (-1)) 0] at this
    simpa using this
  exact ⟨(AddEquiv.ofBijective q hq).symm.trans (AddEquiv.ofBijective R hR)⟩

end Complexes

end Canon.LinkHomology.KhovanovRozansky

end
