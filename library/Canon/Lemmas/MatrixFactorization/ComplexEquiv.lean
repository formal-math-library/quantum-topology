import Canon.Lemmas.MatrixFactorization.HmfTensor
import Canon.MatrixFactorization.Functors
import Canon.MatrixFactorization.Restrict

/-!
# Complexes of graded factorizations up to homotopy equivalence

Two cochain complexes of graded factorizations of one potential are *equivalent*
(`MatrixFactorization.ComplexEquiv`) when they are isomorphic in the homotopy category of
complexes over the homotopy category of graded factorizations; this is the relation in which the
complexes of two diagrams of one tangle stand.  It is an equivalence relation, kept by additive
functors that keep homotopies of homomorphisms (restriction of the variables, change of the
potential along an equality, the shifts) and by the tensor product of complexes in both
variables.

## Main results

* `MatrixFactorization.complexEquiv_iff_nonempty_homotopyEquiv`: equivalent complexes are those
  that are homotopy equivalent as complexes in the homotopy category of graded factorizations.
* `MatrixFactorization.ComplexEquiv.map`: additive functors that keep homotopies.
* `MatrixFactorization.ComplexEquiv.tensorComplex`: tensor products of equivalent complexes are
  equivalent.
-/

open CategoryTheory

namespace HomologicalComplex

universe v u

variable {C₁ C₂ D : Type u} {I₁ I₂ J : Type} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]
  (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
  [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]

/-- The total complex of the bicomplex that a functor of two variables attaches to two complexes
changes by a homotopy equivalence when the two complexes do. -/
noncomputable def mapBifunctorHomotopyEquiv (e₁ : HomotopyEquiv K₁ L₁)
    (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (mapBifunctor K₁ K₂ F c) (mapBifunctor L₁ L₂ F c) where
  hom := mapBifunctorMap e₁.hom e₂.hom F c
  inv := mapBifunctorMap e₁.inv e₂.inv F c
  homotopyHomInvId :=
    (Homotopy.ofEq (by ext; simp)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyHomInvId (e₂.hom ≫ e₂.inv) F c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e₂.homotopyHomInvId F c).trans
          (Homotopy.ofEq (by ext; simp))))
  homotopyInvHomId :=
    (Homotopy.ofEq (by ext; simp)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyInvHomId (e₂.inv ≫ e₂.hom) F c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 L₁) e₂.homotopyInvHomId F c).trans
          (Homotopy.ofEq (by ext; simp))))

end HomologicalComplex

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

section

variable {w : MvPolynomial ι ℚ}

/-- Two cochain complexes of graded factorizations of one potential are equivalent: they are
isomorphic in the homotopy category of complexes over the homotopy category of graded
factorizations. -/
def ComplexEquiv (X Y : CochainComplex (GradedFactorization ι n w) ℤ) : Prop :=
  Nonempty ((HomotopyCategory.quotient (hmfAll ι n w) (ComplexShape.up ℤ)).obj (hmfComplex X) ≅
    (HomotopyCategory.quotient (hmfAll ι n w) (ComplexShape.up ℤ)).obj (hmfComplex Y))

/-- Two complexes of graded factorizations are equivalent exactly when they are homotopy
equivalent as complexes in the homotopy category of graded factorizations. -/
theorem complexEquiv_iff_nonempty_homotopyEquiv
    {X Y : CochainComplex (GradedFactorization ι n w) ℤ} :
    ComplexEquiv X Y ↔ Nonempty (HomotopyEquiv (hmfComplex X) (hmfComplex Y)) :=
  ⟨fun ⟨e⟩ => ⟨HomotopyCategory.homotopyEquivOfIso e⟩,
    fun ⟨e⟩ => ⟨HomotopyCategory.isoOfHomotopyEquiv e⟩⟩

namespace ComplexEquiv

variable {X Y Z : CochainComplex (GradedFactorization ι n w) ℤ}

/-- Every complex of graded factorizations is equivalent to itself. -/
@[refl]
protected theorem refl (X : CochainComplex (GradedFactorization ι n w) ℤ) : ComplexEquiv X X :=
  ⟨Iso.refl _⟩

/-- Equivalence of complexes of graded factorizations is symmetric. -/
@[symm]
protected theorem symm (h : ComplexEquiv X Y) : ComplexEquiv Y X :=
  h.elim fun e => ⟨e.symm⟩

/-- Equivalence of complexes of graded factorizations is transitive. -/
@[trans]
protected theorem trans (h : ComplexEquiv X Y) (h' : ComplexEquiv Y Z) : ComplexEquiv X Z :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

/-- Complexes that are isomorphic as complexes in the homotopy category of graded factorizations
are equivalent. -/
theorem of_hmfIso (e : hmfComplex X ≅ hmfComplex Y) : ComplexEquiv X Y :=
  ⟨(HomotopyCategory.quotient (hmfAll ι n w) (ComplexShape.up ℤ)).mapIso e⟩

/-- Isomorphic complexes of graded factorizations are equivalent. -/
theorem of_iso (e : X ≅ Y) : ComplexEquiv X Y :=
  of_hmfIso (((toHmfAll ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e)

end ComplexEquiv

end

section map

variable {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
  (F : GradedFactorization ι n w ⥤ GradedFactorization κ n w')
  (hF : ∀ {M N : GradedFactorization ι n w} (f g : M ⟶ N),
    GradedFactorization.Homotopic f g → GradedFactorization.Homotopic (F.map f) (F.map g))

/-- The functor between the homotopy categories of graded factorizations induced by a functor
that keeps homotopies of homomorphisms. -/
noncomputable def hmfFunctor : hmfAll ι n w ⥤ hmfAll κ n w' :=
  CategoryTheory.Quotient.lift _ (F ⋙ toHmfAll κ n w')
    (fun _ _ f g h => (toHmfAll_map_eq_iff (F.map f) (F.map g)).mpr (hF f g h))

instance [F.Additive] : (hmfFunctor F hF).Additive where
  map_add {M N f g} := by
    have key : ∀ (M N : GradedFactorization ι n w)
        (f g : (toHmfAll ι n w).obj M ⟶ (toHmfAll ι n w).obj N),
        (hmfFunctor F hF).map (f + g) = (hmfFunctor F hF).map f + (hmfFunctor F hF).map g := by
      intro M N f g
      obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
      obtain ⟨g, rfl⟩ := (toHmfAll ι n w).map_surjective g
      rw [← Functor.map_add]
      show (toHmfAll κ n w').map (F.map (f + g))
        = (toHmfAll κ n w').map (F.map f) + (toHmfAll κ n w').map (F.map g)
      rw [Functor.map_add, Functor.map_add]
    exact key M.as N.as f g

include hF in
/-- An additive functor between categories of graded factorizations that keeps homotopies of
homomorphisms carries equivalent complexes to equivalent complexes. -/
theorem ComplexEquiv.map [F.Additive] {X Y : CochainComplex (GradedFactorization ι n w) ℤ}
    (h : ComplexEquiv X Y) :
    ComplexEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) := by
  obtain ⟨e⟩ := complexEquiv_iff_nonempty_homotopyEquiv.mp h
  exact complexEquiv_iff_nonempty_homotopyEquiv.mpr ⟨(hmfFunctor F hF).mapHomotopyEquiv e⟩

end map

section functors

variable {w : MvPolynomial ι ℚ}

/-- Restriction of the variables carries equivalent complexes to equivalent complexes. -/
theorem ComplexEquiv.restrict (f : κ → ι) (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    {X Y : CochainComplex (GradedFactorization ι n (MvPolynomial.rename f w)) ℤ}
    (h : ComplexEquiv X Y) :
    ComplexEquiv (((restrictFunctor f hf n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
      (((restrictFunctor f hf n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) :=
  h.map _ fun _ _ h => h.restrict f hf

/-- The change of the potential along an equality carries equivalent complexes to equivalent
complexes. -/
theorem ComplexEquiv.ofEq {w' : MvPolynomial ι ℚ} (e : w = w')
    {X Y : CochainComplex (GradedFactorization ι n w) ℤ} (h : ComplexEquiv X Y) :
    ComplexEquiv (((ofEqFunctor e).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
      (((ofEqFunctor e).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) :=
  h.map _ fun _ _ ⟨h, hh, e⟩ => ⟨h, hh, e⟩

/-- The shift `⟨1⟩` carries equivalent complexes to equivalent complexes. -/
theorem ComplexEquiv.shift {X Y : CochainComplex (GradedFactorization ι n w) ℤ}
    (h : ComplexEquiv X Y) :
    ComplexEquiv (((shiftFunctor ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
      (((shiftFunctor ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) :=
  h.map _ fun {M N} f g ⟨h, hh, e⟩ => ⟨-h, hh.neg.parity_add_one, by
    show f.1 - g.1 = (-h) ∘ₗ (-M.d) + (-N.d) ∘ₗ (-h)
    rw [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg,
      neg_neg]
    exact e⟩

end functors

section tensor

variable {w₁ w₂ : MvPolynomial ι ℚ} {X X' : CochainComplex (GradedFactorization ι n w₁) ℤ}
  {Y Y' : CochainComplex (GradedFactorization ι n w₂) ℤ}

/-- The tensor products of equivalent complexes of graded factorizations are equivalent. -/
theorem ComplexEquiv.tensorComplex (hX : ComplexEquiv X X') (hY : ComplexEquiv Y Y') :
    ComplexEquiv (tensorComplex X Y) (tensorComplex X' Y') := by
  obtain ⟨e₁⟩ := complexEquiv_iff_nonempty_homotopyEquiv.mp hX
  obtain ⟨e₂⟩ := complexEquiv_iff_nonempty_homotopyEquiv.mp hY
  exact complexEquiv_iff_nonempty_homotopyEquiv.mpr
    ⟨(HomotopyEquiv.ofIso (tensorComplexIso X Y)).trans
      ((HomologicalComplex.mapBifunctorHomotopyEquiv (hmfTensor ι n w₁ w₂) (ComplexShape.up ℤ)
        e₁ e₂).trans (HomotopyEquiv.ofIso (tensorComplexIso X' Y').symm))⟩

end tensor

end MatrixFactorization
