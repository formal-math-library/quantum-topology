import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Bigon
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation

/-!
# Equivalence of degree zero

Complexes related by a homotopy equivalence that has degree zero in both directions form classes;
a bigon and the filling of an arc diagram stay inside one class.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory

variable {n : ℕ} {R : Type*} [CommRing R]
  {K L M : CochainComplex (Mat_ (UndottedCob R n)) ℤ}

/-- A homotopy equivalence of degree zero in both directions connects the complexes. -/
def AreEquivalentInDegreeZero (K L : CochainComplex (Mat_ (UndottedCob R n)) ℤ) : Prop :=
  ∃ e : HomotopyEquiv K L, IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv

/-- A complex is equivalent to itself. -/
theorem AreEquivalentInDegreeZero.refl (K : CochainComplex (Mat_ (UndottedCob R n)) ℤ) :
    AreEquivalentInDegreeZero K K :=
  ⟨HomotopyEquiv.refl K, isHomogeneousMap_id K, isHomogeneousMap_id K⟩

/-- The equivalence is symmetric. -/
theorem AreEquivalentInDegreeZero.symm (h : AreEquivalentInDegreeZero K L) :
    AreEquivalentInDegreeZero L K :=
  let ⟨e, he, he'⟩ := h
  ⟨e.symm, he', he⟩

/-- The equivalence is transitive. -/
theorem AreEquivalentInDegreeZero.trans (h : AreEquivalentInDegreeZero K L)
    (h' : AreEquivalentInDegreeZero L M) : AreEquivalentInDegreeZero K M :=
  let ⟨e, he, he'⟩ := h
  let ⟨f, hf, hf'⟩ := h'
  ⟨e.trans f, by simpa [HomotopyEquiv.trans] using he.comp hf,
    by simpa [HomotopyEquiv.trans] using hf'.comp he'⟩

/-- An isomorphism of degree zero gives an equivalence. -/
theorem AreEquivalentInDegreeZero.ofIso (e : K ≅ L) (h : IsHomogeneousMap 0 e.hom)
    (h' : IsHomogeneousMap 0 e.inv) : AreEquivalentInDegreeZero K L :=
  ⟨HomotopyEquiv.ofIso e, h, h'⟩

/-- Equivalent complexes in the holes of an arc diagram give equivalent tensor products. -/
theorem AreEquivalentInDegreeZero.tensorComplex {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    (D : ArcCode k l) {K L : ∀ i, CochainComplex (Mat_ (UndottedCob R (k i))) ℤ}
    [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]
    (h : ∀ i, AreEquivalentInDegreeZero (K i) (L i)) :
    AreEquivalentInDegreeZero ((D.cobFunctor R).tensorComplex K)
      ((D.cobFunctor R).tensorComplex L) := by
  choose e he he' using h
  refine ⟨⟨(D.cobFunctor R).tensorMap (fun i => (e i).hom),
      (D.cobFunctor R).tensorMap (fun i => (e i).inv), ?_, ?_⟩,
    by simpa using IsHomogeneousMap.tensorMap D (fun _ => (0 : ℤ)) he,
    by simpa using IsHomogeneousMap.tensorMap D (fun _ => (0 : ℤ)) he'⟩
  · exact (Homotopy.ofEq (Functor.tensorMap_comp _ _ _).symm).trans
      ((Functor.nonempty_homotopy_tensorMap _ _ _ fun i => (e i).homotopyHomInvId).some.trans
        (Homotopy.ofEq (Functor.tensorMap_id _)))
  · exact (Homotopy.ofEq (Functor.tensorMap_comp _ _ _).symm).trans
      ((Functor.nonempty_homotopy_tensorMap _ _ _ fun i => (e i).homotopyInvHomId).some.trans
        (Homotopy.ofEq (Functor.tensorMap_id _)))

/-- Taking out a bigon stays inside the class. -/
theorem areEquivalentInDegreeZero_of_isReidemeisterTwo {D D' : VirtualTangleDiagram n}
    (h : D.IsReidemeisterTwo D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    AreEquivalentInDegreeZero (D.bracket R hD) (D'.bracket R hD') :=
  h.exists_homotopyEquiv hD hD'

/-- The bracket of a filled diagram and the tensor product of the brackets are equivalent. -/
theorem areEquivalentInDegreeZero_fill {R : Type*} [CommRing R] {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)
    {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} (D : ArcCode k l) (hDdir : D.IsDirected s t)
    (hs : ∀ i, (T i).isInward = s i) :
    AreEquivalentInDegreeZero
      ((D.cobFunctor R).tensorComplex fun i => (T i).bracket R (hT i))
      ((D.orientedFill hDdir T hs).bracket R (D.isPlanar_orientedFill hDdir T hs hT)) :=
  let ⟨e, he, he'⟩ := exists_bracket_fill_iso_homogeneous (R := R) T hT D hDdir hs
  .ofIso e he he'

end Canon.BarNatan

end
