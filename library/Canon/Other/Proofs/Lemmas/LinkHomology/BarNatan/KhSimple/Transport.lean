import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Associativity
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation

/-!
# Natural isomorphisms of degree zero between values of the operations

Codes with the same holes and arcs give the same operation, and the radial diagram gives its
argument back, by isomorphisms of degree zero that are natural.
-/

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {R : Type*} [CommRing R]

/-- The identification of two equal complexes has degree zero. -/
theorem isHomogeneousMap_eqToHom {n : ℕ} {K L : CochainComplex (Mat_ (UndottedCob R n)) ℤ}
    (h : K = L) : IsHomogeneousMap 0 (eqToHom h) := by
  subst h
  exact isHomogeneousMap_id K

section CodeEq

variable {d l : ℕ} {k k' : Fin d → ℕ} {D : ArcCode k l} {D' : ArcCode k' l}
  (h : ∀ p, k p = k' p) (hn : D.numFreeCircles = D'.numFreeCircles)
  (harc : ∀ x : ArcCode.Point k l,
    (Sum.map (fun y => (⟨y.1, Fin.cast (h y.1) y.2⟩ : Σ p, Fin (k' p))) id (D.arc x)) =
      D'.arc (Sum.map (fun y => ⟨y.1, Fin.cast (h y.1) y.2⟩) id x))

include hn harc in
/-- Codes with the same holes and arcs are equal. -/
theorem code_heq : HEq D D' := by
  obtain rfl : k = k' := funext h
  have hid : ∀ x : ArcCode.Point k l,
      Sum.map (fun y => (⟨y.1, Fin.cast (h y.1) y.2⟩ : Σ p, Fin (k p))) id x = x := by
    rintro (⟨p, j⟩ | o) <;> rfl
  refine heq_of_eq (Prod.ext hn (Subtype.ext (Equiv.ext fun x => ?_)))
  have := harc x
  rwa [hid, hid] at this

variable {K L : ∀ p, CochainComplex (Mat_ (UndottedCob R (k p))) ℤ}
  {K' L' : ∀ p, CochainComplex (Mat_ (UndottedCob R (k' p))) ℤ}
  [∀ p, Finite (Σ s, ((K p).X s).ι)] [∀ p, Finite (Σ s, ((K' p).X s).ι)]
  [∀ p, Finite (Σ s, ((L p).X s).ι)] [∀ p, Finite (Σ s, ((L' p).X s).ι)]

include hn harc in
/-- Equal codes give equal tensor products. -/
theorem tensorComplex_eq_of_code_eq (hK : ∀ p, HEq (K p) (K' p)) :
    (D.cobFunctor R).tensorComplex K = (D'.cobFunctor R).tensorComplex K' := by
  have hD := code_heq h hn harc
  obtain rfl : k = k' := funext h
  obtain rfl : D = D' := eq_of_heq hD
  obtain rfl : K = K' := funext fun p => eq_of_heq (hK p)
  rfl

/-- Equal codes give isomorphic tensor products. -/
noncomputable def codeEqIso (hK : ∀ p, HEq (K p) (K' p)) :
    (D.cobFunctor R).tensorComplex K ≅ (D'.cobFunctor R).tensorComplex K' :=
  eqToIso (tensorComplex_eq_of_code_eq h hn harc hK)

/-- That isomorphism has degree zero. -/
theorem isHomogeneousMap_codeEqIso (hK : ∀ p, HEq (K p) (K' p)) :
    IsHomogeneousMap 0 (codeEqIso h hn harc hK).hom ∧
      IsHomogeneousMap 0 (codeEqIso h hn harc hK).inv :=
  ⟨isHomogeneousMap_eqToHom (tensorComplex_eq_of_code_eq h hn harc hK),
    isHomogeneousMap_eqToHom (tensorComplex_eq_of_code_eq h hn harc hK).symm⟩

/-- That isomorphism is natural. -/
theorem codeEqIso_natural (hK : ∀ p, HEq (K p) (K' p)) (hL : ∀ p, HEq (L p) (L' p))
    (f : ∀ p, K p ⟶ L p) (f' : ∀ p, K' p ⟶ L' p) (hf : ∀ p, HEq (f p) (f' p)) :
    (D.cobFunctor R).tensorMap f ≫ (codeEqIso h hn harc hL).hom =
      (codeEqIso h hn harc hK).hom ≫ (D'.cobFunctor R).tensorMap f' := by
  have hD := code_heq h hn harc
  obtain rfl : k = k' := funext h
  obtain rfl : D = D' := eq_of_heq hD
  obtain rfl : K = K' := funext fun p => eq_of_heq (hK p)
  obtain rfl : L = L' := funext fun p => eq_of_heq (hL p)
  obtain rfl : f = f' := funext fun p => eq_of_heq (hf p)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end CodeEq

variable {n : ℕ} (K : CochainComplex (Mat_ (UndottedCob R n)) ℤ) [Finite (Σ s, (K.X s).ι)]

/-- The radial diagram applied to a complex gives the complex back. -/
noncomputable def radialSelfIso :
    ((ArcCode.radial n).cobFunctor R).tensorComplex (fun _ => K) ≅ K :=
  Functor.tensorComplexIsoOfNatIso (ArcCode.radialFunctorIso R) ≪≫
    Functor.tensorComplexEvalIso fun _ : Fin 1 => K

/-- The isomorphism of the radial diagram has degree zero. -/
theorem isHomogeneousMap_radialSelfIso :
    IsHomogeneousMap 0 (radialSelfIso K).hom ∧ IsHomogeneousMap 0 (radialSelfIso K).inv := by
  obtain ⟨h, h'⟩ := isHomogeneousMap_isoOfNatIso (K := fun _ : Fin 1 => K)
    (ArcCode.radialFunctorIso R) radialFunctorIso_mem_homDegree
  have heval : IsHomogeneousMap 0 (Functor.tensorComplexEvalIso fun _ : Fin 1 => K).hom ∧
      IsHomogeneousMap 0 (Functor.tensorComplexEvalIso fun _ : Fin 1 => K).inv :=
    ⟨fun r i j => reindexIso_inv_mem_homDegree (M := K.X r)
        (N := ((Pi.eval (fun _ : Fin 1 => UndottedCob R n) 0).tensorComplex fun _ => K).X r)
        (Functor.oneFactorEquiv (fun _ : Fin 1 => K) r) (φ := fun _ => Iso.refl _)
        (fun _ => id_mem_homDegree _) i j,
      fun r i j => reindex_mem_homDegree (M := K.X r)
        (N := ((Pi.eval (fun _ : Fin 1 => UndottedCob R n) 0).tensorComplex fun _ => K).X r)
        (Functor.oneFactorEquiv (fun _ : Fin 1 => K) r) (fun _ => id_mem_homDegree _) i j⟩
  exact ⟨by simpa [radialSelfIso] using h.comp heval.1,
    by simpa [radialSelfIso] using heval.2.comp h'⟩

/-- The isomorphism of the radial diagram is natural. -/
theorem radialSelfIso_natural {L : CochainComplex (Mat_ (UndottedCob R n)) ℤ}
    [Finite (Σ s, (L.X s).ι)] (f : K ⟶ L) :
    ((ArcCode.radial n).cobFunctor R).tensorMap (fun _ => f) ≫ (radialSelfIso L).hom =
      (radialSelfIso K).hom ≫ f := by
  simp only [radialSelfIso, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, Functor.tensorMap_comp_isoOfNatIso, Category.assoc,
    Functor.tensorMap_comp_evalIso]

end Canon.BarNatan
