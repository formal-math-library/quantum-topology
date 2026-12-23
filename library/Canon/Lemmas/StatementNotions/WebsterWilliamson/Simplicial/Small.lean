import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.StatementNotions.WebsterWilliamson.SimplicialScheme

/-!
# The étale site of a simplicial scheme is essentially small

The objects of the étale site are of finite type, so there is only a set of them up to isomorphism.
-/

open CategoryTheory Opposite

namespace WebsterWilliamson.SimplicialEtale

variable {k : Type} [Field k] {X : CommAlgCat.{0} k ⥤ SSet.{0}}

/-- An object does not depend on the model of its algebra of functions. -/
theorem exists_iso (p : SimplicialEtale X) {A : CommAlgCat.{0} k} (e : p.ring ≃ₐ[k] A) :
    ∃ q : SimplicialEtale X, q.ring = A ∧ Nonempty (q ≅ p) := by
  have h : (e.symm.toAlgHom.comp e.toAlgHom) = .id k _ := AlgHom.ext e.symm_apply_apply
  have hx : (X.map (CommAlgCat.ofHom e.symm.toAlgHom)).app (op p.degree)
      ((X.map (CommAlgCat.ofHom e.toAlgHom)).app (op p.degree) p.simplex) = p.simplex := by
    rw [← map_comp_app, h]
    exact congr(($(X.map_id p.ring)).app (op p.degree) p.simplex)
  let q : SimplicialEtale X := ⟨p.degree, A, (X.map (CommAlgCat.ofHom e.toAlgHom)).app _ p.simplex,
    p.finiteType.equiv e,
    p.isEtalePoint.map _ (RingHom.Etale.of_bijective e.bijective).formallyEtale⟩
  let f : q ⟶ p := ⟨𝟙 _, e.toAlgHom, congr($((X.obj A).map_id _) q.simplex)⟩
  let g : p ⟶ q := ⟨𝟙 _, e.symm.toAlgHom, congr($((X.obj p.ring).map_id _) p.simplex).trans hx.symm⟩
  exact ⟨q, rfl, ⟨⟨f, g, Hom.ext (Category.comp_id _) (AlgHom.ext e.apply_symm_apply),
    Hom.ext (Category.comp_id _) h⟩⟩⟩

instance : EssentiallySmall.{0} (SimplicialEtale X) := by
  let A (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)) : CommAlgCat.{0} k :=
    .of k (MvPolynomial (Fin n) k ⧸ I)
  let D := Σ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)) (d : SimplexCategory),
    {x : (X ⋙ (evaluation _ _).obj (op d)).obj (A n I) // Algebra.FiniteType k (A n I) ∧
      IsEtalePoint x}
  let f (a : D) : Skeleton (SimplicialEtale X) :=
    toSkeleton ⟨a.2.2.1, A a.1 a.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective (f := f) fun Y ↦ ?_, inferInstance⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep Y
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 p.finiteType
  obtain ⟨⟨d, B, x, hx, hx'⟩, (rfl : B = A n (RingHom.ker g)), h⟩ := exists_iso p
    (A := A n (RingHom.ker g)) (Ideal.quotientKerAlgEquivOfSurjective hg).symm
  exact ⟨⟨n, RingHom.ker g, d, x, hx, hx'⟩, h.elim fun e ↦ congr_toSkeleton_of_iso e⟩

end WebsterWilliamson.SimplicialEtale
