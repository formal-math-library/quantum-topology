import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.HomologyByDegrees
import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants

/-!
# Universal arrows to the homology over the Ran space

Let symmetric sheaves `c i` at tuples of points present a sheaf `b` over the Ran space of a proper
curve at all tuples of distinct points.  Then the homology of `b` has jointly universal invariant
arrows from the `c i`: arrows out of it are the families of invariant arrows out of the `c i`.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant`: universal arrows out of an object with a
  universal family of invariant arrows.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_homology`: the homology of `b`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
open CategoryTheory.Limits (Cofan IsColimit)
open DerivedGeometry.Prestack (sheafPullback qcohHo prod.map prod.fst ranSpace)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Abstract

variable {A D I : Type*} [Category* A] [Category* D] {B C : I → Type*} [∀ i, Category* (B i)]
  [∀ i, Category* (C i)] {H : I → Type*} [∀ i, Group (H i)] {F : ∀ i, C i} {r : ∀ i, D ⥤ C i}
  (a : ∀ i, ArrowAction (r i) (F i) (H i)) {t : ∀ i, C i ⥤ B i} {R : ∀ i, A ⥤ B i} {p : D ⥤ A}
  {q : ∀ i, D ⥤ B i} (hq : ∀ i, p ⋙ R i = q i) (hq' : ∀ i, r i ⋙ t i = q i) {b : A}
  {w : ∀ i, (t i).obj (F i) ⟶ (R i).obj b}

/-- **Universal arrows out of an object with a universal family of invariant arrows** give a
universal family of invariant arrows to their target. -/
theorem exists_isUniversalInvariant [∀ i, (t i).Faithful]
    (h : ∀ N, ∃ e : (b ⟶ p.obj N) ≃ {x : ∀ i, F i ⟶ (r i).obj N // ∀ i, (a i).IsInvariant (x i)},
      ∀ φ i, w i ≫ restrictArrow (R i) (hq i) φ = restrictArrow (t i) (hq' i) ((e φ).1 i))
    {N : D} {η : b ⟶ p.obj N} (hη : p.IsUniversalArrowTo η) :
    ∃ x : ∀ i, F i ⟶ (r i).obj N, IsUniversalInvariant a x ∧
      ∀ i, w i ≫ restrictArrow (R i) (hq i) η = restrictArrow (t i) (hq' i) (x i) := by
  choose e he using h
  have key {X : D} (φ : N ⟶ X) (i) : (e X (η ≫ p.map φ)).1 i = (e N η).1 i ≫ (r i).map φ := by
    refine (t i).map_injective ((cancel_mono (eqToHom (Functor.congr_obj (hq' i) X))).1 ?_)
    change restrictArrow (t i) (hq' i) _ = restrictArrow (t i) (hq' i) _
    rw [← he, restrictArrow_comp, ← Category.assoc, he, ← restrictArrow_comp]
  refine ⟨(e N η).1, ⟨(e N η).2, fun X x hx => ?_⟩, he N η⟩
  obtain ⟨φ, hφ⟩ := (hη X).2 ((e X).symm ⟨x, hx⟩)
  simp only at hφ
  have h' (i) : (e N η).1 i ≫ (r i).map φ = x i := by
    rw [← key, hφ, Equiv.apply_symm_apply]
  exact ⟨φ, h', fun ψ hψ => (hη X).1 ((e X).injective (Subtype.ext (funext fun i => by
    rw [key, key, h', hψ])))⟩

end Abstract

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GeometricallyConnected X.hom] {S : Prestack k}

/-- **Homology over the Ran space as a sum over divisors**: the homology of `b` receives a universal
family of invariant arrows from the `c i`. -/
theorem exists_isUniversalInvariant_homology {I : Type} {ι : I → Type u} [∀ i, Finite (ι i)]
    (c : ∀ i, SymmetricSheaf S X (ι i)) {b : qcohHo.obj (op (Prestack.prod S (ranSpace X)))}
    {w : ∀ i, (c i).marked.obj ⟶ (sheafPullback (prod.map (𝟙 S) (markedRan.subset X (ι i)))).obj b}
    (hw : ∀ i, (c i).onMarkedArrows.IsInvariant (w i))
    (hb : ∀ (K : Type u) [Finite K] [Nonempty K], ∃ (L : I → Type u) (v : ∀ i, L i → ι i → K),
      (∀ i f, ∃ l, ∃ σ : Equiv.Perm (ι i), v i l ∘ σ = f) ∧
        Nonempty (IsColimit (Cofan.mk ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).obj b)
          fun l : Σ i, L i => pullArrow (prod.map (𝟙 S) (distinctMarked X K (v l.1 l.2)))
            (prodMap_of_comp S (distinctMarked_subset _)) (w l.1))))
    {N : qcohHo.obj (op S)} {η : b ⟶ (sheafPullback (prod.fst S (ranSpace X))).obj N}
    (hη : (sheafPullback (prod.fst S (ranSpace X))).IsUniversalArrowTo η) :
    ∃ t : ∀ i, (c i).obj ⟶ (sheafPullback (prod.fst S (tuplesDeRham X (ι i)))).obj N,
      IsUniversalInvariant (fun i => (c i).onArrows) t ∧ ∀ i,
        w i ≫ pullArrow (prod.map (𝟙 S) (markedRan.subset X (ι i))) (prodMap_fst S _) η =
          pullArrow (prod.map (𝟙 S) (markedRan.tuple X (ι i))) (prodMap_fst S _) (t i) := by
  have := fun i => (full_and_faithful_prodMap_tuple (X := X) S (ι i)).2
  exact exists_isUniversalInvariant (fun i => (c i).onArrows)
    (t := fun i => sheafPullback (prod.map (𝟙 S) (markedRan.tuple X (ι i))))
    (R := fun i => sheafPullback (prod.map (𝟙 S) (markedRan.subset X (ι i))))
    (fun i => sheafPullback_of_comp (prodMap_fst S _))
    (fun i => sheafPullback_of_comp (prodMap_fst S _)) (exists_equiv_invariantArrows c hw hb) hη

end SatakeTheory.MainEquivalence
