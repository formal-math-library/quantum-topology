import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.Published3.Triangulation.StellarSubdivision

/-!
# Stellar subdivision at a maximal simplex

The complex `AbstractSimplicialComplex.stellar` is the official stellar subdivision exactly at the
maximal simplices. There its homeomorphism and the triangulation that they give are the official
ones.
-/

open Finset

namespace Published3.Links.StellarSubdivision

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) (hs : s ∈ K.faces)
  (h : 1 < s.card) (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
include hmax

/-- The subdivided complexes have the same simplices. -/
theorem faces_stellar : (K.stellar s hs h).faces = (stellarComplex K s hs h).faces := by
  ext t
  refine Iff.trans ?_ (AbstractSimplicialComplex.mem_stellarSubdivision_iff t).symm
  rw [AbstractSimplicialComplex.mem_stellar]
  refine or_congr ?_ (exists_congr fun u => ?_)
  · simp [map_eq_image]
  · rw [map_eq_image, ← and_assoc, ssubset_iff_subset_not_subset]
    refine and_congr_left fun _ => and_congr_left fun _ => ⟨fun hu => ?_, fun hu => ?_⟩
    · rwa [union_eq_right.2 hu]
    · exact union_eq_right.1 (hmax _ hu subset_union_right)

omit hmax in
/-- **The complex.** The two subdivisions at a simplex are equal exactly when the simplex is
maximal. -/
theorem stellar_eq_iff :
    K.stellar s hs h = stellarComplex K s hs h ↔ ∀ t ∈ K.faces, s ⊆ t → t = s := by
  refine ⟨fun heq t ht hst => hst.antisymm' fun v hv => ?_, fun hmax => ?_⟩
  · have hv' : insert (Fin.last n) ({v.castSucc} : Finset (Fin (n + 1))) ∈
        (stellarComplex K s hs h).faces := by
      refine (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2
        (.inr ⟨{v}, ?_, fun hsv => ?_, by simp⟩)
      · exact (K.isRelLowerSet_faces ht).2 (union_subset (singleton_subset_iff.2 hv) hst) (by simp)
      · exact absurd (card_le_card hsv) (by simpa using h)
    rw [← heq, AbstractSimplicialComplex.mem_stellar] at hv'
    obtain ⟨u, -, -, hu⟩ | ⟨u, hu, hu'⟩ := hv'
    · exact absurd (hu.le (mem_insert_self _ _)) (by simp)
    · have := hu'.le (mem_insert_of_mem (mem_singleton_self v.castSucc))
      exact hu.1 (by simpa [Fin.castSucc_ne_last] using this)
  · ext t
    exact Set.ext_iff.1 (faces_stellar K s hs h hmax) t

/-- **The homeomorphism.** At a maximal simplex the two homeomorphisms onto the realisation of the
complex have the same values. -/
theorem stellarHomeomorph_apply (x : (K.stellar s hs h).stdRealization)
    (hx : x.1 ∈ (stellarComplex K s hs h).stdRealization) :
    K.stellarHomeomorph s hs h hmax x = stellarHomeomorph K s hs h ⟨x.1, hx⟩ :=
  rfl

omit hmax in
/-- **The triangulation.** The stellar subdivisions of a triangulation at a maximal simplex are
equal. -/
theorem stellarTriangulation_eq {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (s : Finset (Fin T.numVertices)) (hs : s ∈ T.complex.faces) (h : 1 < s.card)
    (hmax : ∀ t ∈ T.complex.faces, s ⊆ t → t = s) :
    T.stellar s hs h hmax = stellarTriangulation T s hs h := by
  have key {m : ℕ} {L L' : AbstractSimplicialComplex (Fin m)} (hL : L = L')
      (f : L.stdRealization ≃ₜ X) (f' : L'.stdRealization ≃ₜ X)
      (hf : ∀ x hx hx', f ⟨x, hx⟩ = f' ⟨x, hx'⟩) :
      TriangulationB.ofHomeomorph L f = .ofHomeomorph L' f' := by
    subst hL
    exact congrArg _ (Homeomorph.ext fun x => hf x.1 x.2 x.2)
  exact key ((stellar_eq_iff T.complex s hs h).2 hmax) _ _ fun _ _ _ => rfl

end Published3.Links.StellarSubdivision
