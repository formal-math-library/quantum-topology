import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms

/-!
# The bracket of a filled diagram in degree zero

The isomorphism between the bracket of a filled diagram and the tensor product of the brackets of
the pieces renames circles, with signs, so it has degree zero.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob

/-- The inverse of an isomorphism with one homogeneous invertible entry in each row is
homogeneous. -/
theorem inv_mem_homDegree {n : ℕ} {k : Type*} [CommRing k] {M N : Mat_ (UndottedCob k n)}
    (f : M ≅ N) (σ : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (σ i))
    (hφ : ∀ i, (φ i).inv ∈ homDegree k 0 _ _) (h : ∀ i, f.hom i (σ i) = (φ i).hom)
    (h₀ : ∀ i j, j ≠ σ i → f.hom i j = 0) (j : N.ι) (i' : M.ι) :
    f.inv j i' ∈ homDegree k 0 _ _ := by
  obtain ⟨i, rfl⟩ := σ.surjective j
  have hid := congrFun (congrFun f.hom_inv_id i) i'
  rw [Mat_.comp_apply, Finset.sum_eq_single (σ i)
      (fun z _ hz => by rw [h₀ i z hz, Limits.zero_comp])
    fun h => absurd (Finset.mem_univ _) h, h] at hid
  rw [(Iso.eq_inv_comp (φ i)).2 hid]
  refine zero_add (0 : ℤ) ▸ comp_mem_homDegree (hφ i) ?_
  by_cases hi : i = i'
  · subst hi
    rw [Mat_.id_apply_self]
    exact id_mem_homDegree _
  · rw [Mat_.id_apply_of_ne _ _ _ hi]
    exact Submodule.zero_mem _

variable {R : Type*} [CommRing R] {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
  (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)

/-- The bracket of a filled diagram is the tensor product of the brackets of the pieces by an
isomorphism of degree zero. -/
theorem exists_bracket_fill_iso_homogeneous {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hDdir : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) :
    ∃ e : (D.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ≅
        (D.orientedFill hDdir T hs).bracket R (D.isPlanar_orientedFill hDdir T hs hT),
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv := by
  obtain ⟨e, he, he₀⟩ := exists_bracket_fill_iso (R := R) T hT D hDdir hs
  have hsigned : ∀ r (x : TensorLayer R T hT r),
      let Φ := UndottedCob.signedIso
        (ArcCode.stateWeight (fun i => (T i).toUnorientedVirtualTangleDiagram)
          (fun i => (T i).numNegative) fun i => summandState (x.1 i))
        (D.stateIso (fun i => (T i).toUnorientedVirtualTangleDiagram) hT
          (D.isPlanar_orientedFill hDdir T hs hT) R fun i => summandState (x.1 i))
      Φ.hom ∈ homDegree R 0 _ _ ∧ Φ.inv ∈ homDegree R 0 _ _ := fun r x =>
    ⟨Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ _).1,
      Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ _).2⟩
  refine ⟨e, fun r x B => ?_, fun r => inv_mem_homDegree
    (HomologicalComplex.Hom.isoApp e r) (fillLayerEquiv R T hT D hDdir hs r) _
    (fun x => (hsigned r x).2) (he r) (he₀ r)⟩
  by_cases hB : B = fillLayerEquiv R T hT D hDdir hs r x
  · subst hB
    rw [he r x]
    exact (hsigned r x).1
  · rw [he₀ r x B hB]
    exact Submodule.zero_mem _

end Canon.BarNatan

end
