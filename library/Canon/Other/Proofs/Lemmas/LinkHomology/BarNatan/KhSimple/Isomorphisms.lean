import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Natural
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RadialFilling

/-!
# The planar algebra isomorphisms of complexes have degree zero

The cylinders that rename circles have degree zero, so the isomorphisms by which the radial
diagram acts as the identity and composite diagrams act in two stages are homogeneous of degree
zero, as are their inverses.
-/

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A renaming cylinder has degree zero. -/
theorem Cobordism.degree_relabel {S T : Smoothing n} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) : (Cobordism.relabel ε hm).degree = 0 := by
  rw [(isUndotted_relabel ε hm).degree_eq]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hq <;> rfl

/-- The cylinders that rename circles have degree zero. -/
theorem relabelIso_mem_homDegree {S T : Smoothing n} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) :
    (UndottedCob.relabelIso (k := R) ε hm).hom ∈ homDegree R 0 _ _ ∧
      (UndottedCob.relabelIso (k := R) ε hm).inv ∈ homDegree R 0 _ _ := by
  exact ⟨Submodule.subset_span ⟨_, isUndotted_relabel ε hm, Cobordism.degree_relabel ε hm, rfl⟩,
    Submodule.subset_span ⟨_, isUndotted_relabel ε.symm hm.symm, Cobordism.degree_relabel _ _,
      rfl⟩⟩

/-- An isomorphism given by equal objects has degree zero. -/
theorem eqToHom_mem_homDegree {X Y : UndottedCob R n} (h : X = Y) :
    eqToHom h ∈ homDegree R 0 X Y := by
  subst h
  exact id_mem_homDegree X

/-- A diagonal matrix of homogeneous entries is homogeneous. -/
theorem diagonal_mem_homDegree {ι : Type} [Fintype ι] {X Y : ι → UndottedCob R n} {d : ℤ}
    {φ : ∀ i, X i ⟶ Y i} (h : ∀ i, φ i ∈ homDegree R d _ _) (i j : ι) :
    Mat_.diagonal φ i j ∈ homDegree R d (X i) (Y j) := by
  by_cases hij : i = j
  · subst hij
    rw [Mat_.diagonal_self]
    exact h i
  · rw [Mat_.diagonal_of_ne φ hij]
    exact Submodule.zero_mem _

/-- A reindexing matrix of homogeneous entries is homogeneous. -/
theorem reindex_mem_homDegree {M N : Mat_ (UndottedCob R n)} {d : ℤ} (e : M.ι ≃ N.ι)
    {φ : ∀ i, M.X i ⟶ N.X (e i)} (h : ∀ i, φ i ∈ homDegree R d _ _) (i : M.ι) (j : N.ι) :
    Mat_.reindex e φ i j ∈ homDegree R d (M.X i) (N.X j) := by
  by_cases hij : e i = j
  · subst hij
    rw [Mat_.reindex_self]
    exact h i
  · rw [Mat_.reindex_of_ne e φ hij]
    exact Submodule.zero_mem _

/-- The inverse of a reindexing isomorphism of homogeneous isomorphisms is homogeneous. -/
theorem reindexIso_inv_mem_homDegree {M N : Mat_ (UndottedCob R n)} (e : M.ι ≃ N.ι)
    {φ : ∀ i, M.X i ≅ N.X (e i)} (h : ∀ i, (φ i).inv ∈ homDegree R 0 _ _) (j : N.ι) (i : M.ι) :
    (Mat_.reindexIso e φ).inv j i ∈ homDegree R 0 (N.X j) (M.X i) :=
  reindex_mem_homDegree e.symm (fun a => by
    simpa using comp_mem_homDegree
      (eqToHom_mem_homDegree (congrArg N.X (e.apply_symm_apply a).symm)) (h (e.symm a))) j i

/-- Functors isomorphic by components of degree zero give tensor products isomorphic in degree
zero. -/
theorem isHomogeneousMap_isoOfNatIso {d : ℕ} {C : Fin d → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] {F G : (∀ i, C i) ⥤ UndottedCob R n} [F.IsMultiadditive]
    [G.IsMultiadditive] {K : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
    [∀ i, Finite (Σ s, ((K i).X s).ι)] (α : F ≅ G)
    (h : ∀ X, α.hom.app X ∈ homDegree R 0 _ _ ∧ α.inv.app X ∈ homDegree R 0 _ _) :
    IsHomogeneousMap 0 (Functor.tensorComplexIsoOfNatIso (K := K) α).hom ∧
      IsHomogeneousMap 0 (Functor.tensorComplexIsoOfNatIso (K := K) α).inv :=
  ⟨fun r i j => diagonal_mem_homDegree
      (φ := fun x : ((F.tensorComplex K).X r).ι => α.hom.app (Functor.tensorSummand K x.1))
      (fun _ => (h _).1) i j,
    fun r i j => diagonal_mem_homDegree
      (φ := fun x : ((F.tensorComplex K).X r).ι => α.inv.app (Functor.tensorSummand K x.1))
      (fun _ => (h _).2) i j⟩

/-- Tensoring in two stages is homogeneous when the natural isomorphism is. -/
theorem isHomogeneousMap_substitution {d : ℕ} {d' : Fin d → ℕ} {C : ∀ i, Fin (d' i) → Type*}
    [∀ i j, Category (C i j)] [∀ i j, Preadditive (C i j)] {C' : Fin d → Type*}
    [∀ i, Category (C' i)] [∀ i, Preadditive (C' i)]
    {H : (∀ p, C (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ⥤ UndottedCob R n}
    [H.IsMultiadditive] {F : (∀ i, C' i) ⥤ UndottedCob R n} [F.IsMultiadditive]
    {G : ∀ i, (∀ j, C i j) ⥤ C' i} [∀ i, (G i).IsMultiadditive]
    {K : ∀ i j, CochainComplex (Mat_ (C i j)) ℤ} [∀ i j, Finite (Σ s, ((K i j).X s).ι)]
    (α : Functor.flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F)
    (h : ∀ X, α.hom.app X ∈ homDegree R 0 _ _ ∧ α.inv.app X ∈ homDegree R 0 _ _) :
    IsHomogeneousMap 0 (Functor.tensorComplexSubstitution K α).hom ∧
      IsHomogeneousMap 0 (Functor.tensorComplexSubstitution K α).inv := by
  refine ⟨fun r i j => ?_, fun r i j => ?_⟩
  · exact reindexIso_inv_mem_homDegree (M := (F.tensorComplex (Functor.innerComplexes G K)).X r)
      (N := (H.tensorComplex (Functor.flattenComplexes K)).X r) (H.flattenEquiv F G K r)
      (φ := fun z => (α.app (Functor.nestSummand z.1)).symm)
      (fun z => (h (Functor.nestSummand z.1)).1) i j
  · exact reindex_mem_homDegree (M := (F.tensorComplex (Functor.innerComplexes G K)).X r)
      (N := (H.tensorComplex (Functor.flattenComplexes K)).X r) (H.flattenEquiv F G K r)
      (fun z => (h (Functor.nestSummand z.1)).2) i j

/-- The radial diagram acts as the identity in degree zero. -/
theorem radialFunctorIso_mem_homDegree (X : Fin 1 → UndottedCob R n) :
    (ArcCode.radialFunctorIso R).hom.app X ∈ homDegree R 0 _ _ ∧
      (ArcCode.radialFunctorIso R).inv.app X ∈ homDegree R 0 _ _ := by
  have h : X = fun _ => X 0 := funext fun i => congrArg X (Subsingleton.elim i 0)
  rw [show (0 : ℤ) = 0 + 0 from rfl]
  exact ⟨comp_mem_homDegree
      (eqToHom_mem_homDegree (congrArg ((ArcCode.radial n).cobFunctor R).obj h))
      (relabelIso_mem_homDegree _ _).1,
    comp_mem_homDegree (relabelIso_mem_homDegree _ _).2
      (eqToHom_mem_homDegree (congrArg ((ArcCode.radial n).cobFunctor R).obj h).symm)⟩

/-- A composite diagram acts in two stages in degree zero. -/
theorem compFunctorIso_mem_homDegree {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ}
    {k' : ∀ i, Fin (d' i) → ℕ} (D : ArcCode k n) (E : ∀ i, ArcCode (k' i) (k i))
    (X : ∀ i j, UndottedCob R (k' i j)) :
    (D.compFunctorIso E R).hom.app X ∈ homDegree R 0 _ _ ∧
      (D.compFunctorIso E R).inv.app X ∈ homDegree R 0 _ _ :=
  relabelIso_mem_homDegree _ _

end Canon.BarNatan
