import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic
import Canon.Other.Proofs.LinkHomology.BarNatan.KobAction

/-!
# Degrees under the operations of arc diagrams

Filling an arc diagram adds the degrees of the cobordisms in its holes, so the tensor product of
homogeneous chain maps is homogeneous; it is additive in each factor.
-/

namespace Canon.ArcCode

open BarNatan CategoryTheory UndottedCob

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

/-- The degree of a filled cobordism is the sum of the degrees in the holes. -/
theorem degree_fillCobordism {S T : ∀ i, Smoothing (k i)} (f : ∀ i, Cobordism (S i) (T i)) :
    (D.fillCobordism f).degree = ∑ i, (f i).degree := by
  have h : ∀ φ : ComponentData (D.FillLabel S T) → ℤ,
      (∀ X : Multiset (ComponentData (D.FillLabel S T)), (X.map φ).sum = φ X.sum) →
      ((amalgamate (D.holePieces S T (fun i => (f i).components) +
        D.joiningPieces S T)).map φ).sum =
        ∑ i, ((f i).components.map fun p => φ (p.map (D.holeLabel S T i))).sum +
          ((D.joiningPieces S T).map φ).sum := by
    intro φ hφ
    rw [hφ, sum_amalgamate, ← hφ, Multiset.map_add, Multiset.sum_add, holePieces,
      Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map]
    rfl
  have h₁ := h ComponentData.degree fun X => (Cobordism.degree_sum X).symm
  have h₂ := h (fun p => (p.dots : ℤ)) fun X => by
    rw [Cobordism.dots_sum, Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  have hzero : ∀ p ∈ D.joiningPieces S T, p.degree = 0 ∧ p.dots = 0 := fun p hp => by
    rcases D.mem_joiningPieces.1 hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨rfl, rfl⟩
  rw [Multiset.sum_eq_zero (s := (D.joiningPieces S T).map ComponentData.degree)
    (by simpa using fun p hp => (hzero p hp).1), add_zero] at h₁
  rw [Multiset.sum_eq_zero (s := (D.joiningPieces S T).map fun p => (p.dots : ℤ))
    (by simpa using fun p hp => (hzero p hp).2), add_zero] at h₂
  simp only [Cobordism.degree, fillCobordism_components, fillComponents,
    Multiset.map_map, Function.comp_def, ComponentData.comap_degree, ComponentData.comap_dots,
    ComponentData.map_degree, ComponentData.map_dots, Nat.cast_multiset_sum] at h₁ h₂ ⊢
  rw [h₁, h₂, Finset.sum_sub_distrib, Finset.mul_sum]

variable {R : Type*} [CommRing R]

/-- The operation on cobordisms adds degrees. -/
theorem cobFunctor_map_mem_homDegree {X Y : ∀ i, UndottedCob R (k i)} (e : Fin d → ℤ)
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, f i ∈ homDegree R (e i) (X i) (Y i)) :
    (D.cobFunctor R).map (f : X ⟶ Y) ∈ homDegree R (∑ i, e i) _ _ := by
  -- multilinearly it is enough to check generators
  let gen : ∀ i, Set (X i ⟶ Y i) := fun i =>
    {x | ∃ (g : Cobordism (X i).smoothing (Y i).smoothing) (hg : g.IsUndotted),
      g.degree = e i ∧ ofCobordism g hg = x}
  suffices ∀ (s : Finset (Fin d)) (g : ∀ i, X i ⟶ Y i),
      (∀ i ∈ s, g i ∈ Submodule.span R (gen i)) → (∀ i ∉ s, g i ∈ gen i) →
      (D.cobFunctor R).map (g : X ⟶ Y) ∈ homDegree R (∑ i, e i) _ _ from
    this Finset.univ f (fun i _ => hf i) fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty =>
    intro g _ hgen
    choose c hc hdeg heq using fun i => hgen i (Finset.notMem_empty i)
    obtain rfl : (fun i => ofCobordism (c i) (hc i)) = g := funext heq
    rw [D.cobFunctor_map_ofCobordism c hc]
    exact Submodule.subset_span ⟨_, D.isUndotted_fillCobordism hc,
      (D.degree_fillCobordism c).trans (Finset.sum_congr rfl fun i _ => hdeg i), rfl⟩
  | insert a t ha ih =>
    intro g hspan hgen
    have hsum : ∀ x y : X a ⟶ Y a, (D.cobFunctor R).map (Function.update g a (x + y) : X ⟶ Y) =
        (D.cobFunctor R).map (Function.update g a x : X ⟶ Y) +
          (D.cobFunctor R).map (Function.update g a y : X ⟶ Y) := fun x y =>
      D.cobFunctor_map_update_add g a x y
    have hupd : ∀ z : X a ⟶ Y a, (fun j => ((Function.update g a z : X ⟶ Y) j).1) =
        Function.update (fun j => (g j).1) a z.1 := fun z => by
      funext j
      rcases eq_or_ne j a with rfl | hj <;> simp [*]
    have hsmul : ∀ (c : R) (x : X a ⟶ Y a),
        (D.cobFunctor R).map (Function.update g a (c • x) : X ⟶ Y) =
          c • (D.cobFunctor R).map (Function.update g a x : X ⟶ Y) := fun c x => by
      refine Subtype.ext ?_
      show D.fillLocal (localRelations R) _ = c • D.fillLocal _ _
      rw [hupd, hupd]
      exact (D.fillLocal (localRelations R)).map_update_smul _ _ _ _
    rw [← Function.update_eq_self a g]
    refine Submodule.span_induction (p := fun x _ =>
      (D.cobFunctor R).map (Function.update g a x : X ⟶ Y) ∈ homDegree R (∑ i, e i) _ _)
      ?_ ?_ ?_ ?_ (hspan a (Finset.mem_insert_self a t))
    · intro x hx
      refine ih _ (fun i hi => ?_) fun i hi => ?_
      · rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]
        exact hspan i (Finset.mem_insert_of_mem hi)
      · rcases eq_or_ne i a with rfl | hia
        · simpa using hx
        · rw [Function.update_of_ne hia]
          exact hgen i (by simp [hia, hi])
    · rw [(D.cobFunctor R).map_eq_zero_of_coord a (Function.update_self ..)]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [hsum]
      exact add_mem hx hy
    · intro c x _ hx
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx

end Canon.ArcCode

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

/-- The entries of a homogeneous chain map between summands of any degrees are homogeneous. -/
theorem IsHomogeneousMap.homEntry {n : ℕ} {R : Type*} [CommRing R]
    {K L : CochainComplex (Mat_ (UndottedCob R n)) ℤ} {e : ℤ} {f : K ⟶ L}
    (hf : IsHomogeneousMap e f) (a : Σ s, (K.X s).ι) (b : Σ s, (L.X s).ι) :
    HomologicalComplex.homEntry f a b ∈ homDegree R e _ _ := by
  obtain ⟨s, u⟩ := a
  obtain ⟨t, v⟩ := b
  rw [HomologicalComplex.homEntry]
  by_cases h : s = t
  · subst h
    rw [HomologicalComplex.degreeMatrix_self]
    exact hf s u v
  · rw [HomologicalComplex.degreeMatrix_of_ne _ h]
    exact Submodule.zero_mem _

/-- Entries between summands of any degrees are additive. -/
theorem homEntry_add {n : ℕ} {R : Type*} [CommRing R]
    {K L : CochainComplex (Mat_ (UndottedCob R n)) ℤ} (f g : K ⟶ L) (a : Σ s, (K.X s).ι)
    (b : Σ s, (L.X s).ι) :
    HomologicalComplex.homEntry (f + g) a b =
      HomologicalComplex.homEntry f a b + HomologicalComplex.homEntry g a b := by
  obtain ⟨s, u⟩ := a
  obtain ⟨t, v⟩ := b
  simp only [HomologicalComplex.homEntry]
  by_cases h : s = t
  · subst h
    simp only [HomologicalComplex.degreeMatrix_self]
    rfl
  · simp only [HomologicalComplex.degreeMatrix_of_ne _ h]
    exact (add_zero _).symm

/-- The tensor product of homogeneous chain maps is homogeneous. -/
theorem IsHomogeneousMap.tensorMap {R : Type*} [CommRing R]
    {K L : ∀ i, CochainComplex (Mat_ (UndottedCob R (k i))) ℤ}
    [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]
    (e : Fin d → ℤ) {f : ∀ i, K i ⟶ L i} (hf : ∀ i, IsHomogeneousMap (e i) (f i)) :
    IsHomogeneousMap (∑ i, e i) ((D.cobFunctor R).tensorMap f) := by
  intro r x y
  rw [Functor.tensorMap_f_apply, Functor.mapEntry]
  exact D.cobFunctor_map_mem_homDegree e _ fun i => (hf i).homEntry _ _

variable {K : ∀ i, CochainComplex (Mat_ (UndottedCob ℤ (k i))) ℤ}
  [∀ i, Finite (Σ s, ((K i).X s).ι)]

/-- Tensoring is additive in each map. -/
theorem tensorMap_update_add {R : Type*} [CommRing R]
    {K L : ∀ i, CochainComplex (Mat_ (UndottedCob R (k i))) ℤ}
    [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]
    (f : ∀ i, K i ⟶ L i) (a : Fin d) (g g' : K a ⟶ L a) :
    (D.cobFunctor R).tensorMap (Function.update f a (g + g')) =
      (D.cobFunctor R).tensorMap (Function.update f a g) +
        (D.cobFunctor R).tensorMap (Function.update f a g') := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x y => ?_
  rw [HomologicalComplex.add_f_apply, Mat_.add_apply]
  simp only [Functor.tensorMap_f_apply, Functor.mapEntry]
  have hupd : ∀ h : K a ⟶ L a, (fun j => HomologicalComplex.homEntry
      (Function.update f a h j) (x.1 j) (y.1 j)) =
      Function.update (fun j => HomologicalComplex.homEntry (f j) (x.1 j) (y.1 j)) a
        (HomologicalComplex.homEntry h (x.1 a) (y.1 a)) := fun h => by
    funext j
    rcases eq_or_ne j a with rfl | hj <;> simp [*]
  rw [hupd, hupd, hupd]
  refine Eq.trans ?_ (D.cobFunctor_map_update_add (R := R) _ a _ _)
  exact congrArg (D.cobFunctor R).map (congrArg _ (homEntry_add g g' _ _))

end Canon.BarNatan
