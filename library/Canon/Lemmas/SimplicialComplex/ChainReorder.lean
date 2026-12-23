/-
The simplicial chain complex does not depend on the order of the vertices.
-/
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Mathlib.GroupTheory.Perm.Fin

/-!
# The simplicial chain complex and the order of the vertices

Let `e : V ≃ W` be a bijection between the totally ordered vertex sets of two abstract
simplicial complexes `A` and `B` which carries the simplices of `A` exactly to those of `B`; it
need not respect the orders.  For a simplex `s` of `A`, the increasing list of the vertices of
`s` and the increasing list of the vertices of its image differ by a permutation
(`AbstractSimplicialComplex.Simplex.vertexPerm`), whose sign is
`AbstractSimplicialComplex.Simplex.reorderSign`.  Sending each simplex to its image, multiplied
by this sign, is an isomorphism of the simplicial chain complexes
(`AbstractSimplicialComplex.chainIsoOfEquiv`).

For `V = W` with two orders and `e` the identity, this shows that the simplicial chain complex
of `A`, and with it the simplicial homology, does not depend on the order of the vertices up to
a canonical isomorphism.
-/

universe u w v

open Finset Equiv

/-- Deleting a point `i` and its image from a permutation `σ` of `Fin (n + 2)` leaves a
permutation `τ` of `Fin (n + 1)` whose sign is `(-1) ^ (i + σ i)` times the sign of `σ`. -/
theorem Equiv.Perm.sign_eq_of_succAbove {n : ℕ} (σ : Perm (Fin (n + 2))) (i : Fin (n + 2))
    (τ : Perm (Fin (n + 1))) (h : ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) :
    Perm.sign τ = (-1) ^ ((i : ℕ) + (σ i : ℕ)) * Perm.sign σ := by
  have key : Perm.decomposeFin.symm ((0 : Fin (n + 2)), τ) =
      (σ i).cycleRange * σ * i.cycleRange⁻¹ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · rw [Perm.decomposeFin_symm_apply_zero, Perm.mul_apply, Perm.mul_apply, Perm.inv_def,
        Fin.cycleRange_symm_zero, Fin.cycleRange_self]
    · rw [Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply, Perm.mul_apply,
        Perm.mul_apply, Perm.inv_def, Fin.cycleRange_symm_succ, h, Fin.cycleRange_succAbove]
  have hs := congrArg Perm.sign key
  have hinv : ((-1 : ℤˣ) ^ (i : ℕ))⁻¹ = (-1) ^ (i : ℕ) := by
    rw [← inv_pow, inv_neg_one]
  rw [Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, map_mul, map_mul, map_inv,
    Fin.sign_cycleRange, Fin.sign_cycleRange, hinv] at hs
  rw [hs, pow_add, mul_comm ((-1 : ℤˣ) ^ (i : ℕ)), mul_assoc, mul_assoc, mul_comm (Perm.sign σ)]

namespace AbstractSimplicialComplex

variable {V : Type u} {W : Type w} [LinearOrder V] [LinearOrder W]
  {A : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- The position of a vertex of a simplex in the increasing list of its vertices. -/
def Simplex.index {q : ℕ} (s : A.Simplex q) (x : V) (hx : x ∈ s.vertices) : Fin (q + 1) :=
  (s.vertices.orderIsoOfFin s.card_eq).symm ⟨x, hx⟩

/-- The vertex of a simplex at the position of a vertex `x` is `x`. -/
theorem Simplex.vertex_index {q : ℕ} (s : A.Simplex q) (x : V) (hx : x ∈ s.vertices) :
    s.vertex (s.index x hx) = x :=
  ((s.vertices.coe_orderIsoOfFin_apply s.card_eq _).symm).trans
    (congrArg Subtype.val ((s.vertices.orderIsoOfFin s.card_eq).apply_symm_apply ⟨x, hx⟩))

/-- The position of a vertex `x` of a simplex is `i` exactly when the `i`-th vertex is `x`. -/
theorem Simplex.index_eq_iff {q : ℕ} (s : A.Simplex q) (x : V) (hx : x ∈ s.vertices)
    (i : Fin (q + 1)) : s.index x hx = i ↔ s.vertex i = x :=
  ⟨fun hi => hi ▸ s.vertex_index x hx,
    fun hi => s.vertex.injective ((s.vertex_index x hx).trans hi.symm)⟩

/-- The vertices of the face opposite to the `m`-th vertex of a simplex, in increasing order,
are the other vertices of the simplex in increasing order. -/
theorem Simplex.vertex_deleteVertex_apply {q : ℕ} (s : A.Simplex (q + 1)) (m : Fin (q + 2))
    (j : Fin (q + 1)) : (s.deleteVertex m).vertex j = s.vertex (m.succAbove j) :=
  orderEmbOfFin_erase s.vertices s.card_eq m (s.deleteVertex m).card_eq j

variable (e : V ≃ W) (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B)

omit [LinearOrder V] [LinearOrder W] in
include h in
/-- The inverse bijection carries the simplices of `B` exactly to the simplices of `A`. -/
theorem mem_iff_map_symm_mem (t : Finset W) : t ∈ B ↔ t.map e.symm.toEmbedding ∈ A := by
  have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl W :=
    Function.Embedding.ext fun x => e.apply_symm_apply x
  rw [h, map_map, hid, map_refl]

/-- The image of a simplex of `A` under a bijection of the vertex sets which carries the
simplices of `A` exactly to the simplices of `B`. -/
def Simplex.map {q : ℕ} (s : A.Simplex q) : B.Simplex q :=
  ⟨s.vertices.map e.toEmbedding, (h _).1 s.mem, by rw [card_map, s.card_eq]⟩

omit [LinearOrder V] [LinearOrder W] in
/-- The image of the image of a simplex under the inverse bijection is the simplex. -/
theorem Simplex.map_symm_map {q : ℕ} (s : A.Simplex q) :
    (s.map e h).map e.symm (mem_iff_map_symm_mem e h) = s := by
  refine Simplex.ext ?_
  change (s.vertices.map e.toEmbedding).map e.symm.toEmbedding = s.vertices
  have hid : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl V :=
    Function.Embedding.ext fun x => e.symm_apply_apply x
  rw [map_map, hid, map_refl]

/-- The permutation which takes the position of a vertex of a simplex `s`, in the increasing
list of the vertices of `s`, to the position of its image in the increasing list of the vertices
of the image of `s`. -/
def Simplex.vertexPerm {q : ℕ} (s : A.Simplex q) : Perm (Fin (q + 1)) where
  toFun i := (s.map e h).index (e (s.vertex i)) (mem_map_of_mem _ (s.vertex_mem i))
  invFun j := s.index (e.symm ((s.map e h).vertex j)) (by
    obtain ⟨x, hx, hxj⟩ := mem_map.1 ((s.map e h).vertex_mem j)
    rw [← hxj]
    exact (e.symm_apply_apply x).symm ▸ hx)
  left_inv i := (s.index_eq_iff _ _ i).2
    ((congrArg e.symm ((s.map e h).vertex_index _ _)).trans (e.symm_apply_apply _)).symm
  right_inv j := ((s.map e h).index_eq_iff _ _ j).2
    ((congrArg e (s.vertex_index _ _)).trans (e.apply_symm_apply _)).symm

/-- The vertex of the image of `s` at the position given by the permutation is the image of the
vertex of `s`. -/
theorem Simplex.vertex_map_vertexPerm {q : ℕ} (s : A.Simplex q) (i : Fin (q + 1)) :
    (s.map e h).vertex (s.vertexPerm e h i) = e (s.vertex i) :=
  (s.map e h).vertex_index _ _

/-- The image of the face of `s` opposite to its `i`-th vertex is the face of the image of `s`
opposite to the vertex at the position given by the permutation. -/
theorem Simplex.deleteVertex_map {q : ℕ} (s : A.Simplex (q + 1)) (i : Fin (q + 2)) :
    (s.map e h).deleteVertex (s.vertexPerm e h i) = (s.deleteVertex i).map e h := by
  refine Simplex.ext ?_
  change (s.vertices.map e.toEmbedding).erase ((s.map e h).vertex (s.vertexPerm e h i)) =
    (s.vertices.erase (s.vertex i)).map e.toEmbedding
  rw [Simplex.vertex_map_vertexPerm, map_erase]
  rfl

/-- The permutation of a simplex restricts to the permutations of its faces. -/
theorem Simplex.vertexPerm_succAbove {q : ℕ} (s : A.Simplex (q + 1)) (i : Fin (q + 2))
    (j : Fin (q + 1)) :
    s.vertexPerm e h (i.succAbove j) =
      (s.vertexPerm e h i).succAbove ((s.deleteVertex i).vertexPerm e h j) := by
  refine (s.map e h).vertex.injective ?_
  rw [Simplex.vertex_map_vertexPerm, ← Simplex.vertex_deleteVertex_apply,
    ← Simplex.vertex_deleteVertex_apply, ← Simplex.vertex_map_vertexPerm e h (s.deleteVertex i) j]
  exact congrArg (fun t : B.Simplex q => t.vertex ((s.deleteVertex i).vertexPerm e h j))
    (Simplex.deleteVertex_map e h s i).symm

/-- The sign of the permutation between the increasing list of the vertices of a simplex and
that of its image. -/
def Simplex.reorderSign {q : ℕ} (s : A.Simplex q) : ℤˣ :=
  Perm.sign (s.vertexPerm e h)

/-- The sign of a face is the sign of the simplex times `(-1) ^ (i + σ i)`, where the face is
opposite to the `i`-th vertex and `σ` is the permutation of the simplex. -/
theorem Simplex.reorderSign_deleteVertex {q : ℕ} (s : A.Simplex (q + 1)) (i : Fin (q + 2)) :
    (s.deleteVertex i).reorderSign e h =
      (-1) ^ ((i : ℕ) + (s.vertexPerm e h i : ℕ)) * s.reorderSign e h :=
  Perm.sign_eq_of_succAbove _ i _ (Simplex.vertexPerm_succAbove e h s i)

/-- The permutation of the image of a simplex, for the inverse bijection, is the inverse of the
permutation of the simplex. -/
theorem Simplex.vertexPerm_symm_map {q : ℕ} (s : A.Simplex q) :
    (s.map e h).vertexPerm e.symm (mem_iff_map_symm_mem e h) = (s.vertexPerm e h).symm := by
  ext j
  refine congrArg Fin.val ((Equiv.eq_symm_apply _).2 ((s.map e h).vertex.injective ?_))
  rw [Simplex.vertex_map_vertexPerm]
  have key := Simplex.vertex_map_vertexPerm e.symm (mem_iff_map_symm_mem e h) (s.map e h) j
  rw [← e.apply_symm_apply ((s.map e h).vertex j), ← key]
  exact congrArg (fun t : A.Simplex q => e (t.vertex
    ((s.map e h).vertexPerm e.symm (mem_iff_map_symm_mem e h) j))) (s.map_symm_map e h).symm

/-- The sign of the image of a simplex, for the inverse bijection, is the sign of the
simplex. -/
theorem Simplex.reorderSign_symm_map {q : ℕ} (s : A.Simplex q) :
    (s.map e h).reorderSign e.symm (mem_iff_map_symm_mem e h) = s.reorderSign e h := by
  rw [Simplex.reorderSign, Simplex.vertexPerm_symm_map, Perm.sign_symm]
  rfl

variable (R : Type v) [Ring R]

/-- The map on `q`-chains which sends a simplex to its image, multiplied by the sign of the
permutation between the increasing lists of their vertices. -/
noncomputable def reorderMap (q : ℕ) : (A.Simplex q →₀ R) →ₗ[R] (B.Simplex q →₀ R) :=
  Finsupp.linearCombination R fun s =>
    ((s.reorderSign e h : ℤˣ) : ℤ) • Finsupp.single (s.map e h) (1 : R)

/-- The map on chains sends a multiple of a simplex to the multiple of its image, with the
sign of the simplex. -/
theorem reorderMap_single (q : ℕ) (s : A.Simplex q) (r : R) :
    reorderMap e h R q (Finsupp.single s r) =
      ((s.reorderSign e h : ℤˣ) : ℤ) • Finsupp.single (s.map e h) r := by
  rw [reorderMap, Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- The maps on chains commute with the boundary maps. -/
theorem simplicialBoundaryMap_reorderMap (q : ℕ) (c : A.Simplex (q + 1) →₀ R) :
    simplicialBoundaryMap B R q (reorderMap e h R (q + 1) c) =
      reorderMap e h R q (simplicialBoundaryMap A R q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single s r =>
    have hd : ∀ (C : AbstractSimplicialComplex W) (t : C.Simplex (q + 1)),
        simplicialBoundaryMap C R q (Finsupp.single t r) =
          ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (t.deleteVertex m) r := by
      intro C t
      rw [simplicialBoundaryMap, Finsupp.linearCombination_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hd' : simplicialBoundaryMap A R q (Finsupp.single s r) =
        ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) r := by
      rw [simplicialBoundaryMap, Finsupp.linearCombination_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [reorderMap_single, map_zsmul, hd, hd', map_sum, Finset.smul_sum,
      ← Equiv.sum_comp (s.vertexPerm e h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, reorderMap_single, Simplex.deleteVertex_map, Simplex.reorderSign_deleteVertex,
      smul_smul, smul_smul]
    congr 1
    have h1 : ((-1 : ℤ) ^ (i : ℕ)) * ((-1) ^ (i : ℕ)) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_add,
      ← mul_assoc, ← mul_assoc, h1, one_mul, mul_comm]

/-- The maps on chains commute with the differentials of the simplicial chain complexes. -/
theorem d_reorderMap (n j : ℕ) (c : A.Simplex n →₀ R) :
    ((B.simplicialChainComplex R).d n j).hom (reorderMap e h R n c) =
      reorderMap e h R j (((A.simplicialChainComplex R).d n j).hom c) := by
  by_cases hnj : n = j + 1
  · subst hnj
    rw [d_hom_succ, d_hom_succ]
    exact simplicialBoundaryMap_reorderMap e h R j c
  · have hA : (A.simplicialChainComplex R).d n j = 0 :=
      (A.simplicialChainComplex R).shape n j fun hr => hnj hr.symm
    have hB : (B.simplicialChainComplex R).d n j = 0 :=
      (B.simplicialChainComplex R).shape n j fun hr => hnj hr.symm
    rw [hA, hB]
    exact (map_zero _).symm

/-- The map on chains of the inverse bijection is inverse to the map on chains. -/
theorem reorderMap_symm_reorderMap (q : ℕ) (c : A.Simplex q →₀ R) :
    reorderMap e.symm (mem_iff_map_symm_mem e h) R q (reorderMap e h R q c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single s r =>
    rw [reorderMap_single, map_zsmul, reorderMap_single, Simplex.reorderSign_symm_map,
      Simplex.map_symm_map, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]

/-- The linear equivalence on `q`-chains which sends a simplex to its image, multiplied by the
sign of the permutation between the increasing lists of their vertices. -/
noncomputable def reorderEquiv (q : ℕ) : (A.Simplex q →₀ R) ≃ₗ[R] (B.Simplex q →₀ R) :=
  LinearEquiv.ofLinearMap (reorderMap e h R q) (reorderMap e.symm (mem_iff_map_symm_mem e h) R q)
    (LinearMap.ext fun c => reorderMap_symm_reorderMap e.symm (mem_iff_map_symm_mem e h) R q c)
    (LinearMap.ext fun c => reorderMap_symm_reorderMap e h R q c)

/-- The coefficient of the image of a simplex `s` in the image of a chain is the coefficient
of `s` in the chain, multiplied by the sign of `s`. -/
theorem reorderMap_apply_map (q : ℕ) (c : A.Simplex q →₀ R) (s : A.Simplex q) :
    reorderMap e h R q c (s.map e h) = ((s.reorderSign e h : ℤˣ) : ℤ) • c s := by
  classical
  have hinj : ∀ t : A.Simplex q, t.map e h = s.map e h → t = s := fun t ht => by
    rw [← t.map_symm_map e h, ← s.map_symm_map e h, ht]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply, smul_zero]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂, smul_add]
  | single t r =>
    rw [reorderMap_single, Finsupp.smul_apply]
    by_cases hts : t = s
    · rw [hts, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (fun h' => hts (hinj t h'.symm)),
        Finsupp.single_eq_of_ne (fun h' => hts h'.symm), smul_zero, smul_zero]

omit [LinearOrder V] [LinearOrder W] in
/-- Every simplex of `B` is the image of a simplex of `A`. -/
theorem Simplex.exists_map_eq {q : ℕ} (t : B.Simplex q) : ∃ s : A.Simplex q, s.map e h = t :=
  ⟨t.map e.symm (mem_iff_map_symm_mem e h),
    t.map_symm_map e.symm (mem_iff_map_symm_mem e h)⟩

/-- The image of a chain has unit coefficients exactly when the chain has. -/
theorem isUnit_reorderMap_apply_iff (q : ℕ) (c : A.Simplex q →₀ ℤ) :
    (∀ t, IsUnit (reorderMap e h ℤ q c t)) ↔ ∀ s, IsUnit (c s) := by
  have key : ∀ s : A.Simplex q, IsUnit (reorderMap e h ℤ q c (s.map e h)) ↔ IsUnit (c s) := by
    intro s
    rw [reorderMap_apply_map, smul_eq_mul]
    exact Units.isUnit_units_mul _ _
  refine ⟨fun hc s => (key s).1 (hc _), fun hc t => ?_⟩
  obtain ⟨s, rfl⟩ := t.exists_map_eq e h
  exact (key s).2 (hc s)

/-- The image of a chain is killed by a differential exactly when the chain is. -/
theorem d_reorderMap_eq_zero_iff (n j : ℕ) (c : A.Simplex n →₀ R) :
    ((B.simplicialChainComplex R).d n j).hom (reorderMap e h R n c) = 0 ↔
      ((A.simplicialChainComplex R).d n j).hom c = 0 := by
  rw [d_reorderMap]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0]; exact map_zero _⟩
  exact (reorderMap_symm_reorderMap e h R j _).symm.trans
    ((congrArg (reorderMap e.symm (mem_iff_map_symm_mem e h) R j) h0).trans (map_zero _))

end AbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {V W : Type u} [LinearOrder V] [LinearOrder W] {A : AbstractSimplicialComplex V}
  {B : AbstractSimplicialComplex W} (e : V ≃ W)
  (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B) (R : Type v) [Ring R]

/-- The isomorphism between the simplicial chain complexes of two complexes induced by a
bijection of the vertex sets which carries the simplices of one exactly to the simplices of the
other: a simplex goes to its image, multiplied by the sign of the permutation between the
increasing lists of their vertices. -/
noncomputable def chainIsoOfEquiv : A.simplicialChainComplex R ≅ B.simplicialChainComplex R :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (reorderEquiv e h R n).toModuleIso)
    (fun n j _ => ModuleCat.hom_ext (LinearMap.ext fun c => d_reorderMap e h R n j c))

/-- The isomorphism of chain complexes is given on chains by the signed map of simplices. -/
theorem chainIsoOfEquiv_hom_f_apply (n : ℕ) (c : A.Simplex n →₀ R) :
    ((chainIsoOfEquiv e h R).hom.f n).hom c = reorderMap e h R n c :=
  rfl

end AbstractSimplicialComplex
