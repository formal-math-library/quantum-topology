import Canon.Lemmas.StableMappingClass.Acyclic.Chains
import Canon.Published3.SimplicialComplex.OrderedChains

/-!
# Chains on tuples of vertices

The proofs of homological stability compute the homology of a simplicial complex with integral
combinations of lists of vertices.  These are the official ordered chains.  A complex is given there
by the set of all its faces, and the empty set is one of them.

## Main results

* `Published3.Links.TupleChains.cone_eq`
* `Published3.Links.TupleChains.bdList_eq`
* `Published3.Links.TupleChains.bd_eq`
* `Published3.Links.TupleChains.chainMap_eq`
* `Published3.Links.TupleChains.chainsOn_eq`
* `Published3.Links.TupleChains.acyclic_iff`
-/

namespace Published3.Links.TupleChains

open StableMappingClass

variable {V W : Type*}

/-- **The cone** of a chain is the official one. -/
theorem cone_eq (a : V) : Acyclic.cone a = OrderedChain.cone a := rfl

/-- **The chain map** of a map of vertices is the official one. -/
theorem chainMap_eq (f : V → W) : Acyclic.chainMap f = OrderedChain.map f := rfl

/-- **The boundary of a list**, which a proof defines by recursion, is the official boundary. -/
theorem bdList_eq (l : List V) :
    Acyclic.bdList l = OrderedChain.boundary V (Finsupp.single l 1) := by
  rw [OrderedChain.boundary, Finsupp.linearCombination_single, one_smul]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Acyclic.bdList, ih, List.length_cons, Finset.sum_range_succ', map_sum, add_comm,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, Acyclic.cone_single, List.eraseIdx_cons_succ, pow_succ, mul_neg_one, neg_smul]

/-- **The boundary operators** agree. -/
theorem bd_eq : Acyclic.bd = OrderedChain.boundary V :=
  Acyclic.hom_ext fun l => by rw [Acyclic.bd_single, one_smul, bdList_eq]

/-- A set of finite sets that is closed under subsets and contains the empty set consists of the
empty set and the faces of a simplicial complex. -/
theorem exists_eq_insert {K : Set (Finset V)} (hK : IsLowerSet K) (h : ∅ ∈ K) :
    ∃ L : PreAbstractSimplicialComplex V, K = insert ∅ L.faces := by
  refine ⟨⟨{s ∈ K | s.Nonempty}, fun s hs => ⟨hs.2, fun t hts ht => ⟨hK hts hs.1, ht⟩⟩⟩, ?_⟩
  ext s
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [h]
  · simp [hs, hs.ne_empty]

variable [DecidableEq V] (K : PreAbstractSimplicialComplex V)

/-- **The chains** of a complex on lists of `k` vertices are the official ones. -/
theorem chainsOn_eq (k : ℕ) :
    Acyclic.chainsOn (insert ∅ K.faces) k = OrderedChain.chains K k := by
  refine congrArg (Finsupp.supported ℤ ℤ) (Set.ext fun l => and_congr_right fun _ => ?_)
  constructor
  · rintro (h | h)
    · exact Or.inl (List.toFinset_eq_empty_iff l |>.1 h)
    · exact Or.inr ⟨_, h, fun v => List.mem_toFinset.2⟩
  · rintro (rfl | ⟨s, hs, h⟩)
    · exact Or.inl rfl
    · obtain hl | hl := l.toFinset.eq_empty_or_nonempty
      · exact Or.inl hl
      · exact Or.inr ((K.isRelLowerSet_faces hs).2 (fun v hv => h v (List.mem_toFinset.1 hv)) hl)

/-- **Acyclicity** to the length `m` is official acyclicity up to degree `m - 2`. -/
theorem acyclic_iff (m : ℕ) :
    Acyclic (insert ∅ K.faces) m ↔ OrderedChain.IsAcyclic K ((m : ℤ) - 2) := by
  simp only [StableMappingClass.Acyclic, OrderedChain.IsAcyclic, chainsOn_eq, bd_eq]
  exact forall_congr' fun k => imp_congr_left (by omega)

end Published3.Links.TupleChains
