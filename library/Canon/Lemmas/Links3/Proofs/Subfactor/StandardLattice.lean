import Canon.Lemmas.SharedLemmasB.Proofs.PointedGraph
import Canon.Lemmas.SharedLemmasB.Proofs.StandardLattice
import Canon.Lemmas.LambdaLattice.StandardIso
import Canon.Other.Proofs.Subfactor.LatticeInvariants

/-!
# Standard λ-lattices, their principal graphs and finite depth

A standard λ-lattice `Canon.Subfactor.StandardLambdaLattice` carries its star-algebra with it and
asks that conditional expectations exist, while `StandardLambdaLattice 𝔄` is a lattice in a given
star-algebra `𝔄` with the conditional expectations as data. The two notions are the same, and so
are isomorphisms, principal graphs, their norms and finite depth.

## Main results

* `standardLatticeEquiv`: the lattices are the same.
* `isIsomorphic_iff`: isomorphic lattices are the same.
* `graphNorm_agreement`: the norm of a pointed graph is the same.
* `latticeGraph_agreement`: the principal graphs are the same.
* `hasFiniteDepth_iff`: the lattices of finite depth are the same.
-/

noncomputable section

open SharedLemmasB.StandardLattice

namespace Published3.Links.StandardLattice

/-- **Standard λ-lattices agree**: a standard λ-lattice `Canon.Subfactor.StandardLambdaLattice` is
a star-algebra together with a standard λ-lattice `StandardLambdaLattice` in it. The algebras
`A i j`, the trace and the Jones projections are kept, with `e (n + 1)` for the projection of
index `n`, and `λ` is the inverse square of the modulus. -/
def standardLatticeEquiv : Canon.Subfactor.StandardLambdaLattice ≃
    Σ' (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄),
      StandardLambdaLattice 𝔄 where
  toFun L := ⟨L.Alg, L.instRing, L.instStarRing, L.instAlgebra, L.instStarModule, ofOther L⟩
  invFun := fun ⟨_, _, _, _, _, A⟩ => A.toLambdaLattice.toOther A.isStandard
  left_inv L := toOther_ofOther L
  right_inv := fun ⟨𝔄, _, _, _, _, A⟩ => by
    have h : ofOther (A.toLambdaLattice.toOther A.isStandard) = A :=
      (existsUnique_toOther_eq (A.toLambdaLattice.toOther A.isStandard)).unique
        (toOther_ofOther _) rfl
    exact congrArg (fun B : StandardLambdaLattice 𝔄 =>
      (⟨𝔄, _, _, _, _, B⟩ : Σ' (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄)
        (_ : StarModule ℂ 𝔄), StandardLambdaLattice 𝔄)) h

variable (L L' : Canon.Subfactor.StandardLambdaLattice)

/-- **Isomorphisms of standard λ-lattices agree**: two lattices are isomorphic in the sense of
`Canon.Subfactor.StandardLambdaLattice.IsIsomorphic` exactly when there is an isomorphism
`StandardLambdaLattice.Iso` between them. -/
theorem isIsomorphic_iff : L.IsIsomorphic L' ↔ Nonempty ((ofOther L).Iso (ofOther L')) := by
  rw [StandardLambdaLattice.Iso.nonempty_iff_isomorphic]
  refine exists_congr fun φ => and_congr (forall_congr' fun i => forall_congr' fun j => ?_)
    (and_congr_left fun _ => ?_)
  · constructor
    · intro h x
      have h' : φ x ∈ (φ '' (L.alg i j : Set L.Alg)) ↔ x ∈ L.alg i j :=
        (EquivLike.injective φ).mem_set_image
      rw [h] at h'
      exact h'.symm
    · intro h
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (h x).1 hx
      · intro hy
        refine ⟨φ.symm y, (h _).2 ?_, φ.apply_symm_apply y⟩
        rw [φ.apply_symm_apply]
        exact hy
  · constructor
    · intro h
      rintro (_ | n)
      · exact map_zero φ
      · exact h n
    · exact fun h n => h (n + 1)

/-- **Graph norms agree**: the norm `Canon.Subfactor.PointedGraph.graphNorm` of a graph that
carries its type of vertices is the norm `PointedGraph.graphNorm` of the same graph on that
type. -/
theorem graphNorm_agreement (G : Canon.Subfactor.PointedGraph) :
    G.graphNorm = PointedGraph.graphNorm (V := G.V) ⟨G.mult, G.mult_comm, G.base⟩ :=
  (SharedLemmasB.graphNorm_pointedGraphEquiv G).symm

/-- The algebra `A 0 k` as the member `k` of the row `0`. -/
def toRow (k : ℕ) : L.alg 0 k →⋆ₐ[ℂ] L.row 0 k :=
  StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.zero_add k).ge)

/-- The two forms of the algebra `A 0 k` are the same. -/
theorem bijective_toRow (k : ℕ) : Function.Bijective (toRow L k) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun z : L.row 0 k => (z : L.Alg)) h),
    fun y => ⟨⟨y, L.alg_mono _ _ _ _ le_rfl (Nat.zero_add k).le y.2⟩, rfl⟩⟩

/-- The projections that give the vertices of the two principal graphs are the same. -/
theorem newProjection_iff {k : ℕ} (p : L.alg 0 k) :
    LambdaLattice.IsMinimalProjection ((ofOther L).alg 0 k) p.1 ∧
        p.1 ∉ (ofOther L).toLambdaLattice.basicIdeal k ↔
      Canon.Subfactor.IsMinimalProjection (toRow L k p) ∧
        toRow L k p ∉ Canon.Subfactor.basicIdeal (L.rowProj 0) k := by
  have : FiniteDimensional ℂ (L.alg 0 k) := L.finiteDimensional 0 k
  refine and_congr ?_ (not_congr ?_)
  · rw [Subfactor.isMinimalProjection_other_map_iff (toRow L k) (bijective_toRow L k)]
    exact Subfactor.isMinimalProjection_iff_other (L.alg 0 k) L.tr
      (fun x _ hx => L.tr_star_mul_self_pos x hx) p
  · refine (Subfactor.mem_basicIdeal_iff_other (fun k => L.alg 0 k) (ofOther L).e (L.rowProj 0)
      (toRow L) rfl (fun k => L.alg_mono _ _ _ _ k.zero_le le_rfl (L.proj_mem k))
      (bijective_toRow L) (fun k hk => Subtype.ext ?_) k p).symm
    exact congrArg L.proj (Nat.zero_add k).symm

/-- **Principal graphs of standard λ-lattices agree**: the principal graph of a standard λ-lattice,
which is `Canon.Subfactor.principalGraph` of the row of the algebras `A 0 k`, is the principal graph
`LambdaLattice.principalGraph`, by an isomorphism that keeps the depths of the vertices, the
distinguished vertex and the numbers of edges. -/
theorem latticeGraph_agreement :
    ∃ f : (ofOther L).toLambdaLattice.PrincipalVertex ≃ L.principalGraph.V,
      (∀ v, (f v).1 = v.1) ∧
      f (ofOther L).toLambdaLattice.principalGraph.base = L.principalGraph.base ∧
      ∀ v w, L.principalGraph.mult (f v) (f w) =
        (ofOther L).toLambdaLattice.principalGraph.adj v w := by
  let A := (ofOther L).toLambdaLattice
  let F : ∀ k, {p : L.Alg // LambdaLattice.IsMinimalProjection (A.alg 0 k) p ∧
      p ∉ A.basicIdeal k} ≃ Canon.Subfactor.NewProjection (L.rowProj 0) k := fun k =>
    Equiv.ofBijective (fun p => ⟨toRow L k ⟨p.1, p.2.1.1⟩, (newProjection_iff L _).1 p.2⟩)
      ⟨fun p q h => Subtype.ext (congrArg (fun z : Canon.Subfactor.NewProjection (L.rowProj 0) k =>
        (z.1 : L.Alg)) h), fun ⟨y, hy⟩ => by
          obtain ⟨x, rfl⟩ := (bijective_toRow L k).2 y
          exact ⟨⟨x.1, (newProjection_iff L x).2 hy⟩, rfl⟩⟩
  have hF : ∀ k p q, LambdaLattice.ProjectionEquiv (A.alg 0 k) p.1 q.1 ↔
      (Canon.Subfactor.equivalenceSetoid (L.rowProj 0) k).r (F k p) (F k q) := fun k p q => by
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨toRow L k ⟨v, hv⟩, Subtype.ext h1, Subtype.ext h2⟩
    · rintro ⟨v, h1, h2⟩
      obtain ⟨v, rfl⟩ := (bijective_toRow L k).2 v
      exact ⟨v.1, v.2, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  let f : A.PrincipalVertex ≃ L.principalGraph.V :=
    Equiv.sigmaCongrRight fun k => Quot.congr (F k) (hF k)
  have hcount : ∀ k (a b : L.alg 0 (k + 1)),
      Module.finrank ℂ (Canon.Subfactor.cornerSubspace (toRow L (k + 1) a) (toRow L (k + 1) b)) =
        Module.finrank ℂ (A.corner (k + 1) a.1 b.1) := fun k a b =>
    Subfactor.finrank_cornerSubspace_eq_corner (fun k => L.alg 0 k) (toRow L) (bijective_toRow L)
      (k + 1) a b
  have hup : ∀ v w (h : w.1 = v.1 + 1),
      Canon.Subfactor.upEdges (L.rowProj 0) (L.rowIncl 0) (f v) (f w) =
        Module.finrank ℂ (A.corner w.1 v.2.out.1 w.2.out.1) := by
    rintro ⟨k, a⟩ ⟨_, b⟩ rfl
    have ha : a.out.1 ∈ L.alg 0 (k + 1) :=
      L.alg_mono _ _ _ _ le_rfl k.le_succ a.out.2.1.1
    refine Eq.trans ?_ (hcount k ⟨a.out.1, ha⟩ ⟨b.out.1, b.out.2.1.1⟩)
    refine (dif_pos rfl).trans ?_
    conv_lhs => rw [← Quot.out_eq a, ← Quot.out_eq b]
    rfl
  refine ⟨f, fun _ => rfl, congrArg (Sigma.mk 0) (congrArg (Quot.mk _) rfl), fun v w => ?_⟩
  show Canon.Subfactor.upEdges _ _ (f v) (f w) + Canon.Subfactor.upEdges _ _ (f w) (f v) =
    if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0
  have h0 : ∀ v w, w.1 ≠ v.1 + 1 →
      Canon.Subfactor.upEdges (L.rowProj 0) (L.rowIncl 0) (f v) (f w) = 0 :=
    fun v w h => dif_neg h
  by_cases h1 : w.1 = v.1 + 1
  · rw [if_pos h1, hup v w h1, h0 w v (by omega), add_zero]
  by_cases h2 : v.1 = w.1 + 1
  · rw [if_neg h1, if_pos h2, hup w v h2, h0 v w h1, zero_add]
  · rw [if_neg h1, if_neg h2, h0 v w h1, h0 w v h2]

/-- **Finite depth agrees**: a standard λ-lattice has finite depth in the sense of
`Canon.Subfactor.StandardLambdaLattice.HasFiniteDepth` exactly when it has in the sense of
`LambdaLattice.HasFiniteDepth`. -/
theorem hasFiniteDepth_iff : L.HasFiniteDepth ↔ (ofOther L).toLambdaLattice.HasFiniteDepth := by
  obtain ⟨f, -⟩ := latticeGraph_agreement L
  exact f.finite_iff.symm

end Published3.Links.StandardLattice

end
