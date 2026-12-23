/-
Sums over trivalent graphs with named slots and over isomorphism classes.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The namings of a trivalent graph

The permutations of the slots of `m` vertices that come from a permutation of the vertices act on
the trivalent graphs with these slots.  Their number is `m! 6^m`, the orbits are the isomorphism
classes, and the stabiliser of a graph is its group of automorphisms.  So a sum over the graphs
with named slots, divided by the number of namings, is the sum over the isomorphism classes with
the weights `1 / |Aut Γ|`.  For graphs with legs on a circle or a line see `Jacobi.NamingOrbits`.

## Main definitions

* `FurtherNotions.GraphNamings.renamings m`: the permutations of the slots.
* `FurtherNotions.GraphNamings.IsIsomorphic D D'`: the graphs `D` and `D'` are isomorphic.
* `FurtherNotions.GraphNamings.automorphismCount D`: the number of automorphisms of a graph.
* `FurtherNotions.GraphNamings.IsListOfClasses S`: the set `S` holds one graph of each isomorphism class
  of connected graphs.

## Main results

* `FurtherNotions.GraphNamings.card_renamings`: the number of namings.
* `FurtherNotions.GraphNamings.exists_isListOfClasses`: there is a list of the isomorphism classes.
* `FurtherNotions.GraphNamings.finsum_div_namingCount`: the sum over the isomorphism classes.
-/

open Jacobi Jacobi.Diagram
open scoped Nat

noncomputable section

namespace FurtherNotions.GraphNamings

/-- A sum over an invariant set of a finite group action, divided by the order of the group, is the
sum over representatives of the orbits, each divided by the order of its stabiliser. -/
theorem finsum_div_card {G X : Type*} [Group G] [Finite G] [MulAction G X] {T : Set X}
    {S : Finset X} (hST : ∀ y ∈ S, ∀ g : G, g • y ∈ T)
    (hS : ∀ x ∈ T, ∃! y, y ∈ S ∧ ∃ g : G, g • y = x) {f : X → ℝ}
    (hf : ∀ y ∈ S, ∀ g : G, f (g • y) = f y) :
    (Nat.card G : ℝ)⁻¹ * ∑ᶠ x ∈ T, f x = ∑ y ∈ S, f y / Nat.card (MulAction.stabilizer G y) := by
  classical
  have hT : T = ⋃ y ∈ (S : Set X), MulAction.orbit G y := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨y, hy, g, hg⟩ => hg ▸ hST y hy g⟩
    obtain ⟨y, ⟨hy, g, hg⟩, -⟩ := hS x hx
    exact ⟨y, hy, g, hg⟩
  have hfin : ∀ y : X, (MulAction.orbit G y).Finite := fun y => Set.finite_range _
  have hdisj : (S : Set X).PairwiseDisjoint fun y => MulAction.orbit G y := by
    intro y hy z hz hne
    refine Set.disjoint_left.2 fun x ⟨g, hg⟩ ⟨k, hk⟩ => hne ?_
    exact (hS x (hg ▸ hST y hy g)).unique ⟨hy, g, hg⟩ ⟨hz, k, hk⟩
  rw [hT, finsum_mem_biUnion hdisj S.finite_toSet fun y _ => hfin y, finsum_mem_coe_finset,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have horb : ∑ᶠ x ∈ MulAction.orbit G y, f x = Nat.card (MulAction.orbit G y) * f y := by
    rw [finsum_mem_congr rfl fun x (hx : x ∈ MulAction.orbit G y) => show f x = f y by
      obtain ⟨g, rfl⟩ := hx
      exact hf y hy g]
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin y), Finset.sum_const, nsmul_eq_mul,
      Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin y)]
  have hcard : (Nat.card G : ℝ) =
      Nat.card (MulAction.orbit G y) * Nat.card (MulAction.stabilizer G y) := by
    rw [← Nat.cast_mul, ← Nat.card_prod]
    exact congrArg _ (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G y)).symm
  have h1 : (Nat.card (MulAction.stabilizer G y) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have h2 : (Nat.card (MulAction.orbit G y) : ℝ) ≠ 0 := by
    have := (hfin y).to_subtype
    have : Nonempty (MulAction.orbit G y) := ⟨⟨y, MulAction.mem_orbit_self y⟩⟩
    exact_mod_cast Nat.card_pos.ne'
  rw [horb, hcard]
  field_simp

variable {m : ℕ}

variable (m) in
/-- The permutations of the slots of `m` vertices that come from a permutation of the vertices. -/
def renamings : Subgroup (Equiv.Perm (Fin m × Fin 3)) where
  carrier := {e | ∃ σ : Equiv.Perm (Fin m), ∀ h, (e h).1 = σ h.1}
  mul_mem' := fun {e f} ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ * τ, fun h => by simp [hσ, hτ]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := fun {e} ⟨σ, hσ⟩ => ⟨σ⁻¹, fun h => by
    rw [Equiv.Perm.eq_inv_iff_eq, ← hσ]; simp⟩

/-- The permutation of the slots that permutes the slots at each vertex and then the vertices. -/
def slotRenaming (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin m × Fin 3) :=
  (σ.prodCongr (Equiv.refl _)) * Equiv.prodCongrRight τ

/-- The image of a slot: the image of its vertex, with the permuted place at the vertex. -/
@[simp]
theorem slotRenaming_apply (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin 3))
    (h : Fin m × Fin 3) : slotRenaming σ τ h = (σ h.1, τ h.1 h.2) := rfl

/-- A permutation of the slots comes from a permutation of the vertices exactly if it permutes the
slots at each vertex and then the vertices. -/
theorem mem_renamings_iff {e : Equiv.Perm (Fin m × Fin 3)} :
    e ∈ renamings m ↔ ∃ σ τ, slotRenaming σ τ = e := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hinj : ∀ v, Function.Injective fun i => (e (v, i)).2 := fun v i j hij => by
      have := e.injective (Prod.ext ((hσ (v, i)).trans (hσ (v, j)).symm) hij)
      exact congrArg Prod.snd this
    refine ⟨σ, fun v => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj v)), ?_⟩
    ext1 h
    exact Prod.ext (hσ h).symm rfl
  · rintro ⟨σ, τ, rfl⟩
    exact ⟨σ, fun _ => rfl⟩

/-- There are `m! 6^m` of them. -/
theorem card_renamings : Nat.card (renamings m) = m ! * 6 ^ m := by
  have hb : Function.Bijective fun p : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 3)) =>
      (⟨slotRenaming p.1 p.2, mem_renamings_iff.2 ⟨_, _, rfl⟩⟩ : renamings m) := by
    refine ⟨fun p p' h => ?_, fun ⟨e, he⟩ => ?_⟩
    · have h' := fun v i => congrArg (fun e : renamings m => e.1 (v, i)) h
      simp only [slotRenaming_apply, Prod.mk.injEq] at h'
      exact Prod.ext (Equiv.ext fun v => (h' v 0).1) (funext fun v => Equiv.ext fun i => (h' v i).2)
    · obtain ⟨σ, τ, rfl⟩ := mem_renamings_iff.1 he
      exact ⟨(σ, τ), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb)]
  simp [Fintype.card_perm, Nat.factorial]

/-! ### The action on the graphs -/

/-- The graph with renamed slots. -/
def rename (e : Equiv.Perm (Fin m × Fin 3)) (D : Diagram (Fin m) Empty) : Diagram (Fin m) Empty :=
  D.conj (e.sumCongr (Equiv.refl Empty))

/-- In the renamed graph, the images of the two slots of an edge are the slots of an edge. -/
theorem slotPair_rename (e : Equiv.Perm (Fin m × Fin 3)) (D : Diagram (Fin m) Empty)
    (h : Fin m × Fin 3) : (rename e D).slotPair (e h) = e (D.slotPair h) := by
  have hp := D.map_pair_apply (e.sumCongr (Equiv.refl Empty)) (Sum.inl h)
  rw [Vacuum.pair_inl] at hp
  exact Sum.inl_injective ((Vacuum.pair_inl (rename e D) (e h)).symm.trans hp)

/-- A graph is the renamed graph `D` exactly if the edges of `D` are carried to its edges. -/
theorem rename_eq_iff {e : Equiv.Perm (Fin m × Fin 3)} {D D' : Diagram (Fin m) Empty} :
    rename e D = D' ↔ ∀ h, D'.slotPair (e h) = e (D.slotPair h) := by
  refine ⟨fun h a => h ▸ slotPair_rename e D a, fun h => Vacuum.ext_slotPair fun a => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective a
  rw [slotPair_rename, h]

/-- The identity renames nothing. -/
theorem rename_one (D : Diagram (Fin m) Empty) : rename 1 D = D :=
  rename_eq_iff.2 fun _ => rfl

/-- To rename by a product is to rename by the two factors in turn. -/
theorem rename_mul (e e' : Equiv.Perm (Fin m × Fin 3)) (D : Diagram (Fin m) Empty) :
    rename (e * e') D = rename e (rename e' D) :=
  rename_eq_iff.2 fun h => by
    rw [Equiv.Perm.mul_apply, slotPair_rename, slotPair_rename, Equiv.Perm.mul_apply]

/-- The graphs `D` and `D'` are isomorphic: a permutation of the vertices and of the slots at each
vertex carries the edges of `D` to those of `D'`. -/
def IsIsomorphic (D D' : Diagram (Fin m) Empty) : Prop :=
  ∃ e ∈ renamings m, ∀ h, D'.slotPair (e h) = e (D.slotPair h)

variable {D D' : Diagram (Fin m) Empty}

/-- Isomorphism is symmetric. -/
theorem IsIsomorphic.symm (h : IsIsomorphic D D') : IsIsomorphic D' D := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e⁻¹, inv_mem he, fun k => ?_⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  simp [h]

/-- A graph isomorphic to a connected graph is connected. -/
theorem IsIsomorphic.connected (h : IsIsomorphic D D') (hD : D.Connected) : D'.Connected := by
  obtain ⟨e, ⟨σ, hσ⟩, he⟩ := h
  refine ⟨hD.1.map fun a => Sum.inl (σ (a.elim id Empty.elim)), ?_⟩
  have hpair : ∀ x, D'.pair (Sum.map e id x) = Sum.map e id (D.pair x) := by
    rintro (x | x)
    · rw [Vacuum.pair_inl, Sum.map_inl, Vacuum.pair_inl, he]
      rfl
    · exact x.elim
  rintro (v | v) (w | w)
  · have h := Linked.map (E := D') (Sum.map e id) hpair (fun x y hxy => ?_)
      (hD.2 (Sum.inl (σ.symm v)) (Sum.inl (σ.symm w))) (Sum.inl (σ.symm v, 0))
      (Sum.inl (σ.symm w, 0)) rfl rfl
    · simpa [vertexOf, hσ] using h
    · rcases x with x | x
      · rcases y with y | y
        · have : x.1 = y.1 := Sum.inl_injective hxy
          simp only [Sum.map_inl, vertexOf, hσ, this]
          exact Linked.refl _ _
        · exact y.elim
      · exact x.elim
  all_goals exact Empty.elim ‹_›

/-- A graph isomorphic to a graph without self-loop has no self-loop. -/
theorem IsIsomorphic.hasNoLoop (h : IsIsomorphic D D') (hD : D.HasNoLoop) : D'.HasNoLoop := by
  obtain ⟨e, ⟨σ, hσ⟩, he⟩ := h
  refine (Vacuum.isLoopFree_iff D').2 fun k => ?_
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [he, hσ, hσ]
  exact σ.injective.ne ((Vacuum.isLoopFree_iff D).1 hD k)

/-- The number of automorphisms of the graph `D`: the permutations of its slots that carry vertices
to vertices and edges to edges. -/
def automorphismCount (D : Diagram (Fin m) Empty) : ℕ :=
  Nat.card {e : Equiv.Perm (Fin m × Fin 3) // e ∈ renamings m ∧
    ∀ h, D.slotPair (e h) = e (D.slotPair h)}

/-- The set `S` holds one graph of each isomorphism class of connected graphs. -/
def IsListOfClasses (S : Finset (Diagram (Fin m) Empty)) : Prop :=
  (∀ D ∈ S, D.Connected) ∧
    ∀ D : Diagram (Fin m) Empty, D.Connected → ∃! D₀, D₀ ∈ S ∧ IsIsomorphic D₀ D

/-- There is such a set. -/
theorem exists_isListOfClasses (m : ℕ) :
    ∃ S : Finset (Diagram (Fin m) Empty), IsListOfClasses S := by
  classical
  have hrefl : ∀ D : Diagram (Fin m) Empty, IsIsomorphic D D := fun D =>
    ⟨1, one_mem _, fun _ => rfl⟩
  have htrans : ∀ {D D' D'' : Diagram (Fin m) Empty}, IsIsomorphic D D' → IsIsomorphic D' D'' →
      IsIsomorphic D D'' := fun ⟨e, he, h⟩ ⟨e', he', h'⟩ =>
    ⟨e' * e, mul_mem he' he, fun k => by simp [h, h']⟩
  let s : Setoid (Diagram (Fin m) Empty) := ⟨IsIsomorphic, hrefl, IsIsomorphic.symm, htrans⟩
  have := Vacuum.finite_diagram m
  let T := (Set.toFinite {D : Diagram (Fin m) Empty | D.Connected}).toFinset
  have hout : ∀ D : Diagram (Fin m) Empty, IsIsomorphic (Quotient.mk s D).out D := fun D =>
    Quotient.exact (s := s) (Quotient.out_eq _)
  refine ⟨T.image fun D => (Quotient.mk s D).out, fun D hD => ?_, fun D hc =>
    ⟨(Quotient.mk s D).out, ⟨Finset.mem_image_of_mem _ (by simp [T, hc]), hout D⟩, ?_⟩⟩
  · obtain ⟨D', hD', rfl⟩ := Finset.mem_image.1 hD
    exact (hout D').symm.connected (by simpa [T] using hD')
  · rintro D' ⟨hD', h⟩
    obtain ⟨D'', -, rfl⟩ := Finset.mem_image.1 hD'
    exact congrArg Quotient.out (Quotient.sound (s := s) (htrans (hout D'').symm h))

/-- **The sum over the isomorphism classes.**  A sum over the connected graphs with named slots,
divided by the number of namings, is the sum over the isomorphism classes with the weights
`1 / |Aut Γ|`, for a function that is the same at isomorphic graphs. -/
theorem finsum_div_namingCount {l : ℕ} {S : Finset (Diagram (Fin (2 * l)) Empty)}
    (hS : IsListOfClasses S) {f : Diagram (Fin (2 * l)) Empty → ℝ}
    (hf : ∀ D ∈ S, ∀ D', IsIsomorphic D D' → f D' = f D) :
    (namingCount l : ℝ)⁻¹ * ∑ᶠ D ∈ {D : Diagram (Fin (2 * l)) Empty | D.Connected}, f D =
      ∑ D ∈ S, f D / automorphismCount D := by
  let act : MulAction (Equiv.Perm (Fin (2 * l) × Fin 3)) (Diagram (Fin (2 * l)) Empty) :=
    { smul := rename, one_smul := rename_one, mul_smul := rename_mul }
  have hiso : ∀ D D', IsIsomorphic D D' ↔ ∃ e : renamings (2 * l), e • D = D' := fun D D' =>
    ⟨fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, rename_eq_iff.2 h⟩, fun ⟨e, h⟩ => ⟨e, e.2, rename_eq_iff.1 h⟩⟩
  have h := finsum_div_card (G := renamings (2 * l))
    (T := {D : Diagram (Fin (2 * l)) Empty | D.Connected}) (S := S) (f := f)
    (fun D hD e => ((hiso D _).2 ⟨e, rfl⟩).connected (hS.1 D hD))
    (fun D hD => by simpa only [hiso] using hS.2 D hD)
    fun D hD e => hf D hD _ ((hiso _ _).2 ⟨e, rfl⟩)
  rw [card_renamings] at h
  refine h.trans (Finset.sum_congr rfl fun D _ => congrArg (fun n : ℕ => f D / n) ?_)
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun e => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ renamings (2 * l)) fun e =>
      ∀ h, D.slotPair (e h) = e (D.slotPair h)))
  exact MulAction.mem_stabilizer_iff.trans rename_eq_iff

end FurtherNotions.GraphNamings

end
