/-
The vertex terms and the locality of the terms of a Levin-Wen model with boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Site

/-!
# Vertex terms and locality

Every term is a sum of operators made of site operators.  A site away from a plaquette carries
the identity in each summand of the plaquette's operators, once the labels of an edge there are
summed over.

* `StringNet.SurfaceLattice.commute_vertexTerm_vertexTerm` and the like: the vertex terms
  commute with each other.
* `StringNet.SurfaceLattice.isIdempotentElem_vertexTerm`, `isIdempotentElem_boundaryVertexTerm`.
* `StringNet.SurfaceLattice.commute_vertexTerm_plaquetteTerm`,
  `commute_boundaryVertexTerm_plaquetteTerm`: they commute with the plaquette terms.
* `StringNet.SurfaceLattice.plaquetteLoop_mul_vertexTerm` and the like: a loop keeps to the
  states matched at the vertices of its plaquette.
* `StringNet.SurfaceLattice.isSupportedNear_plaquetteTerm`, `exists_isSupportedNear_term`:
  locality.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat

attribute [local instance] Classical.propDecidable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} {L : SurfaceLattice V W E}

section Slots

variable (gE : E → Module.End k (SimpleClass C → k)) (gW : W → Module.End k (SimpleClass M → k))
  (gV : ∀ v, Module.End k (L.BulkSite k C v)) (gB : ∀ w, Module.End k (L.BoundarySite k C M w))

/-- Linearity in the operator of one edge. -/
theorem sum_siteMap_edge {ι : Type*} (s : Finset ι) (e : E)
    (A : ι → Module.End k (SimpleClass C → k)) :
    ∑ i ∈ s, L.siteMap k C M (Function.update gE e (A i)) gW gV gB =
      L.siteMap k C M (Function.update gE e (∑ i ∈ s, A i)) gW gV gB := by
  refine (map_sum (AddMonoidHom.mk' (fun A => L.siteMap k C M (Function.update gE e A) gW gV gB)
    fun A B => ?_) A s).symm
  simp only [siteMap, PiTensorProduct.map_update_add, TensorProduct.map_add_left]
  rfl

/-- Linearity in the operator of one boundary edge. -/
theorem sum_siteMap_boundaryEdge {ι : Type*} (s : Finset ι) (w : W)
    (A : ι → Module.End k (SimpleClass M → k)) :
    ∑ i ∈ s, L.siteMap k C M gE (Function.update gW w (A i)) gV gB =
      L.siteMap k C M gE (Function.update gW w (∑ i ∈ s, A i)) gV gB := by
  refine (map_sum (AddMonoidHom.mk' (fun A => L.siteMap k C M gE (Function.update gW w A) gV gB)
    fun A B => ?_) A s).symm
  simp only [siteMap, PiTensorProduct.map_update_add, TensorProduct.map_add_left,
    TensorProduct.map_add_right]
  rfl

/-- A product vanishes when one edge carries zero. -/
theorem siteMap_eq_zero_of_edge {e : E} (h : gE e = 0) : L.siteMap k C M gE gW gV gB = 0 := by
  simpa [← h, Function.update_eq_self] using
    (sum_siteMap_edge (L := L) gE gW gV gB (∅ : Finset PUnit.{1}) e fun _ => 0).symm

/-- A product vanishes when one boundary edge carries zero. -/
theorem siteMap_eq_zero_of_boundaryEdge {w : W} (h : gW w = 0) :
    L.siteMap k C M gE gW gV gB = 0 := by
  simpa [← h, Function.update_eq_self] using
    (sum_siteMap_boundaryEdge (L := L) gE gW gV gB (∅ : Finset PUnit.{1}) w fun _ => 0).symm

variable {gE gW gV gB}

/-- An operator that is the identity at an edge commutes with the operators on that edge. -/
theorem commute_siteMap_edge {e : E} (h : gE e = 1) (A : Module.End k (SimpleClass C → k)) :
    Commute (L.siteMap k C M gE gW gV gB) (L.siteMap k C M (Function.update 1 e A) 1 1 1) :=
  commute_siteMap (fun e' => by rcases eq_or_ne e' e with rfl | he <;> simp [*])
    (fun _ => Commute.one_right _) (fun _ => Commute.one_right _) fun _ => Commute.one_right _

/-- An operator that is the identity at a boundary edge commutes with the operators on it. -/
theorem commute_siteMap_boundaryEdge {w : W} (h : gW w = 1)
    (A : Module.End k (SimpleClass M → k)) :
    Commute (L.siteMap k C M gE gW gV gB) (L.siteMap k C M 1 (Function.update 1 w A) 1 1) :=
  commute_siteMap (fun _ => Commute.one_right _)
    (fun w' => by rcases eq_or_ne w' w with rfl | he <;> simp [*])
    (fun _ => Commute.one_right _) fun _ => Commute.one_right _

/-- An operator that is the identity at a vertex commutes with the operators on it. -/
theorem commute_siteMap_vertex {v : V} (h : gV v = 1) (A : Module.End k (L.BulkSite k C v)) :
    Commute (L.siteMap k C M gE gW gV gB) (L.siteMap k C M 1 1 (Function.update 1 v A) 1) :=
  commute_siteMap (fun _ => Commute.one_right _) (fun _ => Commute.one_right _)
    (fun v' => by rcases eq_or_ne v' v with rfl | hv <;> simp [*]) fun _ => Commute.one_right _

/-- An operator that is the identity at a boundary vertex commutes with the operators on it. -/
theorem commute_siteMap_boundaryVertex {w : W} (h : gB w = 1)
    (A : Module.End k (L.BoundarySite k C M w)) :
    Commute (L.siteMap k C M gE gW gV gB) (L.siteMap k C M 1 1 1 (Function.update 1 w A)) :=
  commute_siteMap (fun _ => Commute.one_right _) (fun _ => Commute.one_right _)
    (fun _ => Commute.one_right _) fun w' => by rcases eq_or_ne w' w with rfl | hv <;> simp [*]

end Slots

section Sums

variable {X : Type*} [AddCommGroup X] [Module k X]

/-- A finite or finitely supported sum commutes with what its terms commute with. -/
theorem commute_finsum {ι : Type*} {f : ι → Module.End k X} {B : Module.End k X}
    (h : ∀ i, Commute (f i) B) : Commute (∑ᶠ i, f i) B :=
  finsum_induction (fun T => Commute T B) (Commute.zero_left B) (fun _ _ => Commute.add_left) h

end Sums

section Projections

variable {I : Type*} {φ : I → Type*} [∀ i, AddCommGroup (φ i)] [∀ i, Module k (φ i)]

/-- Keeping one component of a product. -/
theorem single_comp_proj_mul [DecidableEq I] (a b : I) :
    ((LinearMap.single k φ a).comp (LinearMap.proj a) : Module.End k (∀ i, φ i)) *
        (LinearMap.single k φ b).comp (LinearMap.proj b) =
      if a = b then (LinearMap.single k φ a).comp (LinearMap.proj a) else 0 := by
  refine LinearMap.ext fun x => ?_
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- The operators keeping one component commute. -/
theorem commute_single_comp_proj [DecidableEq I] (a b : I) :
    Commute ((LinearMap.single k φ a).comp (LinearMap.proj a) : Module.End k (∀ i, φ i))
      ((LinearMap.single k φ b).comp (LinearMap.proj b)) := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [Commute, SemiconjBy, single_comp_proj_mul, single_comp_proj_mul, if_neg h, if_neg h.symm]

/-- The operators keeping a label commute. -/
theorem commute_relabel {J : Type*} (a b : J) :
    Commute (relabel k a a : Module.End k (J → k)) (relabel k b b) := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [Commute, SemiconjBy, relabel_mul, relabel_mul, if_neg h, if_neg h.symm]

end Projections

section VertexTerms

/-- The vertex terms of two bulk vertices commute. -/
theorem commute_vertexTerm_vertexTerm (v v' : V) :
    Commute (L.vertexTerm k C M v) (L.vertexTerm k C M v') := by
  refine commute_finsum fun l => (commute_finsum fun l' => ?_).symm
  refine commute_siteMap (fun e => commute_relabel _ _) (fun _ => Commute.refl _) (fun u => ?_)
    fun _ => Commute.refl _
  rcases eq_or_ne u v with rfl | h
  · rcases eq_or_ne u v' with rfl | h'
    · simpa using commute_single_comp_proj _ _
    · simp [Function.update_of_ne h']
  · simp [Function.update_of_ne h]

/-- The vertex terms of two boundary vertices commute. -/
theorem commute_boundaryVertexTerm_boundaryVertexTerm (w w' : W) :
    Commute (L.boundaryVertexTerm k C M w) (L.boundaryVertexTerm k C M w') := by
  refine commute_finsum fun l => (commute_finsum fun l' => ?_).symm
  refine commute_siteMap (fun e => commute_relabel _ _) (fun _ => commute_relabel _ _)
    (fun _ => Commute.refl _) fun u => ?_
  rcases eq_or_ne u w with rfl | h
  · rcases eq_or_ne u w' with rfl | h'
    · simpa using commute_single_comp_proj _ _
    · simp [Function.update_of_ne h']
  · simp [Function.update_of_ne h]

/-- The terms of a bulk and of a boundary vertex commute. -/
theorem commute_vertexTerm_boundaryVertexTerm (v : V) (w : W) :
    Commute (L.vertexTerm k C M v) (L.boundaryVertexTerm k C M w) := by
  refine commute_finsum fun l => (commute_finsum fun l' => ?_).symm
  exact commute_siteMap (fun e => commute_relabel _ _) (fun _ => Commute.one_right _)
    (fun _ => Commute.one_left _) fun _ => Commute.one_right _

variable [Finite E] [Finite (SimpleClass C)]

/-- The term of a bulk vertex is idempotent. -/
theorem isIdempotentElem_vertexTerm (v : V) : IsIdempotentElem (L.vertexTerm k C M v) := by
  cases nonempty_fintype (E → SimpleClass C)
  rw [IsIdempotentElem, vertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [siteMap_mul]
    refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
    · exact funext fun e => (isIdempotentElem_relabel (l e)).eq
    · exact mul_one 1
    · rw [← Function.update_mul, one_mul]; simp [single_comp_proj_mul]
    · exact mul_one 1
  · intro l' _ h
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    rw [siteMap_mul]
    exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he])
  · simp

variable [Finite W] [Finite (SimpleClass M)]

/-- The term of a boundary vertex is idempotent. -/
theorem isIdempotentElem_boundaryVertexTerm (w : W) :
    IsIdempotentElem (L.boundaryVertexTerm k C M w) := by
  cases nonempty_fintype ((E → SimpleClass C) × (W → SimpleClass M))
  rw [IsIdempotentElem, boundaryVertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [siteMap_mul]
    refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
    · exact funext fun e => (isIdempotentElem_relabel (l.1 e)).eq
    · exact funext fun e => (isIdempotentElem_relabel (l.2 e)).eq
    · exact mul_one 1
    · rw [← Function.update_mul, one_mul]; simp [single_comp_proj_mul]
  · intro l' _ h
    rw [siteMap_mul]
    by_cases h₁ : l'.1 = l.1
    · obtain ⟨e, he⟩ := Function.ne_iff.1 fun h₂ => h (Prod.ext h₁ h₂)
      exact siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := e) (by simp [relabel_mul, he])
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h₁
      exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he])
  · simp

end VertexTerms

section Sides

variable (L)

/-- A plaquette on a side of an edge has a corner at each end. -/
theorem edgePos_eq_away {p : L.Plaquette} {e : E}
    (hV : ∀ v i, L.leg v i = e → ¬ L.OnPlaquette p v)
    (hB : ∀ w, L.boundaryLeg w = e → ¬ L.BoundaryOnPlaquette p w) : L.edgePos p e = .away := by
  have key : L.leftPlaquette e ≠ p ∧ L.rightPlaquette e ≠ p := by
    obtain ⟨⟨v, i⟩ | w, ⟨he, -⟩, -⟩ := L.existsUnique_end e true
    · have he' : L.leg v i = e := he
      have h := hV v i he'
      rw [L.onPlaquette_iff, not_or, not_or] at h
      subst he'
      obtain ⟨h1, h2, h3⟩ := h
      fin_cases i
      · exact ⟨h3, h2⟩
      · exact ⟨(L.leftPlaquette_leg_one v).trans_ne h3, h1⟩
      · exact ⟨fun h => h1 ((L.rightPlaquette_leg_one v).trans h),
          (L.rightPlaquette_leg_two v).trans_ne h2⟩
    · have he' : L.boundaryLeg w = e := he
      have h := hB w he'
      rw [L.boundaryOnPlaquette_iff, not_or] at h
      exact he' ▸ h
  exact Prod.ext (decide_eq_false key.1) (decide_eq_false key.2)

/-- A plaquette next to a boundary edge has a corner at each end. -/
theorem boundaryEdgePos_eq_away {p : L.Plaquette} {w : W} (h : ¬ L.BoundaryOnPlaquette p w) :
    L.boundaryEdgePos p w = false := by
  rw [L.boundaryOnPlaquette_iff, not_or] at h
  refine decide_eq_false fun hs => ?_
  cases hw : L.boundarySplit w
  · exact h.1 ((L.leftPlaquette_boundaryLeg w).trans (by simpa [sidePlaquette, hw] using hs))
  · exact h.2 ((L.rightPlaquette_boundaryLeg w).trans (by simpa [sidePlaquette, hw] using hs))

/-- The edges at a vertex away from a plaquette are away from it. -/
theorem edgePos_leg_eq_away {p : L.Plaquette} {v : V} (h : ¬ L.OnPlaquette p v) (i : Fin 3) :
    L.edgePos p (L.leg v i) = .away := by
  rw [L.onPlaquette_iff, not_or, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : L.leftPlaquette (L.leg v i) ≠ p ∧ L.rightPlaquette (L.leg v i) ≠ p := by
    fin_cases i
    · exact ⟨h3, h2⟩
    · exact ⟨(L.leftPlaquette_leg_one v).trans_ne h3, h1⟩
    · exact ⟨fun h => h1 ((L.rightPlaquette_leg_one v).trans h),
        (L.rightPlaquette_leg_two v).trans_ne h2⟩
  exact Prod.ext (decide_eq_false key.1) (decide_eq_false key.2)

/-- The bulk edge at a boundary vertex away from a plaquette is away from it. -/
theorem edgePos_boundaryLeg_eq_away {p : L.Plaquette} {w : W}
    (h : ¬ L.BoundaryOnPlaquette p w) : L.edgePos p (L.boundaryLeg w) = .away := by
  rw [L.boundaryOnPlaquette_iff, not_or] at h
  exact Prod.ext (decide_eq_false h.1) (decide_eq_false h.2)

/-- The incoming boundary edge at a boundary vertex away from a plaquette is away from it. -/
theorem boundaryEdgePos_symm_eq_away {p : L.Plaquette} {w : W}
    (h : ¬ L.BoundaryOnPlaquette p w) : L.boundaryEdgePos p (L.next.symm w) = false := by
  rw [L.boundaryOnPlaquette_iff, not_or] at h
  refine decide_eq_false fun hs => ?_
  cases hw : L.boundarySplit w
  · exact h.2 ((L.rightPlaquette_boundaryLeg w).trans (by simpa [sidePlaquette, hw] using hs))
  · exact h.1 ((L.leftPlaquette_boundaryLeg w).trans (by simpa [sidePlaquette, hw] using hs))

end Sides

section Support

variable {p : L.Plaquette}

/-- The operators supported near a plaquette contain zero. -/
theorem isSupportedNear_zero : L.IsSupportedNear k C M p 0 :=
  ⟨fun _ _ _ _ => Commute.zero_left _, fun _ _ _ _ => Commute.zero_left _,
    fun _ _ _ => Commute.zero_left _, fun _ _ _ => Commute.zero_left _⟩

/-- The operators supported near a plaquette are closed under sums. -/
theorem IsSupportedNear.add {T T' : Module.End k (L.Space k C M)}
    (h : L.IsSupportedNear k C M p T) (h' : L.IsSupportedNear k C M p T') :
    L.IsSupportedNear k C M p (T + T') :=
  ⟨fun e a b A => (h.1 e a b A).add_left (h'.1 e a b A),
    fun w a b A => (h.2.1 w a b A).add_left (h'.2.1 w a b A),
    fun v a A => (h.2.2.1 v a A).add_left (h'.2.2.1 v a A),
    fun w a A => (h.2.2.2 w a A).add_left (h'.2.2.2 w a A)⟩

/-- The operators supported near a plaquette are closed under multiples. -/
theorem IsSupportedNear.smul {T : Module.End k (L.Space k C M)}
    (h : L.IsSupportedNear k C M p T) (c : k) : L.IsSupportedNear k C M p (c • T) :=
  ⟨fun e a b A => (h.1 e a b A).smul_left c, fun w a b A => (h.2.1 w a b A).smul_left c,
    fun v a A => (h.2.2.1 v a A).smul_left c, fun w a A => (h.2.2.2 w a A).smul_left c⟩

/-- A summed bulk edge which no vertex operator of a summand sees carries the sum of its
operators. -/
theorem commute_sum_siteMap_edge {T : E → Type*} [Fintype E] [∀ e, Fintype (T e)]
    (φ : ∀ e, T e → Module.End k (SimpleClass C → k)) (gW : W → Module.End k (SimpleClass M → k))
    (F : (∀ e, T e) → ∀ v, Module.End k (L.BulkSite k C v))
    (F' : (∀ e, T e) → ∀ w, Module.End k (L.BoundarySite k C M w)) (e : E)
    (hφ : ∑ t, φ e t = 1) (hF : ∀ c t, F (Function.update c e t) = F c)
    (hF' : ∀ c t, F' (Function.update c e t) = F' c) (A : Module.End k (SimpleClass C → k)) :
    Commute (∑ c, L.siteMap k C M (fun e' => φ e' (c e')) gW (F c) (F' c))
      (L.siteMap k C M (Function.update 1 e A) 1 1 1) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt e T).symm, Fintype.sum_prod_type_right]
  refine Commute.sum_left _ _ _ fun rest _ => ?_
  rcases isEmpty_or_nonempty (T e) with h | ⟨⟨t₀⟩⟩
  · simp
  let c₀ := (Equiv.piSplitAt e T).symm (t₀, rest)
  have hc : ∀ t, (Equiv.piSplitAt e T).symm (t, rest) = Function.update c₀ e t := fun t => by
    funext e'
    rcases eq_or_ne e' e with rfl | he <;> simp [c₀, *]
  have hg : ∀ t, (fun e' => φ e' (Function.update c₀ e t e')) =
      Function.update (fun e' => φ e' (c₀ e')) e (φ e t) := fun t => by
    funext e'
    exact Function.apply_update (fun e' => φ e') c₀ e t e'
  simp only [hc, hg, hF, hF', sum_siteMap_edge, hφ]
  exact commute_siteMap_edge (Function.update_self _ _ _) A

/-- A summed boundary edge which no vertex operator of a summand sees carries the sum of its
operators. -/
theorem commute_sum_siteMap_boundaryEdge {T : W → Type*} [Fintype W] [∀ w, Fintype (T w)]
    (ψ : ∀ w, T w → Module.End k (SimpleClass M → k)) (gE : E → Module.End k (SimpleClass C → k))
    (gV : ∀ v, Module.End k (L.BulkSite k C v))
    (F' : (∀ w, T w) → ∀ w, Module.End k (L.BoundarySite k C M w)) (w : W)
    (hψ : ∑ t, ψ w t = 1) (hF' : ∀ c t, F' (Function.update c w t) = F' c)
    (A : Module.End k (SimpleClass M → k)) :
    Commute (∑ c, L.siteMap k C M gE (fun w' => ψ w' (c w')) gV (F' c))
      (L.siteMap k C M 1 (Function.update 1 w A) 1 1) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt w T).symm, Fintype.sum_prod_type_right]
  refine Commute.sum_left _ _ _ fun rest _ => ?_
  rcases isEmpty_or_nonempty (T w) with h | ⟨⟨t₀⟩⟩
  · simp
  let c₀ := (Equiv.piSplitAt w T).symm (t₀, rest)
  have hc : ∀ t, (Equiv.piSplitAt w T).symm (t, rest) = Function.update c₀ w t := fun t => by
    funext w'
    rcases eq_or_ne w' w with rfl | hw <;> simp [c₀, *]
  have hg : ∀ t, (fun w' => ψ w' (Function.update c₀ w t w')) =
      Function.update (fun w' => ψ w' (c₀ w')) w (ψ w t) := fun t => by
    funext w'
    exact Function.apply_update (fun w' => ψ w') c₀ w t w'
  simp only [hc, hg, hF', sum_siteMap_boundaryEdge, hψ]
  exact commute_siteMap_boundaryEdge (Function.update_self _ _ _) A

variable [Finite E] [Finite (SimpleClass C)]

/-- The term of a bulk vertex is supported near every plaquette it is on. -/
theorem isSupportedNear_vertexTerm {v : V} (hv : L.OnPlaquette p v) :
    L.IsSupportedNear k C M p (L.vertexTerm k C M v) := by
  cases nonempty_fintype E
  cases nonempty_fintype (SimpleClass C)
  refine ⟨fun e he _ A => ?_, fun w _ _ A => ?_, fun u hu A => ?_, fun w _ A => ?_⟩
  · rw [vertexTerm, finsum_eq_sum_of_fintype]
    refine commute_sum_siteMap_edge (T := fun _ => SimpleClass C) (fun _ y => relabel k y y) 1
      (fun l => Function.update 1 v ((LinearMap.single k _ fun i => l (L.leg v i)).comp
        (LinearMap.proj fun i => l (L.leg v i)))) (fun _ => 1) e sum_relabel (fun l y => ?_)
      (fun _ _ => rfl) A
    have hl : ∀ i, Function.update l e y (L.leg v i) = l (L.leg v i) := fun i =>
      Function.update_of_ne (fun h => he v i h hv) _ _
    rw [show (fun i => Function.update l e y (L.leg v i)) = fun i => l (L.leg v i) from funext hl]
  all_goals refine commute_finsum fun l => ?_
  · refine commute_siteMap_boundaryEdge ?_ A
    rfl
  · exact commute_siteMap_vertex (Function.update_of_ne (fun h => hu (by subst h; exact hv)) _ _) A
  · refine commute_siteMap_boundaryVertex ?_ A
    rfl

variable [Finite W] [Finite (SimpleClass M)]

/-- The term of a boundary vertex is supported near every plaquette it is on. -/
theorem isSupportedNear_boundaryVertexTerm {w : W} (hw : L.BoundaryOnPlaquette p w) :
    L.IsSupportedNear k C M p (L.boundaryVertexTerm k C M w) := by
  cases nonempty_fintype E
  cases nonempty_fintype W
  cases nonempty_fintype (SimpleClass C)
  cases nonempty_fintype (SimpleClass M)
  refine ⟨fun e _ he A => ?_, fun u hu hu' A => ?_, fun v _ A => ?_, fun u hu A => ?_⟩
  · rw [boundaryVertexTerm, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right]
    refine Commute.sum_left _ _ _ fun m _ => ?_
    refine commute_sum_siteMap_edge (T := fun _ => SimpleClass C) (fun _ y => relabel k y y)
      (fun w' => relabel k (m w') (m w')) (fun _ => 1)
      (fun l => Function.update 1 w ((LinearMap.single k _
          (l (L.boundaryLeg w), m (L.next.symm w), m w)).comp
        (LinearMap.proj (l (L.boundaryLeg w), m (L.next.symm w), m w)))) e sum_relabel
      (fun _ _ => rfl) (fun l y => ?_) A
    rw [Function.update_of_ne (fun h => he w h hw)]
  · rw [boundaryVertexTerm, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Commute.sum_left _ _ _ fun l _ => ?_
    refine commute_sum_siteMap_boundaryEdge (T := fun _ => SimpleClass M)
      (fun _ y => relabel k y y) (fun e' => relabel k (l e') (l e')) 1
      (fun m => Function.update 1 w ((LinearMap.single k _
          (l (L.boundaryLeg w), m (L.next.symm w), m w)).comp
        (LinearMap.proj (l (L.boundaryLeg w), m (L.next.symm w), m w)))) u sum_relabel
      (fun m y => ?_) A
    have h₁ : L.next.symm w ≠ u := fun h => hu' (by rwa [← h, Equiv.apply_symm_apply])
    have h₂ : w ≠ u := fun h => hu (h ▸ hw)
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
  all_goals refine commute_finsum fun l => ?_
  · refine commute_siteMap_vertex ?_ A
    rfl
  · exact commute_siteMap_boundaryVertex
      (Function.update_of_ne (fun h => hu (by subst h; exact hw)) _ _) A

end Support

section Matched

variable [Finite E] [Finite (SimpleClass C)]

/-- The two products of the term of a bulk vertex with an operator that changes labels. -/
theorem vertexTerm_mul_siteMap (v : V) (a a' : E → SimpleClass C)
    (gW : W → Module.End k (SimpleClass M → k)) (gV : ∀ u, Module.End k (L.BulkSite k C u))
    (gB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    L.vertexTerm k C M v * L.siteMap k C M (fun e => relabel k (a e) (a' e)) gW gV gB =
        L.siteMap k C M (fun e => relabel k (a e) (a' e)) gW (Function.update gV v
          ((LinearMap.single k _ fun i => a' (L.leg v i)).comp
            (LinearMap.proj fun i => a' (L.leg v i)) * gV v)) gB ∧
      L.siteMap k C M (fun e => relabel k (a e) (a' e)) gW gV gB * L.vertexTerm k C M v =
        L.siteMap k C M (fun e => relabel k (a e) (a' e)) gW (Function.update gV v
          (gV v * (LinearMap.single k _ fun i => a (L.leg v i)).comp
            (LinearMap.proj fun i => a (L.leg v i)))) gB := by
  cases nonempty_fintype (E → SimpleClass C)
  rw [vertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum]
  constructor
  · rw [Finset.sum_eq_single a']
    · rw [siteMap_mul]
      refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
      · exact funext fun e => by simp [relabel_mul]
      · exact one_mul _
      · exact funext fun u => by rcases eq_or_ne u v with rfl | hu <;> simp [*]
      · exact one_mul _
    · intro l _ h
      obtain ⟨e, he⟩ := Function.ne_iff.1 h
      rw [siteMap_mul]
      exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, Ne.symm he])
    · simp
  · rw [Finset.sum_eq_single a]
    · rw [siteMap_mul]
      refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
      · exact funext fun e => by simp [relabel_mul]
      · exact mul_one _
      · exact funext fun u => by rcases eq_or_ne u v with rfl | hu <;> simp [*]
      · exact mul_one _
    · intro l _ h
      obtain ⟨e, he⟩ := Function.ne_iff.1 h
      rw [siteMap_mul]
      exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he])
    · simp

variable [Finite W] [Finite (SimpleClass M)]

/-- The two products of the term of a boundary vertex with an operator that changes labels. -/
theorem boundaryVertexTerm_mul_siteMap (w : W) (a a' : E → SimpleClass C)
    (b b' : W → SimpleClass M) (gV : ∀ u, Module.End k (L.BulkSite k C u))
    (gB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    L.boundaryVertexTerm k C M w * L.siteMap k C M (fun e => relabel k (a e) (a' e))
          (fun u => relabel k (b u) (b' u)) gV gB =
        L.siteMap k C M (fun e => relabel k (a e) (a' e)) (fun u => relabel k (b u) (b' u)) gV
          (Function.update gB w
            ((LinearMap.single k _ (a' (L.boundaryLeg w), b' (L.next.symm w), b' w)).comp
              (LinearMap.proj (a' (L.boundaryLeg w), b' (L.next.symm w), b' w)) * gB w)) ∧
      L.siteMap k C M (fun e => relabel k (a e) (a' e)) (fun u => relabel k (b u) (b' u)) gV gB *
          L.boundaryVertexTerm k C M w =
        L.siteMap k C M (fun e => relabel k (a e) (a' e)) (fun u => relabel k (b u) (b' u)) gV
          (Function.update gB w
            (gB w * (LinearMap.single k _ (a (L.boundaryLeg w), b (L.next.symm w), b w)).comp
              (LinearMap.proj (a (L.boundaryLeg w), b (L.next.symm w), b w)))) := by
  cases nonempty_fintype ((E → SimpleClass C) × (W → SimpleClass M))
  rw [boundaryVertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum]
  constructor
  · rw [Finset.sum_eq_single (a', b')]
    · rw [siteMap_mul]
      refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
      · exact funext fun e => by simp [relabel_mul]
      · exact funext fun e => by simp [relabel_mul]
      · exact one_mul _
      · exact funext fun u => by rcases eq_or_ne u w with rfl | hu <;> simp [*]
    · intro l _ h
      rw [siteMap_mul]
      by_cases h₁ : l.1 = a'
      · obtain ⟨e, he⟩ := Function.ne_iff.1 fun h₂ => h (Prod.ext h₁ h₂)
        exact siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := e)
          (by simp [relabel_mul, Ne.symm he])
      · obtain ⟨e, he⟩ := Function.ne_iff.1 h₁
        exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, Ne.symm he])
    · simp
  · rw [Finset.sum_eq_single (a, b)]
    · rw [siteMap_mul]
      refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
      · exact funext fun e => by simp [relabel_mul]
      · exact funext fun e => by simp [relabel_mul]
      · exact mul_one _
      · exact funext fun u => by rcases eq_or_ne u w with rfl | hu <;> simp [*]
    · intro l _ h
      rw [siteMap_mul]
      by_cases h₁ : l.1 = a
      · obtain ⟨e, he⟩ := Function.ne_iff.1 fun h₂ => h (Prod.ext h₁ h₂)
        exact siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := e) (by simp [relabel_mul, he])
      · obtain ⟨e, he⟩ := Function.ne_iff.1 h₁
        exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he])
    · simp

end Matched

section Loops

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [IsModuleCategory k C M] [IsAlgClosed k] [IsSemisimple M]
  (p : L.Plaquette) (s : C)

/-- An old and a new label of a bulk edge with a vector of its resolution. -/
abbrev EdgeChoice (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] [IsAlgClosed k] (p : L.Plaquette)
    (s : C) (e : E) :=
  Σ y : SimpleClass C × SimpleClass C, Fin (edgeResolution k s y.1 y.2 (L.edgePos p e)).length

/-- An old and a new label of a boundary edge with a vector of its resolution. -/
abbrev BoundaryEdgeChoice (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsAlgClosed k]
    [IsSemisimple M] (p : L.Plaquette) (s : C) (w : W) :=
  Σ y : SimpleClass M × SimpleClass M,
    Fin (boundaryEdgeResolution k s y.1 y.2 (L.boundaryEdgePos p w)).length

/-- A loop inserted and resolved at a bulk vertex, for choices at its three edges. -/
def loopSiteMap (v : V) (x : ∀ i, EdgeChoice k p s (L.leg v i)) :
    Module.End k (L.BulkSite k C v) :=
  LinearMap.single k _ (fun i => (x i).1.2) ∘ₗ
    bulkLoopMap k (L.split v) s (L.edgePos p (L.leg v 0)) (L.edgePos p (L.leg v 1))
      (L.edgePos p (L.leg v 2))
      ((edgeResolution k s _ _ _).get (x 0).2) ((edgeResolution k s _ _ _).get (x 1).2)
      ((edgeResolution k s _ _ _).get (x 2).2) ∘ₗ
    LinearMap.proj fun i => (x i).1.1

/-- The operator of a bulk vertex in a summand of a loop. -/
def loopSite (c : ∀ e, EdgeChoice k p s e) (v : V) : Module.End k (L.BulkSite k C v) :=
  if L.OnPlaquette p v then loopSiteMap p s v fun i => c (L.leg v i) else 1

/-- The operator of a boundary vertex in a summand of a loop. -/
def loopBoundarySite (c : ∀ e, EdgeChoice k p s e) (d : ∀ w, BoundaryEdgeChoice k M p s w)
    (w : W) : Module.End k (L.BoundarySite k C M w) :=
  if L.BoundaryOnPlaquette p w then
    LinearMap.single k _
        ((c (L.boundaryLeg w)).1.2, (d (L.next.symm w)).1.2, (d w).1.2) ∘ₗ
      boundaryLoopMap k (L.boundarySplit w) s (L.edgePos p (L.boundaryLeg w))
        (L.boundaryEdgePos p (L.next.symm w)) (L.boundaryEdgePos p w)
        ((edgeResolution k s _ _ _).get (c (L.boundaryLeg w)).2)
        ((boundaryEdgeResolution k s _ _ _).get (d (L.next.symm w)).2)
        ((boundaryEdgeResolution k s _ _ _).get (d w).2) ∘ₗ
      LinearMap.proj ((c (L.boundaryLeg w)).1.1, (d (L.next.symm w)).1.1, (d w).1.1)
  else 1

variable [Finite (SimpleClass M)]

/-- A property of the summands closed under sums holds for a loop. -/
theorem plaquetteLoop_induction (P : Module.End k (L.Space k C M) → Prop) (h0 : P 0)
    (hadd : ∀ S T, P S → P T → P (S + T))
    (h : ∀ (c : ∀ e, EdgeChoice k p s e) (d : ∀ w, BoundaryEdgeChoice k M p s w),
      P (L.siteMap k C M (fun e => relabel k (c e).1.1 (c e).1.2)
        (fun w => relabel k (d w).1.1 (d w).1.2) (loopSite p s c) (loopBoundarySite p s c d))) :
    P (L.plaquetteLoop k C M p s) :=
  finsum_induction P h0 hadd fun l => finsum_induction P h0 hadd fun l' =>
    finsum_induction P h0 hadd fun r =>
      h (fun e => ⟨(l.1 e, l'.1 e), r.1 e⟩) (fun w => ⟨(l.2 w, l'.2 w), r.2 w⟩)

/-- An edge away from the loop keeps its label. -/
theorem edgeChoice_eq_of_away {e : E} (c : EdgeChoice k p s e)
    (h : L.edgePos p e = .away) : c.1.2 = c.1.1 := by
  obtain ⟨⟨y, y'⟩, r⟩ := c
  have hr : 0 < (edgeResolution k s y y' (L.edgePos p e)).length := Fin.pos r
  rw [h] at hr
  by_contra hne
  simp [edgeResolution, hne] at hr

omit [Finite (SimpleClass M)] in
/-- A boundary edge away from the loop keeps its label. -/
theorem boundaryEdgeChoice_eq_of_away {w : W} (d : BoundaryEdgeChoice k M p s w)
    (h : L.boundaryEdgePos p w = false) : d.1.2 = d.1.1 := by
  obtain ⟨⟨y, y'⟩, r⟩ := d
  have hr : 0 < (boundaryEdgeResolution k s y y' (L.boundaryEdgePos p w)).length := Fin.pos r
  rw [h] at hr
  by_contra hne
  simp [boundaryEdgeResolution, hne] at hr

section Finite

variable [Fintype E] [Fintype W] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- A loop as a sum over the choices at the edges. -/
theorem plaquetteLoop_eq_sum :
    L.plaquetteLoop k C M p s = ∑ c : ∀ e, EdgeChoice k p s e,
      ∑ d : ∀ w, BoundaryEdgeChoice k M p s w,
        L.siteMap k C M (fun e => relabel k (c e).1.1 (c e).1.2)
          (fun w => relabel k (d w).1.1 (d w).1.2) (loopSite p s c)
          (loopBoundarySite p s c d) := by
  simp only [plaquetteLoop, finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  simp only [← Fintype.sum_sigma']
  let φ : (Σ l : ((E → SimpleClass C) × (W → SimpleClass M)) ×
        ((E → SimpleClass C) × (W → SimpleClass M)),
        (∀ e, Fin (edgeResolution k s (l.1.1 e) (l.2.1 e) (L.edgePos p e)).length) ×
          ∀ w, Fin
            (boundaryEdgeResolution k s (l.1.2 w) (l.2.2 w) (L.boundaryEdgePos p w)).length) ≃
      Σ _ : ∀ e, EdgeChoice k p s e, ∀ w, BoundaryEdgeChoice k M p s w :=
    { toFun := fun x => ⟨fun e => ⟨(x.1.1.1 e, x.1.2.1 e), x.2.1 e⟩,
        fun w => ⟨(x.1.1.2 w, x.1.2.2 w), x.2.2 w⟩⟩
      invFun := fun y => ⟨((fun e => (y.1 e).1.1, fun w => (y.2 w).1.1),
        (fun e => (y.1 e).1.2, fun w => (y.2 w).1.2)), (fun e => (y.1 e).2, fun w => (y.2 w).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv (M := Module.End k (L.Space k C M)) φ _ _ fun _ => ?_
  rfl

omit [Fintype E] [Fintype W] in
/-- The labels of an edge away from the loop sum to the identity. -/
theorem sum_edgeChoice {e : E} (h : L.edgePos p e = .away) :
    ∑ t : EdgeChoice k p s e, (relabel k t.1.1 t.1.2 : Module.End k (SimpleClass C → k)) = 1 := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, ← sum_relabel]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
    simp [edgeResolution]
  · intro y' _ hy
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
    simp [edgeResolution, hy]
  · simp

omit [Fintype E] [Fintype W] [Fintype (SimpleClass C)] [Finite (SimpleClass M)] in
/-- The labels of a boundary edge away from the loop sum to the identity. -/
theorem sum_boundaryEdgeChoice {w : W} (h : L.boundaryEdgePos p w = false) :
    ∑ t : BoundaryEdgeChoice k M p s w,
      (relabel k t.1.1 t.1.2 : Module.End k (SimpleClass M → k)) = 1 := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, ← sum_relabel]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
    simp [boundaryEdgeResolution]
  · intro y' _ hy
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
    simp [boundaryEdgeResolution, hy]
  · simp

end Finite

/-- A loop is supported near its plaquette. -/
theorem isSupportedNear_plaquetteLoop [Finite E] [Finite W] [Finite (SimpleClass C)] :
    L.IsSupportedNear k C M p (L.plaquetteLoop k C M p s) := by
  cases nonempty_fintype E
  cases nonempty_fintype W
  cases nonempty_fintype (SimpleClass C)
  cases nonempty_fintype (SimpleClass M)
  refine ⟨fun e hV hB A => ?_, fun w h h' A => ?_, fun v hv A => ?_, fun w hw A => ?_⟩
  · rw [plaquetteLoop_eq_sum, Finset.sum_comm]
    refine Commute.sum_left _ _ _ fun d _ => ?_
    refine commute_sum_siteMap_edge (L := L) (M := M) (T := EdgeChoice k p s)
      (fun _ t => relabel k t.1.1 t.1.2) (fun u => relabel k (d u).1.1 (d u).1.2) (loopSite p s)
      (fun c => loopBoundarySite p s c d) e (sum_edgeChoice p s (L.edgePos_eq_away hV hB))
      (fun c t => funext fun v => ?_) (fun c t => funext fun w => ?_) A
    · unfold loopSite
      split_ifs with hv
      · rw [show (fun i => Function.update c e t (L.leg v i)) = fun i => c (L.leg v i) from
          funext fun i => Function.update_of_ne (fun h => hV v i h hv) _ _]
      · rfl
    · unfold loopBoundarySite
      split_ifs with hw
      · rw [Function.update_of_ne fun h => hB w h hw]
      · rfl
  · rw [plaquetteLoop_eq_sum]
    refine Commute.sum_left _ _ _ fun c _ => ?_
    refine commute_sum_siteMap_boundaryEdge (L := L) (T := BoundaryEdgeChoice k M p s)
      (fun _ t => relabel k t.1.1 t.1.2) (fun e => relabel k (c e).1.1 (c e).1.2) (loopSite p s c)
      (loopBoundarySite p s c) w
      (sum_boundaryEdgeChoice p s (L.boundaryEdgePos_eq_away h)) (fun d t => funext fun u => ?_) A
    unfold loopBoundarySite
    split_ifs with hu
    · have h₁ : L.next.symm u ≠ w := fun e => h' (by rwa [← e, Equiv.apply_symm_apply])
      have h₂ : u ≠ w := fun e => h (e ▸ hu)
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
    · rfl
  · exact plaquetteLoop_induction p s (fun T => Commute T _) (Commute.zero_left _)
      (fun _ _ => Commute.add_left) fun c d => commute_siteMap_vertex (if_neg hv) A
  · exact plaquetteLoop_induction p s (fun T => Commute T _) (Commute.zero_left _)
      (fun _ _ => Commute.add_left) fun c d => commute_siteMap_boundaryVertex (if_neg hw) A

/-- **A plaquette term is supported near its plaquette.** -/
theorem isSupportedNear_plaquetteTerm [IsSpherical C] [Finite E] [Finite W]
    [Finite (SimpleClass C)] : L.IsSupportedNear k C M p (L.plaquetteTerm k C M p) := by
  rw [plaquetteTerm]
  refine IsSupportedNear.smul ?_ _
  exact finsum_induction (fun T => L.IsSupportedNear k C M p T)
    (isSupportedNear_zero (p := p)) (fun _ _ h h' => IsSupportedNear.add h h')
    fun i => IsSupportedNear.smul (isSupportedNear_plaquetteLoop p i.out) _

/-- **Every term is supported near a plaquette.** -/
theorem exists_isSupportedNear_term [IsSpherical C] [Finite E] [Finite W]
    [Finite (SimpleClass C)] (i : V ⊕ W ⊕ L.Plaquette) :
    ∃ q, L.IsSupportedNear k C M q (L.term k C M i) := by
  rcases i with v | w | q
  · exact ⟨_, isSupportedNear_vertexTerm ⟨0, rfl⟩⟩
  · exact ⟨_, isSupportedNear_boundaryVertexTerm ⟨true, rfl⟩⟩
  · exact ⟨q, isSupportedNear_plaquetteTerm q⟩

variable [Finite E] [Finite (SimpleClass C)]

/-- A loop keeps to the states matched at the bulk vertices of its plaquette. -/
theorem plaquetteLoop_mul_vertexTerm {v : V} (hv : L.OnPlaquette p v) :
    L.plaquetteLoop k C M p s * L.vertexTerm k C M v = L.plaquetteLoop k C M p s := by
  refine plaquetteLoop_induction p s (fun T => T * L.vertexTerm k C M v = T) (zero_mul _)
    (fun S T hS hT => by rw [add_mul, hS, hT]) fun c d => ?_
  rw [(vertexTerm_mul_siteMap v (fun e => (c e).1.1) (fun e => (c e).1.2) _ _ _).2]
  congr 1
  refine Function.update_eq_self_iff.2 ?_
  simp only [loopSite, loopSiteMap, if_pos hv]
  exact LinearMap.ext fun x => by simp

/-- The states a loop gives are matched at the bulk vertices of its plaquette. -/
theorem vertexTerm_mul_plaquetteLoop {v : V} (hv : L.OnPlaquette p v) :
    L.vertexTerm k C M v * L.plaquetteLoop k C M p s = L.plaquetteLoop k C M p s := by
  refine plaquetteLoop_induction p s (fun T => L.vertexTerm k C M v * T = T) (mul_zero _)
    (fun S T hS hT => by rw [mul_add, hS, hT]) fun c d => ?_
  rw [(vertexTerm_mul_siteMap v (fun e => (c e).1.1) (fun e => (c e).1.2) _ _ _).1]
  congr 1
  refine Function.update_eq_self_iff.2 ?_
  simp only [loopSite, loopSiteMap, if_pos hv]
  exact LinearMap.ext fun x => by simp

/-- A loop commutes with the terms of the bulk vertices. -/
theorem commute_vertexTerm_plaquetteLoop (v : V) :
    Commute (L.vertexTerm k C M v) (L.plaquetteLoop k C M p s) := by
  by_cases hv : L.OnPlaquette p v
  · exact (vertexTerm_mul_plaquetteLoop p s hv).trans (plaquetteLoop_mul_vertexTerm p s hv).symm
  · refine plaquetteLoop_induction p s (Commute _) (Commute.zero_right _)
      (fun _ _ => Commute.add_right) fun c d => ?_
    obtain ⟨h₁, h₂⟩ :=
      vertexTerm_mul_siteMap v (fun e => (c e).1.1) (fun e => (c e).1.2)
        (fun w => relabel k (d w).1.1 (d w).1.2) (loopSite p s c) (loopBoundarySite p s c d)
    rw [Commute, SemiconjBy, h₁, h₂]
    have he : (fun i => (c (L.leg v i)).1.2) = fun i => (c (L.leg v i)).1.1 := funext fun i =>
      edgeChoice_eq_of_away p s (c (L.leg v i)) (L.edgePos_leg_eq_away hv i)
    rw [he, show loopSite p s c v = 1 from if_neg hv, mul_one, one_mul]

/-- **The term of a bulk vertex commutes with the plaquette terms.** -/
theorem commute_vertexTerm_plaquetteTerm [IsSpherical C] (v : V) :
    Commute (L.vertexTerm k C M v) (L.plaquetteTerm k C M p) :=
  ((commute_finsum fun i =>
    ((commute_vertexTerm_plaquetteLoop p i.out v).smul_right _).symm).symm).smul_right _

variable [Finite W]

/-- A loop keeps to the states matched at the boundary vertices of its plaquette. -/
theorem plaquetteLoop_mul_boundaryVertexTerm {w : W} (hw : L.BoundaryOnPlaquette p w) :
    L.plaquetteLoop k C M p s * L.boundaryVertexTerm k C M w = L.plaquetteLoop k C M p s := by
  refine plaquetteLoop_induction p s (fun T => T * L.boundaryVertexTerm k C M w = T) (zero_mul _)
    (fun S T hS hT => by rw [add_mul, hS, hT]) fun c d => ?_
  rw [(boundaryVertexTerm_mul_siteMap w (fun e => (c e).1.1) (fun e => (c e).1.2)
    (fun u => (d u).1.1) (fun u => (d u).1.2) _ _).2]
  congr 1
  refine Function.update_eq_self_iff.2 ?_
  simp only [loopBoundarySite, if_pos hw]
  exact LinearMap.ext fun x => by simp

/-- The states a loop gives are matched at the boundary vertices of its plaquette. -/
theorem boundaryVertexTerm_mul_plaquetteLoop {w : W} (hw : L.BoundaryOnPlaquette p w) :
    L.boundaryVertexTerm k C M w * L.plaquetteLoop k C M p s = L.plaquetteLoop k C M p s := by
  refine plaquetteLoop_induction p s (fun T => L.boundaryVertexTerm k C M w * T = T) (mul_zero _)
    (fun S T hS hT => by rw [mul_add, hS, hT]) fun c d => ?_
  rw [(boundaryVertexTerm_mul_siteMap w (fun e => (c e).1.1) (fun e => (c e).1.2)
    (fun u => (d u).1.1) (fun u => (d u).1.2) _ _).1]
  congr 1
  refine Function.update_eq_self_iff.2 ?_
  simp only [loopBoundarySite, if_pos hw]
  exact LinearMap.ext fun x => by simp

/-- A loop commutes with the terms of the boundary vertices. -/
theorem commute_boundaryVertexTerm_plaquetteLoop (w : W) :
    Commute (L.boundaryVertexTerm k C M w) (L.plaquetteLoop k C M p s) := by
  by_cases hw : L.BoundaryOnPlaquette p w
  · exact (boundaryVertexTerm_mul_plaquetteLoop p s hw).trans
      (plaquetteLoop_mul_boundaryVertexTerm p s hw).symm
  · refine plaquetteLoop_induction p s (Commute _) (Commute.zero_right _)
      (fun _ _ => Commute.add_right) fun c d => ?_
    obtain ⟨h₁, h₂⟩ := boundaryVertexTerm_mul_siteMap w (fun e => (c e).1.1) (fun e => (c e).1.2)
      (fun u => (d u).1.1) (fun u => (d u).1.2) (loopSite p s c) (loopBoundarySite p s c d)
    rw [Commute, SemiconjBy, h₁, h₂]
    rw [edgeChoice_eq_of_away p s (c (L.boundaryLeg w)) (L.edgePos_boundaryLeg_eq_away hw),
      boundaryEdgeChoice_eq_of_away p s (d w) (L.boundaryEdgePos_eq_away hw),
      boundaryEdgeChoice_eq_of_away p s (d (L.next.symm w)) (L.boundaryEdgePos_symm_eq_away hw),
      show loopBoundarySite p s c d w = 1 from if_neg hw, mul_one, one_mul]

/-- **The term of a boundary vertex commutes with the plaquette terms.** -/
theorem commute_boundaryVertexTerm_plaquetteTerm [IsSpherical C] (w : W) :
    Commute (L.boundaryVertexTerm k C M w) (L.plaquetteTerm k C M p) :=
  ((commute_finsum fun i =>
    ((commute_boundaryVertexTerm_plaquetteLoop p i.out w).smul_right _).symm).symm).smul_right _

end Loops

end StringNet.SurfaceLattice
