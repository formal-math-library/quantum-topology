/-
The markings of a simplex of families of singular manifolds as threads of members.
-/
import Canon.Lemmas.Topology.Conical.FamilyFibre
import Canon.Lemmas.Topology.Conical.FamilyVertices

/-!
# Threads of members

A marking of a simplex of families is a choice of a member at each vertex that the index maps
carry to one another, so it is determined by its member at the first vertex.  If the first edge
of a simplex keeps one member only and its target has no other, a marking at all later vertices
extends to a marking of the simplex.

## Main results

* `Topology.SnglrFam.index_eq_indexMap`, `Topology.SnglrFam.indexMap_trans`
* `Topology.SnglrFam.markThread`
* `Topology.SnglrFam.exists_marked_extension`, `Topology.SnglrFam.existsUnique_thread_of_first`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

variable {J : Type} [LinearOrder J]
  (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)

/-- The index map of a simplicial functor between two vertices. -/
def indexMap {a b : J} (h : a ≤ b) :
    Fin (σ.obj ⟨a⟩).card → Option (Fin (σ.obj ⟨b⟩).card) :=
  (CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor σ).map (homOfLE h)

variable {σ}

/-- Every morphism of the simplicial functor has the index map as its map of indices. -/
theorem index_eq_indexMap {a b : J} (h : a ≤ b) (e : SimplexCategoryᵒᵖ)
    (v : (CoherentNerve.Chains a b).obj e) :
    HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app e v) = indexMap σ h :=
  index_app_eq_orderFunctor_map h e v

/-- The index map from a vertex to itself is the identity. -/
theorem indexMap_self (a : J) (i : Fin (σ.obj ⟨a⟩).card) : indexMap σ (le_refl a) i = some i :=
  congrFun ((CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor σ).map_id a) i

/-- The index maps compose. -/
theorem indexMap_trans {a b c : J} (h : a ≤ b) (h' : b ≤ c) (i : Fin (σ.obj ⟨a⟩).card) :
    indexMap σ (h.trans h') i = (indexMap σ h i).bind (indexMap σ h') :=
  congrFun ((CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor σ).map_comp
    (homOfLE h) (homOfLE h')) i

/-- A choice of a member at every vertex that the index maps carry to one another. -/
def IsThread (o : ∀ a : J, Fin (σ.obj ⟨a⟩).card) : Prop :=
  ∀ ⦃a b : J⦄ (h : a ≤ b), indexMap σ h (o a) = some (o b)

variable {d : SimplexCategoryᵒᵖ} {σ : snglrTensorNerve.obj d}

/-- The marking of a thread. -/
def markThread (o : ∀ a, Fin (σ.obj ⟨a⟩).card) (ho : IsThread o) : snglrMarkedNerve.obj d where
  obj a := ⟨σ.obj a, o a.as⟩
  map a b :=
    { app := fun e => TypeCat.ofHom fun v => ⟨(σ.map a b).app e v,
        (congrFun (index_eq_indexMap
          (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)) e v) _).trans (ho _)⟩
      naturality := fun e e' θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
        exact NatTrans.naturality_apply (σ.map a b) θ v }
  map_id a := by
    ext e v
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_id a) e) v
  map_comp a b c := by
    ext e v
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_comp a b c) e) v

/-- Forgetting the marking of a thread gives back the simplicial functor. -/
theorem forget_markThread (o : ∀ a, Fin (σ.obj ⟨a⟩).card) (ho : IsThread o) :
    snglrMarkedNerve.forget.app d (markThread o ho) = σ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  refine (Category.comp_id _).trans ?_
  ext e v
  rfl

/-- A marking is that of a thread. -/
theorem exists_eq_markThread (S : snglrMarkedNerve.obj d)
    (h : snglrMarkedNerve.forget.app d S = σ) :
    ∃ (o : ∀ a, Fin (σ.obj ⟨a⟩).card) (ho : IsThread o), markThread o ho = S := by
  subst h
  refine ⟨fun a => (S.obj ⟨a⟩).idx, fun a b hab => ?_, marked_ext (fun v => rfl) ?_⟩
  · let w := CoherentNerve.Chains.edge a b hab (op ⦋0⦌)
    exact (congrFun (index_eq_indexMap (σ := snglrMarkedNerve.forget.app d S) hab _ w) _).symm.trans
      ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) w).2
  · exact forget_markThread _ _

/-- Markings of the same simplex with the same member at a vertex agree after it. -/
theorem IsThread.eq {o o' : ∀ a, Fin (σ.obj ⟨a⟩).card} (ho : IsThread o) (ho' : IsThread o')
    {a b} (h : a ≤ b) (e : o a = o' a) : o b = o' b :=
  Option.some_injective _ ((ho h).symm.trans ((congrArg (indexMap σ h) e).trans (ho' h)))

/-- The thread of a marking of a face is carried by the index maps of the simplex. -/
theorem indexMap_of_isThread_map {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k)
    {p : ∀ a, Fin ((snglrTensorNerve.map θ σ).obj ⟨a⟩).card}
    (hp : IsThread (σ := snglrTensorNerve.map θ σ) p) {a b : Fin (k.unop.len + 1)} (hab : a ≤ b) :
    indexMap σ (a := ⟨θ.unop.toOrderHom a⟩) (b := ⟨θ.unop.toOrderHom b⟩)
      (ULift.up_le.2 (θ.unop.toOrderHom.monotone hab)) (p (ULift.up a)) =
        some (p (ULift.up b)) := by
  refine Eq.trans ?_ (hp (a := ⟨a⟩) (b := ⟨b⟩) hab)
  let w := CoherentNerve.Chains.edge (J := ULift.{0} (Fin (k.unop.len + 1))) ⟨a⟩ ⟨b⟩ hab (op ⦋0⦌)
  refine Eq.trans ?_ (congrFun (index_eq_indexMap (σ := snglrTensorNerve.map θ σ) hab _ w) _)
  exact (congrFun (index_eq_indexMap (σ := σ) (a := ⟨θ.unop.toOrderHom a⟩)
    (b := ⟨θ.unop.toOrderHom b⟩) (ULift.up_le.2 (θ.unop.toOrderHom.monotone hab)) _
    (CoherentNerve.Chains.push θ.unop.toOrderHom.uliftMap w)) _).symm

/-! ### Extension to the first vertex -/

variable {n : ℕ}

/-- The thread out of a member at the first vertex that lives up to the last. -/
theorem exists_thread_of_last {σ : snglrTensorNerve _⦋n⦌} (j : Fin (σ.obj ⟨⟨0⟩⟩).card)
    (h : indexMap σ (a := ⟨0⟩) (b := ⟨Fin.last _⟩) (Fin.zero_le _) j ≠ none) :
    ∃ o, IsThread (σ := σ) o ∧ o ⟨0⟩ = j := by
  have key : ∀ a, ∃ l, indexMap σ (a := ⟨0⟩) (b := a) (Fin.zero_le _) j = some l := fun a => by
    rcases hl : indexMap σ (a := ⟨0⟩) (b := a) (Fin.zero_le _) j with _ | l
    · refine absurd ((indexMap_trans (σ := σ) (a := ⟨0⟩) (b := a) (c := ⟨Fin.last _⟩)
        (Fin.zero_le _) (Fin.le_last _) j).trans ?_) h
      exact congrArg (fun o => Option.bind o _) hl
    · exact ⟨l, rfl⟩
  choose o ho using key
  refine ⟨o, fun a b hab => ?_, ?_⟩
  · have := (indexMap_trans (σ := σ) (a := ⟨0⟩) (b := a) (c := b) (Fin.zero_le _) hab j).symm
    rw [ho a, Option.bind_some] at this
    exact this.trans (ho b)
  · exact Option.some_injective _ ((ho ⟨0⟩).symm.trans (indexMap_self (σ := σ) _ j))

variable {σ : snglrTensorNerve _⦋n + 2⦌}

/-- The first edge keeps the member `i` alone, and its target has no other. -/
structure KeepsOne (σ : snglrTensorNerve _⦋n + 2⦌) (i : Fin (σ.obj ⟨⟨0⟩⟩).card) : Prop where
  card : (σ.obj ⟨⟨1⟩⟩).card = 1
  index : ∀ j l, indexMap σ (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l ↔ j = i

/-- Markings of a simplex whose first edge keeps one member agree if they live at the vertices
after the first. -/
theorem KeepsOne.thread_eq {i} (hk : KeepsOne σ i)
    {o o' : ∀ a, Fin (σ.obj ⟨a⟩).card} (ho : IsThread o) (ho' : IsThread o') : o = o' := by
  have h₀ : ∀ {p : ∀ a, Fin (σ.obj ⟨a⟩).card}, IsThread p → p ⟨0⟩ = i := fun hp =>
    (hk.index _ _).1 (hp (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _))
  exact funext fun a => ho.eq ho' (Fin.zero_le a.down) ((h₀ ho).trans (h₀ ho').symm)

/-- A marking at all vertices after the first is the restriction of one of the simplex. -/
theorem exists_marked_extension {i} (hk : KeepsOne σ i) {k : SimplexCategoryᵒᵖ}
    (θ : op ⦋n + 2⦌ ⟶ k) (hθ : ∀ l : Fin (n + 3), l ≠ 0 → ∃ v, θ.unop.toOrderHom v = l)
    (S : snglrMarkedNerve.obj k)
    (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ σ) :
    ∃ (o : ∀ a, Fin (σ.obj ⟨a⟩).card) (ho : IsThread o),
      snglrMarkedNerve.map θ (markThread o ho) = S := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_markThread S hS
  let θ' := θ.unop.toOrderHom
  have hp' : ∀ {a b} (hab : a ≤ b), indexMap σ (a := ⟨θ' a⟩) (b := ⟨θ' b⟩)
      (ULift.up_le.2 (θ'.monotone hab)) (p (ULift.up a)) = some (p (ULift.up b)) :=
    fun hab => indexMap_of_isThread_map θ hp hab
  obtain ⟨u, hu⟩ := hθ 1 (by simp)
  obtain ⟨w, hw⟩ := hθ (Fin.last _) (by simp)
  have hu' : (ULift.up (θ' u) : ULift.{0} (Fin (n + 3))) = ⟨1⟩ := congrArg ULift.up hu
  have h1 : ∀ {a : ULift.{0} (Fin (n + 3))} (ha : a = ⟨1⟩) (q : Fin (σ.obj ⟨a⟩).card)
      (hle : (⟨0⟩ : ULift.{0} (Fin (n + 3))) ≤ a),
      ∃ j, indexMap σ hle j = some q ∧ j = i := by
    intro a ha q hle
    subst ha
    exact ⟨i, (hk.index i q).2 rfl, rfl⟩
  obtain ⟨j, hj, rfl⟩ := h1 hu' (p (ULift.up u)) (Fin.zero_le _)
  have huw : u ≤ w := by
    by_contra hne
    have h := θ'.monotone (not_le.1 hne).le
    rw [show θ' u = _ from hu, show θ' w = _ from hw] at h
    exact absurd (le_antisymm h (Fin.le_last _)).symm (by simp [Fin.ext_iff])
  have hlast : indexMap σ (a := ⟨0⟩) (b := ⟨θ' w⟩) (Fin.zero_le _) j = some (p (ULift.up w)) := by
    refine (indexMap_trans (σ := σ) (a := ⟨0⟩) (b := ⟨θ' u⟩) (c := ⟨θ' w⟩) (Fin.zero_le _)
      (ULift.up_le.2 (θ'.monotone huw)) j).trans ?_
    exact (congrArg (fun o => Option.bind o _) hj).trans (hp' huw)
  obtain ⟨o, ho, ho0⟩ := exists_thread_of_last (σ := σ) j (by
    have h2 : ∀ {b : ULift.{0} (Fin (n + 3))} (hb : (ULift.up (θ' w) : ULift.{0} _) = b)
        (hle : (⟨0⟩ : ULift.{0} (Fin (n + 3))) ≤ b), indexMap σ hle j ≠ none := by
      intro b hb hle
      subst hb
      rw [hlast]
      exact Option.some_ne_none _
    exact h2 (congrArg ULift.up hw) _)
  refine ⟨o, ho, marked_ext (fun v => ?_) ?_⟩
  · refine congrArg (Sigma.mk _) ?_
    show o ⟨θ' v.as.down⟩ = p (ULift.up v.as.down)
    rcases eq_or_ne (θ' v.as.down) 0 with h0 | h0
    · have h3 : ∀ {a : ULift.{0} (Fin (n + 3))} (ha : a = ⟨0⟩) (q : Fin (σ.obj ⟨a⟩).card)
          (hle : a ≤ (⟨θ' u⟩ : ULift.{0} (Fin (n + 3)))),
          indexMap σ hle q = some (p (ULift.up u)) → o a = q := by
        intro a ha q hle hq
        subst ha
        refine ho0.trans ?_
        have h4 : ∀ {c : ULift.{0} (Fin (n + 3))} (hc : c = ⟨1⟩)
            (hle : (⟨0⟩ : ULift.{0} (Fin (n + 3))) ≤ c) (l : Fin (σ.obj ⟨c⟩).card),
            indexMap σ hle q = some l → q = j := by
          intro c hc hle l hl
          subst hc
          exact (hk.index q l).1 hl
        exact (h4 hu' hle _ hq).symm
      have hvu : v.as.down ≤ u := by
        by_contra hne
        have h := θ'.monotone (not_le.1 hne).le
        rw [show θ' u = _ from hu, h0] at h
        exact absurd (le_antisymm h (Fin.zero_le _)) (by simp)
      exact h3 (congrArg ULift.up h0) _ (ULift.up_le.2 (θ'.monotone hvu)) (hp' hvu)
    · rcases le_total u v.as.down with huv | hvu
      · refine Option.some_injective _ ((ho (a := ⟨0⟩) (Fin.zero_le _)).symm.trans ?_)
        refine (congrArg _ ho0).trans ((indexMap_trans (σ := σ) (a := ⟨0⟩) (b := ⟨θ' u⟩)
          (c := ⟨θ' v.as.down⟩) (Fin.zero_le _) (ULift.up_le.2 (θ'.monotone huv)) j).trans ?_)
        exact (congrArg (fun o => Option.bind o _) hj).trans (hp' huv)
      · have he : θ' v.as.down = θ' u := by
          refine le_antisymm (θ'.monotone hvu) ?_
          rw [show θ' u = _ from hu]
          exact Fin.one_le_of_ne_zero h0
        have h5 : ∀ {a b : ULift.{0} (Fin (n + 3))} (hb : b = ⟨1⟩) (hab : a = b)
            (q : Fin (σ.obj ⟨a⟩).card), o a = q := by
          intro a b hb hab q
          subst hab hb
          exact Fin.ext (by have := hk.card; have := (o ⟨1⟩).2; have := q.2; omega)
        exact h5 hu' (congrArg ULift.up he) _
  · rw [NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markThread, forget_markThread]

/-- When the members that live up to the vertex `b` live up to the last, a marking of a face at the
first vertex and at `b` is the restriction of one of the simplex only. -/
theorem existsUnique_thread_of_first {σ : snglrTensorNerve _⦋n⦌} {k : SimplexCategoryᵒᵖ}
    (θ : op ⦋n⦌ ⟶ k) (h0 : θ.unop.toOrderHom 0 = 0) {b : Fin (n + 1)}
    (hb : ∃ v, θ.unop.toOrderHom v = b)
    (hσ : ∀ j, indexMap σ (a := ⟨0⟩) (b := ⟨b⟩) (Fin.zero_le _) j ≠ none →
      indexMap σ (a := ⟨0⟩) (b := ⟨Fin.last _⟩) (Fin.zero_le _) j ≠ none)
    (S : snglrMarkedNerve.obj k)
    (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ σ) :
    ∃! T : snglrMarkedNerve _⦋n⦌,
      snglrMarkedNerve.forget.app _ T = σ ∧ snglrMarkedNerve.map θ T = S := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_markThread S hS
  obtain ⟨v, hv⟩ := hb
  have hlive : ∀ {a c : ULift.{0} (Fin (n + 1))} (_ : a = ⟨0⟩) (_ : c = ⟨b⟩) (hac : a ≤ c)
      (q : Fin (σ.obj ⟨a⟩).card), indexMap σ hac q ≠ none →
        ∃ o, IsThread (σ := σ) o ∧ o a = q := by
    rintro a c rfl rfl hac q hq
    exact exists_thread_of_last q (hσ q hq)
  obtain ⟨o, ho, ho0⟩ := hlive (congrArg ULift.up h0) (congrArg ULift.up hv)
    (ULift.up_le.2 (θ.unop.toOrderHom.monotone (Fin.zero_le v))) (p (ULift.up 0))
    (by rw [indexMap_of_isThread_map θ hp (Fin.zero_le _)]; exact Option.some_ne_none _)
  refine ⟨markThread o ho, ⟨forget_markThread o ho, marked_ext (fun v => ?_) ?_⟩, ?_⟩
  · refine congrArg (Sigma.mk _) (Option.some_injective _ ?_)
    refine ((ho (ULift.up_le.2 (θ.unop.toOrderHom.monotone (Fin.zero_le v.as.down)))).symm.trans
      ?_).trans (indexMap_of_isThread_map θ hp (Fin.zero_le v.as.down))
    exact congrArg _ ho0
  · rw [NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markThread, forget_markThread]
  · rintro T ⟨hT, hTS⟩
    obtain ⟨o', ho', rfl⟩ := exists_eq_markThread T hT
    have e : o' ⟨θ.unop.toOrderHom 0⟩ = o ⟨θ.unop.toOrderHom 0⟩ :=
      (eq_of_heq (Sigma.mk.inj (congrArg
        (fun U : snglrMarkedNerve.obj k => U.obj ⟨⟨0⟩⟩) hTS)).2).trans ho0.symm
    obtain rfl : o' = o := funext fun a =>
      ho'.eq ho (le_of_eq_of_le (congrArg ULift.up h0) (Fin.zero_le a.down)) e
    rfl

end Topology.SnglrFam

end
