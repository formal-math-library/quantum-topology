/-
Isomorphisms of marked graphs of groups and the choices they lie in.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedGraph
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ChoiceCode

/-!
# Isomorphisms and choices

Two marked graphs of groups are numbered by codes, and a table lists the members of the
isomorphisms of their vertices.  An absorbing vertex has one dart, to a vertex that is not
absorbing, and every invertible matrix is realised there.  Every isomorphism that keeps parities
lies in a choice whose system is solvable, and every choice with a solvable system contains one.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedGraph.HasNumbers`,
  `LowDimensionalTopology.GraphSystems.MarkedGraph.IsTable`, `LowDimensionalTopology.GraphSystems.MarkedGraph.InChoice`.

## Main results

* `LowDimensionalTopology.GraphSystems.MarkedGraph.exists_choice`,
  `LowDimensionalTopology.GraphSystems.MarkedGraph.exists_inChoice`.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Computability Computability.IntegerSystem LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.GraphSystems

universe u

/-- The entries of a matrix. -/
def entries (M : Matrix (Fin 2) (Fin 2) ℤ) : Constants :=
  ((M 0 0, M 0 1), (M 1 0, M 1 1))

/-- A matrix has its entries. -/
theorem const_entries (M : Matrix (Fin 2) (Fin 2) ℤ) : const (entries M) = M :=
  (Matrix.eta_fin_two M).symm

/-- The matrix of a glued pair in a list without repeated pairs. -/
theorem gluingAt_eq_some_iff {E : List Glue} (hE : (E.map Prod.fst).Nodup) {e : ℕ × ℕ}
    {g : Constants} : gluingAt E e = some g ↔ (e, g) ∈ E := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hmem, hpe⟩ := List.mem_filter.1 (List.mem_of_mem_head? hp)
    rwa [← of_decide_eq_true hpe]
  · intro h
    rcases hh : (E.filter fun p => decide (p.1 = e)).head? with _ | p
    · rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at hh
      simpa using hh _ h
    · obtain ⟨hmem, hpe⟩ := List.mem_filter.1 (List.mem_of_mem_head? hh)
      rw [gluingAt, hh, Option.map_some, Option.some.injEq]
      exact congrArg Prod.snd (List.inj_on_of_nodup_map hE hmem h (of_decide_eq_true hpe))

namespace MarkedGraph

variable {K K' : Type u} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'}
  {G : Fin n → Type u} {G' : Fin n' → Type u} [∀ v, Group (G v)] [∀ v, Group (G' v)]
  (X : MarkedGraph Γ G) (X' : MarkedGraph Γ' G') (T T' : EndsCode) (table : MemberTable)
  (lies : ∀ v w, ℕ → G v ≃* G' w → Prop)

/-- The glue of a dart. -/
def glueOf (d : D) : Glue := ((X.num d, X.num (Γ.rev d)), entries (X.mat d))

/-- The code numbers the marked graph. -/
structure HasNumbers : Prop where
  /-- The vertices are counted. -/
  length_eq : T.1.length = n
  /-- The ends of a vertex are listed. -/
  ends_eq : ∀ v : Fin n, endsAt T v = (X.vertex v).ends
  /-- An end is at one vertex. -/
  disjoint : ∀ (v w : Fin n) e, e ∈ (X.vertex v).ends → e ∈ (X.vertex w).ends → v = w
  /-- The absorbing vertices are vertices. -/
  absorbing_lt : ∀ v ∈ T.2.1, v < n
  /-- The glues are those of the darts. -/
  exists_darts : ∃ l : List D, l.Nodup ∧ (∀ d, d ∈ l) ∧ T.2.2 = l.map X.glueOf
  /-- An absorbing vertex has one dart, to a vertex that is not absorbing. -/
  absorbing_dart : ∀ v : Fin n, (v : ℕ) ∈ T.2.1 →
    ∃ d, Γ.src d = v ∧ (∀ d', Γ.src d' = v → d' = d) ∧ (Γ.tgt d : ℕ) ∉ T.2.1
  /-- At other vertices the groups of different darts are not conjugate. -/
  distinct : ∀ v : Fin n, (v : ℕ) ∉ T.2.1 → ∀ d d', Γ.src d = v → Γ.src d' = v → ∀ y : G v,
    (∀ z, z ∈ ((X.vertex v).mark (X.num d)).range ↔
      y⁻¹ * z * y ∈ ((X.vertex v).mark (X.num d')).range) → d = d'

/-- The table lists the members for the vertices that are not absorbing, and the absorbing ones
absorb every matrix. -/
structure IsTable : Prop where
  /-- The members are listed. -/
  members : ∀ (v : Fin n) (w : Fin n'), (v : ℕ) ∉ T.2.1 → (w : ℕ) ∉ T'.2.1 →
    IsMemberList (X.vertex v) (X'.vertex w) ((table.getD v []).getD w []) (lies v w)
  /-- Every invertible matrix is realised at two absorbing vertices. -/
  absorbs : ∀ (v : Fin n) (w : Fin n'), (v : ℕ) ∈ T.2.1 → (w : ℕ) ∈ T'.2.1 →
    ∀ d d', Γ.src d = v → Γ'.src d' = w → ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsUnit M.det →
      ∃ ψ : G v ≃* G' w, KeepsParity (X.vertex v) (X'.vertex w) ψ ∧
        ((X.vertex v).mark (X.num d)).ActsBy ψ.toMonoidHom ((X'.vertex w).mark (X'.num d')) M
  /-- Isomorphisms that keep parities keep the absorbing vertices. -/
  absorbing_iff : ∀ (v : Fin n) (w : Fin n') (ψ : G v ≃* G' w),
    KeepsParity (X.vertex v) (X'.vertex w) ψ → ((v : ℕ) ∈ T.2.1 ↔ (w : ℕ) ∈ T'.2.1)
  /-- Data at the darts of a vertex extend to all its ends. -/
  exists_extension : ∀ (v : Fin n) (w : Fin n') (ψ : G v ≃* G' w), (v : ℕ) ∉ T.2.1 →
    KeepsParity (X.vertex v) (X'.vertex w) ψ →
      ∀ (σ : ℕ → ℕ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ),
      (∀ d, Γ.src d = v → σ (X.num d) ∈ (X'.vertex w).ends ∧ ((X.vertex v).mark (X.num d)).ActsBy
        ψ.toMonoidHom ((X'.vertex w).mark (σ (X.num d))) (M (X.num d))) →
      ∃ σ' M', ActsOnEnds (X.vertex v) (X'.vertex w) ψ σ' M' ∧
        ∀ d, Γ.src d = v → σ' (X.num d) = σ (X.num d) ∧ M' (X.num d) = M (X.num d)

/-- The isomorphism lies in the choice. -/
structure InChoice (c : Choice) (I : GraphGroup.Iso Γ Γ') : Prop where
  /-- It moves the vertices as the choice says. -/
  vertex : ∀ v : Fin n, c.1.getD v 0 = I.vertexEquiv v
  /-- It keeps the parities. -/
  parity : ∀ v, KeepsParity (X.vertex v) (X'.vertex _) (X.vertexMap X' I v)
  /-- It acts at the darts by matrices in the members of the choice. -/
  exists_data : ∃ M : D → Matrix (Fin 2) (Fin 2) ℤ,
    (∀ d, ((X.vertex _).mark (X.num d)).ActsBy (X.vertexMap X' I (Γ.src d)).toMonoidHom
      ((X'.vertex _).mark (X'.num (I.dartEquiv d))) (M d)) ∧
    (∀ d, X'.mat (I.dartEquiv d) * M d = M (Γ.rev d) * X.mat d) ∧
    ∀ v : Fin n, (v : ℕ) ∉ T.2.1 → lies v _ (c.2.getD v 0) (X.vertexMap X' I v) ∧ ∃ σ N,
      InMember (X.vertex v) (X'.vertex _) (memberAt table c v) (X.vertexMap X' I v) σ N ∧
        ∀ d, Γ.src d = v → σ (X.num d) = X'.num (I.dartEquiv d) ∧ N (X.num d) = M d

variable {X X' T T' table lies}

/-- The glues of a code do not repeat pairs. -/
theorem HasNumbers.nodup_fst (h : X.HasNumbers T) : (T.2.2.map Prod.fst).Nodup := by
  obtain ⟨l, hl, -, hT⟩ := h.exists_darts
  rw [hT, List.map_map]
  exact hl.map fun d d' he => X.num_injective (congrArg Prod.fst he)

/-- The glue of a dart is listed. -/
theorem HasNumbers.glueOf_mem (h : X.HasNumbers T) (d : D) : X.glueOf d ∈ T.2.2 := by
  obtain ⟨l, -, hall, hT⟩ := h.exists_darts
  exact hT ▸ List.mem_map_of_mem (hall d)

/-- A listed glue is that of a dart. -/
theorem HasNumbers.exists_dart (h : X.HasNumbers T) {g : Glue} (hg : g ∈ T.2.2) :
    ∃ d, X.glueOf d = g := by
  obtain ⟨l, -, -, hT⟩ := h.exists_darts
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 (hT ▸ hg)
  exact ⟨d, rfl⟩

/-- An end of a dart at a vertex shows its start. -/
theorem HasNumbers.src_eq (h : X.HasNumbers T) {d : D} {v : Fin n}
    (he : X.num d ∈ endsAt T v) : Γ.src d = v :=
  h.disjoint _ _ _ (X.num_mem d) (h.ends_eq v ▸ he)

/-- The kept glues are those of the darts away from the absorbing vertices. -/
theorem HasNumbers.mem_keptGlues (h : X.HasNumbers T) (d : D) :
    X.glueOf d ∈ keptGlues T ↔ (Γ.src d : ℕ) ∉ T.2.1 ∧ (Γ.tgt d : ℕ) ∉ T.2.1 := by
  simp only [keptGlues, List.mem_filter, h.glueOf_mem d, true_and, List.all_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isEndAt_iff]
  constructor
  · exact fun hv => ⟨fun hs => (hv _ hs).1 (h.ends_eq _ ▸ X.num_mem d),
      fun ht => (hv _ ht).2 (h.ends_eq _ ▸ X.num_mem (Γ.rev d))⟩
  · rintro ⟨hs, ht⟩ v hv
    refine ⟨fun he => hs ?_, fun he => ht ?_⟩
    · rwa [h.src_eq (v := ⟨v, h.absorbing_lt v hv⟩) he]
    · rwa [GraphGroup.tgt, h.src_eq (v := ⟨v, h.absorbing_lt v hv⟩) he]

variable (hX : X.HasNumbers T) (hX' : X'.HasNumbers T') (htable : IsTable X X' T T' table lies)

include hX htable

/-- The families of a choice are the families of members. -/
theorem family_spec {c : Choice}
    (hpos : ∀ v < T.1.length, c.2.getD v 0 <
      bif isAbsorbing T v then 1 else ((table.getD v []).getD (c.1.getD v 0) []).length)
    (habs : ∀ v < T.1.length, v ∈ T.2.1 ↔ c.1.getD v 0 ∈ T'.2.1)
    {π : Fin n → Fin n'} (hπ : ∀ v : Fin n, c.1.getD v 0 = π v) :
    (familiesOf T table c).length = n ∧
      (∀ F ∈ familiesOf T table c, IsBounded F) ∧
      (∀ v : Fin n, (v : ℕ) ∉ T.2.1 →
        ((table.getD v []).getD (π v) [])[c.2.getD v 0]? = some (memberAt table c v) ∧
          (π v : ℕ) ∉ T'.2.1 ∧
          (familiesOf T table c).getD v ((0, []), []) = (memberAt table c v).1) ∧
      (∀ v : Fin n, (v : ℕ) ∈ T.2.1 →
        (familiesOf T table c).getD v ((0, []), []) = ((0, []), [])) ∧
      ∀ v : Fin n, ∀ a ∈ ((familiesOf T table c).getD v ((0, []), [])).2,
        actionAt (familiesOf T table c) a.1.1 = some ((v : ℕ), a) := by
  have hlen : (familiesOf T table c).length = n := by simp [familiesOf, hX.length_eq]
  have hkept : ∀ v : Fin n, (v : ℕ) ∉ T.2.1 →
      ((table.getD v []).getD (π v) [])[c.2.getD v 0]? = some (memberAt table c v) ∧
        (π v : ℕ) ∉ T'.2.1 ∧
        (familiesOf T table c).getD v ((0, []), []) = (memberAt table c v).1 := fun v hv => by
    have hvlt : (v : ℕ) < T.1.length := hX.length_eq.symm ▸ v.2
    have h := hpos v hvlt
    have hb : isAbsorbing T v = false := by rwa [← Bool.not_eq_true, isAbsorbing_iff]
    rw [hb, cond_false, hπ] at h
    refine ⟨?_, hπ v ▸ fun hw => hv ((habs v hvlt).2 hw), ?_⟩
    · rw [memberAt, hπ, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]
    · rw [getD_familiesOf hvlt, familyAt, hb, cond_false]
  have hdrop : ∀ v : Fin n, (v : ℕ) ∈ T.2.1 →
      (familiesOf T table c).getD v ((0, []), []) = ((0, []), []) := fun v hv => by
    rw [getD_familiesOf (hX.length_eq.symm ▸ v.2), familyAt, isAbsorbing_iff.2 hv, cond_true]
  refine ⟨hlen, fun F hF => ?_, hkept, hdrop, fun v a ha => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
    rw [← List.getD_eq_getElem _ ((0, []), []) hi]
    by_cases hv : i ∈ T.2.1
    · rw [show i = ((⟨i, hlen ▸ hi⟩ : Fin n) : ℕ) from rfl, hdrop _ hv]
      exact ⟨by simp, by simp⟩
    · obtain ⟨hmem, hw, he⟩ := hkept ⟨i, hlen ▸ hi⟩ hv
      rw [show i = ((⟨i, hlen ▸ hi⟩ : Fin n) : ℕ) from rfl, he]
      exact (htable.members _ _ hv hw).bounded _ (List.mem_of_getElem? hmem)
  · have hall : ∀ u : Fin n, (((familiesOf T table c).getD u ((0, []), [])).2.map
        fun a => a.1.1).Nodup ∧ ∀ b ∈ ((familiesOf T table c).getD u ((0, []), [])).2,
          b.1.1 ∈ (X.vertex u).ends := fun u => by
      by_cases hu : (u : ℕ) ∈ T.2.1
      · rw [hdrop u hu]
        simp
      · obtain ⟨hmem, hw, he⟩ := hkept u hu
        rw [he]
        exact ⟨(htable.members _ _ hu hw).nodup _ (List.mem_of_getElem? hmem),
          fun b hb => ((htable.members _ _ hu hw).mem_ends _ (List.mem_of_getElem? hmem) _).1
            ⟨b, hb, rfl⟩⟩
    refine actionAt_eq_some (ends := endsAt T) (fun u hu => (hall ⟨u, hlen ▸ hu⟩).1)
      (fun u hu b hb => (hX.ends_eq ⟨u, hlen ▸ hu⟩).symm ▸ (hall ⟨u, hlen ▸ hu⟩).2 b hb)
      (fun u w e hu hw heu hew => ?_) (hlen.symm ▸ v.2) ha
    exact congrArg Fin.val (hX.disjoint ⟨u, hlen ▸ hu⟩ ⟨w, hlen ▸ hw⟩ e
      (hX.ends_eq ⟨u, hlen ▸ hu⟩ ▸ heu) (hX.ends_eq ⟨w, hlen ▸ hw⟩ ▸ hew))

include hX'

/-- **Every isomorphism that keeps parities lies in a choice with a solvable system.** -/
theorem exists_choice (I : GraphGroup.Iso Γ Γ')
    (hpar : ∀ v, KeepsParity (X.vertex v) (X'.vertex _) (X.vertexMap X' I v)) :
    ∃ c ∈ choices T T' table, IsSolvable (choiceSystem T T' table c) ∧
      InChoice X X' T table lies c I := by
  classical
  obtain ⟨M, hM, hglue⟩ := X.exists_matrices X' I
  have habs : ∀ v : Fin n, (v : ℕ) ∈ T.2.1 ↔ (I.vertexEquiv v : ℕ) ∈ T'.2.1 := fun v =>
    htable.absorbing_iff _ _ _ (hpar v)
  have hlocal : ∀ v : Fin n, ∃ i x σ N, (v : ℕ) ∉ T.2.1 →
      ∃ hi : i < ((table.getD v []).getD (I.vertexEquiv v) []).length,
        lies v _ i (X.vertexMap X' I v) ∧
        InMember (X.vertex v) (X'.vertex _) ((table.getD v []).getD (I.vertexEquiv v) [])[i]
          (X.vertexMap X' I v) σ N ∧
        Agrees (((table.getD v []).getD (I.vertexEquiv v) [])[i]).1 x σ N ∧
        ∀ d, Γ.src d = v → σ (X.num d) = X'.num (I.dartEquiv d) ∧ N (X.num d) = M d := fun v => by
    by_cases hv : (v : ℕ) ∈ T.2.1
    · exact ⟨0, [], id, fun _ => 0, fun h => absurd hv h⟩
    let σ₀ : ℕ → ℕ := Function.extend X.num (fun d => X'.num (I.dartEquiv d)) fun _ => 0
    let M₀ : ℕ → Matrix (Fin 2) (Fin 2) ℤ := Function.extend X.num M fun _ => 0
    have hσ₀ : ∀ d, σ₀ (X.num d) = X'.num (I.dartEquiv d) := fun d =>
      X.num_injective.extend_apply _ _ d
    have hM₀ : ∀ d, M₀ (X.num d) = M d := fun d => X.num_injective.extend_apply _ _ d
    obtain ⟨σ, N, hact, hsame⟩ := htable.exists_extension v _ _ hv (hpar v) σ₀ M₀ fun d hd => by
      subst hd
      rw [hσ₀, hM₀]
      exact ⟨I.src_eq d ▸ X'.num_mem _, hM d⟩
    obtain ⟨i, k, hk, hlies, hin⟩ :=
      (htable.members v _ hv ((habs v).not.1 hv)).exists_member _ σ N (hpar v) hact
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨x, hx⟩ := hin.agrees
    exact ⟨i, x, σ, N, fun _ => ⟨hi, hlies, hin, hx,
      fun d hd => ⟨(hsame d hd).1.trans (hσ₀ d), (hsame d hd).2.trans (hM₀ d)⟩⟩⟩
  choose i x σ N hlocal using hlocal
  let c : Choice := (List.ofFn fun v => (I.vertexEquiv v : ℕ),
    List.ofFn fun v : Fin n => bif isAbsorbing T v then 0 else i v)
  have hπ : ∀ v : Fin n, c.1.getD v 0 = I.vertexEquiv v := fun v => by simp [c]
  have hk : ∀ v : Fin n, c.2.getD v 0 = bif isAbsorbing T v then 0 else i v := fun v => by simp [c]
  have hpos : ∀ v < T.1.length, c.2.getD v 0 <
      bif isAbsorbing T v then 1 else ((table.getD v []).getD (c.1.getD v 0) []).length := by
    intro v hv
    obtain ⟨v, rfl⟩ : ∃ w : Fin n, (w : ℕ) = v := ⟨⟨v, hX.length_eq ▸ hv⟩, rfl⟩
    rw [hk, hπ]
    cases hb : isAbsorbing T v
    · exact (hlocal v (by rwa [← isAbsorbing_iff, Bool.not_eq_true])).1
    · exact Nat.one_pos
  have habs' : ∀ v < T.1.length, v ∈ T.2.1 ↔ c.1.getD v 0 ∈ T'.2.1 := fun v hv => by
    obtain ⟨v, rfl⟩ : ∃ w : Fin n, (w : ℕ) = v := ⟨⟨v, hX.length_eq ▸ hv⟩, rfl⟩
    rw [hπ]
    exact habs v
  have hc2 : c.2.length = T.1.length := by simp [c, hX.length_eq]
  obtain ⟨hlen, hbound, hkept, hdrop, hact⟩ := family_spec hX htable hpos habs' hπ
  have hmemb : ∀ (v : Fin n) (hv : (v : ℕ) ∉ T.2.1), memberAt table c v =
      ((table.getD v []).getD (I.vertexEquiv v) [])[i v]'(hlocal v hv).1 := fun v hv => by
    have hb : isAbsorbing T v = false := by rwa [← Bool.not_eq_true, isAbsorbing_iff]
    rw [memberAt, hπ, hk, hb, cond_false, List.getD_eq_getElem _ _ (hlocal v hv).1]
  -- the action at the start of a dart
  have hentry : ∀ d, (Γ.src d : ℕ) ∉ T.2.1 → ∃ a : EndAction,
      a.1.2 = X'.num (I.dartEquiv d) ∧ value a.2 (x (Γ.src d)) = M d ∧
        actionAt (familiesOf T table c) (X.num d) = some ((Γ.src d : ℕ), a) := fun d hd => by
    obtain ⟨-, hw, he⟩ := hkept _ hd
    obtain ⟨hi, -, hin, hx, hsame⟩ := hlocal _ hd
    obtain ⟨a, ha, hae⟩ := ((htable.members _ _ hd hw).mem_ends _
      (List.mem_of_getElem? (hkept _ hd).1) (X.num d)).2 (X.num_mem d)
    rw [hmemb _ hd] at ha
    obtain ⟨h1, h2⟩ := hx.2 a ha
    rw [hae] at h1 h2
    refine ⟨a, h1.symm.trans (hsame d rfl).1, h2.symm.trans (hsame d rfl).2, ?_⟩
    rw [← hae]
    exact hact _ a (by rw [he, hmemb _ hd]; exact ha)
  have hn : n = n' := Fin.equiv_iff_eq.1 ⟨I.vertexEquiv⟩
  have hcount : T.2.2.length = T'.2.2.length := by
    obtain ⟨l, hl, hall, hT⟩ := hX.exists_darts
    obtain ⟨l', hl', hall', hT'⟩ := hX'.exists_darts
    rw [hT, hT', List.length_map, List.length_map, ← List.length_map (f := I.dartEquiv)]
    exact ((List.perm_ext_iff_of_nodup (hl.map I.dartEquiv.injective) hl').2 fun d =>
      ⟨fun _ => hall' d, fun _ => List.mem_map.2 ⟨_, hall _, I.dartEquiv.apply_symm_apply d⟩⟩)
      |>.length_eq
  refine ⟨c, mem_choices.2 ⟨?_, hc2, hpos, ?_, hcount, habs', ?_⟩, ?_, hπ, hpar, M, hM, hglue,
    fun v hv => ?_⟩
  · subst hn
    refine ⟨(finCongr hX.length_eq).trans (I.vertexEquiv.trans (finCongr hX.length_eq).symm),
      List.ext_getElem (by simp [c, hX.length_eq]) fun j hj _ => ?_⟩
    simp [c]
  · rw [hX.length_eq, hX'.length_eq, hn]
  · simp only [keepsDropped, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro v hv g hg
    by_cases he : isEndAt T v g.1.2 = true
    swap
    · exact Or.inl (by simpa using he)
    obtain ⟨d, rfl⟩ := hX.exists_dart hg
    obtain ⟨v, rfl⟩ : ∃ w : Fin n, (w : ℕ) = v := ⟨⟨v, hX.absorbing_lt v hv⟩, rfl⟩
    have htgt : Γ.src (Γ.rev d) = v := hX.src_eq (isEndAt_iff.1 he)
    obtain ⟨d₀, hd₀, huniq, hne⟩ := hX.absorbing_dart v hv
    obtain rfl := huniq _ htgt
    rw [GraphGroup.tgt, Γ.rev_rev] at hne
    obtain ⟨a, ha, -, hap⟩ := hentry d hne
    refine Or.inr ⟨X'.glueOf (I.dartEquiv d), hX'.glueOf_mem _, by simp [glueOf, hap, ha],
      isEndAt_iff.2 ?_⟩
    rw [hπ, hX'.ends_eq]
    show X'.num (Γ'.rev (I.dartEquiv d)) ∈ _
    rw [← htgt, I.rev_eq]
    exact I.src_eq (Γ.rev d) ▸ X'.num_mem _
  · refine isSolvable_choiceSystem_iff.2 <| (exists_solvable_choiceSystems_iff hbound).2
      ⟨fun j => if h : j < n then x ⟨j, h⟩ else [], fun j hj e he => ?_, fun g hg => ?_⟩
    · obtain ⟨v, rfl⟩ : ∃ w : Fin n, (w : ℕ) = j := ⟨⟨j, hlen ▸ hj⟩, rfl⟩
      by_cases hv : (v : ℕ) ∈ T.2.1
      · rw [hdrop v hv] at he
        simp at he
      · obtain ⟨hi, -, -, hx, -⟩ := hlocal v hv
        rw [(hkept v hv).2.2, hmemb v hv] at he
        simpa using hx.1 e he
    · obtain ⟨d, rfl⟩ := hX.exists_dart (List.mem_of_mem_filter hg)
      obtain ⟨hs, ht⟩ := (hX.mem_keptGlues d).1 hg
      obtain ⟨a, ha1, ha2, ha3⟩ := hentry d hs
      obtain ⟨b, hb1, hb2, hb3⟩ := hentry (Γ.rev d) ht
      refine ⟨_, _, entries (X'.mat (I.dartEquiv d)), ha3, hb3,
        (gluingAt_eq_some_iff hX'.nodup_fst).2 ?_, ?_⟩
      · have h := hX'.glueOf_mem (I.dartEquiv d)
        rw [glueOf, I.rev_eq] at h
        show (((a.1.2, b.1.2) : ℕ × ℕ), _) ∈ T'.2.2
        rwa [ha1, hb1]
      · simp only [glueOf, Fin.is_lt, dif_pos, Fin.eta, const_entries, ha2, hb2]
        exact hglue d
  · obtain ⟨hi, hlies, hin, -, hsame⟩ := hlocal v hv
    refine ⟨?_, σ v, N v, by rw [hmemb v hv]; exact hin, hsame⟩
    rw [hk, show isAbsorbing T v = false by rwa [← Bool.not_eq_true, isAbsorbing_iff], cond_false]
    exact hlies

/-- **A choice with a solvable system contains an isomorphism.** -/
theorem exists_inChoice {c : Choice} (hc : c ∈ choices T T' table)
    (hs : IsSolvable (choiceSystem T T' table c)) :
    ∃ I, InChoice X X' T table lies c I := by
  classical
  obtain ⟨⟨π₀, hπ₀⟩, hc2, hpos, hnn, hcount, habs, hkeeps⟩ := mem_choices.1 hc
  let π : Fin n ≃ Fin n' := (finCongr hX.length_eq.symm).trans
    (π₀.trans (finCongr (hnn.trans hX'.length_eq)))
  have hπ : ∀ v : Fin n, c.1.getD v 0 = π v := fun v => by simp [π, hπ₀, hX.length_eq]
  obtain ⟨hlen, hbound, hkept, hdrop, hact⟩ := family_spec hX htable hpos habs hπ
  obtain ⟨xs, hblock, hcarry⟩ := (exists_solvable_choiceSystems_iff hbound).1
    (isSolvable_choiceSystem_iff.1 hs)
  set fam := familiesOf T table c with hfam
  let σg : ℕ → ℕ := fun e => ((actionAt fam e).map fun p => p.2.1.2).getD 0
  let Ng : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun e =>
    ((actionAt fam e).map fun p => value p.2.2 (xs p.1)).getD 0
  have hψ : ∀ v : Fin n, (v : ℕ) ∉ T.2.1 → ∃ ψ : G v ≃* G' (π v),
      KeepsParity (X.vertex v) (X'.vertex _) ψ ∧ lies v _ (c.2.getD v 0) ψ ∧
        InMember (X.vertex v) (X'.vertex _) (memberAt table c v) ψ σg Ng := fun v hv => by
    obtain ⟨hmem, hw, he⟩ := hkept v hv
    refine (htable.members v _ hv hw).realised _ _ hmem (xs v) σg Ng ⟨fun e h => ?_, fun a ha => ?_⟩
    · exact hblock v (hlen.symm ▸ v.2) e (he ▸ h)
    · simp [σg, Ng, hact v a (he ▸ ha)]
  choose ψ₁ hψpar hψlies hψmem using hψ
  have hkeep : ∀ d, (Γ.src d : ℕ) ∉ T.2.1 → (Γ.tgt d : ℕ) ∉ T.2.1 → ∃ e,
      X'.num e = σg (X.num d) ∧ X'.num (Γ'.rev e) = σg (X.num (Γ.rev d)) ∧
        X'.mat e * Ng (X.num d) = Ng (X.num (Γ.rev d)) * X.mat d := fun d h1 h2 => by
    obtain ⟨p, q, g, hp, hq, hg, heq⟩ := hcarry _ ((hX.mem_keptGlues d).2 ⟨h1, h2⟩)
    obtain ⟨e, he⟩ := hX'.exists_dart ((gluingAt_eq_some_iff hX'.nodup_fst).1 hg)
    simp only [glueOf, Prod.mk.injEq] at he hp hq heq
    refine ⟨e, ?_, ?_, ?_⟩
    · simp [σg, hp, he.1.1]
    · simp [σg, hq, he.1.2]
    · simpa [Ng, hp, hq, ← he.2, const_entries] using heq
  have hdropped : ∀ d, (Γ.tgt d : ℕ) ∈ T.2.1 → ∃ e,
      X'.num e = σg (X.num d) ∧ Γ'.tgt e = π (Γ.tgt d) := fun d hd => by
    simp only [keepsDropped, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, isEndAt_iff] at hkeeps
    rcases hkeeps _ hd _ (hX.glueOf_mem d) with h | ⟨g, hg, hga, hge⟩
    · rw [← Bool.not_eq_true, isEndAt_iff] at h
      exact absurd (hX.ends_eq (Γ.tgt d) ▸ X.num_mem (Γ.rev d)) h
    · obtain ⟨e, rfl⟩ := hX'.exists_dart hg
      refine ⟨e, ?_, hX'.src_eq (d := Γ'.rev e) (hπ _ ▸ hge)⟩
      simp only [glueOf] at hga
      simp [σg, hfam, hga]
  have hex : ∀ d, (Γ.src d : ℕ) ∉ T.2.1 → ∃ e,
      X'.num e = σg (X.num d) ∧ Γ'.src e = π (Γ.src d) ∧
      ((Γ.tgt d : ℕ) ∈ T.2.1 → Γ'.tgt e = π (Γ.tgt d)) ∧
      ((Γ.tgt d : ℕ) ∉ T.2.1 → X'.num (Γ'.rev e) = σg (X.num (Γ.rev d)) ∧
        X'.mat e * Ng (X.num d) = Ng (X.num (Γ.rev d)) * X.mat d) := fun d hd => by
    have hsrc : ∀ e, X'.num e = σg (X.num d) → Γ'.src e = π (Γ.src d) := fun e he =>
      hX'.src_eq (by
        rw [he, hX'.ends_eq]
        exact ((hψmem _ hd).actsOnEnds _ (X.num_mem d)).1)
    by_cases ht : (Γ.tgt d : ℕ) ∈ T.2.1
    · obtain ⟨e, he, het⟩ := hdropped d ht
      exact ⟨e, he, hsrc e he, fun _ => het, fun h => absurd ht h⟩
    · obtain ⟨e, he, her, heq⟩ := hkeep d hd ht
      exact ⟨e, he, hsrc e he, fun h => absurd h ht, fun _ => ⟨her, heq⟩⟩
  choose σ₁ hσnum hσsrc hσdrop hσkeep using hex
  -- the neighbour of an absorbing vertex is not absorbing
  have hnbr : ∀ d, (Γ.src d : ℕ) ∈ T.2.1 → (Γ.src (Γ.rev d) : ℕ) ∉ T.2.1 := fun d hd => by
    obtain ⟨d₀, -, huniq, hne⟩ := hX.absorbing_dart _ hd
    obtain rfl := huniq d rfl
    exact hne
  let σ₂ : D → D' := fun d =>
    if h : (Γ.src d : ℕ) ∈ T.2.1 then Γ'.rev (σ₁ (Γ.rev d) (hnbr d h)) else σ₁ d h
  have hσ₂ : ∀ d h, σ₂ d = σ₁ d h := fun d h => dif_neg h
  have hσ₂' : ∀ d h, σ₂ d = Γ'.rev (σ₁ (Γ.rev d) (hnbr d h)) := fun d h => dif_pos h
  have hsrc₂ : ∀ d, Γ'.src (σ₂ d) = π (Γ.src d) := fun d => by
    by_cases h : (Γ.src d : ℕ) ∈ T.2.1
    · rw [hσ₂' d h]
      have := hσdrop _ (hnbr d h) (by rw [Γ.tgt_rev]; exact h)
      rwa [Γ.tgt_rev] at this
    · rw [hσ₂ d h]
      exact hσsrc d h
  have hrev₂ : ∀ d, Γ'.rev (σ₂ d) = σ₂ (Γ.rev d) := fun d => by
    by_cases h : (Γ.src d : ℕ) ∈ T.2.1
    · rw [hσ₂' d h, Γ'.rev_rev, hσ₂ _ (hnbr d h)]
    · rw [hσ₂ d h]
      by_cases ht : (Γ.src (Γ.rev d) : ℕ) ∈ T.2.1
      · rw [hσ₂' _ ht]
        simp only [Γ.rev_rev]
      · rw [hσ₂ _ ht]
        exact X'.num_injective ((hσkeep d h ht).1.trans (hσnum _ ht).symm)
  have hσinj : Function.Injective σ₂ := fun d d' he => by
    have hv : Γ.src d' = Γ.src d := π.injective (by rw [← hsrc₂, ← hsrc₂, he])
    by_cases h : (Γ.src d : ℕ) ∈ T.2.1
    · obtain ⟨d₀, -, huniq, -⟩ := hX.absorbing_dart _ h
      rw [huniq d rfl, huniq d' hv]
    · have h' : (Γ.src d' : ℕ) ∉ T.2.1 := hv ▸ h
      have hnum : σg (X.num d') = σg (X.num d) := by
        rw [← hσnum d' h', ← hσnum d h, ← hσ₂ d h, ← hσ₂ d' h', he]
      obtain ⟨-, hd⟩ := (hψmem _ h).actsOnEnds _ (X.num_mem d)
      obtain ⟨-, hd'⟩ := (hψmem _ h).actsOnEnds _ (hv ▸ X.num_mem d')
      rw [hnum] at hd'
      obtain ⟨y₁, hy₁⟩ := hd.exists_map_range
      obtain ⟨y₂, hy₂⟩ := hd'.exists_map_range
      set ψ := ψ₁ _ h
      refine hX.distinct _ h d d' rfl hv (ψ.symm (y₁ * y₂⁻¹)) fun z => ?_
      rw [← Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective, hy₁,
        ← Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective, hy₂]
      simp [mul_assoc]
  have hσbij : Function.Bijective σ₂ := by
    refine ⟨hσinj, fun e => ?_⟩
    obtain ⟨l, hl, hall, hT⟩ := hX.exists_darts
    obtain ⟨l', hl', hall', hT'⟩ := hX'.exists_darts
    rw [hT, hT', List.length_map, List.length_map] at hcount
    have hperm : (l.map σ₂).Perm l' := List.Subperm.perm_of_length_le
      ((hl.map hσinj).subperm fun d _ => hall' d) (by rw [List.length_map, hcount])
    obtain ⟨d, -, hd⟩ := List.mem_map.1 (hperm.mem_iff.2 (hall' e))
    exact ⟨d, hd⟩
  -- the matrices
  let M : D → Matrix (Fin 2) (Fin 2) ℤ := fun d =>
    if (Γ.src d : ℕ) ∈ T.2.1 then X'.mat (Γ'.rev (σ₂ d)) * Ng (X.num (Γ.rev d)) * X.mat d
    else Ng (X.num d)
  have hMact : ∀ d (h : (Γ.src d : ℕ) ∉ T.2.1), ((X.vertex _).mark (X.num d)).ActsBy
      (ψ₁ _ h).toMonoidHom ((X'.vertex _).mark (X'.num (σ₂ d))) (M d) := fun d h => by
    rw [hσ₂ d h, hσnum d h, show M d = Ng (X.num d) from if_neg h]
    exact ((hψmem _ h).actsOnEnds _ (X.num_mem d)).2
  have hdet : ∀ {e : D'}, IsUnit (X'.mat e).det := fun {e} =>
    Matrix.isUnit_det_of_left_inverse (X'.mat_rev_mul e)
  have hψ₂ : ∀ v : Fin n, ∃ ψ : G v ≃* G' (π v),
      KeepsParity (X.vertex v) (X'.vertex _) ψ ∧
        (∀ d, Γ.src d = v → ((X.vertex v).mark (X.num d)).ActsBy ψ.toMonoidHom
          ((X'.vertex (π v)).mark (X'.num (σ₂ d))) (M d)) ∧
        ((v : ℕ) ∉ T.2.1 → lies v _ (c.2.getD v 0) ψ ∧
          InMember (X.vertex v) (X'.vertex _) (memberAt table c v) ψ σg Ng) := fun v => by
    by_cases h : (v : ℕ) ∈ T.2.1
    swap
    · refine ⟨ψ₁ v h, hψpar v h, fun d hd => ?_, fun _ => ⟨hψlies v h, hψmem v h⟩⟩
      subst hd
      exact hMact d h
    obtain ⟨d, rfl, huniq, hne⟩ := hX.absorbing_dart v h
    have hw : (π (Γ.src d) : ℕ) ∈ T'.2.1 :=
      hπ _ ▸ (habs _ (hX.length_eq.symm ▸ (Γ.src d).2)).1 h
    have hM : IsUnit (M d).det := by
      rw [show M d = _ from if_pos h, Matrix.det_mul, Matrix.det_mul]
      refine (hdet.mul ?_).mul (Matrix.isUnit_det_of_left_inverse (X.mat_rev_mul d))
      have := (hMact (Γ.rev d) hne).isUnit_det
      rwa [show M (Γ.rev d) = _ from if_neg hne] at this
    obtain ⟨ψ, hpar, hψ⟩ := htable.absorbs _ _ h hw d (σ₂ d) rfl (hsrc₂ d) (M d) hM
    refine ⟨ψ, hpar, fun d' hd' => ?_, fun h' => absurd h h'⟩
    obtain rfl := huniq d' hd'
    exact hψ
  choose ψ hpar hacts hin using hψ₂
  choose y hy using fun d => (hacts _ d rfl).exists_actsExactly
  have heq : ∀ d, X'.mat (σ₂ d) * M d = M (Γ.rev d) * X.mat d := fun d => by
    by_cases h : (Γ.src d : ℕ) ∈ T.2.1
    · have h' : X'.mat (σ₂ d) * X'.mat (Γ'.rev (σ₂ d)) = 1 := by
        simpa [Γ'.rev_rev] using X'.mat_rev_mul (Γ'.rev (σ₂ d))
      rw [show M d = _ from if_pos h, show M (Γ.rev d) = _ from if_neg (hnbr d h),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, h', Matrix.one_mul]
    · by_cases ht : (Γ.src (Γ.rev d) : ℕ) ∈ T.2.1
      · rw [show M d = _ from if_neg h, show M (Γ.rev d) = _ from if_pos ht, ← hrev₂ d,
          Γ'.rev_rev, Γ.rev_rev, Matrix.mul_assoc, X.mat_rev_mul, Matrix.mul_one]
      · rw [show M d = _ from if_neg h, show M (Γ.rev d) = _ from if_neg ht, hσ₂ d h]
        exact (hσkeep d h ht).2
  let I := isoOfExact (X := X) (X' := X') (σ := Equiv.ofBijective σ₂ hσbij) hsrc₂ hrev₂ ψ M y hy heq
  have hmap : ∀ v, X.vertexMap X' I v = ψ v := vertexMap_isoOfExact hsrc₂ hrev₂ ψ M y hy heq
  refine ⟨I, hπ, fun v => hmap v ▸ hpar v, M, fun d => ?_, heq, fun v hv => ?_⟩
  · rw [hmap]
    exact hacts _ d rfl
  · refine ⟨hmap v ▸ (hin v hv).1, σg, Ng, hmap v ▸ (hin v hv).2, fun d hd => ?_⟩
    subst hd
    refine ⟨?_, (if_neg hv).symm⟩
    show _ = X'.num (σ₂ d)
    rw [hσ₂ d hv, hσnum]

end MarkedGraph

end LowDimensionalTopology.GraphSystems
