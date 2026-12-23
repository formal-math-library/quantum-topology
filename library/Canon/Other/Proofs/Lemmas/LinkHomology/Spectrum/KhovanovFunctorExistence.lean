import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovSquares
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.VertexState
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor
import Mathlib.Data.Set.Finite.List

/-!
# Existence of the Khovanov functor

The spans of the Khovanov functor are classes of edge paths in the cube of resolutions under the
square moves, each represented by its path with the crossings in increasing order. Composition
is concatenation; coherence of the squares makes it bijective.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open UnorientedDiagram ColouredSteps

variable {D : LinkDiagram} {J : Set ℤ} {u v w x : CubeVertex D.numCrossings}

theorem vertexState_mono {n : ℕ} {u v : CubeVertex n} (h : v ≤ u) :
    vertexState v ⊆ vertexState u := fun i hi =>
  mem_vertexState.2 (Bool.le_iff_imp.1 (h i) (mem_vertexState.1 hi))

/-- Two comparable vertices one step apart differ at one crossing. -/
theorem exists_vertexState_eq_insert {n : ℕ} {u v : CubeVertex n} (h : v < u)
    (hcard : (vertexState u).card = (vertexState v).card + 1) :
    ∃ i, i ∉ vertexState v ∧ vertexState u = insert i (vertexState v) := by
  have hsub := vertexState_mono h.le
  obtain ⟨i, hi⟩ := (Finset.card_eq_one (s := vertexState u \ vertexState v)).1
    (by rw [Finset.card_sdiff_of_subset hsub]; omega)
  refine ⟨i, (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).2, ?_⟩
  rw [← Finset.union_sdiff_of_subset hsub, hi, Finset.union_singleton]

/-- The crossings at which `u` and `v` differ, in increasing order. -/
def crossingsBetween {n : ℕ} (u v : CubeVertex n) : List (Fin n) :=
  (vertexState u \ vertexState v).sort (· ≤ ·)

theorem crossingsBetween_append_perm {n : ℕ} {u v w : CubeVertex n} (huv : v ≤ u) (hvw : w ≤ v) :
    (crossingsBetween v w ++ crossingsBetween u v).Perm (crossingsBetween u w) := by
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).2 fun i => ?_
  · refine (Finset.sort_nodup _ _).append (Finset.sort_nodup _ _) fun i hi hi' => ?_
    simp only [crossingsBetween, Finset.mem_sort, Finset.mem_sdiff] at hi hi'
    exact hi'.2 hi.1
  · have h₁ : i ∈ vertexState v → i ∈ vertexState u := fun h => vertexState_mono huv h
    have h₂ : i ∈ vertexState w → i ∈ vertexState v := fun h => vertexState_mono hvw h
    simp only [crossingsBetween, List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
    tauto

theorem crossingsBetween_eq_singleton {n : ℕ} {u v : CubeVertex n} {i : Fin n}
    (hi : i ∉ vertexState v) (hu : vertexState u = insert i (vertexState v)) :
    crossingsBetween u v = [i] := by
  simp [crossingsBetween, hu, Finset.insert_sdiff_of_notMem _ hi]

/-- An edge path between the generators with quantum degree in `J` over `v` and those over `u`, with
the crossings in increasing order. -/
@[ext] structure SortedPath (D : LinkDiagram) (J : Set ℤ) (u v : CubeVertex D.numCrossings) where
  /-- The lower end. -/
  start : {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ J}
  /-- The steps. -/
  steps : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)
  isPath : (khovanovSteps D.toUnorientedDiagram).IsPath start.1 steps
  colours_eq : steps.map Prod.fst = crossingsBetween u v

theorem finite_sortedPath : Finite (SortedPath D J u v) := by
  have : Finite {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram) //
      l.length ≤ D.numCrossings} := (List.finite_length_le _ _).to_subtype
  have hlen : ∀ p : SortedPath D J u v, p.steps.length ≤ D.numCrossings := fun p => by
    rw [← List.length_map (f := Prod.fst), p.colours_eq]
    simpa [crossingsBetween] using Finset.card_le_univ (vertexState u \ vertexState v)
  refine Finite.of_injective (fun p => (p.start,
    (⟨p.steps, hlen p⟩ : {l : List (Fin D.numCrossings × _) // l.length ≤ D.numCrossings})))
    fun p q h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact SortedPath.ext h.1 h.2

theorem quantumDegree_endPoint (hD : D.IsPlanar) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {g : KhovanovGenerator D.toUnorientedDiagram},
      (khovanovSteps D.toUnorientedDiagram).IsPath g l →
        (endPoint g l).quantumDegree = g.quantumDegree
  | [], _, _ => rfl
  | (a, h) :: l, g, hl => by
    obtain ⟨⟨ha, hh, hc⟩, hl'⟩ := hl
    rw [endPoint, quantumDegree_endPoint hD hl']
    have := (degree_of_differentialCoeff_ne_zero (R := ℤ) hD (g := g) (g' := h) (by
      rw [differentialCoeff_of_insert ha hh]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc)).2
    simp only [KhovanovGenerator.quantumDegree, this]

namespace SortedPath

/-- The upper end of a sorted path. -/
def last (hD : D.IsPlanar) (huv : v ≤ u) (p : SortedPath D J u v) :
    {g : KhovanovGenerator D.toUnorientedDiagram //
      g.state = vertexState u ∧ g.quantumDegree ∈ J} :=
  ⟨endPoint p.start.1 p.steps,
    (colours_endPoint p.isPath).trans (by
      show p.start.1.state ∪ _ = _
      rw [p.start.2.1, p.colours_eq, crossingsBetween, Finset.sort_toFinset,
        Finset.union_sdiff_of_subset (vertexState_mono huv)]),
    (quantumDegree_endPoint hD p.isPath).symm ▸ p.start.2.2⟩

/-- A path in the class of a given one, with the crossings in increasing order. -/
theorem exists_of_path (hD : D.IsPlanar)
    (g : {g : KhovanovGenerator D.toUnorientedDiagram //
      g.state = vertexState v ∧ g.quantumDegree ∈ J})
    {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
    (hl : (khovanovSteps D.toUnorientedDiagram).IsPath g.1 l)
    (hc : (l.map Prod.fst).Perm (crossingsBetween u v)) :
    ∃ p : SortedPath D J u v, p.start = g ∧
      (khovanovSteps D.toUnorientedDiagram).Related g.1 l p.steps := by
  obtain ⟨l', hr, hl'⟩ := (khovanovSteps_isCoherent hD).exists_related_order _ hl hc
  exact ⟨⟨g, l', hr.isPath_iff.1.1 hl, hl'⟩, rfl, hr⟩

theorem eq_of_related (hD : D.IsPlanar) {p q : SortedPath D J u v} (hs : p.start = q.start)
    (hr : (khovanovSteps D.toUnorientedDiagram).Related p.start.1 p.steps q.steps) : p = q :=
  SortedPath.ext hs ((khovanovSteps_isCoherent hD).eq_of_related hr p.isPath
    (p.colours_eq.trans q.colours_eq.symm))

variable (hD : D.IsPlanar) (huv : v ≤ u) (hvw : w ≤ v)

theorem isPath_concat {b : SortedPath D J v w} {a : SortedPath D J u v}
    (h : b.last hD hvw = a.start) :
    (khovanovSteps D.toUnorientedDiagram).IsPath b.start.1 (b.steps ++ a.steps) :=
  isPath_append.2 ⟨b.isPath, by
    have := congrArg Subtype.val h
    simp only [last] at this
    rw [this]
    exact a.isPath⟩

theorem colours_concat (huv : v ≤ u) (hvw : w ≤ v) {b : SortedPath D J v w}
    {a : SortedPath D J u v} :
    ((b.steps ++ a.steps).map Prod.fst).Perm (crossingsBetween u w) := by
  rw [List.map_append, b.colours_eq, a.colours_eq]
  exact crossingsBetween_append_perm huv hvw

/-- The sorted path in the class of the concatenation. -/
def compose (p : {q : SortedPath D J v w × SortedPath D J u v // q.1.last hD hvw = q.2.start}) :
    SortedPath D J u w :=
  (exists_of_path hD p.1.1.start (isPath_concat hD hvw p.2) (colours_concat huv hvw)).choose

theorem compose_spec
    (p : {q : SortedPath D J v w × SortedPath D J u v // q.1.last hD hvw = q.2.start}) :
    (compose hD huv hvw p).start = p.1.1.start ∧ (khovanovSteps D.toUnorientedDiagram).Related
      p.1.1.start.1 (p.1.1.steps ++ p.1.2.steps) (compose hD huv hvw p).steps :=
  (exists_of_path hD p.1.1.start (isPath_concat hD hvw p.2) (colours_concat huv hvw)).choose_spec

theorem compose_injective (hD : D.IsPlanar) (huv : v ≤ u) (hvw : w ≤ v) :
    Function.Injective (compose (J := J) hD huv hvw) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := compose_spec hD huv hvw p
  obtain ⟨hq, hq'⟩ := compose_spec hD huv hvw q
  have hs : p.1.1.start = q.1.1.start := by rw [← hp, ← hq, h]
  rw [← h, ← hs] at hq'
  have he := (khovanovSteps_isCoherent hD).eq_of_related (hp'.trans _ _ _ (hq'.symm _ _))
    (isPath_concat hD hvw p.2) (by simp [colours_eq])
  obtain ⟨h₁, h₂⟩ := List.append_inj he (by
    rw [← List.length_map (f := Prod.fst), p.1.1.colours_eq, ← q.1.1.colours_eq, List.length_map])
  have hb : p.1.1 = q.1.1 := SortedPath.ext hs h₁
  exact Subtype.ext (Prod.ext hb (SortedPath.ext (by rw [← p.2, ← q.2, hb]) h₂))

theorem compose_surjective : Function.Surjective (compose (J := J) hD huv hvw) := by
  intro n
  obtain ⟨l, hr, hl⟩ := (khovanovSteps_isCoherent hD).exists_related_order
    (crossingsBetween v w ++ crossingsBetween u v) n.isPath
    (n.colours_eq ▸ (crossingsBetween_append_perm huv hvw).symm)
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hl
  have hp := isPath_append.1 (hr.isPath_iff.1.1 n.isPath)
  let b : SortedPath D J v w := ⟨n.start, l₁, hp.1, h₁⟩
  let a : SortedPath D J u v := ⟨b.last hD hvw, l₂, hp.2, h₂⟩
  refine ⟨⟨(b, a), rfl⟩, ?_⟩
  obtain ⟨hs, hs'⟩ := compose_spec hD huv hvw ⟨(b, a), rfl⟩
  refine (eq_of_related hD hs.symm ?_).symm
  exact hr.trans _ _ _ hs'

theorem compose_bijective (hD : D.IsPlanar) (huv : v ≤ u) (hvw : w ≤ v) :
    Function.Bijective (compose (J := J) hD huv hvw) :=
  ⟨compose_injective hD huv hvw, compose_surjective hD huv hvw⟩

theorem last_compose
    (p : {q : SortedPath D J v w × SortedPath D J u v // q.1.last hD hvw = q.2.start}) :
    (compose hD huv hvw p).last hD (hvw.trans huv) = p.1.2.last hD huv := by
  obtain ⟨hs, hr⟩ := compose_spec hD huv hvw p
  have h : endPoint p.1.1.start.1 p.1.1.steps = p.1.2.start.1 := congrArg Subtype.val p.2
  refine Subtype.ext ?_
  show endPoint (compose hD huv hvw p).start.1 _ = endPoint _ _
  rw [hs, ← hr.isPath_iff.2.1, endPoint_append, h]

end SortedPath

open SortedPath

/-- The cube functor of sorted paths. -/
def sortedPathFunctor (hD : D.IsPlanar) (J : Set ℤ) : BurnsideCubeFunctor D.numCrossings where
  obj v := {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ J}
  hom u v _ := SortedPath D J u v
  finite_obj _ := inferInstance
  finite_hom _ _ _ := finite_sortedPath
  src {_ _ h} p := p.last hD h.le
  tgt p := p.start
  comp huv hvw := Equiv.ofBijective _ (compose_bijective hD huv.le hvw.le)
  src_comp huv hvw p := last_compose hD huv.le hvw.le p
  tgt_comp huv hvw p := (compose_spec hD huv.le hvw.le p).1
  comp_assoc {u v w x} huv hvw hwx a b c hab hbc := by
    show compose hD huv.le (hwx.trans hvw).le ⟨(compose hD hvw.le hwx.le ⟨(c, b), hbc⟩, a), _⟩ =
      compose hD (hvw.trans huv).le hwx.le ⟨(c, compose hD huv.le hvw.le ⟨(b, a), hab⟩), _⟩
    obtain ⟨s₁, r₁⟩ := compose_spec hD hvw.le hwx.le ⟨(c, b), hbc⟩
    obtain ⟨s₂, r₂⟩ := compose_spec hD huv.le hvw.le ⟨(b, a), hab⟩
    obtain ⟨s₃, r₃⟩ := compose_spec hD huv.le (hwx.trans hvw).le
      ⟨(compose hD hvw.le hwx.le ⟨(c, b), hbc⟩, a), (last_compose hD hvw.le hwx.le _).trans hab⟩
    obtain ⟨s₄, r₄⟩ := compose_spec hD (hvw.trans huv).le hwx.le
      ⟨(c, compose hD huv.le hvw.le ⟨(b, a), hab⟩), hbc.trans s₂.symm⟩
    simp only at s₁ r₁ s₂ r₂ s₃ r₃ s₄ r₄
    refine eq_of_related hD (s₃.trans (s₁.trans s₄.symm)) ?_
    rw [s₁] at r₃
    rw [s₃, s₁]
    have hm : endPoint c.start.1 c.steps = b.start.1 := congrArg Subtype.val hbc
    refine (r₃.symm _ _).trans _ _ _ (((r₁.append_right a.steps).symm _ _).trans _ _ _ ?_)
    rw [List.append_assoc]
    exact ((hm.symm ▸ r₂ : Related _ _ _ _).append_left).trans _ _ _ r₄

/-- On a planar diagram the sorted paths form the Khovanov functor. -/
theorem isKhovanovFunctor_sortedPathFunctor (hD : D.IsPlanar) (J : Set ℤ) :
    IsKhovanovFunctor D J (sortedPathFunctor hD J) := by
  refine ⟨fun _ => Equiv.refl _, fun u v h hcard x y => ?_, ?_⟩
  · obtain ⟨i, hiv, hu⟩ := exists_vertexState_eq_insert h hcard
    have hl := crossingsBetween_eq_singleton hiv hu
    have hstep : khovanovDifferential ℤ D (Pi.single y.1 1) x.1 ≠ 0 ↔
        (khovanovSteps D.toUnorientedDiagram).Step i y.1 x.1 := by
      have h₁ : i ∉ y.1.state := fun h' => hiv (y.2.1 ▸ h')
      have h₂ : x.1.state = insert i y.1.state := by rw [x.2.1, y.2.1, hu]
      rw [khovanovDifferential, bracketDifferential_single, differentialCoeff_of_insert h₁ h₂]
      simp [khovanovSteps, h₁, h₂]
    have hshape : ∀ p : SortedPath D J u v, ∃ g, p.steps = [(i, g)] := fun p => by
      have := p.colours_eq.trans hl
      rcases hp : p.steps with _ | ⟨⟨b, g⟩, _ | ⟨c, t⟩⟩ <;> simp [hp] at this
      exact ⟨g, by rw [this]⟩
    let ok := fun a : SortedPath D J u v => a.last hD h.le = x ∧ a.start = y
    show Nat.card {a : SortedPath D J u v // ok a} = _
    have hsteps : ∀ a, ok a → a.steps = [(i, x.1)] := fun a ha => by
      obtain ⟨g, hg⟩ := hshape a
      have := congrArg Subtype.val ha.1
      simp only [SortedPath.last, hg, endPoint] at this
      rw [hg, this]
    split_ifs with hne
    · refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨y, [(i, x.1)], ⟨hstep.1 hne, trivial⟩, by simp [hl]⟩,
        Subtype.ext rfl, rfl⟩, fun a => Subtype.ext ?_⟩
      exact SortedPath.ext a.2.2 (hsteps a.1 a.2)
    · have : IsEmpty {a : SortedPath D J u v // ok a} := ⟨fun a => hne (hstep.2 (by
        have := a.1.isPath
        rw [hsteps a.1 a.2, a.2.2] at this
        exact this.1))⟩
      exact Nat.card_of_isEmpty
  · intro u v v' w huv hvw huv' hv'w i i' hv hv' hu hL p q hpq s hs
    obtain ⟨hne, hi, hi', -⟩ := id hL
    have l₁ := crossingsBetween_eq_singleton hi hv
    have l₂ := crossingsBetween_eq_singleton hi' hv'
    have l₃ : crossingsBetween u v = [i'] := crossingsBetween_eq_singleton
      (by simp [hv, hne.symm, hi']) (by rw [hu, hv, Finset.insert_comm])
    have l₄ : crossingsBetween u v' = [i] := crossingsBetween_eq_singleton
      (by simp [hv', hne, hi]) (by rw [hu, hv'])
    obtain ⟨⟨⟨g, bs, hb, cb⟩, ⟨h, as, ha, ca⟩⟩, e⟩ := p
    obtain ⟨⟨⟨g', bs', hb', cb'⟩, ⟨h', as', ha', ca'⟩⟩, e'⟩ := q
    simp only [sortedPathFunctor] at hpq e e' ⊢
    obtain ⟨sp, rp⟩ := compose_spec hD huv.le hvw.le ⟨(⟨g, bs, hb, cb⟩, ⟨h, as, ha, ca⟩), e⟩
    obtain ⟨sq, rq⟩ :=
      compose_spec hD huv'.le hv'w.le ⟨(⟨g', bs', hb', cb'⟩, ⟨h', as', ha', ca'⟩), e'⟩
    change compose hD huv.le hvw.le _ = compose hD huv'.le hv'w.le _ at hpq
    rw [hpq] at sp rp
    simp only at sp rp sq rq
    obtain rfl : g = g' := sp.symm.trans sq
    rw [l₁] at cb
    rw [l₂] at cb'
    rw [l₃] at ca
    rw [l₄] at ca'
    simp only [List.map_eq_singleton_iff] at cb cb' ca ca'
    obtain ⟨⟨a₁, g₁⟩, rfl, rfl⟩ := cb
    obtain ⟨⟨a₂, g₂⟩, rfl, rfl⟩ := cb'
    obtain ⟨⟨a₃, g₃⟩, rfl, rfl⟩ := ca
    obtain ⟨⟨a₄, g₄⟩, rfl, rfl⟩ := ca'
    have eh : g₁ = h.1 := congrArg Subtype.val e
    have eh' : g₂ = h'.1 := congrArg Subtype.val e'
    subst eh eh'
    have H := khovanovSteps_isCoherent hD
    obtain ⟨k, hk, -⟩ := H.existsUnique_partner hb.1 ha.1
    have hr := (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Move.square [] hk))).trans _ _ _
      (rp.trans _ _ _ (rq.symm _ _))
    have he := H.eq_of_related hr ⟨hk.2.2.1, hk.2.2.2.1, trivial⟩ rfl
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and] at he
    obtain ⟨rfl, -⟩ := he
    have hp := hk.2.2.2.2 (by
      rw [h.2.1, hv, Finset.erase_insert hi]
      exact hL)
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hp.1
    · rw [Finset.mem_singleton.1 hs]
      exact hp.2

/-- A planar oriented diagram has a Khovanov functor on each set of quantum gradings. -/
theorem exists_isKhovanovFunctor (hD : D.IsPlanar) (J : Set ℤ) :
    ∃ F : BurnsideCubeFunctor D.numCrossings, IsKhovanovFunctor D J F :=
  ⟨_, isKhovanovFunctor_sortedPathFunctor hD J⟩

end LinkHomology

end Canon
