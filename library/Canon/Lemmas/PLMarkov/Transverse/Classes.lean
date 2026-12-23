/-
The transverse Markov theorem for polygonal links: first properties of the classes.
-/
import Canon.Lemmas.PLMarkov.Transverse.Families

/-!
# Classes of transverse links

* `PolyLink.TSameClass.symm`, `PolyLink.TSameClass.trans_of`, `PolyLink.TSameClass.of_tStep`,
  `PolyLink.Rot.tSameClass_of`: the class as a partial equivalence relation.
* `PolyLink.ContFamily.tSameClass_of_isPreconnected`: the class is constant along connected
  families of links with unique classes.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-- Having the same class is symmetric. -/
theorem TSameClass.symm (hE : TMarkovRel E) {Q Q' : PolyLink n} (h : TSameClass E Q Q') :
    TSameClass E Q' Q := by
  obtain ⟨R, R', hR, hR', hRR'⟩ := h
  exact ⟨R', R, hR', hR, hE.symm hRR'⟩

/-- Having the same class is transitive over a link whose resolutions are related. -/
theorem TSameClass.trans_of (hE : TMarkovRel E) {Q Q' Q'' : PolyLink n}
    (hU : ∀ R R', Q'.TResolves R → Q'.TResolves R' → E R R') (h : TSameClass E Q Q')
    (h' : TSameClass E Q' Q'') : TSameClass E Q Q'' := by
  obtain ⟨R, R', hR, hR', hRR'⟩ := h
  obtain ⟨S, S', hS, hS', hSS'⟩ := h'
  exact ⟨R, S', hR, hS', hE.trans hRR' (hE.trans (hU R' S hR' hS) hSS')⟩

/-- A link with a resolution has its own class. -/
theorem TResolves.tSameClass_self (hE : TMarkovRel E) {Q R : PolyLink n} (hQ : Q.Admissible)
    (h : Q.TResolves R) : TSameClass E Q Q :=
  ⟨R, R, h, h, hE.refl (h.braided hQ)⟩

/-- A step keeps the class. -/
theorem TSameClass.of_tStep (hE : TMarkovRel E) {Q Q' R : PolyLink n} (hQ : Q.Admissible)
    (h : Q.TStep Q') (hR : Q'.TResolves R) : TSameClass E Q Q' :=
  ⟨R, R, TResolves.head h hR, hR, hE.refl (hR.braided (h.admissible hQ))⟩

/-- A rotation of the vertex lists keeps the class. -/
theorem Rot.tSameClass_of (hE : TMarkovRel E) {Q Q' R : PolyLink n} (h : Q.Rot Q')
    (hQ : Q.Admissible) (hR : Q.TResolves R) : TSameClass E Q Q' := by
  obtain ⟨R', hR', hrot⟩ := h.tResolves hR
  exact ⟨R, R', hR, hR', hE.rot (hR.braided hQ) hrot⟩

/-- The class is locally constant. -/
theorem ContFamily.eventually_tSameClass_of (hE : TMarkovRel E) {X : Type*} [TopologicalSpace X]
    {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X} (h : (Q p₀).Admissible) {R : PolyLink n}
    (hR : (Q p₀).TResolves R) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Admissible ∧ TSameClass E (Q p₀) (Q p) := by
  filter_upwards [TResolves.eventually hE hQ h hR] with p hp
  obtain ⟨R', hR', hE'⟩ := hp.2
  exact ⟨hp.1, R, R', hR, hR', hE'⟩

/-- **The class is constant along connected families of links with unique classes.** -/
theorem ContFamily.tSameClass_of_isPreconnected (hE : TMarkovRel E) {X : Type*}
    [TopologicalSpace X] {Q : X → PolyLink n} (hQ : ContFamily Q) {S : Set X}
    (hS : IsPreconnected S) (hadm : ∀ p ∈ S, (Q p).Admissible)
    (hex : ∀ p ∈ S, ∃ R, (Q p).TResolves R)
    (hU : ∀ p ∈ S, ∀ R R', (Q p).TResolves R → (Q p).TResolves R' → E R R') {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : TSameClass E (Q a) (Q b) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  set G : Set S := {p | TSameClass E (Q a) (Q p.1)} with hG
  have hev : ∀ p : S, ∀ᶠ q in 𝓝 p, TSameClass E (Q p.1) (Q q.1) := fun p => by
    obtain ⟨R, hR⟩ := hex p.1 p.2
    exact (continuous_subtype_val.continuousAt.eventually
      (hQ.eventually_tSameClass_of hE (hadm p.1 p.2) hR)).mono fun q hq => hq.2
  have h1 : IsOpen G := isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [hev p] with q hq
    exact hp.trans_of hE (hU p.1 p.2) hq
  have h2 : IsClosed G := ⟨isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [hev p] with q hq hqG
    exact hp (hqG.trans_of hE (hU q.1 q.2) (hq.symm hE))⟩
  obtain ⟨R, hR⟩ := hex a ha
  have h3 := IsClopen.eq_univ ⟨h2, h1⟩ ⟨⟨a, ha⟩, hR.tSameClass_self hE (hadm a ha)⟩
  exact (h3.symm ▸ mem_univ (⟨b, hb⟩ : S) : (⟨b, hb⟩ : S) ∈ G)

/-! ### A new vertex on a positive edge -/


end PolyLink
