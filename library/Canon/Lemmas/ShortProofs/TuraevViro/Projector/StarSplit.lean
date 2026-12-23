/-
The labelled states of a triangulated cobordism with everything off one vertex fixed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarLink
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# Splitting off the star of a vertex

The labelled states that agree off the star of a vertex `p` are the colourings of the link of `p`,
and the weight of such a state is a factor that does not see the star times the weights of the
tetrahedra at `p` and the factors of the edges at `p`.

## Main definitions

* `readLabels`, `readStates`: the labels and recorded states of a labelled state.
* `EqOffStar`: agreement off the star.
* `ReadsStar`: a colouring of the link completes the fixed part to a labelled state.
* `starRead`: the colouring of the link of a labelled state.
* `offWeight`: the factor off the star.

## Main results

* `bijOn_starRead`, `sum_eqOffStar`: the labelled states with given part off the star.
* `stateWeight_eq_offWeight_mul`: the weight.
-/

universe w v u uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open TuraevViro (label modelBasis DiscClosure RelativeComplex)
open TuraevViro.RelativeComplex (LabelledState cellFactor mapEdge)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (p : Fin m)

open Classical in
/-- The labels of a labelled state on pairs of vertices in increasing order. -/
def readLabels (x : LabelledState k C L) (a b : Fin m) : SimpleClass C :=
  if h : a < b ∧ {a, b} ∈ L.faces then x.1 ⟨(a, b), h⟩ else SimpleClass.unit k C

open Classical in
/-- The recorded states of a labelled state on triples of vertices in increasing order. -/
def readStates (x : LabelledState k C L) (a b c : Fin m) : StateIndex k C :=
  if h : a < b ∧ b < c ∧ {a, b, c} ∈ L.faces then stateIndex k x.1 ⟨(a, b, c), h⟩ (x.2 _)
  else Classical.arbitrary _

theorem readLabels_edge (x : LabelledState k C L) (e : L.OrdEdge) :
    readLabels k x e.1.1 e.1.2 = x.1 e :=
  dif_pos e.2

theorem readStates_triangle (x : LabelledState k C L) (t : L.OrdTriangle) :
    readStates k x t.1.1 t.1.2.1 t.1.2.2 = stateIndex k x.1 t (x.2 t) :=
  dif_pos t.2

/-- Two labelled states agree off the star of `p`. -/
def EqOffStar (x y : LabelledState k C L) : Prop :=
  (∀ e : L.OrdEdge, p ≠ e.1.1 → p ≠ e.1.2 → y.1 e = x.1 e) ∧
    ∀ t : L.OrdTriangle, p ≠ t.1.1 → p ≠ t.1.2.1 → p ≠ t.1.2.2 →
      stateIndex k y.1 t (y.2 t) = stateIndex k x.1 t (x.2 t)

/-- With the part of `x` off the star, the colours and states `g` at `p` read as `y`. -/
def ReadsStar (x y : LabelledState k C L)
    (g : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)) : Prop :=
  (∀ e : L.OrdEdge, starLabels p (readLabels k x) g.1 e.1.1 e.1.2 = y.1 e) ∧
    ∀ t : L.OrdTriangle,
      starStates k p (readStates k x) g.2 t.1.1 t.1.2.1 t.1.2.2 = stateIndex k y.1 t (y.2 t)

open Classical in
/-- The colours of the edges and the states of the triangles at `p`, on some vertices and edges
of the link. -/
def starRead (Vl : Finset (Fin m)) (El : Finset (Sym2 (Fin m)))
    (g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)) (y : LabelledState k C L) :
    (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) :=
  (fun u => if u ∈ Vl then readLabels k y (min p u) (max p u) else g₀.1 u,
    fun e => if h : e ∈ El ∧ ∃ t : L.OrdTriangle,
        ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = insert p {z | z ∈ e}
      then stateIndex k y.1 h.2.choose (y.2 h.2.choose) else g₀.2 e)

variable {k p}

/-- An ordered triangle is determined by its vertices. -/
theorem ordTriangle_eq_of_set {t t' : L.OrdTriangle}
    (h : ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = {t'.1.1, t'.1.2.1, t'.1.2.2}) : t = t' := by
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  obtain ⟨⟨a', b', c'⟩, hab', hbc', hf'⟩ := t'
  dsimp only at h hab hbc hab' hbc'
  refine Subtype.ext ?_
  rcases sorted_cases hab hbc hab'.ne (hab'.trans hbc').ne hbc'.ne h with ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first | rfl | order

/-- An ordered triangle at `p` in terms of its two other corners. -/
theorem exists_corners_of_mem (t : L.OrdTriangle) (h : p = t.1.1 ∨ p = t.1.2.1 ∨ p = t.1.2.2) :
    ∃ u v, p ≠ u ∧ p ≠ v ∧ u ≠ v ∧
      ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = {p, u, v} ∧ {p, u, v} ∈ L.faces := by
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  have hac : a < c := hab.trans hbc
  dsimp only at h hab hbc hac hf ⊢
  rcases h with rfl | rfl | rfl
  · exact ⟨b, c, hab.ne, hac.ne, hbc.ne, rfl, hf⟩
  · exact ⟨a, c, hab.ne', hbc.ne, hac.ne, Set.insert_comm _ _ _, by rwa [Finset.insert_comm]⟩
  · refine ⟨a, b, hac.ne', hbc.ne', hab.ne, by ext; simp; tauto, ?_⟩
    convert hf using 1
    ext
    simp
    tauto

/-- A triangle at `p` in increasing order. -/
theorem exists_ordTriangle_at {u v : Fin m} (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v)
    (hf : {p, u, v} ∈ L.faces) :
    ∃ t : L.OrdTriangle, ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = {p, u, v} := by
  obtain ⟨a, b, c, hab, hbc, hs⟩ := exists_sorted_corners hu hv huv
  refine ⟨⟨(a, b, c), hab, hbc, ?_⟩, hs⟩
  convert hf using 1
  exact Finset.coe_injective (by simpa using hs)

variable {x y : LabelledState k C L}
  {g g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)}
  {Vl : Finset (Fin m)} {El : Finset (Sym2 (Fin m))}

/-- What a colouring reads agrees with the fixed state off the star. -/
theorem ReadsStar.eqOffStar (h : ReadsStar k p x y g) : EqOffStar k p x y := by
  refine ⟨fun e h₁ h₂ => ?_, fun t h₁ h₂ h₃ => ?_⟩
  · rw [← h.1 e, starLabels_off p _ h₁ h₂, readLabels_edge]
  · rw [← h.2 t, starStates_off k p _ h₁ h₂ h₃ rfl, readStates_triangle]

/-- A labelled state is determined by what reads it. -/
theorem ReadsStar.unique {y' : LabelledState k C L} (h : ReadsStar k p x y g)
    (h' : ReadsStar k p x y' g) : y = y' :=
  TuraevViro.RelativeComplex.LabelledState.ext' k (funext fun e => (h.1 e).symm.trans (h'.1 e))
    fun t => congrArg (fun i : StateIndex k C => i.2.2.2.val) ((h.2 t).symm.trans (h'.2 t))

variable (hV : ∀ u, u ∈ Vl ↔ p ≠ u ∧ {p, u} ∈ L.faces)
  (hE : ∀ u v, s(u, v) ∈ El ↔ p ≠ u ∧ p ≠ v ∧ u ≠ v ∧ {p, u, v} ∈ L.faces)

include hV in
/-- The colour read at a vertex of the link. -/
theorem starRead_fst (y : LabelledState k C L) {u : Fin m} {e : L.OrdEdge}
    (he : e.1 = (p, u) ∨ e.1 = (u, p)) : (starRead k p Vl El g₀ y).1 u = y.1 e := by
  obtain ⟨⟨a, b⟩, hab, hf⟩ := e
  dsimp only at hab hf he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (if_pos ((hV b).2 ⟨hab.ne, hf⟩)).trans ?_
    rw [min_eq_left hab.le, max_eq_right hab.le]
    exact readLabels_edge k y ⟨(a, b), hab, hf⟩
  · refine (if_pos ((hV a).2 ⟨hab.ne', by rwa [Finset.pair_comm]⟩)).trans ?_
    rw [min_eq_right hab.le, max_eq_left hab.le]
    exact readLabels_edge k y ⟨(a, b), hab, hf⟩

include hE in
/-- The state read at an edge of the link. -/
theorem starRead_snd (y : LabelledState k C L) {t : L.OrdTriangle} {u v : Fin m} (hu : p ≠ u)
    (hv : p ≠ v) (huv : u ≠ v)
    (ht : ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = {p, u, v}) :
    (starRead k p Vl El g₀ y).2 s(u, v) = stateIndex k y.1 t (y.2 t) := by
  have he : ({p, u, v} : Set (Fin m)) = insert p {z | z ∈ s(u, v)} := by
    ext z
    simp
  have hf : ({p, u, v} : Finset (Fin m)) ∈ L.faces := by
    convert t.2.2.2 using 1
    exact Finset.coe_injective (by simpa using ht.symm)
  have h : s(u, v) ∈ El ∧ ∃ t : L.OrdTriangle,
      ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin m)) = insert p {z | z ∈ s(u, v)} :=
    ⟨(hE u v).2 ⟨hu, hv, huv, hf⟩, t, ht.trans he⟩
  refine (dif_pos h).trans ?_
  rw [ordTriangle_eq_of_set (h.2.choose_spec.trans (ht.trans he).symm)]

include hV hE in
/-- A labelled state that agrees with `x` off the star is read by its colouring. -/
theorem readsStar_starRead (h : EqOffStar k p x y) :
    ReadsStar k p x y (starRead k p Vl El g₀ y) := by
  refine ⟨fun e => ?_, fun t => ?_⟩
  · by_cases h₁ : e.1.1 = p
    · rw [starLabels, if_pos h₁]
      exact starRead_fst hV y (Or.inl (Prod.ext h₁ rfl))
    · by_cases h₂ : e.1.2 = p
      · rw [starLabels, if_neg h₁, if_pos h₂]
        exact starRead_fst hV y (Or.inr (Prod.ext rfl h₂))
      · rw [starLabels_off p _ (Ne.symm h₁) (Ne.symm h₂), readLabels_edge,
          h.1 e (Ne.symm h₁) (Ne.symm h₂)]
  · by_cases hp : p = t.1.1 ∨ p = t.1.2.1 ∨ p = t.1.2.2
    · obtain ⟨u, v, hu, hv, huv, ht, -⟩ := exists_corners_of_mem t hp
      rw [starStates_eq k p _ hu hv huv t.2.1 t.2.2.1 ht]
      exact starRead_snd hE y hu hv huv ht
    · simp only [not_or] at hp
      rw [starStates_off k p _ hp.1 hp.2.1 hp.2.2 rfl, readStates_triangle,
        h.2 t hp.1 hp.2.1 hp.2.2]

/-- A recorded state with the labels of a triangle is the state of the triangle. -/
theorem exists_stateIndex_eq (ℓ : L.OrdEdge → SimpleClass C) (t : L.OrdTriangle)
    (i : StateIndex k C) (h : i.labels = (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2)) :
    ∃ j, stateIndex k ℓ t j = i := by
  obtain ⟨a, b, c, j⟩ := i
  simp only [ShortProofs.TuraevViroRelative.StateIndex.labels, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨j, rfl⟩

include hE in
/-- Colours and states that fit on the link complete the fixed part to a labelled state. -/
theorem exists_readsStar [Fintype (SimpleClass C)]
    (hfit : ∀ u v, s(u, v) ∈ El →
      g.2 s(u, v) ∈ starStateSet k p (readLabels k x) u v (g.1 u) (g.1 v)) :
    ∃ y, ReadsStar k p x y g := by
  let ℓ : L.OrdEdge → SimpleClass C := fun e =>
    starLabels p (readLabels k x) g.1 e.1.1 e.1.2
  have hlab : ∀ t : L.OrdTriangle,
      (starStates k p (readStates k x) g.2 t.1.1 t.1.2.1 t.1.2.2).labels =
        (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) := by
    intro t
    by_cases hp : p = t.1.1 ∨ p = t.1.2.1 ∨ p = t.1.2.2
    · obtain ⟨u, v, hu, hv, huv, ht, hf⟩ := exists_corners_of_mem t hp
      rw [starStates_eq k p _ hu hv huv t.2.1 t.2.2.1 ht]
      exact (mem_starStateSet k p _ hu hv huv rfl rfl t.2.1 t.2.2.1 ht).1
        (hfit u v ((hE u v).2 ⟨hu, hv, huv, hf⟩))
    · simp only [not_or] at hp
      rw [starStates_off k p _ hp.1 hp.2.1 hp.2.2 rfl, readStates_triangle]
      show (x.1 t.edge0, x.1 t.edge1, x.1 t.edge2) = _
      exact Prod.ext
        ((starLabels_off p _ hp.2.1 hp.2.2 g.1).trans (readLabels_edge k x t.edge0)).symm
        (Prod.ext ((starLabels_off p _ hp.1 hp.2.2 g.1).trans (readLabels_edge k x t.edge1)).symm
          ((starLabels_off p _ hp.1 hp.2.1 g.1).trans (readLabels_edge k x t.edge2)).symm)
  choose σ hσ using fun t => exists_stateIndex_eq ℓ t _ (hlab t)
  exact ⟨⟨ℓ, σ⟩, fun _ => rfl, fun t => (hσ t).symm⟩

section Bij

open scoped Classical

variable {T : Type uT} {corners : T → Fin 3 → Fin m} {R : Finset T}
  (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])
  {q a : Fin m} {γ : Route (Fin m) q a} [Fintype (SimpleClass C)]

variable (k p x) in
/-- The data of the link of `p` with the part of `x` off the star fixed. -/
abbrev linkOf : LinkData k C (Fin m) (SimpleClass C) (StateIndex k C) T :=
  starLink k p (readLabels k x) (readStates k x) corners R hR

variable (hV' : ∀ u, u ∈ (linkOf k p x hR).scopeVerts γ R ↔ p ≠ u ∧ {p, u} ∈ L.faces)
  (hE' : ∀ u v, s(u, v) ∈ (linkOf k p x hR).scopeEdges γ R ↔
    p ≠ u ∧ p ≠ v ∧ u ≠ v ∧ {p, u, v} ∈ L.faces)

include hV' hE' in
/-- **The labelled states that agree with `x` off the star of `p` are the colourings of its
link.** -/
theorem bijOn_starRead (g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)) :
    Set.BijOn (starRead k p ((linkOf k p x hR).scopeVerts γ R)
        ((linkOf k p x hR).scopeEdges γ R) g₀)
      {y | EqOffStar k p x y} ((linkOf k p x hR).extensions γ R g₀) := by
  classical
  refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun g hg => ?_⟩
  · rw [Finset.mem_coe, LinkData.mem_extensions]
    refine ⟨fun u hu => if_neg hu, fun e he => dif_neg fun h => he h.1, fun u v huv => ?_⟩
    obtain ⟨hu, hv, huv', hf⟩ := (hE' u v).1 huv
    obtain ⟨t, ht⟩ := exists_ordTriangle_at hu hv huv' hf
    have h := readsStar_starRead (g₀ := g₀) hV' hE' hy
    refine (mem_starStateSet k p _ hu hv huv' rfl rfl t.2.1 t.2.2.1 ht).2 ?_
    rw [starRead_snd hE' y hu hv huv' ht]
    exact Prod.ext (h.1 t.edge0).symm (Prod.ext (h.1 t.edge1).symm (h.1 t.edge2).symm)
  · have h := readsStar_starRead (g₀ := g₀) hV' hE' hy
    rw [he] at h
    exact h.unique (readsStar_starRead hV' hE' hy')
  · rw [Finset.mem_coe, LinkData.mem_extensions] at hg
    obtain ⟨y, hy⟩ := exists_readsStar (g := g) hE' hg.2.2
    refine ⟨y, hy.eqOffStar, Prod.ext (funext fun u => ?_) (funext fun e => ?_)⟩
    · by_cases hu : u ∈ (linkOf k p x hR).scopeVerts γ R
      · obtain ⟨hpu, hf⟩ := (hV' u).1 hu
        rcases hpu.lt_or_gt with hlt | hlt
        · refine (starRead_fst hV' y (e := ⟨(p, u), hlt, hf⟩) (Or.inl rfl)).trans
            ((hy.1 _).symm.trans ?_)
          simp [starLabels]
        · refine (starRead_fst hV' y (e := ⟨(u, p), hlt, by rwa [Finset.pair_comm]⟩)
            (Or.inr rfl)).trans ((hy.1 _).symm.trans ?_)
          simp [starLabels, hlt.ne]
      · exact (if_neg hu).trans (hg.1 u hu).symm
    · induction e using Sym2.ind with | _ u v => ?_
      by_cases he : s(u, v) ∈ (linkOf k p x hR).scopeEdges γ R
      · obtain ⟨hu, hv, huv, hf⟩ := (hE' u v).1 he
        obtain ⟨t, ht⟩ := exists_ordTriangle_at hu hv huv hf
        rw [starRead_snd hE' y hu hv huv ht, ← hy.2 t,
          starStates_eq k p _ hu hv huv t.2.1 t.2.2.1 ht]
      · exact (dif_neg fun h => he h.1).trans (hg.2.1 _ he).symm

include hV' hE' in
/-- A sum over the labelled states that agree with `x` off the star, over the colourings of the
link. -/
theorem sum_eqOffStar [Fintype (LabelledState k C L)] {M : Type*} [AddCommMonoid M]
    (g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C))
    (F : LabelledState k C L → M)
    (F' : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) → M)
    (hF : ∀ y g, g ∈ (linkOf k p x hR).extensions γ R g₀ → ReadsStar k p x y g → F y = F' g) :
    ∑ y ∈ Finset.univ.filter (EqOffStar k p x), F y =
      ∑ g ∈ (linkOf k p x hR).extensions γ R g₀, F' g := by
  have hb := bijOn_starRead hR hV' hE' g₀
  refine Finset.sum_bij (fun y _ => starRead k p ((linkOf k p x hR).scopeVerts γ R)
    ((linkOf k p x hR).scopeEdges γ R) g₀ y) (fun y hy => hb.1 (Finset.mem_filter.1 hy).2)
    (fun y hy y' hy' h => hb.2.1 (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2 h)
    (fun g hg => ?_) fun y hy => hF y _ (hb.1 (Finset.mem_filter.1 hy).2)
      (readsStar_starRead hV' hE' (Finset.mem_filter.1 hy).2)
  obtain ⟨y, hy, rfl⟩ := hb.2.2 hg
  exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩, rfl⟩

end Bij

section Tetrahedra

/-- An ordered tetrahedron is determined by its vertices. -/
theorem ordTetrahedron_ext {σ σ' : L.OrdTetrahedron}
    (h : Finset.univ.image σ.toFun = Finset.univ.image σ'.toFun) : σ = σ' := by
  have hmono : ∀ τ : L.OrdTetrahedron, StrictMono τ.toFun := fun τ =>
    Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [τ.2.1, τ.2.2.1, τ.2.2.2.1]
  have hcard : (Finset.univ.image σ.toFun).card = 4 := by
    rw [Finset.card_image_of_injective _ (hmono σ).injective]
    rfl
  have h₁ := Finset.orderEmbOfFin_unique hcard
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hmono σ)
  have h₂ := Finset.orderEmbOfFin_unique hcard
    (fun i => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hmono σ')
  have hf : σ.toFun = σ'.toFun := h₁.trans h₂.symm
  exact Subtype.ext (Prod.ext (congrFun hf 0) (Prod.ext (congrFun hf 1)
    (Prod.ext (congrFun hf 2) (congrFun hf 3))))

/-- Four distinct vertices of a simplex in increasing order. -/
theorem exists_ordTetrahedron {w : Fin 4 → Fin m} (hw : Function.Injective w)
    (hf : Finset.univ.image w ∈ L.faces) :
    ∃ σ : L.OrdTetrahedron, Finset.univ.image σ.toFun = Finset.univ.image w := by
  have hcard : (Finset.univ.image w).card = 4 := by
    rw [Finset.card_image_of_injective _ hw]
    rfl
  set e := (Finset.univ.image w).orderEmbOfFin hcard
  have himg : Finset.univ.image ![e 0, e 1, e 2, e 3] = Finset.univ.image w := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      fin_cases i <;> exact Finset.orderEmbOfFin_mem _ _ _
    · rw [Finset.card_image_of_injective _ hw, Finset.card_image_of_injective]
      rw [show ![e 0, e 1, e 2, e 3] = e from funext fun i => by fin_cases i <;> rfl]
      exact e.injective
  refine ⟨⟨(e 0, e 1, e 2, e 3), e.strictMono (by decide), e.strictMono (by decide),
    e.strictMono (by decide), ?_⟩, himg⟩
  convert himg ▸ hf using 1
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

/-- The image of four values, the first split off. -/
theorem image_cons (a b c d : Fin m) :
    Finset.univ.image ![a, b, c, d] = insert a (Finset.univ.image ![b, c, d]) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

/-- The image of three values. -/
theorem image_three (c : Fin 3 → Fin m) :
    Finset.univ.image ![c 0, c 1, c 2] = Finset.univ.image c := by
  congr
  funext i
  fin_cases i <;> rfl

/-- Triangles of a link with the same tetrahedron have the same corners. -/
theorem image_corners_eq {c c' : Fin 3 → Fin m}
    (hc : Function.Injective ![p, c 0, c 1, c 2]) (hc' : Function.Injective ![p, c' 0, c' 1, c' 2])
    (h : Finset.univ.image ![p, c 0, c 1, c 2] = Finset.univ.image ![p, c' 0, c' 1, c' 2]) :
    Finset.univ.image c = Finset.univ.image c' := by
  have hp : ∀ {d : Fin 3 → Fin m}, Function.Injective ![p, d 0, d 1, d 2] →
      p ∉ Finset.univ.image d := fun {d} hd hmem => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    fin_cases i
    exacts [hd.ne (show (1 : Fin 4) ≠ 0 by decide) hi, hd.ne (show (2 : Fin 4) ≠ 0 by decide) hi,
      hd.ne (show (3 : Fin 4) ≠ 0 by decide) hi]
  rw [image_cons, image_cons, image_three, image_three] at h
  have := congrArg (fun s : Finset (Fin m) => s.erase p) h
  simpa [Finset.erase_insert (hp hc), Finset.erase_insert (hp hc')] using this

/-- A tetrahedron at `p` has a positive order beginning with `p`. -/
theorem exists_positive_at {Q : Set (Fin 4 → Fin m)} (hQ : L.IsOrientation Q)
    (σ : L.OrdTetrahedron) (hp : p ∈ Finset.univ.image σ.toFun) :
    ∃ c : Fin 3 → Fin m, ![p, c 0, c 1, c 2] ∈ Q ∧
      Finset.univ.image σ.toFun = Finset.univ.image ![p, c 0, c 1, c 2] := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hp
  have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
  let v : Fin 4 → Fin m := σ.toFun ∘ Equiv.swap 0 i
  have hv : Function.Injective v := hmono.injective.comp (Equiv.injective _)
  have himg : ∀ τ : Equiv.Perm (Fin 4),
      Finset.univ.image (v ∘ τ) = Finset.univ.image σ.toFun := fun τ => by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, v]
    exact (τ.trans (Equiv.swap 0 i)).exists_congr_left.trans (by simp)
  have hf : Finset.univ.image v ∈ L.faces := by
    rw [show v = v ∘ (Equiv.refl _) from rfl, himg]
    convert σ.2.2.2.2 using 1
    ext z
    simp [OrdTetrahedron.toFun, Fin.exists_fin_succ, eq_comm]
  have hv0 : v 0 = p := by simp [v, hi]
  obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : Equiv.Perm (Fin 4), v ∘ τ ∈ Q ∧ τ 0 = 0 := by
    by_cases hvQ : v ∈ Q
    · exact ⟨Equiv.refl _, hvQ, rfl⟩
    · refine ⟨Equiv.swap 2 3, (hQ.comp_perm_mem_iff hv hf _).2 ?_, rfl⟩
      simp [hvQ, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
  have he : ![p, v (τ 1), v (τ 2), v (τ 3)] = v ∘ τ := by
    funext j
    fin_cases j <;> simp [hτ0, hv0]
  exact ⟨![v (τ 1), v (τ 2), v (τ 3)], (show ![p, v (τ 1), v (τ 2), v (τ 3)] ∈ Q from he ▸ hτ),
    ((congrArg (Finset.univ.image) (show ![p, v (τ 1), v (τ 2), v (τ 3)] = v ∘ τ from he)).trans
      (himg τ)).symm⟩

end Tetrahedra

section Weight

variable [Fintype (SimpleClass C)] {Q : Set (Fin 4 → Fin m)}

open Classical in
/-- **The weight of a tetrahedron at `p`**, read from its positive order beginning with `p`. -/
theorem tetrahedronWeight_eq_starWeight (hQ : L.IsOrientation Q) (h : ReadsStar k p x y g)
    (σ : L.OrdTetrahedron) {c : Fin 3 → Fin m} (hc : ![p, c 0, c 1, c 2] ∈ Q)
    (himg : Finset.univ.image σ.toFun = Finset.univ.image ![p, c 0, c 1, c 2]) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (y.1 e)) y.2 σ =
      starWeight k p (readLabels k x) (readStates k x) c g := by
  set w : Fin 4 → Fin m := ![p, c 0, c 1, c 2]
  have hinj : Function.Injective w := (hQ.1 _ hc).1
  have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
  have hex : ∀ i, ∃ j, w j = σ.toFun i := fun i => by
    have : σ.toFun i ∈ Finset.univ.image w := himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa using this
  choose f hf using hex
  have hfi : Function.Injective f := fun i j hij =>
    hmono.injective (by rw [← hf i, ← hf j, hij])
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have hτ : w ∘ τ = σ.toFun := funext hf
  rw [tetrahedronWeight_eq_tetScalar]
  refine Eq.trans ?_ (dif_pos hinj).symm
  rw [← (isEquivariant_modelState k (starLabels p (readLabels k x) g.1)
    (starStates k p (readStates k x) g.2)).weightAt_perm
      (O := modelEdges k (starLabels p (readLabels k x) g.1)) (scalarTraceForm_cyclic k) τ false w
        hinj]
  simp only [hτ]
  rw [weightAt_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) _ (stateVec k) (stateCovec k) (isDualPair_stateVec k)
    _ σ.toFun hmono]
  have hsign : σ.toFun ∈ Qᶜ ↔ (false ^^ decide (Equiv.Perm.sign τ = -1)) = true := by
    rw [Set.mem_compl_iff, ← hτ, hQ.comp_perm_mem_iff hinj (hQ.1 _ hc).2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs, hc]
  unfold tetScalar
  by_cases hmem : σ.toFun ∈ Qᶜ
  case' pos => rw [if_pos hmem, if_pos (hsign.1 hmem)]
  case' neg => rw [if_neg hmem, if_neg (hsign.not.1 hmem)]
  all_goals
    congr 1
    all_goals first
      | exact (h.1 _).symm
      | exact (h.2 _).symm

open Classical in
/-- The weight of a tetrahedron off `p` depends only on the part off the star. -/
theorem tetrahedronWeight_eq_of_eqOffStar (h : EqOffStar k p x y) (P : Set (Fin 4 → Fin m))
    (σ : L.OrdTetrahedron) (hσ : p ∉ Finset.univ.image σ.toFun) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
        (fun e => label k (y.1 e)) y.2 σ =
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
        (fun e => label k (x.1 e)) x.2 σ := by
  rw [tetrahedronWeight_eq_tetScalar, tetrahedronWeight_eq_tetScalar]
  have hne : ∀ i, p ≠ σ.toFun i := fun i e =>
    hσ (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h0 : p ≠ σ.1.1 := hne 0
  have h1 : p ≠ σ.1.2.1 := hne 1
  have h2 : p ≠ σ.1.2.2.1 := hne 2
  have h3 : p ≠ σ.1.2.2.2 := hne 3
  unfold tetScalar
  beta_reduce
  rw [h.1 σ.face3.edge2 h0 h1, h.1 σ.face3.edge1 h0 h2, h.1 σ.face3.edge0 h1 h2,
    h.1 σ.face0.edge0 h2 h3, h.1 σ.face0.edge1 h1 h3, h.1 σ.face1.edge1 h0 h3,
    h.2 σ.face0 h1 h2 h3, h.2 σ.face1 h0 h2 h3, h.2 σ.face2 h0 h1 h3, h.2 σ.face3 h0 h1 h2]

variable {n n' : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

variable (p) in
open Classical in
/-- The factor of a labelled state that does not see the star of `p`. -/
def offWeight (x : LabelledState k C L) : k :=
  (∏ᶠ z : Fin m, cellFactor k (z ∈ Set.range W.source) (z ∈ Set.range W.target)
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
    (∏ᶠ e : L.OrdEdge, if p = e.1.1 ∨ p = e.1.2 then 1 else
      cellFactor k (e ∈ Set.range W.sourceEdge) (e ∈ Set.range W.targetEdge)
        (PivotalCategoryB.scalarDim k (x.1 e).out) (r.1 (x.1 e))) *
    ∏ᶠ σ : L.OrdTetrahedron, if p ∈ Finset.univ.image σ.toFun then 1 else
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (x.1 e)) x.2 σ

variable (p) in
/-- The factor of the edge from `p` to `u` with the colour `a`. -/
def starEdgeFactor (u : Fin m) (a : SimpleClass C) : k :=
  cellFactor k (s(p, u) ∈ Set.range fun e : K.OrdEdge => s(W.source e.1.1, W.source e.1.2))
    (s(p, u) ∈ Set.range fun e : K'.OrdEdge => s(W.target e.1.1, W.target e.1.2))
    (PivotalCategoryB.scalarDim k a.out) (r.1 a)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [Fintype (SimpleClass C)] [Fintype ι] in
/-- The images of the edges of an end, as pairs of vertices. -/
theorem mem_range_mapEdge_iff {l : ℕ} {A : PreAbstractSimplicialComplex (Fin l)}
    (f : Fin l → Fin m) (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces)
    (e : L.OrdEdge) :
    e ∈ Set.range (mapEdge f hf hA) ↔
      s(e.1.1, e.1.2) ∈ Set.range fun d : A.OrdEdge => s(f d.1.1, f d.1.2) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    rcases Sym2.eq_iff.1 hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨d, Subtype.ext (Prod.ext h₁ h₂)⟩
    · have := e.2.1
      rw [← h₁, ← h₂] at this
      exact absurd this (hf d.2.1).asymm

variable {T : Type uT} {corners : T → Fin 3 → Fin m} {R : Finset T}
  (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
  (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)
  (hall : ∀ a b c, ![p, a, b, c] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {a, b, c})

omit [Fintype ι] in
include hpos hinj hall hV in
open Classical in
/-- **The weight splits**: a factor off the star, the weights of the tetrahedra at `p` and the
factors of the edges at `p`. -/
theorem stateWeight_eq_offWeight_mul (h : ReadsStar k p x y g) :
    W.stateWeight k r D y = offWeight p W r D x *
      (∏ t ∈ R, starWeight k p (readLabels k x) (readStates k x) (corners t) g) *
        ∏ u ∈ Vl, starEdgeFactor p W r u (g.1 u) := by
  have hQ := W.isOrientation
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTetrahedron := Subtype.finite
  let : Fintype L.OrdEdge := Fintype.ofFinite _
  let : Fintype L.OrdTetrahedron := Fintype.ofFinite _
  have hoff := h.eqOffStar
  have hedge : ∏ᶠ e : L.OrdEdge, cellFactor k (e ∈ Set.range W.sourceEdge)
      (e ∈ Set.range W.targetEdge) (PivotalCategoryB.scalarDim k (y.1 e).out) (r.1 (y.1 e)) =
      (∏ᶠ e : L.OrdEdge, if p = e.1.1 ∨ p = e.1.2 then 1 else
        cellFactor k (e ∈ Set.range W.sourceEdge) (e ∈ Set.range W.targetEdge)
          (PivotalCategoryB.scalarDim k (x.1 e).out) (r.1 (x.1 e))) *
        ∏ u ∈ Vl, starEdgeFactor p W r u (g.1 u) := by
    simp only [finprod_eq_prod_of_fintype]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : L.OrdEdge => p = e.1.1 ∨ p = e.1.2), mul_comm]
    congr 1
    · rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : p = e.1.1 ∨ p = e.1.2
      · rw [if_neg (not_not.2 he), if_pos he]
      · rw [if_pos he, if_neg he]
        simp only [not_or] at he
        rw [hoff.1 e he.1 he.2]
    · refine Finset.prod_bij (fun e _ => if p = e.1.1 then e.1.2 else e.1.1) (fun e he => ?_)
        (fun e he e' he' hee => ?_) (fun u hu => ?_) fun e he => ?_
      · rcases (Finset.mem_filter.1 he).2 with hp | hp
        · simp only [if_pos hp, hV]
          exact ⟨hp ▸ e.2.1.ne, hp ▸ e.2.2⟩
        · have hne : p ≠ e.1.1 := hp ▸ e.2.1.ne'
          simp only [if_neg hne, hV]
          exact ⟨hne, by rw [Finset.pair_comm, hp]; exact e.2.2⟩
      · obtain ⟨⟨a, b⟩, hab, hf⟩ := e
        obtain ⟨⟨a', b'⟩, hab', hf'⟩ := e'
        have h₁ := (Finset.mem_filter.1 he).2
        have h₂ := (Finset.mem_filter.1 he').2
        dsimp only at hab hab' h₁ h₂ hee
        refine Subtype.ext ?_
        simp only [Prod.mk.injEq]
        split_ifs at hee <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> grind
      · obtain ⟨hpu, hf⟩ := (hV u).1 hu
        rcases hpu.lt_or_gt with hlt | hlt
        · exact ⟨⟨(p, u), hlt, hf⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩, by simp⟩
        · exact ⟨⟨(u, p), hlt, by rwa [Finset.pair_comm]⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩, by simp [hlt.ne']⟩
      · have hy := h.1 e
        rw [starEdgeFactor, mem_range_mapEdge_iff, mem_range_mapEdge_iff]
        rcases (Finset.mem_filter.1 he).2 with hp | hp
        · rw [if_pos hp]
          rw [starLabels, if_pos hp.symm] at hy
          rw [hy]
          simp only [hp]
        · have hne : p ≠ e.1.1 := hp ▸ e.2.1.ne'
          rw [if_neg hne]
          rw [starLabels, if_neg hne.symm, if_pos hp.symm] at hy
          rw [hy, Sym2.eq_swap (a := p)]
          simp only [hp]
  have htet : ∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight
        (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (y.1 e)) y.2 σ =
      (∏ᶠ σ : L.OrdTetrahedron, if p ∈ Finset.univ.image σ.toFun then 1 else
        (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
          (fun e => label k (x.1 e)) x.2 σ) *
        ∏ t ∈ R, starWeight k p (readLabels k x) (readStates k x) (corners t) g := by
    simp only [finprod_eq_prod_of_fintype]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : L.OrdTetrahedron => p ∈ Finset.univ.image σ.toFun), mul_comm]
    congr 1
    · rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun σ _ => ?_
      by_cases hσ : p ∈ Finset.univ.image σ.toFun
      · rw [if_neg (not_not.2 hσ), if_pos hσ]
      · rw [if_pos hσ, if_neg hσ]
        exact tetrahedronWeight_eq_of_eqOffStar hoff _ σ hσ
    · choose sortTet hsort using fun (t : T) (ht : t ∈ R) =>
        exists_ordTetrahedron (hQ.1 _ (hpos t ht)).1 (hQ.1 _ (hpos t ht)).2
      refine (Finset.prod_bij sortTet (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        (fun t ht t' ht' hee => hinj ht ht' ?_) (fun σ hσ => ?_) fun t ht => ?_).symm
      · rw [hsort t ht]
        exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
      · exact image_corners_eq (hQ.1 _ (hpos t ht)).1 (hQ.1 _ (hpos t' ht')).1
          (by rw [← hsort t ht, ← hsort t' ht', hee])
      · obtain ⟨c, hc, hcimg⟩ :=
          exists_positive_at hQ σ (Finset.mem_filter.1 hσ).2
        obtain ⟨t, ht, he⟩ := hall _ _ _ hc
        refine ⟨t, ht, ordTetrahedron_ext ?_⟩
        rw [hsort t ht, hcimg, image_cons, image_cons, image_three, image_three, he]
        ext z
        simp [Fin.exists_fin_succ, eq_comm]
      · exact (tetrahedronWeight_eq_starWeight hQ h _ (hpos t ht) (hsort t ht)).symm
  rw [TuraevViro.RelativeComplex.stateWeight, TuraevViro.RelativeComplex.cellWeight, hedge,
    htet, offWeight]
  ring

end Weight

end ShortProofs.TuraevViroExtended
