/-
The covering of a graph by the edge paths without backtracks.
-/
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Topology.Covering.Basic

/-!
# The covering by reduced edge paths

Over the graph of a fat graph lies the graph whose darts are the darts with an edge path without
backtracks, the reversal putting the reversed dart in front.  It is a covering, and its
automorphisms append paths at the far end.

* `Surface.FatGraph.ReducedWord`, `Surface.FatGraph.pushEquiv`: the fibre and the action of darts.
* `Surface.FatGraph.Cover`, `Surface.FatGraph.Cover.proj`: the covering graph.
* `Surface.FatGraph.Cover.isCoveringMap_proj`: it is a covering.
* `Surface.FatGraph.Cover.deck`: appending a fixed path.
-/

noncomputable section

open unitInterval Set
open scoped Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The edge paths without backtracks. -/
def ReducedWord (G : FatGraph) : Type :=
  {l : List G.Dart // G.IsReduced l}

instance (G : FatGraph) : Nonempty G.ReducedWord := ⟨⟨[], List.IsChain.nil⟩⟩

instance (G : FatGraph) : TopologicalSpace G.ReducedWord := ⊥

instance (G : FatGraph) : DiscreteTopology G.ReducedWord := ⟨rfl⟩

/-- A dart put in front of the paths without backtracks, with cancellation. -/
def pushEquiv (a : G.Dart) : G.ReducedWord ≃ G.ReducedWord where
  toFun l := ⟨G.push a l.1, isReduced_push a l.2⟩
  invFun l := ⟨G.push (G.τ a) l.1, isReduced_push _ l.2⟩
  left_inv l := Subtype.ext <| by simpa only [G.τ_τ] using push_push (G.τ a) l.2
  right_inv l := Subtype.ext <| push_push a l.2

theorem pushEquiv_τ_pushEquiv (a : G.Dart) (s : G.ReducedWord) :
    pushEquiv (G.τ a) (pushEquiv a s) = s :=
  (pushEquiv a).symm_apply_apply s

theorem pushEquiv_pushEquiv_τ (a : G.Dart) (s : G.ReducedWord) :
    pushEquiv a (pushEquiv (G.τ a) s) = s :=
  (pushEquiv a).apply_symm_apply s

/-- The identifications in the covering graph: along an edge the path of a point seen from the
head is that seen from the tail with the reversed dart in front. -/
inductive CoverGlue (G : FatGraph) :
    G.ReducedWord × G.Dart × I → G.ReducedWord × G.Dart × I → Prop
  | rev (s : G.ReducedWord) (d : G.Dart) (t : I) :
      CoverGlue G (s, d, t) (pushEquiv (G.τ d) s, G.τ d, σ t)
  | vertex (s : G.ReducedWord) (d : G.Dart) : CoverGlue G (s, d, 0) (s, G.σ d, 0)

/-- The covering graph. -/
def Cover (G : FatGraph) : Type :=
  Quot G.CoverGlue

instance (G : FatGraph) : TopologicalSpace G.Cover :=
  inferInstanceAs (TopologicalSpace (Quot G.CoverGlue))

namespace Cover

/-- The point of the covering graph over a point of a dart. -/
def mk (s : G.ReducedWord) (d : G.Dart) (t : I) : G.Cover :=
  Quot.mk _ (s, d, t)

theorem mk_rev (s : G.ReducedWord) (d : G.Dart) (t : I) :
    mk s d t = mk (pushEquiv (G.τ d) s) (G.τ d) (σ t) :=
  Quot.sound (CoverGlue.rev s d t)

theorem mk_σ (s : G.ReducedWord) (d : G.Dart) : mk s d 0 = mk s (G.σ d) 0 :=
  Quot.sound (CoverGlue.vertex s d)

/-- All darts at one vertex start at one point over it. -/
theorem mk_sameVertex (s : G.ReducedWord) {a b : G.Dart} (h : G.SameVertex a b) :
    mk s a 0 = mk s b 0 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [ih, pow_succ', Equiv.Perm.mul_apply, mk_σ]

/-- The projection to the graph. -/
def proj : G.Cover → G.Space :=
  Quot.lift (fun p => Space.mk p.2.1 p.2.2) <| by
    rintro _ _ (⟨s, d, t⟩ | ⟨s, d⟩)
    · exact Quot.sound (Glue.rev d t)
    · exact Quot.sound (Glue.vertex d)

@[simp] theorem proj_mk (s : G.ReducedWord) (d : G.Dart) (t : I) :
    proj (mk s d t) = Space.mk d t := rfl

theorem continuous_mk (s : G.ReducedWord) (d : G.Dart) : Continuous (mk s d) :=
  continuous_quot_mk.comp (by fun_prop)

theorem continuous_proj : Continuous (proj : G.Cover → G.Space) :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_snd)

/-- Over equal points of the graph lie the same points. -/
theorem exists_equiv_of_mk_eq {p q : G.Dart × I} (h : Space.mk p.1 p.2 = Space.mk q.1 q.2) :
    ∃ e : G.ReducedWord ≃ G.ReducedWord, ∀ s, mk s p.1 p.2 = mk (e s) q.1 q.2 := by
  replace h : Relation.EqvGen G.Glue p q := Quot.eqvGen_exact h
  induction h with
  | rel x y h =>
    cases h with
    | rev d t => exact ⟨pushEquiv (G.τ d), fun s => mk_rev s d t⟩
    | vertex d => exact ⟨Equiv.refl _, fun s => mk_σ s d⟩
  | refl x => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | symm x y _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e.symm, fun s => by simpa using (he (e.symm s)).symm⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨e.trans e', fun s => (he s).trans (he' (e s))⟩

/-! ### Coordinates -/

/-- The coordinate at the nearer end. -/
def endCoord : G.Cover → G.ReducedWord :=
  Quot.lift (fun p => if (p.2.2 : ℝ) < 1 / 2 then p.1
      else if 1 / 2 < (p.2.2 : ℝ) then pushEquiv (G.τ p.2.1) p.1
      else if Fintype.equivFin G.Dart p.2.1 < Fintype.equivFin G.Dart (G.τ p.2.1) then p.1
      else pushEquiv (G.τ p.2.1) p.1) <| by
    rintro _ _ (⟨s, d, t⟩ | ⟨s, d⟩)
    · have hne : Fintype.equivFin G.Dart (G.τ d) ≠ Fintype.equivFin G.Dart d :=
        fun h => G.τ_ne d ((Fintype.equivFin G.Dart).injective h)
      simp only [unitInterval.coe_symm_eq, G.τ_τ, pushEquiv_pushEquiv_τ]
      split_ifs <;> first | rfl | (exfalso; first | linarith | omega)
    · simp

/-- The coordinate at the tail of `d`, inside its edge. -/
def edgeCoord (d : G.Dart) : G.Cover → G.ReducedWord :=
  Quot.lift (fun p => if p.2.2 = 0 ∨ p.2.2 = 1 then Classical.arbitrary _
      else if p.2.1 = d then p.1
      else if p.2.1 = G.τ d then pushEquiv (G.τ p.2.1) p.1 else Classical.arbitrary _) <| by
    rintro _ _ (⟨s, e, t⟩ | ⟨s, e⟩)
    · simp only [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm (a := t = 1)]
      by_cases ht : t = 0 ∨ t = 1
      · simp [ht]
      simp only [if_neg ht, G.τ_τ, pushEquiv_pushEquiv_τ]
      by_cases h₁ : e = d
      · subst h₁
        simp [G.τ_ne]
      · by_cases h₂ : e = G.τ d
        · subst h₂
          simp [G.τ_τ, G.τ_ne]
        · have h₃ : G.τ e ≠ d := fun h => h₂ (by rw [← h, G.τ_τ])
          have h₄ : G.τ e ≠ G.τ d := fun h => h₁ (by simpa [G.τ_τ] using congrArg G.τ h)
          simp [h₁, h₂, h₃, h₄]
    · simp

/-! ### Stars and edges -/

/-- Points of darts in the open star of the vertex of `u`. -/
def StarCond (u : G.Dart) (p : G.Dart × I) : Prop :=
  (G.SameVertex u p.1 ∧ (p.2 : ℝ) < 1 / 2) ∨ (G.SameVertex u (G.τ p.1) ∧ 1 / 2 < (p.2 : ℝ))

theorem starCond_congr (u : G.Dart) : ∀ p q, G.Glue p q → (StarCond u p ↔ StarCond u q) := by
  rintro _ _ (⟨d, t⟩ | ⟨d⟩)
  · simp only [StarCond, G.τ_τ, unitInterval.coe_symm_eq]
    constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inr ⟨h, by linarith⟩
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩
    · exact Or.inl ⟨h, by linarith⟩
  · simp only [StarCond, Icc.coe_zero]
    constructor <;> rintro (⟨h, h'⟩ | ⟨-, h'⟩)
    · exact Or.inl ⟨h.trans (sameVertex_σ d), h'⟩
    · linarith
    · exact Or.inl ⟨h.trans (sameVertex_σ d).symm, h'⟩
    · linarith

/-- The open star of the vertex of `u`. -/
def star (u : G.Dart) : Set G.Space :=
  {x | Quot.liftOn x (StarCond u) fun p q h => propext (starCond_congr u p q h)}

theorem mk_mem_star {u : G.Dart} {a : G.Dart} {t : I} :
    Space.mk a t ∈ star u ↔ StarCond u (a, t) := Iff.rfl

theorem isOpen_starCond (u : G.Dart) : IsOpen {p : G.Dart × I | StarCond u p} := by
  have hc : Continuous fun p : G.Dart × I => (p.2 : ℝ) := by fun_prop
  refine (IsOpen.inter ((isOpen_discrete {a | G.SameVertex u a}).preimage continuous_fst)
    (isOpen_lt hc continuous_const)).union
    (IsOpen.inter ((isOpen_discrete {a | G.SameVertex u (G.τ a)}).preimage continuous_fst)
      (isOpen_lt continuous_const hc))

theorem isOpen_star (u : G.Dart) : IsOpen (star u) :=
  isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_starCond u)

/-- Points of darts inside the edge of `d`. -/
def EdgeCond (d : G.Dart) (p : G.Dart × I) : Prop :=
  (p.1 = d ∨ p.1 = G.τ d) ∧ ¬ (p.2 = 0 ∨ p.2 = 1)

theorem edgeCond_congr (d : G.Dart) : ∀ p q, G.Glue p q → (EdgeCond d p ↔ EdgeCond d q) := by
  rintro _ _ (⟨e, t⟩ | ⟨e⟩)
  · have h₁ : G.τ e = G.τ d ↔ e = d :=
      ⟨fun h => by simpa [G.τ_τ] using congrArg G.τ h, fun h => congrArg G.τ h⟩
    have h₂ : G.τ e = d ↔ e = G.τ d :=
      ⟨fun h => by rw [← h, G.τ_τ], fun h => by rw [h, G.τ_τ]⟩
    simp only [EdgeCond, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, h₁, h₂]
    tauto
  · simp [EdgeCond]

/-- The open edge of `d`. -/
def edge (d : G.Dart) : Set G.Space :=
  {x | Quot.liftOn x (EdgeCond d) fun p q h => propext (edgeCond_congr d p q h)}

theorem mk_mem_edge {d : G.Dart} {a : G.Dart} {t : I} :
    Space.mk a t ∈ edge d ↔ EdgeCond d (a, t) := Iff.rfl

theorem isOpen_edgeCond (d : G.Dart) : IsOpen {p : G.Dart × I | EdgeCond d p} :=
  IsOpen.inter ((isOpen_discrete {a | a = d ∨ a = G.τ d}).preimage continuous_fst)
    ((((Set.toFinite ({0, 1} : Set I)).isClosed).isOpen_compl).preimage continuous_snd)

theorem isOpen_edge (d : G.Dart) : IsOpen (edge d) :=
  isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_edgeCond d)

/-! ### The covering -/

/-- An open set with a coordinate, which is injective on the fibres and has continuous sections
on the darts, is evenly covered. -/
theorem exists_trivialization (V : Set G.Space) (hV : IsOpen V)
    (c : G.Cover → G.ReducedWord)
    (hopen : ∀ s, IsOpen {p : G.ReducedWord × G.Dart × I |
      Space.mk p.2.1 p.2.2 ∈ V ∧ c (mk p.1 p.2.1 p.2.2) = s})
    (hinj : ∀ s s' a t, Space.mk a t ∈ V → c (mk s a t) = c (mk s' a t) → s = s')
    (sec : G.ReducedWord → G.Dart × I → G.ReducedWord × G.Dart × I)
    (hsec : ∀ s, ContinuousOn (sec s) {p | Space.mk p.1 p.2 ∈ V})
    (hsec₁ : ∀ s p, Space.mk p.1 p.2 ∈ V → (sec s p).2 = p)
    (hsec₂ : ∀ s p, Space.mk p.1 p.2 ∈ V →
      c (mk (sec s p).1 (sec s p).2.1 (sec s p).2.2) = s) :
    ∃ e : Bundle.Trivialization G.ReducedWord (proj : G.Cover → G.Space), e.baseSet = V := by
  classical
  have : Nonempty (G.Space → G.Cover) :=
    ⟨fun x => mk (Classical.arbitrary _) (Quot.out x).1 0⟩
  have hU : ∀ i, IsOpen {z : G.Cover | proj z ∈ V ∧ c z = i} := fun i =>
    isQuotientMap_quot_mk.isOpen_preimage.1 (hopen i)
  refine ⟨IsOpen.trivializationDiscrete (f := (proj : G.Cover → G.Space))
    (fun i => {z : G.Cover | proj z ∈ V ∧ c z = i}) V hV (fun i W hW => ?_) ?_ ?_ ?_ ?_, rfl⟩
  · refine ⟨fun hW' => (hW'.preimage continuous_proj).inter (hU i), fun h => ?_⟩
    have h' : IsOpen ({p : G.Dart × I | Space.mk p.1 p.2 ∈ V} ∩
        sec i ⁻¹' (Quot.mk G.CoverGlue ⁻¹'
          (proj ⁻¹' W ∩ {z : G.Cover | proj z ∈ V ∧ c z = i}))) :=
      (hsec i).isOpen_inter_preimage (hV.preimage continuous_quot_mk)
        (h.preimage continuous_quot_mk)
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert h' using 1
    ext p
    constructor
    · intro hp
      have hpV : Space.mk p.1 p.2 ∈ V := hW hp
      have hpr : proj (mk (sec i p).1 (sec i p).2.1 (sec i p).2.2) = Space.mk p.1 p.2 := by
        rw [proj_mk, hsec₁ i p hpV]
      exact ⟨hpV, show proj (mk _ _ _) ∈ W by rw [hpr]; exact hp,
        show proj (mk _ _ _) ∈ V by rw [hpr]; exact hpV, hsec₂ i p hpV⟩
    · rintro ⟨hpV, hp, -⟩
      change proj (mk (sec i p).1 (sec i p).2.1 (sec i p).2.2) ∈ W at hp
      rwa [proj_mk, hsec₁ i p hpV] at hp
  · rintro i z ⟨hz, hzi⟩ z' ⟨-, hzi'⟩ hzz
    induction z using Quot.ind with
    | mk p =>
      induction z' using Quot.ind with
      | mk p' =>
        obtain ⟨e, he⟩ := exists_equiv_of_mk_eq (p := p.2) (q := p'.2) hzz
        change mk p.1 p.2.1 p.2.2 = mk p'.1 p'.2.1 p'.2.2
        have hV' : Space.mk p'.2.1 p'.2.2 ∈ V := by
          change proj (mk p.1 p.2.1 p.2.2) ∈ V at hz
          rwa [he p.1] at hz
        have hc : c (mk (e p.1) p'.2.1 p'.2.2) = c (mk p'.1 p'.2.1 p'.2.2) := by
          rw [← he p.1]
          exact hzi.trans hzi'.symm
        rw [he p.1, hinj _ _ _ _ hV' hc]
  · intro i x hx
    induction x using Quot.ind with
    | mk p =>
      refine ⟨mk (sec i p).1 (sec i p).2.1 (sec i p).2.2, ⟨?_, hsec₂ i p hx⟩, ?_⟩
      · rw [proj_mk, hsec₁ i p hx]
        exact hx
      · rw [proj_mk, hsec₁ i p hx]
        rfl
  · exact fun i j hij => Set.disjoint_left.2 fun z hi hj => hij (hi.2.symm.trans hj.2)
  · exact fun z hz => mem_iUnion.2 ⟨c z, hz, rfl⟩

theorem isCoveringMap_proj : IsCoveringMap (proj : G.Cover → G.Space) := by
  classical
  refine IsFiberBundle.isCoveringMap (F := G.ReducedWord) fun x => ?_
  induction x using Quot.ind with
  | mk q =>
  obtain ⟨a, t⟩ := q
  have hc : Continuous fun p : G.ReducedWord × G.Dart × I => (p.2.2 : ℝ) := by fun_prop
  by_cases ht : (t : ℝ) = 1 / 2
  · have hmem : Space.mk a t ∈ edge a := by
      refine mk_mem_edge.2 ⟨Or.inl rfl, ?_⟩
      change ¬ (t = 0 ∨ t = 1)
      rintro (h | h) <;> norm_num [h] at ht
    refine (exists_trivialization (edge a) (isOpen_edge a) (edgeCoord a) ?_ ?_
      (fun s p => (if p.1 = a then s else pushEquiv (G.τ a) s, p)) ?_ (fun _ _ _ => rfl) ?_).elim
      fun e he => ⟨e, he ▸ hmem⟩
    · intro s
      have : {p : G.ReducedWord × G.Dart × I | Space.mk p.2.1 p.2.2 ∈ edge a ∧
          edgeCoord a (mk p.1 p.2.1 p.2.2) = s} =
          {p | EdgeCond a p.2} ∩ (fun p : G.ReducedWord × G.Dart × I => (p.1, p.2.1)) ⁻¹'
            {r | (if r.2 = a then r.1 else pushEquiv (G.τ r.2) r.1) = s} := by
        ext ⟨r, b, u⟩
        refine and_congr_right fun h => ?_
        change (if u = 0 ∨ u = 1 then _ else _) = s ↔ _
        rw [if_neg h.2]
        rcases h.1 with rfl | rfl
        · simp
        · simp [G.τ_ne]
      rw [this]
      exact ((isOpen_edgeCond a).preimage continuous_snd).inter
        ((isOpen_discrete _).preimage (by fun_prop))
    · intro s s' b u hb h
      change (if u = 0 ∨ u = 1 then _ else _) = (if u = 0 ∨ u = 1 then _ else _) at h
      rw [if_neg hb.2, if_neg hb.2] at h
      rcases hb.1 with rfl | rfl
      · simpa using h
      · simpa [G.τ_ne] using h
    · intro s
      exact ((continuous_of_discreteTopology (f := fun b : G.Dart =>
        if b = a then s else pushEquiv (G.τ a) s)).comp continuous_fst).prodMk
          continuous_id |>.continuousOn
    · intro s p hp
      change (if p.2 = 0 ∨ p.2 = 1 then _ else _) = s
      rw [if_neg hp.2]
      rcases hp.1 with (h : p.1 = a) | (h : p.1 = G.τ a) <;>
        simp [h, G.τ_ne, G.τ_τ, pushEquiv_pushEquiv_τ]
  · obtain ⟨u, hmem⟩ : ∃ u, Space.mk a t ∈ star u := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨a, Or.inl ⟨SameVertex.refl G a, h⟩⟩
      · exact ⟨G.τ a, Or.inr ⟨SameVertex.refl G _, h⟩⟩
    refine (exists_trivialization (star u) (isOpen_star u) endCoord ?_ ?_
      (fun s p => (if (p.2 : ℝ) < 1 / 2 then s else pushEquiv p.1 s, p)) ?_
          (fun _ _ _ => rfl) ?_).elim
      fun e he => ⟨e, he ▸ hmem⟩
    · intro s
      have : {p : G.ReducedWord × G.Dart × I | Space.mk p.2.1 p.2.2 ∈ star u ∧
          endCoord (mk p.1 p.2.1 p.2.2) = s} = {p | StarCond u p.2} ∩
          (({p : G.ReducedWord × G.Dart × I | (p.2.2 : ℝ) < 1 / 2} ∩
            (fun p => (p.1, p.2.1)) ⁻¹' {r | r.1 = s}) ∪
          ({p | 1 / 2 < (p.2.2 : ℝ)} ∩
            (fun p => (p.1, p.2.1)) ⁻¹' {r | pushEquiv (G.τ r.2) r.1 = s})) := by
        ext ⟨r, b, v⟩
        refine and_congr_right fun h => ?_
        change (if (v : ℝ) < 1 / 2 then r else _) = s ↔ _
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · simp only [if_pos h, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage]
          refine ⟨fun hr => Or.inl ⟨h, hr⟩, fun hr => ?_⟩
          rcases hr with ⟨-, hr⟩ | ⟨hv, -⟩
          · exact hr
          · linarith
        · change 1 / 2 < (v : ℝ) at h
          have h' : ¬ (v : ℝ) < 1 / 2 := not_lt.2 h.le
          rw [if_neg h', if_pos h]
          refine ⟨fun hr => Or.inr ⟨h, hr⟩, fun hr => ?_⟩
          rcases hr with ⟨hv, -⟩ | ⟨-, hr⟩
          · exact absurd hv h'
          · exact hr
      rw [this]
      exact ((isOpen_starCond u).preimage continuous_snd).inter
        (((isOpen_lt hc continuous_const).inter
          ((isOpen_discrete _).preimage (by fun_prop))).union
        ((isOpen_lt continuous_const hc).inter ((isOpen_discrete _).preimage (by fun_prop))))
    · intro s s' b v hb h
      change (if (v : ℝ) < 1 / 2 then s else _) = (if (v : ℝ) < 1 / 2 then s' else _) at h
      rcases hb with ⟨-, hv⟩ | ⟨-, hv⟩
      · change (v : ℝ) < 1 / 2 at hv
        rwa [if_pos hv, if_pos hv] at h
      · change 1 / 2 < (v : ℝ) at hv
        simp only [if_neg (not_lt.2 hv.le), if_pos hv] at h
        exact (pushEquiv (G.τ b)).injective h
    · intro s p hp
      refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ continuousAt_id)
      rcases hp with ⟨-, hv⟩ | ⟨-, hv⟩
      · refine (continuousAt_const (y := s)).congr ?_
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : G.Dart × I => (p.2 : ℝ))
          continuous_const).mem_nhds hv] with q hq
        rw [if_pos hq]
      · refine ((continuous_of_discreteTopology (f := fun b : G.Dart => pushEquiv b s)).comp
          continuous_fst).continuousAt.congr ?_
        filter_upwards [(isOpen_lt continuous_const
          (by fun_prop : Continuous fun p : G.Dart × I => (p.2 : ℝ))).mem_nhds hv] with q hq
        rw [if_neg (not_lt.2 (le_of_lt hq))]
        rfl
    · intro s p hp
      change (if (p.2 : ℝ) < 1 / 2 then _ else _) = s
      rcases hp with ⟨-, hv⟩ | ⟨-, hv⟩
      · change (p.2 : ℝ) < 1 / 2 at hv
        simp only [if_pos hv]
      · change 1 / 2 < (p.2 : ℝ) at hv
        simp only [if_neg (not_lt.2 hv.le), if_pos hv, pushEquiv_τ_pushEquiv]

/-! ### Automorphisms -/

theorem reduce_append_right (a : G.Dart) (l m : List G.Dart) :
    G.reduce (G.push a l ++ m) = G.push a (G.reduce (l ++ m)) :=
  (pathEquiv_iff.1 ((pathEquiv_push a l).append (PathEquiv.refl m))).symm

/-- A path without backtracks followed by the path `m`. -/
def appendWord (m : List G.Dart) (s : G.ReducedWord) : G.ReducedWord :=
  ⟨G.reduce (s.1 ++ m), isReduced_reduce _⟩

theorem appendWord_pushEquiv (a : G.Dart) (m : List G.Dart) (s : G.ReducedWord) :
    appendWord m (pushEquiv a s) = pushEquiv a (appendWord m s) :=
  Subtype.ext (reduce_append_right a s.1 m)

/-- The automorphism appending the path `m`. -/
def deck (m : List G.Dart) : C(G.Cover, G.Cover) where
  toFun := Quot.map (fun p => (appendWord m p.1, p.2)) <| by
    rintro _ _ (⟨s, d, t⟩ | ⟨s, d⟩)
    · dsimp only
      rw [appendWord_pushEquiv]
      exact CoverGlue.rev _ d t
    · exact CoverGlue.vertex _ d
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (((continuous_of_discreteTopology (f := appendWord m)).comp continuous_fst).prodMk
      continuous_snd))

theorem deck_mk (m : List G.Dart) (s : G.ReducedWord) (d : G.Dart) (t : I) :
    deck m (mk s d t) = mk (appendWord m s) d t := rfl

@[simp] theorem proj_deck (m : List G.Dart) (z : G.Cover) : proj (deck m z) = proj z := by
  induction z using Quot.ind with
  | mk p => rfl

/-- The fibre over a vertex is made of the paths without backtracks. -/
theorem mk_injective (a : G.Dart) {s s' : G.ReducedWord} (h : mk s a 0 = mk s' a 0) : s = s' := by
  have h' := congrArg endCoord h
  simpa [endCoord, mk] using h'

end Cover

end FatGraph

end Surface

end
