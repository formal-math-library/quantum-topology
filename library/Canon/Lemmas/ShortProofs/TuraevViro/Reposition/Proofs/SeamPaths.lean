/-
The spine of a seamed tree along its paths and circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Fan
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedPaths
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidBand
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamVerts

/-!
# The spine of a seamed tree along paths and circles

An arc of the rim through a seam has the steps of the glued path.  When the arcs of the rim of a
band on a triangulated surface run along the steps of paths, every step is an edge of the spine,
and every edge of the spine is such a step or lies on the circles.

## Main results

* `map_val_seamArc`: **the steps of an arc through a seam.**
* `IsSubdividedRim.exists_step_dart`: every step is on the spine.
* `IsBandIn.step_or_onCircles`: **every spine edge is a step or on the circles.**
-/

open CategoryTheory MonoidalCategory StringNet PreAbstractSimplicialComplex Set Function
open TuraevViro BordismB

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- The pairs of two lists in a row: those of each and the one between. -/
theorem pairs_append_of_ne_nil {U : Type*} {l m : List U} (hl : l ≠ []) (hm : m ≠ []) :
    pairs (l ++ m) = pairs l ++ (l.getLast hl, m.head hm) :: pairs m := by
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hm
  conv_lhs => rw [← List.dropLast_append_getLast hl]
  rw [List.append_assoc, List.singleton_append, pairs_append_cons,
    List.dropLast_append_getLast hl, pairs_cons_cons]
  rfl

section Arc

variable {n n₀ n₁ mA mR : ℕ} {ι ι₀ ι₁ Rm Rm₀ Rm₁ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁} {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n}
  (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁) {j : Rm → K.Dart} {j₀ : Rm₀ → K₀.Dart}
  {j₁ : Rm₁ → K₁.Dart} {vR : Fin (mR + 1) → Fin n₀} {vA : Fin (mA + 1) → Fin n₁}
  {F : List Rm₀} {A : List Rm₁} {u : K.Dart}

/-- **The steps of an arc through a seam** are those of the glued path. -/
theorem map_val_seamArc {L : List Rm} (hA : A ≠ []) (hF : F ≠ [])
    (hmap : L.map j = F.map (f₀.dart ∘ j₀) ++ u :: A.map (f₁.dart ∘ j₁))
    (hu : u.1 = (i₀ (j₀ (F.getLast hF)).1.2, i₁ (j₁ (A.head hA)).1.1))
    (hvR : F.map (fun b => (j₀ b).1) = pairs (List.ofFn vR))
    (hvA : A.map (fun b => (j₁ b).1) = pairs (List.ofFn vA)) :
    L.map (fun b => (j b).1) = pairs (List.ofFn (gluedPath i₁ i₀ vA vR)) := by
  have hR0 : (List.ofFn vR).map i₀ ≠ [] := by simp
  have hA0 : (List.ofFn vA).map i₁ ≠ [] := by simp
  have hlast : (j₀ (F.getLast hF)).1.2 = (List.ofFn vR).getLast (by simp) := by
    have e := congrArg (fun l => (l.map Prod.snd).getLast?) hvR
    simp only [List.map_map] at e
    rw [List.ofFn_succ, map_snd_pairs, List.getLast?_map, List.getLast?_eq_some_getLast hF] at e
    refine Option.some.inj (e.trans ?_)
    have hne : (List.ofFn fun a : Fin mR => vR a.succ) ≠ [] := fun e' => by
      rw [List.ofFn_succ, e', pairs_singleton] at hvR
      exact hF (List.map_eq_nil_iff.1 hvR)
    rw [List.getLast?_eq_some_getLast hne]
    simp only [List.ofFn_succ, List.getLast_cons hne]
  have hhead : (j₁ (A.head hA)).1.1 = (List.ofFn vA).head (by simp) := by
    have e := congrArg (fun l => (l.map Prod.fst).head?) hvA
    simp only [List.map_map] at e
    have hne : (List.ofFn fun a : Fin mA => vA a.succ) ≠ [] := fun e' => by
      rw [List.ofFn_succ, e', pairs_singleton] at hvA
      exact hA (List.map_eq_nil_iff.1 hvA)
    rw [List.ofFn_succ, map_fst_pairs, List.dropLast_cons_of_ne_nil hne, List.head?_cons,
      List.head?_map, List.head?_eq_some_head hA] at e
    simpa using e
  have hfun : (fun b => (j b).1) = Subtype.val ∘ j := rfl
  rw [ofFn_gluedPath, pairs_append_of_ne_nil hR0 hA0, hfun, ← List.map_map, hmap]
  simp only [pairs_map, ← hvR, ← hvA, List.map_append, List.map_cons, List.map_map]
  congr 1
  congr 1
  rw [hu, List.getLast_map, List.head_map, hlast, hhead]

end Arc

section Spine

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A step of a path along arcs of a band is on the spine. -/
theorem IsSubdividedRim.exists_step_dart {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {Rm κ ι : Type} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {S : _root_.TuraevViro.DiscClosure K P v} {Sh : BandShape C Rm κ} {Y : ι → Center C}
    {Γ : Set K.OrdEdge} {j : Rm → K.Dart} {σ : κ → ι}
    (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun c => Sum.inr (σ c))
    {m : ℕ} {w : Fin (m + 1) → Fin n} {L : List Rm}
    (hL : L.map (fun b => (j b).1) = pairs (List.ofFn w)) (a : Fin m) :
    ∃ d : K.Dart, d.edge ∈ Γ ∧ d.1 = (w a.castSucc, w a.succ) := by
  have hmem : (w a.castSucc, w a.succ) ∈ pairs (List.ofFn w) := by
    have key : ∀ {m : ℕ} (w : Fin (m + 1) → Fin n) (a : Fin m),
        (w a.castSucc, w a.succ) ∈ pairs (List.ofFn w) := fun {m} => by
      induction m with
      | zero => exact fun _ a => a.elim0
      | succ m ih =>
        intro w a
        rw [List.ofFn_succ, List.ofFn_succ, pairs_cons_cons,
          ← List.ofFn_succ (f := fun i => w i.succ)]
        cases a using Fin.cases with
        | zero => exact List.mem_cons_self
        | succ a => exact List.mem_cons_of_mem _ (ih (fun i => w i.succ) a)
    exact key w a
  rw [← hL, List.mem_map] at hmem
  obtain ⟨b, -, hb⟩ := hmem
  exact ⟨j b, h.cutRim.edge_rim b, hb⟩

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {Rm κ : Type} {Sh : BandShape C Rm κ} {Y : ι → Center C} {idx : κ → ι}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {pair : Rm → Rm} {b₀ : Rm} {Tr : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}

/-- **A spine edge is a step of a path or on the circles.** -/
theorem IsBandIn.step_or_onCircles
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y) Γ j
      fun i => Sum.inr (idx i))
    (hf : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hrim : IsSubdividedRim Sh pair b₀ Tr arcs cs segs)
    (hp : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b)) {L : ℕ} {α : Type}
    {w : α → Fin (L + 1) → Fin T.triangulation.numVertices}
    (hw : ∀ A ∈ arcs, ∀ b ∈ A, ∃ l, (j b).1 ∈ pairs (List.ofFn (w l)))
    (d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart) (hd : d.edge ∈ Γ) :
    (∃ l, ∃ a : Fin L, ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2} := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, j b = d ∨ j b = T.closure.toMap.flip d := by
    rcases hf.face_or d hd with e | e
    · obtain ⟨b, rfl⟩ := h.cutRim.mem_range.2 ⟨by obtain ⟨t, ht⟩ := e; rw [← ht]; rfl, hd⟩
      exact ⟨b, Or.inl rfl⟩
    · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨by obtain ⟨t, ht⟩ := e; rw [← ht]; rfl,
        by rw [CombinatorialMapB.edge_flip_eq]; exact hd⟩
      exact ⟨b, Or.inr hb⟩
  have hset : ∀ e : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (e = d ∨ e = T.closure.toMap.flip d) →
      ({d.1.1, d.1.2} : Finset (Fin T.triangulation.numVertices)) = {e.1.1, e.1.2} := by
    rintro _ (rfl | rfl)
    · rfl
    · exact Finset.pair_comm _ _
  have harc : ∀ A ∈ arcs, ∀ c ∈ A, (j c = d ∨ j c = T.closure.toMap.flip d) →
      ∃ l, ∃ a : Fin L, ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ} := by
    intro A hA c hc e
    obtain ⟨l, hl⟩ := hw A hA c hc
    obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn hl
    exact ⟨l, a, by rw [hset _ e, ha]⟩
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (hrim.cover b)
  rcases List.mem_append.1 (hrim.segWord.perm.mem_iff.1 hA) with hA | hA
  · rcases hrim.arc_or_circle hA with ⟨hA', -⟩ | ⟨-, c, hc⟩
    · exact Or.inl (harc A hA' b hbA hb)
    · have hface : T.closure.toMap.face (T.closure.toMap.flip (j b)) = Sum.inr (idx c) := by
        have hm : T.closure.toMap.flip (j b) ∈
            walk T.closure.toMap (T.closure.base.1 (Sum.inr (idx c))) := by
          rw [← h.side_eq]
          exact List.mem_map_of_mem (by rw [hc]; simpa using hbA)
        exact ((mem_walk_iff T.closure.toMap _ _).1 hm).trans (T.closure.base.2 _)
      refine Or.inr ?_
      rw [hset _ hb]
      exact (onCircles_pair_iff (j b)).2 (Or.inr ⟨idx c, hface⟩)
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hA
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbA)
    have hne : pair c ≠ c := fun e => hrim.notMem_map_pair (List.mem_append_left _ hX) hc
      (List.mem_map.2 ⟨c, List.mem_flatten.2 ⟨X, hX, hc⟩, e⟩)
    rw [← hp c hne] at hb
    refine Or.inl (harc X hX c hc ?_)
    rcases hb with e | e
    · exact Or.inr (by rw [← e, T.closure.toMap.flip_flip])
    · exact Or.inl (T.closure.toMap.flip.injective e)

end Spine

end ShortProofs.TuraevViroExtended
