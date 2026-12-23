/-
Labelled codes with an auxiliary strand and two markers, and the weights that they give.
-/
import Canon.Lemmas.Reidemeister.LabelledCode
import Canon.Lemmas.Reidemeister.PatternCode
import Canon.Lemmas.Reidemeister.Weighted.Path
import Canon.Lemmas.Reidemeister.Weighted.Reduce
import Mathlib.Data.List.FinRange

/-!
# An auxiliary strand with two markers

Let a labelled code have, besides the components of a link, an auxiliary strand `U` below all of
them and two auxiliary markers `V` and `W`, each met only by `U`, once in each direction.  The
passages of `U` between one meeting with `V` and one with `W` record a path that crosses the link;
it gives the arcs of the link their alternating sums of meetings with the path.  The reduction of
the code forgets the three auxiliary components and keeps these sums as weights.

## Main definitions and results

* `Reidemeister.Markers`: the labels of `U`, `V`, `W` and the signs that fix the two ends.
* `Reidemeister.Markers.Marks`, `Reidemeister.Markers.HasPlanarRest`: the properties of a labelled
  code that are followed along the moves.
* `Reidemeister.Markers.IsHitPath`, `Reidemeister.Markers.hitWeight`,
  `Reidemeister.Markers.Reduced`: the path, its weights and the reduced weighted code.
* `Reidemeister.Markers.IsReduction`, `Reidemeister.Markers.ReducedChain`: weighted moves among
  reductions.
* `Reidemeister.Markers.exists_reduced`, `Reidemeister.Markers.Reduced.reducedChain`: existence
  and uniqueness of the reduction.
-/

namespace Reidemeister

/-- Weighted codes that differ by a bijection of the crossings are related by a move. -/
theorem WeightedMove.of_embeds {A : Type*} [AddCommGroup A] {X Y : WeightedCode A}
    {f : Fin X.n → Fin Y.n} (h : X.code.Embeds Y.code f) (hf : Function.Surjective f)
    (hw : ∀ q, X.weight q = Y.weight (f q.1, q.2)) (hL : X.loopWeight = Y.loopWeight) :
    WeightedMove X Y := by
  obtain ⟨n, G, hG, ω, L, hcard⟩ := X
  obtain ⟨n', G', hG', ω', L', hcard'⟩ := Y
  obtain ⟨hinj, hn, hs, hl⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ≃ Fin n', ⇑e = f := ⟨Equiv.ofBijective f ⟨hinj, hf⟩, rfl⟩
  obtain rfl : G' = G.map e := GaussCode.eq_map_of_forall e hn hs hl.symm
  dsimp only at hL
  subst hL
  obtain rfl : ω' = fun q => ω (e.symm q.1, q.2) := funext fun q => by
    dsimp only at hw
    rw [hw]
    simp
  exact WeightedMove.relabel G hG ω L hcard e hG' hcard'

/-- The labels of an auxiliary strand and of its two markers, with the signs of the crossings at
which the path along the strand starts and ends. -/
structure Markers (Λ : Type*) where
  /-- The auxiliary strand. -/
  U : Λ
  /-- The marker at the start. -/
  V : Λ
  /-- The marker at the end. -/
  W : Λ
  /-- The sign of the crossing with `V` at which the path starts. -/
  startSign : Bool
  /-- The sign of the crossing with `W` at which the path ends. -/
  endSign : Bool
  /-- The markers are not the strand, and they differ. -/
  ne : U ≠ V ∧ U ≠ W ∧ V ≠ W

namespace Markers

variable {Λ : Type*} (μ : Markers Λ)

/-- A label of a component of the link. -/
def IsLink (a : Λ) : Prop := a ≠ μ.U ∧ a ≠ μ.V ∧ a ≠ μ.W

instance [DecidableEq Λ] : DecidablePred μ.IsLink := fun a => by
  unfold IsLink
  infer_instance

/-- Both passages of the crossing belong to the link. -/
def IsLinkCrossing {C : Type*} (lab : C × Bool → Λ) (c : C) : Prop :=
  μ.IsLink (lab (c, true)) ∧ μ.IsLink (lab (c, false))

instance [DecidableEq Λ] {C : Type*} (lab : C × Bool → Λ) :
    DecidablePred (μ.IsLinkCrossing lab) := fun c => by
  unfold IsLinkCrossing
  infer_instance

/-- Every crossing is one of the link, of the link over the strand, or of a marker over the
strand, and every marker meets the strand exactly once with either sign. -/
structure Marks (X : LabelledCode Λ) : Prop where
  /-- The kinds of crossings. -/
  kind : ∀ c, μ.IsLinkCrossing X.label c ∨
    (μ.IsLink (X.label (c, true)) ∧ X.label (c, false) = μ.U) ∨
    ((X.label (c, true) = μ.V ∨ X.label (c, true) = μ.W) ∧ X.label (c, false) = μ.U)
  /-- The crossings with the markers. -/
  marker : ∀ a, a = μ.V ∨ a = μ.W → ∀ b, ∃! c, X.label (c, true) = a ∧ X.code.sgn c = b

/-- The list `l` of passages is the path along the strand between the chosen crossings with the
markers, and it meets only the link. -/
def IsHitPath (X : LabelledCode Λ) (l : List (Fin X.n × Bool)) : Prop :=
  ∃ a b : Fin X.n, (X.label (a, true) = μ.V ∧ X.code.sgn a = μ.startSign) ∧
    (X.label (b, true) = μ.W ∧ X.code.sgn b = μ.endSign) ∧
    IsPath X.code.nxt (a, false) (b, false) l ∧ ((b, false) : Fin X.n × Bool) ∉ l ∧
    ∀ p ∈ l, μ.IsLink (X.label (p.1, true))

variable [DecidableEq Λ]

/-- The weights of a path: the arc out of a passage of the link over the strand carries the sign
of the meeting; the crossings with the markers mark the auxiliary components. -/
def hitWeight (X : LabelledCode Λ) (l : List (Fin X.n × Bool)) (q : Fin X.n × Bool) : ℤ × ℤ :=
  if μ.IsLink (X.label (q.1, true)) then (if q.2 then altSign l (q.1, false) else 0, 0) else (0, 1)

/-- The crossings that the reduction removes. -/
def auxList (X : LabelledCode Λ) : List (Fin X.n) :=
  (List.finRange X.n).filter fun c => ¬ μ.IsLinkCrossing X.label c

/-- The crossings removed by the reduction are those that are not of the link. -/
theorem mem_auxList {X : LabelledCode Λ} {c : Fin X.n} :
    c ∈ μ.auxList X ↔ ¬ μ.IsLinkCrossing X.label c := by
  simp [auxList]

/-- The crossings removed by the reduction are different. -/
theorem nodup_auxList (X : LabelledCode Λ) : (μ.auxList X).Nodup :=
  (List.nodup_finRange X.n).filter _

/-- The code left when the auxiliary components are forgotten is planar. -/
def HasPlanarRest (X : LabelledCode Λ) : Prop :=
  ∃ (k : ℕ) (G : GaussCode (Fin k)) (g : Fin k → Fin X.n), G.Planar ∧ Function.Injective g ∧
    (∀ c, c ∈ μ.auxList X ↔ ∀ a, g a ≠ c) ∧
    (∀ q, (X.code.killList (μ.auxList X)).nxt (g q.1, q.2) = (g (G.nxt q).1, (G.nxt q).2)) ∧
    ∀ a, X.code.sgn (g a) = G.sgn a

/-- The weighted code `Y` is the reduction of the labelled code `X`. -/
def Reduced (X : LabelledCode Λ) (Y : WeightedCode ℤ) : Prop :=
  ∃ (l : List (Fin X.n × Bool)) (g : Fin Y.n → Fin X.n), μ.IsHitPath X l ∧
    X.code.IsReduct (μ.hitWeight X l) (μ.auxList X) Y g

/-- A weighted code is the reduction of a marked code. -/
def IsReduction (Y : WeightedCode ℤ) : Prop :=
  ∃ X : LabelledCode Λ, μ.Marks X ∧ μ.Reduced X Y

/-- Weighted moves between reductions of marked codes, in either direction. -/
def ReducedChain : WeightedCode ℤ → WeightedCode ℤ → Prop :=
  Relation.EqvGen fun a b => WeightedMove a b ∧ μ.IsReduction a ∧ μ.IsReduction b

variable {μ}

omit [DecidableEq Λ] in
/-- The crossings at the two ends of the path are determined, and so is the path. -/
theorem IsHitPath.unique {X : LabelledCode Λ} (hX : μ.Marks X) {l l' : List (Fin X.n × Bool)}
    (h : μ.IsHitPath X l) (h' : μ.IsHitPath X l') : l = l' := by
  obtain ⟨a, b, ha, hb, hp, hl, -⟩ := h
  obtain ⟨a', b', ha', hb', hp', hl', -⟩ := h'
  obtain rfl := (hX.marker _ (Or.inl rfl) _).unique ha ha'
  obtain rfl := (hX.marker _ (Or.inr rfl) _).unique hb hb'
  exact hp.unique hl hp' hl'

omit [DecidableEq Λ] in
/-- On the crossings of the link over the link the passages are link passages. -/
theorem Marks.isLink_true {X : LabelledCode Λ} (hX : μ.Marks X) {q : Fin X.n × Bool}
    (hq : μ.IsLink (X.label q)) : μ.IsLink (X.label (q.1, true)) := by
  obtain ⟨c, b⟩ := q
  cases b
  · rcases hX.kind c with h | h | h
    · exact h.1
    · exact absurd h.2 hq.1
    · exact absurd h.2 hq.1
  · exact hq

/-- **A marked code with a path has a reduction.** -/
theorem exists_reduced {X : LabelledCode Λ} (hX : μ.Marks X) (hR : μ.HasPlanarRest X)
    {l : List (Fin X.n × Bool)} (hl : μ.IsHitPath X l) : ∃ Y, μ.Reduced X Y := by
  obtain ⟨k, G, g, hG, hgi, hgr, hgn, hgs⟩ := hR
  let ω := μ.hitWeight X l
  let L : Multiset ℤ := Multiset.replicate X.code.loops 0 +
    keptWeights (X.code.killListLoopWeight ω (μ.auxList X))
  have hmark : ∀ q, μ.IsLink (X.label q) →
      (X.code.killListWeight ω (μ.auxList X) q).2 = 0 := by
    intro q hq
    have h := (skipListWeight_eq_zero (σ := X.code.nxt)
      (ω := fun r => AddMonoidHom.snd ℤ ℤ (ω r)) (S := {r | μ.IsLink (X.label r)})
      (fun r hr => show μ.IsLink (X.label (X.code.nxt r)) by rw [X.label_nxt]; exact hr)
      (fun r hr => by
        simp only [ω, hitWeight, if_pos (hX.isLink_true hr)]
        rfl) (GaussCode.passagesOf (μ.auxList X)) q hq).2
    rw [skipListWeight_map] at h
    exact h
  refine ⟨⟨k, { G with loops := L.card }, ⟨hG.faceCount_edge⟩,
    fun q => (X.code.killListWeight ω (μ.auxList X) (g q.1, q.2)).1, L, rfl⟩, l, g, hl,
    μ.nodup_auxList X, hgi, hgr, hgn, hgs, fun q => Prod.ext rfl ?_, rfl⟩
  refine hmark _ ?_
  have hc : μ.IsLinkCrossing X.label (g q.1) := by
    by_contra hc
    exact (hgr _).1 (μ.mem_auxList.2 hc) q.1 rfl
  obtain ⟨a, b⟩ := q
  cases b
  · exact hc.2
  · exact hc.1

/-- **Two reductions of a marked code differ by a renaming.** -/
theorem Reduced.reducedChain {X : LabelledCode Λ} (hX : μ.Marks X) {Y Y' : WeightedCode ℤ}
    (hY : μ.Reduced X Y) (hY' : μ.Reduced X Y') : μ.ReducedChain Y Y' := by
  obtain ⟨⟨l, g, hl, hg⟩, l', g', hl', hg'⟩ := And.intro hY hY'
  refine Relation.EqvGen.rel _ _ ⟨?_, ⟨X, hX, hY⟩, ⟨X, hX, hY'⟩⟩
  obtain rfl := hl.unique hX hl'
  obtain ⟨f', he, hr, -, hw, hL⟩ := hg.exists_embeds hg' (f := id) (ys := []) List.nodup_nil
    ⟨Function.injective_id, fun _ => rfl, fun _ => rfl, rfl⟩
    (fun c => by simp) (fun _ => rfl) (by simp) (fun _ => Iff.rfl)
    (zs := []) List.nodup_nil (fun a => by simp)
  refine WeightedMove.of_embeds he (fun a => ?_) hw (by simpa using hL)
  by_contra hcon
  exact absurd ((hr a).2 fun a₀ e => hcon ⟨a₀, e⟩) (by simp)

end Markers

end Reidemeister
