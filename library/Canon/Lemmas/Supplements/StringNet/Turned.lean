import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# The first half-edge at a vertex is a harmless choice

A coloured graph lists the half-edges at a vertex counterclockwise from a first one. Listed from
another one, with the colours of the vertices carried by the cyclic isomorphism, they give a
coloured graph again. It has the same values in all discs and the same string-net class, and a full
turn at every vertex gives the graph back.

## Main definitions

* `Supplements.StringNet.turnLine`: the cyclic isomorphism applied several times.
* `Supplements.StringNet.turnGraph`: the graph with its half-edges listed from other ones.

## Main results

* `Supplements.StringNet.turnLine_length`: a full turn of a value is the identity.
* `Supplements.StringNet.turnGraph_length`: a full turn at every vertex gives the graph back.
* `Supplements.StringNet.hasValue_turnData`: the values in discs are the same.
* `Supplements.StringNet.netClass_turnGraph`: the class is the same.
-/

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The cyclic isomorphism, which moves the first leg of a value to the last place, applied `n`
times. -/
def turnLine : ∀ (n : ℕ) (L : List (C × Bool)), (𝟙_ C ⟶ lineObj L) → (𝟙_ C ⟶ lineObj (L.rotate n))
  | 0, L, f => f ≫ castLine L.rotate_zero.symm
  | _ + 1, [], f => f ≫ castLine (List.rotate_nil _).symm
  | n + 1, a :: L, f =>
    turnLine n (L ++ [a]) (rotateLine a L f) ≫ castLine (List.rotate_cons_succ L a n).symm

/-- Equal lines are turned alike. -/
theorem turnLine_castLine (n : ℕ) {L L' : List (C × Bool)} (h : L = L') (f : 𝟙_ C ⟶ lineObj L) :
    turnLine n L' (f ≫ castLine h) =
      turnLine n L f ≫ castLine (congrArg (fun l => l.rotate n) h) := by
  subst h
  simp [castLine]

/-- The turn by the legs `U` is the rotation by `U`. -/
theorem turnLine_append : ∀ (U V : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (U ++ V)),
    turnLine U.length (U ++ V) f =
      rotateBy U V f ≫ castLine (List.rotate_append_length_eq U V).symm
  | [], V, f => by simp [turnLine, rotateBy, castLine]
  | a :: U, V, f => by
    have h := turnLine_append U (V ++ [a])
      (rotateLine a (U ++ V) f ≫ castLine (List.append_assoc U V [a]))
    rw [turnLine_castLine] at h
    have h' := congrArg (· ≫ castLine (show (U ++ (V ++ [a])).rotate U.length =
      (a :: U ++ V).rotate (a :: U).length by
        simp [List.rotate_cons_succ])) h
    simp only [castLine, Category.assoc, eqToHom_trans] at h'
    show turnLine U.length ((U ++ V) ++ [a]) (rotateLine a (U ++ V) f) ≫ castLine _ =
      (rotateBy U (V ++ [a]) _ ≫ castLine _) ≫ castLine _
    simpa only [castLine, Category.assoc, eqToHom_trans] using h'

/-- **A full turn is the identity.** -/
theorem turnLine_length (L : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj L) :
    turnLine L.length L f = f ≫ castLine L.rotate_length.symm := by
  have h := turnLine_append L [] (f ≫ castLine L.append_nil.symm)
  have e : rotateBy L [] (f ≫ castLine L.append_nil.symm) = f := by
    have h₁ : rotateBy [] L (rotateBy L [] (f ≫ castLine L.append_nil.symm)) =
        f ≫ castLine L.append_nil.symm := lineCalculus.rot_rot L [] _
    rw [rotateBy] at h₁
    exact (cancel_mono (castLine L.append_nil.symm)).1 h₁
  rw [turnLine_castLine, e] at h
  have h' := congrArg (· ≫ castLine (congrArg (fun l => l.rotate L.length) L.append_nil)) h
  simpa [castLine] using h'

variable {S : Type s}

/-- The data `G` with the half-edges at every vertex `v` listed from the `n v`-th next one, and the
colour of `v` carried by the cyclic isomorphism. -/
def turnData (G : GraphData C S) (n : Fin G.numVertices → ℕ) : GraphData C S :=
  { G with
    halfEdges := fun v => (G.halfEdges v).rotate (n v)
    vertexColour := fun v => turnLine (n v) (G.ends v) (G.vertexColour v) ≫
      castLine (List.map_rotate _ _ _).symm }

variable {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}

/-- A star stays a star when its legs are listed from another one. -/
theorem isStar_turnData (n : Fin G.numVertices → ℕ) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    (hs : G.IsStar h Q v m q) : (turnData G n).IsStar h Q v m (q.rotate (n v)) := by
  obtain ⟨hm, hfr, hlen, hv, hleg, huniq, hedge⟩ := hs
  refine ⟨hm, fun z hz => hfr z (List.mem_rotate.1 hz), ?_, hv, fun i a z ha hz => ?_, huniq,
    fun e t ht hmem => ?_⟩
  · simpa [turnData] using hlen
  · have hi : i < (G.halfEdges v).length := by
      simpa [turnData] using (List.getElem?_eq_some_iff.1 ha).1
    rw [List.getElem?_rotate (hlen ▸ hi), hlen] at hz
    exact hleg _ a z ((List.getElem?_rotate hi).symm.trans ha) hz
  · obtain ⟨z, hz, hz'⟩ := hedge e t ht hmem
    exact ⟨z, List.mem_rotate.2 hz, hz'⟩

/-- A value is determined by the value turned several times. -/
theorem hasValue_of_turnLine : ∀ (n : ℕ) (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L),
    HasValue G h Q (L.rotate n) (turnLine n (L.map Leg.colour) c ≫
      castLine (List.map_rotate _ _ _).symm) → HasValue G h Q L c
  | 0, L, c, hc => by
    have := hasValue_cast L.rotate_zero hc
    rw [legCalculus_cast] at this
    simpa [turnLine, castLine] using this
  | _ + 1, [], c, hc => by
    have := hasValue_cast (List.rotate_nil _) hc
    rw [legCalculus_cast] at this
    change HasValue G h Q [] (((c ≫ castLine _) ≫ castLine _) ≫ castLine _) at this
    simpa [castLine] using this
  | n + 1, x :: L, c, hc => by
    have h₁ : HasValue G h Q (L ++ [x]) (legCalculus.rot [x] L c) := by
      refine hasValue_of_turnLine n (L ++ [x]) _ ?_
      have := hasValue_cast (List.rotate_cons_succ L x n) hc
      rw [legCalculus_cast] at this
      change HasValue G h Q _ (((turnLine n (L.map Leg.colour ++ [x.colour])
        (rotateLine x.colour (L.map Leg.colour) c) ≫ castLine _) ≫ castLine _) ≫ castLine _) at this
      rw [legCalculus_rot_singleton, turnLine_castLine]
      simpa only [castLine, Category.assoc, eqToHom_trans] using this
    exact (legCalculus.rot_rot [x] L c) ▸ hasValue_rot L [x] h₁

/-- **The values do not see which half-edge is named first.** -/
theorem hasValue_turnData (n : Fin G.numVertices → ℕ) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hc : HasValue G h Q L c) : HasValue (turnData G n) h Q L c := by
  induction hc with
  | empty hd => exact .empty hd
  | @vertex Q L v m he hs =>
    refine hasValue_of_turnLine (n v) L _ ?_
    have he' : (turnData G n).ends v = (L.rotate (n v)).map Leg.colour :=
      (List.map_rotate _ _ _).trans
        ((congrArg (fun l => l.rotate (n v)) he).trans (List.map_rotate _ _ _).symm)
    have := HasValue.vertex (G := turnData G n) (L := L.rotate (n v)) v m he' (by
      rw [List.map_rotate]
      exact isStar_turnData n hs)
    rw [turnLine_castLine]
    change HasValue (turnData G n) h Q _
      ((turnLine (n v) (G.ends v) (G.vertexColour v) ≫ castLine _) ≫ castLine he') at this
    simpa only [castLine, Category.assoc, eqToHom_trans] using this
  | strand e p m q φ χ hm hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .strand (G := turnData G n) e p m q φ χ hm hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | rotate _ ih => exact .rotate ih
  | cut m b h₁ h₂ hm hX hU hp hex _ _ ih₁ ih₂ => exact .cut m b h₁ h₂ hm hX hU hp hex ih₁ ih₂

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- The coloured graph `G` with the half-edges at every vertex `v` listed from the `n v`-th next
one, and the colour of `v` carried by the cyclic isomorphism. -/
def turnGraph (G : ColouredGraph C σ U) (n : Fin G.numVertices → ℕ) : ColouredGraph C σ U :=
  { G with
    toGraphData := turnData G.toGraphData n
    nodup_halfEdges := fun v => List.nodup_rotate.2 (G.nodup_halfEdges v)
    mem_halfEdges := fun v a => List.mem_rotate.trans (G.mem_halfEdges v a)
    star := fun v => by
      obtain ⟨h, hd, hs⟩ := G.star v
      simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
        comp_def] at hs ⊢
      refine exists_isStar_disc hd isPiece_unitSquare (isStar_turnData n hs)
        (List.nodup_rotate.2 ?_) ((isCcwList_bottom _).isRotated ⟨n v, rfl⟩)
      refine List.Nodup.map_on (fun i _ j _ e => ?_) List.nodup_range
      have e₁ := congrArg Complex.re e
      simp only at e₁
      have hne : ((G.halfEdges v).length : ℝ) + 1 ≠ 0 := by positivity
      rw [div_left_inj' hne] at e₁
      exact_mod_cast add_right_cancel e₁ }

/-- **A full turn at every vertex gives the graph back.** -/
theorem turnGraph_length (G : ColouredGraph C σ U) :
    turnGraph G (fun v => (G.halfEdges v).length) = G := by
  refine colouredGraph_ext ?_
  have hE : (fun v => (G.halfEdges v).rotate (G.halfEdges v).length) = G.halfEdges :=
    funext fun v => List.rotate_length _
  have key : ∀ (E : Fin G.numVertices → List (Fin G.numEdges × Bool)) (hE : E = G.halfEdges)
      (c : ∀ v, 𝟙_ C ⟶ lineObj ((E v).map fun a => (G.colour a.1, a.2))),
      (∀ v, c v = G.vertexColour v ≫ castLine (by rw [hE])) →
      ({ G.toGraphData with halfEdges := E, vertexColour := c } : GraphData C S) =
        G.toGraphData := by
    rintro _ rfl c hc
    have : c = G.vertexColour := funext fun v => by simpa [castLine] using hc v
    subst this
    rfl
  refine key _ hE _ fun v => ?_
  have hl : (G.halfEdges v).length = (G.ends v).length := (List.length_map _).symm
  have h : ∀ (m : ℕ) (hm : m = (G.ends v).length), turnLine m (G.ends v) (G.vertexColour v) =
      G.vertexColour v ≫ castLine (by rw [hm, List.rotate_length]) := by
    rintro _ rfl
    exact turnLine_length _ _
  show turnLine _ (G.ends v) (G.vertexColour v) ≫ castLine _ = _
  rw [h _ hl]
  simp only [castLine, Category.assoc, eqToHom_trans]

omit [PivotalCategoryB C] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [ChartedSpace ℂ S]
  [TopologicalSpace S] in
/-- The legs of a star. -/
theorem exists_legs_of_isStar {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    (hs : G.IsStar h Q v m q) : ∃ L : List (Leg C), L.map Leg.point = q ∧
      G.ends v = L.map Leg.colour := by
  have hlen : q.length = (G.ends v).length := hs.2.2.1.trans (List.length_map _).symm
  refine ⟨(q.zip (G.ends v)).map fun p => ⟨p.1, p.2⟩, ?_, ?_⟩
  · simpa [comp_def] using List.map_fst_zip hlen.le
  · simpa [comp_def] using (List.map_snd_zip hlen.ge).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- Graphs turned differently at one vertex only have the same class. -/
theorem netClass_turnGraph_eq (G : ColouredGraph C σ U) {n n' : Fin G.numVertices → ℕ}
    (v : Fin G.numVertices) (hn : ∀ w, w ≠ v → n w = n' w) :
    netClass k σ (Finsupp.single (turnGraph G n) 1) =
      netClass k σ (Finsupp.single (turnGraph G n') 1) := by
  obtain ⟨h, hd, hs⟩ := G.star v
  obtain ⟨L, hL, hc⟩ := exists_legs_of_isStar hs
  have hv := HasValue.vertex (L := L) v _ hc (by rw [hL]; exact hs)
  refine netClass_eq_of_hasValue hd (hasValue_turnData n hv) (hasValue_turnData n' hv) ?_
  have key : ∀ {n n' : Fin G.numVertices → ℕ}, (∀ w, w ≠ v → n w = n' w) →
      (turnData G.toGraphData n).OccursOutside (turnData G.toGraphData n') (h '' unitSquare) := by
    intro n n' hn
    refine ⟨fun e a ha b hb _ _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun _ _ => rfl⟩, fun w hw => ⟨w, rfl, ?_⟩⟩
    have hwv : w ≠ v := fun e => hw ⟨_, interior_subset hs.1, e ▸ hs.2.2.2.1.symm⟩
    have key : ∀ m m' : ℕ, m = m' →
        ∃ he : ((G.halfEdges w).rotate m).map (fun a => (G.colour a.1, a.2)) =
            ((G.halfEdges w).rotate m').map fun a => (G.colour a.1, a.2),
          (turnLine m (G.ends w) (G.vertexColour w) ≫ castLine (List.map_rotate _ _ _).symm) ≫
              eqToHom (congrArg lineObj he) =
            turnLine m' (G.ends w) (G.vertexColour w) ≫ castLine (List.map_rotate _ _ _).symm ∧
          ∀ (i : ℕ) a, ((G.halfEdges w).rotate m)[i]? = some a →
            ∃ a', ((G.halfEdges w).rotate m')[i]? = some a' ∧ ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ,
              ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧ ContinuousOn ψ (Icc 0 ε) ∧
              MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
              ∀ t ∈ Icc (0 : ℝ) ε, G.germ a' (ψ t) = G.germ a t := by
      rintro m _ rfl
      exact ⟨rfl, by simp, fun i a ha => ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id,
        continuousOn_id, mapsTo_id _, fun _ _ => rfl⟩⟩
    exact key _ _ (hn w hwv)
  exact ⟨key hn, key fun w hw => (hn w hw).symm⟩

/-- **The class does not see which half-edge is named first.** -/
theorem netClass_turnGraph (G : ColouredGraph C σ U) (n : Fin G.numVertices → ℕ) :
    netClass k σ (Finsupp.single (turnGraph G n) 1) = netClass k σ (Finsupp.single G 1) := by
  classical
  have key : ∀ s : Finset (Fin G.numVertices),
      netClass k σ (Finsupp.single
          (turnGraph G fun v => if v ∈ s then n v else (G.halfEdges v).length) 1) =
        netClass k σ (Finsupp.single G 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [turnGraph_length]
    | insert v s hv ih =>
      refine (netClass_turnGraph_eq k G v fun w hw => ?_).trans ih
      simp [hw]
  simpa using key Finset.univ

end Supplements.StringNet
