/-
Graphs that follow one of two nearby graphs at every place.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.Links5.Proofs.StringNet.Frame
import Canon.Lemmas.Links5.Proofs.StringNet.Reparam

/-!
# Hybrids of two nearby graphs

Two piecewise-linear graphs in the same frame are combined to graphs that follow near every centre
one of them, as one chooses, and pass from one to the other in the middle of the windows.

## Main results

* `Links5.StringNet.isPLPath_of_windows`: paths that are piecewise linear on the windows.
* `Links5.StringNet.exists_hybrid`: one hybrid.
* `Links5.StringNet.exists_hybrids`: the family of all hybrids.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData ColouredGraph
  IsPLPath unitSquare)
open BordismPresentation.StringNets

universe s v u

section Windows

variable {N : ℕ}

/-- Functions on the windows that agree where windows meet are one function. -/
theorem exists_glue {S : Type*} (hN : 0 < N) {f : ℕ → ℝ → S}
    (h : ∀ i : ℕ, i + 1 < N → f i ((i + 1) / N) = f (i + 1) ((i + 1) / N)) :
    ∃ F : ℝ → S, ∀ i < N, EqOn F (f i) (Icc (i / N) ((i + 1) / N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun t => f (min ⌊t * N⌋₊ (N - 1)) t, fun i hi t ht => ?_⟩
  have h1 : (i : ℝ) ≤ t * N := (div_le_iff₀ hN').1 ht.1
  rcases ht.2.eq_or_lt with rfl | h2
  · have hf : ⌊((i : ℝ) + 1) / N * N⌋₊ = i + 1 := by
      rw [div_mul_cancel₀ _ hN'.ne']
      exact_mod_cast Nat.floor_natCast (i + 1)
    simp only [hf]
    rcases (show i + 1 ≤ N from hi).eq_or_lt with rfl | hlt
    · simp
    · rw [min_eq_left (by omega), h i hlt]
  · have hf : ⌊t * N⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h1)).2
      ⟨h1, (lt_div_iff₀ hN').1 h2⟩
    simp only [hf, min_eq_left (show i ≤ N - 1 by omega)]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- A path that is piecewise linear on the windows is piecewise linear. -/
theorem isPLPath_of_windows (hN : 0 < N) {γ : ℝ → S}
    (h : ∀ i < N, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict γ)) :
    IsPLPath γ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have main : ∀ k, 1 ≤ k → k ≤ N →
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) (k / N)).domRestrict γ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have e := h 0 hN
      rw [Nat.cast_zero, zero_div, zero_add] at e
      rw [Nat.cast_one]
      exact fun _ => e
    | succ k hk ih =>
      intro h1
      rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc (b := (k : ℝ) / N) (by positivity)
        (by gcongr; linarith)]
      exact isPLMap_union isClosed_Icc isClosed_Icc (ih (by omega)) (h k h1)
  have := main N hN le_rfl
  rwa [div_self hN'.ne'] at this

end Windows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- A star is one for other positions when both agree in the disc. -/
theorem isStar_placed {D : GraphData C S}
    {p q : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)} {h : ℂ → S} {v : Fin D.numVertices}
    {m : ℂ} {z : List ℂ} (hs : (placed D p).IsStar h unitSquare v m z) (hv : q.1 v = p.1 v)
    (hw : ∀ w, q.1 w ∈ h '' unitSquare → w = v)
    (hp : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, p.2 e t ∈ h '' unitSquare → q.2 e t = p.2 e t)
    (hq : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, q.2 e t ∈ h '' unitSquare → q.2 e t = p.2 e t) :
    (placed D q).IsStar h unitSquare v m z := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hs
  refine ⟨h1, h2, h3, hv.trans h4, fun i a x ha hx => ?_, hw, fun e t ht he => ?_⟩
  · obtain ⟨ψ, g0, g1, g2, g3, g4⟩ := h5 i a x ha hx
    refine ⟨ψ, g0, g1, g2, g3, fun t ht => (hp a.1 _ ?_ ?_).trans (g4 t ht)⟩
    · have := g3 ht
      cases a.2
      exacts [⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩, this]
    · rw [show p.2 a.1 (cond a.2 (ψ t) (1 - ψ t)) = _ from g4 t ht]
      exact mem_image_of_mem h (combination_mem isPiece_unitSquare.convex (interior_subset h1)
        (isPiece_unitSquare.frontier_subset (h2 x (List.mem_of_getElem? hx))) ht)
  · have e1 : (placed D q).edge e t = (placed D p).edge e t := hq e t ht he
    rw [e1] at he ⊢
    exact h7 e t ht he

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {D : GraphData C S} {N : ℕ}
  {V : Fin D.numVertices → Set S} {A : Fin D.numEdges → ℕ → Bool → Set S}
  {B : Fin D.numEdges → ℕ → Set S}

/-- A point of a positioned edge at an inner time is on the edge alone. -/
theorem eq_of_placed {Γ : ColouredGraph C σ U} {D : GraphData C S} (h : Γ.toGraphData = D)
    {e e' : Fin D.numEdges} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : D.edge e t = D.edge e' t') : e' = e ∧ t' = t := by
  subst h
  exact eq_of_edge_eq Γ ht ht' he

/-- **Hybrids**: positions that follow in a frame near every centre one of two graphs are those of a
graph. -/
theorem exists_hybrid (hN : 0 < N) (hF : IsFrame D N V A B) (hB : ∀ e, ∀ i < N, B e i ⊆ U)
    {p : Bool → (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)} {Γ : Bool → ColouredGraph C σ U}
    (hΓ : ∀ x, (Γ x).toGraphData = placed D (p x)) (hp : ∀ x, FitsFrame N V A B (p x))
    {b : Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool}
    {q : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)}
    (hv : ∀ v, q.1 v = (p (b (.inl v))).1 v)
    (hstart : ∀ e, ∀ i < N, EqOn (q.2 e) ((p (b (centre D N e i))).2 e)
      (Icc (i / N) ((i + 1 / 4) / N)))
    (hmiddle : ∀ e, ∀ i < N, MapsTo (q.2 e) (Icc ((i + 1 / 4) / N) ((i + 3 / 4) / N)) (B e i))
    (hfinish : ∀ e, ∀ i < N, EqOn (q.2 e) ((p (b (centre D N e (i + 1)))).2 e)
      (Icc ((i + 3 / 4) / N) ((i + 1) / N)))
    (hpl : ∀ e, ∀ i < N,
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict (q.2 e)))
    (hinj : ∀ e, ∀ i < N, InjOn (q.2 e) (Icc (i / N) ((i + 1) / N))) :
    ∃ H : ColouredGraph C σ U, H.toGraphData = placed D q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- the quarters of a window
  have quarter : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) ∧
      (t ∈ Icc ((i : ℝ) / N) ((i + 1 / 4) / N) ∨ t ∈ Icc (((i : ℝ) + 1 / 4) / N) ((i + 3 / 4) / N) ∨
        t ∈ Icc (((i : ℝ) + 3 / 4) / N) ((i + 1) / N)) := fun t ht => by
    obtain ⟨i, hi, hti⟩ := exists_window hN ht
    refine ⟨i, hi, hti, ?_⟩
    rcases le_total t ((i + 1 / 4) / N) with h | h
    · exact .inl ⟨hti.1, h⟩
    rcases le_total t ((i + 3 / 4) / N) with h' | h'
    exacts [.inr (.inl ⟨h, h'⟩), .inr (.inr ⟨h', hti.2⟩)]
  -- where the points of the edges are
  have place : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) ∧
      ((∃ s : Bool, q.2 e t ∈ A e i s ∧ q.2 e t = (p (b (centre D N e (i + s.toNat)))).2 e t) ∨
        q.2 e t ∈ B e i) := fun e t ht => by
    obtain ⟨i, hi, hti, h | h | h⟩ := quarter t ht
    · exact ⟨i, hi, hti, .inl ⟨false, hstart e i hi h ▸ (hp _).start e i hi h, hstart e i hi h⟩⟩
    · exact ⟨i, hi, hti, .inr (hmiddle e i hi h)⟩
    · exact ⟨i, hi, hti, .inl ⟨true, hfinish e i hi h ▸ (hp _).finish e i hi h, hfinish e i hi h⟩⟩
  -- two points that coincide are on one graph or in one window
  have meet : ∀ e e', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, q.2 e t = q.2 e' t' →
      (∃ x, q.2 e t = (p x).2 e t ∧ q.2 e' t' = (p x).2 e' t') ∨
        e = e' ∧ ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) ∧
          t' ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := by
    intro e e' t ht t' ht' htt
    obtain ⟨i, hi, hti, h⟩ := place e t ht
    obtain ⟨i', hi', hti', h'⟩ := place e' t' ht'
    have key : e = e' ∧ i = i' → e = e' ∧ ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) ∧
        t' ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := fun ⟨h1, h2⟩ =>
      ⟨h1, i, hi, hti, by rw [h2]; exact hti'⟩
    rcases h with ⟨s, hs, hqs⟩ | h <;> rcases h' with ⟨s', hs', hqs'⟩ | h'
    · have := hF.end_end e e' i hi i' hi' s s' ⟨_, hs, by rw [htt]; exact hs'⟩
      exact .inl ⟨_, hqs, by rw [hqs', this]⟩
    · have := hF.middle_end e' e i' hi' i hi s ⟨_, h', by rw [← htt]; exact hs⟩
      exact .inr (key ⟨this.1.symm, this.2.symm⟩)
    · exact .inr (key (hF.middle_end e e' i hi i' hi' s' ⟨_, h, by rw [htt]; exact hs'⟩))
    · exact .inr (key (hF.middle_middle e e' i hi i' hi' ⟨_, h, by rw [htt]; exact h'⟩))
  have inj : ∀ {e e' t t'}, t ∈ Ioo (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → q.2 e t = q.2 e' t' →
      e' = e ∧ t' = t := by
    intro e e' t t' ht ht' htt
    rcases meet e e' t (Ioo_subset_Icc_self ht) t' ht' htt with ⟨x, h1, h2⟩ | ⟨rfl, i, hi, h1, h2⟩
    · exact eq_of_placed (hΓ x) ht ht' (h1.symm.trans (htt.trans h2))
    · exact ⟨rfl, hinj e i hi h2 h1 htt.symm⟩
  -- near a vertex the edges follow the graph of the vertex
  have near : ∀ v e, ∀ t ∈ Icc (0 : ℝ) 1, q.2 e t ∈ V v → q.2 e t = (p (b (.inl v))).2 e t := by
    intro v e t ht htv
    obtain ⟨i, hi, hti, ⟨s, hs, hqs⟩ | h⟩ := place e t ht
    · rwa [hF.vertex_end v e i hi s ⟨_, htv, hs⟩] at hqs
    · exact absurd h (disjoint_left.1 (hF.vertex_middle v e i hi) htv)
  have near' : ∀ v e, ∀ t ∈ Icc (0 : ℝ) 1, (p (b (.inl v))).2 e t ∈ V v →
      q.2 e t = (p (b (.inl v))).2 e t := by
    intro v e t ht htv
    obtain ⟨i, hi, hti, h | h | h⟩ := quarter t ht
    · have := hstart e i hi h
      have hc := hF.vertex_end v e i hi false ⟨_, htv, (hp _).start e i hi h⟩
      rwa [show centre D N e i = .inl v from hc] at this
    · exact absurd ((hp _).middle e i hi h) (disjoint_left.1 (hF.vertex_middle v e i hi) htv)
    · have := hfinish e i hi h
      have hc := hF.vertex_end v e i hi true ⟨_, htv, (hp _).finish e i hi h⟩
      rwa [show centre D N e (i + 1) = .inl v from hc] at this
  have hqV : ∀ v, q.1 v ∈ V v := fun v => hv v ▸ (hp _).vertex v
  have hvert : ∀ v w, q.1 w ∈ V v → w = v := fun v w h => hF.eq_of_vertex w v ⟨_, hqV w, h⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hzero : ∀ e, q.2 e 0 = q.1 (D.source e) := fun e => by
    have e1 := hstart e 0 hN (x := 0) (by
      rw [Nat.cast_zero, zero_div]
      exact left_mem_Icc.2 (by positivity))
    have e2 := (Γ (b (.inl (D.source e)))).edge_zero
    rw [hΓ] at e2
    rw [e1, hv, show centre D N e 0 = .inl (D.source e) from if_pos rfl]
    exact e2 e
  have hone : ∀ e, q.2 e 1 = q.1 (D.target e) := fun e => by
    have e1 := hfinish e (N - 1) (by omega) (x := 1) (by
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel, div_self hN'.ne', mem_Icc,
        div_le_one hN']
      exact ⟨by linarith, le_rfl⟩)
    have e2 := (Γ (b (.inl (D.target e)))).edge_one
    rw [hΓ] at e2
    rw [e1, hv, Nat.sub_add_cancel hN,
      show centre D N e N = .inl (D.target e) by rw [centre, if_neg hN.ne', if_pos rfl]]
    exact e2 e
  refine ⟨{ toGraphData := placed D q
            vertex_injective := fun v w h => hvert w v (mem_of_eq_of_mem h (hqV w))
            vertex_mem := fun v => ?_
            isPLPath := fun e => isPLPath_of_windows hN (hpl e)
            edge_zero := hzero
            edge_one := hone
            edge_injOn := fun e t ht t' ht' h => (inj ht' (Ioo_subset_Icc_self ht) h.symm).2
            edge_mem := fun e t ht => ⟨?_, ?_⟩
            edge_disjoint := fun e e' hne t ht t' ht' h =>
              hne (inj ht (Ioo_subset_Icc_self ht') h).1.symm
            nodup_halfEdges := ?_
            mem_halfEdges := ?_
            star := fun v => ?_ }, rfl⟩
  · have := (Γ (b (.inl v))).vertex_mem
    rw [hΓ] at this
    exact mem_of_eq_of_mem (hv v) (this v)
  · obtain ⟨i, hi, -, ⟨s, -, hs⟩ | h⟩ := place e t (Ioo_subset_Icc_self ht)
    · have := (Γ (b (centre D N e (i + s.toNat)))).edge_mem
      rw [hΓ] at this
      exact mem_of_eq_of_mem hs (this e t ht).1
    · exact hB e i hi h
  · rintro ⟨v, hvt⟩
    have e1 := near v e t (Ioo_subset_Icc_self ht) (mem_of_eq_of_mem hvt.symm (hqV v))
    have := (Γ (b (.inl v))).edge_mem
    rw [hΓ] at this
    exact (this e t ht).2 ⟨v, (hv v).symm.trans (hvt.trans e1)⟩
  · have := (Γ true).nodup_halfEdges
    rw [hΓ] at this
    exact this
  · have := (Γ true).mem_halfEdges
    rw [hΓ] at this
    exact this
  · have := (Γ (b (.inl v))).star
    rw [hΓ] at this
    obtain ⟨h, hh, hs⟩ := this v
    have hmem : h squareCentre ∈ V v := by
      rw [← show (p (b (.inl v))).1 v = h squareCentre from hs.2.2.2.1]
      exact (hp _).vertex v
    obtain ⟨ε, hε, hd, hin⟩ := exists_isEmbeddedDisc_homothety hh ((hF.isOpen v).mem_nhds hmem)
    have hsub : (fun w => h (squareCentre + ε • (w - squareCentre))) '' unitSquare ⊆ V v := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hin w hw).2
    refine ⟨_, hd, isStar_placed (IsStar.shrink hh.injOn hs (fun z hz =>
      isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hε) (hv v) (fun w hw => hvert v w (hsub hw))
      (fun e t ht he => near' v e t ht (hsub he)) fun e t ht he => near v e t ht (hsub he)⟩

/-- **The hybrids of two graphs in a frame**, one for every choice at the centres. -/
theorem exists_hybrids (hN : 0 < N) (hF : IsFrame D N V A B) (hB : ∀ e, ∀ i < N, B e i ⊆ U)
    {p : Bool → (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)} {Γ : Bool → ColouredGraph C σ U}
    (hΓ : ∀ x, (Γ x).toGraphData = placed D (p x)) (hp : ∀ x, FitsFrame N V A B (p x))
    (harc : ∀ x y e, ∀ i < N, ∃ γ : ℝ → S,
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict γ) ∧
      InjOn γ (Icc (i / N) ((i + 1) / N)) ∧ EqOn γ ((p x).2 e) (Icc (i / N) ((i + 1 / 4) / N)) ∧
      EqOn γ ((p y).2 e) (Icc ((i + 3 / 4) / N) ((i + 1) / N)) ∧
      MapsTo γ (Icc ((i + 1 / 4) / N) ((i + 3 / 4) / N)) (B e i) ∧
      (EqOn ((p x).2 e) ((p y).2 e) (Icc (i / N) ((i + 1) / N)) →
        EqOn γ ((p x).2 e) (Icc (i / N) ((i + 1) / N)))) :
    ∃ (q : (Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool) →
        (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S))
      (H : (Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool) → ColouredGraph C σ U),
      (∀ b, (H b).toGraphData = placed D (q b)) ∧ (∀ b v, (q b).1 v = (p (b (.inl v))).1 v) ∧
      (∀ b e, ∀ i < N, MapsTo ((q b).2 e) (Icc (i / N) ((i + 1) / N)) (frameWindow A B e i)) ∧
      (∀ b b' e, ∀ i < N, b (centre D N e i) = b' (centre D N e i) →
        b (centre D N e (i + 1)) = b' (centre D N e (i + 1)) →
        EqOn ((q b).2 e) ((q b').2 e) (Icc (i / N) ((i + 1) / N))) ∧
      ∀ b e, ∀ i < N, EqOn ((p (b (centre D N e i))).2 e) ((p (b (centre D N e (i + 1)))).2 e)
        (Icc (i / N) ((i + 1) / N)) →
          EqOn ((q b).2 e) ((p (b (centre D N e i))).2 e) (Icc (i / N) ((i + 1) / N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have harc' : ∀ x y e (i : ℕ), ∃ γ : ℝ → S, i < N → _ := fun x y e i => by
    by_cases h : i < N
    · exact (harc x y e i h).imp fun _ h' _ => h'
    · exact ⟨(p x).2 e, fun h' => absurd h' h⟩
  choose γ hγ using harc'
  have hlr : ∀ i : ℕ, ((i : ℝ) + 1) / N ∈ Icc (((i : ℝ) + 3 / 4) / N) ((i + 1) / N) := fun i =>
    ⟨by gcongr; norm_num, le_rfl⟩
  have hrl : ∀ i : ℕ, (i : ℝ) / N ∈ Icc ((i : ℝ) / N) ((i + 1 / 4) / N) := fun i =>
    ⟨le_rfl, by gcongr; linarith⟩
  have glue : ∀ (b : Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool) e, ∃ F : ℝ → S, ∀ i < N,
      EqOn F (γ (b (centre D N e i)) (b (centre D N e (i + 1))) e i) (Icc (i / N) ((i + 1) / N)) :=
    fun b e => exists_glue (f := fun i => γ (b (centre D N e i)) (b (centre D N e (i + 1))) e i) hN
      fun i hi => by
        have h1 := (hγ (b (centre D N e i)) (b (centre D N e (i + 1))) e i
          (by omega)).2.2.2.1 (hlr i)
        have h2 := (hγ (b (centre D N e (i + 1))) (b (centre D N e (i + 1 + 1))) e (i + 1) hi).2.2.1
          (x := ((i + 1 : ℕ) : ℝ) / N) (hrl (i + 1))
        push_cast at h2
        exact h1.trans h2.symm
  choose F hF' using glue
  have h14 : ∀ i : ℕ, Icc ((i : ℝ) / N) ((i + 1 / 4) / N) ⊆ Icc ((i : ℝ) / N) ((i + 1) / N) :=
    fun i => Icc_subset_Icc le_rfl (by gcongr; norm_num)
  have h24 : ∀ i : ℕ, Icc (((i : ℝ) + 1 / 4) / N) ((i + 3 / 4) / N) ⊆
      Icc ((i : ℝ) / N) ((i + 1) / N) := fun i =>
    Icc_subset_Icc (by gcongr; linarith) (by gcongr; norm_num)
  have h34 : ∀ i : ℕ, Icc (((i : ℝ) + 3 / 4) / N) ((i + 1) / N) ⊆ Icc ((i : ℝ) / N) ((i + 1) / N) :=
    fun i => Icc_subset_Icc (by gcongr; linarith) le_rfl
  let q : (Fin D.numVertices ⊕ Fin D.numEdges × ℕ → Bool) →
      (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S) := fun b =>
    (fun v => (p (b (.inl v))).1 v, F b)
  have hs : ∀ b e, ∀ i < N, EqOn ((q b).2 e) ((p (b (centre D N e i))).2 e)
      (Icc (i / N) ((i + 1 / 4) / N)) := fun b e i hi =>
    ((hF' b e i hi).mono (h14 i)).trans (hγ _ _ e i hi).2.2.1
  have hm : ∀ b e, ∀ i < N,
      MapsTo ((q b).2 e) (Icc ((i + 1 / 4) / N) ((i + 3 / 4) / N)) (B e i) := fun b e i hi =>
    (hγ _ _ e i hi).2.2.2.2.1.congr ((hF' b e i hi).mono (h24 i)).symm
  have hf : ∀ b e, ∀ i < N, EqOn ((q b).2 e) ((p (b (centre D N e (i + 1)))).2 e)
      (Icc ((i + 3 / 4) / N) ((i + 1) / N)) := fun b e i hi =>
    ((hF' b e i hi).mono (h34 i)).trans (hγ _ _ e i hi).2.2.2.1
  have hex : ∀ b, ∃ H : ColouredGraph C σ U, H.toGraphData = placed D (q b) := fun b =>
    exists_hybrid hN hF hB hΓ hp (b := b) (fun v => rfl) (hs b) (hm b) (hf b)
      (fun e i hi => isPLMap_congr (hγ _ _ e i hi).1 (hF' b e i hi))
      fun e i hi => (hγ _ _ e i hi).2.1.congr (hF' b e i hi).symm
  choose H hH using hex
  refine ⟨q, H, hH, fun b v => rfl, fun b e i hi t ht => ?_, fun b b' e i hi h1 h2 => ?_,
    fun b e i hi h => (hF' b e i hi).trans ((hγ _ _ e i hi).2.2.2.2.2 h)⟩
  · rcases le_total t ((i + 1 / 4) / N) with h | h
    · exact .inr (mem_iUnion.2 ⟨false, mem_of_eq_of_mem (hs b e i hi ⟨ht.1, h⟩)
        ((hp _).start e i hi ⟨ht.1, h⟩)⟩)
    rcases le_total t ((i + 3 / 4) / N) with h' | h'
    · exact .inl (hm b e i hi ⟨h, h'⟩)
    · exact .inr (mem_iUnion.2 ⟨true, mem_of_eq_of_mem (hf b e i hi ⟨h', ht.2⟩)
        ((hp _).finish e i hi ⟨h', ht.2⟩)⟩)
  · refine (hF' b e i hi).trans ?_
    rw [h1, h2]
    exact (hF' b' e i hi).symm

end Links5.StringNet
