/-
The auxiliary sum of the coefficients of the matchings for principal coefficients.
-/
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcWeights
import Canon.Lemmas.MarkedSurface.SnakeGraph.Expansion
import Canon.Lemmas.MarkedSurface.SnakeGraph.RadiusCrossing
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripExponent

/-!
# The auxiliary sum for principal coefficients

In the tropical semifield on the coefficients of the tagged arcs, a crossing of the inner side of
a self-folded triangle has the exponent `-1` at the label of the loop. The arc crosses the loop
just before and just after it, so every exponent of the auxiliary sum of the coefficients of the
matchings is zero.

## Main results

* `MarkedSurface.exists_face_of_mem_enclosedLabels`: the self-folded triangle of an enclosed arc.
* `MarkedSurface.CrossingPath.IsCrossingSequence.sum_eq_one`: the sum is one.
-/

open Set Surface FareySet FareySet.IdealTriangulation ClusterAlgebra
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [Fintype ι]
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}

/-- No arc encloses itself. -/
theorem ne_of_mem_enclosedLabels {x r : ι} (h : r ∈ enclosedLabels T x)
    (hL : L.HasEnoughEdges) : r ≠ x := by
  rintro rfl
  obtain ⟨q, hq⟩ := (mem_enclosedLabels_iff L T r r).1 h
  exact (L.arcSystem hL).not_isLoop_of_isLoop hq _ _ hq

omit [IsFareyAction G C] in
/-- The triangle inside an enclosing arc has the enclosed arc on two sides and the enclosing arc
on the third. -/
theorem exists_face_of_mem_enclosedLabels
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hV : L.ArcsAt (fun i => arcOrbit L (T i)) ⟨Sum.inl, Sum.inl_injective⟩) {x r : ι}
    (h : r ∈ enclosedLabels T x) :
    ∃ f k, R.triangulation.side f k = Sum.inl r ∧ R.triangulation.side f (k + 1) = Sum.inl x ∧
      R.triangulation.side f (k + 2) = Sum.inl r := by
  obtain ⟨q, b, u, g, -, hg, -, ha, hl⟩ := (mem_enclosedLabels_iff L T x r).1 h
  have hr1 : L.label s(b, u) = some (Sum.inl r) := hV.1 r _ ha.symm
  have hx : L.label s(u, g • u) = some (Sum.inl x) := hV.1 x _ hl.symm
  have hr2 : L.label s(g • u, b) = some (Sum.inl r) := by
    have := (L.label_smul g s(b, u)).trans hr1
    rwa [Sym2.map_mk, hg.smul_eq, Sym2.eq_swap] at this
  have hc : IsCorner L.label b u (g • u) := ⟨hg.sbtw, by simp [hr1], by simp [hx], by simp [hr2]⟩
  refine ⟨(π (b, u, g • u)).1, (π (b, u, g • u)).2, ?_, ?_, ?_⟩
  · exact (Option.some_injective _ (hr1.symm.trans (hπ.label_eq _ _ _ hc))).symm
  · have := hπ.label_eq _ _ _ hc.rotate
    rw [hπ.rotate _ _ _ hc, hx] at this
    exact (Option.some_injective _ this).symm
  · have := hπ.label_eq _ _ _ hc.rotate.rotate
    rw [hπ.rotate _ _ _ hc.rotate, hπ.rotate _ _ _ hc, hr2, add_assoc] at this
    exact (Option.some_injective _ this).symm

omit [T2Space S] [CompactSpace S] [Fintype ι] in
/-- An arc is on two sides at most. -/
theorem CrossingPath.eq_or_eq_of_side {d : ℕ} (c : CrossingPath R.triangulation.side d)
    (j : Fin d) {f : Fin R.faceCount} {k : Fin 3}
    (h : R.triangulation.side f k = Sum.inl (c.label j)) :
    (f, k) = (c.face j.castSucc, c.exit j) ∨ (f, k) = (c.face j.succ, c.entry j) := by
  rcases R.triangulation.side_le_two (c.face j.castSucc, c.exit j) (c.face j.succ, c.entry j) (f, k)
    ((c.side_exit j).trans (c.side_entry j).symm) ((c.side_entry j).trans h.symm) with e | e | e
  exacts [absurd e (c.exit_ne_entry j), Or.inr e.symm, Or.inl e.symm]

namespace CrossingPath.IsCrossingSequence

variable {γ : Arc (𝓡∂ 2) M} {d : ℕ} {c : CrossingPath R.triangulation.side d}

/-- An inner side is crossed between two crossings of its loop, with equal turns. -/
theorem exists_loop_crossings (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (hV : L.ArcsAt (fun i => arcOrbit L (T i)) ⟨Sum.inl, Sum.inl_injective⟩)
    (hι : L.HasEnoughEdges) {x : ι} {j : Fin d} (hj : c.label j ∈ enclosedLabels T x) :
    c.face j.castSucc = c.face j.succ ∧
      ∃ i k : Fin d, (i : ℕ) + 1 = j ∧ (j : ℕ) + 1 = k ∧ c.label i = x ∧ c.label k = x ∧
        (c.exit j = c.entry i + 1 ↔ c.exit k = c.entry j + 1) := by
  have hne := ne_of_mem_enclosedLabels hj hι
  obtain ⟨f, m, hm, hm1, hm2⟩ := exists_face_of_mem_enclosedLabels hπ hV hj
  have hmm : (f, m) ≠ (f, m + 2) := fun e =>
    (show ∀ a : Fin 3, a ≠ a + 2 by decide) m (Prod.mk.inj e).2
  obtain ⟨hface, hf, hsides⟩ : c.face j.castSucc = c.face j.succ ∧ c.face j.succ = f ∧
      (c.exit j = m ∧ c.entry j = m + 2 ∨ c.exit j = m + 2 ∧ c.entry j = m) := by
    rcases c.eq_or_eq_of_side j hm with e | e <;> rcases c.eq_or_eq_of_side j hm2 with e' | e' <;>
      simp only [Prod.mk.injEq] at e e' hmm <;> grind
  obtain ⟨⟨i, hi, hin⟩, k, hk, hkx⟩ := h.exists_prev_next hγ hπ hL hface
  have hi' : i.succ = j.castSucc := Fin.ext (by simpa using hi)
  have hk' : k.castSucc = j.succ := Fin.ext (by simpa using hk.symm)
  have hin' : c.entry i ≠ c.exit j := c.entry_ne_exit i j hi
  have hkn : c.entry j ≠ c.exit k := c.entry_ne_exit j k hk
  obtain ⟨h1, h2⟩ : c.entry i = m + 1 ∧ c.exit k = m + 1 := by
    have h3 : ∀ m a : Fin 3, a ≠ m → a ≠ m + 2 → a = m + 1 := by decide
    rcases hsides with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] at hin hkn <;> rw [e] at hin' hkx
    exacts [⟨h3 m _ hin' hin, h3 m _ hkx hkn.symm⟩, ⟨h3 m _ hin hin', h3 m _ hkn.symm hkx⟩]
  refine ⟨hface, i, k, hi, hk, ?_, ?_, ?_⟩
  · have := c.side_entry i
    rw [hi', hface, hf, h1, hm1] at this
    exact (Sum.inl_injective this).symm
  · have := c.side_exit k
    rw [hk', hf, h2, hm1] at this
    exact (Sum.inl_injective this).symm
  · rcases hsides with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e', h1, h2] <;>
      clear * - <;> revert m <;> decide

/-- No crossing of a loop has a crossing of its inner side on both sides. -/
theorem not_enclosed_of_enclosed (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (hV : L.ArcsAt (fun i => arcOrbit L (T i)) ⟨Sum.inl, Sum.inl_injective⟩)
    (hι : L.HasEnoughEdges) (hT : Function.Injective T) {x : ι} {i k : Fin d}
    (hik : (i : ℕ) + 2 = k) (hi : c.label i ∈ enclosedLabels T x) :
    c.label k ∉ enclosedLabels T x := by
  intro hk
  obtain ⟨hfi, -, j, -, hij, -, hlj, -⟩ := h.exists_loop_crossings hγ hπ hL hV hι hi
  obtain ⟨hfk, j', -, hjk, -, -, -, -⟩ := h.exists_loop_crossings hγ hπ hL hV hι hk
  obtain rfl : j = j' := Fin.ext (by omega)
  have hlk : c.label k = c.label i := by
    obtain ⟨q, hq⟩ := (mem_enclosedLabels_iff L T _ _).1 hk
    obtain ⟨q', hq'⟩ := (mem_enclosedLabels_iff L T _ _).1 hi
    exact hT (arcOrbit_injective L ((L.arcSystem hι).eq_of_isLoop hq hq').1)
  have hne := ne_of_mem_enclosedLabels hi hι
  have hij' : i.succ = j.castSucc := Fin.ext (by simpa using hij)
  have hjk' : j.succ = k.castSucc := Fin.ext (by simpa using hjk)
  have s1 := c.side_exit i
  have s2 := c.side_entry i
  have s3 := c.side_exit j
  have s4 := c.side_entry j
  have s5 := c.side_exit k
  have hfk' : c.face k.castSucc = c.face j.castSucc := by
    rcases c.eq_or_eq_of_side i (by rw [← hlk]; exact c.side_exit k) with e | e
    · exact (Prod.mk.inj e).1.trans (hfi.trans (congrArg c.face hij'))
    · exact (Prod.mk.inj e).1.trans (congrArg c.face hij')
  have e1 := c.exit_ne_entry i
  have e2 := c.exit_ne_entry j
  rw [hfi, hij'] at s1 e1
  rw [hij'] at s2
  rw [hjk', hfk'] at s4 e2
  rw [hlj] at s3 s4
  have n1 : ∀ {a b : Fin 3}, R.triangulation.side (c.face j.castSucc) a = Sum.inl (c.label i) →
      R.triangulation.side (c.face j.castSucc) b = Sum.inl x → a ≠ b := fun ha hb e =>
    hne (Sum.inl_injective (ha.symm.trans ((e ▸ hb))))
  have h3 : ∀ a b a' : Fin 3, a ≠ b → a ≠ a' → b ≠ a' → ∀ b', b' = a ∨ b' = b ∨ b' = a' := by
    decide
  rcases h3 _ _ _ (fun e => e1 (by rw [e])) (n1 s1 s3) (n1 s2 s3) (c.entry j) with e | e | e
  exacts [n1 s1 s4 e.symm, n1 s2 s4 e.symm, e2 (by rw [e])]

/-- **For principal coefficients the auxiliary sum is one.** -/
theorem sum_eq_one (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T) (hd : 0 < d)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (hV : L.ArcsAt (fun i => arcOrbit L (T i)) ⟨Sum.inl, Sum.inl_injective⟩)
    (hι : L.HasEnoughEdges) (hT : Function.Injective T) [DecidableEq ι] {P : Type*}
    [CoefficientSemifield P]
    {y : ι → P} (hy : Cluster.IsTropicalSemifield y)
    {glue : Fin R.faceCount × Fin 3 → Fin R.faceCount × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) {J : Finset c.SnakeEdge → Finset (Fin d)}
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) {s : P}
    (hs : (s : WithZero P) = ∑ Q ∈ c.perfectMatchings,
      ((∏ j ∈ J Q, arcCoefficient T y (c.label j) : P) : WithZero P)) :
    s = 1 := by
  classical
  obtain ⟨e, hgen, hadd⟩ := hy
  rw [c.sum_eq_coe_stripSum hd hglue
    (y := fun a => Sum.elim (arcCoefficient T y) (fun _ => 1) (R.triangulation.side a.1 a.2))
    (fun _ => rfl) hmin J hJ, WithZero.coe_inj] at hs
  apply e.injective
  rw [map_one, hs]
  refine Multiplicative.toAdd.injective (Finsupp.ext fun x => ?_)
  rw [toAdd_one, Finsupp.zero_apply]
  -- the exponent at `x` of a coefficient
  have hexp : ∀ i, (e (arcCoefficient T y i)).toAdd x =
      (if i = x then 1 else 0) - if i ∈ enclosedLabels T x then 1 else 0 := fun i => by
    simp [arcCoefficient, map_prod, hgen, Finsupp.single_apply, toAdd_prod,
      Finset.sum_ite_eq']
  refine c.map_stripSum_eq_zero (f := fun q => (e q).toAdd x) (fun a b => by simp)
    (fun a b => by simp [hadd]) (by simp) hglue hd
    (a := fun j => (e (arcCoefficient T y (c.label j))).toAdd x) (fun j => ?_) (fun j => ?_)
    (fun j hj => ?_) fun i k hik hi => ?_
  · show (e (Sum.elim _ _ (R.triangulation.side (c.face j.succ) (c.entry j)))).toAdd x = _
    rw [c.side_entry j]
    rfl
  · rw [hexp]
    split_ifs <;> norm_num
  · rw [hexp] at hj
    have hmem : c.label j ∈ enclosedLabels T x := by
      by_contra hmem
      split_ifs at hj <;> omega
    obtain ⟨-, i, k, hi, hk, hli, hlk, hiff⟩ := h.exists_loop_crossings hγ hπ hL hV hι hmem
    have hx : x ∉ enclosedLabels T x := fun hx => ne_of_mem_enclosedLabels hx hι rfl
    exact ⟨i, k, hi, hk, by simp [hexp, hli, hx], by simp [hexp, hlk, hx], hiff⟩
  · rw [hexp] at hi ⊢
    have hmem : c.label i ∈ enclosedLabels T x := by
      by_contra hmem
      split_ifs at hi <;> omega
    have := h.not_enclosed_of_enclosed hγ hπ hL hV hι hT hik hmem
    simp only [this, if_false, sub_zero]
    split_ifs <;> norm_num

end CrossingPath.IsCrossingSequence

end MarkedSurface
