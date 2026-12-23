/-
The transverse Markov theorem for polygonal links: resolutions are unique up to relation.
-/
import Canon.Lemmas.PLMarkov.Transverse.ClearEnds
import Canon.Lemmas.PLMarkov.Transverse.Diamond
import Canon.Lemmas.PLMarkov.Transverse.SameEdge

/-!
# Any two resolutions are related

For a transverse Markov relation, any two resolutions of an admissible link are related; so
having the same class is an equivalence relation on admissible links, locally constant in
continuous families.

* `PolyLink.rel_of_tResolves`: any two resolutions are related.
* `PolyLink.TSameClass.trans`, `PolyLink.Rot.tSameClass`,
  `PolyLink.ContFamily.eventually_tSameClass`: the class.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-- A positive link is its only resolution. -/
theorem Positive.eq_of_tResolves {P R : PolyLink n} (hP : P.Positive) (h : P.TResolves R) :
    R = P := by
  rcases Relation.ReflTransGen.cases_head h.1 with h' | ⟨P₁, hstep, -⟩
  · exact h'.symm
  · obtain ⟨i, A, B, l, ts, D, hrot, hAB, -⟩ := hstep
    exact absurd (hP _ (mem_edges_of_isRotated hrot)) (not_lt.2 hAB.le)

/-- Nearby members of a family have no more negative edges than a member in general position. -/
theorem ContFamily.eventually_ncard_negEdges_le {X : Type*} [TopologicalSpace X]
    {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X} (hemb : (Q p₀).Embedded)
    (hg : (Q p₀).AxisGeneric) :
    ∀ᶠ p in 𝓝 p₀, (Q p).negEdges.ncard ≤ (Q p₀).negEdges.ncard := by
  obtain ⟨ι, hfin, next, v, -, hv, he, hinj⟩ := hQ.exists_vertices p₀
  filter_upwards [ContFamily.eventually_neg_of_neg hv he hg] with p hp
  set S : Set ι := {a | cross2 (v a p₀) (v (next a) p₀) < 0} with hS
  have h1 : (Q p).negEdges ⊆ (fun a => (v a p, v (next a) p)) '' S := fun U hU => by
    obtain ⟨a, rfl, ha⟩ := hp U hU
    exact ⟨a, ha, rfl⟩
  have h2 : (fun a => (v a p₀, v (next a) p₀)) '' S ⊆ (Q p₀).negEdges := by
    rintro U ⟨a, ha, rfl⟩
    exact ⟨he p₀ ▸ mem_range_self a, ha⟩
  have h3 : Function.Injective fun a => (v a p₀, v (next a) p₀) := fun a b h =>
    hinj p₀ hemb (Prod.mk.inj h).1
  calc (Q p).negEdges.ncard
      ≤ ((fun a => (v a p, v (next a) p)) '' S).ncard := ncard_le_ncard h1 (S.toFinite.image _)
    _ ≤ S.ncard := ncard_image_le S.toFinite
    _ = ((fun a => (v a p₀, v (next a) p₀)) '' S).ncard := (ncard_image_of_injective S h3).symm
    _ ≤ (Q p₀).negEdges.ncard := ncard_le_ncard h2 (Q p₀).finite_negEdges

/-- Two steps on one edge lead to related resolutions. -/
private theorem rel_of_sawteeth (hE : TMarkovRel E) {Q : PolyLink n} (hQ : Q.Admissible)
    (hU : ∀ P R R' : PolyLink n, P.Admissible → P.negEdges.ncard < Q.negEdges.ncard →
      P.TResolves R → P.TResolves R' → E R R')
    {i : Fin n} {A B : R3} {l : List R3} (hrot : (Q i).IsRotated (A :: B :: l))
    (hAB : cross2 A B < 0) (hun : Q.Unshaded (A, B)) {ts ts' : List (R3 × ℝ)} {D D' : R3}
    (hs : IsTransSawtooth Q A B ts D) (hs' : IsTransSawtooth Q A B ts' D') {R R' : PolyLink n}
    (hR : TResolves (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) R)
    (hR' : TResolves (Function.update Q i (A :: (sawInner A B ts' D' ++ B :: l))) R') :
    E R R' := by
  have hA : Continuous fun e : ℝ => (AffineMap.lineMap A B e : R3) :=
    AffineMap.lineMap_continuous
  have hB : Continuous fun e : ℝ => (AffineMap.lineMap A B (1 - e) : R3) :=
    AffineMap.lineMap_continuous.comp (continuous_const.sub continuous_id)
  set Qf : ℝ → PolyLink n := fun e => Function.update Q i
    ((AffineMap.lineMap A B e : R3) :: AffineMap.lineMap A B (1 - e) :: l) with hQfdef
  have hQf : ContFamily Qf :=
    (ContFamily.const Q).update i ((ContList.const l).cons hB |>.cons hA)
  have h0 : Q.Rot (Qf 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [hQfdef] using hrot
    · simp only [hQfdef, Function.update_of_ne hj]
      exact List.IsRotated.refl _
  have hadm0 := h0.admissible hQ
  have hneg0 : cross2 (AffineMap.lineMap A B (0 : ℝ)) (AffineMap.lineMap A B (1 - 0 : ℝ)) < 0 := by
    simpa using hAB
  have hrotf : ∀ e, (Qf e i).IsRotated
      ((AffineMap.lineMap A B e : R3) :: AffineMap.lineMap A B (1 - e) :: l) := fun e => by
    simp [hQfdef, List.IsRotated.refl]
  have key : ∀ {us : List (R3 × ℝ)} {u : R3} {S : PolyLink n}, IsTransSawtooth Q A B us u →
      TResolves (Function.update Q i (A :: (sawInner A B us u ++ B :: l))) S →
      ∀ᶠ e in 𝓝 (0 : ℝ),
        IsTransSawtooth (Qf e) (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) us u ∧
        ∃ T, TResolves (Function.update (Qf e) i (AffineMap.lineMap A B e ::
          (sawInner (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) us u ++
            AffineMap.lineMap A B (1 - e) :: l))) T ∧ E S T := by
    intro us u S hsaw hS
    have hts : ∀ f ∈ us.map fun a => ((fun _ : ℝ => a.1), a.2), Continuous f.1 := by
      intro f hf
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact continuous_const
    have hmap : ∀ p : ℝ,
        ((us.map fun a => ((fun _ : ℝ => a.1), a.2)).map fun f => (f.1 p, f.2)) = us :=
      fun p => by simp [List.map_map, Function.comp_def]
    have hev := IsTransSawtooth.eventually (p₀ := 0) hQf hA hB (ContList.const l) hrotf hts
      (continuous_const : Continuous fun _ : ℝ => u) hadm0.embedded hneg0
      (by rw [hmap]; simpa using hsaw.congr_carrier h0.carrier_eq.symm)
    set Wf : ℝ → PolyLink n := fun e => Function.update (Qf e) i (AffineMap.lineMap A B e ::
      (sawInner (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) us u ++
        AffineMap.lineMap A B (1 - e) :: l)) with hWfdef
    have hWf : ContFamily Wf := hQf.update_sawInner i hA hB (ContList.const l) us u
    have hW0 : Wf 0 = Function.update Q i (A :: (sawInner A B us u ++ B :: l)) := by
      simp [hWfdef, hQfdef]
    have hstep : Q.TStep (Function.update Q i (A :: (sawInner A B us u ++ B :: l))) :=
      ⟨i, A, B, l, us, u, hrot, hAB, hsaw, hun, rfl⟩
    filter_upwards [hev, TResolves.eventually hE hWf (p₀ := 0) (hW0 ▸ hstep.admissible hQ)
      (hW0 ▸ hS)] with e h1 h2
    rw [hmap] at h1
    exact ⟨h1, h2.2⟩
  obtain ⟨e, hclear, hcard, ⟨hse, T, hT, hET⟩, hse', T', hT', hET'⟩ :=
    ((eventually_clear_ends hQ hrot hAB hun).and
      (((hQf.eventually_ncard_negEdges_le (p₀ := 0) hadm0.embedded hadm0.axisGeneric).and
        ((key hs hR).and (key hs' hR'))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hadm, hune, hnege, hclA, hclB⟩ := hclear
  have hle : (Qf 0).negEdges.ncard = Q.negEdges.ncard := by
    congr 1
    ext g
    simp only [negEdges, mem_ofPred_eq, h0.edges_eq]
  have hctx : EdgeContext E (Qf e) i (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) l :=
    ⟨hE, hadm, hrotf e, hnege, hune, hclA, hclB, fun P S S' hP hlt =>
      hU P S S' hP (hlt.trans_le (hcard.trans hle.le))⟩
  have hclass := hctx.tSameClass_chainLink hse.chainTo hse'.chainTo
  simp only [chainLink_append_singleton] at hclass
  obtain ⟨S, S', hS, hS', hSS'⟩ := hclass
  have hlt : ∀ {us : List (R3 × ℝ)} {u : R3}, IsTransSawtooth (Qf e) (AffineMap.lineMap A B e)
      (AffineMap.lineMap A B (1 - e)) us u → ∀ {S S' : PolyLink n},
      TResolves (Function.update (Qf e) i (AffineMap.lineMap A B e ::
        (sawInner (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) us u ++
          AffineMap.lineMap A B (1 - e) :: l))) S →
      TResolves (Function.update (Qf e) i (AffineMap.lineMap A B e ::
        (sawInner (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) us u ++
          AffineMap.lineMap A B (1 - e) :: l))) S' → E S S' := by
    intro us u hsaw S S' h1 h2
    have hstep : (Qf e).TStep _ := ⟨i, _, _, l, us, u, hrotf e, hnege, hsaw, hune, rfl⟩
    exact hctx.unique _ S S' (hstep.admissible hadm)
      (by have := hstep.ncard_negEdges hadm.embedded; omega) h1 h2
  exact hE.trans hET (hE.trans (hlt hse hT hS) (hE.trans hSS'
    (hE.trans (hlt hse' hS' hT') (hE.symm hET'))))

/-- **Any two resolutions are related.**  For a transverse Markov relation, any two resolutions
of an admissible link are related. -/
theorem rel_of_tResolves (hE : TMarkovRel E) {Q R R' : PolyLink n} (hQ : Q.Admissible)
    (h : Q.TResolves R) (h' : Q.TResolves R') : E R R' := by
  obtain ⟨k, hk⟩ : ∃ k, Q.negEdges.ncard = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing Q R R' with
  | _ k ih =>
  by_cases hpos : Q.Positive
  · rw [hpos.eq_of_tResolves h, hpos.eq_of_tResolves h']
    exact hE.refl ⟨hQ.embedded, hpos, hQ.transverse⟩
  have hU : ∀ P S S' : PolyLink n, P.Admissible → P.negEdges.ncard < Q.negEdges.ncard →
      P.TResolves S → P.TResolves S' → E S S' := fun P S S' hP hlt hS hS' =>
    ih _ (hk ▸ hlt) hP hS hS' rfl
  obtain ⟨hsteps, hRpos⟩ := h
  obtain ⟨hsteps', hRpos'⟩ := h'
  rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨Q₁, hstep, hrest⟩
  · exact absurd hRpos hpos
  rcases Relation.ReflTransGen.cases_head hsteps' with rfl | ⟨Q₁', hstep', hrest'⟩
  · exact absurd hRpos' hpos
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, hun, rfl⟩ := hstep
  obtain ⟨i', A', B', l', ts', D', hrot', hAB', hs', hun', rfl⟩ := hstep'
  by_cases hee : (A, B) = (A', B')
  · obtain ⟨rfl, rfl⟩ : A = A' ∧ B = B' := by simpa using hee
    obtain ⟨rfl, hl⟩ := hQ.embedded.eq_of_isRotated_cons hrot hrot'
    obtain rfl : l = l' := by simpa using hl
    exact rel_of_sawteeth hE hQ hU hrot hAB hun hs hs' ⟨hrest, hRpos⟩ ⟨hrest', hRpos'⟩
  · obtain ⟨us, u, us', u', hsu, hsu', P, P', hP, hP', hPP'⟩ :=
      exists_tStep_diamond hQ hrot hrot' hAB hAB' hun hun' hee
    have hstep₁ : Q.TStep (Function.update Q i (A :: (sawInner A B us u ++ B :: l))) :=
      ⟨i, A, B, l, us, u, hrot, hAB, hsu, hun, rfl⟩
    have hPadm := hP.admissible (hstep₁.admissible hQ)
    obtain ⟨S, hS, -⟩ := exists_tResolves hPadm ∅ (by simp)
    obtain ⟨S', hS', hSS'⟩ := hPP'.tResolves hS
    exact hE.trans
      (rel_of_sawteeth hE hQ hU hrot hAB hun hs hsu ⟨hrest, hRpos⟩ (TResolves.head hP hS))
      (hE.trans (hE.rot (hS.braided hPadm) hSS')
        (rel_of_sawteeth hE hQ hU hrot' hAB' hun' hsu' hs' (TResolves.head hP' hS')
          ⟨hrest', hRpos'⟩))

/-- Having the same class is transitive over an admissible link. -/
theorem TSameClass.trans (hE : TMarkovRel E) {Q Q' Q'' : PolyLink n} (hQ' : Q'.Admissible)
    (h : TSameClass E Q Q') (h' : TSameClass E Q' Q'') : TSameClass E Q Q'' :=
  h.trans_of hE (fun _ _ => rel_of_tResolves hE hQ') h'

/-- A rotation of the vertex lists of an admissible link keeps the class. -/
theorem Rot.tSameClass (hE : TMarkovRel E) {Q Q' : PolyLink n} (h : Q.Rot Q')
    (hQ : Q.Admissible) : TSameClass E Q Q' := by
  obtain ⟨R, hR, -⟩ := exists_tResolves hQ ∅ (by simp)
  exact h.tSameClass_of hE hQ hR

/-- **The class is locally constant.** -/
theorem ContFamily.eventually_tSameClass (hE : TMarkovRel E) {X : Type*} [TopologicalSpace X]
    {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X} (h : (Q p₀).Admissible) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Admissible ∧ TSameClass E (Q p₀) (Q p) := by
  obtain ⟨R, hR, -⟩ := exists_tResolves h ∅ (by simp)
  exact hQ.eventually_tSameClass_of hE h hR

end PolyLink
