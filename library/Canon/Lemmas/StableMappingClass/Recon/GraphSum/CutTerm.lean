/-
The term of a coloured graph cut at an edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.PairClass
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Vertex
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Coloured

/-!
# The term of a coloured graph cut at an edge

The colourings of a graph cut at an edge are the colours of the two ends of the edge together with
colourings of the parts, and the class of a colouring is the pull-back of the product of those of
the parts.

## Main results

* `StableMappingClass.Recon.sum_colourings_sepCut`, `sum_colourings_loopCut`: the sums over
  colourings with numbers which factor at the edge.
* `StableMappingClass.Recon.colouredTerm_sepCut`: the term at a separating edge.
* `StableMappingClass.Recon.colouredTerm_loopCut`: the term at a non-separating edge.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Function Finset

noncomputable section

namespace StableMappingClass.Recon

/-- A product of commuting factors taken along an injective list of all indices. -/
theorem prod_map_eq_prod_ofFn {A : Type*} [Monoid A] {V : ℕ} {G : Fin V → A}
    (hG : ∀ v w, Commute (G v) (G w)) {l : List (Fin V)} (hl : l.Nodup) (hmem : ∀ v, v ∈ l) :
    (l.map G).prod = (List.ofFn G).prod := by
  rw [List.ofFn_eq_map]
  refine (((List.perm_ext_iff_of_nodup hl (List.nodup_finRange V)).2 fun v =>
    iff_of_true (hmem v) (List.mem_finRange v)).map G).prod_eq' ?_
  rw [List.pairwise_map]
  exact List.pairwise_of_forall fun v w => hG v w

variable {M : ModuliIntersectionData.{1}} {C : Type} {g n : ℕ} {Γ : StableGraph g n}
  {e : Fin Γ.numEdges} {Φ : ∀ g m, (Fin m → C) → ComplexCohomology (M.space g m)}

/-- Pull-backs of the classes at the vertices commute. -/
theorem commute_vertexClass (hΦ : IsColouredFamily Φ) (f : Γ.Slot → C)
    (v w : Fin Γ.numVertices) :
    Commute
      (ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x v, continuous_apply v⟩
        (Φ (Γ.genus v) (Γ.valence v) (f ∘ Γ.slot v)))
      (ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
        (Φ (Γ.genus w) (Γ.valence w) (f ∘ Γ.slot w))) :=
  ((hΦ.isEvenClass _ _ (Γ.two_lt_valence v) _).pullback _).commute _

/-- The pull-back of the class of a colouring of a full part. -/
theorem pullback_colouredClass_part (hΦ : IsColouredFamily Φ) {h m : ℕ} {L : StableGraph h m}
    {q : Cut.Part Γ L} (hq : q.IsFull)
    (π : C((∀ w, M.space (Γ.genus w) (Γ.valence w)), (∀ w, M.space (L.genus w) (L.valence w))))
    (hπ : ∀ x v, π x v = Cut.Part.vertexMap M hq v (x (q.vertex v))) (f : Γ.Slot → C) :
    ComplexCohomology.pullback π (colouredClass Φ L (f ∘ q.slot)) =
      ((List.ofFn q.vertex).map fun w => ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
        (Φ (Γ.genus w) (Γ.valence w) (f ∘ Γ.slot w))).prod := by
  rw [colouredClass, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun v => ?_))
  rw [Function.comp_apply, Function.comp_apply, ComplexCohomology.pullback,
    singularCohomologyRingMap_map, ← Cut.Part.pullback_vertexMap_family M Φ hq v
      (hΦ.relabel _ _ (L.two_lt_valence v)) f,
    ComplexCohomology.pullback, singularCohomologyRingMap_map]
  exact congrArg (fun F => singularCohomologyRingMap ℂ F _)
    (ContinuousMap.ext fun x => hπ x v)

section Separating

variable {s : Split g n} {L : StableGraph s.genusFst (s.legs.card + 1)}
  {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)} (d : Cut.SepCut Γ e s L R)
  (cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
    (∀ w, M.space (L.genus w) (L.valence w)) × (∀ w, M.space (R.genus w) (R.valence w))))
  (hfst : ∀ x v, (cut x).1 v = Cut.Part.vertexMap M d.isFull_fst v (x (d.fst.vertex v)))
  (hsnd : ∀ x v, (cut x).2 v = Cut.Part.vertexMap M d.isFull_snd v (x (d.snd.vertex v)))

include hfst hsnd in
/-- The class of a colouring from those of the parts. -/
theorem colouredClass_sepCut (hΦ : IsColouredFamily Φ) (f : Γ.Slot → C) :
    ComplexCohomology.pullback cut
        (pairClass (colouredClass Φ L (f ∘ d.fst.slot)) (colouredClass Φ R (f ∘ d.snd.slot))) =
      colouredClass Φ Γ f := by
  rw [pairClass, map_mul]
  simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
  refine (congrArg₂ (· * ·)
    (pullback_colouredClass_part hΦ d.isFull_fst (ContinuousMap.fst.comp cut) hfst f)
    (pullback_colouredClass_part hΦ d.isFull_snd (ContinuousMap.snd.comp cut) hsnd f)).trans ?_
  rw [← List.prod_append, ← List.map_append]
  refine prod_map_eq_prod_ofFn (commute_vertexClass hΦ f) ?_ fun v => ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.2 fun a b h => Sum.inl.inj (d.bijective_vertex.1 h),
      List.nodup_ofFn.2 fun a b h => Sum.inr.inj (d.bijective_vertex.1 h), ?_⟩
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact Sum.inl_ne_inr (d.bijective_vertex.1 (a₁ := .inl i) (a₂ := .inr j) hab)
  · obtain ⟨i | i, hi⟩ := d.bijective_vertex.2 v
    · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, hi⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, hi⟩)

/-- The weight of a colouring from those of the parts. -/
theorem colouredWeight_sepCut (E : C → C → ℂ) (f : Γ.Slot → C) :
    colouredWeight E Γ f = E (f (.inr (e, false))) (f (.inr (e, true))) *
      (colouredWeight E L (f ∘ d.fst.slot) * colouredWeight E R (f ∘ d.snd.slot)) := by
  rw [colouredWeight, ← d.bijective_edge.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [colouredWeight, Cut.Part.slot, mul_comm]

include hfst hsnd in
/-- **The colourings of a graph cut at a separating edge**, with numbers which factor over the
edge and the parts. -/
theorem sum_colourings_sepCut (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C)
    {wΓ : (Γ.Slot → C) → ℂ} (w₀ : C → C → ℂ) (wL : (L.Slot → C) → ℂ) (wR : (R.Slot → C) → ℂ)
    (hw : ∀ f, wΓ f = w₀ (f (.inr (e, false))) (f (.inr (e, true))) *
      (wL (f ∘ d.fst.slot) * wR (f ∘ d.snd.slot))) :
    ∑ f ∈ colourings Γ S p, wΓ f • colouredClass Φ Γ f =
      ∑ x ∈ S, ∑ y ∈ S, w₀ x y • ComplexCohomology.pullback cut (pairClass
        (∑ f ∈ colourings L S (Fin.snoc (fun i => p (s.label (.inl i))) x),
          wL f • colouredClass Φ L f)
        (∑ f ∈ colourings R S (Fin.snoc (fun i => p (s.label (.inr i))) y),
          wR f • colouredClass Φ R f)) := by
  classical
  let eqv := Equiv.ofBijective _ d.bijective_slot
  simp only [pairClass, map_sum, Finset.sum_mul_sum, Finset.smul_sum, map_smul,
    smul_mul_smul_comm, smul_smul, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun f _ => ⟨(f (.inr (e, false)), f (.inr (e, true))),
      (f ∘ d.fst.slot, f ∘ d.snd.slot)⟩)
    (fun F _ => Sum.elim F.2.1 F.2.2 ∘ eqv.symm) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_colourings] at hf
    simp only [mem_sigma, mem_product, mem_colourings]
    refine ⟨⟨hf.2 _, hf.2 _⟩, ⟨fun l => ?_, fun h => hf.2 _⟩, fun l => ?_, fun h => hf.2 _⟩
    all_goals
      induction l using Fin.lastCases with
      | last => simp [Cut.Part.slot, d.leg_fst, d.leg_snd]
      | cast i => simp [Cut.Part.slot, d.leg_fst, d.leg_snd, hf.1]
  · rintro ⟨⟨x, y⟩, FL, FR⟩ hF
    simp only [mem_sigma, mem_product, mem_colourings] at hF
    obtain ⟨⟨hx, hy⟩, ⟨hFL, hFL'⟩, hFR, hFR'⟩ := hF
    rw [mem_colourings]
    refine ⟨fun l => ?_, fun h => ?_⟩
    · obtain ⟨i | i, rfl⟩ := s.bijective_label.2 l
      · rw [Function.comp_apply, eqv.symm_apply_eq.2 (show _ = eqv (.inl (.inl i.castSucc)) by
          simp [eqv, Cut.Part.slot, d.leg_fst])]
        simpa using hFL i.castSucc
      · rw [Function.comp_apply, eqv.symm_apply_eq.2 (show _ = eqv (.inr (.inl i.castSucc)) by
          simp [eqv, Cut.Part.slot, d.leg_snd])]
        simpa using hFR i.castSucc
    · obtain ⟨⟨l | k⟩ | ⟨l | k⟩, hk⟩ := eqv.surjective (.inr h)
      all_goals rw [Function.comp_apply, eqv.symm_apply_eq.2 hk.symm]
      · induction l using Fin.lastCases with
        | last => simpa [hFL] using hx
        | cast i => simp [eqv, Cut.Part.slot, d.leg_fst] at hk
      · exact hFL' k
      · induction l using Fin.lastCases with
        | last => simpa [hFR] using hy
        | cast i => simp [eqv, Cut.Part.slot, d.leg_snd] at hk
      · exact hFR' k
  · intro f hf
    funext a
    simp only [Function.comp_apply]
    obtain ⟨a | a, rfl⟩ := eqv.surjective a <;> rw [Equiv.symm_apply_apply] <;> rfl
  · rintro ⟨⟨x, y⟩, FL, FR⟩ hF
    simp only [mem_sigma, mem_product, mem_colourings] at hF
    obtain ⟨-, ⟨hFL, -⟩, hFR, -⟩ := hF
    have hl : ∀ a, (Sum.elim FL FR ∘ eqv.symm) (d.fst.slot a) = FL a := fun a => by
      rw [Function.comp_apply, eqv.symm_apply_eq.2 (show d.fst.slot a = eqv (.inl a) from rfl)]; rfl
    have hr : ∀ a, (Sum.elim FL FR ∘ eqv.symm) (d.snd.slot a) = FR a := fun a => by
      rw [Function.comp_apply, eqv.symm_apply_eq.2 (show d.snd.slot a = eqv (.inr a) from rfl)]; rfl
    have hx := hl (.inl (Fin.last _))
    have hy := hr (.inl (Fin.last _))
    simp only [Cut.Part.slot, Sum.elim_inl, d.leg_fst, d.leg_snd, Fin.lastCases_last, hFL, hFR,
      Fin.snoc_last] at hx hy
    refine Sigma.ext (Prod.ext hx hy) (heq_of_eq (Prod.ext (funext hl) (funext hr)))
  · intro f hf
    rw [hw, ← colouredClass_sepCut d cut hfst hsnd hΦ f]
    rfl

include hfst hsnd in
/-- **The term at a separating edge.** -/
theorem colouredTerm_sepCut (hΦ : IsColouredFamily Φ) (E : C → C → ℂ) (S : Finset C)
    (p : Fin n → C) :
    colouredTerm Φ E Γ S p = ∑ x ∈ S, ∑ y ∈ S, E x y • ComplexCohomology.pullback cut (pairClass
      (colouredTerm Φ E L S (Fin.snoc (fun i => p (s.label (.inl i))) x))
      (colouredTerm Φ E R S (Fin.snoc (fun i => p (s.label (.inr i))) y))) :=
  sum_colourings_sepCut d cut hfst hsnd hΦ S p E _ _ (colouredWeight_sepCut d E)

end Separating

section NonSeparating

variable {x : {g' : Fin g // (g' : ℕ) + 1 = g}} {L : StableGraph (x.1 : ℕ) (n + 2)}
  (d : Cut.LoopCut Γ e x L)
  (cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)), (∀ w, M.space (L.genus w) (L.valence w))))
  (hcut : ∀ y v, cut y v = Cut.Part.vertexMap M d.isFull v (y (d.part.vertex v)))

include hcut in
/-- **The colourings of a graph cut at a non-separating edge**, with numbers which factor over the
edge and the part. -/
theorem sum_colourings_loopCut (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C)
    {wΓ : (Γ.Slot → C) → ℂ} (w₀ : C → C → ℂ) (wL : (L.Slot → C) → ℂ)
    (hw : ∀ f, wΓ f = w₀ (f (.inr (e, false))) (f (.inr (e, true))) * wL (f ∘ d.part.slot)) :
    ∑ f ∈ colourings Γ S p, wΓ f • colouredClass Φ Γ f =
      ∑ a ∈ S, ∑ b ∈ S, w₀ a b • ComplexCohomology.pullback cut
        (∑ f ∈ colourings L S (Fin.snoc (Fin.snoc p a : Fin (n + 1) → C) b),
          wL f • colouredClass Φ L f) := by
  classical
  let eqv := Equiv.ofBijective _ d.bijective_slot
  have hclass : ∀ f : Γ.Slot → C,
      ComplexCohomology.pullback cut (colouredClass Φ L (f ∘ d.part.slot)) =
        colouredClass Φ Γ f := fun f => by
    rw [pullback_colouredClass_part hΦ d.isFull cut hcut f]
    exact prod_map_eq_prod_ofFn (commute_vertexClass hΦ f)
      (List.nodup_ofFn.2 d.bijective_vertex.1) fun v => List.mem_ofFn.2 (d.bijective_vertex.2 v)
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij' (fun f _ => ⟨(f (.inr (e, false)), f (.inr (e, true))),
      f ∘ d.part.slot⟩)
    (fun F _ => F.2 ∘ eqv.symm) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_colourings] at hf
    simp only [mem_sigma, mem_product, mem_colourings]
    refine ⟨⟨hf.2 _, hf.2 _⟩, fun l => ?_, fun h => hf.2 _⟩
    induction l using Fin.lastCases with
    | last => simp [Cut.Part.slot, d.leg_eq]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [Cut.Part.slot, d.leg_eq]
      | cast j => simp [Cut.Part.slot, d.leg_eq, hf.1]
  · rintro ⟨⟨a, b⟩, F⟩ hF
    simp only [mem_sigma, mem_product, mem_colourings] at hF
    obtain ⟨⟨ha, hb⟩, hF, hF'⟩ := hF
    rw [mem_colourings]
    refine ⟨fun l => ?_, fun h => ?_⟩
    · rw [Function.comp_apply, eqv.symm_apply_eq.2 (show _ = eqv (.inl l.castSucc.castSucc) by
        simp [eqv, Cut.Part.slot, d.leg_eq])]
      simpa using hF l.castSucc.castSucc
    · obtain ⟨l | k, hk⟩ := eqv.surjective (.inr h)
      all_goals rw [Function.comp_apply, eqv.symm_apply_eq.2 hk.symm]
      · induction l using Fin.lastCases with
        | last => simpa [hF] using hb
        | cast i =>
          induction i using Fin.lastCases with
          | last => simpa [hF] using ha
          | cast j => simp [eqv, Cut.Part.slot, d.leg_eq] at hk
      · exact hF' k
  · intro f hf
    funext a
    simp only [Function.comp_apply]
    obtain ⟨a, rfl⟩ := eqv.surjective a
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨⟨a, b⟩, F⟩ hF
    simp only [mem_sigma, mem_product, mem_colourings] at hF
    obtain ⟨-, hF, -⟩ := hF
    have hl : ∀ z, (F ∘ eqv.symm) (d.part.slot z) = F z := fun z => by
      rw [Function.comp_apply, eqv.symm_apply_eq.2 (show d.part.slot z = eqv z from rfl)]
    have ha := hl (.inl (Fin.last n).castSucc)
    have hb := hl (.inl (Fin.last (n + 1)))
    simp only [Cut.Part.slot, Sum.elim_inl, d.leg_eq, Fin.lastCases_last, Fin.lastCases_castSucc,
      hF, Fin.snoc_last, Fin.snoc_castSucc] at ha hb
    exact Sigma.ext (Prod.ext ha hb) (heq_of_eq (funext hl))
  · intro f hf
    rw [hclass, hw]

include hcut in
/-- **The term at a non-separating edge.** -/
theorem colouredTerm_loopCut (hΦ : IsColouredFamily Φ) (E : C → C → ℂ) (S : Finset C)
    (p : Fin n → C) :
    colouredTerm Φ E Γ S p = ∑ a ∈ S, ∑ b ∈ S, E a b • ComplexCohomology.pullback cut
      (colouredTerm Φ E L S (Fin.snoc (Fin.snoc p a : Fin (n + 1) → C) b)) :=
  sum_colourings_loopCut d cut hcut hΦ S p E _ fun f => by
    rw [colouredWeight, ← d.bijective_edge.prod_comp, Fintype.prod_sum_type]
    simp [colouredWeight, Cut.Part.slot, mul_comm]

end NonSeparating

end StableMappingClass.Recon
