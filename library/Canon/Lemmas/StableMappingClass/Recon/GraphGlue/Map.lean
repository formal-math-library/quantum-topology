/-
The gluing map of a stable graph cut at an edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Presented

/-!
# The gluing map of a cut graph

On Deligne–Mumford data gluing along a stable graph is gluing along the parts left by cutting an
edge, followed by the elementary gluing at that edge.

## Main definitions

* `SepCut.cutMap`, `LoopCut.cutMap`: the spaces of the vertices of the parts.

## Main results

* `SepCut.glueGraph_eq`, `LoopCut.glueGraph_eq`: the factorisations.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon.Cut

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {g n : ℕ}

/-- The point with a given slot. -/
def slotPoint (Γ : StableGraph g n) (s : Γ.Slot) : Σ v, Fin (Γ.valence v) :=
  (Equiv.ofBijective _ (bijective_slot Γ)).symm s

/-- The slot of the point with a slot. -/
theorem slot_slotPoint (Γ : StableGraph g n) (s : Γ.Slot) :
    Γ.slot (slotPoint Γ s).1 (slotPoint Γ s).2 = s :=
  (Equiv.ofBijective _ (bijective_slot Γ)).apply_symm_apply s

/-- The point with the slot of a point. -/
theorem slotPoint_slot (Γ : StableGraph g n) (p : Σ v, Fin (Γ.valence v)) :
    slotPoint Γ (Γ.slot p.1 p.2) = p :=
  (Equiv.ofBijective _ (bijective_slot Γ)).symm_apply_apply p

/-- The point of a leg. -/
theorem graphLeg_eq (Γ : StableGraph g n) (j : Fin n) : graphLeg Γ j = slotPoint Γ (.inl j) :=
  (slotPoint_slot Γ (graphLeg Γ j)).symm.trans (congrArg (slotPoint Γ) (slot_graphLeg Γ j))

/-- The pairs of points joined along the edges. -/
theorem graphJoins_eq_range (Γ : StableGraph g n) :
    graphJoins Γ =
      range fun k => s(slotPoint Γ (.inr (k, false)), slotPoint Γ (.inr (k, true))) := by
  ext z
  constructor
  · rintro ⟨k, a, b, ha, hb, rfl⟩
    exact ⟨k, by simp only [← ha, ← hb, slotPoint_slot]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, _, _, slot_slotPoint _ _, slot_slotPoint _ _, rfl⟩

namespace Part

variable {Γ : StableGraph g n} {h m : ℕ} {L : StableGraph h m} {q : Part Γ L}

/-- The point of a slot of a full part lies over the point of the slot in the graph. -/
theorem slotPoint_eq (hq : q.IsFull) (s : L.Slot) :
    (⟨q.vertex (slotPoint L s).1, slotPerm hq (slotPoint L s).1 (slotPoint L s).2⟩ :
      Σ v, Fin (Γ.valence v)) = slotPoint Γ (q.slot s) :=
  (bijective_slot Γ).1 (by
    simp only [slot_slotPerm, slot_slotPoint])

end Part

variable (M : ModuliIntersectionData.{1})

namespace SepCut

variable {M} {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
  {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}

variable (M) in
/-- The spaces of the vertices of the two sides of a separating cut. -/
def cutMap (d : SepCut Γ e s L R) : C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
    (∀ v, M.space (L.genus v) (L.valence v)) × (∀ v, M.space (R.genus v) (R.valence v))) where
  toFun x := (fun v => Part.vertexMap M d.isFull_fst v (x (d.fst.vertex v)),
    fun v => Part.vertexMap M d.isFull_snd v (x (d.snd.vertex v)))
  continuous_toFun :=
    (continuous_pi fun _ => (ContinuousMap.continuous _).comp (continuous_apply _)).prodMk
      (continuous_pi fun _ => (ContinuousMap.continuous _).comp (continuous_apply _))

/-- **The gluing map of a graph cut at a separating edge.** -/
theorem glueGraph_eq (hM : M.IsDeligneMumford) (d : SepCut Γ e s L R)
    (x : ∀ w, M.space (Γ.genus w) (Γ.valence w)) :
    M.glueGraph Γ x = s.glue M.toModularGluingData
      (M.glueGraph L (cutMap M d x).1, M.glueGraph R (cutMap M d x).2) := by
  obtain ⟨φ, hφ⟩ := exists_isGluingHomeomorph M hM
  choose Cs hCs using fun w => exists_isPresentedAt (M := M) (e := φ) (x w)
  have hΓ := hφ.presentedAt_glueGraph Γ hCs
  have hL := hφ.presentedAt_glueGraph L fun v =>
    hφ.presentedAt_vertexMap d.isFull_fst v (hCs (d.fst.vertex v))
  have hR := hφ.presentedAt_glueGraph R fun v =>
    hφ.presentedAt_vertexMap d.isFull_snd v (hCs (d.snd.vertex v))
  have hLR := hφ.presentedAt_relabel
    (hφ.presentedAt_glueSep hL hR s.genus_eq s.card_add_card_compl) s.relabelling
  let X : Fin Γ.numVertices → Type := fun w => (Cs w).carrier
  let f : (Σ v, X (d.fst.vertex v)) ⊕ (Σ v, X (d.snd.vertex v)) → Σ w, X w :=
    Sum.elim (fun p => ⟨d.fst.vertex p.1, p.2⟩) (fun p => ⟨d.snd.vertex p.1, p.2⟩)
  have hb : Bijective f := by
    refine ⟨?_, fun p => ?_⟩
    · rintro (⟨v, a⟩ | ⟨v, a⟩) (⟨w, b⟩ | ⟨w, b⟩) h
      · obtain rfl : v = w :=
          Sum.inl.inj (d.bijective_vertex.1 (congrArg (fun p => p.1) h))
        exact congrArg (fun b : X (d.fst.vertex v) =>
          (Sum.inl ⟨v, b⟩ : (Σ v, X (d.fst.vertex v)) ⊕ (Σ v, X (d.snd.vertex v))))
          (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      · exact (Sum.inl_ne_inr (d.bijective_vertex.1
          (a₁ := .inl v) (a₂ := .inr w) (congrArg (fun p => p.1) h))).elim
      · exact (Sum.inr_ne_inl (d.bijective_vertex.1
          (a₁ := .inr v) (a₂ := .inl w) (congrArg (fun p => p.1) h))).elim
      · obtain rfl : v = w :=
          Sum.inr.inj (d.bijective_vertex.1 (congrArg (fun p => p.1) h))
        exact congrArg (fun b : X (d.snd.vertex v) =>
          (Sum.inr ⟨v, b⟩ : (Σ v, X (d.fst.vertex v)) ⊕ (Σ v, X (d.snd.vertex v))))
          (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · obtain ⟨w, a⟩ := p
      obtain ⟨v | v, rfl⟩ := d.bijective_vertex.2 w
      · exact ⟨.inl ⟨v, a⟩, rfl⟩
      · exact ⟨.inr ⟨v, a⟩, rfl⟩
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun p : Σ v, X (d.fst.vertex v) => (⟨d.fst.vertex p.1, p.2⟩ : Σ w, X w)) :=
    mdifferentiable_of_comp_sigmaMk fun _ => mdifferentiable_sigmaMk (X := X) _
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun p : Σ v, X (d.snd.vertex v) => (⟨d.snd.vertex p.1, p.2⟩ : Σ w, X w)) :=
    mdifferentiable_of_comp_sigmaMk fun _ => mdifferentiable_sigmaMk (X := X) _
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective (mdifferentiable_sumElim hl hr)
    (.of_continuous_injective_isOpenMap (Continuous.sumElim hl.continuous hr.continuous) hb.1
      ((isOpenMap_sigma.2 fun v => isOpenMap_sigmaMk).sumElim
        (isOpenMap_sigma.2 fun v => isOpenMap_sigmaMk))) hb
  let pt : (Σ w, Fin (Γ.valence w)) → Σ w, X w := fun p => ⟨p.1, (Cs p.1).mark p.2⟩
  have hptL : ∀ t, pt ⟨d.fst.vertex (slotPoint L t).1,
      Part.slotPerm d.isFull_fst _ (slotPoint L t).2⟩ = pt (slotPoint Γ (d.fst.slot t)) :=
    fun t => congrArg pt (Part.slotPoint_eq d.isFull_fst t)
  have hptR : ∀ t, pt ⟨d.snd.vertex (slotPoint R t).1,
      Part.slotPerm d.isFull_snd _ (slotPoint R t).2⟩ = pt (slotPoint Γ (d.snd.slot t)) :=
    fun t => congrArg pt (Part.slotPoint_eq d.isFull_snd t)
  have hlegL : ∀ j w, d.fst.leg j = w → pt ⟨d.fst.vertex (graphLeg L j).1,
      Part.slotPerm d.isFull_fst _ (graphLeg L j).2⟩ = pt (slotPoint Γ w) := fun j w hw => by
    rw [graphLeg_eq, ← hw]
    exact hptL (.inl j)
  have hlegR : ∀ j w, d.snd.leg j = w → pt ⟨d.snd.vertex (graphLeg R j).1,
      Part.slotPerm d.isFull_snd _ (graphLeg R j).2⟩ = pt (slotPoint Γ w) := fun j w hw => by
    rw [graphLeg_eq, ← hw]
    exact hptR (.inl j)
  have hendL := hlegL (Fin.last _) (.inr (e, false)) (by simp [d.leg_fst])
  have hendR := hlegR (Fin.last _) (.inr (e, true)) (by simp [d.leg_snd])
  have hmarkL : ∀ i, pt ⟨d.fst.vertex (graphLeg L i.castSucc).1,
      Part.slotPerm d.isFull_fst _ (graphLeg L i.castSucc).2⟩ =
        pt (graphLeg Γ (s.label (.inl i))) :=
    fun i => by rw [graphLeg_eq Γ]; exact hlegL _ _ (by simp [d.leg_fst])
  have hmarkR : ∀ i, pt ⟨d.snd.vertex (graphLeg R i.castSucc).1,
      Part.slotPerm d.isFull_snd _ (graphLeg R i.castSucc).2⟩ =
        pt (graphLeg Γ (s.label (.inr i))) :=
    fun i => by rw [graphLeg_eq Γ]; exact hlegR _ _ (by simp [d.leg_snd])
  simp only [pt] at hptL hptR hendL hendR hmarkL hmarkR
  refine hΓ.eq (hLR.map F) ?_ fun j => ?_
  · rw [image_union, image_union, image_singleton, image_union, image_union, image_union,
      image_union, image_iUnion, image_iUnion]
    simp only [hF, graphJoins_eq_range, ← range_comp, ← image_comp, comp_def, Sym2.map_map,
      Sym2.map_mk, Sum.elim_inl, Sum.elim_inr, image_iUnion]
    rw [← d.bijective_vertex.surjective.iUnion_comp, ← d.bijective_edge.surjective.range_comp,
      Sum.comp_elim, Sum.comp_elim, Sum.elim_range, Sum.elim_range]
    simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, comp_def, hptL, hptR, hendL, hendR,
      Part.slot, range_const]
    ac_rfl
  · obtain ⟨a, rfl⟩ := s.bijective_label.2 j
    rcases a with a | a <;>
      simp [hF, hmarkL, hmarkR, Split.relabelling, Equiv.ofBijective_symm_apply_apply]

end SepCut

namespace LoopCut

variable {M} {Γ : StableGraph g n} {e : Fin Γ.numEdges} {z : {g' : Fin g // (g' : ℕ) + 1 = g}}
  {L : StableGraph (z.1 : ℕ) (n + 2)}

variable (M) in
/-- The spaces of the vertices of the part left by a non-separating cut. -/
def cutMap (d : LoopCut Γ e z L) :
    C((∀ w, M.space (Γ.genus w) (Γ.valence w)), ∀ v, M.space (L.genus v) (L.valence v)) where
  toFun x v := Part.vertexMap M d.isFull v (x (d.part.vertex v))
  continuous_toFun :=
    continuous_pi fun _ => (ContinuousMap.continuous _).comp (continuous_apply _)

/-- **The gluing map of a graph cut at a non-separating edge.** -/
theorem glueGraph_eq (hM : M.IsDeligneMumford) (d : LoopCut Γ e z L)
    (x : ∀ w, M.space (Γ.genus w) (Γ.valence w)) :
    M.glueGraph Γ x = M.glueNonsep (n := n) z.2 (M.glueGraph L (cutMap M d x)) := by
  obtain ⟨φ, hφ⟩ := exists_isGluingHomeomorph M hM
  choose Cs hCs using fun w => exists_isPresentedAt (M := M) (e := φ) (x w)
  have hΓ := hφ.presentedAt_glueGraph Γ hCs
  have hL := hφ.presentedAt_glueNonsep (hφ.presentedAt_glueGraph L fun v =>
    hφ.presentedAt_vertexMap d.isFull v (hCs (d.part.vertex v))) z.2
  let X : Fin Γ.numVertices → Type := fun w => (Cs w).carrier
  have hb : Bijective fun p : Σ v, X (d.part.vertex v) => (⟨d.part.vertex p.1, p.2⟩ : Σ w, X w) :=
    (Equiv.sigmaCongrLeft (β := X) (Equiv.ofBijective _ d.bijective_vertex)).bijective
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun p : Σ v, X (d.part.vertex v) => (⟨d.part.vertex p.1, p.2⟩ : Σ w, X w)) :=
    mdifferentiable_of_comp_sigmaMk fun _ => mdifferentiable_sigmaMk (X := X) _
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective hl
    (.of_continuous_injective_isOpenMap hl.continuous hb.1
      (isOpenMap_sigma.2 fun v => isOpenMap_sigmaMk)) hb
  let pt : (Σ w, Fin (Γ.valence w)) → Σ w, X w := fun p => ⟨p.1, (Cs p.1).mark p.2⟩
  have hpt : ∀ t, pt ⟨d.part.vertex (slotPoint L t).1,
      Part.slotPerm d.isFull _ (slotPoint L t).2⟩ = pt (slotPoint Γ (d.part.slot t)) :=
    fun t => congrArg pt (Part.slotPoint_eq d.isFull t)
  have hleg : ∀ j w, d.part.leg j = w → pt ⟨d.part.vertex (graphLeg L j).1,
      Part.slotPerm d.isFull _ (graphLeg L j).2⟩ = pt (slotPoint Γ w) := fun j w hw => by
    rw [graphLeg_eq, ← hw]
    exact hpt (.inl j)
  have hendFst := hleg (Fin.last n).castSucc (.inr (e, false)) (by simp [d.leg_eq])
  have hendSnd := hleg (Fin.last (n + 1)) (.inr (e, true)) (by simp [d.leg_eq])
  have hmark : ∀ i : Fin n, pt ⟨d.part.vertex (graphLeg L i.castSucc.castSucc).1,
      Part.slotPerm d.isFull _ (graphLeg L i.castSucc.castSucc).2⟩ = pt (graphLeg Γ i) :=
    fun i => by rw [graphLeg_eq Γ]; exact hleg _ _ (by simp [d.leg_eq])
  simp only [pt] at hpt hendFst hendSnd hmark
  refine hΓ.eq (hL.map F) ?_ fun j => ?_
  · rw [image_union, image_singleton, image_union, image_iUnion]
    simp only [hF, graphJoins_eq_range, ← range_comp, ← image_comp, comp_def, Sym2.map_map,
      Sym2.map_mk]
    rw [← d.bijective_vertex.surjective.iUnion_comp, ← d.bijective_edge.surjective.range_comp,
      Sum.comp_elim, Sum.elim_range]
    simp only [comp_def, hpt, hendFst, hendSnd, Part.slot, Sum.elim_inr, range_const]
    ac_rfl
  · simp [hF, hmark]

end LoopCut

end StableMappingClass.Recon.Cut
