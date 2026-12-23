import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Iso
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reparam

/-!
# Codes coloured by the components of a link

The code of a projection of a link is coloured by giving each component a colour. Such coloured
codes of one link, or of a reparametrised copy with the same colours, have the same values.
-/

noncomputable section

namespace Canon

namespace Link

open scoped Classical in
/-- The components without visits. -/
def unvisited {n : ℕ} {C : Type*} (v : C → Fin n × ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ x, (v x).1 ≠ i

lemma mem_unvisited {n : ℕ} {C : Type*} {v : C → Fin n × ℝ} {i : Fin n} :
    i ∈ unvisited v ↔ ∀ x, (v x).1 ≠ i := by
  simp [unvisited]

lemma card_unvisited {n : ℕ} {C : Type*} (v : C → Fin n × ℝ) :
    (unvisited v).card = Nat.card {i : Fin n // ∀ x, (v x).1 ≠ i} := by
  rw [← Nat.subtype_card (unvisited v) fun _ => mem_unvisited]

/-- Renumbered components without visits are those without the renumbered visits. -/
lemma map_unvisited {n n' : ℕ} {C C' : Type*} {v : C → Fin n × ℝ} {v' : C' → Fin n' × ℝ}
    (σ : Fin n ≃ Fin n') (φ : C → C') (hφ : Function.Surjective φ)
    (h : ∀ x, (v' (φ x)).1 = σ (v x).1) :
    (unvisited v).map σ.toEmbedding = unvisited v' := by
  ext j
  rw [Finset.mem_map_equiv, mem_unvisited, mem_unvisited, hφ.forall]
  refine forall_congr' fun x => not_congr ?_
  rw [h, Equiv.eq_symm_apply]

/-- Renumbering the crossings keeps the components without visits. -/
lemma unvisited_map {n : ℕ} {C C' : Type*} (e : C ≃ C') (v : C' × Bool → Fin n × ℝ) :
    unvisited (v ∘ Prod.map e id) = unvisited v := by
  simpa using map_unvisited (v := v ∘ Prod.map e id) (v' := v) (Equiv.refl _) (Prod.map e id)
    (e.surjective.prodMap Function.surjective_id) fun _ => rfl

end Link

namespace LinkDiagram

variable {D D' : LinkDiagram} {L L' : Link} {κ : Type}

/-- `D` is a projection of `L`, the edges having the colours of their components and the free
circles those of the components without crossings. -/
def IsColouredProjection (D : LinkDiagram) [D.Colouring κ] (L : Link)
    (f : Fin L.numComponents → κ) : Prop :=
  D.IsProjectionOf L ∧ ∃ v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ,
    L.IsCrossingList v ∧ D.FollowsOrder v ∧
    (∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
      (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))) ∧
    (∀ x, D.colour x = f (v (x.1, isUpper x)).1) ∧
    D.circleColours = (Link.unvisited v).val.map f

variable [D.Colouring κ] [D'.Colouring κ] {f : Fin L.numComponents → κ}
  {f' : Fin L'.numComponents → κ}

/-- The colours read on any list of the crossings. -/
theorem IsColouredProjection.exists_equiv (hD : D.IsColouredProjection L f) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) :
    ∃ e : Fin D.numCrossings ≃ C, D.FollowsOrder (P ∘ Prod.map e id) ∧
      (∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (P (e c, true)).1) (P (e c, true)).2)
        (deriv (L.shadow (P (e c, false)).1) (P (e c, false)).2))) ∧
      (∀ x, D.colour x = f (P (e x.1, isUpper x)).1) ∧
      D.circleColours = (Link.unvisited P).val.map f := by
  obtain ⟨-, v, hlist, hv, hsign, hcol, hcirc⟩ := hD
  have hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i} := by
    rw [← D.card_circleColours, hcirc, Multiset.card_map, ← Finset.card_def, Link.card_unvisited]
  obtain ⟨e, he, -, hs, hsame⟩ := exists_equiv_of_visits hv hlist hfree hsign hP
  refine ⟨e, he, hs, fun x => ?_, ?_⟩
  · rw [hcol, (hsame (x.1, isUpper x)).1]
    rfl
  · rw [hcirc, ← Link.map_unvisited (v := v) (v' := P) (Equiv.refl _) (Prod.map e id)
      (e.surjective.prodMap Function.surjective_id) fun x => (hsame x).1.symm]
    simp

/-- Codes of projections whose crossings come in the same order, with the same signs and colours,
have the same values. -/
theorem HasValue.of_keepsOrder {C : Type*} {P : C × Bool → Fin L.numComponents × ℝ}
    {P' : C × Bool → Fin L'.numComponents × ℝ} {e : Fin D.numCrossings ≃ C}
    {e' : Fin D'.numCrossings ≃ C} (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (he : D.FollowsOrder (P ∘ Prod.map e id)) (he' : D'.FollowsOrder (P' ∘ Prod.map e' id))
    (hk : KeepsOrder (P ∘ Prod.map e id) (P' ∘ Prod.map e' id) (Prod.map (e.trans e'.symm) id))
    (hpos : ∀ c, D'.isPositive (e.trans e'.symm c) = D.isPositive c)
    (hcol : ∀ x, D.colour x = f (P (e x.1, isUpper x)).1)
    (hcol' : ∀ x, D'.colour x = f' (P' (e' x.1, isUpper x)).1)
    (hcirc : D.circleColours = (Link.unvisited P).val.map f)
    (hcirc' : D'.circleColours = (Link.unvisited P').val.map f')
    (σ : Fin L.numComponents ≃ Fin L'.numComponents) (hf : ∀ i, f' (σ i) = f i)
    (hσ : ∀ x, (P' x).1 = σ (P x).1) {w : CodeValue.Word κ} (hw : D'.HasValue w) :
    D.HasValue w := by
  obtain ⟨-, hedge⟩ := edge_of_keepsOrder he he' hpos hk
    (by rw [hD.numComponents_eq, hD'.numComponents_eq, Fin.equiv_iff_eq.1 ⟨σ⟩])
  refine hw.of_colouredIso (e.trans e'.symm) hpos hedge (fun x => ?_) ?_
  · rw [hcol', hcol, hσ, hf]
    simp [isUpper]
  · rw [hcirc', hcirc, ← Link.map_unvisited σ id Function.surjective_id hσ, Finset.map_val,
      Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (hf i).symm

/-- A projection is coloured by any colours of the components, read on any list of its visits. -/
theorem IsProjectionOf.exists_colouring_of_crossingList {D : LinkDiagram} (hD : D.IsProjectionOf L)
    (f : Fin L.numComponents → κ) {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hlist : L.IsCrossingList v) (hv : D.FollowsOrder v)
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i})
    (hsign : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
      (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))) :
    ∃ _ : D.Colouring κ, D.IsColouredProjection L f ∧
      (∀ x, D.colour x = f (v (x.1, isUpper x)).1) ∧
      D.circleColours = (Link.unvisited v).val.map f := by
  let col : Fin D.numCrossings × Fin 4 → κ := fun x => f (v (x.1, isUpper x)).1
  have hout : ∀ z : Fin D.numCrossings × Bool,
      col (D.edge (z.1, D.outSlot z.1 z.2)) = col (z.1, D.outSlot z.1 z.2) := fun z => by
    obtain ⟨y, hy, hyz, -⟩ := hv.2 z
    simp only [col, hy, isUpper_inSlot, isUpper_outSlot, hyz]
  have hedge : ∀ x, col (D.edge x) = col x := fun x => by
    obtain ⟨z, rfl | rfl⟩ := exists_outgoing x
    · exact hout z
    · rw [D.edge_edge]; exact (hout z).symm
  have hcard : D.numFreeCircles = (Link.unvisited v).card := by rw [hfree, Link.card_unvisited]
  let g := (finCongr hcard).trans (Link.unvisited v).equivFin.symm
  let inst : D.Colouring κ := ⟨col, hedge, fun x => by simp only [col, isUpper_opposite]; rfl,
    fun k => f (g k).1⟩
  suffices hcirc : D.circleColours = (Link.unvisited v).val.map f from
    ⟨inst, ⟨hD, v, hlist, hv, hsign, fun _ => rfl, hcirc⟩, fun _ => rfl, hcirc⟩
  have : (Finset.univ : Finset (Fin D.numFreeCircles)).map
      (g.toEmbedding.trans (Function.Embedding.subtype _)) = Link.unvisited v := by
    ext i
    refine ⟨fun h => ?_, fun h => Finset.mem_map.2 ⟨g.symm ⟨i, h⟩, Finset.mem_univ _, by simp⟩⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 h
    exact (g k).2
  conv_rhs => rw [← this, Finset.map_val, Multiset.map_map]
  rfl

/-- Every projection is coloured by any colours of the components. -/
theorem IsProjectionOf.exists_colouring {D : LinkDiagram} (hD : D.IsProjectionOf L)
    (f : Fin L.numComponents → κ) : ∃ _ : D.Colouring κ, D.IsColouredProjection L f := by
  obtain ⟨v, hlist, hv, hfree, hsign⟩ := hD.exists_crossingList
  obtain ⟨inst, h, -⟩ := hD.exists_colouring_of_crossingList f hlist hv hfree hsign
  exact ⟨inst, h⟩

/-- Codes of a link and of a reparametrised copy with the same colours have the same values. -/
theorem IsColouredProjection.hasValue_of_reparam {M : Link}
    {e : Fin L.numComponents ≃ Fin M.numComponents} {h : Fin L.numComponents → CircleReparam}
    (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t) {g : Fin M.numComponents → κ}
    (hg : ∀ i, g (e i) = f i) (hD : D.IsColouredProjection L f)
    (hD' : D'.IsColouredProjection M g) {w : CodeValue.Word κ} (hw : D'.HasValue w) :
    D.HasValue w := by
  obtain ⟨C, _, P, hP⟩ := hD.1.1.exists_finite_crossingList
  obtain ⟨u, hu, hus, huc, huf⟩ := hD.exists_equiv hP
  obtain ⟨u', hu', hus', huc', huf'⟩ := hD'.exists_equiv (hP.moveParam H)
  refine HasValue.of_keepsOrder hD.1 hD'.1 hu hu' ⟨fun x y => ?_, fun x y z hy hz hlt => ?_⟩
    (fun c => ?_) huc huc' huf huf' e hg (fun x => rfl) hw
  · simp [Prod.map, Link.moveParam, e.apply_eq_iff_eq]
  · simp only [Function.comp_apply, Prod.map, id_eq] at hy hz hlt
    simp only [Function.comp_apply, Prod.map, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply,
      Link.moveParam, hy, hz]
    exact circleGap_lt_of_strictMono (h _).strictMono (h _).map_add_int hlt
  · rw [Bool.eq_iff_iff, hus', hus]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Link.deriv_shadow_moveParam H,
      Link.planeCross_smul]
    exact (mul_pos_iff_of_pos_left (mul_pos ((h _).deriv_pos _) ((h _).deriv_pos _))).symm

/-- A projection whose crossings have the colours of their components, the colours of all
components being distinct and used, has the colour of its component on every slot and circle. -/
theorem IsProjectionVia.isColouredProjection
    {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hL : L.IsGeneric)
    (h : D.IsProjectionVia L v) (hf : Function.Injective f)
    (hcol : ∀ c, D.colour (c, 1) = f (v (c, true)).1 ∧ D.colour (c, 0) = f (v (c, false)).1)
    (hused : ∀ i, (∃ x, D.colour x = f i) ∨ f i ∈ D.circleColours) :
    D.IsColouredProjection L f := by
  have hslot : ∀ x, D.colour x = f (v (x.1, isUpper x)).1 := fun ⟨c, s⟩ => by
    fin_cases s
    · exact (hcol c).2
    · exact (hcol c).1
    · exact (D.colour_opposite c 0).trans (hcol c).2
    · exact (D.colour_opposite c 1).trans (hcol c).1
  refine ⟨⟨hL, v, h⟩, v, h.isCrossingList hL, h.followsOrder, fun c => (h.2.2.1 c).2.2, hslot,
    (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      ((Link.unvisited v).nodup.map hf)).2 fun k hk => ?_) ?_).symm⟩
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hk
    refine (hused i).resolve_left fun ⟨x, hx⟩ => ?_
    exact Link.mem_unvisited.1 hi _ (hf ((hslot x).symm.trans hx))
  · rw [Multiset.card_map, D.card_circleColours, ← Finset.card_def, Link.card_unvisited,
      h.2.2.2.2]

end LinkDiagram

end Canon
