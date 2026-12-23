import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Bigon
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ColouredProjection
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Kink
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Triangle
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.StepMoves

/-!
# Values along the steps of a moving link

The codes of two times joined by steps, each component keeping its colour, have values that are
plainly isotopic.
-/

noncomputable section

open Set

namespace Canon

namespace LinkDiagram

open CodeValue SlicedTangle

variable {D D' : LinkDiagram} {n : ℕ} {κ : Type} {f : Fin n → κ} [D.Colouring κ] [D'.Colouring κ]

/-- Along the edges of a code that follows the order of the visits the component is constant. -/
theorem FollowsOrder.comp_edge {D : LinkDiagram} {I : Type*}
    {v : Fin D.numCrossings × Bool → I × ℝ} (hv : D.FollowsOrder v)
    (x : Fin D.numCrossings × Fin 4) :
    (v ((D.edge x).1, isUpper (D.edge x))).1 = (v (x.1, isUpper x)).1 := by
  have key : ∀ z : Fin D.numCrossings × Bool,
      (v ((D.edge (z.1, D.outSlot z.1 z.2)).1, isUpper (D.edge (z.1, D.outSlot z.1 z.2)))).1 =
        (v (z.1, isUpper (z.1, D.outSlot z.1 z.2))).1 := fun z => by
    obtain ⟨y, hy, hyz, -⟩ := hv.2 z
    simp only [hy, isUpper_inSlot, isUpper_outSlot, hyz]
  obtain ⟨z, rfl | rfl⟩ := exists_outgoing x
  · exact key z
  · rw [D.edge_edge]; exact (key z).symm

/-- An erasure of crossings whose remaining visits keep their components keeps the colours, the
lost circles having those of the components that lose all their crossings. -/
theorem IsColouredErasure.of_comp {S : Finset (Fin D.numCrossings)}
    {ι : Fin D'.numCrossings → Fin D.numCrossings}
    {v : Fin D.numCrossings × Bool → Fin n × ℝ} {v' : Fin D'.numCrossings × Bool → Fin n × ℝ}
    (h : D.IsErasure S D'.toUnorientedDiagram ι)
    (hpos : ∀ c, D'.isPositive c = D.isPositive (ι c)) (hv : D.FollowsOrder v)
    (hcomp : ∀ x, (v' x).1 = (v (ι x.1, x.2)).1)
    (hcol : ∀ x, D.colour x = f (v (x.1, isUpper x)).1)
    (hcol' : ∀ x, D'.colour x = f (v' (x.1, isUpper x)).1)
    (hcirc : D.circleColours = (Link.unvisited v).val.map f)
    (hcirc' : D'.circleColours = (Link.unvisited v').val.map f) :
    D.IsColouredErasure S D' ι := by
  classical
  refine ⟨h, hpos, fun x => ?_, ?_⟩
  · rw [hcol', hcol, hcomp]
    rfl
  have hsub : Link.unvisited v ⊆ Link.unvisited v' := fun i hi => Link.mem_unvisited.2 fun x => by
    rw [hcomp]; exact Link.mem_unvisited.1 hi _
  -- the component is constant on the runs through erased crossings
  have hrun : ∀ a b, D.throughSetoid S a b →
      (v (a.1, isUpper a)).1 = (v (b.1, isUpper b)).1 := fun a b hab =>
    letI : D.Colouring (Fin n) := ⟨fun x => (v (x.1, isUpper x)).1, hv.comp_edge,
      fun x => by simp only [isUpper_opposite]; rfl, fun _ => (v (a.1, isUpper a)).1⟩
    D.colour_eq_of_through S hab
  let _ := Fintype.ofFinite (D.LostClass S ι)
  let g : D.LostClass S ι → Fin n := fun q => (v (q.1.out.1, isUpper q.1.out)).1
  set T := Link.unvisited v' \ Link.unvisited v
  have hcard : Fintype.card (D.LostClass S ι) = T.card := by
    have h₁ := card_lostColours (κ := κ) h
    rw [← D'.card_circleColours, ← D.card_circleColours, hcirc, hcirc', Multiset.card_map,
      Multiset.card_map, lostColours, Multiset.card_map] at h₁
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [Finset.card_val, Finset.card_univ] at h₁
    omega
  have hT : T ⊆ Finset.univ.image g := fun i hi => by
    obtain ⟨hi', hi⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨x, hx⟩ := not_forall_not.1 fun h' => hi (Link.mem_unvisited.2 h')
    let a : Fin D.numCrossings × Fin 4 := (x.1, D.inSlot x.1 x.2)
    have ha : (v (a.1, isUpper a)).1 = i := by simp only [a, isUpper_inSlot, hx]
    refine Finset.mem_image.2 ⟨⟨Quotient.mk _ a, fun y hy => ?_⟩, Finset.mem_univ _, ?_⟩
    · refine Link.mem_unvisited.1 hi' (y.1, isUpper y) ?_
      rw [hcomp]
      exact ((hrun a _ (Quotient.exact hy)).symm.trans ha :)
    · exact (hrun _ a (Quotient.exact (Quotient.out_eq _))).trans ha
  have himg : Finset.univ.image g = T := (Finset.eq_of_subset_of_card_le hT (by
    exact Finset.card_image_le.trans hcard.le)).symm
  have hinj : Set.InjOn g (Finset.univ : Finset (D.LostClass S ι)) :=
    Finset.card_image_iff.1 (by rw [himg, Finset.card_univ, hcard])
  have hlost : D.lostColours S ι = T.val.map f := by
    rw [lostColours, ← himg, Finset.image_val_of_injOn hinj, Multiset.map_map]
    refine Multiset.map_congr rfl fun q _ => ?_
    conv_lhs => rw [← Quotient.out_eq q.1]
    exact hcol q.1.out
  rw [hcirc, hcirc', hlost, ← Multiset.map_add]
  refine congrArg (Multiset.map f) ?_
  rw [← Finset.disjUnion_val _ _ Finset.disjoint_sdiff, Finset.disjUnion_eq_union,
    Finset.union_sdiff_of_subset hsub]

end LinkDiagram

namespace CurveFamily

open LinkDiagram CodeValue SlicedTangle

variable {F : CurveFamily} {τ σ : ℝ} {hτ : τ ∈ Icc (0 : ℝ) 1} {hσ : σ ∈ Icc (0 : ℝ) 1}
  {μ : Fin F.numComponents × ℝ → Unit} {κ : Type} {f : Fin F.numComponents → κ}
  {D D' : LinkDiagram} [D.Colouring κ] [D'.Colouring κ] {w w' : Word κ}

/-- Times with the same crossings have the same values. -/
theorem IsSameStep.hasValue (h : F.IsSameStep μ hτ hσ) (hD : D.IsColouredProjection (F.link hτ) f)
    (hD' : D'.IsColouredProjection (F.link hσ) f) (hw : D'.HasValue w) : D.HasValue w := by
  obtain ⟨C, P, Q, hP, hQ, hc⟩ := h
  obtain ⟨e, he, hs, hcol, hcirc⟩ := hD.exists_equiv hP
  obtain ⟨e', he', hs', hcol', hcirc'⟩ := hD'.exists_equiv hQ
  refine HasValue.of_keepsOrder hD.1 hD'.1 he he' (keepsOrder_of_floor he he'
    ((e.trans e'.symm).injective.prodMap Function.injective_id) (fun x y => ?_)
    fun x y hxy hne => ?_) (fun c => ?_) hcol hcol' hcirc hcirc' (Equiv.refl _) (fun _ => rfl)
    (fun x => hc.comp x) hw
  · exact (hc.comp_iff (e x.1, x.2) (e y.1, y.2)).trans (Iff.of_eq (congrArg₂
      (fun a b => (Q a).1 = (Q b).1) (Prod.ext (e'.apply_symm_apply _).symm rfl)
      (Prod.ext (e'.apply_symm_apply _).symm rfl)))
  · refine (hc.floor (e x.1, x.2) (e y.1, y.2) hxy fun h' =>
      hne ((e.injective.prodMap Function.injective_id) h')).trans ?_
    exact congrArg₂ (fun a b => ⌊(Q a).2 - (Q b).2⌋) (Prod.ext (e'.apply_symm_apply _).symm rfl)
      (Prod.ext (e'.apply_symm_apply _).symm rfl)
  · rw [Bool.eq_iff_iff, hs', hs]
    simpa [planeCross_link] using (hc.sign (e c)).symm

/-- A crossing that appears with visits that follow each other keeps the value. -/
theorem IsLoopStep.plainIsotopic (h : F.IsLoopStep μ () hτ hσ)
    (hD : D.IsColouredProjection (F.link hτ) f) (hD' : D'.IsColouredProjection (F.link hσ) f)
    (hw : D.HasValue w) (hw' : D'.HasValue w') : PlainIsotopic [] [] w w' := by
  obtain ⟨C, Q, P, b, hQ, hP, hc, -, hb, hgap⟩ := h
  obtain ⟨e, he, hs, hcol, hcirc⟩ := hD.exists_equiv hQ
  obtain ⟨e', he', hs', hcol', hcirc'⟩ := hD'.exists_equiv hP
  have hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (some (e' c))) := fun c => by
    rw [Bool.eq_iff_iff, hs', hs]
    simpa [planeCross_link] using hc.sign (e' c)
  obtain ⟨s, hk, he₀⟩ := exists_isKink_of_adjacent he he' hc.comp_iff hc.floor hpos
    (by rw [hD.1.numComponents_eq, hD'.1.numComponents_eq]; rfl) hb hgap
  refine hw.kink hD.1.isPlanar hD'.1.isPlanar hk (IsColouredErasure.of_comp he₀ hpos he
    (v' := P ∘ Prod.map e' id) (fun x => ?_) hcol hcol' ?_ ?_) hw'
  · exact (hc.comp (e' x.1, x.2)).symm.trans
      (congrArg (fun z => (Q z).1) (Prod.ext (e.apply_symm_apply _).symm rfl))
  · rw [hcirc]
    exact congrArg (fun s => s.val.map f) (Link.unvisited_map e Q).symm
  · rw [hcirc']
    exact congrArg (fun s => s.val.map f) (Link.unvisited_map e' P).symm

/-- A bigon that appears keeps the value. -/
theorem IsBigonStep.plainIsotopic (h : F.IsBigonStep μ () hτ hσ)
    (hD : D.IsColouredProjection (F.link hτ) f) (hD' : D'.IsColouredProjection (F.link hσ) f)
    (hw : D.HasValue w) (hw' : D'.HasValue w') : PlainIsotopic [] [] w w' := by
  obtain ⟨C, Q, P, β, k, hQ, hP, hc, hopp, -, ⟨hA, hAgap⟩, hB, hBgap⟩ := h
  obtain ⟨e, he, hs, hcol, hcirc⟩ := hD.exists_equiv hQ
  obtain ⟨e', he', hs', hcol', hcirc'⟩ := hD'.exists_equiv hP
  have hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (.inl (e' c))) := fun c => by
    rw [Bool.eq_iff_iff, hs', hs]
    simpa [planeCross_link] using hc.sign (e' c)
  obtain ⟨s, t, hst, he₀⟩ := exists_isBigon_of_adjacent he he' hc.comp_iff hc.floor hpos
    (by rw [hD.1.numComponents_eq, hD'.1.numComponents_eq]; rfl) (fun h => hopp (by
      have h₁ := hs (e.symm (.inr false))
      have h₂ := hs (e.symm (.inr true))
      simp only [Equiv.apply_symm_apply, h, planeCross_link] at h₁ h₂
      exact h₁.symm.trans h₂)) hA hAgap hB hBgap
  refine hw.bigon hD.1.isPlanar hD'.1.isPlanar hst (IsColouredErasure.of_comp he₀ hpos he
    (v' := P ∘ Prod.map e' id) (fun x => ?_) hcol hcol' ?_ ?_) hw'
  · exact (hc.comp (e' x.1, x.2)).symm.trans
      (congrArg (fun z => (Q z).1) (Prod.ext (e.apply_symm_apply _).symm rfl))
  · rw [hcirc]
    exact congrArg (fun s => s.val.map f) (Link.unvisited_map e Q).symm
  · rw [hcirc']
    exact congrArg (fun s => s.val.map f) (Link.unvisited_map e' P).symm

/-- A triangle slid keeps the value. -/
theorem IsTriangleStep.plainIsotopic (h : F.IsTriangleStep μ () hτ hσ)
    (hD : D.IsColouredProjection (F.link hτ) f) (hD' : D'.IsColouredProjection (F.link hσ) f)
    (hw : D.HasValue w) (hw' : D'.HasValue w') : PlainIsotopic [] [] w w' := by
  obtain ⟨C, _, P, P', c₁, c₂, c₃, hP, hP', hc, ⟨h₁₂, h₂₃, h₁₃⟩, hcomp, hnext, hM, hB, -⟩ := h
  obtain ⟨e, he, hs, hcol, hcirc⟩ := hD.exists_equiv hP
  obtain ⟨e', he', hs', hcol', hcirc'⟩ := hD'.exists_equiv hP'
  have hpe : ∀ c, D.isPositive c =
      decide (0 < F.cross τ (P (e c, true)) (P (e c, false))) := fun c => by
    rw [Bool.eq_iff_iff, hs]
    simp [planeCross_link]
  have hsign : ∀ c, D'.isPositive (e.trans e'.symm c) = D.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hs', hs]
    simpa [planeCross_link] using (hc.sign (e c)).symm
  obtain ⟨a, b, c, s, t, u, htri, -, -, -, hslide⟩ := exists_triangleSlide_of_adjacent
    (p := fun c => decide (0 < F.cross τ (P (c, true)) (P (c, false)))) he he' hpe hsign
    (Equiv.refl _) (Equiv.refl _) hcomp h₁₂ h₂₃ h₁₃ (fun x _ => (hcomp _).symm.trans (hc.comp x))
    (fun x hx hpos => (hnext x hx hpos).2) hc.floor hM hB
  refine hw.triangle hD.1.isPlanar hD'.1.isPlanar htri (e.trans e'.symm) hsign hslide
    (fun x => ?_) ?_ hw'
  · rw [hcol', hcol, hcomp]
    simp [isUpper]
  · rw [hcirc, hcirc']
    refine congrArg (fun s : Finset _ => s.val.map f) ?_
    have := Link.map_unvisited (v := P) (v' := P') (Equiv.refl _) _root_.id
      Function.surjective_id hcomp
    simp only [Equiv.refl_toEmbedding, Finset.map_refl] at this
    exact this.symm

/-- Values at two times joined by steps are plainly isotopic. -/
theorem plainIsotopic_of_eqvGen (h : Relation.EqvGen (F.Step μ ()) τ σ)
    (hD : D.IsColouredProjection (F.link hτ) f) (hD' : D'.IsColouredProjection (F.link hσ) f)
    (hw : D.HasValue w) (hw' : D'.HasValue w') : PlainIsotopic [] [] w w' := by
  induction h generalizing D D' w w' with
  | rel τ σ h =>
    obtain ⟨_, _, -, -, h | h | h | h⟩ := h
    · exact hw.unique hD.1.isPlanar (h.hasValue hD hD' hw')
    exacts [h.plainIsotopic hD hD' hw hw', h.plainIsotopic hD hD' hw hw',
      h.plainIsotopic hD hD' hw hw']
  | refl τ =>
    obtain ⟨-, v, hlist, -⟩ := id hD
    exact hw.unique hD.1.isPlanar (IsSameStep.hasValue (μ := μ) ⟨_, v, v, hlist, hlist,
      ⟨fun _ => rfl, fun _ => .rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩ hD hD' hw')
  | symm τ σ _ ih => exact (ih hD' hD hw' hw).symm
  | trans τ ρ σ h h' ih ih' =>
    rcases eq_or_ne τ ρ with rfl | hne
    · exact ih' hD hD' hw hw'
    obtain ⟨hρ, hg⟩ := ((eq_or_isGeneric_of_eqvGen h).resolve_left hne).2
    obtain ⟨E, hE⟩ := hg.exists_isProjectionOf
    obtain ⟨_, hE⟩ := hE.exists_colouring f
    obtain ⟨v, hv⟩ := exists_hasValue (κ := κ) hE.1.isPlanar
    exact (ih hD hE hw hv).trans (ih' hE hD' hv hw')

end CurveFamily

end Canon
