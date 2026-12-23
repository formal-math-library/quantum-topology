/-
Product fields on cylinders and the boundary of their ends.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Product fields split along the boundary of the ends

The boundary value of a product field on a cylinder `Y × J` splits along the boundary of each end:
the field restricts to the ends, to the side and to their unions.

## Main results

* `PLBlob.Manifold.exists_endsPart`: the two ends as a part of the boundary of a cylinder.
* `PLBlob.SystemOfFields.exists_restricts_rest_start`,
  `PLBlob.SystemOfFields.exists_restricts_rest_ends`: product fields split.
-/

open Set PLTopology

namespace PLBlob

/-- **Both ends of a cylinder** form a part of its boundary, and the rest is the side. -/
theorem Manifold.exists_endsPart {k : ℕ} {Y Z : Manifold k} {i j : Y → Z} (J : OneBall)
    (h : Manifold.IsSum i j) : ∃ p : BoundaryPart (Y.cylinder J) Z,
      (Y.cylinder J).incl ∘ p.incl ∘ i = Y.cylinderStart J ∧
        (Y.cylinder J).incl ∘ p.incl ∘ j = Y.cylinderEnd J ∧
          range ((Y.cylinder J).incl ∘ p.restIncl) = range (Y.cylinderSide J) := by
  have hC := SystemOfFields.isBoundaryCover_cylinder Y J
  obtain ⟨a, ha, haY⟩ := SystemOfFields.exists_incl_comp_eq hC.isPL_left fun y =>
    (hC.mem_iff _).2 (.inl ⟨y, rfl⟩)
  obtain ⟨b, hb, hbY⟩ := SystemOfFields.exists_incl_comp_eq hC.isPL_right fun y =>
    (hC.mem_iff _).2 (.inr (.inl ⟨y, rfl⟩))
  obtain ⟨u, hu, hui, huj⟩ := IsSum.exists_desc h ha hb
  have hai := (haY ▸ hC.injective_left : Function.Injective ((Y.cylinder J).incl ∘ a)).of_comp
  have hbi := (hbY ▸ hC.injective_right : Function.Injective ((Y.cylinder J).incl ∘ b)).of_comp
  have hab (x y) : a x ≠ b y := fun hxy => hC.left_ne_right x y
    ((congrFun haY x).symm.trans ((congrArg _ hxy).trans (congrFun hbY y)))
  have hinj : Function.Injective u := fun x y hxy => by
    rcases IsSum.exists_left_or_right h x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right h y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> simp only [hui, huj] at hxy
    exacts [congrArg i (hai hxy), (hab _ _ hxy).elim, (hab _ _ hxy.symm).elim, congrArg j (hbi hxy)]
  have hmem {q : (Y.cylinder J).boundary} (hq : q ∈ range u) :
      ((Y.cylinderHeight J ((Y.cylinder J).incl q)).1 = J.1.fst ∨
        (Y.cylinderHeight J ((Y.cylinder J).incl q)).1 = J.1.snd) := by
    obtain ⟨z, rfl⟩ := hq
    rcases IsSum.exists_left_or_right h z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact .inl (by rw [hui, ← Function.comp_apply (f := (Y.cylinder J).incl), haY]; rfl)
    · exact .inr (by rw [huj, ← Function.comp_apply (f := (Y.cylinder J).incl), hbY]; rfl)
  have hside {q : (Y.cylinder J).boundary} (hq : q ∉ range u) :
      (Y.cylinder J).incl q ∈ range (Y.cylinderSide J) := by
    rcases (hC.mem_iff _).1 ⟨q, rfl⟩ with ⟨y, hy⟩ | ⟨y, hy⟩ | hq'
    · exact (hq ⟨i y, (hui y).trans (Manifold.incl_injective _ ((congrFun haY y).trans hy))⟩).elim
    · exact (hq ⟨j y, (huj y).trans (Manifold.incl_injective _ ((congrFun hbY y).trans hy))⟩).elim
    · exact hq'
  suffices ∃ (R : Manifold k) (r : R → (Y.cylinder J).boundary), IsPL r ∧ Function.Injective r ∧
      range r = closure (range u)ᶜ ∧ range ((Y.cylinder J).incl ∘ r) = range (Y.cylinderSide J) by
    obtain ⟨R, r, hr, hri, hru, hrs⟩ := this
    refine ⟨⟨u, hu, hinj, R, r, hr, hri, hru⟩,
      (congrArg (Manifold.incl _ ∘ ·) (funext hui)).trans haY,
      (congrArg (Manifold.incl _ ∘ ·) (funext huj)).trans hbY, ?_⟩
    rw [range_comp, BoundaryPart.range_restIncl, ← hru, ← range_comp, hrs]
  cases k with
  | zero =>
    have hE : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => q.2.2.elim fun _ h => h.1⟩
    have hu' : range u = univ := eq_univ_of_forall fun q => by_contra fun hq =>
      (hside hq).elim fun x _ => hE.false x
    have hR : IsEmpty (⟨0, ∅, isCompact_empty, fun _ h => h.elim⟩ : Manifold 0) := ⟨fun x => x.2⟩
    refine ⟨⟨0, ∅, isCompact_empty, fun _ h => h.elim⟩, isEmptyElim, ?_, isEmptyElim, ?_, ?_⟩
    · exact isPL_of_affine (continuous_of_const isEmptyElim) 0 isEmptyElim
    · rw [hu', compl_univ, closure_empty, range_eq_empty]
    · rw [range_eq_empty, range_eq_empty]
  | succ k =>
    obtain ⟨s, hs, hsY⟩ := SystemOfFields.exists_incl_comp_eq hC.isPL_side fun y =>
      (hC.mem_iff _).2 (.inr (.inr ⟨y, rfl⟩))
    refine ⟨Y.bdry.cylinder J, s, hs,
      (hsY ▸ hC.injective_side : Function.Injective ((Y.cylinder J).incl ∘ s)).of_comp,
      Subset.antisymm ?_ (closure_minimal (fun q hq => ?_)
        (isCompact_range hs.continuous).isClosed), congrArg range hsY⟩
    · rintro _ ⟨q, rfl⟩
      have : PreconnectedSpace J.carrier := Subtype.preconnectedSpace isPreconnected_Icc
      let e₀ : J.carrier := ⟨J.1.fst, left_mem_Icc.2 J.2.le⟩
      let e₁ : J.carrier := ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩
      have : Nontrivial J.carrier := ⟨e₀, e₁, fun h => J.2.ne (congrArg Subtype.val h)⟩
      have hc : Continuous fun t : J.carrier => s (Manifold.slice _ t (Y.bdry.cylinderProj J q)) :=
        hs.continuous.comp (continuous_induced_rng.2 (continuous_pi <|
          Fin.cases continuous_subtype_val fun _ => continuous_const))
      have h1 := map_mem_closure hc ((dense_compl_singleton e₀).inter_of_isOpen_left
        (dense_compl_singleton e₁) isOpen_compl_singleton (Y.bdry.cylinderHeight J q))
          (t := (range u)ᶜ) fun t ht hu => by
            have hst := congrArg (fun q => (Y.cylinderHeight J q).1)
              (congrFun hsY (Manifold.slice _ t (Y.bdry.cylinderProj J q)))
            exact (hmem hu).elim (fun h => ht.1 (Subtype.ext (hst.symm.trans h)))
              fun h => ht.2 (Subtype.ext (hst.symm.trans h))
      exact (Manifold.cylinder_ext rfl rfl : Manifold.slice _ (Y.bdry.cylinderHeight J q)
        (Y.bdry.cylinderProj J q) = q) ▸ h1
    · obtain ⟨x, hx⟩ := hside hq
      exact ⟨x, Manifold.incl_injective _ ((congrFun hsY x).trans hx)⟩

namespace SystemOfFields

variable {n k l : ℕ} {S : SystemOfFields n} {J : OneBall}

/-- A field restricts to the boundary. -/
theorem exists_restricts_bdryIncl {Y : Manifold k} (y : S.Field Y) :
    ∃ d, S.Restricts Y.bdryIncl y d := by
  cases k with
  | zero =>
    have : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    have h : Manifold.IsSum (Y.bdryIncl : Y.bdry → Y) id := ⟨Y.isPL_bdryIncl, isPL_id,
      Y.bdryIncl_injective, Function.injective_id, by
        rw [range_id, range_eq_empty]
        exact isCompl_bot_top⟩
    exact S.exists_restricts_summand h y
  | succ k =>
    let e : Y.bdry.Homeo Y.boundary := .ofEq (Set.ext fun _ => Y.mem_bdry_carrier)
    exact ⟨_, (S.restricts_comp (S.restricts_bd y) (S.restricts_map_symm e.symm _) :
      S.Restricts (Y.incl ∘ e) y _)⟩

/-- Embeddings with the same image have the same restrictions. -/
theorem exists_restricts_of_range_eq {R R' : Manifold k} {V : Manifold l} {f : R → V} {f' : R' → V}
    (hf : IsPL f) (hf' : IsPL f') (hi : Function.Injective f) (hi' : Function.Injective f')
    (h : range f = range f') {v : S.Field V} {x} (hx : S.Restricts f' v x) :
    ∃ r, S.Restricts f v r := by
  obtain ⟨e, he, hef⟩ := exists_lift hf' hi' hf fun x => h.subset ⟨x, rfl⟩
  have hfe : f' ∘ e = f := funext hef
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective he ⟨(hfe ▸ hi : Function.Injective (f' ∘ e)).of_comp,
    fun y => let ⟨x, hx⟩ := h.superset ⟨y, rfl⟩; ⟨x, hi' ((hef x).trans hx)⟩⟩
  obtain ⟨r, hr⟩ := S.exists_restricts_homeo e x
  exact ⟨r, hfe ▸ S.restricts_comp hx hr⟩

/-- The restrictions of a field to two pieces that cover the manifold agree on the seam. -/
theorem exists_restricts_common_seam {R A B : Manifold (k + 1)} {N : Manifold k} {a : A → R}
    {b : B → R} {c : N → A.boundary} {c' : N → B.boundary} (h : IsCover a b c c') {r : S.Field R}
    {x x'} (hx : S.Restricts a r x) (hx' : S.Restricts b r x') :
    ∃ y, S.Restricts (A.incl ∘ c) x y ∧ S.Restricts (B.incl ∘ c') x' y := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum A B
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hij x x'
  have hi : (gluingOfCover hij h).proj ∘ i = a := funext (gluingOfCover_proj_left hij h)
  have hj : (gluingOfCover hij h).proj ∘ j = b := funext (gluingOfCover_proj_right hij h)
  obtain ⟨y, hy⟩ := S.exists_restricts_seam (gluingOfCover hij h) r z
    (S.restricts_sum hij hz hz' (hi.symm ▸ hx) (hj.symm ▸ hx'))
  have hxy : S.Restricts (A.incl ∘ c) x y :=
    S.restricts_of_comp (A.isPL_incl.comp h.isPL_seam_left) hz hy
  exact ⟨y, hxy, S.restricts_of_comp (B.isPL_incl.comp h.isPL_seam_right) hx'
    ((funext h.apply_eq : a ∘ A.incl ∘ c = b ∘ B.incl ∘ c') ▸ S.restricts_comp hx hxy)⟩

/-- The product field of `y` restricts to the side of the cylinder. -/
theorem exists_restricts_cylinderSide {Y : Manifold (k + 1)} {y : S.Field Y}
    {z : S.Field (Y.cylinder J)} (h : S.Restricts (Y.cylinderProj J) y z) :
    ∃ d x, S.Restricts Y.bdryIncl y d ∧ S.Restricts (Y.cylinderSide J) z x := by
  have hk : k < n := by
    by_contra h
    exact (S.isEmpty_field Y (by omega)).false y
  let e : Y.bdry.Homeo Y.boundary := .ofEq (Set.ext fun _ => Y.mem_bdry_carrier)
  have hd : S.Restricts (Y.incl ∘ e) y (S.map e.symm (S.bd y)) :=
    S.restricts_comp (S.restricts_bd y) (S.restricts_map_symm e.symm _)
  obtain ⟨x, hx⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj J))
    (S.map e.symm (S.bd y))
  have hdx := S.restricts_comp hd hx
  exact ⟨_, x, hd, S.restricts_of_comp (isBoundaryCover_cylinder Y J).isPL_side h hdx⟩

/-- The product field on a cylinder restricts to its end. -/
theorem restricts_cylinderEnd {Y : Manifold k} {y : S.Field Y} {z : S.Field (Y.cylinder J)}
    (h : S.Restricts (Y.cylinderProj J) y z) {s : Y → Y.cylinder J} (hs : IsEnd s) :
    S.Restricts s z y :=
  S.restricts_of_comp hs.isPL h ((funext hs.proj : Y.cylinderProj J ∘ s = id) ▸ S.restricts_id y)

/-- The product field on a cylinder **splits along the boundary of its ends**. -/
theorem exists_restricts_rest_ends {Y Z : Manifold k} {p : BoundaryPart (Y.cylinder J) Z}
    (hp : range ((Y.cylinder J).incl ∘ p.restIncl) = range (Y.cylinderSide J)) {y : S.Field Y}
    {z : S.Field (Y.cylinder J)} (h : S.Restricts (Y.cylinderProj J) y z) :
    ∃ r, S.Restricts ((Y.cylinder J).incl ∘ p.restIncl) z r := by
  have hr := (Manifold.isPL_incl (Y.cylinder J)).comp p.isPL_restIncl
  cases k with
  | zero =>
    have hE : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => q.2.2.elim fun _ h => h.1⟩
    have : IsEmpty p.rest := ⟨fun x => (hp.subset ⟨x, rfl⟩).elim fun q _ => hE.false q⟩
    have hk : 0 ≤ n := Nat.zero_le _
    obtain ⟨r⟩ := S.nonempty_field p.rest hk this
    exact ⟨r, S.restricts_comp (S.restricts_bd z) (restricts_of_isEmpty _ _ r)⟩
  | succ k =>
    have hC := isBoundaryCover_cylinder Y J
    obtain ⟨-, x, -, hx⟩ := exists_restricts_cylinderSide h
    exact exists_restricts_of_range_eq hr hC.isPL_side
      ((Manifold.incl_injective _).comp p.restIncl_injective) hC.injective_side hp hx

/-- The product field on a cylinder **splits along the boundary of its first end**. -/
theorem exists_restricts_rest_start {Y : Manifold k} {p : BoundaryPart (Y.cylinder J) Y}
    (hp : (Y.cylinder J).incl ∘ p.incl = Y.cylinderStart J) {y : S.Field Y}
    {z : S.Field (Y.cylinder J)} (h : S.Restricts (Y.cylinderProj J) y z) :
    ∃ r, S.Restricts ((Y.cylinder J).incl ∘ p.restIncl) z r := by
  have hC := isBoundaryCover_cylinder Y J
  have hf := (Manifold.isPL_incl (Y.cylinder J)).comp p.isPL_restIncl
  have hfi := (Manifold.incl_injective (Y.cylinder J)).comp p.restIncl_injective
  obtain ⟨Z, i, j, hij⟩ := exists_isSum Y Y
  obtain ⟨q, hqi, hqj, hq⟩ := Manifold.exists_endsPart J hij
  have hpq : range p.incl ⊆ range q.incl := by
    rintro _ ⟨y, rfl⟩
    exact ⟨i y, Manifold.incl_injective _ ((congrFun hqi y).trans (congrFun hp y).symm)⟩
  have hr : range ((Y.cylinder J).incl ∘ p.restIncl) =
      range (Y.cylinderEnd J) ∪ range (Y.cylinderSide J) := by
    rw [range_comp, p.range_restIncl]
    refine Subset.antisymm (image_subset_iff.2 (closure_minimal (fun b hb => ?_) ?_))
      (union_subset ?_ ?_)
    · refine ((hC.mem_iff _).1 ⟨b, rfl⟩).resolve_left ?_
      rintro ⟨y, hy⟩
      exact hb ⟨y, Manifold.incl_injective _ ((congrFun hp y).trans hy)⟩
    · exact ((isCompact_range hC.isPL_right.continuous).isClosed.union
        (isCompact_range hC.isPL_side.continuous).isClosed).preimage
          (Manifold.isPL_incl _).continuous
    · rintro _ ⟨y, rfl⟩
      refine ⟨q.incl (j y), subset_closure ?_, congrFun hqj y⟩
      rintro ⟨x, hx⟩
      exact hC.left_ne_right x y ((congrFun hp x).symm.trans
        ((congrArg (Manifold.incl _) hx).trans (congrFun hqj y)))
    · rw [← hq, range_comp, q.range_restIncl]
      exact image_mono (closure_mono (compl_subset_compl.2 hpq))
  cases k with
  | zero =>
    have hE : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => q.2.2.elim fun _ h => h.1⟩
    rw [range_eq_empty (Y.cylinderSide J), union_empty] at hr
    exact exists_restricts_of_range_eq hf hC.isPL_right hfi hC.injective_right hr
      (restricts_cylinderEnd h (.inr rfl))
  | succ k =>
    obtain ⟨d, x, hd, hx⟩ := exists_restricts_cylinderSide h
    obtain ⟨τ, hτ, hfτ⟩ := exists_lift hf hfi hC.isPL_right fun y => hr.superset (.inl ⟨y, rfl⟩)
    obtain ⟨σ, hσ, hfσ⟩ := exists_lift hf hfi hC.isPL_side fun y => hr.superset (.inr ⟨y, rfl⟩)
    have hfτ' : ((Y.cylinder J).incl ∘ p.restIncl) ∘ τ = Y.cylinderEnd J := funext hfτ
    have hfσ' : ((Y.cylinder J).incl ∘ p.restIncl) ∘ σ = Y.cylinderSide J := funext hfσ
    have hτσ (u v) : τ u = σ v ↔ Y.cylinderEnd J u = Y.cylinderSide J v :=
      hfi.eq_iff.symm.trans (hfτ u ▸ hfσ v ▸ Iff.rfl)
    have hcov (u) : u ∈ range τ ∨ u ∈ range σ := (hr.subset ⟨u, rfl⟩).imp
      (fun ⟨v, hv⟩ => ⟨v, hfi ((hfτ v).trans hv)⟩) fun ⟨v, hv⟩ => ⟨v, hfi ((hfσ v).trans hv)⟩
    obtain ⟨e, e', he, he', hc⟩ := exists_isCover hτ hσ (hfτ' ▸ hC.injective_right).of_comp
      (hfσ' ▸ hC.injective_side).of_comp hcov Y.isPL_bdryIncl (Y.bdry.isPL_cylinderEnd J)
      Y.bdryIncl_injective (Y.bdry.cylinderEnd_injective J) Y.bdryIncl_mem_rim hC.isEnd_snd.mem
      fun u v => (hτσ u v).trans (hC.right_eq_side_iff u v)
    have hy := restricts_cylinderEnd h (.inr rfl)
    have hyd : S.Restricts (Y.incl ∘ e) y d := he ▸ hd
    have hzd := S.restricts_comp hy hd
    have hxd : S.Restricts (Manifold.incl _ ∘ e') x d :=
      he' ▸ S.restricts_of_comp (Y.bdry.isPL_cylinderEnd J) hx hzd
    obtain ⟨r, hτr, hσr⟩ := exists_restricts_of_isCover hc hyd hxd
    exact ⟨r, restricts_of_isCover hc hτr hσr (hfτ' ▸ hy) (hfσ' ▸ hx)⟩

end SystemOfFields

end PLBlob
