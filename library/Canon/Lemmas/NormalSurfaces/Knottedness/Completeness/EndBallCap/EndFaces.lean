/-
The faces of the chain and of the near end under an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Node
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.OpenEnds

/-!
# The chain and the near end

With the quads at the frontier of an end ball unglued the quads of the chain are one face, and so
are the lakes that the ball lies over: they are joined along their rims and across glued regions
with no quad, where nothing is marked. A band dart of an old lake is on these lakes, across an open
side of the chain, or below a lake side of the ball.

## Main results

* `IsEndBall.faceSetoid_endLakes`: the near end.
* `IsEndBall.faceSetoid_chain`: the chain.
* `IsEndBall.capBand_oldLake_cases`: the band in the old lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)
include h

/-- No lake of the component is across a quad. -/
theorem not_mem_of_exit {e : Fin C.size} (he : P.IsExit K U e) :
    C.flip (C.glue (C.flip e)) ∉ K := fun hK => by
  obtain ⟨he₀, hg, a, -, hn⟩ := he
  have a' := h.count_rot_pos hK
  set e' := C.flip (C.glue (C.flip e))
  have hfst : C.glue (C.rot e) = C.flip (C.rot (C.next e')) := by
    refine C.next.injective ?_
    have h₁ := C.next_glue_next (C.flip e) hg
    rw [C.flip_flip] at h₁
    rw [C.next_apply (C.glue (C.rot e)), h₁,
      show C.next e' = C.rot (C.flip e') from C.next_apply e', next_flip_rot_rot]
    exact (C.flip_flip _).symm
  obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec hK a'
  refine hn ?_
  rw [show P.gluePoint ⟨C.rot e, ⟨0, a⟩⟩ = P.arc ⟨C.rot e', ⟨0, a'⟩⟩ from ?_, h.arc]
  · exact h.of_isEndPoint _ ⟨e', hK, a', Or.inl rfl⟩
  refine Point.ext_val ((P.fst_gluePoint _).trans (hfst.trans h₁.symm)) ?_
  rw [P.val_gluePoint (show C.kind (C.rot e) = .glued from (kind_rot e).trans hg)]
  have hc : P.count (C.flip (C.rot (C.next e'))) = P.count (C.rot e) := by
    rw [← hfst, P.count_glue]
  simp only [Nat.sub_zero]
  omega

/-- The lowest segment on a rim is an old lake. -/
theorem seg_zero_of_mem {x : Fin C.size} (hx : x ∈ K) :
    cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U ∧
      h.opened.kind (cutEquiv P (.seg ⟨x, 0⟩)) = .lake := by
  have hk : (C.cut P).kind (cutEquiv P (.seg ⟨x, 0⟩)) = .lake :=
    (cut_kind P _).trans (h.isEndLakes.isEndLake x hx).kind_eq
  have hW := h.isUngluable_frontierRegions.not_mem (d := cutEquiv P (.seg ⟨x, 0⟩))
    (by rw [hk]; decide)
  exact ⟨hW, (kind_unglue_of_not_mem _ hW).trans hk⟩

/-- The next lowest segment along a rim. -/
theorem next_seg_zero_of_mem {x : Fin C.size} (hx : x ∈ K) :
    h.opened.next (cutEquiv P (.seg ⟨x, 0⟩)) = cutEquiv P (.seg ⟨C.next x, 0⟩) := by
  rw [h.unglue_next, P.cutNext_seg_eq_seg (y := ⟨C.next x, 0⟩) ?_ rfl rfl]
  exact (h.count_eq_zero hx).symm

variable (hG : C.IsGoodStage)
include hG

/-- **The lakes of the component are one face.** -/
theorem faceSetoid_endLakes {x y : Fin C.size} (hx : x ∈ K) (hy : y ∈ K) :
    h.opened.faceSetoid (cutEquiv P (.seg ⟨x, 0⟩)) (cutEquiv P (.seg ⟨y, 0⟩)) := by
  have hW := h.isUngluable_frontierRegions
  refine Setoid.eqvGen_le (s := h.opened.faceSetoid.comap fun z => cutEquiv P (.seg ⟨z, 0⟩))
    (fun z z' ⟨hz, hz', hzz⟩ => ?_) (h.isEndLakes.connected x hx y hy)
  obtain ⟨-, hkz⟩ := h.seg_zero_of_mem hz
  obtain ⟨-, hkz'⟩ := h.seg_zero_of_mem hz'
  refine Relation.EqvGen.rel _ _ ⟨hkz, hkz', ?_⟩
  rcases hzz with rfl | ⟨hg, rfl⟩
  · exact Or.inl (h.next_seg_zero_of_mem hz).symm
  set z' := C.flip (C.glue (C.flip z))
  have hc0 : P.count (C.flip z) = 0 := (P.count_flip z).trans (h.count_eq_zero hz)
  have hexit : ∀ e, P.IsExit K U e → C.flip z ≠ C.flip e ∧ C.glue (C.flip z) ≠ C.flip e ∧
      C.flip z ≠ C.rot e ∧ C.glue (C.flip z) ≠ C.rot e := fun e he => by
    refine ⟨fun e' => ?_, fun e' => ?_, fun e' => ?_, fun e' => ?_⟩
    · exact h.not_mem_of_exit he (C.flip.injective e' ▸ hz')
    · refine h.not_mem_of_exit he ?_
      rw [← e', C.glue_glue, C.flip_flip]
      exact hz
    · have := h.count_rot_pos he.1
      rw [← e'] at this
      omega
    · have := h.count_rot_pos he.1
      rw [← e', P.count_glue] at this
      omega
  have hnW : cutEquiv P (.seg ⟨C.flip z, 0⟩) ∉ P.frontierRegions K U := fun hm => by
    rcases mem_frontierRegions.1 hm with hq | hq
    · obtain ⟨e, he, e' | e'⟩ := exists_exit_of_seg_zero hq
      exacts [(hexit e he).1 e', (hexit e he).2.2.1 e']
    · rw [cutGlue, if_pos (show C.kind (C.flip z) = .glued from hg)] at hq
      have hq' : P.IsEndQuadDart K U (.seg ⟨C.glue (C.flip z), 0⟩) := by
        convert hq using 2
        exact Place.ext_val rfl (by simp [hc0])
      obtain ⟨e, he, e' | e'⟩ := exists_exit_of_seg_zero hq'
      exacts [(hexit e he).2.1 e', (hexit e he).2.2.2 e']
  have hflip : h.opened.flip (cutEquiv P (.seg ⟨z, 0⟩)) = cutEquiv P (.seg ⟨C.flip z, 0⟩) := by
    refine (cut_flip P _).trans (congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl ?_))
    simp [h.count_eq_zero hz]
  refine Or.inr ⟨?_, ?_⟩
  · refine Bool.eq_false_iff.2 fun hm => ?_
    rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P), cut_mark, cut_flip] at hm
    rcases hm with e | ⟨e, -⟩ | ⟨e, -⟩
    · rw [(hG.marksOnSeams z e).2] at hg
      cases hg
    · exact (h.seg_zero_of_mem hz).1 e
    · rw [← cut_flip] at e
      exact hnW (hflip ▸ e)
  · have hne : h.opened.kind (cutEquiv P (.seg ⟨z, 0⟩)) ≠ .glued := by rw [hkz]; decide
    refine (eq_or_eq_boundaryMate hne (by rw [hkz']; decide) ?_).resolve_left fun e => ?_
    · refine Setoid.trans' _ (circleSetoid_left h.opened.flip h.opened.glue _) (Setoid.trans' _
        (circleSetoid_right h.opened.flip h.opened.glue _) ?_)
      rw [hflip, glue_unglue, if_neg hnW, cut_glue, cutGlue,
        if_pos (show C.kind (C.flip z) = .glued from hg)]
      have e' : h.opened.flip (cutEquiv P (.seg ⟨C.glue (C.flip z),
          ⟨P.count (C.flip z), by rw [P.count_glue]; omega⟩⟩)) = cutEquiv P (.seg ⟨z', 0⟩) := by
        refine (cut_flip P _).trans (congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl ?_))
        simp [hc0, P.count_glue]
      exact (congrArg (circleSetoid h.opened.flip h.opened.glue _) e').mp
        (circleSetoid_left h.opened.flip h.opened.glue _)
    · have e' := congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective e))
      have := congrArg C.flip e'
      rw [C.flip_flip] at this
      exact (C.glue_ne_iff _).2 hg this

variable {out : List (Fin (C.cut P).size)} {closed : Bool}
  (hch : h.opened.IsOuterChain out closed)
  (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩))
include hch hout

omit hG in
/-- The near side of a quad is across the rim of one of the lakes. -/
theorem boundaryMate_out {e : Fin C.size} (he : P.IsExit K U e) :
    h.opened.boundaryMate (cutEquiv P (.seg ⟨C.flip e, 0⟩)) = cutEquiv P (.seg ⟨e, 0⟩) := by
  have hk := hch.kind _ ((hout _).2 ⟨e, he, rfl⟩)
  have hf : h.opened.flip (cutEquiv P (.seg ⟨C.flip e, 0⟩)) = cutEquiv P (.seg ⟨e, 0⟩) := by
    refine (cut_flip P _).trans (congrArg (cutEquiv P ∘ CutDart.seg)
      (Place.ext_val (C.flip_flip e) ?_))
    simp [P.count_flip, h.count_eq_zero he.1]
  rw [← hf]
  refine boundaryMate_eq_flip (by rw [hk]; decide) ?_
  rw [hf, (h.seg_zero_of_mem he.1).2]
  decide

omit hG in
/-- **The quads of the chain are one face.** -/
theorem faceSetoid_chain {a : Fin (C.cut P).size} (ha : a ∈ out.head?) {u : P.CutDart}
    (hu : P.IsEndQuadDart K U u) : h.opened.faceSetoid a (cutEquiv P u) := by
  have hkn : ∀ x, h.opened.kind (h.opened.next x) = h.opened.kind x := h.opened.kind_next
  have hstep : ∀ x, h.opened.kind x = .lake →
      h.opened.faceSetoid x (h.opened.next x) := fun x hx =>
    Relation.EqvGen.rel _ _ ⟨hx, by rw [hkn, hx], Or.inl rfl⟩
  have hout' : ∀ o ∈ out, h.opened.faceSetoid a o := by
    suffices key : ∀ (l : List (Fin (C.cut P).size)), (∀ p ∈ l.zip l.tail, p ∈ out.zip out.tail) →
        (∀ x ∈ l, x ∈ out) → (∀ x ∈ l.head?, h.opened.faceSetoid a x) →
        ∀ x ∈ l, h.opened.faceSetoid a x from
      key out (fun _ e => e) (fun _ e => e) fun x hx =>
        Option.mem_unique ha hx ▸ Setoid.refl' _ a
    intro l
    induction l with
    | nil => exact fun _ _ _ x hx => absurd hx List.not_mem_nil
    | cons y l ih =>
      intro hzip hsub hy x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy _ rfl
      cases l with
      | nil => exact absurd hx List.not_mem_nil
      | cons z l =>
        refine ih (fun p hp => hzip p (List.mem_cons_of_mem _ hp))
          (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun w hw => ?_) x hx
        obtain rfl : z = w := Option.some.inj hw
        obtain ⟨hm, hmate⟩ := hch.follows (y, z) (hzip _ List.mem_cons_self)
        have hky := hch.kind y (hsub y List.mem_cons_self)
        have hkz := hch.kind z (hsub z (List.mem_cons_of_mem _ List.mem_cons_self))
        have k₁ := (hkn y).trans hky
        have k₂ := (hkn _).trans k₁
        have k₃ := (hkn _).trans k₂
        have hm' : h.opened.mark (h.opened.next (h.opened.next (h.opened.next y))) = false :=
          ((mark_boundaryMate (C := h.opened) _).symm.trans (congrArg h.opened.mark hmate)).trans hm
        refine Setoid.trans' _ (hy y rfl) (Setoid.trans' _ (hstep _ hky) (Setoid.trans' _
          (hstep _ k₁) (Setoid.trans' _ (hstep _ k₂) (Setoid.trans' _ (Relation.EqvGen.rel _ _
            ⟨k₃, ?_, Or.inr ⟨hm', hmate.symm⟩⟩) (Setoid.symm' _ (hstep _ hkz))))))
        exact (hkn _).trans hkz
  obtain ⟨e, he, a', hu⟩ := hu
  have ho := (hout _).2 ⟨e, he, rfl⟩
  obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a'
  have hn : ∀ {v w}, P.cutNext v = w → h.opened.next (cutEquiv P v) = cutEquiv P w :=
    fun {v w} e' => (h.unglue_next v).trans (congrArg _ e')
  have k₀ := hch.kind _ ho
  have f₀ := hout' _ ho
  have k₁ : h.opened.kind (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = .lake := by
    exact hn q₁ ▸ (hkn _).trans k₀
  have f₁ := Setoid.trans' _ f₀ (hn q₁ ▸ hstep _ k₀)
  have k₂ : h.opened.kind (cutEquiv P (.along ⟨C.rot e, ⟨0, a'⟩⟩)) = .lake := by
    exact hn q₂ ▸ (hkn _).trans k₁
  have f₂ := Setoid.trans' _ f₁ (hn q₂ ▸ hstep _ k₁)
  rcases hu with rfl | rfl | rfl | rfl
  exacts [f₀, f₁, f₂, Setoid.trans' _ f₂ (hn q₃ ▸ hstep _ k₂)]

/-- **A dart of the band in an old lake** is on a lake of the component, across an open side, or
below a lake side of the ball. -/
theorem capBand_oldLake_cases {v : Fin (C.cut P).size} (hv : P.IsOldLakeDart v)
    (hb : P.capBand s b K U v) :
    (∃ x ∈ K, v = cutEquiv P (.seg ⟨x, 0⟩)) ∨
    (closed = false ∧
      ((∃ a ∈ out.head?, v = h.opened.boundaryMate (h.opened.next a)) ∨
        ∃ z ∈ out.getLast?,
          v = h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z))))) ∨
    ∃ p, P.IsLowerPoint s b U p ∧ C.kind p.1 = .lake ∧ v = cutEquiv P (.along p) := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective v
  rw [capBand_cutEquiv] at hb
  have hk := hv.1
  rw [cut_kind] at hk
  rcases w with x | p | p
  · change C.kind x.1 = .lake at hk
    have htail : ∀ e, P.IsTailEnd K U e → C.flip x.1 = C.rot e → x.2.1 = P.count x.1 →
        closed = false ∧ ∃ a ∈ out.head?,
          cutEquiv P (.seg x) = h.opened.boundaryMate (h.opened.next a) := fun e he ex hl => by
      obtain ⟨hcl, ha⟩ := (h.isTailEnd_iff hG hch hout e).1 he
      refine ⟨hcl, _, ha, ?_⟩
      rw [h.unglue_next, (h.cutNext_quad he.1.1 (h.count_rot_pos he.1.1)).1,
        h.boundaryMate_tailEnd he (h.count_rot_pos he.1.1)]
      refine congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val ?_ ?_)
      · show x.1 = (P.flipPoint _).1
        rw [fst_flipPoint, ← C.flip_flip x.1, ex]
      · have := h.count_rot_pos he.1.1
        rw [← ex, P.count_flip] at this
        have hc : P.count (C.rot e) = P.count x.1 := by rw [← ex, P.count_flip]
        simp only [Point.place, Fin.val_succ, val_flipPoint, hl, hc]
        omega
    rcases hb with ⟨h0, hd | hd | hd⟩ | ⟨hl, hd | hd | hd⟩
    · rcases h.exists_end_of_exitVertical hG.steady hd (Or.inl hk) with
        ⟨e, he, ex⟩ | ⟨e, he, ex⟩
      · rw [ex, kind_rot, he.1.2.1] at hk
        cases hk
      · obtain ⟨hcl, hz⟩ := (h.isHeadEnd_iff hG hch hout e).1 he
        refine Or.inr (Or.inl ⟨hcl, Or.inr ⟨_, hz, ?_⟩⟩)
        obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1.1 (h.count_rot_pos he.1.1)
        rw [h.unglue_next, q₁, h.unglue_next, q₂, h.unglue_next, q₃, h.boundaryMate_headEnd he]
        exact congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val ex h0)
    · exact Or.inl ⟨x.1, hd.1, congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl h0)⟩
    · have := hd.2.1
      rw [C.flip_flip, hk] at this
      cases this
    · rcases h.exists_end_of_exitVertical hG.steady hd (Or.inr (by rw [C.flip_flip]; exact hk))
        with ⟨e, he, ex⟩ | ⟨e, he, ex⟩
      · obtain ⟨hcl, ha⟩ := htail e he ex hl
        exact Or.inr (Or.inl ⟨hcl, Or.inl ha⟩)
      · exfalso
        have hg : C.kind (C.flip (C.rot (C.next e))) = .glued := by
          rw [← C.kind_next (C.flip (C.rot (C.next e))), ← next_apply]
          refine Eq.trans ?_ he.1.2.1
          congr 1
          simp [next_apply, C.flip_flip, C.rot_rot_rot]
        rw [← ex, C.flip_flip, hk] at hg
        cases hg
    · have := hd.2.1
      rw [C.flip_flip, hk] at this
      cases this
    · rw [C.flip_flip] at hd
      exact Or.inl ⟨x.1, hd.1, congrArg (cutEquiv P ∘ CutDart.seg)
        (Place.ext_val rfl (hl.trans (h.count_eq_zero hd.1)))⟩
  · exact Or.inr (Or.inr ⟨p, hb, hk, rfl⟩)
  · exact absurd rfl (hv.2 p)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
