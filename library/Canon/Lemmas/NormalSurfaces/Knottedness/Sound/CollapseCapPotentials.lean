/-
Potentials on faces over plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCapFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.FacePotentials

/-!
# Potentials over plates

With plates in place of parts that are caps, the faces off a chain outside the parts have potentials
just when they have them with the parts: the values at the corners go over by the potentials in the
parts one way, and the other way nothing is crossed inside the parts.

## Main definitions

* `PatternedComplex.CollapseSetting.pullFace`: a face cochain with plates as one with the parts.

## Main results

* `PatternedComplex.CollapseSetting.hasFacePotentials_of_old`, `hasFacePotentials_old`: the two
  directions.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}
  {H : Type*} [Group H] (c : (C.plated D).FaceCochain H)

/-- A corner where values with plates are taken. -/
def IsStop (d : Fin C.size) : Prop :=
  S.IsVisible d ∨ C.mark d = true

open scoped Classical in
/-- The value at a corner: that of the first stop after it round its vertex. -/
noncomputable def pullFaceCorner (d : Fin C.size) : H :=
  if h : ∃ n : ℕ, S.IsStop ((C.turn ^ n) d) then c.corner (S.image ((C.turn ^ Nat.find h) d))
  else 1

/-- The value is kept by a turn from a corner that is no stop. -/
theorem pullFaceCorner_turn {d : Fin C.size} (h : ¬ S.IsStop d) :
    S.pullFaceCorner c (C.turn d) = S.pullFaceCorner c d := by
  classical
  have hs : ∀ n : ℕ, (C.turn ^ (n + 1)) d = (C.turn ^ n) (C.turn d) := fun n => by
    rw [pow_succ, Perm.mul_apply]
  by_cases hex : ∃ n : ℕ, S.IsStop ((C.turn ^ n) d)
  · have hex' : ∃ n : ℕ, S.IsStop ((C.turn ^ (n + 1)) d) := by
      obtain ⟨_ | n, hn⟩ := hex
      exacts [absurd hn h, ⟨n, hn⟩]
    have hex'' : ∃ n : ℕ, S.IsStop ((C.turn ^ n) (C.turn d)) := by simpa [hs] using hex'
    rw [pullFaceCorner, dif_pos hex'', pullFaceCorner, dif_pos hex,
      Nat.find_comp_succ hex hex' h, hs]
    congr 4
  · rw [pullFaceCorner, pullFaceCorner, dif_neg hex, dif_neg]
    rintro ⟨n, hn⟩
    exact hex ⟨n + 1, by rwa [hs]⟩

/-- An inner edge without mark is no stop. -/
theorem not_isStop {d : Fin C.size} (hi : S.IsInner d) (hu : C.mark d = false) :
    ¬ S.IsStop d :=
  fun h => h.elim (S.not_isVisible_of_isInner hi) (by simp [hu])

/-- The value over a corner of the boundary with plates is the one there. -/
theorem pullFaceCorner_liftDart {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) : S.pullFaceCorner c (S.liftDart e) = c.corner e := by
  classical
  obtain ⟨hst, hi⟩ : S.IsStop (S.liftDart e) ∧ S.image (S.liftDart e) = e := by
    rcases S.liftDart_cases he with ⟨hv, ho⟩ | ⟨k, A, B, hl, el, e'⟩
    · exact ⟨.inl hv, by rw [image, if_pos hv, ho]⟩
    · obtain ⟨-, ⟨hs, hA⟩, hs', hB⟩ := (S.shape k).seg_spec _ _ hl
      exact ⟨e' ▸ .inr (S.seg_inner hl).2, by rw [e', S.image_of_isInner hs hs', hA, hB, el]⟩
  have hex : ∃ n : ℕ, S.IsStop ((C.turn ^ n) (S.liftDart e)) := ⟨0, hst⟩
  rw [pullFaceCorner, dif_pos hex, show Nat.find hex = 0 from (Nat.find_eq_zero hex).2 hst]
  simp [hi]

/-- One turn with plates keeps the value over it. -/
theorem pullFaceCorner_turn_liftDart {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    S.pullFaceCorner c (C.turn (S.liftDart e)) = c.corner ((C.plated D).turn e) := by
  obtain ⟨n, hn, e', h⟩ := S.turn_liftDart he
  rw [← S.pullFaceCorner_liftDart c ((kind_turn_ne_iff e).2 he), ← e']
  clear e'
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
    · rw [pow_succ', Perm.mul_apply,
        S.pullFaceCorner_turn c (S.not_isStop (h n hpos (Nat.lt_succ_self n)).1
          (h n hpos (Nat.lt_succ_self n)).2)]
      exact ih hpos fun i h₁ h₂ => h i h₁ (by omega)

/-- Over an edge with plates one crosses as there. -/
theorem crossing_pullFace_liftDart {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    C.crossing (S.pullFaceCorner c) (S.liftDart e) = (C.plated D).crossing c.corner e := by
  rw [crossing, crossing, S.pullFaceCorner_liftDart c he, S.pullFaceCorner_turn_liftDart c he]

/-- Edges without mark inside a part are crossed at no value. -/
theorem crossing_pullFace_of_not_visible {d : Fin C.size} (h : ¬ S.IsVisible d)
    (hu : C.mark d = false) : C.crossing (S.pullFaceCorner c) d = 1 := by
  rw [crossing, S.pullFaceCorner_turn c (fun hs => hs.elim h (by simp [hu])), mul_inv_cancel]

/-- **A face cochain with plates as one with the parts.** -/
noncomputable def pullFace : C.FaceCochain H where
  corner := S.pullFaceCorner c
  crossing_mate d hd hu := by
    have hu' : C.mark (C.boundaryMate d) = false := (C.mark_boundaryMate d).trans hu
    by_cases hv : S.IsVisible d
    · obtain ⟨hv', ho⟩ := S.boundaryMate_outside hv
      have h₁ := S.crossing_pullFace_liftDart c (S.kind_outside_ne hv)
      have h₂ := S.crossing_pullFace_liftDart c (S.kind_outside_ne hv')
      rw [S.liftDart_outside hv] at h₁
      rw [S.liftDart_outside hv'] at h₂
      rw [h₁, h₂, ← ho]
      exact c.crossing_mate _ (S.kind_outside_ne hv) ((S.mark_outside hv).trans hu)
    · have hv' : ¬ S.IsVisible (C.boundaryMate d) := fun e => hv (by
        simpa [boundaryMate_boundaryMate] using (S.boundaryMate_outside e).1)
      rw [S.crossing_pullFace_of_not_visible c hv hu,
        S.crossing_pullFace_of_not_visible c hv' hu', one_mul]

variable {out : List (Fin C.size)}

/-- The chain with plates is over the chain. -/
theorem mem_quadDarts_old (hout : ∀ o ∈ out, o ∈ D.kept) {e : Fin (C.plated D).size} :
    e ∈ (C.plated D).quadDarts (out.map S.old) ↔ ∃ d ∈ C.quadDarts out, S.old d = e := by
  simp only [mem_quadDarts, List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨o, ho, h⟩
    have h0 := hout o ho
    rw [S.next_old h0, S.next_old (D.next_mem h0), S.next_old (D.next_mem (D.next_mem h0))] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨o, ⟨o, ho, .inl rfl⟩, rfl⟩, ⟨_, ⟨o, ho, .inr (.inl rfl)⟩, rfl⟩,
      ⟨_, ⟨o, ho, .inr (.inr (.inl rfl))⟩, rfl⟩, ⟨_, ⟨o, ho, .inr (.inr (.inr rfl))⟩, rfl⟩]
  · rintro ⟨d, ⟨o, ho, h⟩, rfl⟩
    have h0 := hout o ho
    refine ⟨o, ho, ?_⟩
    rw [S.next_old h0, S.next_old (D.next_mem h0), S.next_old (D.next_mem (D.next_mem h0))]
    rcases h with rfl | rfl | rfl | rfl <;> simp

omit S in
/-- The darts of a chain of kept darts are kept. -/
theorem mem_kept_of_mem_quadDarts (hout : ∀ o ∈ out, o ∈ D.kept) {d : Fin C.size}
    (hd : d ∈ C.quadDarts out) : d ∈ D.kept := by
  obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hd
  exacts [hout _ ho, D.next_mem (hout o ho), D.next_mem (D.next_mem (hout o ho)),
    D.next_mem (D.next_mem (D.next_mem (hout o ho)))]

/-- A dart over one off the chain is off it, and conversely. -/
theorem isOffChain_liftDart_iff (hout : ∀ o ∈ out, o ∈ D.kept) {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    C.IsOffChain out (S.liftDart e) ↔ (C.plated D).IsOffChain (out.map S.old) e := by
  rw [IsOffChain, IsOffChain, S.kind_liftDart he, S.mem_quadDarts_old hout]
  refine and_congr_right fun _ => not_congr ⟨fun hq => ?_, ?_⟩
  · have hk := mem_kept_of_mem_quadDarts hout hq
    rcases S.liftDart_cases he with ⟨hv, ho⟩ | ⟨k, A, B, hl, el, e'⟩
    · exact ⟨_, hq, by rw [← S.outside_of_mem hk, ho]⟩
    · exact absurd (e' ▸ hk) (S.emb_notMem k _)
  · rintro ⟨d, hd, rfl⟩
    rwa [S.liftDart_old (mem_kept_of_mem_quadDarts hout hd)]

/-- The place of a lake off the chain is off it. -/
theorem isOffChain_place (hout : ∀ o ∈ out, o ∈ D.kept) {d : Fin C.size}
    (hd : C.IsOffChain out d) : (C.plated D).IsOffChain (out.map S.old) (S.place d) := by
  refine ⟨S.kind_place hd.1, fun hq => ?_⟩
  obtain ⟨d', hd', e⟩ := (S.mem_quadDarts_old hout).1 hq
  have hk' := mem_kept_of_mem_quadDarts hout hd'
  have hl := congrArg S.liftDart e
  rw [S.liftDart_old hk'] at hl
  by_cases hk : d ∈ D.kept
  · rw [place, S.byPart_of_mem _ _ hk, S.liftDart_old hk] at hl
    exact hd.2 (hl ▸ hd')
  · obtain ⟨k, x, rfl⟩ := S.exists_emb hk
    have hx : (S.part k).IsOffChain (S.out k) x := by
      have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
        have := (S.chain_dart k hq).1
        rw [hd.1] at this
        exact RegionKind.noConfusion this
      exact ⟨(S.kind_emb k x hq).trans hd.1, hq⟩
    obtain ⟨r, -, -, er⟩ := S.exists_liftDart_faceDart ((S.shape k).face_lt x hx)
    rw [place, byPart_emb, er] at hl
    exact S.emb_notMem k r (hl ▸ hk')

/-- A value kept along the rims off a chain is that of the region. -/
theorem eq_of_sameRegion_offChain {X : PatternedComplex} {o : List (Fin X.size)} {closed : Bool}
    (hch : X.IsOuterChain o closed) {G : Type*} {f : Fin X.size → G}
    (hf : ∀ d, X.IsOffChain o d → f (X.next d) = f d) {x y : Fin X.size}
    (hx : X.IsOffChain o x) (h : X.SameRegion x y) : f y = f x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  suffices X.IsOffChain o ((X.next ^ n) x) ∧ f ((X.next ^ n) x) = f x from this.2
  clear h
  induction n with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ⟨⟨by rw [next_apply, X.kind_next, ih.1.1],
      hch.next_mem_quadDarts_iff.not.2 ih.1.2⟩, (hf _ ih.1).trans ih.2⟩

/-- A lake of a part off its chain is off a chain of kept darts. -/
theorem isOffChain_emb (hout : ∀ o ∈ out, o ∈ D.kept) {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) : C.IsOffChain out (S.emb k x) :=
  ⟨S.kind_emb_of_isOffChain hx, fun h => S.emb_notMem k x (mem_kept_of_mem_quadDarts hout h)⟩

/-- A value kept along the rims and across inner edges without marks is that of the face of the
part. -/
theorem apply_emb_eq (hout : ∀ o ∈ out, o ∈ D.kept)
    (hcap : (S.part k).IsCap (S.out k) (S.lakes k)) {G : Type*} {f : Fin C.size → G}
    (hnext : ∀ d, C.IsOffChain out d → f (C.next d) = f d)
    (hmate : ∀ d, S.IsInner d → C.mark d = false → f (C.boundaryMate d) = f d)
    {x y : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hy : (S.part k).IsOffChain (S.out k) y) (h : S.face k x = S.face k y) :
    f (S.emb k x) = f (S.emb k y) := by
  suffices ∀ x y, (S.part k).faceSetoid x y →
      ((S.part k).IsOffChain (S.out k) x ↔ (S.part k).IsOffChain (S.out k) y) ∧
        ((S.part k).IsOffChain (S.out k) x → f (S.emb k x) = f (S.emb k y)) from
    (this x y (S.faceSetoid_part_of_face_eq hcap hx hy h)).2 hx
  clear hx hy h x y
  intro x y h
  induction h with
  | rel a b hab =>
    refine ⟨and_congr (iff_of_true hab.1 hab.2.1) (not_congr
      (hcap.chain.mem_quadDarts_iff_of_faceSetoid (Relation.EqvGen.rel _ _ hab))), fun ha => ?_⟩
    rcases hab.2.2 with rfl | ⟨hu, rfl⟩
    · rw [S.emb_next, hnext _ (S.isOffChain_emb hout ha)]
    · obtain ⟨hb, -⟩ := (S.shape k).face_mate a ha hu
      rw [← S.boundaryMate_emb ha.2 (by rw [ha.1]; exact nofun) hb.2,
        hmate _ ⟨k, a, ha, hb, rfl⟩ ((S.mark_emb k a ha hb).symm.trans hu)]
  | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha => (ih.2 ha).trans (ih'.2 (ih.1.1 ha))⟩

/-- **Potentials with the parts give potentials with plates.** -/
theorem hasFacePotentials_old (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k))
    (hout : ∀ o ∈ out, o ∈ D.kept) (h : C.HasFacePotentials out) :
    (C.plated D).HasFacePotentials (out.map S.old) := by
  obtain ⟨pot, hnext, hcross⟩ := h
  let c := (C.plated D).faceCochain
  let f : Fin C.size → (C.plated D).FacePi := fun d => (S.pullFace c).hom (pot d)
  have hf : ∀ d, C.IsOffChain out d → f (C.next d) = f d := fun d hd =>
    congrArg (S.pullFace c).hom (hnext d hd)
  have hkey : ∀ d, C.IsOffChain out d → C.mark d = false →
      f d * C.crossing (S.pullFaceCorner c) d * (f (C.boundaryMate d))⁻¹ = 1 := fun d hd hu => by
    have := congrArg (S.pullFace c).hom (hcross d hd hu)
    simp only [map_mul, map_inv, map_one, map_crossing, faceCorner, FaceCochain.hom_corner] at this
    exact this
  have hmate : ∀ d, S.IsInner d → C.mark d = false → f (C.boundaryMate d) = f d := by
    rintro _ ⟨k, x, hx, hm, rfl⟩ hu
    have := hkey _ (S.isOffChain_emb hout hx) hu
    rw [S.crossing_pullFace_of_not_visible c (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩) hu,
      mul_one, mul_inv_eq_one] at this
    exact this.symm
  refine ⟨fun e => f (S.liftDart e), fun e he => ?_, fun e he hu => ?_⟩
  · have he' : (C.plated D).kind e ≠ .glued := by rw [he.1]; exact nofun
    obtain ⟨n, hn, e', hfree⟩ := S.turn_liftDart (kind_boundaryMate_ne he')
    rw [turn_apply (C := C.plated D), boundaryMate_boundaryMate] at e'
    have hl := (S.isOffChain_liftDart_iff hout he').2 he
    obtain ⟨h₀, hf₀⟩ :
        C.IsOffChain out (C.boundaryMate (S.liftDart ((C.plated D).boundaryMate e))) ∧
          f (C.boundaryMate (S.liftDart ((C.plated D).boundaryMate e))) = f (S.liftDart e) := by
      rcases S.liftDart_cases he' with ⟨hv, ho⟩ | ⟨k, A, B, hline, el, e''⟩
      · obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
        rw [ho] at ho'
        rw [ho', S.liftDart_outside hv', boundaryMate_boundaryMate]
        exact ⟨hl, rfl⟩
      · have hline' : IsPlateLine (S.lakes k) B A :=
          ⟨hline.1.symm, fun e => hline.2.1 ⟨e.2, e.1⟩, hline.2.2.2, hline.2.2.1⟩
        obtain ⟨-, ⟨hs, hA⟩, -⟩ := (S.shape k).seg_spec _ _ hline
        obtain ⟨-, ⟨hs', -⟩, hm, hA'⟩ := (S.shape k).seg_spec _ _ hline'
        rw [e'', ← el, S.boundaryMate_lineDart k hline, S.liftDart_lineDart hline',
          S.boundaryMate_emb hs'.2 (by rw [hs'.1]; exact nofun) hm.2]
        exact ⟨S.isOffChain_emb hout hm,
          (S.apply_emb_eq hout (hcap k) hf hmate hs hm (hA.trans hA'.symm)).symm⟩
    change f (S.liftDart ((C.plated D).next e)) = f (S.liftDart e)
    rw [← e', ← hf₀]
    clear e'
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [zero_add, pow_one, turn_apply, hf _ h₀]
      · rw [← ih hpos fun i h₁ h₂ => hfree i h₁ (by omega), pow_succ', Perm.mul_apply, turn_apply]
        obtain ⟨⟨k, x, hx, hm, ex⟩, hu⟩ := hfree n hpos (Nat.lt_succ_self n)
        rw [← ex] at hu ⊢
        rw [hf _ (by
          rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2]
          exact S.isOffChain_emb hout hm), hmate _ ⟨k, x, hx, hm, rfl⟩ hu]
  · have he' : (C.plated D).kind e ≠ .glued := by rw [he.1]; exact nofun
    obtain ⟨hv, ho⟩ := S.isVisible_liftDart he' hu
    obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
    rw [ho] at ho'
    have := hkey _ ((S.isOffChain_liftDart_iff hout he').2 he) ((S.mark_liftDart he').trans hu)
    rw [S.crossing_pullFace_liftDart c he'] at this
    change f (S.liftDart e) * _ * (f (S.liftDart ((C.plated D).boundaryMate e)))⁻¹ = 1
    rw [ho', S.liftDart_outside hv']
    exact this

variable (hout : ∀ o ∈ out, o ∈ D.kept) {closed : Bool} (hch : C.IsOuterChain out closed)
  (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake)
include hout hch hml

omit S hout in
/-- Across an edge without mark one stays off a chain. -/
theorem isOffChain_boundaryMate {d : Fin C.size} (hd : C.IsOffChain out d)
    (hu : C.mark d = false) : C.IsOffChain out (C.boundaryMate d) :=
  ⟨hml d hd.1, fun e => hd.2 (by
    have := hch.boundaryMate_mem_quadDarts e ((C.mark_boundaryMate d).trans hu)
    rwa [boundaryMate_boundaryMate] at this)⟩

/-- **Potentials with plates give potentials with the parts.** -/
theorem hasFacePotentials_of_old (h : (C.plated D).HasFacePotentials (out.map S.old)) :
    C.HasFacePotentials out := by
  obtain ⟨pot, hnext, hcross⟩ := h
  have hch' := (S.isOuterChain_old_iff hout).2 hch
  set g := S.backCochain.hom
  have hreg : ∀ {x y}, (C.plated D).IsOffChain (out.map S.old) x →
      (C.plated D).SameRegion x y → pot y = pot x := fun hx h =>
    eq_of_sameRegion_offChain hch' hnext hx h
  refine ⟨fun d => g (pot (S.place d)) * S.potential d, fun d hd => ?_, fun d hd hu => ?_⟩
  · simp only [S.potential_next (.inr hd.1)]
    have r : (C.plated D).SameRegion (S.place d) (S.place (C.next d)) :=
      S.contraction.place_next d hd.1
    rw [hreg (S.isOffChain_place hout hd) r]
  have hm := isOffChain_boundaryMate hch hml hd hu
  rcases S.isVisible_or_isInner hd.1 with hv | hi
  · have hk : S.keep d = true := S.keep_eq_true.2 (.inl hv)
    obtain ⟨hk', him⟩ : S.keep (C.boundaryMate d) = true ∧
        S.image (C.boundaryMate d) = (C.plated D).boundaryMate (S.image d) :=
      S.contraction.image_mate d hd.1 hk
    have hi : S.image d = S.outside d := if_pos hv
    have hp := S.isOffChain_place hout hd
    have hp' := S.isOffChain_place hout hm
    have r₁ : (C.plated D).SameRegion (S.place d) (S.outside d) :=
      hi ▸ (S.contraction.place_image d hd.1 hk : (C.plated D).SameRegion (S.place d) (S.image d))
    have r₂ : (C.plated D).SameRegion (S.place (C.boundaryMate d))
        ((C.plated D).boundaryMate (S.outside d)) := by
      rw [← hi, ← him]
      exact S.contraction.place_image _ hm.1 hk'
    have hio : (C.plated D).IsOffChain (out.map S.old) (S.outside d) := by
      rw [← S.isOffChain_liftDart_iff hout (S.kind_outside_ne hv), S.liftDart_outside hv]
      exact hd
    have e₁ : pot (S.place d) = pot (S.outside d) := (hreg hp r₁).symm
    have e₂ : pot (S.place (C.boundaryMate d)) =
        pot ((C.plated D).boundaryMate (S.outside d)) := (hreg hp' r₂).symm
    have := congrArg g (hcross _ hio ((S.mark_outside hv).trans hu))
    rw [map_mul, map_mul, map_inv, map_one, map_crossing, ← e₁, ← e₂] at this
    simp only [g, faceCorner, FaceCochain.hom_corner] at this
    rw [S.crossing_backCochain hv] at this
    rw [← this]
    simp only [g]
    group
  · obtain ⟨k, x, hx, hxm, rfl⟩ := hi
    have hk : S.keep (S.emb k x) = false := Bool.eq_false_iff.2 fun e =>
      (S.keep_eq_true.1 e).elim (S.not_isVisible_of_isInner ⟨k, x, hx, hxm, rfl⟩) (by simp [hu])
    have e : pot (S.place (C.boundaryMate (S.emb k x))) = pot (S.place (S.emb k x)) :=
      hreg (S.isOffChain_place hout hd) (S.contraction.place_mate _ hd.1 hk)
    have := S.crossing_of_isInner ⟨k, x, hx, hxm, rfl⟩ hu
    simp only [e, mul_inv_rev]
    calc g (pot (S.place (S.emb k x))) * S.potential (S.emb k x) *
          C.crossing C.faceCorner (S.emb k x) *
          ((S.potential (C.boundaryMate (S.emb k x)))⁻¹ * (g (pot (S.place (S.emb k x))))⁻¹)
        = g (pot (S.place (S.emb k x))) * (S.potential (S.emb k x) *
          C.crossing C.faceCorner (S.emb k x) * (S.potential (C.boundaryMate (S.emb k x)))⁻¹) *
          (g (pot (S.place (S.emb k x))))⁻¹ := by group
      _ = 1 := by rw [this]; group

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
