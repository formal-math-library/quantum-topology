/-
A product over a disc separates its two ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CapEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses

/-!
# The ends of a product over a disc

A disc is simply connected, so the verticals of a product over it point from one end to the other
in a consistent way, and it has one boundary circle. So when the whole complex is such a product
and a closed chain of sides has no marked vertical, the ends give a height of the ends of the chain.

## Main results

* `PatternedComplex.IsProductSet.exists_top`: a consistent choice of the upper end.
* `PatternedComplex.IsProductSet.exists_isEndHeight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

namespace IsProductSet

variable (h : C.IsProductSet V)

/-- **The verticals of a product over a disc have an upper end each**, changed by the flip, by
passing to the other vertical of a side and by the gluing. -/
theorem exists_top (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hχ : baseEuler h = 1) (hb : ∃ v : V, h.gluePerm v = v) :
    ∃ f : Fin C.size → Bool, ∀ v ∈ V, f (C.flip v) = !f v ∧
      f (C.next (C.next v)) = !f v ∧ (C.kind v = .glued → f (C.glue v) = !f v) := by
  classical
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  have hB := h.isBorderedSurface_base hgl
  obtain ⟨o, ho₁, ho₂⟩ := exists_alternating (a := h.endPerm) (b := h.gluePerm) hB.invol₁ hB.ne₁
    hB.invol₂
  obtain ⟨π, hπ₀, hπ₁⟩ := exists_alternating (a := h.sidePerm) (b := h.endPerm) hB.invol₀ hB.ne₀
    hB.invol₁
  let m : Bool → Multiplicative (ZMod 2) := fun b => if b then Multiplicative.ofAdd 1 else 1
  let ψ : V → Multiplicative (ZMod 2) := fun p => m (o p ^^ π p)
  have hm : ∀ a b : Bool, (m a)⁻¹ * m b = m (a ^^ b) ∧ m a * m b = m (a ^^ b) ∧
      decide (m a = m true) = a := by
    change ∀ a b : Bool, ((if a then Multiplicative.ofAdd (1 : ZMod 2) else 1)⁻¹ *
        (if b then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
          if (a ^^ b) then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∧
      ((if a then Multiplicative.ofAdd (1 : ZMod 2) else 1) *
        (if b then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
          if (a ^^ b) then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∧
      decide ((if a then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
        Multiplicative.ofAdd (1 : ZMod 2)) = a
    decide
  have hsides : ∀ a b c d : Bool, (m (!a ^^ b))⁻¹ * m (!c ^^ !b) =
      (m (a ^^ d))⁻¹ * m (c ^^ !d) := by
    intro a b c d
    rw [(hm _ _).1, (hm _ _).1]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hG : ∀ x : Multiplicative (ZMod 2), x = m true ∨ x = m false := by
    change ∀ x : Multiplicative (ZMod 2), x = Multiplicative.ofAdd 1 ∨ x = 1
    decide
  have hmove : ∀ (x : Multiplicative (ZMod 2)) (a b c : Bool),
      (decide (x * ((m (a ^^ b))⁻¹ * m (c ^^ !b)) = m true) ^^ c) =
        !(decide (x = m true) ^^ a) := by
    intro x a b c
    rcases hG x with rfl | rfl <;> rw [(hm _ _).1, (hm _ _).2.1, (hm _ false).2.2,
      (hm _ false).2.2] <;> cases a <;> cases b <;> cases c <;> rfl
  have hψ : ∀ p, ψ (h.endPerm p) = ψ p := fun p => by
    simp only [ψ, ho₁, hπ₁ p (hB.ne₁ p)]
    cases o p <;> cases π p <;> rfl
  have hside : ∀ p, (ψ (h.gluePerm p))⁻¹ * ψ (h.sidePerm (h.gluePerm p)) =
      (ψ p)⁻¹ * ψ (h.sidePerm p) := fun p => by
    by_cases hp : h.gluePerm p = p
    · rw [hp]
    have hp' : h.gluePerm (h.sidePerm p) ≠ h.sidePerm p := fun e =>
      hp (h.sidePerm.injective (by rw [hB.comm, e]))
    simp only [ψ, hπ₀, hB.comm, ho₂ p hp, ho₂ _ hp']
    rw [← hB.comm, hπ₀]
    exact hsides _ _ _ _
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ := hB.exists_potential (h.isConnected_base hgl hconn)
    (h.baseEuler_eq_eulerChar.symm.trans hχ) hb hψ hside
  let f : Fin C.size → Bool := fun x =>
    if hx : x ∈ V then (decide (φ ⟨x, hx⟩ = m true) ^^ o ⟨x, hx⟩) else false
  have hf : ∀ p : V, f p.1 = (decide (φ p = m true) ^^ o p) := fun p => dif_pos p.2
  refine ⟨f, fun v hv => ⟨?_, ?_, fun hg => ?_⟩⟩
  · rw [show C.flip v = (h.endPerm ⟨v, hv⟩).1 from rfl, hf, hf ⟨v, hv⟩, hφ₁, ho₁]
    cases o ⟨v, hv⟩ <;> simp
  · rw [show C.next (C.next v) = (h.sidePerm ⟨v, hv⟩).1 from rfl, hf, hf ⟨v, hv⟩]
    have e := hφ₀ ⟨v, hv⟩
    simp only [ψ, hπ₀] at e
    rw [show φ (h.sidePerm ⟨v, hv⟩) = φ ⟨v, hv⟩ * ((φ ⟨v, hv⟩)⁻¹ * φ (h.sidePerm ⟨v, hv⟩)) by
      rw [mul_inv_cancel_left], e]
    exact hmove _ _ _ _
  · have hne : h.gluePerm ⟨v, hv⟩ ≠ ⟨v, hv⟩ := fun e =>
      (C.glue_ne_iff v).2 hg
        ((coe_gluePerm (h := h) hgl ⟨v, hv⟩).symm.trans (congrArg Subtype.val e))
    rw [← coe_gluePerm (h := h) hgl ⟨v, hv⟩, hf, hf ⟨v, hv⟩, hφ₂, ho₂ _ hne]
    cases o ⟨v, hv⟩ <;> simp

/-- Each dart of a product is a vertical or beside one at a tail. -/
theorem exists_vertical (hall : ∀ u, u ∈ C.productDarts V) (d : Fin C.size) :
    ∃ w ∈ V, d = w ∨ d = C.rot w ∨ d = C.rot (C.rot w) := by
  have hd : d ∈ V ∨ (∃ w ∈ V, C.rot w = d) ∨ ∃ w ∈ V, C.rot (C.rot w) = d := by
    simpa [productDarts, or_assoc] using hall d
  rcases hd with hd | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  exacts [⟨d, hd, .inl rfl⟩, ⟨w, hw, .inr (.inl rfl)⟩, ⟨w, hw, .inr (.inr rfl)⟩]

include h in
/-- A chain in a product without marked vertical and off its ends consists of sides. -/
theorem exists_eq_next (hall : ∀ u, u ∈ C.productDarts V) (hmarks : C.verticalMarks V = 0)
    {out : List (Fin C.size)} (hch : C.IsOuterChain out true)
    (hout : ∀ o ∈ out, ∀ v ∈ V, C.flip (C.next v) ≠ o) {o : Fin C.size} (ho : o ∈ out) :
    ∃ v ∈ V, o = C.next v := by
  obtain ⟨w, hw, e | e | e⟩ := exists_vertical hall o
  · have h0 := Finset.card_eq_zero.1 hmarks
    have h1 : o ∈ V.filter fun d => C.kind d = .lake ∧ C.mark d = true :=
      Finset.mem_filter.2 ⟨e ▸ hw, hch.kind o ho, (hch.mark_ends o ho).1⟩
    rw [h0] at h1
    exact absurd h1 (Finset.notMem_empty o)
  · exact ⟨C.flip w, h.flip_mem w hw, by rw [e, next_flip]⟩
  · refine absurd ?_ (hout o ho (C.next (C.next w)) (h.next_next_mem w hw))
    rw [e]
    have h₁ : C.rot (C.flip (C.next (C.next (C.next w)))) = w := h.rim w hw
    apply C.rot.injective
    rw [h₁, C.rot_rot_rot]

/-- In a product over a disc a closed chain of sides meets all verticals in the boundary. -/
theorem mem_quadDarts_of_vertical (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hχ : baseEuler h = 1) {out : List (Fin C.size)} (hch : C.IsOuterChain out true)
    (hside : ∀ o ∈ out, ∃ v ∈ V, o = C.next v) {w : Fin C.size} (hw : w ∈ V)
    (hk : C.kind w ≠ .glued) : w ∈ C.quadDarts out := by
  classical
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  have hB := h.isBorderedSurface_base hgl
  have hvQ : ∀ o ∈ out, C.next o ∈ V ∧ C.next (C.next (C.next o)) ∈ V ∧ o ∉ V ∧
      C.next (C.next o) ∉ V := fun o ho => by
    obtain ⟨v, hv, rfl⟩ := hside o ho
    exact ⟨h.next_next_mem v hv, (h.rim v hv).symm ▸ hv, h.next_not_mem v hv,
      h.next_not_mem _ (h.next_next_mem v hv)⟩
  have hmem2 : ∀ x, x ∈ C.quadDarts out → C.next (C.next x) ∈ C.quadDarts out := fun x hx => by
    obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hx
    refine mem_quadDarts.2 ⟨o, ho, ?_⟩
    rcases e with rfl | rfl | rfl | rfl
    exacts [.inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), .inl (hch.rim o ho),
      .inr (.inl (congrArg C.next (hch.rim o ho)))]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hch.ne_nil
  have haout : a ∈ out := by simp [hl]
  have hfix : ∀ p : V, h.gluePerm p = p ↔ C.kind p.1 ≠ .glued := fun p => by
    exact gluePerm_eq_self_iff (h := h) hgl p
  have hkq : ∀ x ∈ C.quadDarts out, C.kind x ≠ .glued := fun x hx => by
    obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hx
    rcases e with e | e | e | e <;> simp [e, C.kind_next, hch.kind o ho]
  let p₀ : V := ⟨C.next a, (hvQ a haout).1⟩
  have hp₀ : h.gluePerm p₀ = p₀ :=
    (hfix p₀).2 (hkq _ (mem_quadDarts.2 ⟨a, haout, .inr (.inl rfl)⟩))
  have hmate : ∀ x ∈ V, x ∈ C.quadDarts out → C.boundaryMate x ∈ C.quadDarts out :=
    fun x hx hq => by
      obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hq
      obtain ⟨-, -, h0, h2⟩ := hvQ o ho
      rcases e with rfl | rfl | rfl | rfl
      · exact absurd hx h0
      · obtain ⟨p, hp, e⟩ := hch.exists_pred rfl ho
        exact mem_quadDarts.2 ⟨p, hp, .inr (.inr (.inr e))⟩
      · exact absurd hx h2
      · obtain ⟨q, hq, e⟩ := hch.exists_succ rfl ho
        exact mem_quadDarts.2 ⟨q, hq, .inr (.inl e)⟩
  have key : ∀ p q : V,
      Knottedness.boundarySetoid h.sidePerm h.endPerm h.gluePerm p q →
      (p.1 ∈ C.quadDarts out ↔ q.1 ∈ C.quadDarts out) := fun p q hpq => by
    induction hpq with
    | rel p q e =>
      obtain ⟨hp, hq, e | e⟩ := e
      · subst e
        refine ⟨hmem2 _, fun e => ?_⟩
        have := hmem2 _ e
        rwa [coe_sidePerm, h.rim _ p.2] at this
      · have hc : circleSetoid C.flip C.glue p.1 q.1 :=
          circleSetoid_le (r := (circleSetoid C.flip C.glue).comap Subtype.val)
            (fun x => circleSetoid_apply_left C.flip C.glue x.1)
            (fun x => by
              rw [Setoid.comap_rel, coe_gluePerm (h := h) hgl]
              exact circleSetoid_apply_right C.flip C.glue x.1) e
        rcases eq_or_eq_boundaryMate ((hfix p).1 hp) ((hfix q).1 hq) hc with e | e
        · rw [e]
        · refine ⟨fun hq' => e ▸ hmate _ p.2 hq', fun hq' => ?_⟩
          have := hmate _ q.2 hq'
          rwa [e, boundaryMate_boundaryMate] at this
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key p₀ ⟨w, hw⟩ (hB.boundarySetoid_of_eulerChar_eq_one (h.isConnected_base hgl hconn)
    (h.baseEuler_eq_eulerChar.symm.trans hχ) hp₀ ((hfix ⟨w, hw⟩).2 hk))).1
    (mem_quadDarts.2 ⟨a, haout, .inr (.inl rfl)⟩)

/-- **A product over a disc has a height of the ends of its chain.** -/
theorem exists_isEndHeight (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hχ : baseEuler h = 1) (hmarks : C.verticalMarks V = 0) {out : List (Fin C.size)}
    (hch : C.IsOuterChain out true) (hout : ∀ o ∈ out, ∀ v ∈ V, C.flip (C.next v) ≠ o) :
    ∃ g, C.IsEndHeight out g := by
  classical
  have hnot₁ : ∀ w ∈ V, C.rot w ∉ V := fun w hw => by
    simpa [C.flip_flip] using h.next_not_mem _ (h.flip_mem w hw)
  have hnot₂ : ∀ w ∈ V, C.rot (C.rot w) ∉ V := fun w hw e =>
    hnot₁ _ e ((C.rot_rot_rot w).symm ▸ hw)
  have hdart := exists_vertical hall
  have hrot₂ : ∀ w ∈ V, C.rot (C.rot w) = C.flip (C.next (C.next (C.next w))) :=
    fun w hw => C.rot.injective (by rw [C.rot_rot_rot]; exact (h.rim w hw).symm)
  have hside : ∀ o ∈ out, ∃ v ∈ V, o = C.next v := fun o ho =>
    h.exists_eq_next hall hmarks hch hout ho
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hch.ne_nil
  have haout : a ∈ out := by simp [hl]
  have hkq : ∀ x ∈ C.quadDarts out, C.kind x ≠ .glued := fun x hx => by
    obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hx
    rcases e with e | e | e | e <;> simp [e, C.kind_next, hch.kind o ho]
  obtain ⟨va, hva, hae⟩ := hside a haout
  let p₀ : V := ⟨C.next a, hae ▸ h.next_next_mem va hva⟩
  have hp₀ : h.gluePerm p₀ = p₀ := (gluePerm_eq_self_iff (h := h)
    (fun d hd => h.glue_mem d hd (hall _)) p₀).2
      (hkq _ (mem_quadDarts.2 ⟨_, haout, .inr (.inl rfl)⟩))
  have hbdry : ∀ w ∈ V, C.kind w ≠ .glued → w ∈ C.quadDarts out := fun w hw hk =>
    h.mem_quadDarts_of_vertical hall hconn hχ hch hside hw hk
  obtain ⟨f, hf⟩ := h.exists_top hall hconn hχ ⟨p₀, hp₀⟩
  -- the end at the tail of each dart
  let T : Fin C.size → Bool := fun d =>
    if d ∈ V then !f d else if C.rot d ∈ V then !f (C.rot d) else !f (C.rot (C.rot d))
  have hT : ∀ w ∈ V, T w = !f w ∧ T (C.rot w) = !f w ∧ T (C.rot (C.rot w)) = !f w :=
    fun w hw => ⟨if_pos hw,
      by simp only [T, if_neg (hnot₁ w hw), if_neg (hnot₂ w hw), C.rot_rot_rot],
      by simp only [T, if_neg (hnot₂ w hw), C.rot_rot_rot, if_pos hw]⟩
  have hrot : ∀ d, T (C.rot d) = T d := fun d => by
    obtain ⟨w, hw, rfl | rfl | rfl⟩ := hdart d
    · rw [(hT d hw).2.1, (hT d hw).1]
    · rw [(hT w hw).2.2, (hT w hw).2.1]
    · rw [C.rot_rot_rot, (hT w hw).1, (hT w hw).2.2]
  have htail : ∀ v ∈ V, T v = !f v ∧ T (C.next v) = f v ∧ T (C.next (C.next v)) = f v ∧
      T (C.next (C.next (C.next v))) = !f v := fun v hv => by
    have h1 : ∀ u ∈ V, T (C.next u) = f u := fun u hu => by
      rw [next_apply, (hT _ (h.flip_mem u hu)).2.1, (hf u hu).1, Bool.not_not]
    refine ⟨(hT v hv).1, h1 v hv, ?_, ?_⟩
    · rw [(hT _ (h.next_next_mem v hv)).1, (hf v hv).2.1, Bool.not_not]
    · rw [h1 _ (h.next_next_mem v hv), (hf v hv).2.1]
  have hglue : ∀ d, C.kind d = .glued → T (C.next (C.glue d)) = T d := fun d hd => by
    obtain ⟨w, hw, rfl | rfl | rfl⟩ := hdart d
    · rw [(htail _ (h.glue_mem d hw (hall _))).2.1, (hf d hw).2.2 hd, (hT d hw).1]
    · have hv := h.flip_mem w hw
      have hkv : C.kind (C.flip w) = .glued := by rwa [← kind_rot]
      rw [← C.next_flip w, show C.next (C.glue (C.next (C.flip w))) = C.glue (C.flip w) from
        C.next_glue_next _ hkv, (hT _ (h.glue_mem _ hv (hall _))).1, (hf _ hv).2.2 hkv,
        (htail _ hv).2.1, Bool.not_not]
    · rw [hrot₂ w hw] at hd
      exact absurd hd (by rw [h.kind_end _ (h.next_next_mem w hw)]; decide)
  have hconst : ∀ o ∈ out, ∀ p ∈ out, T o = T p := fun o ho p hp => by
    refine eq_of_mem_of_zip (fun q hq => ?_) ho hp
    obtain ⟨h1, h2⟩ := List.of_mem_zip hq
    obtain ⟨v, hv, e1⟩ := hside _ h1
    obtain ⟨u, hu, e2⟩ := hside _ (List.mem_of_mem_tail h2)
    have hkx := hkq _ (mem_quadDarts.2 ⟨q.1, h1, .inr (.inr (.inr rfl))⟩)
    have hvs := vertexSetoid_next_boundaryMate hkx
    rw [(hch.follows q hq).2] at hvs
    have hle : C.vertexSetoid ≤ Setoid.ker T := Setoid.eqvGen_le fun x y hxy => by
      rcases hxy with rfl | ⟨hk, rfl⟩
      exacts [(hrot x).symm, (hglue x hk).symm]
    have e := hle hvs
    change T _ = T _ at e
    rw [e1, e2, h.rim v hv, (htail v hv).1, (htail _ (h.next_next_mem u hu)).2.1,
      (hf u hu).2.1] at e
    rw [e1, e2, (htail v hv).2.1, (htail u hu).2.1]
    simpa using e
  refine ⟨fun d => T d ^^ T a, fun d => by simp only [hrot], fun d hd => by
    simp only [hglue d hd], fun d hd hdq => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · obtain ⟨w, hw, rfl | rfl | rfl⟩ := hdart d
    · exact absurd (hbdry d hw hd) hdq
    · have hv := h.flip_mem w hw
      refine absurd ?_ hdq
      have hq := hbdry _ hv (by rwa [← kind_rot])
      obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hq
      rw [← next_flip]
      refine mem_quadDarts.2 ⟨o, ho, ?_⟩
      rcases e with e | e | e | e <;> rw [e]
      exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)),
        .inl (hch.rim o ho)]
    · have hu := h.next_next_mem w hw
      have h₂ := hrot₂ w hw
      refine congrArg (· ^^ T a) ?_
      rw [(hT w hw).2.2, h₂, next_flip, hrot, (htail _ hu).2.1, (hf w hw).2.1]
  · obtain ⟨v, hv, rfl⟩ := hside o ho
    show (T _ ^^ _) = false ∧ (T _ ^^ _) = false
    rw [hconst _ ho _ haout |>.symm, (htail v hv).2.1, (htail v hv).2.2.1]
    simp
  · obtain ⟨v, hv, rfl⟩ := hside o ho
    show (T _ ^^ _) = true ∧ (T _ ^^ _) = true
    rw [h.rim v hv, hconst _ ho _ haout |>.symm, (htail v hv).2.1, (htail v hv).2.2.2,
      (htail v hv).1]
    simp

end IsProductSet

end NormalSurfaces.Knottedness.PatternedComplex
