import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Knot.Tangle.StrandTrace
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Absorb

/-!
# Pieces of strand and components of the code

Every piece of strand of a closed sliced diagram runs through a class of slots of its code or is
one of its free circles, so there are at most as many pieces as the code has components.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u} {s : List (TangleEnd κ)}

/-- The pieces of a trace fit the partial code: there is a piece at each place, the same at both
ends of an edge and on opposite slots of a crossing and the traced one on the line, and a piece at
each free circle, such that every piece occurs. -/
def PiecesFit {t : List (TangleEnd κ)} (p : PartialCode s t) (q : StrandTrace s t) : Prop :=
  ∃ (f : (Fin p.1 × Fin 4) ⊕ (Fin s.length ⊕ Fin t.length) → Fin q.numPieces)
    (g : Fin p.2.2.1 → Fin q.numPieces),
    (∀ x, f (p.2.2.2.1 x) = f x) ∧
      (∀ c i, f (Sum.inl (c, i + 2)) = f (Sum.inl (c, i))) ∧
      (∀ j, f (Sum.inr (Sum.inr j)) = q.top j) ∧ ∀ i, (∃ x, f x = i) ∨ ∃ a, g a = i

lemma splitEquiv_symm_middle (l m r : List (TangleEnd κ)) (i : Fin m.length) :
    (splitEquiv l m r).symm (Sum.inr i) = StrandTrace.middle l m r i := by
  ext
  simp [splitEquiv, StrandTrace.middle]

lemma sideEquiv_symm_middle {A B : Type} (l m r : List (TangleEnd κ)) (i : Fin m.length) :
    (sideEquiv (A := A) (B := B) l m r).symm (Sum.inr i) =
      Sum.inr (Sum.inr (StrandTrace.middle l m r i)) := by
  simp [sideEquiv, ← splitEquiv_symm_middle]

private lemma sideEquiv_inl {A B : Type} (l m r : List (TangleEnd κ)) (x : A) :
    sideEquiv (B := B) l m r (Sum.inl x) = Sum.inl (Sum.inl x) := rfl

lemma sideEquiv_splitEquiv {A B : Type} (l m r : List (TangleEnd κ))
    (y : Fin l.length ⊕ Fin r.length) :
    sideEquiv (A := A) (B := B) l m r (Sum.inr (Sum.inr ((splitEquiv l m r).symm (Sum.inl y)))) =
      Sum.inl (Sum.inr (Sum.inr y)) := by
  simp [sideEquiv]

lemma sideEquiv_middle {A B : Type} (l m r : List (TangleEnd κ)) (i : Fin m.length) :
    sideEquiv (A := A) (B := B) l m r (Sum.inr (Sum.inr ((splitEquiv l m r).symm (Sum.inr i)))) =
      Sum.inr i := by
  simp [sideEquiv]

lemma sideEquiv_symm_line {A B : Type} (l m r : List (TangleEnd κ))
    (y : Fin l.length ⊕ Fin r.length) :
    (sideEquiv (A := A) (B := B) l m r).symm (Sum.inl (Sum.inr (Sum.inr y))) =
      Sum.inr (Sum.inr ((splitEquiv l m r).symm (Sum.inl y))) := by
  rw [← sideEquiv_splitEquiv, Equiv.symm_apply_apply]

lemma piecesFit_initial :
    PiecesFit (PartialCode.initial ([] : List (TangleEnd κ))) (StrandTrace.initial []) := by
  refine ⟨fun x => ?_, fun a => a.elim0, fun x => ?_, fun c => c.elim0, fun j => j.elim0,
    fun i => i.elim0⟩ <;> rcases x with ⟨c, -⟩ | j | j <;> first | exact c.elim0 | exact j.elim0

lemma PiecesFit.addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool)
    {p : PartialCode s (l ++ ([a, b] ++ r))} {q : StrandTrace s (l ++ ([a, b] ++ r))}
    (hfit : PiecesFit p q) : PiecesFit (p.addCrossing l r a b o) (q.addCrossing l r a b) := by
  obtain ⟨c, sgn, m, σ⟩ := p
  obtain ⟨f, g, he, ho, ht, hs⟩ := hfit
  let F : (((Fin c × Fin 4) ⊕ (Fin s.length ⊕ (Fin l.length ⊕ Fin r.length))) ⊕ Fin 2) ⊕
      (Fin 2 ⊕ Fin 2) → Fin q.numPieces :=
    Sum.elim (fun z => f ((sideEquiv l [a, b] r).symm z))
      (Sum.elim (fun j => q.top (StrandTrace.middle l [a, b] r j.rev))
        fun j => q.top (StrandTrace.middle l [a, b] r j.rev))
  let e := (sideEquiv l [b, a] r).trans (crossingEquiv (A := Fin l.length ⊕ Fin r.length)
    (B := Fin s.length) (c := c) (firstSlot a b o))
  refine ⟨fun x => F (e x), g, fun x => ?_, fun i k => ?_, fun j => ?_, fun i => ?_⟩
  · refine (congrArg F (Equiv.apply_symm_apply e _)).trans ?_
    change F _ = F (e x)
    rcases e x with z | j | j
    · change f ((sideEquiv l [a, b] r).symm (sideEquiv l [a, b] r
        (σ.1 ((sideEquiv l [a, b] r).symm z)))) = f ((sideEquiv l [a, b] r).symm z)
      exact (congrArg f (Equiv.symm_apply_apply _ _)).trans (he _)
    · rfl
    · rfl
  · induction i using Fin.lastCases with
    | last =>
      have key : ∀ q', F (e (Sum.inl (Fin.last c, q'))) =
          q.top (StrandTrace.middle l [a, b] r
            (![1, 0, 1, 0] (q' + firstSlot a b o) : Fin 2)) := by
        intro q'
        simp only [e, F, sideEquiv, Equiv.trans_apply, crossingEquiv]
        simp
        generalize q' + firstSlot a b o = w
        fin_cases w <;> simp [ht] <;>
          exact congrArg q.top (splitEquiv_symm_middle _ _ _ _)
      refine (key _).trans (Eq.trans ?_ (key k).symm)
      rw [add_right_comm]
      generalize k + firstSlot a b o = w
      fin_cases w <;> rfl
    | cast i =>
      have key : ∀ q', F (e (Sum.inl (i.castSucc, q'))) = f (Sum.inl (i, q')) := fun q' =>
        (congrArg F (show e _ = Sum.inl (Sum.inl (Sum.inl (i, q'))) by
          simp only [e, Equiv.trans_apply, sideEquiv_inl, crossingEquiv, Equiv.coe_fn_mk]
          simp)).trans rfl
      exact (key _).trans ((ho i k).trans (key k).symm)
  · obtain ⟨y, rfl⟩ := (splitEquiv l [b, a] r).symm.surjective j
    rcases y with (i | i) | i
    · refine (congrArg F (congrArg (crossingEquiv (firstSlot a b o))
        (sideEquiv_splitEquiv l [b, a] r (Sum.inl i)))).trans ?_
      refine (congrArg f (sideEquiv_symm_line l [a, b] r (Sum.inl i))).trans ((ht _).trans ?_)
      simp [StrandTrace.addCrossing, StrandTrace.top, splitEquiv, i.2.ne,
        (Nat.lt_succ_of_lt i.2).ne]
      exact congrArg q.top (Fin.ext rfl)
    · refine (congrArg F (congrArg (crossingEquiv (firstSlot a b o))
        (sideEquiv_splitEquiv l [b, a] r (Sum.inr i)))).trans ?_
      refine (congrArg f (sideEquiv_symm_line l [a, b] r (Sum.inr i))).trans ((ht _).trans ?_)
      simp [StrandTrace.addCrossing, StrandTrace.top, splitEquiv, show 2 + i.1 ≠ 1 by omega]
      exact congrArg q.top (Fin.ext (by simp))
    · refine (congrArg F (congrArg (crossingEquiv (firstSlot a b o))
        (sideEquiv_middle l [b, a] r i))).trans ?_
      fin_cases i <;>
        simp [F, crossingEquiv, StrandTrace.addCrossing, StrandTrace.top, splitEquiv,
          StrandTrace.middle]
  · rcases hs i with ⟨x, rfl⟩ | h
    · refine Or.inl ⟨e.symm (Sum.inl (sideEquiv l [a, b] r x)), ?_⟩
      refine (congrArg F (e.apply_symm_apply _)).trans ?_
      exact congrArg f (Equiv.symm_apply_apply _ x)
    · exact Or.inr h

lemma PiecesFit.addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    {p : PartialCode s (l ++ ([] ++ r))} {q : StrandTrace s (l ++ ([] ++ r))}
    (hfit : PiecesFit p q) : PiecesFit (p.addCup l r a) (q.addCup l r a) := by
  obtain ⟨c, sgn, m, σ⟩ := p
  obtain ⟨f, g, he, ho, ht, hs⟩ := hfit
  let F : ((Fin c × Fin 4) ⊕ (Fin s.length ⊕ (Fin l.length ⊕ Fin r.length))) ⊕ (Fin 1 ⊕ Fin 1) →
      Fin (q.numPieces + 1) :=
    Sum.elim (fun z => (f ((sideEquiv l [] r).symm (Sum.inl z))).castSucc) fun _ => Fin.last _
  let e := (sideEquiv (A := Fin c × Fin 4) (B := Fin s.length) l [a, a.flip] r).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  refine ⟨fun x => F (e x), fun x => (g x).castSucc, fun x => ?_, fun i k => ?_, fun j => ?_,
    fun i => ?_⟩
  · refine (congrArg F (Equiv.apply_symm_apply e _)).trans ?_
    change F _ = F (e x)
    rcases e x with z | j | j
    · refine congrArg Fin.castSucc ?_
      have := he ((sideEquiv l [] r).symm (Sum.inl z))
      rcases hz : sideEquiv l [] r (σ.1 ((sideEquiv l [] r).symm (Sum.inl z))) with w | w
      · have hw : (sideEquiv l [] r).symm (Sum.inl w) =
            σ.1 ((sideEquiv l [] r).symm (Sum.inl z)) := by
          rw [← hz, Equiv.symm_apply_apply]
        simp [Pairing.relabel, hz]
        rw [hw, this]
      · exact w.elim0
    · rfl
    · rfl
  · refine Fin.castSucc_inj.2 ?_
    exact ho i k
  · obtain ⟨y, rfl⟩ := (splitEquiv l [a, a.flip] r).symm.surjective j
    rcases y with (i | i) | i
    · refine (congrArg F (congrArg (Sum.map _root_.id finSumFinEquiv.symm)
        (sideEquiv_splitEquiv l [a, a.flip] r (Sum.inl i)))).trans ?_
      refine (congrArg (fun x => (f x).castSucc)
        (sideEquiv_symm_line l [] r (Sum.inl i))).trans ?_
      simp [ht, StrandTrace.addCup, StrandTrace.top, StrandTrace.beside, splitEquiv, i.2]
      exact congrArg q.top (Fin.ext (by simp))
    · refine (congrArg F (congrArg (Sum.map _root_.id finSumFinEquiv.symm)
        (sideEquiv_splitEquiv l [a, a.flip] r (Sum.inr i)))).trans ?_
      refine (congrArg (fun x => (f x).castSucc)
        (sideEquiv_symm_line l [] r (Sum.inr i))).trans ?_
      simp [ht, StrandTrace.addCup, StrandTrace.top, StrandTrace.beside, splitEquiv,
        show ¬ l.length + (2 + i.1) < l.length by omega,
        show l.length + 2 ≤ l.length + (2 + i.1) by omega]
      exact congrArg q.top (Fin.ext (by simp; omega))
    · refine (congrArg F (congrArg (Sum.map _root_.id finSumFinEquiv.symm)
        (sideEquiv_middle l [a, a.flip] r i))).trans ?_
      fin_cases i <;> simp [F, StrandTrace.addCup, StrandTrace.top, splitEquiv]
  · induction i using Fin.lastCases with
    | last => exact Or.inl ⟨e.symm (Sum.inr (Sum.inl 0)), congrArg F (e.apply_symm_apply _)⟩
    | cast i =>
      rcases hs i with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rcases hx : sideEquiv l [] r x with z | z
        · refine Or.inl ⟨e.symm (Sum.inl z), (congrArg F (e.apply_symm_apply _)).trans ?_⟩
          exact congrArg (fun y => (f y).castSucc) ((Equiv.symm_apply_eq _).2 hx.symm)
        · exact z.elim0
      · exact Or.inr ⟨x, rfl⟩

lemma absorb_self_left {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) :
    StrandTrace.absorb i j h j = StrandTrace.absorb i j h i := by
  simp [StrandTrace.absorb, h]

lemma absorb_surjective {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) :
    Function.Surjective (StrandTrace.absorb i j h) := fun k =>
  ⟨j.succAbove k, by simp [StrandTrace.absorb, Fin.succAbove_ne]⟩

/-- A fit is carried along an identification of the two pieces at a maximum. -/
lemma piecesFit_cap_aux (l r : List (TangleEnd κ)) (a : TangleEnd κ) {c m n : ℕ}
    {sgn : Fin c → Bool}
    {σ : Pairing (Sum.elim (slotLeaves sgn)
      (Sum.elim (fun i => !downwards s i) (downwards (l ++ ([a, a.flip] ++ r)))))}
    {top : Fin (l ++ ([a, a.flip] ++ r)).length → Fin n}
    {bottom : Fin s.length → Fin n}
    (hfit : PiecesFit (⟨c, sgn, m, σ⟩ : PartialCode s _) ⟨n, top, bottom⟩)
    {n' : ℕ} (φ : Fin n → Fin n') (hφ : Function.Surjective φ)
    (hxy : φ (top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩)) =
      φ (top (StrandTrace.middle l [a, a.flip] r ⟨1, by simp⟩)))
    (bottom' : Fin s.length → Fin n') :
    PiecesFit (PartialCode.addCap l r a ⟨c, sgn, m, σ⟩)
      ⟨n', fun j => φ (top (StrandTrace.beside l [] [a, a.flip] r j
        (by have := j.2; simp; omega))), bottom'⟩ := by
  obtain ⟨f, g, he, ho, ht, hs⟩ := hfit
  have hmid : ∀ i, φ (f ((sideEquiv l [a, a.flip] r).symm (Sum.inr i))) =
      φ (top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩)) := by
    intro i
    refine (congrArg φ ((congrArg f (sideEquiv_symm_middle l [a, a.flip] r i)).trans (ht _))).trans
      ?_
    fin_cases i
    · rfl
    · exact hxy.symm
  let τ := σ.relabel (sideEquiv l [a, a.flip] r).symm fun _ => rfl
  let F : (Fin c × Fin 4) ⊕ (Fin s.length ⊕ (Fin l.length ⊕ Fin r.length)) → Fin n' := fun z =>
    φ (f ((sideEquiv l [a, a.flip] r).symm (Sum.inl z)))
  have hτ : ∀ y, φ (f ((sideEquiv l [a, a.flip] r).symm (τ.1 y))) =
      φ (f ((sideEquiv l [a, a.flip] r).symm y)) := fun y =>
    congrArg φ ((congrArg f (Equiv.symm_apply_apply _ _)).trans (he _))
  have hF : ∀ z, F (τ.contractFun z) = F z := by
    intro z
    rcases τ.inl_contractFun z with ⟨y, h1, h2⟩ | ⟨i, y, h1, h2, h3⟩
    · have := hτ (Sum.inl z)
      rw [h1] at this
      exact h2 ▸ this
    · have e1 := hτ (Sum.inl z)
      have e2 := hτ (Sum.inr i.rev)
      rw [h1] at e1
      rw [h2] at e2
      refine (congrArg F h3).trans (e2.trans ?_)
      exact ((hmid i.rev).trans (hmid i).symm).trans e1
  let e := (sideEquiv (A := Fin c × Fin 4) (B := Fin s.length) l [] r).trans
    (Equiv.sumEmpty _ (Fin 0))
  refine ⟨fun x => F (e x),
    fun x => if hx : x.1 < m then φ (g ⟨x.1, hx⟩)
      else φ (top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩)),
    fun x => (congrArg F (e.apply_symm_apply _)).trans (hF _),
    fun i k => congrArg φ (ho i k), fun j => ?_, fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := (splitEquiv l [] r).symm.surjective j
    rcases y with y | y
    · refine (congrArg F (congrArg (Equiv.sumEmpty _ (Fin 0))
        (sideEquiv_splitEquiv l [] r y))).trans ?_
      refine (congrArg φ ((congrArg f (sideEquiv_symm_line l [a, a.flip] r y)).trans
        (ht _))).trans ?_
      refine congrArg (φ ∘ top) (Fin.ext ?_)
      rcases y with y | y
      · simp [StrandTrace.beside, splitEquiv]
      · simp [StrandTrace.beside, splitEquiv]
        omega
    · exact y.elim0
  · obtain ⟨i, rfl⟩ := hφ i
    rcases hs i with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨z, rfl⟩ := (sideEquiv l [a, a.flip] r).symm.surjective x
      rcases z with z | z
      · exact Or.inl ⟨e.symm z, congrArg F (e.apply_symm_apply z)⟩
      · rcases h0 : τ.1 (Sum.inr z) with w | w
        · refine Or.inl ⟨e.symm w, (congrArg F (e.apply_symm_apply w)).trans ?_⟩
          have := hτ (Sum.inr z)
          rwa [h0] at this
        · have hj : τ.joins := by
            have h' := τ.2.1 (Sum.inr z)
            rw [h0] at h'
            have h'' := τ.2.2 (Sum.inr z)
            rw [h0] at h''
            unfold Pairing.joins
            fin_cases z <;> fin_cases w <;> simp_all
          refine Or.inr ⟨⟨m, by
            change m < m + (if τ.joins then 1 else 0)
            simp [hj]⟩, ?_⟩
          simp only [lt_irrefl, ↓reduceDIte]
          exact (hmid z).symm
    · refine Or.inr ⟨⟨x.1, lt_of_lt_of_le x.2 (Nat.le_add_right m _)⟩, ?_⟩
      simp [x.2]

lemma PiecesFit.addCap (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    {p : PartialCode s (l ++ ([a, a.flip] ++ r))} {q : StrandTrace s (l ++ ([a, a.flip] ++ r))}
    (hfit : PiecesFit p q) : PiecesFit (p.addCap l r a) (q.addCap l r a) := by
  obtain ⟨c, sgn, m, σ⟩ := p
  obtain ⟨_ | n, top, bottom⟩ := q
  · exact (top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  by_cases h : top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩) =
      top (StrandTrace.middle l [a, a.flip] r ⟨1, by simp⟩)
  · simp only [StrandTrace.addCap, dif_pos h]
    exact piecesFit_cap_aux l r a hfit _root_.id Function.surjective_id h bottom
  · simp only [StrandTrace.addCap, dif_neg h]
    exact piecesFit_cap_aux l r a hfit _ (absorb_surjective _ _ h)
      (absorb_self_left _ _ h).symm _

lemma PiecesFit.addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (h : IsPath t w u) {p : PartialCode s t} {q : StrandTrace s t},
    PiecesFit p q → PiecesFit (PartialCode.addWord w h p) (StrandTrace.addWord w h q)
  | _, _, [], h, _, _, hf => by cases h; exact hf
  | _, _, ⟨l, g, r⟩ :: w, h, _, _, hf => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    refine PiecesFit.addWord w h₂ ?_
    cases g with
    | crossing a b o => exact hf.addCrossing l r a b o
    | cup a => exact hf.addCup l r a
    | cap a => exact hf.addCap l r a
    | coupon box => exact nomatch box

/-- Labels that are kept along the edges and across the crossings of a code, and that together
with labels of the free circles take every value, are at most as many as the components. -/
lemma card_le_numComponents (U : UnorientedDiagram) {n : ℕ}
    (f : Fin U.numCrossings × Fin 4 → Fin n) (g : Fin U.numFreeCircles → Fin n)
    (he : ∀ x, f (U.edge x) = f x) (ho : ∀ x, f (U.opposite x) = f x)
    (hs : Function.Surjective (Sum.elim f g)) : n ≤ U.numComponents := by
  classical
  rw [UnorientedDiagram.numComponents, numClassesUnder_eq_card_quotient U.edge.injective
    (fun x y h => by simpa [UnorientedDiagram.opposite, Prod.ext_iff] using h)]
  refine le_trans (b := Nat.card (Quotient (generatedSetoid U.edge U.opposite) ⊕
    Fin U.numFreeCircles)) ?_ (by simp)
  have inv : ∀ x y, generatedSetoid U.edge U.opposite x y → f x = f y := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (he x).symm
      · exact (ho x).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  refine le_of_eq_of_le (Nat.card_fin n).symm
    (Nat.card_le_card_of_surjective (Sum.elim (Quotient.lift f inv) g) fun i => ?_)
  obtain ⟨x | x, h⟩ := hs i
  · exact ⟨Sum.inl (Quotient.mk _ x), h⟩
  · exact ⟨Sum.inr x, h⟩

/-- A closed sliced diagram has at most as many pieces of strand as its code has components. -/
theorem numComponents_le (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.numComponents ≤ d.linkDiagram.toUnorientedDiagram.numComponents := by
  have hfit : PiecesFit ((PartialCode.initial ([] : List (TangleEnd κ))).addWord d.slices d.isPath)
      d.strandTrace := piecesFit_initial.addWord d.slices d.isPath
  suffices key : ∀ D : VirtualTangleDiagram _, D = d.code →
      d.strandTrace.numPieces ≤ D.toLinkDiagram.toUnorientedDiagram.numComponents from key _ rfl
  intro D hD
  unfold code at hD
  split at hD
  rename_i c sgn m σ heq
  rw [heq] at hfit
  subst hD
  obtain ⟨f, g, he, ho, -, hs⟩ := hfit
  refine card_le_numComponents _ (fun x => f (Sum.inl x)) g (fun x => ?_)
    (fun x => ho x.1 x.2) fun i => ?_
  · refine Eq.trans (congrArg f ?_) (he (Sum.inl x))
    change Sum.inl (Equiv.sumEmpty _ (Fin 0)
      (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x)))) = σ.1 (Sum.inl x)
    rcases σ.1 (Sum.inl x) with y | y | y
    · rfl
    · exact y.elim0
    · exact y.elim0
  · rcases hs i with ⟨x | x | x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact x.elim0
    · exact x.elim0
    · exact ⟨Sum.inr x, rfl⟩

end Canon.SlicedTangle
