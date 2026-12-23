/-
Marked graphs with marked struts, closed up along all pairings.
-/
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Pairing

/-!
# Pairing a marked graph with marked struts

Struts with a series for every pair of colours of their ends are added to a marked graph and
all legs are paired. A leg of the graph is joined either to another leg of the graph or to one of
the ends of one of the struts, whose other end takes its place.

## Main definitions

* `SkeinStructure.LoopExpansion.addStruts`: a graph with struts.
* `SkeinStructure.LoopExpansion.strutValue`: the pairing value with a number of marked struts.

## Main results

* `SkeinStructure.LoopExpansion.strutValue_zero_step`: following a leg without struts.
* `SkeinStructure.LoopExpansion.strutValue_succ_step`: following a leg.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {V L : Type}

/-- A half-edge of a graph in the graph with struts. -/
def keptHalf (U : Type) : HalfEdge V L → HalfEdge V (L ⊕ U × Bool) :=
  Sum.map id Sum.inl

/-- The map of half-edges of the graph with struts. -/
def addStrutsFun (G : Diagram V L) (U : Type) :
    HalfEdge V (L ⊕ U × Bool) → HalfEdge V (L ⊕ U × Bool)
  | Sum.inl v => keptHalf U (G.pair (Sum.inl v))
  | Sum.inr (Sum.inl l) => keptHalf U (G.pair (Sum.inr l))
  | Sum.inr (Sum.inr (u, e)) => Sum.inr (Sum.inr (u, !e))

/-- The map of half-edges on those of the graph. -/
theorem addStrutsFun_keptHalf (G : Diagram V L) (U : Type) (h : HalfEdge V L) :
    addStrutsFun G U (keptHalf U h) = keptHalf U (G.pair h) := by
  rcases h with v | l <;> rfl

/-- A half-edge of the graph stays distinct. -/
theorem keptHalf_injective (U : Type) : Function.Injective (keptHalf (V := V) (L := L) U) :=
  Function.Injective.sumMap Function.injective_id Sum.inl_injective

/-- A half-edge of the graph with struts is one of the graph or an end of a strut. -/
theorem keptHalf_or_end {U : Type} (x : HalfEdge V (L ⊕ U × Bool)) :
    (∃ h, x = keptHalf U h) ∨ ∃ u e, x = Sum.inr (Sum.inr (u, e)) := by
  rcases x with v | l | ⟨u, e⟩
  · exact Or.inl ⟨Sum.inl v, rfl⟩
  · exact Or.inl ⟨Sum.inr l, rfl⟩
  · exact Or.inr ⟨u, e, rfl⟩

/-- The map of half-edges is an involution. -/
theorem addStrutsFun_involutive (G : Diagram V L) (U : Type) :
    Function.Involutive (addStrutsFun G U) := fun x => by
  obtain ⟨h, rfl⟩ | ⟨u, e, rfl⟩ := keptHalf_or_end x
  · rw [addStrutsFun_keptHalf, addStrutsFun_keptHalf, G.pair_pair]
  · simp [addStrutsFun]

/-- No half-edge is sent to itself. -/
theorem addStrutsFun_ne (G : Diagram V L) (U : Type) (x : HalfEdge V (L ⊕ U × Bool)) :
    addStrutsFun G U x ≠ x := by
  obtain ⟨h, rfl⟩ | ⟨u, e, rfl⟩ := keptHalf_or_end x
  · rw [addStrutsFun_keptHalf]
    exact fun e => G.pair_ne h (keptHalf_injective U e)
  · simp [addStrutsFun]

/-- The graph with a strut for each element of `U`. -/
def addStruts [Finite V] [Finite L] (G : Diagram V L) (U : Type) [Finite U] :
    Diagram V (L ⊕ U × Bool) where
  pair := Function.Involutive.toPerm _ (addStrutsFun_involutive G U)
  pair_pair := addStrutsFun_involutive G U
  pair_ne := addStrutsFun_ne G U

/-- The edges of the graph stay. -/
theorem addStruts_keptHalf [Finite V] [Finite L] (G : Diagram V L) (U : Type) [Finite U]
    (h : HalfEdge V L) : (addStruts G U).pair (keptHalf U h) = keptHalf U (G.pair h) :=
  addStrutsFun_keptHalf G U h

/-- The two ends of a strut are joined. -/
theorem addStruts_end [Finite V] [Finite L] (G : Diagram V L) (U : Type) [Finite U] (u : U)
    (e : Bool) :
    (addStruts G U).pair (Sum.inr (Sum.inr (u, e))) = Sum.inr (Sum.inr (u, !e)) :=
  rfl

variable [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] {k : Type*} [Field k]
  {ι : Type*}

/-- The marks of the graph with struts: a strut carries the entry of `D` at the colours of its
ends, on its first end. -/
def strutMarks {U : Type} (D : Matrix ι ι (PowerSeries k)) (ξ : U → ι × ι)
    (f : HalfEdge V L → PowerSeries k) : HalfEdge V (L ⊕ U × Bool) → PowerSeries k
  | Sum.inl v => f (Sum.inl v)
  | Sum.inr (Sum.inl l) => f (Sum.inr l)
  | Sum.inr (Sum.inr (u, e)) => cond e 1 (D (ξ u).1 (ξ u).2)

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- The marks of the graph stay. -/
theorem strutMarks_keptHalf {U : Type} (D : Matrix ι ι (PowerSeries k)) (ξ : U → ι × ι)
    (f : HalfEdge V L → PowerSeries k) (h : HalfEdge V L) :
    strutMarks D ξ f (keptHalf U h) = f h := by
  rcases h with v | l <;> rfl

variable [Fintype ι] (ℓ : ℕ) (A : Matrix ι ι k) (D : Matrix ι ι (PowerSeries k))

/-- The sum, over the colours of the ends of `N` struts, of the values of the graph with these
marked struts. -/
def strutValue (N : ℕ) (G : Diagram V L) (c : L → ι) (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    OpenSpace k :=
  ∑ ξ : Fin N → ι × ι,
    pairValue ℓ A (addStruts G (Fin N)) (Sum.elim c (endColour ξ)) (strutMarks D ξ f) d

variable {ℓ A D} {G : Diagram V L} {c : L → ι} {f : HalfEdge V L → PowerSeries k} {a : L}
  {q : V × Fin 3}

omit [Fintype ι] in
/-- The leg `a` joined to another leg of the graph. -/
theorem pairValue_glue_leg {U : Type} [Fintype U] [DecidableEq U] (ξ : U → ι × ι)
    (hq : G.pair (Sum.inr a) = Sum.inl q) {b : L} (hab : a ≠ b) (d : ℕ) :
    pairValue ℓ A (gluePairGraph (addStruts G U) (Sum.inl a) (Sum.inl b))
        (fun x => Sum.elim c (endColour ξ) x.1)
        (gluedMarks (addStruts G U) (strutMarks D ξ f) (Sum.inl a) (Sum.inl b)) d =
      pairValue ℓ A (addStruts (gluePairGraph G a b) U)
        (Sum.elim (fun l => c l.1) (endColour ξ)) (strutMarks D ξ (gluedMarks G f a b)) d := by
  have hab' : (Sum.inl a : L ⊕ U × Bool) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  have hadj : G.pair (Sum.inr a) ≠ Sum.inr b := by rw [hq]; exact Sum.inl_ne_inr
  have hpa : (addStruts G U).pair (Sum.inr (Sum.inl a)) = keptHalf U (G.pair (Sum.inr a)) := rfl
  have hpb : (addStruts G U).pair (Sum.inr (Sum.inl b)) = keptHalf U (G.pair (Sum.inr b)) := rfl
  have hadj' : (addStruts G U).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inl b) := fun e =>
    hadj (keptHalf_injective U (hpa.symm.trans e))
  let g : {l : L // Equiv.swap a b l = l} ⊕ U × Bool ≃
      {x : L ⊕ U × Bool // Equiv.swap (Sum.inl a) (Sum.inl b) x = x} :=
    Equiv.ofBijective (fun
      | Sum.inl l => ⟨Sum.inl l.1, by
          rw [← Sum.inl_injective.map_swap (f := (Sum.inl : L → L ⊕ U × Bool)), l.2]⟩
      | Sum.inr y => ⟨Sum.inr y, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl⟩) <| by
      constructor
      · rintro (l | y) (l' | y') e <;> simp [Subtype.ext_iff] at e ⊢ <;> exact e
      · rintro ⟨l | y, hx⟩
        · exact ⟨Sum.inl ⟨l, Sum.inl_injective (by
            rwa [← Sum.inl_injective.map_swap (f := (Sum.inl : L → L ⊕ U × Bool))] at hx)⟩, rfl⟩
        · exact ⟨Sum.inr y, rfl⟩
  let R := isoEquiv (Equiv.refl V) g
  have hkept : ∀ h, glueIncl _ (R (keptHalf U h)) =
      keptHalf U (glueIncl (Equiv.swap a b) h) := by rintro (v | l) <;> rfl
  have hends : ∀ y, glueIncl _ (R (Sum.inr (Sum.inr y))) =
      (Sum.inr (Sum.inr y) : HalfEdge V (L ⊕ U × Bool)) := fun y => rfl
  have hgraph : gluePairGraph (addStruts G U) (Sum.inl a) (Sum.inl b) =
      (addStruts (gluePairGraph G a b) U).map R := by
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := R.surjective y
    refine glueIncl_injective _ ?_
    rw [map_pair_apply, glueIncl_glue_pair, Beads.glueEnd_swap _ _ _ hab' hadj', hpa, hpb]
    obtain ⟨h, rfl⟩ | ⟨u, e, rfl⟩ := keptHalf_or_end x
    · have hia : (Sum.inr (Sum.inl a) : HalfEdge V (L ⊕ U × Bool)) = keptHalf U (Sum.inr a) := rfl
      have hib : (Sum.inr (Sum.inl b) : HalfEdge V (L ⊕ U × Bool)) = keptHalf U (Sum.inr b) := rfl
      rw [hkept, addStruts_keptHalf, addStruts_keptHalf, hkept, glueIncl_glue_pair,
        Beads.glueEnd_swap _ _ _ hab hadj, hia, hib]
      simp only [(keptHalf_injective U).eq_iff]
      split_ifs <;> rfl
    · rw [hends, addStruts_end, addStruts_end, hends, if_neg, if_neg] <;> simp
  rw [hgraph, pairValue_rename (Equiv.refl V) g _ (c := Sum.elim (fun l => c l.1) (endColour ξ))]
  swap
  · rintro (l | y) <;> rfl
  refine congrArg (fun F => pairValue ℓ A _ _ F d) (funext fun x => ?_)
  unfold gluedMarks
  change (if glueIncl _ (R x) = _ then _ else if glueIncl _ (R x) = _ then _ else _) = _
  rw [hpa, hpb]
  obtain ⟨h, rfl⟩ | ⟨u, e, rfl⟩ := keptHalf_or_end x
  · simp only [hkept, (keptHalf_injective U).eq_iff, strutMarks_keptHalf]
    rw [show glueIncl _ ((isoEquiv (Equiv.refl V) g) (keptHalf U h)) = _ from hkept h,
      strutMarks_keptHalf]
    rfl
  · have hne : ∀ h, (Sum.inr (Sum.inr (u, e)) : HalfEdge V (L ⊕ U × Bool)) ≠ keptHalf U h := by
      rintro (v | l) <;> simp [keptHalf]
    rw [hends, if_neg (hne _), if_neg (hne _)]
    rfl

omit [Fintype ι] in
/-- The leg `a` joined to an end of a strut: the other end takes its place. -/
theorem pairValue_glue_end {N : ℕ} (ξ : Fin (N + 1) → ι × ι)
    (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (hq : G.pair (Sum.inr a) = Sum.inl q) (hfa : f (Sum.inr a) = 1) (u : Fin (N + 1)) (e : Bool)
    (d : ℕ) :
    pairValue ℓ A
        (gluePairGraph (addStruts G (Fin (N + 1))) (Sum.inl a) (Sum.inr (u, e)))
        (fun x => Sum.elim c (endColour ξ) x.1)
        (gluedMarks (addStruts G (Fin (N + 1))) (strutMarks D ξ f) (Sum.inl a) (Sum.inr (u, e))) d =
      pairValue ℓ A (addStruts G (Fin N))
        (Sum.elim (Function.update c a (endColour ξ (u, !e))) (endColour (Fin.removeNth u ξ)))
        (strutMarks D (Fin.removeNth u ξ) (Function.update f (Sum.inl q)
          (f (Sum.inl q) * D (endColour ξ (u, e)) (endColour ξ (u, !e))))) d := by
  have hab : (Sum.inl a : L ⊕ Fin (N + 1) × Bool) ≠ Sum.inr (u, e) := Sum.inl_ne_inr
  have hpa : (addStruts G (Fin (N + 1))).pair (Sum.inr (Sum.inl a)) =
      keptHalf (Fin (N + 1)) (Sum.inl q) :=
    congrArg (keptHalf (Fin (N + 1))) hq
  have hpb : (addStruts G (Fin (N + 1))).pair (Sum.inr (Sum.inr (u, e))) =
      Sum.inr (Sum.inr (u, !e)) := rfl
  have hadj : (addStruts G (Fin (N + 1))).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inr (u,
      e)) := by
    rw [hpa]
    exact Sum.inl_ne_inr
  let toEnd : L ⊕ Fin N × Bool → L ⊕ Fin (N + 1) × Bool :=
    Sum.elim (fun l => if l = a then Sum.inr (u, !e) else Sum.inl l)
      fun y => Sum.inr (u.succAbove y.1, y.2)
  have hstay : ∀ x, Equiv.swap (Sum.inl a) (Sum.inr (u, e)) (toEnd x) = toEnd x := by
    rintro (l | ⟨i, β⟩)
    · by_cases hl : l = a
      · subst hl
        exact Equiv.swap_apply_of_ne_of_ne (by simp [toEnd]) (by simp [toEnd])
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [toEnd, hl]) (by simp [toEnd, hl])
    · exact Equiv.swap_apply_of_ne_of_ne (by simp [toEnd]) (by simp [toEnd, Fin.succAbove_ne])
  let g : L ⊕ Fin N × Bool ≃
      {x : L ⊕ Fin (N + 1) × Bool // Equiv.swap (Sum.inl a) (Sum.inr (u, e)) x = x} :=
    Equiv.ofBijective (fun x => ⟨toEnd x, hstay x⟩) <| by
      constructor
      · rintro (l | ⟨i, β⟩) (l' | ⟨i', β'⟩) h <;> simp only [Subtype.mk.injEq, toEnd,
          Sum.elim_inl, Sum.elim_inr] at h
        · split_ifs at h with h1 h2 <;> simp_all
        · split_ifs at h
          simp_all [(Fin.succAbove_ne u i').symm]
        · split_ifs at h
          simp_all [Fin.succAbove_ne u i]
        · simp_all [Fin.succAbove_right_injective.eq_iff]
      · rintro ⟨l | ⟨i, β⟩, hx⟩
        · have hl : l ≠ a := by
            rintro rfl
            simp at hx
          exact ⟨Sum.inl l, Subtype.ext (by simp [toEnd, hl])⟩
        · by_cases hi : i = u
          · subst hi
            have hβ : β = !e := by
              refine Bool.eq_not.2 fun hβ => ?_
              subst hβ
              simp at hx
            exact ⟨Sum.inl a, Subtype.ext (by simp [toEnd, hβ])⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            exact ⟨Sum.inr (j, β), Subtype.ext rfl⟩
  let R := isoEquiv (Equiv.refl V) g
  have hkept : ∀ h, h ≠ Sum.inr a →
      glueIncl _ (R (keptHalf (Fin N) h)) = keptHalf (Fin (N + 1)) h := by
    rintro (v | l) hl
    · rfl
    · have hl' : l ≠ a := fun h => hl (congrArg Sum.inr h)
      change (Sum.inr (toEnd (Sum.inl l)) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) = _
      simp [toEnd, hl', keptHalf]
  have hkepta : glueIncl _ (R (keptHalf (Fin N) (Sum.inr a))) =
      (Sum.inr (Sum.inr (u, !e)) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) := by
    change (Sum.inr (toEnd (Sum.inl a)) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) = _
    simp [toEnd]
  have hends : ∀ i β, glueIncl _ (R (Sum.inr (Sum.inr (i, β)))) =
      (Sum.inr (Sum.inr (u.succAbove i, β)) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) := fun i β => rfl
  have hne : ∀ y h, (Sum.inr (Sum.inr y) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) ≠ keptHalf
      (Fin (N + 1)) h := by
    rintro y (v | l) <;> simp [keptHalf]
  have hia : (Sum.inr (Sum.inl a) : HalfEdge V (L ⊕ Fin (N + 1) × Bool)) =
      keptHalf (Fin (N + 1)) (Sum.inr a) := rfl
  have hgraph : gluePairGraph (addStruts G (Fin (N + 1))) (Sum.inl a) (Sum.inr (u, e)) =
      (addStruts G (Fin N)).map R := by
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := R.surjective y
    refine glueIncl_injective _ ?_
    rw [map_pair_apply, glueIncl_glue_pair, Beads.glueEnd_swap _ _ _ hab hadj, hpa, hpb]
    obtain ⟨h, rfl⟩ | ⟨i, β, rfl⟩ := keptHalf_or_end x
    · by_cases h1 : h = Sum.inr a
      · subst h1
        rw [hkepta, addStruts_end, Bool.not_not, if_neg (by simp), if_pos rfl,
          addStruts_keptHalf, hq, hkept _ Sum.inl_ne_inr]
      · rw [hkept h h1, addStruts_keptHalf, addStruts_keptHalf, hia]
        simp only [(keptHalf_injective (Fin (N + 1))).eq_iff]
        by_cases h2 : G.pair h = Sum.inr a
        · rw [if_pos h2, h2, hkepta]
        · rw [if_neg h2, if_neg (fun h3 => hne _ _ h3.symm), hkept _ h2]
    · rw [hends, addStruts_end, addStruts_end, hends, if_neg (by simp),
        if_neg (by simp [Fin.succAbove_ne])]
  rw [hgraph, pairValue_rename (Equiv.refl V) g _
    (c := Sum.elim (Function.update c a (endColour ξ (u, !e))) (endColour (Fin.removeNth u ξ)))]
  swap
  · rintro (l | ⟨i, β⟩)
    · by_cases hl : l = a
      · subst hl
        change Sum.elim c (endColour ξ) (toEnd (Sum.inl l)) = _
        simp [toEnd]
      · change Sum.elim c (endColour ξ) (toEnd (Sum.inl l)) = _
        simp [toEnd, hl]
    · rfl
  refine congrArg (fun F => pairValue ℓ A _ _ F d) (funext fun x => ?_)
  unfold gluedMarks
  change (if glueIncl _ (R x) = _ then _ else if glueIncl _ (R x) = _ then _ else _) = _
  rw [hpa, hpb]
  have hmark : strutMarks D ξ f (Sum.inr (Sum.inr (u, e))) *
      PowerSeries.rescale (-1) (strutMarks D ξ f (Sum.inr (Sum.inr (u, !e)))) =
        D (endColour ξ (u, e)) (endColour ξ (u, !e)) := by
    cases e
    · simp [strutMarks, endColour]
    · simp [strutMarks, endColour, hD]
  obtain ⟨h, rfl⟩ | ⟨i, β, rfl⟩ := keptHalf_or_end x
  · by_cases h1 : h = Sum.inr a
    · subst h1
      rw [hkepta, if_neg (hne _ _), if_pos rfl]
      exact ((Function.update_of_ne Sum.inr_ne_inl _ _).trans hfa).symm.trans
        (strutMarks_keptHalf D _ _ _).symm
    · rw [hkept h h1, if_neg (fun h3 => hne _ _ h3.symm) (c := keptHalf (Fin (N + 1)) h =
        Sum.inr (Sum.inr _))]
      simp only [(keptHalf_injective (Fin (N + 1))).eq_iff, strutMarks_keptHalf, hmark]
      by_cases h2 : h = Sum.inl q
      · subst h2
        simp
      · rw [if_neg h2, Function.update_of_ne h2]
  · rw [hends, if_neg (hne _ _), if_neg (by simp [Fin.succAbove_ne])]
    rfl

variable [CharZero k]

/-- Following the leg `a` when there are no struts. -/
theorem strutValue_zero_step (hA : A.IsSymm) (hq : G.pair (Sum.inr a) = Sum.inl q)
    (hfa : f (Sum.inr a) = 1) (d : ℕ) :
    strutValue ℓ A D 0 G c f d = ∑ b ∈ Finset.univ.erase a, A (c a) (c b) •
      strutValue ℓ A D 0 (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) d := by
  simp only [strutValue, Fintype.sum_unique]
  rw [pairValue_step hA (a := (Sum.inl a : L ⊕ Fin 0 × Bool)) (q := q)
    (congrArg (keptHalf (Fin 0)) hq) hfa d]
  have he : Finset.univ.erase (Sum.inl a : L ⊕ Fin 0 × Bool) =
      (Finset.univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (b | ⟨i, -⟩)
    · simp
    · exact i.elim0
  rw [he, Finset.sum_map]
  refine Finset.sum_congr rfl fun b hb => congrArg (A (c a) (c b) • ·) ?_
  exact pairValue_glue_leg _ hq (Finset.ne_of_mem_erase hb).symm d

/-- **Following the leg `a`.** It is joined to another leg or to one of the `2 (N + 1)` ends of
struts, whose other end takes its place. -/
theorem strutValue_succ_step (hA : A.IsSymm)
    (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (hq : G.pair (Sum.inr a) = Sum.inl q) (hfa : f (Sum.inr a) = 1) (N : ℕ) (d : ℕ) :
    strutValue ℓ A D (N + 1) G c f d = ∑ b ∈ Finset.univ.erase a, A (c a) (c b) •
        strutValue ℓ A D (N + 1) (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) d +
      (2 * ((N + 1 : ℕ) : k)) • ∑ i, ∑ j, A (c a) i • strutValue ℓ A D N G (Function.update c a j)
        (Function.update f (Sum.inl q) (f (Sum.inl q) * D i j)) d := by
  classical
  let Φ : L ⊕ Fin (N + 1) × Bool → (Fin (N + 1) → ι × ι) → OpenSpace k := fun y ξ =>
    A (c a) (Sum.elim c (endColour ξ) y) •
      pairValue ℓ A (gluePairGraph (addStruts G (Fin (N + 1))) (Sum.inl a) y)
        (fun x => Sum.elim c (endColour ξ) x.1)
        (gluedMarks (addStruts G (Fin (N + 1))) (strutMarks D ξ f) (Sum.inl a) y) d
  have hstep : strutValue ℓ A D (N + 1) G c f d =
      ∑ y ∈ Finset.univ.erase (Sum.inl a), ∑ ξ, Φ y ξ := by
    rw [Finset.sum_comm, strutValue]
    exact Finset.sum_congr rfl fun ξ _ => pairValue_step hA
      (a := Sum.inl a) (congrArg (keptHalf (Fin (N + 1))) hq)
      (show strutMarks D ξ f (Sum.inr (Sum.inl a)) = 1 from hfa) d
  have hsplit : ∑ y ∈ Finset.univ.erase (Sum.inl a), ∑ ξ, Φ y ξ =
      ∑ b ∈ Finset.univ.erase a, ∑ ξ, Φ (Sum.inl b) ξ +
        ∑ y : Fin (N + 1) × Bool, ∑ ξ, Φ (Sum.inr y) ξ := by
    have he : Finset.univ.erase (Sum.inl a : L ⊕ Fin (N + 1) × Bool) =
        (Finset.univ.erase a).disjSum Finset.univ := by
      ext (b | y) <;> simp
    rw [he, Finset.sum_disjSum]
  rw [hstep, hsplit]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b hb => ?_) ?_
  · rw [strutValue, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ξ _ => congrArg (A (c a) (c b) • ·) ?_
    exact pairValue_glue_leg ξ hq (Finset.ne_of_mem_erase hb).symm d
  · have hend : ∀ u e, ∑ ξ, Φ (Sum.inr (u, e)) ξ =
        ∑ i, ∑ j, A (c a) i • strutValue ℓ A D N G (Function.update c a j)
          (Function.update f (Sum.inl q) (f (Sum.inl q) * D i j)) d := fun u e => by
      simp only [strutValue, Finset.smul_sum]
      rw [← Fintype.sum_prod_type']
      refine Eq.trans ?_ ((bif e then Equiv.prodComm ι ι else Equiv.refl _).sum_comp _)
      rw [← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => ι × ι) u).sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Φ, Sum.elim_inr]
      rw [pairValue_glue_end _ hD hq hfa u e d]
      cases e <;> simp only [endColour, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.removeNth_insertNth, Fin.insertNth_apply_same, Bool.not_true, Bool.not_false,
        cond_true, cond_false, Equiv.refl_apply, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap]
    rw [Finset.sum_congr rfl fun y _ => hend y.1 y.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul k,
      Nat.cast_mul, mul_comm ((N + 1 : ℕ) : k)]
    rfl

end SkeinStructure.LoopExpansion

end
