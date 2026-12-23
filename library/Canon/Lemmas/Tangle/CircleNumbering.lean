import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.Coloured.Product
import Canon.Tangle.Category

/-!
# Numbering the circles of a closed product by the points where the factors meet

When a product of two tangles is closed, every point where the factors meet lies on one of its
closed curves.  If colours with as many values as there are closed curves run through both
factors and every value occurs at such a point, the closed curves can be numbered by the colours.

* `TangleB.IsProduct.forall₂_endPoint_mem_circle`: a product with one closed curve.
* `FramedTangleB.renumberCircles`: a framed tangle with its closed curves numbered afresh.
* `FramedTangleB.IsProduct.exists_numbered`: the numbering by the colours.
-/

open Set

namespace TangleB

variable {a c a' c' a'' c'' : ℕ} {T : TangleB a c} {S : TangleB a' c'}

/-- An end point of the lower factor of a closed product lies on a closed curve of it. -/
theorem IsProduct.exists_endPoint_mem_circle {P : TangleB 0 c''} (h : T.IsProduct S P)
    (e : Fin a' × Bool) : ∃ j, S.endPoint e ∈ range (P.circle j) := by
  have hp : S.endPoint e ∈ P.carrier := by
    rw [h.carrier_eq]
    exact Or.inl (S.endPoint_mem_carrier' e)
  rcases hp with hp | hp
  · obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  · exact mem_iUnion.1 hp

/-- The points where the factors of a closed product meet are on its circle, if it has one. -/
theorem IsProduct.forall₂_endPoint_mem_circle {P : TangleB 0 1} (h : T.IsProduct S P)
    {α : List (Fin 1)} (hα : α.length = S.topWord.length) :
    List.Forall₂ (fun e i => S.endPoint e ∈ range (P.circle i)) (S.faceEnds true) α := by
  have hl : (S.faceEnds true).length = α.length := by
    have := congrArg List.length (S.ptWord_map_snd (fun _ => ()) true)
    rw [List.length_map, ptWord, List.length_map] at this
    exact this.trans hα.symm
  refine List.forall₂_iff_zip.2 ⟨hl, fun {e i} _ => ?_⟩
  obtain ⟨j, hj⟩ := h.exists_endPoint_mem_circle e
  rwa [Subsingleton.elim i j]

end TangleB

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- The framed tangle whose `j`-th closed curve is the `τ j`-th one of `P`. -/
def renumberCircles (P : FramedTangleB a c) (τ : Equiv.Perm (Fin c)) : FramedTangleB a c :=
  { P with
    circle := fun j => P.circle (τ j)
    circleFrame := fun j => P.circleFrame (τ j)
    circle_contDiff := fun _ => P.circle_contDiff _
    circle_periodic := fun _ => P.circle_periodic _
    circle_deriv_ne_zero := fun _ => P.circle_deriv_ne_zero _
    circle_injective := fun _ _ t ht t' ht' e =>
      ⟨τ.injective (P.circle_injective _ _ t ht t' ht' e).1,
        (P.circle_injective _ _ t ht t' ht' e).2⟩
    arc_ne_circle := fun i _ => P.arc_ne_circle i _
    circle_mem_openBox := fun _ => P.circle_mem_openBox _
    circleFrame_not_tangent := fun _ => P.circleFrame_not_tangent _
    circleFrame_periodic := fun _ => P.circleFrame_periodic _
    circleFrame_contDiff := fun _ => P.circleFrame_contDiff _ }

/-- A product stays a product when its closed curves are numbered afresh. -/
theorem IsProduct.renumberCircles {T : FramedTangleB a₁ c₁} {S : FramedTangleB a₂ c₂}
    {P : FramedTangleB a c} (h : T.IsProduct S P) (τ : Equiv.Perm (Fin c)) :
    T.IsProduct S (P.renumberCircles τ) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hf⟩ := h
  refine ⟨⟨h₁, h₂, h₃, h₄, ?_⟩, ?_⟩
  · rw [← h₅]
    ext q
    simp only [TangleB.orientedCarrier, FramedTangleB.renumberCircles, mem_union, mem_ofPred_eq]
    exact or_congr Iff.rfl ⟨fun ⟨j, r⟩ => ⟨τ j, r⟩, fun ⟨j, r⟩ => ⟨τ.symm j, by simpa using r⟩⟩
  · rw [← hf]
    ext q
    simp only [FramedTangleB.framing, FramedTangleB.renumberCircles, mem_union, mem_ofPred_eq]
    exact or_congr Iff.rfl ⟨fun ⟨j, r⟩ => ⟨τ j, r⟩, fun ⟨j, r⟩ => ⟨τ.symm j, by simpa using r⟩⟩

/-- If colours `α` run through both factors of a closed product with as many closed curves as
colours, and every colour occurs in `α`, then some numbering of the closed curves puts the points
where the factors meet on the curves numbered by `α`. -/
theorem IsProduct.exists_numbered {n : ℕ} {T : FramedTangleB a₁ c₁} {S : FramedTangleB a₂ c₂}
    {P : FramedTangleB 0 n} (h : T.IsProduct S P) {α β γ : List (Fin n)}
    (hS : S.toTangleB.Admits β α) (hT : T.toTangleB.Admits α γ) (hα : ∀ i, i ∈ α) :
    ∃ τ : Equiv.Perm (Fin n), List.Forall₂
      (fun e i => S.endPoint e ∈ range ((P.renumberCircles τ).circle i))
      (S.faceEnds true) α := by
  obtain ⟨κ₂, hc₂, -, rfl⟩ := hS
  obtain ⟨κ₁, hc₁, hmid, -⟩ := hT
  obtain ⟨κ, hκ, hk, -⟩ := h.1.exists_isColouring hc₁ hc₂ hmid
  let g : Fin n → Fin n := fun j => κ (P.circle j 0)
  have key : ∀ e, ∀ j, S.endPoint e ∈ range (P.circle j) → κ₂ (S.endPoint e) = g j := by
    rintro e j ⟨t, ht⟩
    rw [← hk _ (S.endPoint_mem_carrier' e), ← ht]
    exact hκ.2 j t
  have hg : Function.Surjective g := by
    intro i
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hα i)
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨j, hj⟩ := h.1.exists_endPoint_mem_circle e
    exact ⟨j, (key e j hj).symm⟩
  let τ := (Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hg, hg⟩).symm
  refine ⟨τ, ?_⟩
  rw [TangleB.ptWord, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  intro e _
  obtain ⟨j, hj⟩ := h.1.exists_endPoint_mem_circle e
  show S.endPoint e ∈ range (P.circle (τ (κ₂ (S.endPoint e))))
  rw [key e j hj, show τ (g j) = j from Equiv.ofBijective_symm_apply_apply g _ j]
  exact hj

end FramedTangleB
