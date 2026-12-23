/-
From seven normal coordinates to the pieces that orbit counting counts.
-/
import Canon.NormalSurfaces.Counting
import Canon.Lemmas.NormalSurfaces.Counting.Components
import Canon.Lemmas.NormalSurfaces.Counting.InputList
import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells

/-!
# The bridge to orbit counting

Seven coordinates in each tetrahedron are read as ten with no octagon.  The matching equations
and the description by discs carry over, and the numbers written determine the input.

## Main results

* `NormalSurfaces.arcSum_extendCoordinates`, `NormalSurfaces.SatisfiesMatching.arcSum_eq`.
* `NormalSurfaces.hasNormalCoordinates_iff_pieces`.
* `NormalSurfaces.inputList_injective`.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ}

/-- Seven coordinates read as ten, with no octagon. -/
def extendCoordinates (x : Fin n × Fin 7 → ℕ) : Fin n × Fin 10 → ℕ :=
  fun p => if h : p.2.val < 7 then x (p.1, ⟨p.2.val, h⟩) else 0

/-- The first seven coordinates. -/
theorem extendCoordinates_castLE (x : Fin n × Fin 7 → ℕ) (t : Fin n) (k : Fin 7) :
    extendCoordinates x (t, k.castLE (by norm_num)) = x (t, k) := by
  simp [extendCoordinates]

/-- The octagon coordinates vanish. -/
theorem extendCoordinates_natAdd (x : Fin n × Fin 7 → ℕ) (t : Fin n) (o : Fin 3) :
    extendCoordinates x (t, o.natAdd 7) = 0 := by
  simp [extendCoordinates]

/-- There is at most one octagon, namely none. -/
theorem octagons_extendCoordinates (x : Fin n × Fin 7 → ℕ) (t : Fin n) :
    ∑ o : Fin 3, extendCoordinates x (t, o.natAdd 7) ≤ 1 := by
  simp [extendCoordinates_natAdd]

/-- At most one square type gives compatible coordinates. -/
theorem HasOneSquareType.isCompatible {x : Fin n × Fin 7 → ℕ} (h : HasOneSquareType x) :
    IsCompatible (extendCoordinates x) := by
  intro t k l hk hl hne
  by_contra! hc
  have hk7 : k.val < 7 := by
    by_contra hk7
    exact hc.1 (by simp [extendCoordinates, hk7])
  have hl7 : l.val < 7 := by
    by_contra hl7
    exact hc.2 (by simp [extendCoordinates, hl7])
  simp only [extendCoordinates, hk7, hl7, dite_true] at hc
  exact hne (Fin.ext (congrArg Fin.val (h t ⟨k, hk7⟩ ⟨l, hl7⟩ hk hl hc.1 hc.2) :))

/-- The arcs at a corner, counted over the ten types. -/
theorem arcSum_extendCoordinates (x : Fin n × Fin 7 → ℕ) (t : Fin n) {a b : Fin 4}
    (hab : b ≠ a) :
    arcSum (extendCoordinates x) (t, a) b = arcsAt x t a b := by
  have key : ∀ a b : Fin 4, b ≠ a → ∀ k : Fin 7, arcNumber (k.castLE (by norm_num)) a b =
      (if k = b.castLE (by norm_num) then 1 else 0) +
        if 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k) then 1 else 0 := by
    unfold discSide
    decide
  have hsum : ∀ F : Fin 10 → ℕ, ∑ k : Fin 10, F k =
      (∑ k : Fin 7, F (k.castLE (by norm_num))) + ∑ o : Fin 3, F (o.natAdd 7) :=
    fun F => Fin.sum_univ_add (a := 7) (b := 3) F
  rw [arcSum, hsum]
  simp only [extendCoordinates_castLE, extendCoordinates_natAdd, mul_zero, Finset.sum_const_zero,
    add_zero, key a b hab, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, arcsAt, Finset.sum_filter]

/-- The matching equations on the ten types. -/
theorem SatisfiesMatching.arcSum_eq {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (h : SatisfiesMatching G x) (t : Fin n) (a : Fin 4) (f : Fin n × Fin 4)
    (σ : Equiv.Perm (Fin 4)) (hf : G.pairing (t, a) = some (f, σ)) (b : Fin 4) :
    arcSum (extendCoordinates x) (t, a) b = arcSum (extendCoordinates x) f (σ b) := by
  by_cases hab : b = a
  · subst hab
    simp [arcSum, arcNumber, show σ b = f.2 from G.pairing_opposite _ _ _ hf]
  · have hne : σ b ≠ f.2 := fun e =>
      hab (σ.injective (e.trans (G.pairing_opposite _ _ _ hf).symm))
    rw [arcSum_extendCoordinates x t hab, show f = (f.1, f.2) from rfl,
      arcSum_extendCoordinates x f.1 hne]
    exact h t a f σ hf b hab

/-- **Normal coordinates are piece coordinates without octagons.** -/
theorem hasNormalCoordinates_iff_pieces {G : PartialGluing n} {S : Set G.space}
    {x : Fin n × Fin 7 → ℕ} : HasNormalCoordinates G S x ↔
      ∀ t, ∃ D : (Σ k : Fin 10, Fin (extendCoordinates x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
          {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p := by
  refine forall_congr' fun t => ?_
  let F : (Σ k : Fin 7, Fin (x (t, k))) → Σ k : Fin 10, Fin (extendCoordinates x (t, k)) :=
    fun p => ⟨p.1.castLE (by norm_num), p.2.cast (extendCoordinates_castLE x t p.1).symm⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨k, j⟩ ⟨k', j'⟩ e
      obtain rfl : k = k' := Fin.castLE_injective _ (Sigma.mk.inj_iff.1 e).1
      have e' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      simp only [Fin.ext_iff, Fin.val_cast] at e'
      exact congrArg (Sigma.mk k) (Fin.ext e')
    · rintro ⟨k, j⟩
      have hk : k.val < 7 := by
        by_contra hk
        exact absurd j.isLt (by simp [extendCoordinates, hk])
      have hj : j.val < x (t, ⟨k, hk⟩) := by
        simpa [extendCoordinates, hk] using j.isLt
      exact ⟨⟨⟨k, hk⟩, ⟨j, hj⟩⟩, rfl⟩
  have htype : ∀ p : Σ k : Fin 7, Fin (x (t, k)),
      IsPieceOfType (F p).1 = IsDiscSeparating (discSide p.1) := fun p => by
    rw [show discSide = separatedCorners from rfl]
    exact isPieceOfType_disc p.1
  let e := Equiv.ofBijective F hF
  constructor
  · rintro ⟨D, hD, hd, hS⟩
    refine ⟨fun q => D (e.symm q), fun q => ?_, fun q r hne => hd (e.symm.injective.ne hne),
      hS.trans (Set.iUnion_congr_of_surjective F hF.2 fun p => ?_)⟩
    · obtain ⟨p, rfl⟩ := hF.2 q
      dsimp only
      rw [htype, show e.symm (F p) = p from e.symm_apply_apply p]
      exact hD p
    · rw [show e.symm (F p) = p from e.symm_apply_apply p]
  · rintro ⟨D, hD, hd, hS⟩
    refine ⟨fun p => D (F p), fun p => htype p ▸ hD (F p), fun p q hne => hd (hF.1.ne hne),
      hS.trans (Set.iUnion_congr_of_surjective F hF.2 fun p => rfl).symm⟩

/-- A vector with a solution of the matching equations and at most one square type is that of a
surface. -/
theorem exists_hasNormalCoordinates {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (hm : SatisfiesMatching G x) (hs : HasOneSquareType x) :
    ∃ S : Set G.space, HasNormalCoordinates G S x := by
  obtain ⟨S, hS⟩ := exists_pieces_of_matching hs.isCompatible
    (octagons_extendCoordinates x) fun t a f σ hf b => hm.arcSum_eq t a f σ hf b
  exact ⟨S, hasNormalCoordinates_iff_pieces.2 hS⟩

/-- The numbers written determine the gluing and the coordinates. -/
theorem inputList_injective {m : ℕ} {G : PartialGluing n} {H : PartialGluing m}
    {x : Fin n × Fin 7 → ℕ} {y : Fin m × Fin 7 → ℕ} (h : inputList G x = inputList H y) :
    (⟨n, G, x⟩ : Σ k, PartialGluing k × (Fin k × Fin 7 → ℕ)) = ⟨m, H, y⟩ := by
  have hn : n = m := by simpa [inputList] using congrArg List.head? h
  subst hn
  have h' : ((List.finRange n).flatMap fun t => (List.finRange 4).flatMap fun a =>
        PartialGluing.faceEntry (G.pairing (t, a))) ++
      ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)) =
      ((List.finRange n).flatMap fun t => (List.finRange 4).flatMap fun a =>
        PartialGluing.faceEntry (H.pairing (t, a))) ++
      ((List.finRange n).flatMap fun t => List.ofFn fun k => y (t, k)) := by
    simpa [inputList] using h
  have e1 := readInput_cons G ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k))
  have e2 := readInput_cons H ((List.finRange n).flatMap fun t => List.ofFn fun k => y (t, k))
  rw [List.cons_append, h', ← List.cons_append, e2] at e1
  obtain ⟨eF, eC⟩ := Prod.mk.inj e1
  have hblock : ∀ {α : Type} {m : ℕ} (L : List (Fin n)) (u v : Fin n → Fin m → α),
      (L.flatMap fun t => List.ofFn (u t)) = (L.flatMap fun t => List.ofFn (v t)) →
        ∀ t ∈ L, ∀ k, u t k = v t k := by
    intro α m L u v
    induction L with
    | nil => simp
    | cons s L ih =>
      intro e t ht k
      rw [List.flatMap_cons, List.flatMap_cons] at e
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
      rcases List.mem_cons.1 ht with rfl | ht
      · exact congrFun (List.ofFn_inj.1 e₁) k
      · exact ih e₂ t ht k
  have hinj : Function.Injective (PartialGluing.faceEntry (n := n)) := by
    intro u v e
    match u, v with
    | none, none => rfl
    | none, some _ => exact absurd (List.cons.inj e).1 (by omega)
    | some _, none => exact absurd (List.cons.inj e).1 (by omega)
    | some ((t, a), σ), some ((t', a'), σ') =>
      obtain ⟨-, e⟩ := List.cons.inj e
      obtain ⟨ht, e⟩ := List.cons.inj e
      obtain ⟨ha, e⟩ := List.cons.inj e
      obtain rfl : σ = σ' := Equiv.ext fun c => Fin.ext (congrFun (List.ofFn_inj.1 e) c)
      obtain rfl : t = t' := Fin.ext ht
      obtain rfl : a = a' := Fin.ext ha
      rfl
  have hG : G.pairing = H.pairing := funext fun f =>
    hblock _ (fun t a => G.pairing (t, a)) (fun t a => H.pairing (t, a))
      (by simp only [List.ofFn_eq_map]; exact (List.map_injective_iff.2 hinj eF).symm) f.1
      (List.mem_finRange _) f.2
  obtain rfl : G = H := by
    obtain ⟨_, _, _, _⟩ := G
    obtain ⟨_, _, _, _⟩ := H
    simp only at hG
    simp [hG]
  have hx : x = y := funext fun p =>
    hblock _ (fun t k => x (t, k)) (fun t k => y (t, k)) eC.symm p.1 (List.mem_finRange _) p.2
  subst hx
  rfl

end NormalSurfaces
