import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces

/-!
# Links that differ by a saddle over a disc

Two links agree outside an open disc over which each has two arcs without crossings, the arcs of
the second joining the entry of either arc of the first to the exit of the other. Outside, runs of
one are runs of the other, and a code with the edges so rejoined has a drawing on the second.

## Main definitions

* `Link.IsSplice`.

## Main results

* `Link.IsSplice.exists_run`, `Link.IsSplice.exists_drawing`.
-/

noncomputable section

open Set Function

namespace Canon.Link

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Outside the open disc the links have the same points and directions; over the closed disc the
first is the arcs `A₁` from `e₁` to `x₁` and `A₂` from `e₂` to `x₂`, the second `B₁` from `e₁` to
`x₂` and `B₂` from `e₂` to `x₁`, all within the open disc but for their ends. -/
structure IsSplice (L K : Link) (centre : ℝ × ℝ) (radius : ℝ)
    (e₁ x₁ e₂ x₂ : EuclideanSpace ℝ (Fin 3))
    (A₁ A₂ B₁ B₂ : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The same points outside. -/
  same : L.image \ cylinderOver (openRoundDisc centre radius) =
    K.image \ cylinderOver (openRoundDisc centre radius)
  /-- The same directions outside. -/
  dir : ∀ i u k v, L.shadow i u ∉ openRoundDisc centre radius → K.curve k v = L.curve i u →
    ∃ c : ℝ, 0 < c ∧ deriv (L.curve i) u = c • deriv (K.curve k) v
  /-- The first arc of the first link. -/
  arcA₁ : L.IsArc e₁ x₁ A₁
  /-- The second arc of the first link. -/
  arcA₂ : L.IsArc e₂ x₂ A₂
  /-- The first arc of the second link. -/
  arcB₁ : K.IsArc e₁ x₂ B₁
  /-- The second arc of the second link. -/
  arcB₂ : K.IsArc e₂ x₁ B₂
  /-- All of the first link over the closed disc. -/
  interA : L.image ∩ cylinderOver (roundDisc centre radius) = A₁ ∪ A₂
  /-- All of the second link over the closed disc. -/
  interB : K.image ∩ cylinderOver (roundDisc centre radius) = B₁ ∪ B₂
  /-- The arcs of the first link are disjoint. -/
  disjA : Disjoint A₁ A₂
  /-- The arcs of the second link are disjoint. -/
  disjB : Disjoint B₁ B₂
  /-- The first arc runs inside. -/
  innerA₁ : ∀ y ∈ A₁, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e₁ ∨ y = x₁
  /-- So does the second. -/
  innerA₂ : ∀ y ∈ A₂, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e₂ ∨ y = x₂
  /-- So does the first of the other link. -/
  innerB₁ : ∀ y ∈ B₁, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e₁ ∨ y = x₂
  /-- So does its second. -/
  innerB₂ : ∀ y ∈ B₂, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e₂ ∨ y = x₁
  /-- The entries are on the rim. -/
  entry_out : e₁ ∉ cylinderOver (openRoundDisc centre radius) ∧
    e₂ ∉ cylinderOver (openRoundDisc centre radius)
  /-- So are the exits. -/
  exit_out : x₁ ∉ cylinderOver (openRoundDisc centre radius) ∧
    x₂ ∉ cylinderOver (openRoundDisc centre radius)

/-- No point of an arc is a double point. -/
theorem IsArc.not_isDoublePoint {L : Link} {p q : R3} {P : Set R3} (h : L.IsArc p q P)
    {i : Fin L.numComponents} {u : ℝ} (hu : L.curve i u ∈ P) : ¬ L.IsDoublePoint (i, u) := by
  obtain ⟨j, s, t, -, -, -, -, rfl, hclear⟩ := h
  obtain ⟨v, hv, he⟩ := hu
  exact fun hd => hclear v hv ((isDoublePoint_iff_of_curve_eq he).2 hd)

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ} {e₁ x₁ e₂ x₂ : R3} {A₁ A₂ B₁ B₂ : Set R3}

namespace IsSplice

variable (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂)
include h

/-- The two arcs of a splice may be named the other way round. -/
theorem symm : IsSplice L K centre radius e₂ x₂ e₁ x₁ A₂ A₁ B₂ B₁ :=
  ⟨h.same, h.dir, h.arcA₂, h.arcA₁, h.arcB₂, h.arcB₁, h.interA.trans (union_comm _ _),
    h.interB.trans (union_comm _ _), h.disjA.symm, h.disjB.symm, h.innerA₂, h.innerA₁, h.innerB₂,
    h.innerB₁, ⟨h.entry_out.2, h.entry_out.1⟩, ⟨h.exit_out.2, h.exit_out.1⟩⟩

omit h in
/-- The open disc is in the closed one. -/
theorem cylinder_mono : cylinderOver (openRoundDisc centre radius) ⊆
    cylinderOver (roundDisc centre radius) := fun y hy => by
  simp only [cylinderOver, openRoundDisc, roundDisc, mem_ofPred_eq] at hy ⊢
  exact hy.le

/-- The first link has no double point over the closed disc. -/
theorem not_isDoublePoint {i : Fin L.numComponents} {u : ℝ}
    (hu : L.curve i u ∈ cylinderOver (roundDisc centre radius)) : ¬ L.IsDoublePoint (i, u) :=
  (h.interA.subset ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩).elim h.arcA₁.not_isDoublePoint
    h.arcA₂.not_isDoublePoint

/-- Nor has the second. -/
theorem not_isDoublePoint' {i : Fin K.numComponents} {u : ℝ}
    (hu : K.curve i u ∈ cylinderOver (roundDisc centre radius)) : ¬ K.IsDoublePoint (i, u) :=
  (h.interB.subset ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩).elim h.arcB₁.not_isDoublePoint
    h.arcB₂.not_isDoublePoint

/-- A run of the first link outside the open disc is one of the second. -/
theorem exists_run {i : Fin L.numComponents} {p q : ℝ} (hpq : p < q)
    (hclear : ∀ u ∈ Ioo p q, ¬ L.IsDoublePoint (i, u))
    (hout : ∀ u ∈ Icc p q, L.curve i u ∉ cylinderOver (openRoundDisc centre radius)) :
    K.IsRun (L.curve i p) (L.curve i q) (L.curve i '' Icc p q) :=
  IsRun.transfer (U := openRoundDisc centre radius) h.same h.dir
    ⟨i, p, q, hpq, rfl, rfl, rfl, hclear⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hout u hu)

/-- A point of the first link over the open disc is inside one of its arcs. -/
theorem mem_arc {y : R3} (hy : y ∈ L.image)
    (hin : y ∈ cylinderOver (openRoundDisc centre radius)) :
    (y ∈ A₁ ∧ y ≠ e₁ ∧ y ≠ x₁) ∨ (y ∈ A₂ ∧ y ≠ e₂ ∧ y ≠ x₂) :=
  (h.interA.subset ⟨hy, cylinder_mono hin⟩).imp
    (fun e => ⟨e, fun e' => h.entry_out.1 (e' ▸ hin), fun e' => h.exit_out.1 (e' ▸ hin)⟩)
    fun e => ⟨e, fun e' => h.entry_out.2 (e' ▸ hin), fun e' => h.exit_out.2 (e' ▸ hin)⟩

end IsSplice

open LinkDiagram in
/-- A code with the crossings of a drawing of the first link is drawn on the second, at the same
points, once runs and loops of the second join them as its edges and free circles do and cover
the points of the first outside the disc and both arcs of the second. -/
theorem IsSplice.exists_drawing (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂)
    (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L) (D' : LinkDiagram)
    (ι : Fin D'.numCrossings ≃ Fin D.numCrossings)
    (hι : ∀ c, D'.isPositive c = D.isPositive (ι c))
    (Q : Fin D'.numCrossings × Bool → Set (EuclideanSpace ℝ (Fin 3)))
    (hrun : ∀ c b, ∃ c' b', D'.edge (c, D'.outSlot c b) = (c', D'.inSlot c' b') ∧
      K.IsRun (L.curve (V.strand (ι c, b)).1 (V.strand (ι c, b)).2)
        (L.curve (V.strand (ι c', b')).1 (V.strand (ι c', b')).2) (Q (c, b)))
    (g : Fin D'.numFreeCircles → EuclideanSpace ℝ (Fin 3))
    (P : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (hloop : ∀ n, K.IsRun (g n) (g n) (P n))
    (hg : ∀ n i u, K.curve i u = g n → ¬ K.IsDoublePoint (i, u))
    (hne : ∀ n n', g n' ∈ P n → n' = n)
    (hcover : (L.image \ cylinderOver (openRoundDisc centre radius)) ∪ B₁ ∪ B₂ ⊆
      (⋃ x, Q x) ∪ ⋃ n, P n) :
    ∃ W : D'.Drawing K,
      (∀ x : Fin D'.numCrossings × Bool, K.curve (W.strand x).1 (W.strand x).2 =
        L.curve (V.strand (ι x.1, x.2)).1 (V.strand (ι x.1, x.2)).2) ∧
      ∀ n, ∀ p : Fin K.numComponents × ℝ, K.curve p.1 p.2 ∈ P n → W.LiesOn (.inr n) p := by
  set U := openRoundDisc centre radius
  let pt : Fin D'.numCrossings × Bool → R3 := fun x =>
    L.curve (V.strand (ι x.1, x.2)).1 (V.strand (ι x.1, x.2)).2
  have hout : ∀ x, pt x ∉ cylinderOver (roundDisc centre radius) := fun x hx =>
    h.not_isDoublePoint hx ((V.mem_range _).1 ⟨_, rfl⟩).2
  have houtU : ∀ x, pt x ∉ cylinderOver U := fun x hx => hout x (cylinder_mono hx)
  have hmem : ∀ x, pt x ∈ K.image := fun x =>
    (h.same.subset ⟨mem_iUnion.2 ⟨_, _, rfl⟩, houtU x⟩).1
  have hinj : Injective pt := fun x y e => by
    have := V.injective (L.eq_of_sameParam_of_mem ((V.mem_range _).1 ⟨_, rfl⟩).1
      ((V.mem_range _).1 ⟨_, rfl⟩).1 (L.eq_imp _ _ _ _ e))
    exact Prod.ext (ι.injective (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  have hdbl : ∀ k v, K.IsDoublePoint (k, v) ↔ ∃ x, K.curve k v = pt x := by
    intro k v
    constructor
    · intro hd
      have hkv : K.curve k v ∉ cylinderOver U := fun hin =>
        h.not_isDoublePoint' (cylinder_mono hin) hd
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 (h.same.superset ⟨mem_iUnion.2 ⟨k, v, rfl⟩, hkv⟩).1
      have hdL := (isDoublePoint_iff_of_diff_eq (U := U) h.same
        (show L.curve i u ∉ cylinderOver U from hu ▸ hkv) hu.symm).1 hd
      obtain ⟨z, hz⟩ := V.exists_strand_of_isDoublePoint hdL
      exact ⟨(ι.symm z.1, z.2), by simp only [pt, Equiv.apply_symm_apply, hz, hu]⟩
    · rintro ⟨x, hx⟩
      exact (isDoublePoint_iff_of_diff_eq (U := U) h.same
        (show L.curve _ _ ∉ cylinderOver U from houtU x) hx).2 ((V.mem_range _).1 ⟨_, rfl⟩).2
  have hmeets : ∀ c, ((pt (c, true)) 0, (pt (c, true)) 1) =
      ((pt (c, false)) 0, (pt (c, false)) 1) := fun c => V.meets (ι c)
  have hpos : ∀ c i u j v, K.curve i u = pt (c, true) → K.curve j v = pt (c, false) →
      (D'.isPositive c = true ↔
        0 < planeCross (deriv (K.shadow i) u) (deriv (K.shadow j) v)) := by
    intro c i u j v hu hv
    have hsd : ∀ (M : Link) i u, deriv (M.shadow i) u =
        ((deriv (M.curve i) u) 0, (deriv (M.curve i) u) 1) := fun M i u => by
      have hd := ((M.smooth i).differentiable (by simp) u).hasDerivAt
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)).deriv
    obtain ⟨a, ha, ea⟩ := h.dir _ _ i u (houtU (c, true)) hu
    obtain ⟨b, hb, eb⟩ := h.dir _ _ j v (houtU (c, false)) hv
    rw [hι, V.positive, hsd, hsd, hsd, hsd, ea, eb]
    simp only [planeCross, PiLp.smul_apply, smul_eq_mul]
    constructor <;> intro hp
    · exact pos_of_mul_pos_right
        (by linarith : 0 < a * b * ((deriv (K.curve i) u) 0 * (deriv (K.curve j) v) 1 -
          (deriv (K.curve i) u) 1 * (deriv (K.curve j) v) 0)) (by positivity)
    · nlinarith [mul_pos (mul_pos ha hb) hp]
  have hpt : ∀ n x, pt x ∉ P n := by
    intro n x hx
    obtain ⟨i, s, t, hst, hs, ht, hP, hclear⟩ := hloop n
    rw [← hP] at hx
    obtain ⟨u, hu, he⟩ := hx
    have hd := (hdbl i u).2 ⟨x, he⟩
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · exact hg n i _ hs hd
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · exact hg n i _ ht hd
    exact hclear u ⟨h1, h2⟩ hd
  have hcov : K.image ⊆ (⋃ x, Q x) ∪ ⋃ n, P n := fun y hy => by
    by_cases hin : y ∈ cylinderOver U
    · rcases h.interB.subset ⟨hy, cylinder_mono hin⟩ with e | e
      exacts [hcover (Or.inl (Or.inr e)), hcover (Or.inr e)]
    · exact hcover (Or.inl (Or.inl ⟨(h.same.superset ⟨hy, hin⟩).1, hin⟩))
  obtain ⟨W, hW, hWg⟩ := exists_drawing_of_runs D' hK pt hmem hinj hdbl hmeets
    (fun c => V.higher (ι c)) hpos Q hrun g P hloop hpt hne hcov
  refine ⟨W, hW, fun n p hp => ?_⟩
  obtain ⟨i, s, t, -, hs, -, hP, -⟩ := hloop n
  obtain ⟨v, hv⟩ := hWg n
  rw [← hP] at hp
  obtain ⟨u, -, hu⟩ := hp
  show p.1 = (W.freeCircle n).1
  rw [← (K.eq_imp _ _ _ _ hu).1]
  exact (K.eq_imp _ _ _ _ (hs.trans hv.symm)).1

end Canon.Link
