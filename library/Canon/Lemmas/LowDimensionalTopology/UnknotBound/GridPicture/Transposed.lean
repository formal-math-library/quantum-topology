/-
Plane diagrams with the two coordinates exchanged and seen from the other side.
-/
import Canon.Lemmas.Diagram.MoveMirror
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Knot.SmoothAmbientIsotopic

/-!
# The transposed diagram

The half turn of space about the diagonal of the plane exchanges the two coordinates and reverses
the heights.  Its effect on a plane diagram is to exchange the coordinates and to change every
crossing.  It takes plane isotopic diagrams to plane isotopic ones and Reidemeister steps to
Reidemeister steps, so every bound on moves of columns gives one on moves of rows.

* `LowDimensionalTopology.transposed`: the transposed diagram.
* `LowDimensionalTopology.planeIsotopic_transposed`, `LowDimensionalTopology.reidemeisterStep_transposed`: the
  transposed diagrams are related in the same way.
* `LowDimensionalTopology.crossingNumber_transposed`: the number of crossings is the same.
-/

open Set Diagram Diagram.PlaneDiagram

open scoped Manifold ContDiff

namespace LowDimensionalTopology

/-- The reflection of the plane in its diagonal. -/
noncomputable def planeSwap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

/-- The coordinates of a reflected point. -/
theorem planeSwap_apply (x : EuclideanSpace ℝ (Fin 2)) : planeSwap x = !₂[x 1, x 0] := by
  ext i
  fin_cases i <;> simp [planeSwap, LinearIsometryEquiv.piLpCongrLeft_apply]

variable {n : ℕ}

/-- A diagram with the coordinates exchanged and every crossing changed. -/
noncomputable def transposed (D : PlaneDiagram n) : PlaneDiagram n :=
  (D.mapDiffeo planeSwap.toContinuousLinearEquiv.toDiffeomorph).mirror

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The curves of the transposed diagram. -/
theorem transposed_apply (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    transposed D i t = planeSwap (D i t) := rfl

/-- Branches meet in the transposed diagram exactly where they meet in the diagram. -/
theorem transposed_apply_eq_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} :
    transposed D i s = transposed D j t ↔ D i s = D j t :=
  planeSwap.injective.eq_iff

/-- A branch is over in the transposed diagram exactly if it is under in the diagram. -/
theorem transposed_isOver_iff (D : PlaneDiagram n) (i : Fin n) (s : ℝ) :
    (transposed D).IsOver i s ↔
      (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ ¬ D.IsOver i s :=
  and_congr_left fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => transposed_apply_eq_iff D

/-- The transposed diagram has as many crossings. -/
theorem crossingNumber_transposed (D : PlaneDiagram n) :
    (transposed D).crossingNumber = D.crossingNumber := by
  have h : (transposed D).crossings = planeSwap '' D.crossings := by
    ext p
    constructor
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      exact ⟨D i s, ⟨i, j, s, t, rfl, (transposed_apply_eq_iff D).1 (h2.trans h1.symm), hne⟩, h1⟩
    · rintro ⟨q, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
      exact ⟨i, j, s, t, congrArg planeSwap h1, congrArg planeSwap h2, hne⟩
  rw [PlaneDiagram.crossingNumber, PlaneDiagram.crossingNumber, h,
    ncard_image_of_injective _ planeSwap.injective]

/-- A point of the closed or open disc is reflected to one of the reflected disc. -/
theorem planeSwap_mem_iff (x c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (planeSwap x ∈ Metric.closedBall (planeSwap c) r ↔ x ∈ Metric.closedBall c r) ∧
      (planeSwap x ∈ Metric.ball (planeSwap c) r ↔ x ∈ Metric.ball c r) := by
  simp only [Metric.mem_closedBall, Metric.mem_ball, planeSwap.dist_map, and_self]

variable {C O : Fin n → ℝ → Prop}

/-- Diagrams that differ in a disc are transposed to such diagrams. -/
theorem changedInDisc_transposed (h : ChangedInDisc D D' c r C O) :
    ChangedInDisc (transposed D) (transposed D') (planeSwap c) r C O := by
  obtain ⟨hout, hD, hD'⟩ := h
  refine ⟨fun j u hu => ?_,
    ⟨fun j u => (planeSwap_mem_iff _ _ _).1.trans (hD.1 j u),
      fun j u => (planeSwap_mem_iff _ _ _).2.trans (hD.2 j u)⟩,
    ⟨fun j u => (planeSwap_mem_iff _ _ _).1.trans (hD'.1 j u),
      fun j u => (planeSwap_mem_iff _ _ _).2.trans (hD'.2 j u)⟩⟩
  obtain ⟨e, eo⟩ := hout j u hu
  refine ⟨congrArg planeSwap e, ?_⟩
  rw [transposed_isOver_iff, transposed_isOver_iff, eo]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, t, hk, hne⟩
    have : ¬ O k t := fun hO => hu ((hD'.2 j u).1 (hk ▸ (hD'.2 k t).2 hO))
    exact ⟨k, t, by rw [← e, hk, (hout k t this).1], hne⟩
  · rintro ⟨k, t, hk, hne⟩
    have : ¬ O k t := fun hO => hu ((hD.2 j u).1 (hk ▸ (hD.2 k t).2 hO))
    exact ⟨k, t, by rw [e, hk, (hout k t this).1], hne⟩

/-- The double points of an arc are those of the transposed arc. -/
theorem arcSelfMeet_transposed (D : PlaneDiagram n) (i : Fin n) (a b : ℝ) :
    (transposed D).arcSelfMeet i a b = D.arcSelfMeet i a b := by
  ext p
  simp only [arcSelfMeet, mem_ofPred_eq, transposed_apply_eq_iff]

/-- The meeting points of two arcs are those of the transposed arcs. -/
theorem arcMeet_transposed (D : PlaneDiagram n) (i j : Fin n) (a b a' b' : ℝ) :
    (transposed D).arcMeet i a b j a' b' = D.arcMeet i a b j a' b' := by
  ext p
  simp only [arcMeet, mem_ofPred_eq, transposed_apply_eq_iff]

/-- A first move is transposed to a first move. -/
theorem addsKink_transposed {i : Fin n} {a b s t : ℝ} (h : AddsKink D D' c r i a b s t) :
    AddsKink (transposed D) (transposed D') (planeSwap c) r i a b s t :=
  ⟨changedInDisc_transposed h.1, by rw [arcSelfMeet_transposed, h.2.1],
      by rw [arcSelfMeet_transposed, h.2.2]⟩

/-- In the transposed diagram the lower branch passes over. -/
theorem transposed_isOver_of_isOver {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver j t) : (transposed D).IsOver i s :=
  (transposed_isOver_iff D i s).2 ⟨⟨j, t, h, hne⟩, fun hi => (D.isOver_xor h hne).1 hi ho⟩

/-- A second move is transposed to a second move, with the arcs exchanged. -/
theorem exists_addsBigon_transposed {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) : ∃ p' q',
      AddsBigon (transposed D) (transposed D') (planeSwap c) r j i a' b' a b p' q' := by
  obtain ⟨hch, hi, hj, hij, hi', hj', hij', hpq, hop, hoq⟩ := h
  have hp : p ∈ D'.arcMeet i a b j a' b' := by rw [hij']; exact mem_insert _ _
  have hq : q ∈ D'.arcMeet i a b j a' b' := by rw [hij']; exact mem_insert_of_mem _ rfl
  -- the two points of a meeting are two points of the circles
  have hne : ∀ x ∈ D'.arcMeet i a b j a' b', ¬ SameParam j i x.2 x.1 := by
    rintro x ⟨h1, h2, -⟩ ⟨rfl, k, hk⟩
    have : (x.1, x.2) ∈ D.arcMeet j a b j a' b' := by
      refine ⟨h1, h2, ?_⟩
      rw [show x.2 = x.1 + k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith,
        (Function.Periodic.zsmul (D.periodic j) k)]
    rw [hij] at this
    exact this
  -- they are met by the second arc at two parameters
  have hne₂ : p.2 ≠ q.2 := fun e => by
    have : (p.1, q.1) ∈ D'.arcSelfMeet i a b :=
      ⟨hp.1, hq.1, hpq, by rw [hp.2.2, hq.2.2, e]⟩
    rw [hi'] at this
    exact this
  have over : ∀ x ∈ D'.arcMeet i a b j a' b', D'.IsOver i x.1 →
      (transposed D').IsOver j x.2 := fun x hx ho =>
    transposed_isOver_of_isOver hx.2.2.symm (hne x hx) ho
  have hch' := changedInDisc_transposed hch
  simp only [or_comm (a := OnArc i a b _ _), or_comm (a := InArc i a b _ _)] at hch'
  have hmeet : (transposed D').arcMeet j a' b' i a b = {p.swap, q.swap} := by
    ext x
    rw [arcMeet_transposed, ← x.swap_swap, swap_mem_arcMeet_iff, hij']
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor <;> rintro (e | e) <;> simp_all [Prod.ext_iff]
  rcases hne₂.lt_or_gt with g | g
  · exact ⟨p.swap, q.swap, hch', by rw [arcSelfMeet_transposed, hj],
      by rw [arcSelfMeet_transposed, hi],
      by
        rw [arcMeet_transposed]
        refine eq_empty_of_forall_notMem fun x hx => ?_
        rw [← x.swap_swap, swap_mem_arcMeet_iff, hij] at hx
        exact hx,
      by rw [arcSelfMeet_transposed, hj'], by rw [arcSelfMeet_transposed, hi'], hmeet, g,
      over p hp hop, over q hq hoq⟩
  · exact ⟨q.swap, p.swap, hch', by rw [arcSelfMeet_transposed, hj],
      by rw [arcSelfMeet_transposed, hi],
      by
        rw [arcMeet_transposed]
        refine eq_empty_of_forall_notMem fun x hx => ?_
        rw [← x.swap_swap, swap_mem_arcMeet_iff, hij] at hx
        exact hx,
      by rw [arcSelfMeet_transposed, hj'], by rw [arcSelfMeet_transposed, hi'],
      by rw [hmeet, pair_comm], g, over q hq hoq, over p hp hop⟩

/-- A third move is transposed to a third move. -/
theorem isOmega3_transposed {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (transposed D).IsOmega3 (transposed D') := by
  obtain ⟨hout, hD, hD', hrest⟩ := h
  let g := planeSwap.toContinuousLinearEquiv.toDiffeomorph
  have key : ∀ {E : PlaneDiagram n} {x y z : ℝ × ℝ},
      E.IsTriangle c r i j k a b a' b' a'' b'' x y z →
      (E.mapDiffeo g).IsTriangle (planeSwap c) r i j k a b a' b' a'' b'' x y z := by
    intro E x y z hE
    obtain ⟨hm, s1, s2, s3, m1, m2, m3, o⟩ := hE
    have es : ∀ l u v, (E.mapDiffeo g).arcSelfMeet l u v = E.arcSelfMeet l u v := fun l u v => by
      ext p
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        planeSwap.injective.eq_iff
    have em : ∀ l m u v u' v',
        (E.mapDiffeo g).arcMeet l u v m u' v' = E.arcMeet l u v m u' v' := fun l m u v u' v' => by
      ext p
      exact and_congr_right fun _ => and_congr_right fun _ => planeSwap.injective.eq_iff
    exact ⟨⟨fun l u => (planeSwap_mem_iff _ _ _).1.trans (hm.1 l u),
      fun l u => (planeSwap_mem_iff _ _ _).2.trans (hm.2 l u)⟩,
      by rw [es, s1], by rw [es, s2], by rw [es, s3], by rw [em, m1], by rw [em, m2],
      by rw [em, m3], o⟩
  have h' : SlidesTriangle (D.mapDiffeo g) (D'.mapDiffeo g) (planeSwap c) r i j k a b a' b' a'' b''
      x y z x' y' z' :=
    ⟨fun l u h1 h2 h3 => ⟨congrArg planeSwap (hout l u h1 h2 h3).1, (hout l u h1 h2 h3).2⟩,
      key hD, key hD', hrest⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h'.mirror⟩

/-- Diagrams that differ by a move are transposed to such diagrams. -/
theorem isReidemeisterMove_transposed (h : D.IsReidemeisterMove D') :
    (transposed D).IsReidemeisterMove (transposed D') := by
  rcases h with h | h | h
  · refine Or.inl ?_
    rcases h with ⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩
    · exact Or.inl ⟨_, _, _, _, _, _, _, addsKink_transposed h⟩
    · exact Or.inr ⟨_, _, _, _, _, _, _, addsKink_transposed h⟩
  · refine Or.inr (Or.inl ?_)
    rcases h with ⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩
    · obtain ⟨p', q', h'⟩ := exists_addsBigon_transposed h
      exact Or.inl ⟨_, _, _, _, _, _, _, _, _, _, h'⟩
    · obtain ⟨p', q', h'⟩ := exists_addsBigon_transposed h
      exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, h'⟩
  · obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
    exact Or.inr (Or.inr (isOmega3_transposed h))

/-- The conjugate of a smooth family of diffeomorphisms by the reflection. -/
theorem smoothAmbientIsotopic_planeSwap {X : Type*} {f f' : X → EuclideanSpace ℝ (Fin 2)}
    (h : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f f') :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeSwap ∘ f) (planeSwap ∘ f') := by
  obtain ⟨ψ, hψ, h0, h1⟩ := Knot.smoothAmbientIsotopic_iff.1 h
  let g := planeSwap.toContinuousLinearEquiv.toDiffeomorph
  refine Knot.smoothAmbientIsotopic_iff.2 ⟨fun u => (g.symm.trans (ψ u)).trans g, ?_, ?_, ?_⟩
  · exact g.contMDiff.comp (hψ.comp (contMDiff_fst.prodMk (g.symm.contMDiff.comp contMDiff_snd)))
  · ext1 x
    simp [h0]
  · funext x
    simp only [Function.comp_apply, Diffeomorph.coe_trans, ← h1]
    show g (ψ 1 (g.symm (g (f x)))) = _
    rw [g.symm_apply_apply]
    rfl

/-- Plane isotopic diagrams are transposed to plane isotopic ones. -/
theorem planeIsotopic_transposed (h : D.PlaneIsotopic D') :
    (transposed D).PlaneIsotopic (transposed D') := by
  obtain ⟨σ, φ, hφ, hamb, hov⟩ := h
  refine ⟨σ, φ, hφ, smoothAmbientIsotopic_planeSwap hamb, fun i s => ?_⟩
  obtain ⟨ψ, -, -, h1⟩ := Knot.smoothAmbientIsotopic_iff.1 hamb
  have hcur : ∀ i s, D' i s = ψ 1 (D (σ i) (φ i s)) := fun i s => (congrFun h1 (i, s)).symm
  show (transposed D').IsOver i s ↔
    (transposed D).IsOver (σ i) (φ i s)
  rw [transposed_isOver_iff, transposed_isOver_iff, hov i s]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, t, ht, hne⟩
    rw [hcur, hcur] at ht
    refine ⟨σ j, φ j t, (ψ 1).injective ht, ?_⟩
    rintro ⟨e, m, hm⟩
    obtain rfl := σ.injective e
    refine hne ⟨rfl, m, ?_⟩
    have : φ i s = φ i (t + m * (2 * Real.pi)) := by rw [(hφ i).add_int_mul]; linarith
    linarith [(hφ i).strictMono.injective this]
  · rintro ⟨j, t, ht, hne⟩
    obtain ⟨t', rfl⟩ := (hφ (σ.symm j)).surjective t
    refine ⟨σ.symm j, t', by rw [hcur, hcur, Equiv.apply_symm_apply, ht], ?_⟩
    rintro ⟨rfl, m, hm⟩
    refine hne ⟨σ.apply_symm_apply j, m, ?_⟩
    rw [show s = t' + m * (2 * Real.pi) by linarith, (hφ _).add_int_mul]
    ring

/-- A Reidemeister step is transposed to a Reidemeister step. -/
theorem reidemeisterStep_transposed (h : D.ReidemeisterStep D') :
    (transposed D).ReidemeisterStep (transposed D') := by
  obtain ⟨E, E', h1, h2, h3⟩ := h
  exact ⟨_, _, planeIsotopic_transposed h1, isReidemeisterMove_transposed h2,
    planeIsotopic_transposed h3⟩

end LowDimensionalTopology
