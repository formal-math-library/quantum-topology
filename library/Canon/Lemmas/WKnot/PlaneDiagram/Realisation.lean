import Canon.Lemmas.Checks.GaussDiagram.SingularLongKnots
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.GaussDiagram.Formula.RegularShear
import Canon.Lemmas.WKnot.PlaneDiagram.Classification
import Canon.Lemmas.WKnot.PlaneDiagram.SpaceRose

/-!
# Long v-knot diagrams with a given Gauss diagram

Every Gauss diagram on a long line is the Gauss diagram of a long v-knot diagram in the plane.  So
the Gauss diagrams are the long v-knot diagrams up to the homotopies that keep the real crossings.

## Main results

* `WKnot.PlaneDiagram.exists_hasGaussDiagram`: every Gauss diagram occurs.
* `WKnot.PlaneDiagram.exists_equiv_longGaussDiagram`: the classification.
-/

open Set Diagram Knot
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace WKnot

/-- An arrow has only two ends. -/
theorem eq_of_arrowOf_eq {ι : Type*} {x y z : ι ⊕ ι} (hy : arrowOf x = arrowOf y)
    (hz : arrowOf x = arrowOf z) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    obtain rfl : a = b := hy <;> obtain rfl : a = c := hz
  all_goals first | rfl | exact absurd rfl hxy | exact absurd rfl hxz

variable (G : LongGaussDiagram)

namespace LongGaussDiagram

attribute [local instance 2000] instBEqOfDecidableEq

/-- The place of a letter in the word of a Gauss diagram, counted in half steps.  The head of an
arrow is moved by half a step if the sign requires it. -/
def node : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → ℕ
  | .inl a => 2 * G.word.idxOf (.inl a)
  | .inr a => 2 * G.word.idxOf (.inr a) +
      if a.2 = 1 ↔ G.word.idxOf (.inl a) < G.word.idxOf (.inr a) then 0 else 1

variable {G}

/-- The half steps keep the order of the letters. -/
theorem node_lt {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)} (h : G.word.idxOf x < G.word.idxOf y) :
    G.node x < G.node y := by
  rcases x with a | a <;> rcases y with b | b <;> simp only [node] <;> (try split_ifs) <;> omega

/-- Different letters have different places. -/
theorem node_injOn {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)} (hx : x ∈ G.word) (h : G.node x = G.node y) :
    x = y := by
  rcases lt_trichotomy (G.word.idxOf x) (G.word.idxOf y) with h1 | h1 | h1
  exacts [absurd h (node_lt h1).ne, (List.idxOf_inj hx).1 h1, absurd h (node_lt h1).ne']

/-- The places of the letters increase along the word. -/
theorem pairwise_node_lt : G.word.Pairwise fun x y => G.node x < G.node y :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => node_lt (by
    rwa [G.valid_word.nodup.idxOf_getElem, G.valid_word.nodup.idxOf_getElem])

/-- The places of the letters are bounded. -/
theorem node_lt_of_mem {x : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)} (hx : x ∈ G.word) :
    G.node x < 2 * G.word.length + 2 := by
  have h := List.idxOf_lt_length_iff.2 hx
  rcases x with a | a <;> simp only [node] <;> (try split_ifs) <;> omega

variable (G)

/-- Some singular long knot has the arrows of a Gauss diagram as its double points.  There its
velocities are horizontal, and they turn as the signs of the arrows say. -/
theorem exists_singularLongKnot : ∃ (k : ℕ) (K : SingularLongKnot k), ∀ a ∈ tails G.word,
    K.toFun (G.node (.inl a) / 2) = K.toFun (G.node (.inr a) / 2) ∧
      deriv K.toFun (G.node (.inl a) / 2) 2 = 0 ∧ deriv K.toFun (G.node (.inr a) / 2) 2 = 0 ∧
        0 < ((a.2 : ℤ) : ℝ) * planeDet (vertProj (deriv K.toFun (G.node (.inl a) / 2)))
          (vertProj (deriv K.toFun (G.node (.inr a) / 2))) := by
  classical
  -- the heights of the passages
  let c (t : ℝ) : ℝ := if h : ∃ x ∈ G.word, (G.node x / 2 : ℝ) = t then ((arrowOf h.choose).1 : ℝ)
    else -1 - t
  have hinj {x y} (hx : x ∈ G.word) (h : (G.node x / 2 : ℝ) = G.node y / 2) : x = y :=
    node_injOn hx (by exact_mod_cast (div_left_inj' (two_ne_zero' ℝ)).1 h)
  have hc (x) (hx : x ∈ G.word) : c (G.node x / 2) = (arrowOf x).1 := by
    have h : ∃ y ∈ G.word, (G.node y / 2 : ℝ) = G.node x / 2 := ⟨x, hx, rfl⟩
    simp only [c, dif_pos h]
    rw [hinj h.choose_spec.1 h.choose_spec.2]
  have hc' (t) (h : ¬ ∃ x ∈ G.word, (G.node x / 2 : ℝ) = t) : c t = -1 - t := by
    simp only [c, dif_neg h]
  obtain ⟨f, hf, hd, hline, hdouble, hflat, hsign⟩ := LongRose.exists_curve G.word.length c
  have harrow {x} (hx : x ∈ G.word) : arrowOf x ∈ tails G.word :=
    G.valid_word.mem_arrows_iff.1 (arrowOf_mem_arrows hx)
  -- the double points are the arrows
  have hpair (t t') (htt : t ≠ t') : f t = f t' ↔ ∃ x ∈ G.word, ∃ y ∈ G.word,
      t = (G.node x : ℝ) / 2 ∧ t' = (G.node y : ℝ) / 2 ∧ arrowOf x = arrowOf y := by
    rw [hdouble t t' htt]
    constructor
    · rintro ⟨k, hk, k', hk', rfl, rfl, h⟩
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have hk0' : (0 : ℝ) ≤ k' := k'.cast_nonneg
      by_cases h1 : ∃ x ∈ G.word, (G.node x / 2 : ℝ) = k / 2 <;>
        by_cases h2 : ∃ x ∈ G.word, (G.node x / 2 : ℝ) = k' / 2
      · obtain ⟨x, hx, hxk⟩ := h1
        obtain ⟨y, hy, hyk⟩ := h2
        rw [← hxk, ← hyk, hc x hx, hc y hy, Nat.cast_inj] at h
        exact ⟨x, hx, y, hy, hxk.symm, hyk.symm,
          G.fst_injOn_tails_word _ (harrow hx) _ (harrow hy) h⟩
      · obtain ⟨x, hx, hxk⟩ := h1
        rw [← hxk, hc x hx, hc' _ h2] at h
        linarith [((arrowOf x).1.cast_nonneg : (0 : ℝ) ≤ _)]
      · obtain ⟨y, hy, hyk⟩ := h2
        rw [← hyk, hc y hy, hc' _ h1] at h
        linarith [((arrowOf y).1.cast_nonneg : (0 : ℝ) ≤ _)]
      · rw [hc' _ h1, hc' _ h2] at h
        exact absurd (by linarith) htt
    · rintro ⟨x, hx, y, hy, rfl, rfl, h⟩
      exact ⟨_, node_lt_of_mem hx, _, node_lt_of_mem hy, rfl, rfl, by rw [hc x hx, hc y hy, h]⟩
  have hli (x) (hx : x ∈ G.word) (y) (hy : y ∈ G.word) (hxy : G.node x < G.node y) :
      LinearIndependent ℝ ![deriv f (G.node x / 2), deriv f (G.node y / 2)] := by
    have h1 := hsign _ (node_lt_of_mem hx) _ (node_lt_of_mem hy) hxy
    have h2 := linearIndependent_of_planeDet_ne_zero (right_ne_zero_of_mul h1.ne')
    refine LinearIndependent.of_comp vertProjL.toLinearMap ?_
    convert h2 using 1
    funext i
    fin_cases i <;> rfl
  have htwo (t t') (htt : t ≠ t') (h : f t = f t') : Manifold.IsDoublePoint 𝓘(ℝ, ℝ) f (f t) := by
    obtain ⟨x, hx, y, hy, rfl, rfl, hxy⟩ := (hpair t t' htt).1 h
    refine (Manifold.isDoublePoint_real_iff _ _).2 ⟨_, _, htt, ?_, ?_⟩
    · refine Set.Subset.antisymm (fun r hr => ?_) ?_
      · rcases eq_or_ne r (G.node x / 2) with h1 | h1
        · exact Or.inl h1
        obtain ⟨x', hx', y', hy', rfl, h2, h3⟩ := (hpair r _ h1).1 hr
        obtain rfl := hinj hx h2
        exact Or.inr (congrArg (fun z => (G.node z / 2 : ℝ)) (eq_of_arrowOf_eq h3.symm hxy
          (fun e => h1 (by rw [e])) fun e => htt (by rw [e])))
      · rintro r (rfl | rfl)
        exacts [rfl, h.symm]
    · rcases lt_trichotomy (G.node x) (G.node y) with h1 | h1 | h1
      · exact hli x hx y hy h1
      · exact absurd (by rw [h1]) htt
      · exact LinearIndependent.pair_symm_iff.1 (hli y hy x hx h1)
  obtain ⟨k, K, rfl⟩ := (Checks.SingularLongKnots.exists_toFun_eq_iff f).2 ⟨hf, hd, hline, htwo⟩
  refine ⟨k, K, fun a ha => ?_⟩
  have hl : Sum.inl a ∈ G.word := mem_tails.1 ha
  have hr : Sum.inr a ∈ G.word := G.valid_word.inr_mem_iff.2 hl
  refine ⟨(hpair _ _ fun h => by simpa using hinj hl h).2 ⟨_, hl, _, hr, rfl, rfl, rfl⟩,
    hflat _ (node_lt_of_mem hl), hflat _ (node_lt_of_mem hr), ?_⟩
  have hpow (p q s : ℕ) : (-1 : ℝ) ^ (2 * p + (2 * q + s)) = (-1) ^ s := by
    rw [show 2 * p + (2 * q + s) = 2 * (p + q) + s by ring, pow_add, pow_mul]
    norm_num
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rcases lt_trichotomy (G.word.idxOf (.inl a)) (G.word.idxOf (.inr a)) with h | h | h
  · have h1 := hsign _ (node_lt_of_mem hl) _ (node_lt_of_mem hr) (node_lt h)
    rw [show G.node (.inl a) + G.node (.inr a) = 2 * G.word.idxOf (.inl a) +
      (2 * G.word.idxOf (.inr a) + if a.2 = 1 ↔ G.word.idxOf (.inl a) < G.word.idxOf (.inr a) then 0
        else 1) from rfl, hpow] at h1
    rcases Int.units_eq_one_or a.2 with h2 | h2
    · simpa only [h2, h, iff_true, if_true, pow_zero, Units.val_one, Int.cast_one] using h1
    · simpa only [h2, h, iff_true, if_neg hne.symm, pow_one, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one] using h1
  · simpa using (List.idxOf_inj hl).1 h
  · have h1 := hsign _ (node_lt_of_mem hr) _ (node_lt_of_mem hl) (node_lt h)
    rw [add_comm, show G.node (.inl a) + G.node (.inr a) = 2 * G.word.idxOf (.inl a) +
      (2 * G.word.idxOf (.inr a) + if a.2 = 1 ↔ G.word.idxOf (.inl a) < G.word.idxOf (.inr a) then 0
        else 1) from rfl, hpow, planeDet_swap] at h1
    rcases Int.units_eq_one_or a.2 with h2 | h2
    · simpa [h2, h.not_gt] using h1
    · simpa [h2, h.not_gt] using h1

end LongGaussDiagram

namespace PlaneDiagram

/-- The plane as the complex numbers. -/
def toComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The coordinates are the real and the imaginary part. -/
theorem toComplex_apply (x : EuclideanSpace ℝ (Fin 2)) : toComplex x = x 0 + x 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- The determinant of two vectors of the plane. -/
theorem conj_toComplex_mul (x y : EuclideanSpace ℝ (Fin 2)) :
    (conj (toComplex x) * toComplex y).im = planeDet x y := by
  simp [toComplex_apply, planeDet]
  ring

/-- **Every Gauss diagram occurs.** -/
theorem exists_hasGaussDiagram : ∃ D : PlaneDiagram, D.HasGaussDiagram G := by
  classical
  obtain ⟨k, K, hK⟩ := G.exists_singularLongKnot
  obtain ⟨v, hv, h1, h2, h3⟩ := K.exists_regular_shear
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      (vertProjL.comp (RegularProjection.shear v 1))
  have hP (t : ℝ) : deriv (fun t => P (K.toFun t)) t = P (deriv K.toFun t) :=
    (P.hasFDerivAt.comp_hasDerivAt t (K.contDiff'.differentiable (by simp) t).hasDerivAt).deriv
  let r (a : ℕ × ℤˣ) : ℝ × ℝ := (G.node (.inl a) / 2, G.node (.inr a) / 2)
  have hnode {x y} (hx : x ∈ G.word) (h : (G.node x / 2 : ℝ) = G.node y / 2) : x = y :=
    LongGaussDiagram.node_injOn hx (by exact_mod_cast (div_left_inj' (two_ne_zero' ℝ)).1 h)
  let D : PlaneDiagram :=
    { curve := fun t => P (K.toFun t)
      contDiff := P.contDiff.comp K.contDiff'
      deriv_ne_zero := fun t h => h1 t (toComplex.injective (by
        rw [hP] at h
        exact h.trans (map_zero _).symm))
      eq_line := by
        obtain ⟨R, hR⟩ := K.eq_line'
        refine ⟨R, fun t ht => ?_⟩
        rw [hR t ht]
        change toComplex (vertProj (RegularProjection.shear v 1 (LongKnot.line t))) = t
        rw [shear_line, toComplex_apply]
        simp [vertProj, LongKnot.line]
      transverse := fun s t hst h => by
        rw [hP, hP]
        exact (conj_toComplex_mul _ _).trans_ne (planeDet_ne_zero_of_linearIndependent
          (h2 s t hst (toComplex.injective h)))
      eq_or_eq := fun r s t h h' => h3 r s t (toComplex.injective h) (toComplex.injective h')
      real := (tails G.word).toFinset.image r
      ne_of_mem := fun x hx h => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        simpa using hnode (mem_tails.1 (List.mem_toFinset.1 ha)) h
      curve_eq := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact congrArg P (hK a (List.mem_toFinset.1 ha)).1
      swap_notMem := fun x hx h => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h
        simpa using hnode (mem_tails.1 (List.mem_toFinset.1 hb)) (congrArg Prod.fst h) }
  let f (a : ℕ × ℤˣ) : (ℝ × ℝ) × ℤˣ := (r a, a.2)
  have hf {a} (ha : a ∈ tails G.word) : D.IsSigned (f a) := by
    obtain ⟨-, h4, h5, h6⟩ := hK a ha
    refine ⟨Finset.mem_image_of_mem r (List.mem_toFinset.2 ha), ?_⟩
    have h7 (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) : P w = toComplex (vertProj w) := by
      change toComplex (vertProj (RegularProjection.shear v 1 w)) = _
      rw [RegularProjection.shear_apply, hw, zero_smul, smul_zero, sub_zero]
    change 0 < ((a.2 : ℤ) : ℝ) * (conj (deriv (fun t => P (K.toFun t)) (G.node (.inl a) / 2)) *
      deriv (fun t => P (K.toFun t)) (G.node (.inr a) / 2)).im
    rwa [hP, hP, h7 _ h4, h7 _ h5, conj_toComplex_mul]
  refine ⟨D, G.word.map (Sum.map f f), ?_, fun x => ?_, ?_⟩
  · rw [List.map_map, List.pairwise_map]
    refine LongGaussDiagram.pairwise_node_lt.imp fun {x y} h => ?_
    have h4 : (G.node x / 2 : ℝ) < G.node y / 2 := by
      have : (G.node x : ℝ) < G.node y := by exact_mod_cast h
      linarith
    rcases x with a | a <;> rcases y with b | b <;> exact h4
  · rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h4 := hf (G.valid_word.mem_arrows_iff.1 (arrowOf_mem_arrows hy))
      rcases y with a | a <;> exact h4
    · intro hx
      obtain ⟨a, ha, h4⟩ := Finset.mem_image.1 hx.1
      have ha' := List.mem_toFinset.1 ha
      have h5 := IsSigned.eq (hf ha') hx h4
      rcases x with b | b
      · exact ⟨.inl a, mem_tails.1 ha', congrArg Sum.inl h5⟩
      · exact ⟨.inr a, G.valid_word.inr_mem_iff.2 (mem_tails.1 ha'), congrArg Sum.inr h5⟩
  · rw [LongGaussDiagram.ofWord_map f (fun _ => rfl) _ fun a ha b hb h => ?_, G.ofWord_word]
    have h4 := hnode (mem_tails.1 (G.valid_word.mem_arrows_iff.1 ha))
      (congrArg (fun x : (ℝ × ℝ) × ℤˣ => x.1.1) h)
    exact Sum.inl_injective h4

/-- **Long v-knot diagrams and Gauss diagrams.**  The Gauss diagrams on a long line are the long
v-knot diagrams up to the homotopies that keep the real crossings, among them the planar isotopies,
the virtual Reidemeister moves and the mixed move. -/
theorem exists_equiv_longGaussDiagram : ∃ e : Quot VirtuallyHomotopic ≃ LongGaussDiagram,
    ∀ D : PlaneDiagram, D.HasGaussDiagram (e (Quot.mk _ D)) := by
  choose g hg using fun D : PlaneDiagram => D.existsUnique_hasGaussDiagram.exists
  have hg' {D : PlaneDiagram} {G} (h : D.HasGaussDiagram G) : g D = G :=
    D.existsUnique_hasGaussDiagram.unique (hg D) h
  refine ⟨Equiv.ofBijective
    (Quot.lift g fun D D' h => (hg' (D := D') (h.hasGaussDiagram (hg D))).symm)
    ⟨?_, fun G => ?_⟩, hg⟩
  · rintro ⟨D⟩ ⟨D'⟩ (h : g D = g D')
    exact Quot.sound (virtuallyHomotopic_of_hasGaussDiagram (hg D) (h ▸ hg D'))
  · obtain ⟨D, hD⟩ := exists_hasGaussDiagram G
    exact ⟨Quot.mk _ D, hg' hD⟩

end PlaneDiagram

end WKnot
