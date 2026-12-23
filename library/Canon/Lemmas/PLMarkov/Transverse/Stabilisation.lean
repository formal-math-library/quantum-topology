/-
Positive Markov equivalence of braided polygonal links is a transverse Markov relation.
-/
import Canon.Braid.PositiveStabilisation
import Canon.Lemmas.PLMarkov.Transverse.SliverGeometry
import Canon.Lemmas.PLMarkov.Transverse.Steps

/-!
# The braids of transverse Markov moves

Rotations, subdivisions and slides between braided links do not change the conjugacy class of
the braid, and a sliver at a clear vertex is a positive stabilisation: the plane of the contact
structure at the vertex puts the incoming strand below the outgoing one.  A sliver after a vertex
is turned into one before it by the mirror image, which inverts the braid.

* `Braid.PosBraidsEquiv P P'`: the braided links `P` and `P'` have positive Markov equivalent
  braids.
* `Braid.posBraidsEquiv_tMarkovRel`: this is a transverse Markov relation.
-/

open Filter Set Topology PolyLink

namespace PolyLink

variable {n : ℕ}

/-- The reflection sends standard apexes to standard apexes. -/
theorem flipY_apexAt (η : ℝ) (p : R3) : flipY (apexAt η p) = apexAt η (flipY p) := by
  ext k
  fin_cases k <;> simp

/-- A sliver with two transverse triangles gives a braided link. -/
theorem Braided.update_stab {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}
    (hP : P.Braided) (h : IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l)
    (hAC : 0 < Knot.contactIncrement A C) (hCD : 0 < Knot.contactIncrement C D)
    (hDB : 0 < Knot.contactIncrement D B) :
    Braided (Function.update P i (A :: C :: D :: B :: l)) := by
  refine ⟨h.embedded₂, h.positive₂, fun e he => ?_⟩
  rcases (mem_edges_stab_right h.embedded h.isRotated h.ne_line h.free).1 he with
    rfl | rfl | rfl | ⟨he, -⟩
  exacts [hAC, hCD, hDB, hP.transverse e he]

end PolyLink

namespace Braid

variable {n : ℕ}

/-- The links `P` and `P'` are braided and their braids are positive Markov equivalent. -/
def PosBraidsEquiv (P P' : PolyLink n) : Prop :=
  P.Braided ∧ P'.Braided ∧ ∀ x y, Braids P x → Braids P' y → PositiveMarkovEquiv x y

/-- Conjugate labelled braids of braided links give positive Markov equivalent braids. -/
theorem LBraidsConjEquiv.posBraidsEquiv {P P' : PolyLink n} (h : LBraidsConjEquiv P P')
    (hP : P.Braided) (hP' : P'.Braided) : PosBraidsEquiv P P' := by
  refine ⟨hP, hP', fun x y hx hy => ?_⟩
  obtain ⟨a, ha⟩ := exists_lBraids hx.pos hP.embedded hP.positive
  obtain ⟨b, hb⟩ := exists_lBraids hy.pos hP'.embedded hP'.positive
  obtain rfl := hx.unique ha.braids
  obtain rfl := hy.unique hb.braids
  exact (h.2.2.2.2 a b ha hb).positiveMarkovEquiv

/-- A single stabilisation that raises the exponent sum gives positive Markov equivalent
braids. -/
theorem LBraidsStabEquiv.posBraidsEquiv {P P' : PolyLink n} (h : LBraidsStabEquiv P P')
    (hP : P.Braided) (hP' : P'.Braided)
    (he : ∀ x y, Braids P x → Braids P' y →
      Multiplicative.toAdd (BraidGroup.exponentSum y.1 y.2) =
        Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2) + 1) : PosBraidsEquiv P P' := by
  refine ⟨hP, hP', fun x y hx hy => ?_⟩
  obtain ⟨a, ha⟩ := exists_lBraids hx.pos hP.embedded hP.positive
  obtain ⟨b, hb⟩ := exists_lBraids hy.pos hP'.embedded hP'.positive
  have e := he x y hx hy
  obtain rfl := hx.unique ha.braids
  obtain rfl := hy.unique hb.braids
  exact (h.2.2.2.2 a b ha hb).positiveMarkovEquiv e

namespace PosBraidsEquiv

variable {P P' P'' : PolyLink n}

/-- The relation is symmetric. -/
theorem symm (h : PosBraidsEquiv P P') : PosBraidsEquiv P' P :=
  ⟨h.2.1, h.1, fun x y hx hy => Relation.EqvGen.symm _ _ (h.2.2 y x hy hx)⟩

/-- The relation is transitive: the link in the middle has a braid. -/
theorem trans (h : PosBraidsEquiv P P') (h' : PosBraidsEquiv P' P'') : PosBraidsEquiv P P'' := by
  refine ⟨h.1, h'.2.1, fun x y hx hy => ?_⟩
  obtain ⟨w, hw⟩ := exists_lBraids hx.pos h.2.1.embedded h.2.1.positive
  exact Relation.EqvGen.trans _ _ _ (h.2.2 x _ hx hw.braids) (h'.2.2 _ y hw.braids hy)

/-- **A sliver before a clear vertex is a positive stabilisation.** -/
theorem eventually_before {i : Fin n} {Y t u : R3} {l : List R3} (hP : P.Braided)
    (hrot : (P i).IsRotated (Y :: t :: l)) (hYt : Y 2 < t 2) (hclear : P.Clear t)
    (hu : IsRising t u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      PosBraidsEquiv P (Function.update P i (Y :: (sliverBefore η δ t u ++ t :: l))) := by
  obtain ⟨t', ht'⟩ := exists_mem_edges_of_mem (hrot.mem_iff.2 (by simp) : t ∈ P i)
  have hI := hP.transverse (Y, t) (mem_edges_of_isRotated hrot)
  have hI' := hP.transverse (t, t') ht'
  simp only [Knot.contactIncrement] at hI hI'
  have key := eventually_sliver (s := 1) hP.embedded hP.positive hrot ht' hu.1
    (by simpa using hu.2) (by simpa using sub_pos.2 hYt) (by simpa [cross2] using hI)
    (by simpa [cross2] using hI') hclear
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < Knot.contactIncrement Y (t - δ • u) := by
    have hc : Continuous fun δ : ℝ => Knot.contactIncrement Y (t - δ • u) := by
      simp only [Knot.contactIncrement, cross2]
      fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually_const_lt
      (by simpa [Knot.contactIncrement] using hI))
  filter_upwards [key, hc, self_mem_nhdsWithin] with δ hδ hYC (hδ0 : 0 < δ)
  filter_upwards [hδ, self_mem_nhdsWithin] with η ⟨hstab, he⟩ (hη : 0 < η)
  have hCt : cross2 (t - δ • u) t = δ * cross2 t u := by simp [cross2]; ring
  have hstd := pos_standardTooth (A := t - δ • u) (B := t)
    (by simp only [Knot.contactIncrement, hCt]; simp; nlinarith [hu.2])
    (hCt ▸ mul_neg_of_pos_of_neg hδ0 hu.1) hη (s := 0) (ℓ := 1 / 2) (t := 1) (by norm_num)
    (by norm_num)
  have hmid : AffineMap.lineMap (t - δ • u) t (1 / 2 : ℝ) = t - (δ / 2) • u := by
    rw [AffineMap.lineMap_apply_module]
    module
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hmid] at hstd
  simp only [sliverBefore, List.cons_append, List.nil_append]
  exact (LBraidsStabEquiv.of_isRightStab hstab).posBraidsEquiv hP
    (hP.update_stab hstab hYC hstd.2.1 hstd.2.2) fun x y hx hy => (he x y hx hy).1 rfl

/-- **A sliver after a clear vertex is a positive stabilisation.** -/
theorem eventually_after {i : Fin n} {t Y u : R3} {l : List R3} (hP : P.Braided)
    (hrot : (P i).IsRotated (t :: Y :: l)) (htY : t 2 < Y 2) (hclear : P.Clear t)
    (hu : IsRising t u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      PosBraidsEquiv P (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l))) := by
  have hI := hP.transverse (t, Y) (mem_edges_of_isRotated hrot)
  -- the edge before `t`
  obtain ⟨X, hX⟩ : ∃ X, (X, t) ∈ P.edges := by
    obtain ⟨w, hw⟩ := exists_mem_edges_of_mem
      ((isRotated_mirror hrot).mem_iff.2 (by simp) : flipY t ∈ mirror P i)
    exact ⟨flipY w, by simpa using mem_edges_mirror.1 hw⟩
  have hI' := hP.transverse (X, t) hX
  simp only [Knot.contactIncrement] at hI hI'
  have hmX : (flipY t, flipY X) ∈ (mirror P).edges := mem_edges_mirror.2 (by simpa using hX)
  have hclear' : (mirror P).Clear (flipY t) := by
    intro x hx hxP
    rw [mem_carrier_mirror] at hxP
    have h1 : flipY x ∈ needle t := by
      rw [needle, ← mem_segment_flipY_iff]
      rw [needle, flipY_apply_two] at hx
      convert hx using 2
      ext k
      fin_cases k <;> simp
    rw [← hclear _ h1 hxP, flipY_flipY]
  have key := eventually_sliver (s := -1) (u := -flipY u) hP.embedded.mirror hP.positive.mirror
    (isRotated_mirror hrot) hmX
    (by have := hu.1
        simp only [cross2, PiLp.neg_apply, flipY_apply_zero, flipY_apply_one] at this ⊢
        linarith)
    (by have := hu.2
        simp only [cross2, PiLp.neg_apply, flipY_apply_zero, flipY_apply_one,
          flipY_apply_two] at this ⊢
        linarith)
    (by simp only [flipY_apply_two]; linarith)
    (by simp only [cross2_flipY, flipY_apply_two, cross2_antisymm t Y]; linarith)
    (by simp only [cross2_flipY, flipY_apply_two, cross2_antisymm X t]; linarith)
    hclear'
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < Knot.contactIncrement (t + δ • u) Y := by
    have hc : Continuous fun δ : ℝ => Knot.contactIncrement (t + δ • u) Y := by
      simp only [Knot.contactIncrement, cross2]
      fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually_const_lt
      (by simpa [Knot.contactIncrement] using hI))
  filter_upwards [key, hc, self_mem_nhdsWithin] with δ hδ hCY (hδ0 : 0 < δ)
  filter_upwards [hδ, self_mem_nhdsWithin] with η ⟨hstab, he⟩ (hη : 0 < η)
  have e1 : flipY t - δ • -flipY u = flipY (t + δ • u) := by
    rw [map_add, map_smul]
    module
  have e2 : apexAt η (flipY t - (δ / 2) • -flipY u) = flipY (apexAt η (t + (δ / 2) • u)) := by
    rw [flipY_apexAt, map_add, map_smul]
    congr 1
    module
  rw [e1, e2] at hstab he
  have hmir : mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l))) =
      Function.update (mirror P) i (mirrorList
        (t :: apexAt η (t + (δ / 2) • u) :: (t + δ • u) :: Y :: l)) := by
    rw [mirror_update]
    rfl
  have hrotm : (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))).Rot
      (Function.update (mirror P) i (flipY Y :: flipY (t + δ • u) ::
        flipY (apexAt η (t + (δ / 2) • u)) :: flipY t :: mirrorList l)) := by
    rw [hmir]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      have h : mirrorList (t :: apexAt η (t + (δ / 2) • u) :: (t + δ • u) :: Y :: l) =
          mirrorList l ++ [flipY Y, flipY (t + δ • u),
            flipY (apexAt η (t + (δ / 2) • u)), flipY t] := by simp [mirrorList]
      rw [h]
      exact List.isRotated_append
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hst := LBraidsStabEquiv.of_isRightStab hstab
  have hemb : (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))).Embedded :=
    hstab.embedded₂.of_isRotated fun j => (hrotm j).symm
  have hpos : (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))).Positive :=
    hrotm.symm.positive hstab.positive₂
  have hcar : ∀ j, componentCarrier
      (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))) j = componentCarrier
      (Function.update (mirror P) i (flipY Y :: flipY (t + δ • u) ::
        flipY (apexAt η (t + (δ / 2) • u)) :: flipY t :: mirrorList l)) j :=
    componentCarrier_eq_of_rot hrotm
  have hstm : LBraidsStabEquiv (mirror P)
      (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))) :=
    ⟨hst.1, hst.2.1, hemb, hpos, fun x y hx hy =>
      hst.2.2.2.2 x y hx (hy.of_componentCarrier_eq hcar)⟩
  have hP' : PolyLink.Braided (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l))) := by
    refine ⟨embedded_mirror_iff.1 hemb, positive_mirror_iff.1 hpos, fun e he' => ?_⟩
    have hCt : cross2 t (t + δ • u) = δ * cross2 t u := by simp [cross2]; ring
    have hstd := pos_standardTooth (A := t) (B := t + δ • u)
      (by simp only [Knot.contactIncrement, hCt]; simp; nlinarith [hu.2])
      (hCt ▸ mul_neg_of_pos_of_neg hδ0 hu.1) hη (s := 0) (ℓ := 1 / 2) (t := 1) (by norm_num)
      (by norm_num)
    have hmid : AffineMap.lineMap t (t + δ • u) (1 / 2 : ℝ) = t + (δ / 2) • u := by
      rw [AffineMap.lineMap_apply_module]
      module
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hmid] at hstd
    have hm : (flipY e.2, flipY e.1) ∈
        (mirror (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))).edges :=
      mem_edges_mirror.2 (by simpa using he')
    rw [hrotm.edges_eq, mem_edges_stab_right hstab.embedded hstab.isRotated hstab.ne_line
      hstab.free] at hm
    simp only [Prod.mk.injEq, flipY.injective.eq_iff] at hm
    rcases hm with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨hm, -⟩
    · rw [h1, h2]; exact hCY
    · rw [h1, h2]; exact hstd.2.2
    · rw [h1, h2]; exact hstd.2.1
    · exact hP.transverse e (by simpa using mem_edges_mirror.1 hm)
  refine (LBraidsStabEquiv.of_mirror hstm).posBraidsEquiv hP hP' fun x y hx hy => ?_
  obtain ⟨a, ha⟩ := exists_lBraids hx.pos hP.embedded hP.positive
  obtain ⟨b, hb⟩ := exists_lBraids hy.pos hP'.embedded hP'.positive
  obtain rfl := hx.unique ha.braids
  obtain rfl := hy.unique hb.braids
  have h := (he _ _ (ha.mirror hP.embedded).braids
    ((hb.mirror hP'.embedded).of_componentCarrier_eq hcar).braids).2 rfl
  simp only [BraidGroup.toAdd_exponentSum_inv] at h
  linarith

end PosBraidsEquiv

/-- **Positive Markov equivalence of the braids of braided polygonal links is a transverse
Markov relation.** -/
theorem posBraidsEquiv_tMarkovRel : TMarkovRel (PosBraidsEquiv (n := n)) where
  refl {P} hP := ⟨hP, hP, fun x y hx hy => by
    rw [hx.unique hy]
    exact Relation.EqvGen.refl _⟩
  symm := PosBraidsEquiv.symm
  trans := PosBraidsEquiv.trans
  rot {P P'} hP h := (LBraidsConjEquiv.of_rot hP.embedded hP.positive h).posBraidsEquiv hP
    (h.braided hP)
  subdiv {P P'} hP h := by
    refine (LBraidsConjEquiv.of_subdiv hP.embedded hP.positive h).posBraidsEquiv hP ?_
    obtain ⟨i, A, B, C, l, hrot, hC, rfl⟩ := h
    have hc := LBraidsConjEquiv.of_subdiv hP.embedded hP.positive ⟨i, A, B, C, l, hrot, hC, rfl⟩
    refine ⟨hc.2.2.1, hc.2.2.2.1, fun e he => ?_⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    have hI := hP.transverse (A, B) (mem_edges_of_isRotated hrot)
    have hline : A + s • (B - A) = AffineMap.lineMap A B s := by
      rw [AffineMap.lineMap_apply_module]
      module
    rw [hline] at he
    rcases (mem_edges_insert hP.embedded hrot _).1 he with rfl | rfl | ⟨he, -⟩
    · have h1 := contactIncrement_lineMap_lineMap A B 0 s
      rw [AffineMap.lineMap_apply_zero] at h1
      rw [h1]
      exact mul_pos (by linarith) hI
    · have h1 := contactIncrement_lineMap_lineMap A B s 1
      rw [AffineMap.lineMap_apply_one] at h1
      rw [h1]
      exact mul_pos (by linarith) hI
    · exact hP.transverse e he
  slide {P P'} hP hP' h :=
    (LBraidsConjEquiv.of_slideStep hP.embedded hP.positive hP'.positive h).posBraidsEquiv hP hP'
  stabBefore := PosBraidsEquiv.eventually_before
  stabAfter := PosBraidsEquiv.eventually_after

end Braid
