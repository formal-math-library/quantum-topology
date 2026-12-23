/-
The curve parallel to a curve of a pants pattern, pushed into one of its two pairs of pants.
-/
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.ClosedRun
import Canon.Lemmas.Surface.NormalCurve.Loop
import Canon.Lemmas.Surface.NormalCurve.ReverseSystem
import Canon.Lemmas.Surface.NormalRealisation.Exists
import Canon.Lemmas.Surface.PantsPattern.CornerCycle

/-!
# The push-off of a curve of a pants pattern

Let a closed oriented surface be triangulated by the pattern `Q` of a pants decomposition
(`Surface.PantsPattern`), with one vertex on each curve.  Five corners of triangles of a pair of
pants `p` meet at the vertex on the curve at its port `j`; the first and the last are the two
corners of the hole triangle `j` at the ends of the loop.  The *push-off* of the curve into `p`
is the simple closed curve which passes the three corners in between and closes up through the
hole triangle, between the loop and the far corner: it is parallel to the curve, and it meets
each of the four arcs of `p` which end at the port `j` once and no other edge.

This file builds the push-off as a curve in normal position, cut by the edges into four pieces.

## Main definitions

* `Surface.PantsPattern.pushOffCorners`: the corner numbers of the push-off.
* `Surface.PantsPattern.pushOffNumbers`: its numbers of points on the edges.

## Main results

* `Surface.PantsPattern.pushOffNumbers_side`: the numbers of points on the edges come from the
  corner numbers.
* `Surface.PantsPattern.exists_pushOff`: the push-off as a normal curve system of one curve, its
  four pieces, and the curve as a parametrised simple closed curve of the closed surface which
  misses the vertices.
-/

open scoped Manifold ContDiff
open Set Sum TopologicalSpace

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*}

/-! ### The corner numbers -/

/-- The corner numbers, in a pair of pants of the colour `c`, of the push-off of the boundary
curve at the port `j`: one arc around each of the three corners at the port between the two
corners of the hole triangle `j`, and one arc around the far corner of the hole triangle `j`. -/
def localPushOff (c : Bool) (j : Fin 3) (t : Bool ⊕ Fin 3) (k : Fin 3) : ℕ :=
  if (t, k) = localCorner c j 1 ∨ (t, k) = localCorner c j 2 ∨ (t, k) = localCorner c j 3 ∨
    (t, k) = (inr j, 0) then 1 else 0

/-- The push-off has one arc around each of the three middle corners at the port, one around the
far corner of the hole triangle, and none around the two corners of the hole triangle at the
port. -/
theorem localPushOff_localCorner :
    ∀ (c : Bool) (j : Fin 3),
      localPushOff c j (localCorner c j 0).1 (localCorner c j 0).2 = 0 ∧
      localPushOff c j (localCorner c j 1).1 (localCorner c j 1).2 = 1 ∧
      localPushOff c j (localCorner c j 2).1 (localCorner c j 2).2 = 1 ∧
      localPushOff c j (localCorner c j 3).1 (localCorner c j 3).2 = 1 ∧
      localPushOff c j (localCorner c j 4).1 (localCorner c j 4).2 = 0 ∧
      localPushOff c j (inr j) 0 = 1 := by
  decide

/-- The push-off meets each of the four arcs of the pair of pants which end at the port `j`
once, and neither the two other arcs nor the boundary curves. -/
theorem localPushOff_add :
    ∀ (c : Bool) (j : Fin 3) (t : Bool ⊕ Fin 3) (k : Fin 3),
      localPushOff c j t k + localPushOff c j t (k + 1) =
        Sum.elim (fun _ => 0) (fun x : Fin 3 × Bool => if x.1 ≠ j + 1 then 1 else 0)
          (localSide c t k) := by
  decide

open Classical in
/-- The corner numbers of the *push-off* of the curve at the port `j` of the pair of pants `p`
into `p`: one arc around each of the three corners of `p` at the vertex on this curve which lie
between the two corners of the hole triangle `j`, one arc around the far corner of the hole
triangle `j`, and no other arc. -/
noncomputable def pushOffCorners (Q : PantsPattern P Γ) (p : P) (j : Fin 3)
    (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) : ℕ :=
  if f.1 = p then localPushOff (Q.colour p) j f.2 k else 0

open Classical in
/-- The numbers of points on the edges of the push-off of the curve at the port `j` of the pair
of pants `p` into `p`: one point on each of the four arcs of `p` with an end at the port `j`,
none on the other arcs and on the loops. -/
noncomputable def pushOffNumbers (p : P) (j : Fin 3) : Γ ⊕ P × Fin 3 × Bool → ℤ
  | .inl _ => 0
  | .inr (q, l, _) => if q = p ∧ l ≠ j + 1 then 1 else 0

variable (Q : PantsPattern P Γ)

/-- The corner numbers of the push-off at the five corners of its pair of pants at its port. -/
theorem pushOffCorners_portCorner (p : P) (j : Fin 3) (i : Fin 5) :
    Q.pushOffCorners p j (Q.portCorner p j i).1 (Q.portCorner p j i).2 =
      localPushOff (Q.colour p) j (localCorner (Q.colour p) j i).1
        (localCorner (Q.colour p) j i).2 :=
  if_pos rfl

/-- A corner carries an arc of the push-off exactly when it is one of the three middle corners
of the pair of pants at the port, or the far corner of the hole triangle. -/
theorem pushOffCorners_eq_ite (p : P) (j : Fin 3) (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.pushOffCorners p j f k =
      open Classical in
      if (f, k) = Q.portCorner p j 1 ∨ (f, k) = Q.portCorner p j 2 ∨ (f, k) = Q.portCorner p j 3 ∨
        (f, k) = ((p, inr j), 0) then 1 else 0 := by
  classical
  obtain ⟨p', t⟩ := f
  have key : ∀ (u : Bool ⊕ Fin 3) (l : Fin 3),
      (((p', t), k) : (P × (Bool ⊕ Fin 3)) × Fin 3) = ((p, u), l) ↔ p' = p ∧ (t, k) = (u, l) := by
    intro u l
    simp only [Prod.mk.injEq]
    tauto
  unfold pushOffCorners localPushOff portCorner
  simp only [key]
  by_cases hp : p' = p
  · simp only [hp, true_and, if_true]
  · simp only [hp, false_and, or_self, if_false]

/-- **The numbers of points of the push-off on the edges come from its corner numbers.** -/
theorem pushOffNumbers_side (p : P) (j : Fin 3) (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    pushOffNumbers p j (Q.side f k) =
      (Q.pushOffCorners p j f k : ℤ) + Q.pushOffCorners p j f (k + 1) := by
  classical
  obtain ⟨p', t⟩ := f
  rw [side_eq]
  by_cases hp : p' = p
  · subst hp
    have h := localPushOff_add (Q.colour p') j t k
    simp only [pushOffCorners, if_true]
    rw [← Nat.cast_add, h]
    rcases localSide (Q.colour p') t k with j' | ⟨l, b⟩
    · rfl
    · simp [pushOffNumbers]
  · simp only [pushOffCorners, hp, if_false]
    rcases localSide (Q.colour p') t k with j' | ⟨l, b⟩
    · rfl
    · simp [pushOffNumbers, hp]

/-! ### The curve -/

variable {Q}
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The push-off of a curve of a pants pattern.**  Let `T` be a triangulation of the oriented
surface `S` without boundary by closed triangles with the sides of the pants pattern `Q`, and
`lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  For
every pair of pants `p` and port `j` there is a closed curve `β` of `U` in normal position
which meets each of the four arcs of `p` with an end at the port `j` once and no other edge.
The edges cut it into four pieces: the first goes around the corner at the port `j` of the front
or back triangle whose sides run in the order of the colour of `p`, the second around the far
corner of the hole triangle `j - 1`, the third around the corner at the port `j` of the other
one of the front and back triangles, and the fourth through the hole triangle `j`, from its
third to its first side, around its far corner.  Seen in `S`, the curve is a parametrised
smooth simple closed curve which misses the vertices. -/
theorem exists_pushOff [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hT : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) (p : P) (j : Fin 3) :
    ∃ (β : ℝ → U) (t : ℤ → ℝ) (f : ℤ → P × (Bool ⊕ Fin 3)) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsNormalSystem (fun _ : Fin 1 => β) ∧
      (∀ e, pushOffNumbers p j e = ((range β ∩ lam.edgeSet e).ncard : ℤ)) ∧
      lam.IsCutStructure β 4 t f a b y ∧
      (f 0 = (p, inl (Q.colour p)) ∧ a 0 = j ∧ b 0 = j + 2) ∧
      (f 1 = (p, inr (j - 1)) ∧ a 1 = 0 ∧ b 1 = 2) ∧
      (f 2 = (p, inl (!Q.colour p)) ∧ a 2 = -j ∧ b 2 = -j + 2) ∧
      (f 3 = (p, inr j) ∧ a 3 = 2 ∧ b 3 = 0) ∧
      Skein.KCF.IsLoop (𝓡∂ 2) (fun s => (β s : S)) ∧ ∀ s, (β s : S) ∉ V := by
  classical
  have hside : lam.side = Q.side := hT.side_eq.trans hQ
  have hb : ∀ g l, ¬ IsBoundarySide lam.side g l := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    Equiv.ext fun c => by rw [cornerPerm_apply, cornerPerm_apply, hside]
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun x => (Skein.isInteriorPoint_opens_iff x).2 BoundarylessManifold.isInteriorPoint⟩
  have hx : ∀ g l, pushOffNumbers p j (lam.side g l) =
      (Q.pushOffCorners p j g l : ℤ) + Q.pushOffCorners p j g (l + 1) := fun g l => by
    rw [hside]
    exact Q.pushOffNumbers_side p j g l
  obtain ⟨C, hC⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hT.isSmooth
    (Q.pushOffCorners p j) hx
  -- the three middle corners at the port are a closed run
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := localPushOff_localCorner (Q.colour p) j
  have h1 := Q.cornerPerm_portCorner_castSucc p j 0
  have h2 := Q.cornerPerm_portCorner_castSucc p j 1
  have h3 := Q.cornerPerm_portCorner_castSucc p j 2
  have h4 := Q.cornerPerm_portCorner_castSucc p j 3
  have hinv : (cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1) = Q.portCorner p j 0 := by
    rw [hσ, Equiv.Perm.inv_eq_iff_eq]
    exact h1.symm
  have hp1 : (cornerPerm lam.sideLeTwo hb ^ 1) (Q.portCorner p j 1) = Q.portCorner p j 2 := by
    rw [hσ, pow_one]
    exact h2
  have hp2 : (cornerPerm lam.sideLeTwo hb ^ 2) (Q.portCorner p j 1) = Q.portCorner p j 3 := by
    rw [hσ, pow_succ, pow_one, Equiv.Perm.mul_apply]
    exact (congrArg _ h2).trans h3
  have hp3 : (cornerPerm lam.sideLeTwo hb ^ 3) (Q.portCorner p j 1) = Q.portCorner p j 4 := by
    rw [pow_succ', Equiv.Perm.mul_apply, hp2, hσ]
    exact h4
  have hpos : ∀ i < 3, 0 < Q.pushOffCorners p j
      ((cornerPerm lam.sideLeTwo hb ^ i) (Q.portCorner p j 1)).1
      ((cornerPerm lam.sideLeTwo hb ^ i) (Q.portCorner p j 1)).2 := by
    intro i hi
    interval_cases i
    · rw [pow_zero, Equiv.Perm.one_apply, pushOffCorners_portCorner, l1]
      exact one_pos
    · rw [hp1, pushOffCorners_portCorner, l2]
      exact one_pos
    · rw [hp2, pushOffCorners_portCorner, l3]
      exact one_pos
  have hleft : Q.pushOffCorners p j ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).1
      ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).2 = 0 := by
    rw [hinv, pushOffCorners_portCorner, l0]
  have hright : Q.pushOffCorners p j ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).2 + 1) = 0 := by
    rw [hinv]
    exact (Q.pushOffCorners_portCorner p j 4).trans l4
  have hclose : (cornerPerm lam.sideLeTwo hb ^ 3) (Q.portCorner p j 1) =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).1,
        ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).2 + 1) := by
    rw [hp3, hinv]
    rfl
  have hfar : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle (Q.portCorner p j 1)
      (((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).1,
        ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).2 + 2) := by
    rw [hinv, hσ, Q.sameCycle_cornerPerm_iff, Q.vert_portCorner]
    intro h
    have h' : Q.curve p j = Q.curve p (j + 1) := h
    have hj : ∀ l : Fin 3, l ≠ l + 1 := by decide
    exact hj j (Q.curve_injective rfl h').2
  obtain ⟨n, γ, i₀, ε, t, f, a, b, y, k₀, hγ, -, hε, hcut, hfa, hb2, hb3, hk₀, ⟨-, -, -, -, hnum⟩,
    -⟩ := hC.exists_closedRun hT.isSmooth hb hx (by norm_num) hpos hleft hright hclose hfar
  -- the corner numbers of the closed run are those of the push-off
  have hrun : ∀ g l, closedRunCorners (cornerPerm lam.sideLeTwo hb) (Q.portCorner p j 1) 3 g l =
      Q.pushOffCorners p j g l := by
    intro g l
    have hiff : ((∃ i < 3, (cornerPerm lam.sideLeTwo hb ^ i) (Q.portCorner p j 1) = (g, l)) ∨
        (g, l) = (((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).1,
          ((cornerPerm lam.sideLeTwo hb)⁻¹ (Q.portCorner p j 1)).2 + 2)) ↔
        ((g, l) = Q.portCorner p j 1 ∨ (g, l) = Q.portCorner p j 2 ∨ (g, l) = Q.portCorner p j 3 ∨
          (g, l) = ((p, inr j), 0)) := by
      have hapex : (((Q.portCorner p j 0).1, (Q.portCorner p j 0).2 + 2) :
          (P × (Bool ⊕ Fin 3)) × Fin 3) = ((p, inr j), 0) := by
        change ((p, inr j), (1 : Fin 3) + 2) = _
        rfl
      rw [hinv, hapex]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · interval_cases i
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl (hp1.symm.trans h).symm)
          · exact Or.inr (Or.inr (Or.inl (hp2.symm.trans h).symm))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inl ⟨0, by norm_num, h.symm⟩
        · exact Or.inl ⟨1, by norm_num, hp1.trans h.symm⟩
        · exact Or.inl ⟨2, by norm_num, hp2.trans h.symm⟩
        · exact Or.inr h
    rw [Q.pushOffCorners_eq_ite, closedRunCorners]
    by_cases hA : (g, l) = Q.portCorner p j 1 ∨ (g, l) = Q.portCorner p j 2 ∨
        (g, l) = Q.portCorner p j 3 ∨ (g, l) = ((p, inr j), 0)
    · rw [if_pos hA, if_pos (hiff.2 hA)]
    · rw [if_neg hA, if_neg fun h => hA (hiff.1 h)]
  have hk₀' : ∀ e, k₀ e = pushOffNumbers p j e := by
    intro e
    obtain ⟨g, l, rfl⟩ := lam.side_surjective e
    rw [hk₀, hx, hrun, hrun]
  -- the curve, run in the direction of its cut structure
  have hβ : lam.IsNormalSystem fun _ : Fin 1 => fun s => γ i₀ (ε * s) :=
    (hγ.comp_injective (ι := fun _ : Fin 1 => i₀) fun a b _ => Subsingleton.elim a b).comp_equiv_mul
      (Equiv.refl (Fin 1)) fun _ => hε
  have hf0 := hfa 0 (by norm_num)
  have hf1 := hfa 1 (by norm_num)
  have hf2 := hfa 2 (by norm_num)
  have hf3 := hfa 3 (by norm_num)
  rw [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero] at hf0
  rw [hp1, Nat.cast_one] at hf1
  rw [hp2, Nat.cast_ofNat] at hf2
  rw [hp3, Nat.cast_ofNat] at hf3
  have hb0 := hb2 0 (by norm_num)
  have hb1 := hb2 1 (by norm_num)
  have hb2' := hb2 2 (by norm_num)
  rw [Nat.cast_zero] at hb0
  rw [Nat.cast_one] at hb1
  rw [Nat.cast_ofNat] at hb2' hb3
  refine ⟨fun s => γ i₀ (ε * s), t, f, a, b, y, hβ, fun e => ?_, hcut, ?_, ?_, ?_, ?_,
    hβ.toIsCurveSystem.coe_opens.isLoop 0, fun s hs => ?_⟩
  · rw [IdealTriangulation.range_mul_eq hε, ← hk₀' e]
    exact hnum e
  · have e1 : f 0 = (p, inl (Q.colour p)) := congrArg Prod.fst hf0
    have e2 : a 0 = j := congrArg Prod.snd hf0
    exact ⟨e1, e2, by rw [hb0, e2]⟩
  · have e1 : f 1 = (p, inr (j - 1)) := congrArg Prod.fst hf1
    have e2 : a 1 = 0 := congrArg Prod.snd hf1
    exact ⟨e1, e2, by rw [hb1, e2]; rfl⟩
  · have e1 : f 2 = (p, inl (!Q.colour p)) := congrArg Prod.fst hf2
    have e2 : a 2 = -j := congrArg Prod.snd hf2
    exact ⟨e1, e2, by rw [hb2', e2]⟩
  · have e1 : f 3 = (p, inr j) := congrArg Prod.fst hf3
    have e2 : a 3 = 2 := congrArg Prod.snd hf3
    exact ⟨e1, e2, by rw [hb3, e2]; rfl⟩
  · have h := (γ i₀ (ε * s)).2
    rw [← SetLike.mem_coe, hT.coe_eq] at h
    exact h hs

end PantsPattern

end Surface
