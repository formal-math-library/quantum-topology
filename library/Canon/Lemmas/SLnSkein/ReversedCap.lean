/-
The trivial arc at a wall with the reversed orientation, as a web.
-/
import Canon.Lemmas.SLnSkein.RelatorExamples

/-!
# The reversed trivial arc

The picture `Skein.WebPicture.capAtWall false` is a web in the thickened half-plane: the edge
runs from the higher end to the lower one, and the two ends carry any two states.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.WebPicture

/-- The trivial arc at the wall, parametrised by `[0, 1]` from its higher end to its lower end. -/
def revCapEdge : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun s => s - s ^ 2) (fun s => 1 / 2 - s) fun s => 1 / 2 - s

/-- The reversed arc is at the time `s` where the arc is at the time `1 - s`. -/
theorem revCapEdge_proj (s : ℝ) : (revCapEdge s).proj = (capEdge (1 - s)).proj := by
  rw [capEdge_proj]
  show (halfPoint (s - s ^ 2) (1 / 2 - s), 1 / 2 - s) = _
  rw [show 1 - s - (1 - s) ^ 2 = s - s ^ 2 by ring, show 1 - s - 1 / 2 = 1 / 2 - s by ring]

/-- The ends of the reversed arc are the two end points, the tail at the greater height. -/
theorem endFrame_revCapEdge (b : Bool) :
    (endFrame (fun _ : Fin 1 => revCapEdge) ((0 : Fin 1), b)).proj =
      wallPoint (strandPos 2 (bif b then 0 else 1)) := by
  cases b <;> simp [endFrame, endTime, revCapEdge_proj, capEdge_proj, wallPoint, strandPos] <;>
    norm_num

/-- The velocity of the reversed arc. -/
theorem curveVelocity_revCapEdge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (curveVelocity revCapEdge (Icc 0 1) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((!₂[1 - 2 * s, -1] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) := by
  have h := curveVelocity_halfCurve (x := fun s : ℝ => s - s ^ 2)
    (y := fun s : ℝ => 1 / 2 - s) (h := fun s : ℝ => 1 / 2 - s)
    ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
    ((hasDerivAt_id' s).fun_sub (hasDerivAt_pow 2 s)).hasDerivWithinAt
    ((hasDerivAt_id' s).const_sub (1 / 2)).hasDerivWithinAt
    ((hasDerivAt_id' s).const_sub (1 / 2)).hasDerivWithinAt
    (fun u hu => by nlinarith [hu.1, hu.2])
  rw [revCapEdge, h]
  simp
  rfl

/-- The reversed trivial arc is a web for every `n`. -/
theorem isWebParam_revCapEdge (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      (fun _ : Fin 1 => revCapEdge) := by
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ s - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  have hb : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 => revCapEdge) x).proj.1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun ⟨j, b⟩ => by
    obtain rfl := Subsingleton.elim (0 : Fin 1) j
    rw [endFrame_revCapEdge, mem_boundary_halfPlane, wallPoint, coe_halfPoint le_rfl]
    simp
  have hh : ∀ s : ℝ, (revCapEdge s).proj.2 = 1 / 2 - s := fun s => rfl
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' s hs s' hs' h => Or.inl ?_,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y _ _ _ h => ?_, fun x hx' => ?_⟩
  · exact contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop) hx
  · exact continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
  · change LinearIndependent ℝ ![(curveVelocity revCapEdge (Icc 0 1) s :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
    rw [curveVelocity_revCapEdge hs]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • ((!₂[1 - 2 * s, -1] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) +
        b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 := hab
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) hab'
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) hab'
    simp at h₁ h₂
    subst h₁
    simpa using h₂
  · show (revCapEdge s).proj.1 ∈ _
    rw [revCapEdge_proj, capEdge_proj, mem_interior_halfPlane,
      coe_halfPoint (hx (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    show (0 : ℝ) < (1 - s) - (1 - s) ^ 2
    nlinarith [hs.1, hs.2]
  · have := congrArg Prod.snd h
    rw [hh, hh] at this
    exact ⟨Subsingleton.elim _ _, by linarith⟩
  · obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    obtain rfl := Subsingleton.elim i i'
    simp only [endFrame, hh] at h
    cases b <;> cases b' <;> first
      | rfl
      | (simp only [endTime] at h; linarith)
  · exact absurd (hb x) (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])

/-- The reversed trivial arc as a web, with the state `i` at its lower end and `j` at its higher
end. -/
def revCapWeb {n : ℕ} (i j : Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => revCapEdge)
  vertices := webVertices (fun _ : Fin 1 => revCapEdge)
  states := webStates (fun _ : Fin 1 => revCapEdge) fun _ b => bif b then i else j
  exists_param := ⟨_, _, _, _, _, isWebParam_revCapEdge n, rfl, rfl, rfl⟩

/-- Reversing a velocity reverses the direction and leaves the set of framings. -/
theorem pair_neg {W : Type*} [AddCommGroup W] [Module ℝ W] {v v' : W} (h : v = -v') (f : W)
    (a b c : ℝ) : (-(a • v), b • f + c • v) = (a • v', b • f + -c • v') := by
  subst h
  simp

/-- The oriented framed points of the reversed arc are those of the picture of a trivial arc with
the directions reversed. -/
theorem frames_revCapWeb {n : ℕ} (i j : Fin n) : (revCapWeb i j).frames = capAtWall false := by
  have hv : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      (curveVelocity (halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) fun t => t)
        (Icc (-1 / 2) (1 / 2)) t : EuclideanSpace ℝ (Fin 2) × ℝ) =
        ((!₂[-(2 * t), 1] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := fun t ht => by
    rw [curveVelocity_halfCurve ((uniqueDiffOn_Icc (by norm_num)) t ht) ht
      ((hasDerivAt_pow 2 t).const_sub (1 / 4)).hasDerivWithinAt
      (hasDerivAt_id' t).hasDerivWithinAt (hasDerivAt_id' t).hasDerivWithinAt
      (fun u hu => by nlinarith [hu.1, hu.2])]
    simp
    rfl
  have hp : ∀ s : ℝ, (revCapEdge s).proj =
      (halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) (fun t => t) (1 / 2 - s)).proj := fun s => by
    show (halfPoint (s - s ^ 2) (1 / 2 - s), 1 / 2 - s) =
      (halfPoint (1 / 4 - (1 / 2 - s) ^ 2) (1 / 2 - s), 1 / 2 - s)
    rw [show 1 / 4 - (1 / 2 - s) ^ 2 = s - s ^ 2 by ring]
  show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1, framedPoints revCapEdge (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union, iUnion_const]
  ext ⟨p, u, w⟩
  constructor
  · rintro ⟨s, hs, a, b, c, ha, hb, h⟩
    have ht : 1 / 2 - s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨rfl, hu⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq hu
    refine ⟨1 / 2 - s, ht, a, b, -c, ha, hb, Sigma.ext (hp s) (heq_of_eq ?_)⟩
    refine pair_neg (W := EuclideanSpace ℝ (Fin 2) × ℝ) ?_ _ a b c
    rw [curveVelocity_revCapEdge hs]
    refine Eq.trans ?_ (congrArg Neg.neg (hv _ ht).symm)
    refine Prod.ext ?_ (by simp)
    ext k
    fin_cases k <;> simp
    ring
  · rintro ⟨t, ht, a, b, c, ha, hb, h⟩
    have hs : 1 / 2 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨h₁, hu⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hu₁, hu₂⟩ := Prod.mk.injEq .. ▸ eq_of_heq hu
    refine ⟨1 / 2 - t, hs, a, b, -c, ha, hb,
      Sigma.ext (h₁.trans (by rw [hp, sub_sub_cancel])) (heq_of_eq ?_)⟩
    refine Eq.trans (Prod.ext (neg_eq_iff_eq_neg.1 hu₁) hu₂)
      (pair_neg (W := EuclideanSpace ℝ (Fin 2) × ℝ) ?_ _ a b c)
    refine (hv t ht).trans ?_
    rw [curveVelocity_revCapEdge hs]
    refine Prod.ext ?_ (by simp)
    ext k
    fin_cases k <;> simp
    ring

/-- The states of the reversed arc are those of the picture. -/
theorem states_revCapWeb {n : ℕ} (i j : Fin n) : (revCapWeb i j).states = wallStates ![i, j] := by
  funext k
  ext p
  constructor
  · rintro ⟨-, ⟨l, b⟩, hx, hs⟩
    obtain rfl := Subsingleton.elim (0 : Fin 1) l
    rw [endFrame_revCapEdge] at hx
    refine ⟨bif b then 0 else 1, ?_, hx.symm⟩
    cases b <;> simpa using hs
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, ((0 : Fin 1), bif decide (m = 0) then true else false), ?_, ?_⟩
    · rw [mem_boundary_halfPlane, wallPoint, coe_halfPoint le_rfl]; simp
    · rw [endFrame_revCapEdge]; fin_cases m <;> rfl
    · fin_cases m <;> simpa using hm

/-- The reversed arc has no vertex. -/
theorem vertices_revCapWeb {n : ℕ} (i j : Fin n) : (revCapWeb i j).vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, ⟨k, b⟩, hx⟩ => ?_
  obtain rfl := Subsingleton.elim (0 : Fin 1) k
  rw [endFrame_revCapEdge] at hx
  rw [← hx, mem_interior_halfPlane, wallPoint, coe_halfPoint le_rfl] at hp
  simp at hp

end Skein.WebPicture

end
