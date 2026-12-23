import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.SlotNames
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# The triangles of the two configurations of a third move

A third move in either configuration slides a triangle whose first side is over at both ends: in
the first configuration the triangle named by the move, read from its other end when that side is
under, and in the second the next or previous one in the cyclic order of the corners, with the
slots of the switched crossings turned.

## Main results

* `triangleSlide_cycle`, `triangleSlide_rotateSlots`;
* `exists_triangle_three`, `exists_triangle_mirrorThree`;
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The slide of a triangle in its three crossings, as that of the model triangle. -/
lemma triangleSlide_slideSlots {ψ : Fin 3 → Fin D.numCrossings} (hψ : Function.Injective ψ)
    (i j l : Fin 3) (s t u : Fin 4) (x : Fin 3 × Fin 4) :
    D.triangleSlide (ψ i) (ψ j) (ψ l) s t u (ψ x.1, x.2) =
      (ψ (VirtualTangleDiagram.slideSlots i j l s t u x).1,
        (VirtualTangleDiagram.slideSlots i j l s t u x).2) := by
  have hΨ : Function.Injective fun y : Fin 3 × Fin 4 => (ψ y.1, y.2) := fun y z h =>
    Prod.ext (hψ (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  show _ = (fun y : Fin 3 × Fin 4 => (ψ y.1, y.2)) _
  simp only [VirtualTangleDiagram.slideSlots, triangleSlide, Equiv.Perm.mul_apply, ← hΨ.swap_apply]

/-- The three strands of a triangle may be named in cyclic order. -/
theorem triangleSlide_cycle {a d c : Fin D.numCrossings} (had : a ≠ d) (hdc : d ≠ c) (hca : c ≠ a)
    (s t u : Fin 4) : D.triangleSlide d c a (t + 1) u (s + 3) = D.triangleSlide a d c s t u := by
  let ψ : Fin 3 → Fin D.numCrossings := ![a, d, c]
  have hψ : Function.Injective ψ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ψ, had, had.symm, hdc, hdc.symm, hca, hca.symm]
  refine Equiv.ext fun ⟨v, r⟩ => ?_
  by_cases hv : v ∈ Set.range ψ
  · obtain ⟨i, rfl⟩ := hv
    refine (D.triangleSlide_slideSlots hψ 1 2 0 (t + 1) u (s + 3) (i, r)).trans
      (Eq.trans ?_ (D.triangleSlide_slideSlots hψ 0 1 2 s t u (i, r)).symm)
    rw [(by decide +kernel : ∀ (s t u : Fin 4) (x : Fin 3 × Fin 4),
      VirtualTangleDiagram.slideSlots (1 : Fin 3) 2 0 (t + 1) u (s + 3) x =
        VirtualTangleDiagram.slideSlots (0 : Fin 3) 1 2 s t u x) s t u (i, r)]
  · have ha : v ≠ a := fun h => hv ⟨0, h.symm⟩
    have hd : v ≠ d := fun h => hv ⟨1, h.symm⟩
    have hc : v ≠ c := fun h => hv ⟨2, h.symm⟩
    simp [triangleSlide, Equiv.swap_apply_def, ha, hd, hc]

/-- Turning the slots of each crossing turns the slide of a triangle. -/
theorem triangleSlide_rotateSlots (k : Fin D.numCrossings → Fin 4) (a d c : Fin D.numCrossings)
    (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) :
    D.triangleSlide a d c (s + k a) (t + k d) (u + k c) (D.rotateSlots k x) =
      D.rotateSlots k (D.triangleSlide a d c s t u x) := by
  have h : ∀ (v : Fin D.numCrossings) (r i : Fin 4),
      ((v, r + k v + i) : Fin D.numCrossings × Fin 4) = D.rotateSlots k (v, r + i) :=
    fun v r i => Prod.ext rfl (add_right_comm r (k v) i)
  have h₀ : ∀ (v : Fin D.numCrossings) (r : Fin 4),
      ((v, r + k v) : Fin D.numCrossings × Fin 4) = D.rotateSlots k (v, r) := fun _ _ => rfl
  simp only [triangleSlide, Equiv.Perm.mul_apply]
  simp only [h, h₀, (D.rotateSlots k).injective.swap_apply]

end UnorientedDiagram

namespace LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- Two lists of sides name the same edges if each side of either is at an end of one of the
other. -/
lemma isSideEnd_congr {l l' : List (Fin D.numCrossings × Fin 4)} (h : ∀ z ∈ l, IsSideEnd l' z)
    (h' : ∀ z ∈ l', IsSideEnd l z) (y : Fin D.numCrossings × Fin 4) :
    IsSideEnd l y ↔ IsSideEnd l' y := by
  constructor <;> rintro (hy | hy)
  exacts [h _ hy, (isSideEnd_edge y).1 (h _ hy), h' _ hy, (isSideEnd_edge y).1 (h' _ hy)]

/-- A third move in the first configuration slides a triangle. -/
theorem exists_triangle_three (M : ReidemeisterThreeData D D') :
    ∃ (a d c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a d c s t u ∧
      ({a, d, c} : Finset _) = {M.crossingA, M.crossingB, M.crossingC} ∧
      (∀ y, IsSideEnd (ReidemeisterMove.three M).oldSides y ↔
        IsSideEnd [(a, s), (d, t + 1), (c, u + 1)] y) ∧
      ∀ x, slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x =
        Prod.map ((Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)) id
          (D.triangleSlide a d c s t u x) := by
  have hne : ∀ i j : Fin 3, i ≠ j →
      lastThreeCrossing M.three_le i ≠ lastThreeCrossing M.three_le j := fun i j hij h => hij (by
    have := congrArg Fin.val h
    simp only [lastThreeCrossing] at this
    exact Fin.ext (by omega))
  have hAB : M.crossingA ≠ M.crossingB := hne 0 1 (by decide)
  have hBC : M.crossingB ≠ M.crossingC := hne 1 2 (by decide)
  have hCA : M.crossingC ≠ M.crossingA := hne 2 0 (by decide)
  have hab : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  have hbc : D.edge (M.crossingB, M.t + cornerTurn M.s) = (M.crossingC, M.u) := M.edge_bc
  have hca : D.edge (M.crossingC, M.u + cornerTurn M.s) =
      (M.crossingA, M.s - cornerTurn M.s) := M.edge_ca
  have hp := M.t_parity
  have hq := M.u_parity
  have hi : ∀ {x y}, D.edge x = y → D.edge y = x := fun {x y} h => h ▸ D.edge_edge x
  by_cases h : (M.s : ℕ) % 2 = 1
  · rw [cornerTurn, if_pos h] at hbc hca
    refine ⟨M.crossingA, M.crossingB, M.crossingC, M.s, M.t, M.u, ⟨hAB, hBC, hCA, hab, hbc,
      hca.trans (Prod.ext rfl ((by decide : ∀ r : Fin 4, r - 1 = r + 3) _)), h, hp.trans h⟩, rfl,
      fun y => ?_, fun x => ?_⟩
    · simp only [ReidemeisterMove.oldSides, cornerTurn, if_pos h]
    · simp [slidSlot, ReidemeisterThreeData.crossingA, ReidemeisterThreeData.crossingB,
        ReidemeisterThreeData.crossingC, h, Prod.map]
  · rw [cornerTurn, if_neg h] at hbc hca
    have hu : (M.u : ℕ) % 2 = 1 := by omega
    have ht : ((M.t + 3 : Fin 4) : ℕ) % 2 = 1 :=
      (by decide : ∀ r : Fin 4, (r : ℕ) % 2 = 0 → ((r + 3 : Fin 4) : ℕ) % 2 = 1) _ (by omega)
    have e1 : ∀ r : Fin 4, r + 3 + 1 = r ∧ r - 3 = r + 1 := by decide
    rw [(e1 M.s).2] at hca
    refine ⟨M.crossingC, M.crossingB, M.crossingA, M.u, M.t + 3, M.s, ⟨hBC.symm, hAB.symm,
      hCA.symm, hi hbc, ?_, hi hca, hu, ht⟩, ?_, fun y => ?_, fun x => ?_⟩
    · rw [(e1 M.t).1]
      exact hi hab
    · ext y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [(e1 M.t).1]
      simp only [ReidemeisterMove.oldSides, cornerTurn, if_neg h]
      refine isSideEnd_congr (fun z hz => ?_) (fun z hz => ?_) y <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
        rcases hz with rfl | rfl | rfl <;>
        simp [IsSideEnd, hab, hbc, hca, hi hab, hi hbc, hi hca]
    · simp [slidSlot, ReidemeisterThreeData.crossingA, ReidemeisterThreeData.crossingB,
        ReidemeisterThreeData.crossingC, h, Prod.map]

/-- A third move in the second configuration slides a triangle, its slots those of the switched
diagram turned. -/
theorem exists_triangle_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) :
    ∃ (a d c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a d c s t u ∧
      ({a, d, c} : Finset _) = {(M.crossingA : Fin D.numCrossings), M.crossingB, M.crossingC} ∧
      (∀ y, IsSideEnd (ReidemeisterMove.mirrorThree M).oldSides y ↔
        IsSideEnd [(a, s), (d, t + 1), (c, u + 1)] y) ∧
      ∀ x, D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x) =
        Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
            (finCongr M.numCrossings_eq)) id
          (D.triangleSlide a d c s t u
            (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) x)) := by
  obtain ⟨a, d, c, s, t, u, htri, hset, hsides, hslide⟩ :=
    exists_triangle_three (D := D.mirror) (D' := D'.mirror) M
  let k : Fin D.numCrossings → Fin 4 := fun c => if D.isPositive c then 3 else 1
  let ρ : Fin D.numCrossings × Fin 4 ≃ Fin D.numCrossings × Fin 4 := D.rotateSlots k
  obtain ⟨had, hdc, hca, h₁, h₂, h₃, hs, ht⟩ := htri
  have hmirror : ∀ {x y}, D.mirror.edge x = y → D.edge (ρ x) = ρ y := fun {x y} h => by
    rw [← h]
    exact (ρ.apply_symm_apply _).symm
  have hk : ∀ v, (k v : ℕ) % 2 = 1 := fun v => by simp only [k]; split <;> rfl
  have hodd : ∀ r k : Fin 4, (k : ℕ) % 2 = 1 →
      ((r + k : Fin 4) : ℕ) % 2 = ((r : ℕ) + 1) % 2 := by decide
  have hsucc : ∀ r : Fin 4, ((r + 1 : Fin 4) : ℕ) % 2 = ((r : ℕ) + 1) % 2 ∧
      ((r + 3 : Fin 4) : ℕ) % 2 = ((r : ℕ) + 1) % 2 := by decide
  have e1 : ∀ r k : Fin 4, r + k + 1 = r + 1 + k ∧ r + k + 3 = r + 3 + k ∧
      r + 3 + k + 1 = r + k ∧ r + 1 + k + 3 = r + k := by decide
  have hi : ∀ {x y}, D.edge x = y → D.edge y = x := fun {x y} h => h ▸ D.edge_edge x
  have g₁ : D.edge (a, s + k a) = (d, t + k d) := hmirror h₁
  have g₂ : D.edge (d, t + 1 + k d) = (c, u + k c) := hmirror h₂
  have g₃ : D.edge (c, u + 1 + k c) = (a, s + 3 + k a) := hmirror h₃
  have hturn : ∀ y : Fin D.numCrossings × Fin 4,
      D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
          (Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
            (finCongr M.numCrossings_eq)) id y) =
        Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
            (finCongr M.numCrossings_eq)) id (D.rotateSlots k y) := by
    rintro ⟨v, r⟩
    exact Prod.ext rfl (congrArg (r + ·)
      (congrArg (fun p : Bool => if p then (3 : Fin 4) else 1)
        (Bool.not_inj (M.isPositive_eq v))))
  have hslid : ∀ (a' d' c' : Fin D.numCrossings) (s' t' u' : Fin 4),
      D.triangleSlide a' d' c' s' t' u' = D.triangleSlide a d c s t u →
      ∀ x, D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x) =
        Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
            (finCongr M.numCrossings_eq)) id
          (D.triangleSlide a' d' c' (s' + k a') (t' + k d') (u' + k c') (ρ x)) := by
    intro a' d' c' s' t' u' he x
    have := (congrArg (Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
        (finCongr M.numCrossings_eq)) id)
      (D.toUnorientedDiagram.triangleSlide_rotateSlots k a' d' c' s' t' u' x))
    refine Eq.trans ?_ this.symm
    rw [he]
    refine (congrArg _ (hslide x)).trans ?_
    exact hturn _
  have hsides' : ∀ l : List (Fin D.numCrossings × Fin 4),
      (∀ z ∈ l, IsSideEnd [ρ (a, s), ρ (d, t + 1), ρ (c, u + 1)] z) →
      (∀ z ∈ [ρ (a, s), ρ (d, t + 1), ρ (c, u + 1)], IsSideEnd l z) →
      ∀ y, IsSideEnd (ReidemeisterMove.mirrorThree M).oldSides y ↔ IsSideEnd l y := by
    intro l hl hl' y
    refine Iff.trans ?_ (isSideEnd_congr hl' hl y)
    have key : ∀ (L : List (Fin D.numCrossings × Fin 4)), IsSideEnd (L.map ρ) y ↔
        IsSideEnd (D := D.mirror) L (ρ.symm y) := fun L => by
      have hm : ∀ (L : List (Fin D.numCrossings × Fin 4)) z, z ∈ L.map ρ ↔ ρ.symm z ∈ L :=
        fun L z => by
          rw [List.mem_map]
          exact ⟨fun ⟨w, hw, e⟩ => e ▸ (ρ.symm_apply_apply w).symm ▸ hw,
            fun h => ⟨_, h, ρ.apply_symm_apply z⟩⟩
      refine or_congr (hm L y) ((hm L _).trans (Iff.of_eq (congrArg (· ∈ L) ?_)))
      exact congrArg (fun z => ρ.symm (D.edge z)) (ρ.apply_symm_apply y).symm
    exact ((key _).trans (hsides _)).trans (key [(a, s), (d, t + 1), (c, u + 1)]).symm
  have hcyc : ∀ x y z : Fin D.numCrossings, ({x, y, z} : Finset _) = {y, z, x} := fun x y z => by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hu : (u : ℕ) % 2 = 1
  · refine ⟨c, a, d, u + 1 + k c, s + 3 + k a, t + k d, ⟨hca, had, hdc, g₃, ?_, ?_, ?_, ?_⟩, ?_,
      hsides' _ ?_ ?_, hslid c a d (u + 1) (s + 3) t ?_⟩
    · rw [(e1 s (k a)).2.2.1]
      exact g₁
    · rw [(e1 t (k d)).1, (e1 u (k c)).2.2.2]
      exact g₂
    · rw [hodd _ _ (hk c)]; have := hsucc u; omega
    · rw [hodd _ _ (hk a)]; have := hsucc s; omega
    · exact (hcyc c a d).trans hset
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, (e1 s (k a)).2.2.1,
        (e1 t (k d)).1] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [IsSideEnd, ρ, UnorientedDiagram.rotateSlots]
    · intro z hz
      simp only [(e1 s (k a)).2.2.1, (e1 t (k d)).1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [IsSideEnd, ρ, UnorientedDiagram.rotateSlots]
    · refine Eq.trans ?_ (D.triangleSlide_cycle had hdc hca s t u)
      refine Eq.trans ?_ (D.triangleSlide_cycle hdc hca had (t + 1) u (s + 3))
      rw [(by decide : ∀ r : Fin 4, r + 1 + 3 = r) t]
  · refine ⟨d, c, a, t + 1 + k d, u + k c, s + 3 + k a, ⟨hdc, hca, had, g₂, ?_, ?_, ?_, ?_⟩, ?_,
      hsides' _ ?_ ?_, hslid d c a (t + 1) u (s + 3) (D.triangleSlide_cycle had hdc hca s t u)⟩
    · rw [(e1 u (k c)).1]
      exact g₃
    · rw [(e1 s (k a)).2.2.1, (e1 t (k d)).2.2.2]
      exact g₁
    · rw [hodd _ _ (hk d)]; have := hsucc t; omega
    · rw [hodd _ _ (hk c)]; omega
    · exact ((hcyc a d c).symm).trans hset
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, (e1 s (k a)).2.2.1,
        (e1 u (k c)).1] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [IsSideEnd, ρ, UnorientedDiagram.rotateSlots]
    · intro z hz
      simp only [(e1 s (k a)).2.2.1, (e1 u (k c)).1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [IsSideEnd, ρ, UnorientedDiagram.rotateSlots]

end LinkHomology.KhovanovRozansky

end Canon
