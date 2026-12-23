/-
Signs on the edges of a cube of resolutions: sign systems and the signs of the odd cube.
-/
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Khovanov.Odd.FaceTypes
import Canon.Lemmas.KhovanovR3.TrianglePair

/-!
# Signs on the edges of a cube of resolutions

The signs `KhovanovR3.IsSignSystem` belong to a cube whose squares commute: the four signs around
a square have the product `-1`. The signs `OddKhovanov.IsAnticommuting` belong to the odd cube, in
which a square of type C commutes and a square of type A anticommutes of itself: around these the
product is `-1` and `1`. So the two conditions agree when all squares are of type C
(`SharedLemmasB.CubeSigns.isSignSystem_iff_isAnticommuting`), and exclude each other as soon as one
square is of type A (`SharedLemmasB.CubeSigns.not_isAnticommuting_of_isSignSystem`). Both happen: for
two curls side by side and for their mirror image.
-/

namespace SharedLemmasB.CubeSigns

open Diagram OddKhovanov KhovanovR3 Function

variable {D : PD} {a : Arrows D}

/-- The signs of the edges as a function of a state and a direction, with the sign `1` in the
directions in which the state is changed already. -/
def stateSign (ε : Edge D → ℤˣ) (s : D.State) (c : D.Crossing) : ℤ :=
  if h : s c = false then ε ⟨(s, c), h⟩ else 1

/-- The value on an edge. -/
theorem stateSign_of_false (ε : Edge D → ℤˣ) {s : D.State} {c : D.Crossing} (h : s c = false) :
    stateSign ε s c = ε ⟨(s, c), h⟩ :=
  dif_pos h

/-- The signs form a sign system exactly when their product around every square is `-1`. -/
theorem isSignSystem_iff (ε : Edge D → ℤˣ) :
    IsSignSystem (stateSign ε) ↔ ∀ f : Face D, f.sign ε = -1 := by
  have key (u v w x : ℤˣ) : (u : ℤ) * v = -(w * x) ↔ u * v * (w * x) = -1 := by
    revert u v w x
    decide
  have hface (f : Face D) :
      stateSign ε f.source f.fst * stateSign ε (update f.source f.fst true) f.snd =
        -(stateSign ε f.source f.snd * stateSign ε (update f.source f.snd true) f.fst) ↔
          f.sign ε = -1 := by
    rw [stateSign_of_false ε f.source_fst, stateSign_of_false ε f.source_snd,
      stateSign_of_false ε (update_fst_snd f), stateSign_of_false ε (update_snd_fst f)]
    exact key _ _ _ _
  refine ⟨fun h f => (hface f).1 (h.anti _ _ _ f.fst_ne_snd f.source_fst f.source_snd),
    fun h => ⟨fun s c => ?_, fun s c c' hc h₁ h₂ => ?_⟩⟩
  · unfold stateSign
    split_ifs
    · exact Int.units_coe_mul_self _
    · rfl
  · rcases hc.lt_or_gt with hlt | hlt
    · exact (hface ⟨s, c, c', hlt, h₁, h₂⟩).2 (h _)
    · exact neg_eq_iff_eq_neg.1 ((hface ⟨s, c', c, hlt, h₂, h₁⟩).2 (h _)).symm

/-- An integer that kills a composite which is not zero is zero. -/
theorem eq_zero_of_smul_path {f : Face D} (hf : f.path ℤ a ≠ 0) {n : ℤ}
    (hn : n • f.path ℤ a = 0) : n = 0 :=
  (face_kind ℤ a false f).elim (fun h => h.2.1 n hn) fun h => absurd h.1 hf

/-- **When all squares are of type C, the signs that make the odd cube anticommute are the sign
systems.** -/
theorem isSignSystem_iff_isAnticommuting (h : ∀ f : Face D, IsTypeC a f) (ε : Edge D → ℤˣ) :
    IsSignSystem (stateSign ε) ↔ IsAnticommuting a ε := by
  have key (u v : ℤˣ) : u * v = -1 ↔ (u : ℤ) + v = 0 := by
    revert u v
    decide
  refine (isSignSystem_iff ε).trans (forall_congr' fun f => ?_)
  rw [← (h f).2, ← add_smul]
  exact (key _ _).trans ⟨fun h₀ => by rw [h₀, zero_smul], eq_zero_of_smul_path (h f).1⟩

/-- **When some square is of type A, a sign system does not make the odd cube anticommute.** -/
theorem not_isAnticommuting_of_isSignSystem {f : Face D} (hf : IsTypeA a f) {ε : Edge D → ℤˣ}
    (h : IsSignSystem (stateSign ε)) : ¬ IsAnticommuting a ε := by
  intro hε
  have key (u v : ℤˣ) : u * v = -1 → (u : ℤ) - v ≠ 0 := by
    revert u v
    decide
  refine key _ _ ((isSignSystem_iff ε).1 h f) (eq_zero_of_smul_path hf.1 ?_)
  rw [sub_smul, sub_eq_add_neg, ← smul_neg, hf.2, neg_neg, ← hf.2]
  exact hε f

/-- A code with two crossings has one square. -/
theorem face_eq (h : D.numCrossings = 2) (f g : Face D) : f = g := by
  have key (f : Face D) : f.fst.val = 0 ∧ f.snd.val = 1 := by
    have h₁ : f.fst.val < f.snd.val := f.fst_lt_snd
    have h₂ := f.snd.isLt
    omega
  have hs (f : Face D) (c : D.Crossing) : f.source c = false := by
    have hc : c = f.fst ∨ c = f.snd := by
      have := key f
      have := c.isLt
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
    rcases hc with rfl | rfl
    exacts [f.source_fst, f.source_snd]
  exact Face.ext (funext fun c => (hs f c).trans (hs g c).symm)
    (Fin.ext ((key f).1.trans (key g).1.symm)) (Fin.ext ((key f).2.trans (key g).2.symm))

/-- The square of two curls side by side is of type C: both crossings merge circles. -/
theorem isTypeC_twoCurls (a : Arrows Example.twoCurls) (f : Face Example.twoCurls) :
    IsTypeC a f := by
  obtain rfl : f = ⟨fun _ => false, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl, rfl⟩ :=
    face_eq rfl _ _
  obtain ⟨h₁, h₂⟩ := face_merge_merge (R := ℤ) (a := a) (f := ⟨fun _ => false, ⟨0, by decide⟩,
    ⟨1, by decide⟩, by decide, rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun h => one_ne_zero (h₁ 1 (by rw [h, smul_zero])), h₂.trans (one_smul _ _)⟩

/-- The square of the mirror image of two curls side by side is of type A: both crossings split
circles. -/
theorem isTypeA_mirror_twoCurls (a : Arrows Example.twoCurls.mirror)
    (f : Face Example.twoCurls.mirror) : IsTypeA a f := by
  obtain rfl : f = ⟨fun _ => false, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl, rfl⟩ :=
    face_eq rfl _ _
  obtain ⟨h₁, h₂⟩ := face_split_split (R := ℤ) (a := a) (f := ⟨fun _ => false, ⟨0, by decide⟩,
    ⟨1, by decide⟩, by decide, rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun h => one_ne_zero (h₁ 1 (by rw [h, smul_zero])), h₂.trans (neg_one_smul _ _)⟩

end SharedLemmasB.CubeSigns
