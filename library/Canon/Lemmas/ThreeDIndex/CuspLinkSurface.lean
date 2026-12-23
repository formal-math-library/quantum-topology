/-
The link of a cusp as a normal surface.
-/
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# Vertex links are connected

Every cusp has a normal surface that is its link.  The triangles of a link are connected along
the faces through the cusp, and with torus cusps their Euler characteristic is zero.

## Main results

* `TuraevViro.GluedTetrahedra.NormalSurface.IsVertexLink.isConnected`: links are connected.
* `TuraevViro.GluedTetrahedra.IsTorusCusped.exists_isVertexLink`: every cusp of a torus-cusped
  triangulation has a connected link of Euler characteristic zero.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace NormalSurface

/-- A vertex link is connected. -/
theorem IsVertexLink.isConnected {S : T.NormalSurface} {h : T.Cusp} (hS : S.IsVertexLink h) :
    S.IsConnected := by
  classical
  let d : T.Tet × Fin 4 → Disc T := fun x => (x.1, .inl x.2, 0)
  have hd : ∀ z, S.HasDisc z → ∃ x, T.cuspAt x.1 x.2 = h ∧ z = d x := by
    rintro ⟨t, a | j, p⟩ hz
    · have hp : p < S.tri t a := hz
      rw [hS.1 t a] at hp
      split_ifs at hp with hc
      · exact ⟨(t, a), hc, by simp [d]; omega⟩
      · omega
    · have hp : p < S.quad t j := hz
      rw [hS.2 t j] at hp
      omega
  have hstep : ∀ x y, T.VertexStep x y → T.cuspAt x.1 x.2 = h → S.DiscLink (d x) (d y) := by
    rintro ⟨t, a⟩ y ⟨f, ht, ha, rfl⟩ hc
    simp only at ht ha
    subst ht
    have hc' : T.cuspAt (T.side (f, true)).1 (T.perm f a) = h :=
      (Quot.sound (a := ((T.side (f, false)).1, a)) ⟨f, rfl, ha, rfl⟩).symm.trans hc
    refine (S.discLink_iff _ _).2 ⟨f, a, 0, ha, ?_, ?_, ?_⟩
    · rw [hS.1 _ a, if_pos hc]
      omega
    · simp [arcDisc, hS.1 _ a, hc, d]
    · simp [arcDisc, hS.1 _ (T.perm f a), hc', d]
  have hjoin : ∀ x y, Relation.EqvGen T.VertexStep x y → T.cuspAt x.1 x.2 = h →
      Relation.EqvGen S.DiscLink (d x) (d y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact fun hc => Relation.EqvGen.rel _ _ (hstep x y hxy hc)
    | refl x => exact fun _ => Relation.EqvGen.refl _
    | symm x y hxy ih =>
      exact fun hc => Relation.EqvGen.symm _ _ (ih ((Quot.eqvGen_sound hxy).trans hc))
    | trans x y z hxy _ ih ih' =>
      exact fun hc => Relation.EqvGen.trans _ _ _ (ih hc)
        (ih' ((Quot.eqvGen_sound hxy).symm.trans hc))
  refine ⟨?_, fun z z' hz hz' => ?_⟩
  · obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep h
    refine ⟨(t, .inl a, 0), ?_⟩
    show 0 < S.tri t a
    rw [hS.1 t a, if_pos (show T.cuspAt t a = Quot.mk _ (t, a) from rfl)]
    omega
  · obtain ⟨x, hx, rfl⟩ := hd z hz
    obtain ⟨y, hy, rfl⟩ := hd z' hz'
    exact hjoin x y (Quot.eqvGen_exact (hx.trans hy.symm)) hx

/-- In a torus-cusped triangulation a vertex link has Euler characteristic zero. -/
theorem IsVertexLink.eulerChar_eq_zero {S : T.NormalSurface} {h : T.Cusp}
    (hS : S.IsVertexLink h) (hT : T.IsTorusCusped) : S.eulerChar = 0 := by
  classical
  have h2 := S.two_mul_eulerChar
  have hq : (fun t j => (S.quad t j : ℤ)) = 0 := by funext t j; simp [hS.2]
  rw [hq, hT.hasFlatLinks h _ _ (fun t a => ?_) fun t s => by
    rw [← hq]; exact S.edgeWeight_edge t s] at h2
  · omega
  · exact ⟨fun e => by simp [hS.1 t a, show T.cuspAt t a = h from e],
      fun e => by simp [hS.1 t a, show T.cuspAt t a ≠ h from e]⟩

end NormalSurface

/-- Every cusp of a torus-cusped triangulation has a connected link of Euler characteristic
zero. -/
theorem IsTorusCusped.exists_isVertexLink (hT : T.IsTorusCusped) (h : T.Cusp) :
    ∃ S : T.NormalSurface, S.IsVertexLink h ∧ S.IsConnected ∧ S.eulerChar = 0 := by
  classical
  have hS : (NormalSurface.cuspLink h).IsVertexLink h := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨_, hS, hS.isConnected, hS.eulerChar_eq_zero hT⟩

end TuraevViro.GluedTetrahedra

end
