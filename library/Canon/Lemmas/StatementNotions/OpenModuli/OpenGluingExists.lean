/-
Gluing two manifolds along open pieces.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Manifolds glued along open pieces

## Main results

* `Manifold.exists_openGluing`: two Hausdorff manifolds are glued along open pieces of both to a
  Hausdorff manifold, if points outside the pieces have neighbourhoods that are not glued.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} {M N : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I n M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I n N]

/-- Two manifolds can be glued along open pieces of both. -/
theorem exists_openGluing [T2Space M] [T2Space N] {κ P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {a : κ → P → M} {b : κ → P → N} (ha : ∀ k, IsLocalDiffeomorph I I n (a k))
    (hb : ∀ k, IsLocalDiffeomorph I I n (b k)) (hai : Injective fun q : κ × P => a q.1 q.2)
    (hbi : Injective fun q : κ × P => b q.1 q.2)
    (hsep : ∀ x y, (∀ k p, a k p ≠ x) → (∀ k p, b k p ≠ y) → ∃ (A : Set M) (B : Set N),
      IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ ∀ k p, a k p ∈ A → b k p ∉ B) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace H W) (_ : IsManifold I n W)
      (_ : T2Space W) (f : M → W) (g : N → W), IsLocalDiffeomorph I I n f ∧ Injective f ∧
        IsLocalDiffeomorph I I n g ∧ Injective g ∧ (∀ w, w ∈ range f ∨ w ∈ range g) ∧
        ∀ x y, f x = g y ↔ ∃ k p, a k p = x ∧ b k p = y := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨N, _, _, ‹_›, ‹_›, isEmptyElim, id, fun x => isEmptyElim x, fun x => isEmptyElim x,
      (Diffeomorph.refl I N n).isLocalDiffeomorph, injective_id, fun w => .inr ⟨w, rfl⟩,
      fun x => isEmptyElim x⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨M, _, _, ‹_›, ‹_›, id, isEmptyElim, (Diffeomorph.refl I M n).isLocalDiffeomorph,
      injective_id, fun x => isEmptyElim x, fun x => isEmptyElim x, fun w => .inl ⟨w, rfl⟩,
      fun _ y => isEmptyElim y⟩
  classical
  let σ : M → N := fun x => if h : ∃ q : κ × P, a q.1 q.2 = x then b h.choose.1 h.choose.2 else
    Classical.arbitrary N
  have hσ : ∀ k p, σ (a k p) = b k p := fun k p => by
    have h : ∃ q : κ × P, a q.1 q.2 = a k p := ⟨(k, p), rfl⟩
    have h' : h.choose = (k, p) := hai h.choose_spec
    show dite _ _ _ = _
    rw [dif_pos h, h']
  let U : TopologicalSpace.Opens M :=
    ⟨⋃ k, range (a k), isOpen_iUnion fun k => (ha k).isOpenMap.isOpen_range⟩
  have hU : ∀ x, x ∈ U ↔ ∃ k p, a k p = x := fun x => mem_iUnion
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (I := I) (n := n) U σ
    (fun x hx y hy e => by
      obtain ⟨k, p, rfl⟩ := (hU x).1 hx
      obtain ⟨k', p', rfl⟩ := (hU y).1 hy
      rw [hσ, hσ] at e
      exact congrArg (fun q : κ × P => a q.1 q.2) (hbi (a₁ := (k, p)) (a₂ := (k', p')) e))
    fun x hx => by
      obtain ⟨k, p, rfl⟩ := (hU x).1 hx
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (ha k p) (hb k p) (.of_forall (hσ k))
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    rw [hDU, hU] at hx
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := hsep x y (fun k p e => hx ⟨k, p, e⟩) fun k p e =>
      hy (hDV.ge ⟨a k p, (hU _).2 ⟨k, p, rfl⟩, (hσ k p).trans e⟩)
    refine ⟨A, B, hA, hB, hxA, hyB, fun x' hx' hxU => ?_⟩
    rw [hDU, hU] at hxU
    obtain ⟨k, p, rfl⟩ := hxU
    rw [hDσ, hσ]
    exact hAB k p hx'
  refine ⟨D.Space, _, _, OpenGluing.isManifold hD, hT2, D.inl, D.inr,
    OpenGluing.isLocalDiffeomorphAt_inl hD, D.inl_injective, OpenGluing.isLocalDiffeomorphAt_inr hD,
    D.inr_injective, fun w => ?_, fun x y => ?_⟩
  · obtain ⟨x | y, rfl⟩ := D.surjective_proj w
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · rw [D.inl_eq_inr_iff, hDU, hDσ, hU]
    exact ⟨fun ⟨⟨k, p, e⟩, h⟩ => ⟨k, p, e, by rw [← hσ, e, h]⟩,
      fun ⟨k, p, e, h⟩ => ⟨⟨k, p, e⟩, by rw [← e, hσ, h]⟩⟩

end Manifold
