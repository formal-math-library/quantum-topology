import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Published3.Topology.DoubleAlong

/-!
# Doubles in the proofs

The proofs take a double of a space along a seam with its fold onto the space and the exchange of
its copies.  A Hausdorff space is such a double if and only if it is the official double along the
seam, and the fold and the exchange are then unique.

## Main results

* `Published3.Links.DoubleAlong.exists_lift`: maps out of a double.
* `Published3.Links.DoubleAlong.isDoubleAlong_iff`: the two notions of a double.
-/

namespace Published3.Links.DoubleAlong

open Set Topology

variable {X M Y : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace Y]
  {A : Set X} {j₀ j₁ : X → M}

/-- Maps of the two copies that agree on the seam extend to the double. -/
theorem exists_lift (h : IsDoubleAlong A j₀ j₁) (f₀ f₁ : C(X, Y)) (hf : ∀ x ∈ A, f₀ x = f₁ x) :
    ∃ F : C(M, Y), (∀ x, F (j₀ x) = f₀ x) ∧ ∀ x, F (j₁ x) = f₁ x := by
  have hq : IsQuotientMap (Sum.elim j₀ j₁) :=
    (h.1.isClosedMap.sumElim h.2.isClosedMap).isQuotientMap
      (h.1.continuous.sumElim h.2.continuous) fun p =>
        (h.3.symm ▸ mem_univ p : p ∈ range j₀ ∪ range j₁).elim (fun ⟨x, hx⟩ => ⟨.inl x, hx⟩)
          fun ⟨x, hx⟩ => ⟨.inr x, hx⟩
  let q : C(X ⊕ X, M) := ⟨_, hq.continuous⟩
  let g : C(X ⊕ X, Y) := ⟨Sum.elim f₀ f₁, f₀.continuous.sumElim f₁.continuous⟩
  have hg : ∀ a b, q a = q b → g a = g b := by
    rintro (x | x) (y | y) hxy
    · exact congrArg f₀ (h.1.injective hxy)
    · obtain ⟨rfl, hx⟩ := (h.eq_iff x y).1 hxy
      exact hf x hx
    · obtain ⟨rfl, hx⟩ := (h.eq_iff y x).1 hxy.symm
      exact (hf _ hx).symm
    · exact congrArg f₁ (h.2.injective hxy)
  have hl := DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q) hq g hg)
  exact ⟨IsQuotientMap.lift (f := q) hq g hg, fun x => hl (.inl x), fun x => hl (.inr x)⟩

/-- The seam and the copies determine the fold and the exchange. -/
theorem doubling_ext {D D' : LowDimensionalTopology.Doubling X M} (hs : D.seam = D'.seam)
    (hc : ∀ b x, D.copy b x = D'.copy b x) : D = D' := by
  have hr : D.fold = D'.fold := ContinuousMap.ext fun y => by
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    rw [D.fold_copy, hc, D'.fold_copy]
  have hτ : D.flip = D'.flip := ContinuousMap.ext fun y => by
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    rw [D.flip_copy, hc, hc, D'.flip_copy]
  obtain ⟨r, c, τ, A, _⟩ := D
  obtain ⟨r', c', τ', A', _⟩ := D'
  obtain rfl : c = c' := funext fun b => ContinuousMap.ext (hc b)
  obtain rfl : r = r' := hr
  obtain rfl : τ = τ' := hτ
  obtain rfl : A = A' := hs
  rfl

/-- **Doubles.**  A Hausdorff space is the double along `A` if and only if it has a fold and an
exchange of two copies as in the proofs, with the seam `A`.  These are unique. -/
theorem isDoubleAlong_iff [T2Space M] : IsDoubleAlong A j₀ j₁ ↔
    ∃! D : LowDimensionalTopology.Doubling X M, D.seam = A ∧ D.copy false = j₀ ∧ D.copy true = j₁ := by
  constructor
  · intro h
    obtain ⟨r, hr₀, hr₁⟩ := exists_lift h (.id X) (.id X) fun _ _ => rfl
    obtain ⟨τ, h₀, h₁⟩ := exists_lift h ⟨j₁, h.2.continuous⟩ ⟨j₀, h.1.continuous⟩ fun x hx =>
      ((h.eq_iff x x).2 ⟨rfl, hx⟩).symm
    refine ⟨⟨r, fun b => cond b ⟨j₁, h.2.continuous⟩ ⟨j₀, h.1.continuous⟩, τ, A, ?_, ?_, ?_, ?_⟩,
      ⟨rfl, rfl, rfl⟩, ?_⟩
    · exact fun b => by cases b; exacts [hr₀, hr₁]
    · exact fun b => by cases b; exacts [h₀, h₁]
    · exact fun y => (h.3.symm ▸ mem_univ y : y ∈ range j₀ ∪ range j₁).elim
        (fun ⟨x, hx⟩ => ⟨false, x, hx⟩) fun ⟨x, hx⟩ => ⟨true, x, hx⟩
    · exact fun x => (h.eq_iff x x).trans (and_iff_right rfl)
    · rintro D ⟨hs, hc₀, hc₁⟩
      exact doubling_ext hs fun b x => by cases b; exacts [congrFun hc₀ x, congrFun hc₁ x]
  · rintro ⟨D, ⟨rfl, rfl, rfl⟩, -⟩
    have hD : ∀ b, IsClosedEmbedding (D.copy b) := fun b =>
      Function.LeftInverse.isClosedEmbedding (D.fold_copy b) D.fold.continuous (D.copy b).continuous
    refine ⟨hD _, hD _, eq_univ_of_forall fun y => ?_, fun x y => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨b, x, rfl⟩ := D.exists_copy y
      cases b
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
    · obtain rfl : x = y := by simpa [D.fold_copy] using congrArg D.fold h
      exact ⟨rfl, (D.copy_eq_iff x).1 h⟩
    · rintro ⟨rfl, hx⟩
      exact (D.copy_eq_iff x).2 hx

end Published3.Links.DoubleAlong
