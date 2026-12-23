/-
Two surgeries in succession.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem

/-!
# Two surgeries in succession

A simultaneous surgery followed by a second one, on circle tubes apart from the spheres of the
first, is one simultaneous surgery.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.trans`: the composition.
-/

open Set Function
open HandleCalculus.Wall (CircleModel SphereModel)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {A B : BordismB.ClosedOrientedManifold 3} {n m : ℕ} {X V W : BordismB A B}
  {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → V.carrier}
  {K : X.carrier → V.carrier} {U' : Fin m → CircleModel → V.carrier}
  {G' : Fin m → SphereModel → W.carrier} {K' : V.carrier → W.carrier}

/-- The cores of two families of circle tubes together. -/
theorem circleCores_append {α : Type*} (a : Fin n → CircleModel → α)
    (b : Fin m → CircleModel → α) :
    circleCores (Fin.append a b) = circleCores a ∪ circleCores b := by
  rw [circleCores, ← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum]
  simp [circleCores]

/-- The cores of two families of sphere tubes together. -/
theorem sphereCores_append {α : Type*} (a : Fin n → SphereModel → α)
    (b : Fin m → SphereModel → α) :
    sphereCores (Fin.append a b) = sphereCores a ∪ sphereCores b := by
  rw [sphereCores, ← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum]
  simp [sphereCores]

/-- Two families of tubes which are disjoint and apart are disjoint together. -/
theorem pairwise_disjoint_append {α β : Type*} {a : Fin n → α → β} {b : Fin m → α → β}
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hab : ∀ i j, Disjoint (range (a i)) (range (b j))) :
    Pairwise fun i j => Disjoint (range (Fin.append a b i)) (range (Fin.append a b j)) := by
  intro i j hij
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact ha fun e => hij (congrArg _ e)
  · exact hab _ _
  · exact (hab _ _).symm
  · exact hb fun e => hij (congrArg _ e)

/-- **Two surgeries in succession.**  A second surgery on circle tubes apart from the spheres of
the first makes with it one surgery, whose map is the composition; the first spheres go along by
the second map. -/
theorem IsSurgerySystem.trans [Nonempty X.carrier] (h : IsSurgerySystem X V U G K)
    (h' : IsSurgerySystem V W U' G' K') (hd : ∀ i j, Disjoint (range (U' j)) (range (G i))) :
    ∃ T : Fin m → CircleModel → X.carrier,
      IsSurgerySystem X W (Fin.append U T) (Fin.append (fun i => K' ∘ G i) G') (K' ∘ K) := by
  obtain ⟨k, hk⟩ := h.exists_inverse
  have hUc : ∀ j p, U' j p ∉ sphereCores G := fun j p hp => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (hd i j) (mem_range_self p) ⟨_, hs⟩
  have hGc : ∀ i q, G i q ∉ circleCores U' := fun i q hq => by
    obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hq
    exact disjoint_left.1 (hd i j) ⟨_, hθ⟩ (mem_range_self q)
  let T : Fin m → CircleModel → X.carrier := fun j => k ∘ U' j
  have hT : ∀ j p, T j p ∉ circleCores U ∧ K (T j p) = U' j p := fun j p =>
    ⟨(hk _ (hUc j p)).1, (hk _ (hUc j p)).2.1⟩
  have hsplit : ∀ x, x ∉ circleCores U ∪ circleCores T →
      x ∉ circleCores U ∧ K x ∉ circleCores U' := by
    intro x hx
    refine ⟨fun h0 => hx (Or.inl h0), fun hc => hx (Or.inr ?_)⟩
    obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨j, θ, h.injOn (hT j _).1 (fun h0 => hx (Or.inl h0))
      ((hT j _).2.trans hθ)⟩
  refine ⟨T,
    { circleTube := ?_
      sphereTube := ?_
      disjoint_circles := pairwise_disjoint_append h.disjoint_circles ?_ ?_
      disjoint_spheres := pairwise_disjoint_append ?_ h'.disjoint_spheres ?_
      isLocalDiffeomorphAt := fun x hx => ?_
      preservesAt := fun x hx => ?_
      injOn := ?_
      image_eq := ?_
      map_tube := ?_
      map_inEnd := fun a => (congrArg K' (h.map_inEnd a)).trans (h'.map_inEnd a)
      map_outEnd := fun b => (congrArg K' (h.map_outEnd b)).trans (h'.map_outEnd b) }⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using h.circleTube i
    | right j =>
      simpa [T] using (h'.circleTube j).comp (fun p => (hk _ (hUc j p)).2.2.1)
        (fun p => (hk _ (hUc j p)).2.2.2) (by
          rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
          rw [← (hT j p).2, ← (hT j q).2]
          exact congrArg K e)
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simpa using (h.sphereTube i).comp (fun q => h'.isLocalDiffeomorphAt _ (hGc i q))
        (fun q => h'.preservesAt _ (hGc i q)) (h'.injOn.mono (range_subset_iff.2 (hGc i)))
    | right j => simpa using h'.sphereTube j
  · intro j l hjl
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    refine disjoint_left.1 (h'.disjoint_circles hjl) (mem_range_self p) ⟨q, ?_⟩
    rw [← (hT l q).2, hq, (hT j p).2]
  · intro i j
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
    have hp' := hT j p
    rw [hp] at hp'
    rcases eq_or_ne q.1 0 with hq | hq
    · refine hp'.1 (mem_iUnion.2 ⟨i, q.2, ?_⟩)
      show U i (0, q.2) = U i q
      rw [← hq]
    · have h3 := h.map_tube i q.1 hq q.2
      rw [Prod.mk.eta, hp'.2] at h3
      exact disjoint_left.1 (hd i j) (mem_range_self p) ⟨_, h3.symm⟩
  · intro i l hil
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (h.disjoint_spheres hil) (mem_range_self p)
      ⟨q, h'.injOn (hGc l q) (hGc i p) hq⟩
  · intro i j
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨s, hs⟩
    rcases eq_or_ne s.2 0 with hs0 | hs0
    · refine h'.apply_notMem (hGc i q) (mem_iUnion.2 ⟨j, s.1, ?_⟩)
      show G' j (s.1, 0) = K' (G i q)
      rw [← hs0]
      exact hs
    · obtain ⟨a, ha, θ, hθ⟩ := HandleCalculus.Wall.exists_meridian_coords hs0
      rw [← hθ, ← h'.map_tube j a ha θ] at hs
      exact disjoint_left.1 (hd i j) (mem_range_self _)
        ⟨q, (h'.injOn (h'.notMem_circleCores j (p := (a, θ)) ha) (hGc i q) hs).symm⟩
  · rw [circleCores_append] at hx
    exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt x (hsplit x hx).1)
      (h'.isLocalDiffeomorphAt _ (hsplit x hx).2)
  · rw [circleCores_append] at hx
    exact Manifold.Orientation.PreservesAt.comp (h'.preservesAt _ (hsplit x hx).2)
      (h.preservesAt x (hsplit x hx).1)
      ((h'.isLocalDiffeomorphAt _ (hsplit x hx).2).contMDiffAt.mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt x (hsplit x hx).1).contMDiffAt.mdifferentiableAt (by simp))
  · rw [circleCores_append]
    exact fun x hx y hy e => h.injOn (hsplit x hx).1 (hsplit y hy).1
      (h'.injOn (hsplit x hx).2 (hsplit y hy).2 e)
  · rw [circleCores_append, sphereCores_append, sphereCores_comp]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun z hz => ?_
    · obtain ⟨h1, h2⟩ := hsplit x hx
      rintro (⟨y, hy, he⟩ | hc)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
        exact h.apply_notMem h1 (mem_iUnion.2 ⟨i, s, h'.injOn (hGc i _) h2 he⟩)
      · exact h'.apply_notMem h2 hc
    · obtain ⟨y, hy, rfl⟩ := h'.image_eq.symm.subset fun hc => hz (Or.inr hc)
      have hyG : y ∉ sphereCores G := fun hc => hz (Or.inl ⟨y, hc, rfl⟩)
      obtain ⟨h1, h2, -⟩ := hk y hyG
      refine ⟨k y, ?_, congrArg K' h2⟩
      rintro (hc | hc)
      · exact h1 hc
      · obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hc
        refine hy (mem_iUnion.2 ⟨j, θ, ?_⟩)
        show U' j (0, θ) = y
        rw [← (hT j _).2, ← h2]
        exact congrArg K hθ
  · intro i a ha θ
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, Function.comp_apply]
      exact congrArg K' (h.map_tube i a ha θ)
    | right j =>
      simp only [Fin.append_right, Function.comp_apply]
      exact (congrArg K' (hT j (a, θ)).2).trans (h'.map_tube j a ha θ)

end SimplyConnectedFour

end
