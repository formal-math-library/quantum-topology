import Canon.Lemmas.Links3.Proofs.Skein.Tangles.RunningCores
import Canon.Lemmas.Skein.Wall.ExchangeParam

/-!
# Cores of two systems of bands

Two systems of bands run along each other outside a closed set.  They have cores with the same
framed points there, for every choice of the states.

## Main result

* `Published3.Links.Tangles.exists_cores_pair`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Cores of two systems of bands**, one of them with several states. -/
theorem exists_cores_pair {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hh : ∀ x, ∀ t ∈ coreDom (n := n) (m := m) x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1)
    (hh' : ∀ x, ∀ t ∈ coreDom (n := n') (m := m') x, (core c' a' x t).2 ∈ Ioo (0 : ℝ) 1)
    {K : Set (F × ℝ)} (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p ∈ Skein.bandSystemSet c' a' → p.1 ∉ (𝓡∂ 2).boundary F)
    (hsub : Skein.bandSystemSet c a \ K ⊆ Skein.bandSystemSet c' a')
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ K →
      (core c a x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c a c' a' x s)
    (hrun' : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
      (core c' a' x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c' a' c a x s)
    (htr : ∀ j b, a j (endTime b, 0) ∈ K →
      (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {B : Type*} [Finite B] (σ : B → Fin m → Bool → ℤˣ) (σ' : Fin m' → Bool → ℤˣ) :
    ∃ (α : B → Canon.Skein.StatedTangle F) (β : Canon.Skein.StatedTangle F),
      (∀ b, Represents (α b) (Skein.StatedTangle.ofParam h (σ b))) ∧
      Represents β (Skein.StatedTangle.ofParam h' σ') ∧
      (∀ b z, z.proj ∈ K → (z ∈ (α b).support ↔ ∃ x, ∃ t ∈ coreDom (n := n) (m := m) x,
        crossFrame κ (fun s => Sum.elim c a x (t, s)) = z)) ∧
      (∀ z, z.proj ∈ K → (z ∈ β.support ↔ ∃ x, ∃ t ∈ coreDom (n := n') (m := m') x,
        crossFrame κ (fun s => Sum.elim c' a' x (t, s)) = z)) ∧
      (∀ b z, z.proj ∉ K → (z ∈ (α b).support ↔ z ∈ β.support)) ∧
      (∀ b, (α b).statedEnds = {e | (∃ z ∈ (α b).support, z.proj = e.1) ∧
        e.1 ∈ Skein.bandEnds a (σ b) e.2}) ∧
      β.statedEnds = {e | (∃ z ∈ β.support, z.proj = e.1) ∧
        e.1 ∈ Skein.bandEnds a' σ' e.2} := by
  have hend : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
      (_ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (j : Fin m) (b : Bool),
      a j (endTime b, 0) ∈ Skein.bandSystemSet c a ∧
        (a j (endTime b, 0)).1 ∈ (𝓡∂ 2).boundary F := by
    intro n m c a h j b
    refine ⟨.inr (mem_iUnion.2 ⟨j, _, ⟨endTime_mem b, by norm_num⟩, rfl⟩), ?_⟩
    refine (h.2.1 j (endTime b) ?_ 0 (by norm_num)).1
    cases b <;> simp [endTime]
  obtain ⟨α, h1, h2, h3, h4⟩ := exists_cores (ι := Option B)
    (N := fun i => i.elim n' fun _ => n) (M := fun i => i.elim m' fun _ => m)
    (c := fun i => match i with | none => c' | some _ => c)
    (a := fun i => match i with | none => a' | some _ => a) none
    (fun i => match i with | none => h' | some _ => h)
    (fun i => match i with | none => hh' | some _ => hh) hK hKb
    (fun i => match i with | none => sdiff_subset | some _ => hsub)
    (fun i i' => match i, i' with
      | none, none => fun x s hs _ hb => .refl _ _ (h'.mem_interior_coreDom hs hb)
      | none, some _ => hrun'
      | some _, none => hrun
      | some _, some _ => fun x s hs _ hb => .refl _ _ (h.mem_interior_coreDom hs hb))
    (fun i => match i with
      | none => fun j b hm => absurd (hend h' j b).2 (hKb _ hm (hend h' j b).1)
      | some _ => htr) hκ
    (fun i => match i with | none => σ' | some b => σ b)
  exact ⟨fun b => α (some b), α none, fun b => h1 (some b), h1 none, fun b => h2 (some b), h2 none,
    fun b z hz => ⟨fun h => h3 _ _ z h hz, fun h => h3 _ _ z h hz⟩, fun b => h4 (some b), h4 none⟩

end Published3.Links.Tangles
