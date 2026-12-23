/-
Fields along the rays through a tuple of points.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.Manifold3.MeetingRays

/-!
# Fields along the rays through a tuple of points

Let two open handlebodies have one boundary surface, and take a tuple of points on the circles of
the one and of the other.  Near the trajectories of the second handlebody that start at these points
and at the basepoint there are fields which continue the constant ones of the first handlebody.

## Main definitions and result

* `Manifold3.pointedTuple a z θ`: the basepoint and the points with the angles `θ` on the circles.
* `Manifold3.IsMeeting k₁ k₂ w₂ e₁ p e₂ Ω U`: the fields `U i` on `Ω i` along the trajectories
  of the points `p i`.
* `Manifold3.exists_isMeeting`: they exist.
-/

open Set Function Topology
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The basepoint `z` and the points with the angles `θ` on the circles `a`. -/
def pointedTuple {S : Type} {d : ℕ} (a : Fin d → Circle → S) (z : S) (θ : Fin d → Circle)
    (i : Option (Fin d)) : S :=
  i.elim z fun i => a i (θ i)

variable {S V₁ V₂ : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace V₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁]
  [TopologicalSpace V₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂] [IsManifold (𝓡 3) ∞ V₂]

/-- The open sets `Ω i` are disjoint neighbourhoods of the rays of the second handlebody that start
at the points `p i` of the surface, and contain the zeros of its gradient-like field `w₂`.  The
fields `U i` on them continue the constant fields of the rays of the first handlebody, and the
opposite of `w₂` is a multiple of them, with a factor between zero and one, on the rays only. -/
structure IsMeeting {ι : Type} (k₁ : S × ℝ → V₁) (k₂ : S × ℝ → V₂)
    (w₂ : ∀ y : V₂, TangentSpace (𝓡 3) y)
    (e₁ : ι → OpenPartialHomeomorph V₁ (EuclideanSpace ℝ (Fin 3))) (p : ι → S)
    (e₂ : ι → OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3))) (Ω : ι → Set V₂)
    (U : ι → ∀ y : V₂, TangentSpace (𝓡 3) y) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ i, IsOpen (Ω i)
  /-- They are disjoint. -/
  disjoint : Pairwise (Disjoint on Ω)
  /-- They contain the zeros. -/
  exists_mem : ∀ y, w₂ y = 0 → ∃ i, y ∈ Ω i
  /-- The charts are those of the rays. -/
  exists_isRayChart : ∀ i, ∃ K c n, IsRayChart k₂ w₂ K c n (e₂ i) ∧ p i ∈ K
  /-- The sets contain the rays. -/
  ray_subset : ∀ i, ray (e₂ i) (e₂ i (k₂ (p i, 0))) ⊆ Ω i
  /-- The fields are continuous. -/
  continuousOn : ∀ i, ContinuousOn (fun y => (⟨y, U i y⟩ : TangentBundle (𝓡 3) V₂))
    (Ω i ∩ (k₂ '' (univ ×ˢ Ioi 0))ᶜ)
  /-- On the surface they agree with the constant ones of the first handlebody. -/
  exists_eq : ∀ i q, k₂ (q, 0) ∈ Ω i → k₁ (q, 0) ∈ (e₁ i).source ∧
    ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) q) (α : ℝ),
      rayField (e₁ i) (e₁ i (k₁ (p i, 0))) (k₁ (q, 0)) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₁ (q, 0) (Z, α) ∧
      U i (k₂ (q, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ (q, 0) (Z, -α)
  /-- Where the gradient-like field is a multiple of them. -/
  lt_one : ∀ i, ∀ y ∈ Ω i ∩ (k₂ '' (univ ×ˢ Ioi 0))ᶜ, ∀ g ∈ Icc (0 : ℝ) 1, -w₂ y = g • U i y →
    y ∈ ray (e₂ i) (e₂ i (k₂ (p i, 0))) ∧ g < 1

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [CompactSpace S] [IsManifold (𝓡 3) ∞ V₁]
  [T2Space V₂] {d : ℕ} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oV₁ : Manifold.Orientation (𝓡 3) V₁} {oV₂ : Manifold.Orientation (𝓡 3) V₂}
  {a b : Fin d → Circle → S} {z : S} {k₁ : S × ℝ → V₁} {k₂ : S × ℝ → V₂}
  {w₁ : ∀ y : V₁, TangentSpace (𝓡 3) y} {w₂ : ∀ y : V₂, TangentSpace (𝓡 3) y}
  {c₁ : Option (Fin d) → V₁} {c₂ : Option (Fin d) → V₂}
  {e₁ : Option (Fin d) → OpenPartialHomeomorph V₁ (EuclideanSpace ℝ (Fin 3))}
  {e₂ : Option (Fin d) → OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3))}

/-- **The fields along the rays through a tuple.**  The tuple lies on the circles `a` of the first
handlebody and on the torus of the circles `b` of the second one. -/
theorem exists_isMeeting (hV₁ : IsOpenHandlebody oS oV₁ a k₁) (hV₂ : IsOpenHandlebody oS oV₂ b k₂)
    (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁) (hw₂ : IsHandlebodyField b z k₂ w₂ c₂ e₂)
    {θ : Fin d → Circle}
    (hθ : SymmetricProductSpace.mk (fun i => a i (θ i)) ∈ torus (range ∘ b)) :
    ∃ (e : Option (Fin d) → OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3)))
      (Ω : Option (Fin d) → Set V₂) (U : Option (Fin d) → ∀ y : V₂, TangentSpace (𝓡 3) y),
      IsMeeting k₁ k₂ w₂ e₁ (pointedTuple a z θ) e Ω U := by
  obtain ⟨p', hp', h⟩ := hθ
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h.symm
  -- the ray with the number `i` continues in the ray with the number `τ i` of the other handlebody
  let τ : Option (Fin d) → Option (Fin d) := Option.map σ.symm
  have hτ : Injective τ := Option.map_injective σ.symm.injective
  have hτs (i) : τ (i.map σ) = i := by simp [τ, Option.map_map]
  have hK (i : Option (Fin d)) :
      pointedTuple a z θ i ∈ (τ i).elim {z} fun l => range (b l) := by
    rcases i with _ | i
    · exact rfl
    · have h1 := hp' (σ.symm i)
      simp only [comp_apply, Equiv.apply_symm_apply] at h1
      exact h1
  have key (i : Option (Fin d)) := by
    have h₁ := hw₁.isRayChart i
    have h₂ := hw₂.isRayChart (τ i)
    rw [show ((τ i).elim 0 fun _ => 1) = i.elim 0 fun _ => 1 by cases i <;> rfl] at h₂
    exact h₁.exists_meetingField h₂ hV₁ hV₂ hw₁.apply_end hw₂.apply_end
      (p := pointedTuple a z θ i) (by cases i; exacts [rfl, mem_range_self _]) (hK i)
  choose Ω U hΩ hray hU hsurf hpar using key
  have hsub (i) : ray (e₂ (τ i)) (e₂ (τ i) (k₂ (pointedTuple a z θ i, 0))) ⊆ (e₂ (τ i)).source := by
    intro y hy
    rcases ((hw₂.isRayChart (τ i)).mem_ray_iff (hK i)).1 hy with rfl | ⟨t, ht, rfl⟩
    · exact (hw₂.isRayChart (τ i)).mem_source
    · exact (hw₂.isRayChart (τ i)).end_mem_source _ (hK i) t (ht.trans zero_le_one)
  refine ⟨fun i => e₂ (τ i), fun i => Ω i ∩ (e₂ (τ i)).source, U, ?_⟩
  exact {
    isOpen := fun i => (hΩ i).inter (e₂ (τ i)).open_source
    disjoint := fun i l hil => (hw₂.disjoint (hτ.ne hil)).mono inter_subset_right inter_subset_right
    exists_mem := fun y hy => by
      obtain ⟨i, rfl⟩ := hw₂.exists_eq_of_eq_zero y hy
      have h1 := ((hw₂.isRayChart (τ (i.map σ))).mem_ray_iff (hK _)).2 (.inl rfl)
      have h2 := mem_inter (hray _ h1) (hsub _ h1)
      exact ⟨i.map σ, by simpa only [hτs] using h2⟩
    exists_isRayChart := fun i => ⟨_, _, _, hw₂.isRayChart (τ i), hK i⟩
    ray_subset := fun i => subset_inter (hray i) (hsub i)
    continuousOn := fun i => (hU i).mono (inter_subset_inter_left _ inter_subset_left)
    exists_eq := fun i q hq => hsurf i q hq.1
    lt_one := fun i y hy => hpar i y hy.1.1 hy.2 }

end Manifold3
