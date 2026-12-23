/-
The topology of a surgery on necks.
-/
import Canon.Lemmas.Manifold.ClopenPart
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Riemannian.Surgery.Existence.PostManifold
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.CutTopology

/-!
# The topology of a surgery

Let `B` and `C` complete the outer and the inner part of a closed three-manifold `M` cut along
spheres (`Riemannian.Surgery.IsCapped`), as given by `Riemannian.Surgery.exists_postManifold`.

* `Riemannian.Surgery.isSphericalSpaceForm_of_isCapped`: if the components with finite fundamental
  groups of `C`, and of `B` over a component of `M`, are spherical space forms, so is that
  component as soon as its fundamental group is finite.
* `Riemannian.Surgery.exists_diffeomorph_component_of_isCapped`: an irreducible component of `M`
  is the three-sphere or a component of `B` or of `C`.
-/

open Set Metric Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Riemannian.Surgery

open Coord (Space)

section Component

variable {M A : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace A] [T2Space A]
  [CompactSpace A] [ChartedSpace (Space 3) A] [IsManifold (𝓡 3) ∞ A] {ι : Type} [Finite ι]
  {φ : ι → Space 3 → M} {R : ℝ} {j : A → M} {i : ι × Bool → Space 3 → A}

/-- A component of a cut and capped manifold: what elliptisation and irreducibility give. -/
private theorem component_of_cut (hR : 1 < R)
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (Metric.ball 0 R))
    (hi : InjOn (fun p : (ι × Bool) × Space 3 => i p.1 p.2) (univ ×ˢ Metric.ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hjt : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x)
    (hjf : ∀ a x, 1 < ‖x‖ → ‖x‖ < R →
      j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x))
    (U : Opens M) (hU : IsClosed (U : Set M)) (hU' : IsConnected (U : Set M)) :
    ((∀ W : Opens A, IsClosed (W : Set A) → IsConnected (W : Set A) →
        (∀ x ∈ W, x ∉ ⋃ k, i k '' closedBall 0 1 → j x ∈ U) →
        ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W) →
      ∀ q : U, Finite (FundamentalGroup U q) → IsSphericalSpaceForm 3 U) ∧
    (Manifold3.IsIrreducible U →
      Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
        ∃ W : Opens A, IsClosed (W : Set A) ∧ IsConnected (W : Set A) ∧
          Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) := by
  classical
  have hR0 : 0 < R := one_pos.trans hR
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hU'
  obtain ⟨p⟩ : Nonempty U := inferInstance
  obtain ⟨e, he⟩ := exists_norm_eq (Space 3) zero_le_one
  have hesh : R⁻¹ < ‖e‖ ∧ ‖e‖ < R := he ▸ ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  -- a shell is inside the component or outside
  have hin : ∀ a, ∀ x ∈ {x : Space 3 | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}, (φ a x ∈ U ↔ φ a e ∈ U) := by
    intro a x hx
    have hsh : IsPreconnected {x : Space 3 | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := by
      simpa using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
        (b := R) (inv_nonneg.2 hR0.le)
    have h := (hsh.image _ (hφc a))
    constructor <;> intro hm
    · exact h.subset_isClopen ⟨hU, U.2⟩ ⟨_, mem_image_of_mem _ hx, hm⟩ (mem_image_of_mem _ hesh)
    · exact h.subset_isClopen ⟨hU, U.2⟩ ⟨_, mem_image_of_mem _ hesh, hm⟩ (mem_image_of_mem _ hx)
  have hinv : ∀ x : Space 3, 1 < ‖x‖ → ‖x‖ < R →
      R⁻¹ < ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ ∧
        ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ < R := fun x h1 h2 => by
    have hn : ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ = ‖x‖⁻¹ := by
      simpa using EuclideanGeometry.dist_inversion_center (0 : Space 3) x 1
    rw [hn]
    exact ⟨inv_strictAnti₀ (one_pos.trans h1) h2, (inv_lt_one_of_one_lt₀ h1).trans hR⟩
  have hmem : ∀ (k : ι × Bool) (x : Space 3), 1 < ‖x‖ → ‖x‖ < R →
      (j (i k x) ∈ U ↔ φ k.1 e ∈ U) := by
    rintro ⟨a, _ | _⟩ x h1 h2
    · rw [hjf a x h1 h2]
      exact hin a _ (hinv x h1 h2)
    · rw [hjt a x h1 h2]
      exact hin a x ⟨(inv_lt_one_of_one_lt₀ hR).trans h1, h2⟩
  obtain ⟨V, hVc, hV, hVi⟩ := exists_cappedPart hR hil hi hjl U.2 hU.isOpen_compl
    disjoint_compl_right (fun x _ => (em (j x ∈ (U : Set M)))) {k | φ k.1 e ∈ U}
    (fun k hk x h1 h2 => (hmem k x h1 h2).2 hk) (fun k hk x h1 h2 h => hk ((hmem k x h1 h2).1 h))
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc.isCompact
  -- the data of the component
  let κ : Type := {a : ι // φ a e ∈ U}
  have hsub : ∀ {k : ι × Bool} {x : Space 3}, ‖x‖ < R → i k x ∈ V → φ k.1 e ∈ U :=
    fun {k x} hx h => (hVi k x (mem_ball_zero_iff.2 hx)).1 h
  let φ' : κ → Space 3 → U := fun a x => if h : φ a.1 x ∈ U then ⟨_, h⟩ else p
  have hφ' : ∀ (a : κ), ∀ x ∈ {x : Space 3 | R⁻¹ < ‖x‖ ∧ ‖x‖ < R},
      (φ' a x : M) = φ a.1 x := fun a x hx => by
    simp only [φ', dif_pos ((hin a.1 x hx).2 a.2)]
  have hR0' : (0 : Space 3) ∈ Metric.ball (0 : Space 3) R := Metric.mem_ball_self hR0
  let i' : κ × Bool → Space 3 → V := fun k x =>
    if hx : x ∈ Metric.ball (0 : Space 3) R then ⟨i (k.1.1, k.2) x, (hVi _ x hx).2 k.1.2⟩
    else ⟨i (k.1.1, k.2) 0, (hVi _ 0 hR0').2 k.1.2⟩
  have hi' : ∀ k, ∀ x ∈ Metric.ball (0 : Space 3) R, (i' k x : A) = i (k.1.1, k.2) x :=
    fun k x hx => by simp only [i', dif_pos hx]
  let j' : V → U := fun v => if h : j v ∈ U then ⟨_, h⟩ else p
  have hj' : ∀ v : V, (v : A) ∉ ⋃ k, i k '' closedBall 0 1 → (j' v : M) = j v := fun v hv => by
    simp only [j', dif_pos (show j v ∈ U from (hV v hv).1 v.2)]
  have hcaps : (⋃ k, i' k '' closedBall 0 1)ᶜ =
      (Subtype.val ⁻¹' (⋃ k, i k '' closedBall 0 1)ᶜ : Set V) := by
    rw [preimage_compl]
    congr 1
    ext v
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨k, x, hx, rfl⟩
      exact ⟨(k.1.1, k.2), x, hx, (hi' k x (Metric.closedBall_subset_ball hR hx)).symm⟩
    · rintro ⟨⟨a, c⟩, x, hx, hxv⟩
      have hxR := Metric.closedBall_subset_ball hR hx
      exact ⟨(⟨a, hsub (mem_ball_zero_iff.1 hxR) (hxv ▸ v.2)⟩, c), x, hx,
        Subtype.ext ((hi' _ x hxR).trans hxv)⟩
  have hvalV := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := (∞ : WithTop ℕ∞)) V
  have hvalU := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := (∞ : WithTop ℕ∞)) U
  have hC := isClosed_iUnion_caps hR hil
  have hshell : ∀ {x : Space 3}, 1 < ‖x‖ → ‖x‖ < R → R⁻¹ < ‖x‖ ∧ ‖x‖ < R := fun h1 h2 =>
    ⟨(inv_lt_one_of_one_lt₀ hR).trans h1, h2⟩
  have h1 : ∀ a : κ, ContinuousOn (φ' a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := fun a =>
    IsInducing.subtypeVal.continuousOn_iff.2 ((hφc a.1).congr (hφ' a))
  have h2 : InjOn (fun q : κ × Space 3 => φ' q.1 q.2)
      (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) := by
    rintro ⟨a, x⟩ ⟨-, hx⟩ ⟨b, y⟩ ⟨-, hy⟩ h
    have h' := congrArg Subtype.val h
    simp only [hφ' a x hx, hφ' b y hy] at h'
    obtain ⟨hab, rfl⟩ := Prod.mk.inj (hφ (x₁ := (a.1, x)) (x₂ := (b.1, y))
      ⟨trivial, hx⟩ ⟨trivial, hy⟩ h')
    rw [Subtype.ext hab]
  have h3 : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i' k) (Metric.ball 0 R) := fun k => by
    rintro ⟨x, hx⟩
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hvalV _) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hil (k.1.1, k.2) ⟨x, hx⟩) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using (hi' k y hy).symm
  have h4 : InjOn (fun q : (κ × Bool) × Space 3 => i' q.1 q.2) (univ ×ˢ Metric.ball 0 R) := by
    rintro ⟨k, x⟩ ⟨-, hx⟩ ⟨l, y⟩ ⟨-, hy⟩ h
    have h' := congrArg Subtype.val h
    simp only [hi' k x hx, hi' l y hy] at h'
    obtain ⟨hkl, rfl⟩ := Prod.mk.inj (hi (x₁ := ((k.1.1, k.2), x)) (x₂ := ((l.1.1, l.2), y))
      ⟨trivial, hx⟩ ⟨trivial, hy⟩ h')
    rw [Prod.ext (Subtype.ext (Prod.mk.inj hkl).1) (Prod.mk.inj hkl).2]
  have h5 : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j' (⋃ k, i' k '' closedBall 0 1)ᶜ := by
    rw [hcaps]
    rintro ⟨v, hv⟩
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hvalU _) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hvalV v).comp (𝓡 3) M (hjl ⟨v.1, hv⟩)) ?_
    filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds hv] with w hw
      using (hj' w hw).symm
  have h6 : InjOn j' (⋃ k, i' k '' closedBall 0 1)ᶜ := by
    rw [hcaps]
    intro v hv w hw h
    exact Subtype.ext (hj hv hw ((hj' v hv).symm.trans ((congrArg Subtype.val h).trans
      (hj' w hw))))
  have h7 : j' '' (⋃ k, i' k '' closedBall 0 1)ᶜ = (⋃ a, φ' a '' sphere 0 1)ᶜ := by
    rw [hcaps]
    have hsph : ∀ {z : Space 3}, z ∈ sphere (0 : Space 3) 1 → R⁻¹ < ‖z‖ ∧ ‖z‖ < R := fun hz =>
      (mem_sphere_zero_iff_norm.1 hz).symm ▸ ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩ hmem'
      obtain ⟨a, z, hz, hza⟩ := mem_iUnion.1 hmem'
      have : j v ∈ ⋃ a, φ a '' sphere 0 1 := mem_iUnion.2 ⟨a.1, z, hz, by
        rw [← hj' v hv, ← hza, hφ' a z (hsph hz)]⟩
      exact (hjS.subset (mem_image_of_mem j hv)) this
    · intro hu
      have hu' : (u : M) ∈ (⋃ a, φ a '' sphere 0 1)ᶜ := fun hmem' => hu (by
        obtain ⟨a, z, hz, hza⟩ := mem_iUnion.1 hmem'
        have ha : φ a e ∈ U := (hin a z (hsph hz)).1 (hza ▸ u.2)
        exact mem_iUnion.2 ⟨⟨a, ha⟩, z, hz,
          Subtype.ext ((hφ' ⟨a, ha⟩ z (hsph hz)).trans hza)⟩)
      obtain ⟨x, hx, hxu⟩ := hjS.superset hu'
      let v : V := ⟨x, (hV x hx).2 (hxu ▸ u.2)⟩
      exact ⟨v, hx, Subtype.ext ((hj' v hx).trans hxu)⟩
  have hout : ∀ (k : κ × Bool) (x : Space 3), 1 < ‖x‖ → ‖x‖ < R →
      i (k.1.1, k.2) x ∉ ⋃ l, i l '' closedBall 0 1 := fun k x hx hx' hmem' => by
    obtain ⟨l, y, hy, hyx⟩ := mem_iUnion.1 hmem'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hi (x₁ := (l, y)) (x₂ := ((k.1.1, k.2), x))
      ⟨trivial, Metric.closedBall_subset_ball hR hy⟩ ⟨trivial, mem_ball_zero_iff.2 hx'⟩ hyx)
    exact (mem_closedBall_zero_iff.1 hy).not_gt hx
  have h8 : ∀ (a : κ) x, 1 < ‖x‖ → ‖x‖ < R → j' (i' (a, true) x) = φ' a x :=
    fun a x hx hx' => Subtype.ext (by
      have e1 := hi' (a, true) x (mem_ball_zero_iff.2 hx')
      rw [hj' _ (e1 ▸ hout (a, true) x hx hx'), e1, hφ' a x (hshell hx hx')]
      exact hjt a.1 x hx hx')
  have h9 : ∀ (a : κ) x, 1 < ‖x‖ → ‖x‖ < R →
      j' (i' (a, false) x) = φ' a (EuclideanGeometry.inversion 0 1 x) :=
    fun a x hx hx' => Subtype.ext (by
      have e1 := hi' (a, false) x (mem_ball_zero_iff.2 hx')
      rw [hj' _ (e1 ▸ hout (a, false) x hx hx'), e1, hφ' a _ (hinv x hx hx')]
      exact hjf a.1 x hx hx')
  constructor
  · intro hA q hq
    refine isSphericalSpaceForm_of_cut hR h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun W hW hW' r hr => ?_) q hq
    obtain ⟨W', hle, hWc, hWco, ⟨d⟩⟩ :=
      Manifold.exists_diffeomorph_opens_image (𝓡 3) ∞ hVc W hW hW'
    exact (hA W' hWc hWco (fun x hx hxc => (hV x hxc).1 (hle hx)) (d r) (Finite.of_surjective _
      (FundamentalGroup.map_homeomorph_bijective d.toHomeomorph r).2)).of_diffeomorph d.symm
  · intro hirr
    rcases exists_diffeomorph_component_of_cut hR h1 h2 h3 h4 h5 h6 h7 h8 h9 hirr with
      h | ⟨W, hW, hW', ⟨d⟩⟩
    · exact .inl h
    · obtain ⟨W', -, hWc, hWco, ⟨d'⟩⟩ :=
        Manifold.exists_diffeomorph_opens_image (𝓡 3) ∞ hVc W hW hW'
      exact .inr ⟨W', hWc, hWco, ⟨d.trans d'⟩⟩

end Component

section Sum

variable {M B C : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace (Space 3) B]
  [IsManifold (𝓡 3) ∞ B] [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace (Space 3) C] [IsManifold (𝓡 3) ∞ C] {ι : Type} [Finite ι]
  {φ : ι → Space 3 → M} {R : ℝ} {K D : Set M} {jB : B → M} {ψ : ι → Space 3 → B} {jC : C → M}
  {ψ' : ι → Space 3 → C}

/-- Both facts about a component, from the two completions. -/
private theorem component_of_isCapped (hR : 1 < R)
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (hKD : Disjoint K D)
    (hu : K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ) (hB : IsCapped R φ K jB ψ)
    (hC : IsCapped R (fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) D jC ψ')
    (U : Opens M) (hU : IsClosed (U : Set M)) (hU' : IsConnected (U : Set M)) :
    ((∀ W : Opens B, IsClosed (W : Set B) → IsConnected (W : Set B) →
        (∀ b ∈ W, b ∉ ⋃ a, ψ a '' closedBall 0 1 → jB b ∈ U) →
        ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W) →
      (∀ W : Opens C, IsClosed (W : Set C) → IsConnected (W : Set C) →
        ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W) →
      ∀ q : U, Finite (FundamentalGroup U q) → IsSphericalSpaceForm 3 U) ∧
    (Manifold3.IsIrreducible U →
      Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
        (∃ W : Opens B, IsClosed (W : Set B) ∧ IsConnected (W : Set B) ∧
          Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∨
        ∃ W : Opens C, IsClosed (W : Set C) ∧ IsConnected (W : Set C) ∧
          Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) := by
  let i : ι × Bool → Space 3 → B ⊕ C := fun k x =>
    if k.2 then .inl (ψ k.1 x) else .inr (ψ' k.1 x)
  let j : B ⊕ C → M := Sum.elim jB jC
  have hcapsB : ∀ b : B, Sum.inl b ∈ ⋃ k, i k '' closedBall 0 1 ↔
      b ∈ ⋃ a, ψ a '' closedBall 0 1 := fun b => by
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨a, _ | _⟩, x, hx, h⟩
      · simp [i] at h
      · exact ⟨a, x, hx, Sum.inl_injective h⟩
    · rintro ⟨a, x, hx, rfl⟩
      exact ⟨(a, true), x, hx, rfl⟩
  have hcapsC : ∀ c : C, Sum.inr c ∈ ⋃ k, i k '' closedBall 0 1 ↔
      c ∈ ⋃ a, ψ' a '' closedBall 0 1 := fun c => by
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨a, _ | _⟩, x, hx, h⟩
      · exact ⟨a, x, hx, Sum.inr_injective h⟩
      · simp [i] at h
    · rintro ⟨a, x, hx, rfl⟩
      exact ⟨(a, false), x, hx, rfl⟩
  have hinl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sum.inl : B → B ⊕ C) := fun b =>
    isLocalDiffeomorphAt_comp_inl_iff.2
      ((Diffeomorph.refl (𝓡 3) (B ⊕ C) ∞).isLocalDiffeomorph (Sum.inl b))
  have hinr : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sum.inr : C → B ⊕ C) := fun c =>
    isLocalDiffeomorphAt_comp_inr_iff.2
      ((Diffeomorph.refl (𝓡 3) (B ⊕ C) ∞).isLocalDiffeomorph (Sum.inr c))
  have hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (Metric.ball 0 R) := by
    rintro ⟨a, _ | _⟩ x
    · exact (hC.isLocalDiffeomorphOn_cap a x).comp (𝓡 3) (B ⊕ C) (hinr _)
    · exact (hB.isLocalDiffeomorphOn_cap a x).comp (𝓡 3) (B ⊕ C) (hinl _)
  have hi : InjOn (fun p : (ι × Bool) × Space 3 => i p.1 p.2) (univ ×ˢ Metric.ball 0 R) := by
    rintro ⟨⟨a, _ | _⟩, x⟩ ⟨-, hx⟩ ⟨⟨a', _ | _⟩, x'⟩ ⟨-, hx'⟩ h <;>
      simp only [i, Bool.false_eq_true, if_false, if_true, reduceCtorEq, Sum.inr.injEq,
        Sum.inl.injEq] at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hC.injOn_cap (x₁ := (a, x)) (x₂ := (a', x'))
        ⟨trivial, hx⟩ ⟨trivial, hx'⟩ h)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hB.injOn_cap (x₁ := (a, x)) (x₂ := (a', x'))
        ⟨trivial, hx⟩ ⟨trivial, hx'⟩ h)
      rfl
  have hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ := by
    rintro ⟨b | c, h⟩
    · exact isLocalDiffeomorphAt_comp_inl_iff.1
        (hB.isLocalDiffeomorphOn ⟨b, fun hb => h ((hcapsB b).2 hb)⟩)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1
        (hC.isLocalDiffeomorphOn ⟨c, fun hc => h ((hcapsC c).2 hc)⟩)
  have himgB : ∀ b : B, Sum.inl b ∉ ⋃ k, i k '' closedBall 0 1 → jB b ∈ K := fun b hb =>
    hB.image_eq.subset (mem_image_of_mem jB fun h => hb ((hcapsB b).2 h))
  have himgC : ∀ c : C, Sum.inr c ∉ ⋃ k, i k '' closedBall 0 1 → jC c ∈ D := fun c hc =>
    hC.image_eq.subset (mem_image_of_mem jC fun h => hc ((hcapsC c).2 h))
  have hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ := by
    rintro (b | c) hx (b' | c') hy h
    · exact congrArg _ (hB.injOn (fun h' => hx ((hcapsB b).2 h'))
        (fun h' => hy ((hcapsB b').2 h')) h)
    · exact absurd (show jB b ∈ D from (show jB b = jC c' from h) ▸ himgC c' hy)
        (disjoint_left.1 hKD (himgB b hx))
    · exact absurd (show jB b' ∈ D from (show jC c = jB b' from h) ▸ himgC c hx)
        (disjoint_left.1 hKD (himgB b' hy))
    · exact congrArg _ (hC.injOn (fun h' => hx ((hcapsC c).2 h'))
        (fun h' => hy ((hcapsC c').2 h')) h)
  have hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ := by
    rw [← hu]
    ext y
    constructor
    · rintro ⟨b | c, hx, rfl⟩
      exacts [.inl (himgB b hx), .inr (himgC c hx)]
    · rintro (h | h)
      · obtain ⟨b, hb, rfl⟩ := hB.image_eq.superset h
        exact ⟨.inl b, fun h' => hb ((hcapsB b).1 h'), rfl⟩
      · obtain ⟨c, hc, rfl⟩ := hC.image_eq.superset h
        exact ⟨.inr c, fun h' => hc ((hcapsC c).1 h'), rfl⟩
  -- a component of the disjoint union is a component of one of the two
  have hsplit : ∀ W : Opens (B ⊕ C), IsClosed (W : Set (B ⊕ C)) → IsConnected (W : Set (B ⊕ C)) →
      (∃ W' : Opens B, IsClosed (W' : Set B) ∧ IsConnected (W' : Set B) ∧
        (∀ b ∈ W', Sum.inl b ∈ W) ∧ Nonempty (W' ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∨
      ∃ W' : Opens C, IsClosed (W' : Set C) ∧ IsConnected (W' : Set C) ∧
        Nonempty (W' ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) := by
    intro W hW hW'
    rcases hW'.isPreconnected.subset_or_subset isOpen_range_inl isOpen_range_inr
      isCompl_range_inl_range_inr.disjoint (fun x _ => by rcases x with b | c <;> simp) with h | h
    · refine .inl ⟨⟨Sum.inl ⁻¹' (W : Set (B ⊕ C)), W.2.preimage continuous_inl⟩,
        hW.preimage continuous_inl, ?_, fun _ hb => hb, ?_⟩
      · obtain ⟨x, hx⟩ := hW'.1
        obtain ⟨b, rfl⟩ := h hx
        refine ⟨⟨b, hx⟩, (IsEmbedding.inl (X := B) (Y := C)).isInducing.isPreconnected_image.1 ?_⟩
        simpa [image_preimage_eq_inter_range, inter_eq_self_of_subset_left h] using hW'.2
      · obtain ⟨Φ, -⟩ := Manifold.exists_diffeomorph_opens (n := ∞) (I := 𝓡 3) (J := 𝓡 3)
          (j := (Sum.inl : B → B ⊕ C)) (V := ⟨_, W.2.preimage continuous_inl⟩) (U := W)
          (fun b _ => hinl b) Sum.inl_injective.injOn
          (by simp [image_preimage_eq_inter_range, inter_eq_self_of_subset_left h])
        exact ⟨Φ⟩
    · refine .inr ⟨⟨Sum.inr ⁻¹' (W : Set (B ⊕ C)), W.2.preimage continuous_inr⟩,
        hW.preimage continuous_inr, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hW'.1
        obtain ⟨c, rfl⟩ := h hx
        refine ⟨⟨c, hx⟩, (IsEmbedding.inr (X := B) (Y := C)).isInducing.isPreconnected_image.1 ?_⟩
        simpa [image_preimage_eq_inter_range, inter_eq_self_of_subset_left h] using hW'.2
      · obtain ⟨Φ, -⟩ := Manifold.exists_diffeomorph_opens (n := ∞) (I := 𝓡 3) (J := 𝓡 3)
          (j := (Sum.inr : C → B ⊕ C)) (V := ⟨_, W.2.preimage continuous_inr⟩) (U := W)
          (fun c _ => hinr c) Sum.inr_injective.injOn
          (by simp [image_preimage_eq_inter_range, inter_eq_self_of_subset_left h])
        exact ⟨Φ⟩
  have hcut := component_of_cut hR hφ hφc hil hi hjl hj hjS hB.apply_cap hC.apply_cap U hU hU'
  constructor
  · intro hgB hgC
    refine hcut.1 fun W hW hW' hWU q hq => ?_
    rcases hsplit W hW hW' with ⟨X, hX, hX', hXW, ⟨d⟩⟩ | ⟨X, hX, hX', ⟨d⟩⟩
    · exact (hgB X hX hX'
        (fun b hb hbc => hWU _ (hXW b hb) fun hmem => hbc ((hcapsB b).1 hmem)) (d.symm q) (Finite.of_surjective _
        (FundamentalGroup.map_homeomorph_bijective d.symm.toHomeomorph q).2)).of_diffeomorph d
    · exact (hgC X hX hX' (d.symm q) (Finite.of_surjective _
        (FundamentalGroup.map_homeomorph_bijective d.symm.toHomeomorph q).2)).of_diffeomorph d
  · intro hirr
    rcases hcut.2 hirr with h | ⟨W, hW, hW', ⟨d⟩⟩
    · exact .inl h
    · rcases hsplit W hW hW' with ⟨X, hX, hX', -, ⟨d'⟩⟩ | ⟨X, hX, hX', ⟨d'⟩⟩
      exacts [.inr (.inl ⟨X, hX, hX', ⟨d.trans d'.symm⟩⟩),
        .inr (.inr ⟨X, hX, hX', ⟨d.trans d'.symm⟩⟩)]

/-- **Elliptisation passes back over a surgery.**  If the components with finite fundamental groups
of the inner completion, and of the outer one over a component `U` of the cut manifold, are
spherical space forms, so is `U` as soon as its fundamental group is finite. -/
theorem isSphericalSpaceForm_of_isCapped (hR : 1 < R)
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (hKD : Disjoint K D)
    (hu : K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ) (hB : IsCapped R φ K jB ψ)
    (hC : IsCapped R (fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) D jC ψ')
    (U : Opens M) (hU : IsClosed (U : Set M)) (hU' : IsConnected (U : Set M))
    (hgB : ∀ W : Opens B, IsClosed (W : Set B) → IsConnected (W : Set B) →
      (∀ b ∈ W, b ∉ ⋃ a, ψ a '' closedBall 0 1 → jB b ∈ U) →
      ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W)
    (hgC : ∀ W : Opens C, IsClosed (W : Set C) → IsConnected (W : Set C) →
      ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W) (q : U)
    (hq : Finite (FundamentalGroup U q)) : IsSphericalSpaceForm 3 U :=
  (component_of_isCapped hR hφ hφc hKD hu hB hC U hU hU').1 hgB hgC q hq

/-- **An irreducible component survives a surgery**: it is the three-sphere or a component of one
of the two completions. -/
theorem exists_diffeomorph_component_of_isCapped (hR : 1 < R)
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (hKD : Disjoint K D)
    (hu : K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ) (hB : IsCapped R φ K jB ψ)
    (hC : IsCapped R (fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) D jC ψ')
    (U : Opens M) (hU : IsClosed (U : Set M)) (hU' : IsConnected (U : Set M))
    (hirr : Manifold3.IsIrreducible U) :
    Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ W : Opens B, IsClosed (W : Set B) ∧ IsConnected (W : Set B) ∧
        Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∨
      ∃ W : Opens C, IsClosed (W : Set C) ∧ IsConnected (W : Set C) ∧
        Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) :=
  (component_of_isCapped hR hφ hφc hKD hu hB hC U hU hU').2 hirr

end Sum

end Riemannian.Surgery

end
