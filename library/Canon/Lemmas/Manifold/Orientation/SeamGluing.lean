/-
The orientation of a manifold glued from two oriented manifolds along collars of a common face.
-/
import Canon.Lemmas.Bordism.GluingOrientation

/-!
# Orientation of a manifold glued along a face with boundary

`Manifold.Orientation.existsUnique_of_collarGluing` orients a manifold glued from two oriented
manifolds with boundary along a closed manifold in their boundaries.  This file proves the same
statement for arbitrary models with corners: the two pieces, the glued manifold and the common
face may have boundary and corners, as for bordisms between bordisms, which are glued along a
bordism.  The proof is the same: the orientation is defined on each tangent space by the two
inclusions away from the face and by the bicollar along it, and it is locally constant in charts
because each of the three maps is a local diffeomorphism carrying an orientation to it.

## Main results

* `Manifold.Orientation.existsUnique_of_seamGluing`: the orientation of a manifold glued along a
  face.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {A : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace H B] [IsManifold I ∞ B]
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Orientation of a manifold glued along a face.**  Let `A`, `B` be oriented manifolds, with
boundary and corners, with collars `c₁ : [0, ∞) × N → A`, which reverses the product
orientation, and `c₂ : [0, ∞) × N → B`, which preserves it, of a compact oriented manifold `N`,
itself with boundary and corners.  Let `j₁ : A → X` and `j₂ : B → X` be injective maps whose
images cover the manifold `X` and meet exactly in the points
`j₁ (c₁ (0, y)) = j₂ (c₂ (0, y))`, which are local diffeomorphisms off these points, and such
that the bicollar `ℝ × N → X`, equal to `j₁ (c₁ (-s, y))` for `s ≤ 0` and to `j₂ (c₂ (s, y))`
for `s > 0`, is a local diffeomorphism at the points `(0, y)`.  Then `X` has exactly one
orientation for which `j₁` and `j₂` preserve orientation off the seam. -/
theorem Orientation.existsUnique_of_seamGluing
    (oA : Orientation I A) (oB : Orientation I B)
    (oN : Orientation J N)
    {c₁ : EuclideanHalfSpace 1 × N → A} {c₂ : EuclideanHalfSpace 1 × N → B}
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (hc₁i : Injective c₁)
    (hc₁o : (BordismB.halfLine.prod oN).Reverses oA c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hc₂i : Injective c₂)
    (hc₂o : (BordismB.halfLine.prod oN).Preserves oB c₂)
    {j₁ : A → X} {j₂ : B → X} (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y : N, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    (h₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ j₁ a)
    (h₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ j₂ b)
    (hb : ∀ y : N, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
        else j₂ (c₂ (halfLineMk p.1, p.2))) (0, y)) :
    ∃! o : Orientation I X,
      (∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o j₂ b := by
  have hmem₁ := mem_image_halfLine_zero_iff c₁
  have hmem₂ := mem_image_halfLine_zero_iff c₂
  have hc₁c : Continuous c₁ := hc₁.contMDiff.continuous
  have hc₂c : Continuous c₂ := hc₂.contMDiff.continuous
  have hS₁ : IsClosed (c₁ '' {p | p.1.1 0 = 0}) := by
    have : c₁ '' {p | p.1.1 0 = 0} = range fun y : N => c₁ (halfLineMk 0, y) := by
      ext a
      rw [hmem₁ a]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [this]
    exact (isCompact_range (hc₁c.comp (by fun_prop))).isClosed
  have hS₂ : IsClosed (c₂ '' {p | p.1.1 0 = 0}) := by
    have : c₂ '' {p | p.1.1 0 = 0} = range fun y : N => c₂ (halfLineMk 0, y) := by
      ext a
      rw [hmem₂ a]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [this]
    exact (isCompact_range (hc₂c.comp (by fun_prop))).isClosed
  -- points of the open collars are off the seams
  have hoff₁ : ∀ p : ℝ × N, p.1 < 0 → c₁ (halfLineMk (-p.1), p.2) ∉ c₁ '' {p | p.1.1 0 = 0} := by
    intro p hp hmem
    obtain ⟨y, hy⟩ := (hmem₁ _).1 hmem
    have h0 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hc₁i hy)
    simp only [halfLineCoord_mk] at h0
    rw [max_eq_left (neg_pos.2 hp).le, max_self] at h0
    linarith
  have hoff₂ : ∀ p : ℝ × N, 0 < p.1 → c₂ (halfLineMk p.1, p.2) ∉ c₂ '' {p | p.1.1 0 = 0} := by
    intro p hp hmem
    obtain ⟨y, hy⟩ := (hmem₂ _).1 hmem
    have h0 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hc₂i hy)
    simp only [halfLineCoord_mk] at h0
    rw [max_eq_left hp.le, max_self] at h0
    linarith
  -- the tube and its two half collars
  obtain ⟨oT, hTpos, hTneg⟩ := BordismB.exists_orientation_tube oN
  have hg₁d : ∀ p : ℝ × N, p.1 < 0 → MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I
      (fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2)) p := fun p hp =>
    (hc₁.mdifferentiable (by simp) _).comp p (mdifferentiableAt_halfLineMk_neg_prod hp)
  have hg₂d : ∀ p : ℝ × N, 0 < p.1 → MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I
      (fun q : ℝ × N => c₂ (halfLineMk q.1, q.2)) p := fun p hp =>
    (hc₂.mdifferentiable (by simp) _).comp p (mdifferentiableAt_halfLineMk_prod hp)
  have hg₁ : ∀ p : ℝ × N, p.1 < 0 →
      oT.PreservesAt oA (fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2)) p := by
    intro p hp
    have h : (-(BordismB.halfLine.prod oN)).PreservesAt oA c₁ (halfLineMk (-p.1), p.2) := by
      obtain ⟨D, hD, hDo⟩ := hc₁o (halfLineMk (-p.1), p.2)
      exact ⟨D, hD, (_root_.Orientation.congr_neg D _).trans
        ((congrArg Neg.neg hDo).trans (neg_neg (oA.toFun (c₁ (halfLineMk (-p.1), p.2)))))⟩
    exact Orientation.PreservesAt.comp (f := fun q : ℝ × N => (halfLineMk (-q.1), q.2)) h
      (hTneg p hp) (hc₁.mdifferentiable (by simp) _) (mdifferentiableAt_halfLineMk_neg_prod hp)
  have hg₂ : ∀ p : ℝ × N, 0 < p.1 →
      oT.PreservesAt oB (fun q : ℝ × N => c₂ (halfLineMk q.1, q.2)) p := by
    intro p hp
    exact Orientation.PreservesAt.comp (f := fun q : ℝ × N => (halfLineMk q.1, q.2))
      (hc₂o (halfLineMk p.1, p.2)) (hTpos p hp) (hc₂.mdifferentiable (by simp) _)
      (mdifferentiableAt_halfLineMk_prod hp)
  -- the bicollar
  set β : ℝ × N → X := fun p => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
    else j₂ (c₂ (halfLineMk p.1, p.2)) with hβ
  have hβ0 : ∀ y : N, β (0, y) = j₁ (c₁ (halfLineMk 0, y)) := fun y => by simp [hβ]
  have hβ0' : ∀ y : N, β (0, y) = j₂ (c₂ (halfLineMk 0, y)) := fun y =>
    (hβ0 y).trans ((heq _ _).2 ⟨y, rfl, rfl⟩)
  have hβneg : ∀ p : ℝ × N, p.1 < 0 →
      β =ᶠ[𝓝 p] j₁ ∘ fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2) := by
    intro p hp
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    have hq' : q.1 < 0 := hq
    simp [hβ, hq'.le]
  have hβpos : ∀ p : ℝ × N, 0 < p.1 →
      β =ᶠ[𝓝 p] j₂ ∘ fun q : ℝ × N => c₂ (halfLineMk q.1, q.2) := by
    intro p hp
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    have hq' : 0 < q.1 := hq
    simp [hβ, not_le.2 hq']
  -- the orientation of each tangent space of `X`
  have hex : ∀ x : X, ∃ w : _root_.Orientation ℝ (E)
      (Fin (finrank ℝ E)),
      (∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → j₁ a = x →
        CarriesOrientation (E := E)
          (E' := E) (oA.toFun a) w
          (mfderiv I I j₁ a)) ∧
      (∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → j₂ b = x →
        CarriesOrientation (E := E)
          (E' := E) (oB.toFun b) w
          (mfderiv I I j₂ b)) ∧
      ∀ y : N, β (0, y) = x →
        CarriesOrientation (E := ℝ × F)
          (E' := E) (oT.toFun (0, y)) w
          (mfderiv (𝓘(ℝ, ℝ).prod J) I β (0, y)) := by
    intro x
    by_cases hx : ∃ y : N, β (0, y) = x
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨w, hw⟩ := exists_carriesOrientation (E := ℝ × F)
        (E' := E) (oT.toFun (0, y))
        (L := mfderiv (𝓘(ℝ, ℝ).prod J) I β (0, y))
        ((hb y).bijective_mfderiv (by simp))
      refine ⟨w, fun a ha hax => ?_, fun b hb' hbx => ?_, fun y' hy' => ?_⟩
      · exact absurd ((hmem₁ a).2 ⟨y, hj₁ (hax.trans (hβ0 y))⟩) ha
      · obtain ⟨y', -, hy'⟩ := (heq _ _).1 ((hβ0 y).symm.trans hbx.symm)
        exact absurd ((hmem₂ b).2 ⟨y', hy'⟩) hb'
      · have hyy : y' = y :=
          (Prod.mk.inj (hc₁i (hj₁ ((hβ0 y').symm.trans (hy'.trans (hβ0 y)))))).2
        subst hyy
        exact hw
    · have hx' : ∀ y : N, β (0, y) ≠ x := fun y hy => hx ⟨y, hy⟩
      have hxr : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
      rcases hxr with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ∉ c₁ '' {p | p.1.1 0 = 0} := by
          intro ha
          obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
          exact hx' y (hβ0 y)
        obtain ⟨w, hw⟩ := exists_carriesOrientation (E := E)
          (E' := E) (oA.toFun a)
          (L := mfderiv I I j₁ a) ((h₁ a ha).bijective_mfderiv (by simp))
        refine ⟨w, fun a' _ hax => ?_, fun b hb' hbx => ?_, fun y hy => absurd hy (hx' y)⟩
        · obtain rfl := hj₁ hax
          exact hw
        · obtain ⟨y', hy', -⟩ := (heq _ _).1 hbx.symm
          exact absurd ((hmem₁ a).2 ⟨y', hy'⟩) ha
      · have hb' : b ∉ c₂ '' {p | p.1.1 0 = 0} := by
          intro hb'
          obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
          exact hx' y (hβ0' y)
        obtain ⟨w, hw⟩ := exists_carriesOrientation (E := E)
          (E' := E) (oB.toFun b)
          (L := mfderiv I I j₂ b) ((h₂ b hb').bijective_mfderiv (by simp))
        refine ⟨w, fun a ha hax => ?_, fun b' _ hbx => ?_, fun y hy => absurd hy (hx' y)⟩
        · obtain ⟨y', -, hy'⟩ := (heq _ _).1 hax
          exact absurd ((hmem₂ b).2 ⟨y', hy'⟩) hb'
        · obtain rfl := hj₂ hbx
          exact hw
  choose τ hτ₁ hτ₂ hτ₃ using hex
  -- the bicollar carries the orientation of the tube to `τ`
  have hτβ : ∀ p : ℝ × N, CarriesOrientation (E := ℝ × F)
      (E' := E) (oT.toFun p) (τ (β p))
      (mfderiv (𝓘(ℝ, ℝ).prod J) I β p) := by
    intro p
    rcases lt_trichotomy p.1 0 with hp | hp | hp
    · have hd : mfderiv (𝓘(ℝ, ℝ).prod J) I β p =
          (mfderiv I I j₁ (c₁ (halfLineMk (-p.1), p.2))).comp
            (mfderiv (𝓘(ℝ, ℝ).prod J) I
              (fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2)) p) := by
        rw [(hβneg p hp).mfderiv_eq]
        exact mfderiv_comp p ((h₁ _ (hoff₁ p hp)).mdifferentiableAt (by simp)) (hg₁d p hp)
      have hv : β p = j₁ (c₁ (halfLineMk (-p.1), p.2)) := (hβneg p hp).self_of_nhds
      rw [hd, hv]
      exact CarriesOrientation.comp (E := ℝ × F) (E' := E) (E'' := E)
        (hτ₁ _ _ (hoff₁ p hp) rfl) (hg₁ p hp)
    · obtain ⟨s, y⟩ := p
      obtain rfl : s = 0 := hp
      exact hτ₃ _ y rfl
    · have hd : mfderiv (𝓘(ℝ, ℝ).prod J) I β p =
          (mfderiv I I j₂ (c₂ (halfLineMk p.1, p.2))).comp
            (mfderiv (𝓘(ℝ, ℝ).prod J) I
              (fun q : ℝ × N => c₂ (halfLineMk q.1, q.2)) p) := by
        rw [(hβpos p hp).mfderiv_eq]
        exact mfderiv_comp p ((h₂ _ (hoff₂ p hp)).mdifferentiableAt (by simp)) (hg₂d p hp)
      have hv : β p = j₂ (c₂ (halfLineMk p.1, p.2)) := (hβpos p hp).self_of_nhds
      rw [hd, hv]
      exact CarriesOrientation.comp (E := ℝ × F) (E' := E) (E'' := E)
        (hτ₂ _ _ (hoff₂ p hp) rfl) (hg₂ p hp)
  -- local constancy of `τ` in charts
  have hlcβ : ∀ y : N, ∀ᶠ x in 𝓝 (β (0, y)),
      ∃ D : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (β (0, y)),
        (∀ v, D v = tangentCoordChange I x (β (0, y)) x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ E)) D (τ x) =
            τ (β (0, y)) := fun y =>
    Orientation.eventually_map_tangentCoordChange_of_congr oT
      ((hb y).contMDiffAt.of_le (by simp))
      (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (hb y) hU) τ
      (Filter.Eventually.of_forall hτβ)
  have hlc : ∀ x₀ : X, ∀ᶠ x in 𝓝 x₀,
      ∃ D : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
        (∀ v, D v = tangentCoordChange I x x₀ x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ E)) D (τ x) =
            τ x₀ := by
    intro x₀
    have hx : x₀ ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
        rw [← hβ0 y]
        exact hlcβ y
      · refine Orientation.eventually_map_tangentCoordChange_of_congr oA
          ((h₁ a ha).contMDiffAt.of_le (by simp))
          (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (h₁ a ha) hU) τ ?_
        filter_upwards [hS₁.isOpen_compl.mem_nhds ha] with a' ha'
        exact hτ₁ _ a' ha' rfl
    · by_cases hb' : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
        rw [← hβ0' y]
        exact hlcβ y
      · refine Orientation.eventually_map_tangentCoordChange_of_congr oB
          ((h₂ b hb').contMDiffAt.of_le (by simp))
          (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (h₂ b hb') hU) τ ?_
        filter_upwards [hS₂.isOpen_compl.mem_nhds hb'] with b' hb''
        exact hτ₂ _ b' hb'' rfl
  -- uniqueness
  have huniq : ∀ o o' : Orientation I X,
      ((∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o j₂ b) →
      ((∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o' j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o' j₂ b) → o = o' := by
    rintro o o' ⟨ho₁, ho₂⟩ ⟨ho'₁, ho'₂⟩
    have hagree₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → o.toFun (j₁ a) = o'.toFun (j₁ a) :=
      fun a ha => CarriesOrientation.right_unique (E := E)
        (E' := E) (ho₁ a ha) (ho'₁ a ha)
    have hagree₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → o.toFun (j₂ b) = o'.toFun (j₂ b) :=
      fun b hb' => CarriesOrientation.right_unique (E := E)
        (E' := E) (ho₂ b hb') (ho'₂ b hb')
    have hseam : ∀ y : N, o.toFun (β (0, y)) = o'.toFun (β (0, y)) := by
      intro y
      rcases Orientation.toFun_eq_or_eq_neg o o' (β (0, y)) with h | h
      · exact h
      · exfalso
        have hc : ContinuousAt β (0, y) := (hb y).contMDiffAt.continuousAt
        have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y), o.toFun (β p) = -o'.toFun (β p) :=
          hc.eventually (Orientation.eventually_eq_neg_of_eq_neg h)
        have h2 : ∃ᶠ p in 𝓝 ((0 : ℝ), y), p.1 < 0 := by
          have hι : Tendsto (fun s : ℝ => (s, y)) (𝓝 0) (𝓝 ((0 : ℝ), y)) :=
            (by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto 0
          exact hι.frequently (frequently_lt_nhds 0)
        obtain ⟨p, hp, hp'⟩ := (h2.and_eventually h1).exists
        have hv : β p = j₁ (c₁ (halfLineMk (-p.1), p.2)) := (hβneg p hp).self_of_nhds
        rw [hv, hagree₁ _ (hoff₁ p hp)] at hp'
        exact Module.Ray.ne_neg_self _ hp'
    refine Orientation.ext fun x => ?_
    have hx : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
        rw [← hβ0 y]
        exact hseam y
      · exact hagree₁ a ha
    · by_cases hb' : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
        rw [← hβ0' y]
        exact hseam y
      · exact hagree₂ b hb'
  exact ⟨⟨τ, hlc⟩, ⟨fun a ha => hτ₁ _ a ha rfl, fun b hb' => hτ₂ _ b hb' rfl⟩,
    fun o' ho' => huniq o' ⟨τ, hlc⟩ ho' ⟨fun a ha => hτ₁ _ a ha rfl, fun b hb' => hτ₂ _ b hb' rfl⟩⟩

end Manifold
