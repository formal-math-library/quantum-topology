/-
The normal form of a marked piece.
-/
import Canon.Lemmas.Surface.MarkedPiece
import Canon.Lemmas.Surface.ArcChainCircle
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Normal form of a marked piece

* `Surface.IsMarked.exists_homeomorph_compl_discs`: a marked piece of type `(g, n + 1, 0)` is
  carried by a homeomorphism onto the complement of `n + 1` open discs of the standard surface of
  genus `g`, so that its chain becomes the unit circle of the first disc chart, the `i`-th arc
  being the arc between the angles `2π i / r` and `2π (i + 1) / r`, parameter by parameter; the
  discs of twice the radius are still pairwise disjoint, which gives collars.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- For a sign `ε`, a linear isometry of the plane which carries the point `(Re z, Im z)` of the
unit circle to the point of `z ^ ε`: the identity, or the reflection in the first axis. -/
theorem exists_linearIsometryEquiv_circlePlane_zpow (ε : ℤˣ) :
    ∃ σ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ z : Circle, σ (circlePlane z) = circlePlane (z ^ (ε : ℤ)) := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · exact ⟨LinearIsometryEquiv.refl ℝ _, fun z => by simp⟩
  · refine ⟨LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
      if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ, fun z => ?_⟩
    ext i
    fin_cases i <;> simp [circlePlane]

/-- **Normal form of a marked piece.**  A marked piece of type `(g, n + 1, 0)` in a Hausdorff
space is homeomorphic to the complement of `n + 1` open discs in the standard surface of genus
`g`, the discs of twice the radius being pairwise disjoint, by a homeomorphism which carries the
`i`-th arc of the chain onto the arc of the first boundary circle between the angles `2π i / r`
and `2π (i + 1) / r`, with `r` the number of arcs. -/
theorem IsMarked.exists_homeomorph_compl_discs [T2Space X] {A : Set X}
    {l : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A l g n) :
    ∃ (D : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) → standard g)
      (H : ↥A ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ),
      (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 2) (D j '' closedBall 0 2)) ∧
      ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ A),
        (H ⟨l[i] s, hs⟩ : standard g) =
          D 0 (circlePlane (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length))) := by
  classical
  -- the chain is a circle in `A`
  obtain ⟨γ₀, hγc, hγi, hγr, hγl⟩ := hA.isClosedChain.exists_circle
  have hγu : ∀ z, γ₀ z ∈ ⋃ c ∈ l, range c := fun z => hγr ▸ mem_range_self z
  have hγA : ∀ z, γ₀ z ∈ A := fun z => by
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hγu z)
    exact hA.subset c hc hzc
  -- a system of discs of the standard surface, shrunk by the factor `2`
  obtain ⟨D₀, P, hD₀, hdisj₀, -, -, -⟩ := hA.isOfType
  let half : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)
  have hhalf : ∀ p, ‖half p‖ = 2⁻¹ * ‖p‖ := fun p => by
    show ‖(2⁻¹ : ℝ) • p‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hn1 : 1 + n = n + 1 := Nat.add_comm 1 n
  let E : Fin (1 + n) → EuclideanSpace ℝ (Fin 2) → standard g :=
    fun j => D₀ (Fin.cast hn1 j) ∘ half
  have hS : IsOfType ↥A g (1 + n) 0 := by
    rw [hn1]
    exact hA.isOfType
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) := by
    have hsub : ∀ j, E j '' closedBall 0 1 ⊆ D₀ (Fin.cast hn1 j) '' closedBall 0 1 := by
      rintro j _ ⟨p, hp, rfl⟩
      refine ⟨half p, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hp ⊢
      rw [hhalf]
      linarith [norm_nonneg p]
    intro i j hij
    exact (hdisj₀ fun h => hij (Fin.cast_injective hn1 h)).mono (hsub i) (hsub j)
  -- the normal form for this system, with the chain on the first boundary circle up to a sign
  obtain ⟨H, ε, hH⟩ := hS.exists_homeomorph_compl_discs_of_circles
    (γ := fun (_ : Fin 1) z => (⟨γ₀ z, hγA z⟩ : ↥A)) (fun _ => hγc.subtype_mk _)
    (fun _ z w h => hγi (congrArg Subtype.val h))
    (fun _ z => hA.not_isPlanarAt _ (hγu z)) (Subsingleton.pairwise) ⟨Homeomorph.refl _⟩
    (E := E) (fun j => (hD₀ _).comp half.isOpenEmbedding) hEd
  -- the sign is absorbed by a reflection of the charts
  obtain ⟨σ, hσ⟩ := exists_linearIsometryEquiv_circlePlane_zpow (ε 0)
  have hσb : σ '' ball 0 1 = ball 0 1 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_ball_zero_iff] at hq ⊢
      rwa [σ.norm_map]
    · intro hp
      refine ⟨σ.symm p, ?_, σ.apply_symm_apply p⟩
      rw [mem_ball_zero_iff] at hp ⊢
      rwa [σ.symm.norm_map]
  have hU : (⋃ j, E j '' ball 0 1)ᶜ = (⋃ j : Fin (n + 1), (D₀ j ∘ half ∘ σ) '' ball 0 1)ᶜ := by
    congr 1
    rw [← (finCongr hn1).surjective.iUnion_comp fun j => (D₀ j ∘ half ∘ σ) '' ball 0 1]
    refine iUnion_congr fun j => ?_
    rw [← comp_assoc, image_comp (D₀ _ ∘ half) σ, hσb]
    rfl
  refine ⟨fun j => D₀ j ∘ half ∘ σ, H.trans (Homeomorph.setCongr hU),
    fun j => (hD₀ j).comp (half.isOpenEmbedding.comp σ.toHomeomorph.isOpenEmbedding), ?_, ?_⟩
  · have hsub : ∀ j, (D₀ j ∘ half ∘ σ) '' closedBall 0 2 ⊆ D₀ j '' closedBall 0 1 := by
      rintro j _ ⟨p, hp, rfl⟩
      refine ⟨half (σ p), ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hp ⊢
      rw [hhalf, σ.norm_map]
      linarith
    intro i j hij
    exact (hdisj₀ hij).mono (hsub i) (hsub j)
  · intro i hi s hs
    have h := hH 0 (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length))
    have hpt : (⟨l[i] s, hs⟩ : ↥A) =
        ⟨γ₀ (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)), hγA _⟩ :=
      Subtype.ext (hγl i hi s).symm
    rw [hpt]
    show (H _ : standard g) = D₀ 0 (half (σ (circlePlane _)))
    rw [h, hσ]
    rfl

end Surface
