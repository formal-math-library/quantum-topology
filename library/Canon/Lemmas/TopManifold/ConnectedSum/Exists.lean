/-
Connected sums exist.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Glue
import Canon.Lemmas.TopManifold.ConnectedSum.Move
import Canon.Lemmas.TopManifold.InversionReverses

/-!
# Connected sums exist

Two nonempty oriented manifolds of positive dimension have a connected sum.  Every chart carries a
fixed local orientation of `ℝⁿ` to that of the manifold or to its negative, and the signs of two
charts are made opposite by a reflection.  As the inversion in the unit sphere reverses the local
orientation of `ℝⁿ`, the punctured charts are then matched with their orientations.

## Main results

* `TopManifold.exists_isConnectedSum`.
-/

open AlgebraicTopology FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function
  DoubleModels

noncomputable section

namespace TopManifold

variable {n : ℕ}

/-- Euclidean space has a locally consistent family of generators of its local homology. -/
theorem exists_isFamilyOn_euclideanSpace (n : ℕ) :
    ∃ μ : ClassFamily n (EuclideanSpace ℝ (Fin n)),
      IsLocallyConsistent ℤ n μ ∧ IsFamilyOn μ univ := by
  obtain ⟨μ, hb, hμ⟩ := homologyAlong.exists_isLocallyConsistent_euclideanSpace ℤ n
  have hv : IsOpenEmbedding (Subtype.val :
      ↥(univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hv μ
  refine ⟨μ, hμ, isOpen_univ,
    fun x _ => ⟨Homeomorph.ulift.symm.toOpenPartialHomeomorph, mem_univ x⟩, ω,
    hμ.of_map_eq _ hv hω, fun p => ?_, hω⟩
  refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hv p n) _).1 ?_
  rw [hω]
  exact (span_singleton_eq_top_iff_bijective_smul (hb _) _).2 (hb _)

variable [NeZero n]

/-- The reflection reverses the families of Euclidean space. -/
theorem carries_reflect {μ : ClassFamily n (EuclideanSpace ℝ (Fin n))}
    (hμ : IsLocallyConsistent ℤ n μ) (x : EuclideanSpace ℝ (Fin n)) :
    Carries μ (-μ) (reflect n) x :=
  Carries.intro (f := reflect n) IsOpenEmbedding.id x (continuous_reflect n) (reflect_injective n)
    (μ x) (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) μ x) (hμ.map_reflect x)

/-- The inversion reverses the families of Euclidean space. -/
theorem carries_inversion {μ : ClassFamily n (EuclideanSpace ℝ (Fin n))}
    (hμ : IsLocallyConsistent ℤ n μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Carries μ (-μ) (EuclideanGeometry.inversion 0 1) x := by
  have hi := isOpenEmbedding_inversion_zero_one (E := EuclideanSpace ℝ (Fin n))
  have hv : IsOpenEmbedding (Subtype.val :
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hv ⟨x, hx⟩ n).2 (μ x)
  exact Carries.intro (f := EuclideanGeometry.inversion 0 1) hv ⟨x, hx⟩ hi.continuous hi.injective
    α hα (hμ.map_inversion hi.continuous hi.injective ⟨x, hx⟩ α hα)

/-- A chart carries a family of Euclidean space to an orientation or to its negative. -/
theorem carries_chart_or_neg {M : OrientedManifold.{0} n}
    {μ : ClassFamily n (EuclideanSpace ℝ (Fin n))} (hμ : IsFamilyOn μ univ)
    {i : EuclideanSpace ℝ (Fin n) → M.carrier} (hi : IsOpenEmbedding i) :
    (∀ x, Carries μ (localClass M.orientation) i x) ∨
      ∀ x, Carries μ (-localClass M.orientation) i x := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  exact (carries_or_carries_neg hμ (isFamilyOn_localClass M.orientation hM) isPreconnected_univ
    (hi.comp isOpen_univ.isOpenEmbedding_subtypeVal)
    fun x _ => mem_manifoldInterior_of_chart hi x).imp (fun h x => h x (mem_univ x))
    fun h x => h x (mem_univ x)

/-- **Connected sums exist.**  Two nonempty oriented manifolds of positive dimension have a
connected sum. -/
theorem exists_isConnectedSum (A B : OrientedManifold.{0} n) [Nonempty A.carrier]
    [Nonempty B.carrier] : ∃ P : OrientedManifold.{0} n, IsConnectedSum A B P := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨μ, hμc, hμ⟩ := exists_isFamilyOn_euclideanSpace n
  obtain ⟨a, ha⟩ := (dense_manifoldInterior A.isTopologicalManifold).nonempty
  obtain ⟨b, hb⟩ := (dense_manifoldInterior B.isTopologicalManifold).nonempty
  obtain ⟨i₁, h₁, -⟩ := exists_chart_centred A.isTopologicalManifold ha
  -- a chart of the second manifold of the other sign
  obtain ⟨i₂, h₂, hs⟩ : ∃ i₂ : EuclideanSpace ℝ (Fin n) → B.carrier, IsOpenEmbedding i₂ ∧
      ((∀ x, Carries μ (localClass A.orientation) i₁ x) ∧
          (∀ x, Carries μ (-localClass B.orientation) i₂ x) ∨
        (∀ x, Carries μ (-localClass A.orientation) i₁ x) ∧
          ∀ x, Carries μ (localClass B.orientation) i₂ x) := by
    obtain ⟨i₂, h₂, -⟩ := exists_chart_centred B.isTopologicalManifold hb
    have hr := h₂.comp (reflectHomeomorph n).isOpenEmbedding
    have hR : ∀ {ν : ClassFamily n B.carrier}, (∀ x, Carries μ ν i₂ x) →
        ∀ x, Carries μ (-ν) (i₂ ∘ reflectHomeomorph n) x := fun h x => by
      have := (carries_reflect hμc x).comp (h (reflect n x)).neg
      exact this
    rcases carries_chart_or_neg hμ h₁ with s₁ | s₁ <;>
      rcases carries_chart_or_neg hμ h₂ with s₂ | s₂
    · exact ⟨_, hr, .inl ⟨s₁, hR s₂⟩⟩
    · exact ⟨_, h₂, .inl ⟨s₁, s₂⟩⟩
    · exact ⟨_, h₂, .inr ⟨s₁, s₂⟩⟩
    · exact ⟨_, hr, .inr ⟨s₁, fun x => by simpa using hR s₂ x⟩⟩
  let τ : A.carrier → B.carrier :=
    extend i₁ (i₂ ∘ EuclideanGeometry.inversion 0 1) fun _ => i₂ 0
  have hτ : τ ∘ i₁ = i₂ ∘ EuclideanGeometry.inversion 0 1 :=
    funext (h₁.injective.extend_apply (i₂ ∘ EuclideanGeometry.inversion 0 1) fun _ => i₂ 0)
  obtain ⟨P, j₁, j₂, h⟩ := exists_isSumBy h₁ h₂ (fun x _ => congrFun hτ x) fun x hx => by
    have hi := carries_inversion hμc hx
    have he : IsOpenEmbedding ((univ : Set (EuclideanSpace ℝ (Fin n))).domRestrict i₁) :=
      h₁.comp isOpen_univ.isOpenEmbedding_subtypeVal
    rcases hs with ⟨s₁, s₂⟩ | ⟨s₁, s₂⟩
    · refine Carries.of_comp isOpen_univ (mem_univ x) he (s₁ x) (hτ ▸ ?_)
      simpa using hi.comp (s₂ _).neg
    · have := Carries.of_comp isOpen_univ (mem_univ x) he (s₁ x) (κ := -localClass B.orientation)
        (g := τ) (hτ ▸ hi.comp (s₂ _).neg)
      simpa using this.neg
  exact ⟨P, h.isConnectedSum⟩

end TopManifold
