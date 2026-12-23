/-
The space of the empty surface without banded points at a unit where `η` vanishes.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Bordism.Glue

/-!
# Vectors of the empty surface without points

* `WRT.PointStateSpace.exists_isEmpty_mk_ne_zero`: the empty 3-manifold of weight `0` has a
  vector different from zero, for every `p` and every unit `A`.
* `WRT.PointStateSpace.mk_eq_zero_of_nonempty`: where `η` vanishes every 3-manifold with a point
  has the vector zero.
* `WRT.PointStateSpace.mk_eq_mk_of_isEmpty`: there two empty 3-manifolds of one weight have the
  same vector.
* `WRT.PointStateSpace.mk_gluing_eq`: so gluing a cylinder of weight zero over the empty surface
  changes no vector.
-/

open scoped Manifold ContDiff
open BordismB Set AlgebraicTopology Simplicial CategoryTheory Opposite

noncomputable section

namespace WRT.PointStateSpace

/-- The first real cohomology of a surface without points is zero. -/
private theorem subsingleton_cohomology (S : ClosedOrientedManifold 2) [IsEmpty S.carrier] :
    Subsingleton (singularCohomologyB ℝ S.carrier ℝ 1) := by
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋1⦌) := isEmpty_singularSimplex 1
  unfold singularCohomologyB
  infer_instance

/-- The Maslov index on a surface without points is zero. -/
private theorem maslovIndex_eq_zero {S : ClosedOrientedManifold 2} [IsEmpty S.carrier]
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} :
    β.maslovIndexB L₁ L₂ L₃ = 0 := by
  have hsub := subsingleton_cohomology S
  have h1 : sigPos (LinearMap.BilinForm.maslovForm β L₁ L₂ L₃) = 0 :=
    Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq Module.finrank_zero_of_subsingleton)
  have h2 : sigNeg (LinearMap.BilinForm.maslovForm β L₁ L₂ L₃) = 0 :=
    Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq Module.finrank_zero_of_subsingleton)
  rw [LinearMap.BilinForm.maslovIndexB, h1, h2]
  rfl

/-- The vector of the empty 3-manifold of weight `0` is not zero: it pairs to `1` with the empty
3-manifold. -/
theorem exists_isEmpty_mk_ne_zero (p : ℕ) (A : ℂˣ) :
    ∃ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
      IsEmpty F.2.1.toBordismB.carrier ∧ mk p A F ≠ 0 := by
  classical
  let E₀ := ExtendedSurface.empty
  let M : ExtendedBordismB E₀ E₀ := ⟨emptyBordism _ _, 0⟩
  have hM : IsEmpty M.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let F : PointFilling (BandedPoints.empty E₀) :=
    ⟨⟨E₀, inferInstance⟩, M, ∅, BandedPoints.isTangle_empty _⟩
  refine ⟨F, hM, fun h0 => ?_⟩
  have hsub := subsingleton_cohomology E₀.surface
  obtain ⟨X₀, j₁, j₂, hX⟩ := BordismB.exists_isGluing M.toBordismB M.toBordismB
  obtain ⟨β, hβ, -⟩ := E₀.isLagrangian
  have hX0 : IsEmpty X₀.carrier := ⟨fun x => by
    rcases (hX.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, -⟩ | ⟨w, -⟩ <;>
      exact isEmptyElim w⟩
  have hg : F.IsGluedValue p A M (∅ : Set M.toBordismB.carrier) 1 := by
    refine ⟨⟨X₀, 0⟩, ∅, j₁, j₂, ⟨hX, β, hβ, ?_⟩, ?_, inferInstance, inferInstance,
      0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
      fun i => i.elim0, by simp⟩
    · rw [maslovIndex_eq_zero]
      simp [F, M]
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  let z : PointFilling (BandedPoints.empty E₀) → ℂ := fun G =>
    if G = F then 1 else
      if h : ∃ v, G.IsGluedValue p A M (∅ : Set M.toBordismB.carrier) v then h.choose else 0
  have hz : ∀ G, G.IsGluedValue p A M (∅ : Set M.toBordismB.carrier) (z G) ∨
      ((¬ ∃ v, G.IsGluedValue p A M (∅ : Set M.toBordismB.carrier) v) ∧ z G = 0) := fun G => by
    by_cases hG : G = F
    · subst hG
      exact Or.inl (by simpa [z] using hg)
    · by_cases h : ∃ v, G.IsGluedValue p A M (∅ : Set M.toBordismB.carrier) v
      · left
        simp only [z, if_neg hG, dif_pos h]
        exact h.choose_spec
      · exact Or.inr ⟨h, by simp only [z, if_neg hG, dif_neg h]⟩
  have hle : pointKernel p A (BandedPoints.empty E₀) ⊔ turnbackSpan (BandedPoints.empty E₀) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ z) := by
    refine sup_le (fun a ha => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      exact ha ⟨E₀, inferInstance⟩ M ⟨∅, BandedPoints.isTangle_empty _⟩ ⟨z, hz⟩
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨G, ⟨i, -⟩, rfl⟩
      exact Fin.elim0 i
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul] at this
  simp [z] at this

/-- Where `η` vanishes, the vector of a 3-manifold with a point is zero. -/
theorem mk_eq_zero_of_nonempty {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
    (F : PointFilling P) [Nonempty F.2.1.toBordismB.carrier] (hη : eta p A = 0) :
    mk p A F = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    Finsupp.linearCombination_single, one_smul]
  intro E' N K z
  rcases z.2 F with ⟨X, LX, j₁, j₂, -, -, -, -, n, U, v, -, -, hcover, hval, hz⟩ | ⟨-, h0⟩
  · obtain ⟨x₀⟩ : Nonempty X.toBordismB.carrier := ⟨j₁ (Classical.arbitrary _)⟩
    obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcover ▸ mem_univ x₀ : x₀ ∈ ⋃ i, (U i : Set _))
    obtain ⟨oU, Λ, -, -, hpair⟩ := hval i₀
    rw [hz, Finset.prod_eq_zero (Finset.mem_univ i₀) (hpair.eq_zero_of_eta_eq_zero hη), mul_zero]
  · exact h0

/-- An empty extended 3-manifold has the values `κ ^ w`, `w` its weight, only. -/
private theorem isExtendedValue_iff_isEmpty {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E')
    [IsEmpty X.toBordismB.carrier] (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (z : ℂ) : IsExtendedValue p A X L z ↔ z = kappa p A ^ X.weight := by
  constructor
  · rintro ⟨-, -, n, U, v, hconn, -, -, -, rfl⟩
    have hn : IsEmpty (Fin n) := ⟨fun i => by
      obtain ⟨x, -⟩ := (hconn i).nonempty
      exact isEmptyElim x⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  · rintro rfl
    exact ⟨inferInstance, inferInstance, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, eq_univ_of_forall fun x => isEmptyElim x, fun i => i.elim0, by simp⟩

/-- Where `η` vanishes, two empty 3-manifolds of the same weight have the same vector. -/
theorem mk_eq_mk_of_isEmpty {p : ℕ} {A : ℂˣ} (hη : eta p A = 0)
    (F G : PointFilling (BandedPoints.empty ExtendedSurface.empty))
    [IsEmpty F.2.1.toBordismB.carrier] [IsEmpty G.2.1.toBordismB.carrier]
    (hw : F.2.1.weight = G.2.1.weight) : mk p A F = mk p A G := by
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, map_sub,
    Finsupp.linearCombination_single, one_smul, sub_eq_zero]
  intro E' N K z
  have := E'.2
  by_cases hN : Nonempty N.toBordismB.carrier
  · suffices h : ∀ H, z.1 H = 0 by rw [h, h]
    intro H
    rcases z.2 H with ⟨X, LX, j₁, j₂, -, -, -, -, n, U, v, -, -, hcover, hval, hz⟩ | ⟨-, h0⟩
    · obtain ⟨x₀⟩ : Nonempty X.toBordismB.carrier := ⟨j₂ (Classical.arbitrary _)⟩
      obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcover ▸ mem_univ x₀ : x₀ ∈ ⋃ i, (U i : Set _))
      obtain ⟨oU, Λ, -, -, hpair⟩ := hval i₀
      rw [hz, Finset.prod_eq_zero (Finset.mem_univ i₀) (hpair.eq_zero_of_eta_eq_zero hη), mul_zero]
    · exact h0
  rw [not_nonempty_iff] at hN
  suffices h : ∀ (H : PointFilling (BandedPoints.empty ExtendedSurface.empty))
      [IsEmpty H.2.1.toBordismB.carrier],
      z.1 H = kappa p A ^ (H.2.1.weight + N.weight) by rw [h F, h G, hw]
  intro H _
  have := H.1.2
  have hX : ∀ {X₀ : BordismB H.1.1.surface E'.1.surface} {j₁ j₂},
      BordismB.IsGluing H.2.1.toBordismB N.toBordismB X₀ j₁ j₂ → IsEmpty X₀.carrier :=
    fun h => ⟨fun x => by
      rcases (h.range_union ▸ mem_univ x : x ∈ _ ∪ _) with ⟨w, -⟩ | ⟨w, -⟩ <;> exact isEmptyElim w⟩
  rcases z.2 H with ⟨X, LX, j₁, j₂, ⟨hB, β, -, hwX⟩, -, hv⟩ | ⟨hno, -⟩
  · have := hX hB
    rw [(isExtendedValue_iff_isEmpty X LX _).1 hv, hwX, maslovIndex_eq_zero, sub_zero]
  · obtain ⟨X₀, j₁, j₂, hg⟩ := BordismB.exists_isGluing H.2.1.toBordismB N.toBordismB
    obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
    have := hX hg
    exact absurd ⟨_, (⟨X₀, H.2.1.weight + N.weight⟩ : ExtendedBordismB H.1.1 E'.1), ∅, j₁, j₂,
      ⟨hg, β, hβ, by rw [maslovIndex_eq_zero, sub_zero]⟩, Subsingleton.elim _ _,
      (isExtendedValue_iff_isEmpty _ ∅ _).2 rfl⟩ hno

/-- Where `η` vanishes, gluing a cylinder of weight zero over the empty surface, or any other
3-manifold without points and of weight zero, changes no vector. -/
theorem mk_gluing_eq {p : ℕ} {A : ℂˣ} (hη : eta p A = 0)
    (F : PointFilling (BandedPoints.empty ExtendedSurface.empty))
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [IsEmpty W.toBordismB.carrier] (hW : W.weight = 0)
    (X : ExtendedBordismB F.1.1 ExtendedSurface.empty) (LX : Set X.toBordismB.carrier)
    (hLX : (BandedPoints.empty ExtendedSurface.empty).IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (h : F.2.1.IsGluing W X j₁ j₂) :
    mk p A F = mk p A (⟨F.1, X, LX, hLX⟩ :
      PointFilling (BandedPoints.empty ExtendedSurface.empty)) := by
  obtain ⟨hB, β, -, hw⟩ := h
  have := F.1.2
  by_cases hF : Nonempty F.2.1.toBordismB.carrier
  · have : Nonempty X.toBordismB.carrier := ⟨j₁ (Classical.arbitrary _)⟩
    rw [mk_eq_zero_of_nonempty F hη]
    exact (mk_eq_zero_of_nonempty (⟨F.1, X, LX, hLX⟩ :
      PointFilling (BandedPoints.empty ExtendedSurface.empty)) hη).symm
  rw [not_nonempty_iff] at hF
  have : IsEmpty X.toBordismB.carrier := ⟨fun x => by
    rcases (hB.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, -⟩ | ⟨w, -⟩ <;>
      exact isEmptyElim w⟩
  refine mk_eq_mk_of_isEmpty hη F
    (⟨F.1, X, LX, hLX⟩ : PointFilling (BandedPoints.empty ExtendedSurface.empty)) ?_
  change F.2.1.weight = X.weight
  rw [hw, maslovIndex_eq_zero, hW, add_zero, sub_zero]

end WRT.PointStateSpace
