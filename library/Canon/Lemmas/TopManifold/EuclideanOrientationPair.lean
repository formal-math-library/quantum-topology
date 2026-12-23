/-
The two orientations of Euclidean space, and orientations of discrete spaces.
-/
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.Orientation

/-!
# Opposite orientations of Euclidean space

For use in counter-proofs about notions built on orientations: Euclidean space has an orientation
and its negative, which differ at every point, and a discrete space has an orientation of
dimension zero.

## Main results

* `TopManifold.mem_manifoldInterior_euclidean`: Euclidean space has no boundary.
* `TopManifold.exists_opposite_euclidean_orientations`: two opposite orientations of `ℝⁿ`.
* `TopManifold.nonempty_orientation_zero_of_discrete`: orientations of discrete spaces.
* `TopManifold.exists_orientation_zero_double`: two points of one sign.
-/

open AlgebraicTopology Set Topology

namespace TopManifold

/-- Every point of Euclidean space is an interior point. -/
theorem mem_manifoldInterior_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ manifoldInterior n (EuclideanSpace ℝ (Fin n)) := by
  intro h
  rw [boundary_euclideanSpace]
  exact notMem_empty x

/-- Every point of a discrete space has a chart into `ℝ⁰`. -/
private theorem exists_chart_zero_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (x : X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0)), x ∈ e.source := by
  have hf : IsOpenEmbedding (fun _ : EuclideanSpace ℝ (Fin 0) => x) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
      (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _
  exact ⟨(hf.toOpenPartialHomeomorph _).symm, by simp⟩

/-- In dimension zero a discrete space has an orientation. -/
theorem nonempty_orientation_zero_of_discrete (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] : Nonempty (Orientation 0 X) := by
  have hchart : ∀ x : ↥(manifoldInterior 0 X), ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 0 X)
      (EuclideanSpace ℝ (Fin 0)), x ∈ e.source := exists_chart_zero_of_discrete
  have hgen : ∀ x : ↥(manifoldInterior 0 X),
      ∃ κ : homologyAlong ℤ ({x} : Set ↥(manifoldInterior 0 X)) 0, Submodule.span ℤ {κ} = ⊤ := by
    intro x
    obtain ⟨e, he⟩ := hchart x
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    exact ⟨μ₀, (span_singleton_eq_top_iff_bijective_smul h₀ μ₀).2 h₀⟩
  choose μ hμ using hgen
  refine ⟨⟨fun x => ⟨μ x, hμ x⟩, fun x => ?_⟩⟩
  obtain ⟨e₀, hx₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    (μ := μ) (fun y => ⟨{y}, isOpen_discrete _, rfl, μ y, fun z hz => by
      obtain rfl : z = y := hz
      rw [homologyAlong.restrict_self]
      rfl⟩) hμ e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- Two copies of an oriented point: an orientation of the two-point space that both inclusions
carry the given orientation of the point to. -/
theorem exists_orientation_zero_double (a : Orientation 0 (EuclideanSpace ℝ (Fin 0))) :
    ∃ (L R : C(↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0))),
        ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))))
      (hL : Function.Injective L) (hR : Function.Injective R)
      (s : Orientation 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))),
      (∀ x, (L x).1 = Sum.inl x.1) ∧ (∀ x, (R x).1 = Sum.inr x.1) ∧
      (∀ x, (homologyAlong.map ℤ L L.continuous hL x 0).hom (a.toFun x).val =
        (s.toFun (L x)).val) ∧
      ∀ x, (homologyAlong.map ℤ R R.continuous hR x 0).hom (a.toFun x).val =
        (s.toFun (R x)).val := by
  have hint : ∀ {X : Type} [TopologicalSpace X] (x : X), x ∈ manifoldInterior 0 X := fun _ h =>
    absurd rfl (h.out)
  let L : C(↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0))),
      ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))) :=
    ⟨fun x => ⟨Sum.inl x.1, hint _⟩, continuous_of_discreteTopology⟩
  let R : C(↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0))),
      ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))) :=
    ⟨fun x => ⟨Sum.inr x.1, hint _⟩, continuous_of_discreteTopology⟩
  have hL : IsOpenEmbedding L := IsOpenEmbedding.of_continuous_injective_isOpenMap L.continuous
    (fun x y h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
    fun U _ => isOpen_discrete _
  have hR : IsOpenEmbedding R := IsOpenEmbedding.of_continuous_injective_isOpenMap R.continuous
    (fun x y h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
    fun U _ => isOpen_discrete _
  let μ : ∀ p : ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))),
      LocalOrientation ℤ 0 _ p := fun p =>
    match p with
    | ⟨Sum.inl x, _⟩ => ⟨(homologyAlong.map ℤ L L.continuous hL.injective ⟨x, hint x⟩ 0).hom
        (a.toFun ⟨x, hint x⟩).val, (span_singleton_apply_eq_top_iff _
          (homologyAlong.bijective_map ℤ L hL ⟨x, hint x⟩ 0) _).2 (a.toFun _).span_eq_top⟩
    | ⟨Sum.inr x, _⟩ => ⟨(homologyAlong.map ℤ R R.continuous hR.injective ⟨x, hint x⟩ 0).hom
        (a.toFun ⟨x, hint x⟩).val, (span_singleton_apply_eq_top_iff _
          (homologyAlong.bijective_map ℤ R hR ⟨x, hint x⟩ 0) _).2 (a.toFun _).span_eq_top⟩
  obtain ⟨ρ, hρ⟩ := ROrientation.exists_of_isLocallyConsistent (fun p => (μ p).val)
    (fun p => (μ p).span_eq_top) fun p => ⟨{p}, isOpen_discrete _, rfl, (μ p).val, fun z hz => by
      obtain rfl : z = p := hz
      rw [homologyAlong.restrict_self]
      rfl⟩
  refine ⟨L, R, hL.injective, hR.injective, ⟨ρ.toFun, fun p => ?_⟩, fun _ => rfl, fun _ => rfl,
    fun x => (hρ (L x)).symm, fun x => (hρ (R x)).symm⟩
  obtain ⟨e₀, hx₀⟩ := exists_chart_zero_of_discrete p
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- Euclidean space has two opposite orientations, and they differ at every point. -/
theorem exists_opposite_euclidean_orientations (n : ℕ) :
    ∃ o o₁ : Orientation n (EuclideanSpace ℝ (Fin n)),
      (∀ x, (o₁.toFun x).val = -(o.toFun x).val) ∧ ∀ x, (o₁.toFun x).val ≠ (o.toFun x).val := by
  have hopen : IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n))) := by
    rw [eq_univ_of_forall mem_manifoldInterior_euclidean]
    exact isOpen_univ
  have hemb := hopen.isOpenEmbedding_subtypeVal
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ n
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq
    (Subtype.val : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) → _) hemb ν
  have hmk : ∀ σ : ROrientation ℤ n ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))),
      ∃ o : Orientation n (EuclideanSpace ℝ (Fin n)), ∀ x, (o.toFun x).val = (σ.toFun x).val := by
    intro σ
    refine ⟨⟨fun x => σ.toFun x, fun x => ?_⟩, fun x => rfl⟩
    have : Nonempty ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := ⟨x⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ
      (hemb.toOpenPartialHomeomorph Subtype.val) (x := x) (mem_univ x)
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      σ.isLocallyConsistent (fun y => (σ.toFun y).span_eq_top) e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  obtain ⟨ρ₁, hρ₁⟩ := ρ.exists_neg
  obtain ⟨o, ho⟩ := hmk ρ
  obtain ⟨o₁, ho₁⟩ := hmk ρ₁
  refine ⟨o, o₁, fun x => by rw [ho₁, hρ₁, ho], fun x h => ?_⟩
  rw [ho₁, hρ₁, ho] at h
  exact ne_neg_of_span_singleton_eq_top _ hemb (by norm_num) (ρ.toFun x).span_eq_top h.symm

end TopManifold
