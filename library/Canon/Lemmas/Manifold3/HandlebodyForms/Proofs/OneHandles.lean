/-
The handlebody of genus `g` as a ball with `g` one-handles.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.HandlebodySlabs
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.BallsWithHandles

/-!
# A ball with one-handles

A space is a handlebody of genus `g` exactly if it is an orientable three-manifold made of a ball
and `g` one-handles.

## Main results

* `Manifold3.isOrientableManifold_of_injective`: a part of an orientable manifold is orientable.
* `Manifold3.exists_isBallsWithHandles`: the standard handlebody.
* `Manifold3.nonempty_homeomorph_handlebody_iff`: the handlebodies.
-/

noncomputable section

open Set Metric Function Topology

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A three-manifold that is mapped injectively to an orientable one is orientable. -/
theorem isOrientableManifold_of_injective {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (hW : Canon.IsTopologicalManifoldWithBoundary 3 W) (hM : Canon.IsOrientableManifold 3 M)
    {j : W → M} (hj : Continuous j) (hj' : Injective j) : Canon.IsOrientableManifold 3 W := by
  let U : Set W := Canon.manifoldInterior 3 W
  have hU : IsOpen U := Canon.isOpen_manifoldInterior
  rcases isEmpty_or_nonempty U with hU' | hU'
  · exact ⟨hW, ∅, fun x hx => (hU'.false ⟨x, hx⟩).elim, by simp⟩
  have : Nonempty M := hU'.map fun u : U => j u
  have ho : IsOpenEmbedding fun u : U => j u := by
    refine .of_continuous_injective_isOpenMap (hj.comp continuous_subtype_val)
      (hj'.comp Subtype.val_injective) fun O hO => isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := x.2
    have hO' := hU.isOpenMap_subtype_val O hO
    refine ⟨(fun v => j (e.symm v)) '' (e.target ∩ e.symm ⁻¹' (Subtype.val '' O)), ?_,
      (Canon.isOpen_image_and_subset_manifoldInterior hM.1 (e.isOpen_inter_preimage_symm hO')
        (hj.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
        (hj'.comp_injOn (e.symm.injOn.mono inter_subset_left))).1, e x, ⟨e.map_source he, ?_⟩, ?_⟩
    · rintro _ ⟨v, ⟨-, y, hy, hyv⟩, rfl⟩
      exact ⟨y, hy, congrArg j hyv⟩
    · exact ⟨x, hx, (e.left_inv he).symm⟩
    · exact congrArg j (e.left_inv he)
  exact Canon.isOrientableManifold_of_partialHomeomorph hW hM
    ((ho.toOpenPartialHomeomorph _).lift_openEmbedding hU.isOpenEmbedding_subtypeVal)
    fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩

/-- A homeomorphism carries the balls and the handles along. -/
theorem IsBallsWithHandles.comp_homeomorph {X Y V E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {b : V → closedBall (0 : E3) 1 → X}
    {h : E → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X} (H : IsBallsWithHandles b h)
    (Φ : X ≃ₜ Y) : IsBallsWithHandles (fun v => Φ ∘ b v) fun e => Φ ∘ h e where
  isEmbedding_ball v := Φ.isEmbedding.comp (H.isEmbedding_ball v)
  isEmbedding_handle e := Φ.isEmbedding.comp (H.isEmbedding_handle e)
  disjoint_ball v v' hne := by
    simpa only [onFun, range_comp] using disjoint_image_of_injective Φ.injective
      (H.disjoint_ball hne)
  disjoint_handle e e' hne := by
    simpa only [onFun, range_comp] using disjoint_image_of_injective Φ.injective
      (H.disjoint_handle hne)
  exists_foot e w hw :=
    let ⟨v, x, hx, he⟩ := H.exists_foot e w hw; ⟨v, x, hx, congrArg Φ he⟩
  abs_eq_one hx := H.abs_eq_one (Φ.injective hx)
  cover y := by
    rcases H.cover (Φ.symm y) with ⟨v, x, hx⟩ | ⟨e, w, hw⟩
    · exact .inl ⟨v, x, by simp [hx]⟩
    · exact .inr ⟨e, w, by simp [hw]⟩

/-- A body which slabs cut into a ball is made of this ball and of the slabs. -/
theorem exists_isBallsWithHandles_of_slabs {X : Type*} [TopologicalSpace X] [T2Space X]
    {U F : Set X} {g : ℕ} {e : Fin g → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X}
    (h : Canon.SlabsInBody e U F) {x₀ : X}
    (hx₀ : connectedComponentIn (Canon.slabComplement e U) x₀ = Canon.slabComplement e U)
    (ψ : connectedComponentIn (Canon.slabComplement e U) x₀ ≃ₜ closedBall (0 : E3) 1) :
    ∃ b : Unit → closedBall (0 : E3) 1 → U,
      IsBallsWithHandles b fun i w => ⟨e i w, h.range_subset i (mem_range_self w)⟩ := by
  have hU : ∀ y, (ψ.symm y : X) ∈ U := fun y =>
    (hx₀.subset (ψ.symm y).2).1
  have hface : ∀ {i w}, e i w ∈ Canon.slabComplement e U ↔ ∃ s, w.2 = Canon.faceLevel s :=
    Canon.slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint
  refine ⟨fun _ y => ⟨ψ.symm y, hU y⟩, fun _ => ?_, fun i => ?_, fun v v' hne => ?_,
    fun i j hij => ?_, fun i w hw => ?_, fun {v y i w} hy => ?_, fun x => ?_⟩
  · exact (IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding).codRestrict _ hU
  · exact (h.isEmbedding i).codRestrict _ _
  · exact absurd (Subsingleton.elim v v') hne
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    exact disjoint_left.1 (h.disjoint hij) (mem_range_self w) ⟨w', congrArg Subtype.val hw'⟩
  · obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel hw
    have hmem := hx₀.symm.subset (hface.2 ⟨s, hs⟩ : e i w ∈ _)
    refine ⟨(), ψ ⟨e i w, hmem⟩, (h.norm_apply_eq_one_iff ψ _).2 (.inr ⟨(i, s), w.1, ?_⟩), ?_⟩
    · exact congrArg (e i) (Prod.ext rfl hs.symm)
    · exact Subtype.ext (by simp)
  · obtain ⟨s, hs⟩ := hface.1 ((congrArg Subtype.val hy : _ = e i w) ▸ hx₀.subset (ψ.symm y).2)
    rw [hs, Canon.abs_faceLevel]
  · by_cases hx : (x : X) ∈ Canon.slabComplement e U
    · exact .inl ⟨(), ψ ⟨x, hx₀.symm.subset hx⟩, Subtype.ext (by simp)⟩
    · obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 (not_not.1 fun hn => hx ⟨x.2, hn⟩)
      exact .inr ⟨i, w, Subtype.ext hw⟩

/-- The handlebody of genus `g` is an orientable manifold, made of a ball and `g` one-handles. -/
theorem exists_isBallsWithHandles (g : ℕ) : Canon.IsOrientableManifold 3 (handlebody g) ∧
    ∃ (b : Unit → closedBall (0 : E3) 1 → handlebody g)
      (h : Fin g → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → handlebody g),
      IsBallsWithHandles b h := by
  obtain ⟨R, hR⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  let Q : Canon.standardHandlebody g ≃ₜ handlebody g :=
    (R.prodCongr (Homeomorph.refl ℝ)).symm.subtype fun p => by
      rw [Canon.standardHandlebody, handlebody, mem_prod, mem_prod, ← hR]
      simp
  obtain ⟨e, he, hball, hconn⟩ := Canon.HandlebodyModel.exists_slabsInBody g
  obtain ⟨x₀, hx₀, ⟨ψ⟩⟩ := he.nonempty_homeomorph_slabComplement
    (hconn.nonempty.mono (sdiff_subset.trans he.subset)) hball hconn.isPreconnected fun _ => rfl
  obtain ⟨b, H⟩ := exists_isBallsWithHandles_of_slabs he hx₀ ψ
  let L : (ℂ × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨Published2.Links.Manifold.isOrientableManifold_of_homeomorph Q
    (isOrientableManifold_of_injective he.isManifold Canon.isOrientableManifold_euclideanSpace
      (L.continuous.comp continuous_subtype_val) (L.injective.comp Subtype.val_injective)),
    _, _, H.comp_homeomorph Q⟩

/-- **Handlebodies are balls with one-handles.**  A space is a handlebody of genus `g` exactly if it
is an orientable three-manifold, possibly with boundary, made of a ball and `g` one-handles. -/
theorem nonempty_homeomorph_handlebody_iff {X : Type*} [TopologicalSpace X] {g : ℕ} :
    Nonempty (X ≃ₜ handlebody g) ↔
      TopManifold.IsTopologicalManifold 3 X ∧ Nonempty (TopManifold.Orientation 3 X) ∧
        ∃ (b : Unit → closedBall (0 : E3) 1 → X)
          (h : Fin g → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X), IsBallsWithHandles b h := by
  rw [← and_assoc, ← Published2.Links.Manifold.isOrientableManifold_iff_orientation le_add_self]
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨ho, b, h, H⟩ := exists_isBallsWithHandles g
    exact ⟨Published2.Links.Manifold.isOrientableManifold_of_homeomorph Φ.symm ho, _, _,
      H.comp_homeomorph Φ.symm⟩
  · rintro ⟨ho, b, h, H⟩
    exact Nat.card_fin g ▸ H.nonempty_homeomorph_handlebody_of_subsingleton ho ()

end Manifold3
