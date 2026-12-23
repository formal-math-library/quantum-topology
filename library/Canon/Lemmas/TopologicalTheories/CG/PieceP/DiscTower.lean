/-
The infinite cyclic cover of an open piece, over the cover of a degree.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeCover

/-!
# The infinite cyclic cover over a piece

Let `W₁` be an open piece of `X` with a loop along which an integral cocycle of `X` is one, and
let `C` be the cover with `n` sheets of that cocycle. The infinite cyclic cover of `W₁` maps onto
the part of `C` over the piece, with the multiples of `n` as fibres, and the degree of `C` is the
increase of a function upstairs which grows by one along the `n`-th translation.

## Main results

* `FarTopology.CG.DegreeCover.isClosedMap_proj`: the cover is a closed map.
* `FarTopology.CG.exists_degreeTower`: the tower.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Function Topology
open Knot.CassonGordon

noncomputable section

namespace FarTopology.CG

/-- The cover of a degree is a closed map. -/
theorem DegreeCover.isClosedMap_proj {X : Type} [TopologicalSpace X] {a : singularCochain X ℤ 1}
    {n : ℕ} [NeZero n] (C : DegreeCover a n) : IsClosedMap C.proj := by
  intro A hA
  have hs : Surjective C.proj := fun x => by
    obtain ⟨y, hy, -⟩ := C.isCocycleCover.exists_point x 0
    exact ⟨y, hy⟩
  rw [← (C.isCoveringMap.isQuotientMap hs).isClosed_preimage,
    show C.proj ⁻¹' (C.proj '' A) = ⋃ i : Fin n, (C.deck ^ ((i : ℕ) : ℤ)) '' A from ?_]
  · exact isClosed_iUnion_of_finite fun i => (C.deck ^ ((i : ℕ) : ℤ)).isClosedMap A hA
  refine subset_antisymm ?_ ?_
  · rintro y ⟨y₀, hy₀, hy⟩
    refine mem_iUnion.2 ⟨⟨((C.value y - C.value y₀ : ℤ) : ZMod n).val, ZMod.val_lt _⟩, y₀, hy₀,
      C.isCocycleCover.eq_of_eq ((C.proj_zpow _ _).trans hy) ?_⟩
    rw [C.value_zpow]
    push_cast
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨y₀, hy₀, rfl⟩
    exact ⟨y₀, hy₀, (C.proj_zpow _ _).symm⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W₁ X : Type} [TopologicalSpace W₁]
  [PathConnectedSpace W₁] [TopologicalSpace X] {aS : singularCochain X ℤ 1} {n : ℕ} [NeZero n]

/-- **The tower over a piece.**  The infinite cyclic cover `r` of the piece maps by `q₀` onto the
part of the cover over it, which `π₁` projects to the piece; `bS` reads the cocycle upstairs and
`bd` the degree. -/
theorem exists_degreeTower
    (hW : ∀ x : W₁, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph W₁ C, x ∈ Φ.source)
    {j : C(W₁, X)} (hj : IsOpenEmbedding j) (haS : aS ∈ singularCocyclesB ℤ X ℤ 1) {w : W₁}
    (γ : Path w w) (hγ : aS (ofPath (γ.map j.continuous)) = 1) (C : DegreeCover aS n) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (r : C(E, W₁))
      (q₀ : C(E, ↥(C.proj ⁻¹' range j))) (π₁ : C(↥(C.proj ⁻¹' range j), W₁))
      (bS bd : E → ℤ),
      IsAddQuotientCoveringMap r ℤ ∧ PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      LocallyPathConnectedSpace ↥(C.proj ⁻¹' range j) ∧
      IsCocycleCover (fun e => aS (singularSimplexMap 1 j e)) r bS ∧
      (∀ (k : ℤ) e, bS (k +ᵥ e) = k + bS e) ∧
      IsLocalHomeomorph q₀ ∧ Surjective q₀ ∧
      (∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e') ∧
      IsCoveringMap π₁ ∧ IsClosedMap π₁ ∧ (∀ x, (π₁ ⁻¹' {x}).Finite) ∧
      (∀ u, j (π₁ u) = C.proj u) ∧ (∀ e, π₁ (q₀ e) = r e) ∧
      (∀ τ, bd (toMap τ (stdSimplex.vertex 0)) +
          C.degree (singularSimplexMap 1 ((subsetInclusion (C.proj ⁻¹' range j)).comp q₀) τ) =
        bd (toMap τ (stdSimplex.vertex 1))) ∧
      ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e := by
  have := locallyPathConnectedSpace_of_convexModel hW
  have haW : (fun e => aS (singularSimplexMap 1 j e)) ∈ singularCocyclesB ℤ W₁ ℤ 1 :=
    (singularCocycleMap ℤ ℤ 1 j ⟨aS, haS⟩).2
  -- the infinite cyclic cover of the piece
  obtain ⟨E, tE, actE, r, bS, hr, hb, hbt⟩ :=
    exists_isCocycleCover haW (exists_primitive_near hW haW)
  have hrc : IsCoveringMap r := hr.isCoveringMap
  have : LocallyPathConnectedSpace E := hrc.isLocalHomeomorph.locallyPathConnectedSpace
  have hpc : PathConnectedSpace E := hb.pathConnectedSpace hrc haW w fun g => by
    obtain ⟨δ, hδ⟩ := exists_loop_apply_eq haW γ g
    refine ⟨δ, hδ.trans ?_⟩
    rw [show singularSimplexMap 1 j (ofPath γ) = ofPath (γ.map j.continuous) from ext_toMap
      fun s => by
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
        rfl]
    rw [hγ, mul_one]
  have hrv : ∀ (k : ℤ) e, r (k +ᵥ e) = r e := fun k e =>
    hr.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩
  -- the map to the cover
  obtain ⟨q, hqp, hqv⟩ := C.isCocycleCover.exists_lift C.isCoveringMap.isLocalHomeomorph
    (j.comp r) (fun e => (bS e : ZMod n)) fun τ => by
      rw [Knot.CassonGordon.singularSimplexMap_comp]
      exact (Int.cast_add _ _).symm.trans (congrArg Int.cast (hb.edge τ))
  have hq' : ∀ e, q e ∈ C.proj ⁻¹' range j := fun e => ⟨r e, (hqp e).symm⟩
  let q₀ : C(E, ↥(C.proj ⁻¹' range j)) :=
    ⟨fun e => ⟨q e, hq' e⟩, q.continuous.subtype_mk hq'⟩
  -- the projection to the piece
  let θ : W₁ ≃ₜ ↥(range j) := hj.isEmbedding.toHomeomorph
  let π₁ : C(↥(C.proj ⁻¹' range j), W₁) :=
    ⟨θ.symm ∘ (range j).restrictPreimage C.proj,
      θ.symm.continuous.comp (C.proj.continuous.restrictPreimage)⟩
  have hπ₁ : IsCoveringMap π₁ := (C.isCoveringMap.restrictPreimage _).homeomorph_comp θ.symm
  have hjπ : ∀ u, j (π₁ u) = C.proj u := fun u => by
    show (θ (θ.symm ⟨C.proj u, u.2⟩) : X) = C.proj u
    rw [θ.apply_symm_apply]
  have hπq : ∀ e, π₁ (q₀ e) = r e := fun e => hj.injective ((hjπ _).trans (hqp e))
  have hπl : LocallyPathConnectedSpace ↥(C.proj ⁻¹' range j) :=
    hπ₁.isLocalHomeomorph.locallyPathConnectedSpace
  -- its fibres
  have hfib : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e' := fun e e' => by
    refine ⟨fun h => ?_, ?_⟩
    · have h1 : r e = r e' := by rw [← hπq, h, hπq]
      have h2 : ((bS e : ℤ) : ZMod n) = (bS e' : ZMod n) := by
        rw [← hqv, ← hqv]
        exact congrArg (fun u : ↥(C.proj ⁻¹' range j) => (C.value u : ZMod n)) h
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
      exact ⟨k, hb.eq_of_eq ((hrv _ _).trans h1) (by rw [hbt, ← hk, sub_add_cancel])⟩
    · rintro ⟨k, rfl⟩
      refine Subtype.ext (C.isCocycleCover.eq_of_eq ?_ ?_)
      · show C.proj (q e) = C.proj (q _)
        rw [hqp, hqp, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hrv]
      · show (C.value (q e) : ZMod n) = (C.value (q _) : ZMod n)
        rw [hqv, hqv, hbt]
        push_cast
        rw [ZMod.natCast_self, zero_mul, zero_add]
  -- the degree upstairs
  have hdvd : ∀ e, (n : ℤ) ∣ bS e - C.value (q e) := fun e => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hqv, sub_self]
  let bd : E → ℤ := fun e => (bS e - C.value (q e)) / n
  have hbd : ∀ e, (n : ℤ) * bd e = bS e - C.value (q e) := fun e =>
    Int.mul_ediv_cancel' (hdvd e)
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  refine ⟨E, tE, actE, r, q₀, π₁, bS, bd, hr, hpc, inferInstance, hπl, hb, hbt, ?_, fun u => ?_,
    hfib, hπ₁, ?_, fun x => ?_, hjπ, hπq, fun τ => ?_, fun e => ?_⟩
  · refine IsLocalHomeomorph.of_comp (g := π₁) ?_ hπ₁.isLocalHomeomorph q₀.continuous
    rw [show ⇑π₁ ∘ ⇑q₀ = ⇑r from funext hπq]
    exact hrc.isLocalHomeomorph
  · obtain ⟨e, he, hbe⟩ := hb.exists_point (π₁ u) (C.value u)
    refine ⟨e, Subtype.ext (C.isCocycleCover.eq_of_eq ?_ ?_)⟩
    · show C.proj (q e) = C.proj u
      rw [hqp, ContinuousMap.comp_apply, he, hjπ]
    · show (C.value (q e) : ZMod n) = (C.value u : ZMod n)
      rw [hqv, hbe]
  · exact θ.symm.isClosedMap.comp (C.isClosedMap_proj.restrictPreimage _)
  · refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (finite_coe_iff.1 (Nat.finite_of_card_ne_zero
      (by rw [C.card_fiber (j x)]; exact NeZero.ne n))).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hjπ u).symm.trans (congrArg j hu)
  · have hτ : (subsetInclusion (C.proj ⁻¹' range j)).comp q₀ = q := ContinuousMap.ext fun _ => rfl
    have h1 := C.degree_eq (singularSimplexMap 1 q τ)
    rw [← Knot.CassonGordon.singularSimplexMap_comp,
      show C.proj.comp q = j.comp r from ContinuousMap.ext hqp,
      Knot.CassonGordon.singularSimplexMap_comp, toMap_singularSimplexMap] at h1
    have h2 := hb.edge τ
    rw [hτ]
    refine mul_left_cancel₀ hn0 ?_
    rw [mul_add, hbd, hbd]
    simp only [ContinuousMap.comp_apply] at h1 h2
    linarith
  · have h1 : q ((n : ℤ) +ᵥ e) = q e :=
      congrArg Subtype.val ((hfib e ((n : ℤ) +ᵥ e)).2 ⟨1, by rw [mul_one]⟩).symm
    refine mul_left_cancel₀ hn0 ?_
    rw [mul_add, mul_one, hbd, hbd, hbt, h1]
    ring

end FarTopology.CG

end
