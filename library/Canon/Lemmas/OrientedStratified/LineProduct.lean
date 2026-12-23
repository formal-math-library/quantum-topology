/-
Isomorphisms and coordinates of products with the line and of cones.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.InnerCoordinates
import Canon.Lemmas.OrientedStratified.CoordinateSign
import Canon.Lemmas.OrientedStratified.ModelsTopOriented

/-!
# Coordinates of products and cones

Coordinates of a stratified manifold, followed by the coordinate of the line, are coordinates with
the same sign of its product with the line, and so are they of the cone over a sphere, with the
logarithm of the distance from the cone point.

## Main results

* `MaximalAtlas.IsIsoAt.hasSign_iff`: the sign of coordinates is carried along by isomorphisms.
* `OrientedStratified.Stratification.IsOrientedIsoAt.prodLine`: products of isomorphisms with the
  line.
* `OrientedStratified.Stratification.HasTopCoordinates.prodLine`,
  `OrientedStratified.Stratification.HasTopCoordinates.cone`: coordinates of the strata.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u

namespace MaximalAtlas

variable {j : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {σ : ℤˣ} {x : X}

section Iso

variable {G : StructureGroupoid (SignedModel (fullSpace j))} [ClosedUnderRestriction G]
  {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {q : Y → Fin j → ℝ}

omit [ClosedUnderRestriction G] in
/-- Isomorphisms pull the sign of topological coordinates back. -/
theorem HasSign.comp_isIsoAt (H : b.HasSign σ q (f x)) (h : a.IsIsoAt b f x) :
    a.HasSign σ (q ∘ f) x := by
  have hf := h.continuousAt
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  obtain ⟨c, hc, hxc, g, hg, hq⟩ := H
  have hback {y : X} (hy : y ∈ e.source) : e'.symm (e y) = f y := by
    rw [← heq hy]
    exact e'.left_inv (hm hy)
  have hval {y : X} (hy : y ∈ e.source) : (e ≫ₕ (e'.symm ≫ₕ c)) y = c (f y) := by
    show c (e'.symm (e y)) = c (f y)
    rw [hback hy]
  refine ⟨_, a.trans_mem he (b.compatible e' he' c hc), ⟨hx, ?_, ?_⟩, g, ?_, ?_⟩
  · change e x ∈ e'.target
    rw [← heq hx]
    exact e'.map_source (hm hx)
  · change e'.symm (e x) ∈ c.source
    rwa [hback hx]
  · rwa [hval hx]
  · filter_upwards [hf.eventually hq, e.open_source.mem_nhds hx] with y hy hy'
    rw [hval hy', ← hy, Function.comp_apply]

/-- Isomorphisms carry the sign of topological coordinates along. -/
theorem IsIsoAt.hasSign_iff (h : a.IsIsoAt b f x) :
    b.HasSign σ q (f x) ↔ a.HasSign σ (q ∘ f) x := by
  refine ⟨fun H => H.comp_isIsoAt h, fun H => ?_⟩
  obtain ⟨φ, hφ, hφx, hright, -⟩ := h.exists_inverse
  rw [← hφx] at H
  exact (H.comp_isIsoAt hφ).congr (hright.mono fun y hy => by simp [hy])

end Iso

/-- Coordinates followed by the coordinate of the line. -/
theorem HasSign.prod {G : StructureGroupoid (SignedModel (fullSpace j))}
    {G' : StructureGroupoid (SignedModel (lastIn j univ))} [ClosedUnderRestriction G']
    {a : MaximalAtlas G X} {q : X → Fin j → ℝ} (h : a.HasSign σ q x) (t : (univ : Set ℝ))
    (hG : ∀ τ ∈ G, liftPartial univ τ ∈ G') :
    HasSign (j := j + 1) (a.prod univ hG) σ (fun p => snocEquiv j (q p.1, p.2)) (x, t) := by
  obtain ⟨c, hc, hxc, g, hg, hq⟩ := h
  refine ⟨prodChart univ c, prodChart_mem_prod a hG hc, ⟨⟨hxc, trivial⟩, trivial⟩, _, hg.prod t, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hq] with p hp
  show _ = snocEquiv j (Prod.map g id ((snocEquiv j).symm (snocEquiv j ((c p.1).2, p.2))))
  rw [(snocEquiv j).symm_apply_apply, hp]
  rfl

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {n j : ℕ} {σ : ℤˣ}

section Line

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {S : Stratification fullSpace n X}
  {S' : Stratification fullSpace n Y} {x : X}

/-- The product of an isomorphism with the line. -/
theorem IsOrientedIsoAt.prodLine {f : X → Y} (h : S.IsOrientedIsoAt S' f x)
    (t : (univ : Set ℝ)) : S.prodLine.IsOrientedIsoAt S'.prodLine (Prod.map f id) (x, t) := by
  refine ⟨h.1.prod t fun _ => liftPartial_mem_degreeGroupoid univ, ?_, fun j hx => ?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually h.2.1] with y hy j
    cases j with
    | zero => exact Iff.rfl
    | succ j => exact hy j
  · cases j with
    | zero => exact absurd hx.1 id
    | succ j =>
      obtain ⟨φ, hφ, hφi⟩ := h.2.2 j (mem_stratumOf_prodSkeleton.1 hx)
      let ψ := prodStratumHomeomorph S.skeleton univ j
      let ψ' := prodStratumHomeomorph S'.skeleton univ j
      have h1 := ((MaximalAtlas.isIsoAt_comap ((S.strataAtlas j).prod univ
        (G' := smoothGroupoid (lastIn j (univ : Set ℝ))) fun _ =>
          liftPartial_mem_smoothGroupoid univ) ψ ψ.isLocalHomeomorph ⟨(x, t), hx⟩).comp
        (hφi.prod t fun _ => liftPartial_mem_smoothGroupoid univ))
      refine ⟨ψ'.symm ∘ Prod.map φ id ∘ ψ, ?_, ?_⟩
      · filter_upwards [(continuous_fst.comp ψ.continuous).continuousAt.eventually hφ] with y hy
        exact Prod.ext hy rfl
      · exact (MaximalAtlas.isIsoAt_comap _ ψ' ψ'.isLocalHomeomorph _).of_comp_left
          (f := ψ'.symm ∘ Prod.map φ id ∘ ψ)
          (h1.congr (Eventually.of_forall fun y => ψ'.apply_symm_apply _))
          (ψ'.symm.continuous.continuousAt.comp h1.continuousAt)

/-- Coordinates of a stratum followed by the coordinate of the line. -/
theorem HasTopCoordinates.prodLine {q : X → Fin j → ℝ} (h : S.HasTopCoordinates j σ q x)
    (t : (univ : Set ℝ)) :
    S.prodLine.HasTopCoordinates (j + 1) σ (fun p => snocEquiv j (q p.1, p.2)) (x, t) := by
  obtain ⟨hx, h⟩ := h
  have hx' : (x, t) ∈ S.prodLine.stratum (j + 1) := mem_stratumOf_prodSkeleton.2 hx
  let ψ := prodStratumHomeomorph S.skeleton univ j
  let A : MaximalAtlas (smoothGroupoid (fullSpace (j + 1))) (S.stratum j × (univ : Set ℝ)) :=
    (S.strataAtlas j).prod univ (G' := smoothGroupoid (lastIn j (univ : Set ℝ)))
      fun _ => liftPartial_mem_smoothGroupoid univ
  have hA : (S.prodLine.strataAtlas (j + 1)).IsIsoAt A ψ ⟨(x, t), hx'⟩ :=
    MaximalAtlas.isIsoAt_comap A ψ ψ.isLocalHomeomorph _
  have h' : (S.strataAtlas j).HasSign σ (fun y => q y) ⟨x, hx⟩ := h
  exact ⟨hx', hA.hasSign_iff.1 (h'.prod t fun _ => liftPartial_mem_smoothGroupoid univ)⟩

end Line

section Cone

variable {S : Stratification fullSpace n (UnitSphere n)} (hS : S.IsSphereOriented)
  {d : UnitSphere n}

include hS

/-- Coordinates of a stratum of a sphere followed by the logarithm of the distance from the cone
point. -/
theorem HasTopCoordinates.cone {q : UnitSphere n → Fin j → ℝ} (h : S.HasTopCoordinates j σ q d)
    (ε : ℤˣ) (s : ℝ) {q' : Euc (n + 1) → Fin (j + 1) → ℝ}
    (hq : ∀ (d : UnitSphere n) (s : ℝ), q' (Real.exp s • d.1) = snocEquiv j (q d, s)) :
    (S.cone ε).HasTopCoordinates (j + 1) σ q' (Real.exp s • d.1) :=
  (hasTopCoordinates_iff_of_isIsoAt (isOrientedIsoAt_cone_radial S hS ε (d, ⟨s, trivial⟩)).2
    (Eventually.of_forall fun p _ => hq p.1 p.2)).2 (h.prodLine ⟨s, trivial⟩)

/-- Coordinates of a sphere followed by the logarithm of the distance from the origin. -/
theorem hasSign_cone {q : UnitSphere n → Fin n → ℝ} (h : S.orientation.HasSign σ q d) (ε : ℤˣ)
    (s : ℝ) {q' : Euc (n + 1) → Fin (n + 1) → ℝ}
    (hq : ∀ (d : UnitSphere n) (s : ℝ), q' (Real.exp s • d.1) = snocEquiv n (q d, s)) :
    (S.cone ε).orientation.HasSign σ q' (Real.exp s • d.1) :=
  ((isOrientedIsoAt_cone_radial S hS ε (d, ⟨s, trivial⟩)).1.hasSign_iff (q := q')).2
    ((h.prod ⟨s, trivial⟩ fun _ => liftPartial_mem_degreeGroupoid univ).congr
      (Eventually.of_forall fun p => hq p.1 p.2))

end Cone

/-- The sign of the cone point. -/
theorem hasTopCoordinates_cone_zero (S : Stratification fullSpace n (UnitSphere n)) (ε : ℤˣ)
    (q : Euc (n + 1) → Fin 0 → ℝ) : (S.cone ε).HasTopCoordinates 0 ε q 0 := by
  classical
  have h0 : (0 : Euc (n + 1)) ∈ (S.cone ε).stratum 0 :=
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hsub : Subsingleton ((S.cone ε).stratum 0) :=
    ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
  have hne : Nonempty ((S.cone ε).stratum 0) := ⟨⟨0, h0⟩⟩
  refine ⟨h0, signChart ε hne.some, ?_, trivial, id, ?_, Eventually.of_forall fun y =>
    Subsingleton.elim _ _⟩
  · show _ ∈ (signAtlas ε (smoothGroupoid (fullSpace 0))).charts
    unfold signAtlas
    rw [dif_pos hne]
    exact MaximalAtlas.subset_generate _ _ rfl
  · show HasLocalDegree (ε * ε) id _
    rw [Int.units_mul_self]
    exact hasLocalDegree_id _

end OrientedStratified.Stratification

end
