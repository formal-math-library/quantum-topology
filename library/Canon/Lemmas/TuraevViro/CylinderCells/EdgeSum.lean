import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.CylinderCells.SideAction

/-!
# The vector of a labelled manifold is additive in the label of an edge

When the label of one edge of a labelled combinatorial 3-manifold is a direct sum, the pairings of
the vector of the manifold are the sums of those for the summands.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_edgeSum`: the sum over the
  summands of the label of one edge.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (M : CombinatorialThreeManifold)

/-- A value that does not change when a set of sides grows along an edge does not depend on the
sides of the edges in `B` that are taken, as long as there is one on each of them. -/
theorem eq_univ_of_insert {A : Type*} (Φ : Set (Σ p, M.Dart p) → A)
    {B : Set M.toCellGluing.MEdge}
    (hflip : ∀ S, ∀ d ∈ S, Φ (insert (M.toCellGluing.flip d) S) = Φ S)
    (hglue : ∀ S, ∀ d ∈ S, M.toCellGluing.IsInterior d → Φ (insert (M.glue d) S) = Φ S)
    (huniv : ∀ S : Set (Σ p, M.Dart p),
      (∀ d, M.toCellGluing.edgeOf d ∈ B → d ∈ S) → Φ S = Φ Set.univ)
    {S : Set (Σ p, M.Dart p)} (hB : ∀ e ∈ B, ∃ x ∈ S, M.toCellGluing.edgeOf x = e) :
    Φ S = Φ Set.univ := by
  induction hn : Sᶜ.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  have hstep : ∀ y ∉ S, Φ (insert y S) = Φ S → Φ S = Φ Set.univ := fun y hy h => by
    rw [← h]
    refine ih _ ?_ (fun e he => (hB e he).imp fun x => .imp_left (Set.mem_insert_of_mem _)) rfl
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨Set.compl_subset_compl.2 (Set.subset_insert _ _), fun h =>
      h hy (Set.mem_insert _ _)⟩ (Set.toFinite _)
  by_cases h₁ : ∃ d ∈ S, M.toCellGluing.flip d ∉ S
  · obtain ⟨d, hd, hd'⟩ := h₁
    exact hstep _ hd' (hflip S d hd)
  by_cases h₂ : ∃ d ∈ S, M.toCellGluing.IsInterior d ∧ M.glue d ∉ S
  · obtain ⟨d, hd, hi, hd'⟩ := h₂
    exact hstep _ hd' (hglue S d hd hi)
  push Not at h₁ h₂
  have hS : ∀ d d', Relation.EqvGen M.toCellGluing.SameDirection d d' → (d ∈ S ↔ d' ∈ S) := by
    intro d d' h
    induction h with
    | rel d d' h =>
      obtain ⟨hd, rfl⟩ := h
      refine ⟨fun h => h₁ _ (h₂ _ h hd), fun h => ?_⟩
      have h' := h₁ _ h
      rw [M.flip_flip'] at h'
      have hg := h₂ _ h' (by rw [CellGluing.IsInterior, M.glue_glue]; exact Ne.symm hd)
      rwa [M.glue_glue] at hg
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine huniv S fun d hd => ?_
  obtain ⟨x, hx, hd⟩ := hB _ hd
  obtain h | h := M.eqvGen_or_of_edgeOf_eq hd.symm
  · exact (hS _ _ h).2 hx
  · exact (hS _ _ h).2 (h₁ _ hx)

section Endomorphisms

variable {C : Type u} [Category.{v} C] {M} {X : M.toCellGluing.MEdge → C} (q : ∀ e, X e ⟶ X e)

open Classical in
/-- Endomorphisms of the labels on the sides in a set. -/
noncomputable def actOn (S : Set (Σ p, M.Dart p)) (d : Σ p, M.Dart p) (e : M.toCellGluing.MEdge) :
    X e ⟶ X e :=
  if d ∈ S then q e else 𝟙 (X e)

/-- The endomorphism on a side depends only on whether the side lies in the set. -/
theorem actOn_congr {S S' : Set (Σ p, M.Dart p)} {d : Σ p, M.Dart p} (h : d ∈ S ↔ d ∈ S')
    (e : M.toCellGluing.MEdge) : actOn q S d e = actOn q S' d e := by
  classical
  exact if_congr h rfl rfl

variable {q} (hq : ∀ e, q e ≫ q e = q e)
include hq

/-- The composite of the endomorphisms on two sides. -/
theorem actOn_comp_congr {S S' : Set (Σ p, M.Dart p)} {d d' : Σ p, M.Dart p}
    (h : d ∈ S ∨ d' ∈ S ↔ d ∈ S' ∨ d' ∈ S') (e : M.toCellGluing.MEdge) :
    actOn q S d e ≫ actOn q S d' e = actOn q S' d e ≫ actOn q S' d' e := by
  by_cases h₁ : d ∈ S <;> by_cases h₂ : d' ∈ S <;> by_cases h₃ : d ∈ S' <;>
    by_cases h₄ : d' ∈ S' <;> simp_all [actOn]

omit hq

/-- **The action of endomorphisms on one side is additive.** -/
theorem map_actOn_singleton_add (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] (o : M.EdgeOrientation)
    (b : M.FirstSides) (x : Σ p, M.Dart p) (q q' : ∀ e, X e ⟶ X e) :
    PiTensorProduct.map (M.actColour o b k (actOn (q + q') {x}) (actOn (q + q') {x})) =
      PiTensorProduct.map (M.actColour o b k (actOn q {x}) (actOn q {x})) +
        PiTensorProduct.map (M.actColour o b k (actOn q' {x}) (actOn q' {x})) := by
  classical
  let T : (∀ e, X e ⟶ X e) → ∀ i, M.faceColours o b X i →ₗ[k] M.faceColours o b X i := fun q =>
    M.actColour o b k (actOn q {x}) (actOn q {x})
  have hT : ∀ r r', T r = Function.update (T r') (M.toCellGluing.faceOf x)
      (T r (M.toCellGluing.faceOf x)) := fun r r' => funext fun i => by
    by_cases hi : i = M.toCellGluing.faceOf x
    · subst hi
      rw [Function.update_self]
    · rw [Function.update_of_ne hi]
      have hne : ∀ d, M.toCellGluing.faceOf d = i → actOn r {x} d (M.toCellGluing.edgeOf d) =
          actOn r' {x} d (M.toCellGluing.edgeOf d) := fun d hd => by
        have hd' : d ∉ ({x} : Set (Σ p, M.Dart p)) := fun h =>
          hi (hd.symm.trans (congrArg _ (Set.mem_singleton_iff.1 h)))
        rw [actOn, actOn, if_neg hd', if_neg hd']
      exact M.actColour_congr o b k hne hne
  have hx : T (q + q') (M.toCellGluing.faceOf x) =
      T q (M.toCellGluing.faceOf x) + T q' (M.toCellGluing.faceOf x) := by
    refine LinearMap.ext fun u => Eq.trans (congrArg (u ≫ ·) ?_) (Preadditive.comp_add _ _ _ _ _ _)
    refine listMap_add_of_mem x.2 (fun d hd => ?_) ?_ (nodup_walk (M.sphere x.1) _)
      ((mem_walk_base_iff (M.sphere x.1) (b.1 x.1).2 _ _).2 rfl)
    · have hd' : ∀ r r' : ∀ e, X e ⟶ X e,
          actOn r {x} (⟨x.1, d⟩ : Σ p, M.Dart p) = actOn r' {x} (⟨x.1, d⟩ : Σ p, M.Dart p) :=
        fun r r' => funext fun e => by
          have h : (⟨x.1, d⟩ : Σ p, M.Dart p) ∉ ({x} : Set (Σ p, M.Dart p)) := fun h =>
            hd (eq_of_heq (Sigma.mk.inj (Set.mem_singleton_iff.1 h)).2)
          rw [actOn, actOn, if_neg h, if_neg h]
      exact ⟨congrArg₂ (signedMap _) (congrFun (hd' _ _) _) (congrFun (hd' _ _) _),
        congrArg₂ (signedMap _) (congrFun (hd' _ _) _) (congrFun (hd' _ _) _)⟩
    · have hr : ∀ r : ∀ e, X e ⟶ X e, actOn r {x} x = r := fun r =>
        funext fun e => if_pos (Set.mem_singleton x)
      have key : ∀ (s : Bool) {A : C} (a a' : A ⟶ A),
          signedMap s (a + a') (a + a') = signedMap s a a + signedMap s a' a'
        | true, _, _, _ => rfl
        | false, _, a, a' => rightAdjointMate_add a a'
      have hr' : ∀ (s : Bool) (r : ∀ e, X e ⟶ X e) (e : M.toCellGluing.MEdge),
          signedMap s (actOn r {x} x e) (actOn r {x} x e) = signedMap s (r e) (r e) := fun s r e =>
        by rw [hr]
      exact (hr' _ _ _).trans ((key _ _ _).trans (congrArg₂ _ (hr' _ _ _) (hr' _ _ _)).symm)
  change PiTensorProduct.map (T (q + q')) = PiTensorProduct.map (T q) + PiTensorProduct.map (T q')
  rw [hT q (q + q'), hT q' (q + q'), ← PiTensorProduct.map_update_add, ← hx,
    Function.update_eq_self]

end Endomorphisms

section Retract

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (o : M.EdgeOrientation) (b : M.FirstSides) {X : M.toCellGluing.MEdge → C}

/-- Idempotents on all sides may be replaced by those on a set of sides that meets every edge whose
idempotent is not the identity. -/
theorem dualDistrib_actOn_eq [Fintype M.Cell] [∀ i, FiniteDimensional k (M.faceColours o b X i)]
    {q : ∀ e, X e ⟶ X e} (hq : ∀ e, q e ≫ q e = q e) {S : Set (Σ p, M.Dart p)}
    (hS : ∀ e, q e ≠ 𝟙 (X e) → ∃ x ∈ S, M.toCellGluing.edgeOf x = e)
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.contractInterior b k o X (PiTensorProduct.map
          (M.actColour o b k (actOn q S) (actOn q S))
          (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
            fun p => M.cellVector k o b X p))) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.contractInterior b k o X (PiTensorProduct.map
          (M.actColour o b k (actOn q Set.univ) (actOn q Set.univ))
          (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
            fun p => M.cellVector k o b X p))) := by
  refine M.eq_univ_of_insert (fun S => PiTensorProduct.dualDistrib
    (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
    (M.contractInterior b k o X (PiTensorProduct.map (M.actColour o b k (actOn q S) (actOn q S))
      (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
        fun p => M.cellVector k o b X p)))) (B := {e | q e ≠ 𝟙 (X e)}) (fun S d hd => ?_)
    (fun S d hd hi => ?_) (fun S hS => ?_) hS
  · refine congrArg _ (congrArg _ (M.map_actColour_cellVector k o b fun d' =>
      actOn_comp_congr hq ⟨?_, Or.imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)⟩ _))
    rintro ((rfl | h) | (h | h))
    · exact .inr (by rwa [M.flip_flip'])
    · exact .inl h
    · exact .inl (by rwa [(M.toCellGluing.flip).injective h])
    · exact .inr h
  · refine M.dualDistrib_contractInterior_act o b k (fun d' hd' => actOn_comp_congr hq
      ⟨?_, Or.imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)⟩ _) (fun t => ?_) _
    · rintro ((rfl | h) | (h | h))
      · exact .inr (by rwa [M.glue_glue])
      · exact .inl h
      · exact .inl (by rwa [M.glue.injective h])
      · exact .inr h
    · have hS : ∀ d' ∈ M.sides b t.1, ∀ e,
          actOn q (insert (M.glue d) S) d' e = actOn q S d' e := fun d' hd' e => by
        refine actOn_congr q ⟨fun h => h.resolve_left ?_, Set.mem_insert_of_mem _⟩ e
        rintro rfl
        refine M.not_isInterior_of_mem_sides b t hd' ?_
        rw [CellGluing.IsInterior, M.glue_glue]
        exact Ne.symm hi
      exact M.actOuter_flip_congr o b (fun d' hd' => hS d' hd' _) (fun d' hd' => hS d' hd' _) _
  · have hS' : ∀ d', actOn q S d' (M.toCellGluing.edgeOf d') =
        actOn q Set.univ d' (M.toCellGluing.edgeOf d') := fun d' => by
      by_cases h : q (M.toCellGluing.edgeOf d') = 𝟙 _
      · simp [actOn, h]
      · exact actOn_congr q (by simp [hS d' h]) _
    refine M.dualDistrib_contractInterior_act o b k (fun d' hd' => ?_) (fun t =>
      M.actOuter_flip_congr o b (fun d' hd' => hS' d') (fun d' hd' => hS' d') _) _
    have hg := hS' (M.glue d')
    rw [M.edgeOf_glue hd'] at hg
    rw [hS', hg]

/-- The vector of a manifold whose labels are direct summands of other labels: the projections to
the summands act on a set of sides that meets every edge whose label changes. -/
theorem dualDistrib_labelledInvariant_retract [hM : Fintype M.Cell]
    [∀ i, FiniteDimensional k (M.faceColours o b X i)] {Y : M.toCellGluing.MEdge → C}
    (ι : ∀ e, Y e ⟶ X e) (π : ∀ e, X e ⟶ Y e) (hιπ : ∀ e, ι e ≫ π e = 𝟙 (Y e))
    {S : Set (Σ p, M.Dart p)}
    (hS : ∀ e, π e ≫ ι e ≠ 𝟙 (X e) → ∃ x ∈ S, M.toCellGluing.edgeOf x = e)
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b Y t.1.1 t.1.2
          (M.actOuter o b (fun _ => π) (fun _ => ι) t.1 (ψ t)))
        (M.labelledInvariant k o b Y) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.contractInterior b k o X (PiTensorProduct.map (M.actColour o b k
            (actOn (fun e => π e ≫ ι e) S) (actOn (fun e => π e ≫ ι e) S))
          (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
            fun p => M.cellVector k o b X p))) := by
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel Y i.1) i.2)
  obtain rfl : hM = Fintype.ofFinite M.Cell := Subsingleton.elim _ _
  let _ := Fintype.ofFinite M.Cell
  have hq : ∀ e, (π e ≫ ι e) ≫ π e ≫ ι e = π e ≫ ι e := fun e => by
    rw [Category.assoc, reassoc_of% (hιπ e)]
  rw [M.dualDistrib_actOn_eq k o b hq hS ψ]
  have h₁ : PiTensorProduct.map (M.actColour o b k (actOn (fun e => π e ≫ ι e) Set.univ)
        (actOn (fun e => π e ≫ ι e) Set.univ))
      (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
        fun p => M.cellVector k o b X p) =
      PiTensorProduct.map (M.actColour o b k (fun _ => ι) (fun _ => π))
        (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b Y i)
          fun p => M.cellVector k o b Y p) :=
    M.map_actColour_cellVector k o b fun d => by simp [actOn, reassoc_of% hιπ]
  have h₂ : PiTensorProduct.map (M.actColour o b k (X := Y) (fun _ _ => 𝟙 _) (fun _ _ => 𝟙 _))
      (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b Y i)
        fun p => M.cellVector k o b Y p) =
      PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b Y i)
        fun p => M.cellVector k o b Y p := by
    rw [show M.actColour o b k (X := Y) (fun _ _ => 𝟙 _) (fun _ _ => 𝟙 _) = fun _ => LinearMap.id
      from funext fun i => M.actColour_id o b k i, PiTensorProduct.map_id, LinearMap.id_apply]
  rw [h₁]
  unfold labelledInvariant
  refine Eq.trans (congrArg (fun z => PiTensorProduct.dualDistrib _
    (M.contractInterior b k o Y z)) h₂.symm) ?_
  refine M.dualDistrib_contractInterior_act o b k (fun d _ => ?_) (fun t => ?_) _
  · exact (Category.comp_id _).trans (hιπ _).symm
  · exact M.actOuter_id o b t.1 _

/-- **The vector of a labelled manifold is additive in the label of an edge.**  Let the label of the
edge `e₀` be the direct sum of its labels in the labellings `Y j`, which agree with `X` on the other
edges, with the inclusions `ι j` and the projections `π j`.  Then the pairing of the vector of `X`
with colours of the free 2-cells is the sum of the pairings of the vectors of `Y j` with the
projections of these colours. -/
theorem dualDistrib_labelledInvariant_edgeSum {J : Type*} [Fintype J]
    {Y : J → M.toCellGluing.MEdge → C} (ι : ∀ j e, Y j e ⟶ X e) (π : ∀ j e, X e ⟶ Y j e)
    (hιπ : ∀ j e, ι j e ≫ π j e = 𝟙 (Y j e)) (e₀ : M.toCellGluing.MEdge)
    (hπι : ∀ j, ∀ e ≠ e₀, π j e ≫ ι j e = 𝟙 (X e)) (hsum : ∑ j, π j e₀ ≫ ι j e₀ = 𝟙 (X e₀))
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) =
      ∑ j, PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (Y j) t.1.1 t.1.2
          (M.actOuter o b (fun _ => π j) (fun _ => ι j) t.1 (ψ t)))
        (M.labelledInvariant k o b (Y j)) := by
  let _ := Fintype.ofFinite M.Cell
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  obtain ⟨x, rfl⟩ : ∃ x, M.toCellGluing.edgeOf x = e₀ := by
    obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e₀
    obtain ⟨d, rfl⟩ := (M.sphere p).edge_surjective e
    exact ⟨⟨p, d⟩, rfl⟩
  let T : (∀ e, X e ⟶ X e) →+ Module.End k (⨂[k] i : Σ p, M.Face p, M.faceColours o b X i) :=
    AddMonoidHom.mk' (fun q => PiTensorProduct.map (M.actColour o b k (actOn q {x}) (actOn q {x})))
      (map_actOn_singleton_add k o b x)
  have hT : T (∑ j, fun e => π j e ≫ ι j e) = LinearMap.id := by
    have h : ∀ i d, M.toCellGluing.faceOf d = i →
        actOn (∑ j, fun e => π j e ≫ ι j e) {x} d (M.toCellGluing.edgeOf d) = 𝟙 _ := by
      intro _ d _
      by_cases hd : d ∈ ({x} : Set (Σ p, M.Dart p))
      · obtain rfl := Set.mem_singleton_iff.1 hd
        rw [actOn, if_pos hd, Finset.sum_apply, hsum]
      · rw [actOn, if_neg hd]
    exact (congrArg PiTensorProduct.map (funext fun i => (M.actColour_congr o b k (h i)
      (h i)).trans (M.actColour_id o b k i))).trans PiTensorProduct.map_id
  have hS : ∀ j e, π j e ≫ ι j e ≠ 𝟙 (X e) →
      ∃ y ∈ ({x} : Set (Σ p, M.Dart p)), M.toCellGluing.edgeOf y = e := fun j e he =>
    ⟨x, rfl, not_not.1 fun h => he (hπι j e (Ne.symm h))⟩
  simp only [M.dualDistrib_labelledInvariant_retract k o b (ι _) (π _) (hιπ _) (hS _) ψ]
  rw [← map_sum, ← map_sum]
  refine congrArg _ (congrArg _ ?_)
  refine Eq.trans ?_ (LinearMap.sum_apply Finset.univ (fun j => T fun e => π j e ≫ ι j e) _)
  rw [← map_sum, hT]
  rfl

end Retract

end TuraevViro.CombinatorialThreeManifold
