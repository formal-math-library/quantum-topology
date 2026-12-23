import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve

/-!
# Filling boundaries in coherent nerves

A boundary of a simplex in a coherent nerve gives the values on all path spaces between vertices
which are not both extreme, and between the extreme ones on the boundary of the cube of paths. So
it is filled as soon as the maps which its values and their composites lie in, between the extreme
objects, have the right lifting property against monomorphisms.

## Main results

* `CategoryTheory.SimplicialNerve.HornFilling.exists_boundaryFiller`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe w v u

namespace CategoryTheory.SimplicialNerve.HornFilling

open SimplicialThickening

variable {n : ℕ} {x y : Fin (n + 1)} {L L' : SimplexCategoryᵒᵖ}
  {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (σ₁ : (∂Δ[n] : SSet.{max u v}) ⟶ SimplicialNerve C)

/-- A simplex seen through the retraction onto some of its vertices takes the values it takes. -/
theorem app_retraction_heq
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {p : Chain.{v} x y L} (hp : Within S p) :
    (((SimplicialNerve C).map (retraction S hS).op σ :
        EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C).map
        (pt x) (pt y)).app L p ≍ (σ.map (pt x) (pt y)).app L p := by
  refine app_heq_of_chain σ (retraction_apply_of_mem hp.left) (retraction_apply_of_mem hp.right)
    fun k ↦ Set.ext fun a ↦ ⟨?_, fun ha ↦ ⟨a, ha, ULift.ext _ _
      (retraction_apply_of_mem (hp k a ha))⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact (congrArg (· ∈ (p.obj k).I)
    (ULift.ext _ _ (retraction_apply_of_mem (hp k b hb)) :
      (retraction S hS).toOrderHom.uliftMap b = b)).mpr hb

theorem retraction_mem_boundary {S : Finset (Fin (n + 1))} (hS : S.Nonempty)
    (h : ∃ j, j ∉ S) :
    SSet.stdSimplex.objEquiv.symm (retraction S hS) ∈
      ((∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex)).obj (op ⦋n⦌) := by
  obtain ⟨j, hj⟩ := h
  intro hsur
  obtain ⟨k, hk⟩ := hsur j
  exact hj (hk ▸ retraction_mem S hS k)

/-- The value of a boundary on a set of vertices missing one. -/
def boundaryFace {S : Finset (Fin (n + 1))} (hS : S.Nonempty) (h : ∃ j, j ∉ S) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C :=
  σ₁.app (op ⦋n⦌) ⟨_, retraction_mem_boundary.{max u v} hS h⟩

theorem boundaryFace_eq_map {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∃ j, j ∉ S) (h' : ∃ j, j ∉ T) (hST : S ⊆ T) :
    boundaryFace σ₁ hS h = (SimplicialNerve C).map (retraction S hS).op
        (boundaryFace σ₁ hT h') := by
  refine Eq.trans ?_ (NatTrans.naturality_apply σ₁ (retraction S hS).op
    ⟨_, retraction_mem_boundary.{max u v} hT h'⟩)
  exact congrArg (σ₁.app (op ⦋n⦌)) (Subtype.ext (congrArg SSet.stdSimplex.objEquiv.symm
    (comp_retraction hT (retraction S hS) fun k ↦ hST (retraction_mem S hS k)).symm))

theorem boundaryFace_map_heq {S T : Finset (Fin (n + 1))} (h : ∃ j, j ∉ S) (h' : ∃ j, j ∉ T)
    (hST : S ⊆ T) {p : Chain.{v} x y L} (hp : Within S p) :
    ((boundaryFace σ₁ ⟨x, hp.left⟩ h).map (pt x) (pt y)).app L p ≍
      ((boundaryFace σ₁ ⟨x, hST hp.left⟩ h').map (pt x) (pt y)).app L p :=
  (app_heq_of_eq (boundaryFace_eq_map σ₁ ⟨x, hp.left⟩ ⟨x, hST hp.left⟩ h h' hST) p).trans
    (app_retraction_heq _ _ hp)

variable {i : Fin (n + 1)} (h₀ : 0 < i) (h₁ : i < Fin.last n)

theorem horn_le_boundary (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{w}).Subcomplex) ≤ ∂Δ[n] := by
  intro m s hs hsur
  exact hs (Set.eq_univ_of_forall fun a ↦ Or.inl (hsur a))

/-- The horn of a boundary at a vertex. -/
abbrev hornPart (i : Fin (n + 1)) : (Λ[n, i] : SSet.{max u v}) ⟶ SimplicialNerve C :=
  SSet.Subcomplex.homOfLE (horn_le_boundary i) ≫ σ₁

include h₀ h₁ in
theorem boundaryFace_obj {S : Finset (Fin (n + 1))} (hS : S.Nonempty) (h : ∃ j, j ∉ S)
    {a : Fin (n + 1)} (ha : a ∈ S) :
    (boundaryFace σ₁ hS h).obj (pt a) = vertexObj (hornPart σ₁ i) h₀ h₁ a := by
  obtain ⟨j, -, hj⟩ := isSmall_singleton h₀ h₁ a
  show _ = (boundaryFace σ₁ (Finset.singleton_nonempty a) ⟨j, hj⟩).obj (pt a)
  rw [boundaryFace_eq_map σ₁ (Finset.singleton_nonempty a) hS ⟨j, hj⟩ h
    (Finset.singleton_subset_iff.2 ha)]
  exact congrArg (fun b ↦ (boundaryFace σ₁ hS h).obj (pt b))
    (retraction_apply_of_mem (Finset.mem_singleton_self a)).symm

/-- The value of a boundary on the chains avoiding a vertex. -/
noncomputable def avoidingValue (j : Fin (n + 1)) (p : Chain.{v} x y L) (hp : Avoids j p) :
    (vertexObj (hornPart σ₁ i) h₀ h₁ x ⟶[SSet.{v}] vertexObj (hornPart σ₁ i) h₀ h₁ y).obj L :=
  cast (by rw [boundaryFace_obj σ₁ h₀ h₁ ⟨x, (within_erase hp).left⟩
        ⟨j, Finset.notMem_erase _ _⟩ (within_erase hp).left,
      boundaryFace_obj σ₁ h₀ h₁ ⟨x, (within_erase hp).left⟩
        ⟨j, Finset.notMem_erase _ _⟩ (within_erase hp).right])
    (((boundaryFace σ₁ ⟨x, (within_erase hp).left⟩ ⟨j, Finset.notMem_erase _ _⟩).map
      (pt x) (pt y)).app L p)

theorem avoidingValue_map (j : Fin (n + 1)) (p : Chain.{v} x y L) (hp : Avoids j p)
    (u : L ⟶ L') :
    avoidingValue σ₁ h₀ h₁ j ((nerve _).map u p) (hp.map u) =
      (vertexObj (hornPart σ₁ i) h₀ h₁ x ⟶[SSet.{v}] vertexObj (hornPart σ₁ i) h₀ h₁ y).map u
        (avoidingValue σ₁ h₀ h₁ j p hp) := by
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  refine (heq_of_eq (NatTrans.naturality_apply ((boundaryFace σ₁ ⟨x, (within_erase hp).left⟩
    ⟨j, Finset.notMem_erase _ _⟩).map (pt x) (pt y)) u p)).trans ?_
  exact map_heq (boundaryFace_obj σ₁ h₀ h₁ _ _ (within_erase hp).left)
    (boundaryFace_obj σ₁ h₀ h₁ _ _ (within_erase hp).right) u (cast_heq _ _).symm

/-- On a small chain the values of the horn are those of the boundary. -/
theorem smallValue_eq_avoidingValue (j : Fin (n + 1)) (p : Chain.{v} x y L)
    (h : IsSmallChain i p) (hp : Avoids j p) :
    smallValue (hornPart σ₁ i) h₀ h₁ p h = avoidingValue σ₁ h₀ h₁ j p hp := by
  obtain ⟨k, hk, hkp⟩ := id h
  have hS : IsSmall i ((Finset.univ.erase k).erase j) :=
    ⟨k, hk, fun hmem ↦ Finset.notMem_erase k _ (Finset.mem_of_mem_erase hmem)⟩
  have hw : Within ((Finset.univ.erase k).erase j) p := fun l a ha ↦
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (within_erase hp l a ha)).1, within_erase hkp l a ha⟩
  refine eq_of_heq ((smallValue_heq (hornPart σ₁ i) h₀ h₁ hS h hw).trans
    (HEq.trans ?_ (cast_heq _ _).symm))
  exact boundaryFace_map_heq σ₁ ⟨k, fun hmem ↦
    Finset.notMem_erase k _ (Finset.mem_of_mem_erase hmem)⟩ ⟨j, Finset.notMem_erase _ _⟩
    (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) hw

variable (p : Chain.{v} 0 (Fin.last n) L)

/-- On the open box the values of the horn are those of the boundary. -/
theorem boxValue_eq_avoidingValue (hb : p ∈ (box.{v} i).obj L) (hp : Avoids i p) :
    boxValue (hornPart σ₁ i) h₀ h₁ ⟨p, hb⟩ = avoidingValue σ₁ h₀ h₁ i p hp := by
  rcases id hb with h | ⟨k, ⟨hk₀, hk₁⟩, hk⟩
  · rw [boxValue_of_small _ h₀ h₁ ⟨p, hb⟩ h, smallValue_eq_avoidingValue σ₁ h₀ h₁ i p h hp]
  rw [boxValue_of_contains _ h₀ h₁ ⟨p, hb⟩ k hk₀ hk₁ hk]
  let a := segment p 0 k (Fin.zero_le k) (contains_left p) hk
  let b := segment p k (Fin.last n) (Fin.le_last k) hk (contains_right p)
  have e : concat a b = p :=
    ((segment_all p).symm.trans (segment_split p (Fin.zero_le k) (Fin.le_last k)
      (contains_left p) hk (contains_right p))).symm
  have ha : Avoids i a := fun l hl ↦ hp l hl.1
  have hb' : Avoids i b := fun l hl ↦ hp l hl.1
  unfold splitValue
  rw [smallValue_eq_avoidingValue σ₁ h₀ h₁ i a _ ha,
    smallValue_eq_avoidingValue σ₁ h₀ h₁ i b _ hb']
  have hw := within_erase hp
  refine eq_of_heq (HEq.trans ?_ (cast_heq _ _).symm)
  refine HEq.trans ?_ (app_heq_of_chain _ rfl rfl fun l ↦
    congrArg (fun q : Chain.{v} 0 (Fin.last n) L ↦ (q.obj l).I) e)
  refine HEq.trans ?_ (heq_of_eq (congrArg (fun g ↦ g.app L (a, b))
    ((boundaryFace σ₁ ⟨0, hw.left⟩ ⟨i, Finset.notMem_erase _ _⟩).map_comp (pt 0) (pt k)
      (pt (Fin.last n))))).symm
  exact eComp_heq (boundaryFace_obj σ₁ h₀ h₁ _ _ hw.left).symm
    (boundaryFace_obj σ₁ h₀ h₁ _ _ (within_erase ha).right).symm
    (boundaryFace_obj σ₁ h₀ h₁ _ _ hw.right).symm (cast_heq _ _) (cast_heq _ _)

omit σ₁ h₀ h₁ in
/-- The chains avoiding the vertex of a horn. -/
def avoidingPart (i : Fin (n + 1)) :
    (nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n))).Subcomplex where
  obj L := {p | Avoids i (L := L) p}
  map u _ h := h.map u

open Classical in
/-- **A boundary is filled in a part of the maps between its extreme objects** which has the
right lifting property against monomorphisms and holds its values and their composites. -/
theorem exists_boundaryFiller
    (P : ∀ x y, (vertexObj (hornPart σ₁ i) h₀ h₁ x ⟶[SSet.{v}]
      vertexObj (hornPart σ₁ i) h₀ h₁ y).Subcomplex)
    (hP : (MorphismProperty.monomorphisms SSet.{v}).rlp
      (Limits.terminal.from (P 0 (Fin.last n) : SSet.{v})))
    (hcomp : ∀ {x y z : Fin (n + 1)} {L} {f g}, f ∈ (P x y).obj L → g ∈ (P y z).obj L →
      (eComp SSet.{v} _ _ _).app L (f, g) ∈ (P x z).obj L)
    (hval : ∀ {x y : Fin (n + 1)} {L} (j : Fin (n + 1)) (p : Chain.{v} x y L) (hp : Avoids j p),
      avoidingValue σ₁ h₀ h₁ j p hp ∈ (P x y).obj L) :
    ∃ σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C,
      (∀ (m : ℕ) (t : ⦋m⦌ ⟶ ⦋n⦌) (ht : SSet.stdSimplex.objEquiv.symm t ∈
          ((∂Δ[n] : (Δ[n] : SSet.{max u v}).Subcomplex)).obj (op ⦋m⦌)),
        (SimplicialNerve C).map t.op σ = σ₁.app (op ⦋m⦌) ⟨_, ht⟩) ∧
      ∀ {L} (p : Chain.{v} 0 (Fin.last n) L), ∃ φ ∈ (P 0 (Fin.last n)).obj L,
        (σ.map (pt 0) (pt (Fin.last n))).app L p ≍ φ := by
  let σ₀ := hornPart σ₁ i
  have hbox : ∀ {L} (p : (box.{v} i : SSet.{v}).obj L),
      boxValue σ₀ h₀ h₁ p ∈ (P 0 (Fin.last n)).obj L := fun {L} p ↦ by
    rcases p.2 with h | ⟨k, ⟨hk₀, hk₁⟩, hk⟩
    · obtain ⟨j, -, hj⟩ := id h
      rw [boxValue_of_small _ h₀ h₁ p h, smallValue_eq_avoidingValue σ₁ h₀ h₁ j p.1 h hj]
      exact hval j p.1 hj
    · rw [boxValue_of_contains _ h₀ h₁ p k hk₀ hk₁ hk]
      let a := segment p.1 0 k (Fin.zero_le k) (contains_left p.1) hk
      let b := segment p.1 k (Fin.last n) (Fin.le_last k) hk (contains_right p.1)
      obtain ⟨j, -, hj⟩ := isSmallChain_of_ne_last h₁ a hk₁
      obtain ⟨j', -, hj'⟩ := isSmallChain_of_ne_zero h₀ b hk₀
      unfold splitValue
      rw [smallValue_eq_avoidingValue σ₁ h₀ h₁ j a _ hj,
        smallValue_eq_avoidingValue σ₁ h₀ h₁ j' b _ hj']
      exact hcomp (hval j a hj) (hval j' b hj')
  let U := box.{v} i ⊔ avoidingPart.{v} i
  let val : ∀ {L}, (U : SSet.{v}).obj L →
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).obj L := fun p ↦
    if h : Avoids i p.1 then avoidingValue σ₁ h₀ h₁ i p.1 h
    else boxValue σ₀ h₀ h₁ ⟨p.1, p.2.resolve_right h⟩
  have hmem : ∀ {L} (p : (U : SSet.{v}).obj L), val p ∈ (P 0 (Fin.last n)).obj L := fun p ↦ by
    by_cases h : Avoids i p.1
    · rw [show val p = _ from dif_pos h]
      exact hval i p.1 h
    · rw [show val p = _ from dif_neg h]
      exact hbox _
  have hU : ∀ {L} (p : (U : SSet.{v}).obj L) (hb : p.1 ∈ (box.{v} i).obj L),
      val p = boxValue σ₀ h₀ h₁ ⟨p.1, hb⟩ := fun p hb ↦ by
    by_cases h : Avoids i p.1
    · rw [show val p = _ from dif_pos h, boxValue_eq_avoidingValue σ₁ h₀ h₁ p.1 hb h]
    · exact dif_neg h
  let g : (U : SSet.{v}) ⟶ (P 0 (Fin.last n) : SSet.{v}) :=
    { app := fun _ ↦ ↾fun p ↦ ⟨val p, hmem p⟩
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (by
        show val ((U : SSet.{v}).map u p) = _
        rcases p.2 with hb | ha
        · have hb' : ((U : SSet.{v}).map u p).1 ∈ (box.{v} i).obj L' := (box.{v} i).map u hb
          refine (hU _ hb').trans ?_
          refine (NatTrans.naturality_apply (boxMap σ₀ h₀ h₁) u
            (⟨p.1, hb⟩ : (box.{v} i : SSet.{v}).obj L)).trans ?_
          exact congrArg _ (hU p hb).symm
        · rw [show val ((U : SSet.{v}).map u p) = _ from
            dif_pos (show Avoids i ((nerve _).map u p.1) from Avoids.map ha u)]
          refine (avoidingValue_map σ₁ h₀ h₁ i p.1 ha u).trans ?_
          exact congrArg _ (dif_pos (show Avoids i p.1 from ha)).symm) }
  have := hP U.ι (inferInstanceAs (Mono U.ι))
  have sq : CommSq g U.ι (Limits.terminal.from _) (Limits.terminal.from _) := ⟨by simp⟩
  let ψ := sq.lift ≫ (P 0 (Fin.last n)).ι
  have hψU : ∀ {L} (p : (U : SSet.{v}).obj L), ψ.app L p.1 = val p := fun {L} p ↦
    (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left L) p) :
      (sq.lift.app L p.1).1 = val p)
  have hψ : (box.{v} i).ι ≫ ψ = boxMap σ₀ h₀ h₁ :=
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      (hψU ⟨p.1, Or.inl p.2⟩).trans (hU ⟨p.1, Or.inl p.2⟩ p.2))
  have hfill : ∀ {x y : Fin (n + 1)} {L} (j : Fin (n + 1)) (q : Chain.{v} x y L)
      (hq : Avoids j q),
      (fillMap h₀ h₁ ψ x y).app L q = avoidingValue σ₁ h₀ h₁ j q hq := fun {x y L} j q hq ↦ by
    by_cases h : IsSmallChain i q
    · rw [fillMap_of_small h₀ h₁ ψ hψ q h, smallValue_eq_avoidingValue σ₁ h₀ h₁ j q h hq]
    obtain rfl : j = i := not_not.1 fun hj ↦ h ⟨j, hj, hq⟩
    obtain rfl : x = 0 := not_not.1 fun hx ↦ h (isSmallChain_of_ne_zero h₀ q hx)
    obtain rfl : y = Fin.last n := not_not.1 fun hy ↦ h (isSmallChain_of_ne_last h₁ q hy)
    rw [fillMap_extreme]
    exact (hψU ⟨q, Or.inr hq⟩).trans (dif_pos hq)
  refine ⟨filler h₀ h₁ ψ hψ, fun m t ht ↦ ?_, fun {L} p ↦ ⟨(ψ.app L p), (sq.lift.app L p).2,
    heq_of_eq (congrArg (fun f ↦ f.app L p) (fillMap_extreme h₀ h₁ ψ))⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ k, t.toOrderHom k ≠ j := by
    obtain ⟨j, hj⟩ := not_forall.1 ht
    exact ⟨j, fun k hk ↦ hj ⟨k, hk⟩⟩
  have hne : (Finset.univ.erase j).Nonempty :=
    ⟨t.toOrderHom 0, Finset.mem_erase.2 ⟨hj 0, Finset.mem_univ _⟩⟩
  have htS : ∀ k, t.toOrderHom k ∈ Finset.univ.erase j := fun k ↦
    Finset.mem_erase.2 ⟨hj k, Finset.mem_univ _⟩
  have e : σ₁.app (op ⦋m⦌) ⟨_, ht⟩ =
      (SimplicialNerve C).map t.op (boundaryFace σ₁ hne ⟨j, Finset.notMem_erase _ _⟩) := by
    refine Eq.trans ?_ (NatTrans.naturality_apply σ₁ t.op
      ⟨_, retraction_mem_boundary.{max u v} hne ⟨j, Finset.notMem_erase _ _⟩⟩)
    exact congrArg (σ₁.app (op ⦋m⦌)) (Subtype.ext
      (congrArg SSet.stdSimplex.objEquiv.symm (comp_retraction hne t htS).symm))
  rw [e]
  refine ext_heq (fun a ↦ (boundaryFace_obj σ₁ h₀ h₁ hne _ (htS _)).symm) fun a b L p ↦ ?_
  let q : Chain.{v} (t.toOrderHom a.as.down) (t.toOrderHom b.as.down) L :=
    p ⋙ functorMap t.toOrderHom.uliftMap a b
  have hq : Avoids j q := fun k ↦ by
    rintro ⟨c, -, hc⟩
    exact hj c.down (congrArg ULift.down hc)
  exact (heq_of_eq (hfill j q hq)).trans (cast_heq _ _)

end CategoryTheory.SimplicialNerve.HornFilling
