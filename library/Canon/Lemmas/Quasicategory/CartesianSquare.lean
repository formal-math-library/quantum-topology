import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.Quasicategory.NerveCube
import Canon.Lemmas.Quasicategory.SquareShape

/-!
# Cartesian cubes of dimension two are pullback squares

A cube of dimension `k` in a quasicategory is cartesian when its value at the empty set is the limit
of the values at the nonempty sets.  For `k = 2` the nonempty subsets of `{0, 1}` form the cospan
`{0} ⟶ {0, 1} ⟵ {1}`, whose nerve is the horn `Λ[2, 2]`, and the cube is a square.

## Main results

* `SSet.isLimitOver_iff_isFinalCone`: limits over a set, as final cones.
* `SSet.isCartesianCube_iff_isPullbackSquare`
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite InfinityCat

namespace SSet

open InitialVertex NerveCube SquareShape

/-- The cylinder of a cone is the map of its legs, with the two factors exchanged. -/
theorem coneCylinder_eq_legsMap {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) :
    coneCylinder c = lift (snd K Δ[1]) (fst K Δ[1]) ≫ legsMap (coneLegs c) := by
  have e : yonedaEquiv.symm c ≫ pullback.fst _ _ = yonedaEquiv.symm (coneLegs c) :=
    yonedaEquiv_symm_comp _ _
  have e' : lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
        lift (snd (K ⊗ Δ[0]) Δ[1]) (fst (K ⊗ Δ[0]) Δ[1]) =
      lift (snd K Δ[1]) (fst K Δ[1]) ≫
        (Δ[1] : SSet.{u}) ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun g ↦ (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
    lift (snd (K ⊗ Δ[0]) Δ[1]) (fst (K ⊗ Δ[0]) Δ[1])) ≫ uncurry (uncurry g)) e).trans ?_
  refine (congrArg (· ≫ uncurry (uncurry (yonedaEquiv.symm (coneLegs c)))) e').trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (uncurry_natural_left _ _).symm.trans (uncurry_eq _)

section Over

variable {P : Type u} [Preorder P] (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a)

/-- The cone that the relations `b ≤ a` give in the nerve of a preorder, for `b` below `A`. -/
noncomputable def overCone : nerve A ⊗ Δ[1] ⟶ nerve P :=
  lift (snd _ _) (fst _ _) ≫ prodNerveMap (coneShape A b hb)

/-- The cone above `b` starts at `b`. -/
theorem ι₀_overCone : ι₀ ≫ overCone A b hb = const (nerveEquiv.symm b) :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- The cone above `b` ends at the inclusion of `A`. -/
theorem ι₁_overCone : ι₁ ≫ overCone A b hb = nerveIncl A :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- In a quasicategory `q b` is a limit of `q` over `A` exactly when the cylinder that `q` gives on
the relations above `b` is a final cone. -/
theorem isLimitOver_iff_isFinalCone {X : SSet.{u}} [Quasicategory X] (q : nerve P ⟶ X) :
    IsLimitOver q A b hb ↔ IsFinalCone (overCone A b hb ≫ q)
      (q.app (op ⦋0⦌) (nerveEquiv.symm b)) := by
  constructor
  · rintro ⟨c, hc, hl, hlim⟩
    have h := (isLimitCone_iff_isFinalCone c).1 hlim
    rw [hc, coneCylinder_eq_legsMap, hl] at h
    rwa [overCone, Category.assoc]
  · intro h
    obtain ⟨c, hc, ha⟩ := InfinityCat.exists_coneCylinder_eq (p := nerveIncl A ≫ q)
      (overCone A b hb ≫ q) (q.app (op ⦋0⦌) (nerveEquiv.symm b))
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (ι₀_overCone A b hb))).trans
        (const_comp _ _))
      (by rw [← Category.assoc, ι₁_overCone])
    refine ⟨c, ha, eq_of_lift_snd_fst_comp_eq ?_, (isLimitCone_iff_isFinalCone c).2 ?_⟩
    · rw [← coneCylinder_eq_legsMap, hc, overCone, Category.assoc]
    · rwa [hc, ha]

end Over

section Square

/-- The numbering `{0} ↦ 0`, `{1} ↦ 1`, `{0, 1} ↦ 2` of the cospan. -/
def cospanIndex (U : Finset (Fin 2)) : Fin 3 :=
  if 1 ∉ U then 0 else if 0 ∉ U then 1 else 2

/-- The inverse of the numbering of the cospan. -/
def cospanMember (k : Fin 3) : Finset (Fin 2) :=
  if k = 0 then {0} else if k = 1 then {1} else Finset.univ

theorem cospanIndex_mono : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty → U ⊆ V →
    cospanIndex U ≤ cospanIndex V := by decide

theorem cospanIndex_injOn : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty →
    cospanIndex U = cospanIndex V → U = V := by decide

theorem cospanIndex_not_subset : ∀ U V : Finset (Fin 2), U.Nonempty → V.Nonempty →
    cospanIndex U = 0 → cospanIndex V = 1 → ¬ U ⊆ V ∧ ¬ V ⊆ U := by decide

theorem nonempty_cospanMember : ∀ k : Fin 3, (cospanMember k).Nonempty := by decide

theorem cospanIndex_cospanMember : ∀ k : Fin 3, cospanIndex (cospanMember k) = k := by decide

theorem cospanMember_subset : ∀ k l : Fin 3, k ≤ l → ¬ (k = 0 ∧ l = 1) →
    cospanMember k ⊆ cospanMember l := by decide

/-- The map from the nerve of the cospan to the standard `2`-simplex given by the numbering. -/
def cospanMap : nerve cospanSet.{u} ⟶ (Δ[2] : SSet.{u}) where
  app n := ↾fun s : ComposableArrows cospanSet.{u} n.unop.len ↦ stdSimplex.objMk
    ⟨fun i ↦ cospanIndex (s.obj i).1.down, fun i j hij ↦
      cospanIndex_mono _ _ (s.obj i).2 (s.obj j).2 (subset_of_hom (s.map (homOfLE hij)))⟩
  naturality _ _ _ := rfl

instance : Mono cospanMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s s' h
  refine nerve.ext_of_isThin (funext fun i ↦ Subtype.ext (ULift.ext _ _
    (cospanIndex_injOn _ _ (s.obj i).2 (s'.obj i).2 ?_)))
  exact congrArg (fun x : (Δ[2] : SSet.{u}).obj n ↦ stdSimplex.asOrderHom x i) h

/-- The nerve of the cospan fills exactly the horn `Λ[2, 2]` of the standard `2`-simplex. -/
theorem range_cospanMap : Subcomplex.range cospanMap.{u} = horn 2 2 := by
  ext n x
  constructor
  · rintro ⟨s, rfl⟩
    rw [mem_horn_iff]
    intro h
    obtain ⟨i, hi⟩ := ((Set.eq_univ_iff_forall.1 h) 0).resolve_right (by decide)
    obtain ⟨j, hj⟩ := ((Set.eq_univ_iff_forall.1 h) 1).resolve_right (by decide)
    have hs := cospanIndex_not_subset _ _ (s.obj i).2 (s.obj j).2 hi hj
    rcases le_total i j with hij | hij
    · exact hs.1 (subset_of_hom (s.map (homOfLE hij)))
    · exact hs.2 (subset_of_hom (s.map (homOfLE hij)))
  · intro hx
    rw [mem_horn_iff] at hx
    refine ⟨Monotone.functor (f := fun i ↦ (⟨⟨cospanMember (stdSimplex.asOrderHom x i)⟩,
      nonempty_cospanMember _⟩ : cospanSet.{u})) fun i j hij ↦
        cospanMember_subset _ _ ((stdSimplex.asOrderHom x).monotone hij) ?_, ?_⟩
    · rintro ⟨hi, hj⟩
      refine hx (Set.eq_univ_iff_forall.2 fun k ↦ ?_)
      fin_cases k
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr rfl
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i ↦ cospanIndex_cospanMember _)))

/-- The horn `Λ[2, 2]` is the nerve of the cospan `{0} ⟶ {0, 1} ⟵ {1}`. -/
noncomputable def hornIsoCospan : (Λ[2, 2] : SSet.{u}) ≅ nerve cospanSet.{u} :=
  (asIso (Subcomplex.toRange cospanMap.{u}) ≪≫ Subcomplex.eqToIso range_cospanMap).symm

/-- The corner `(i, j)` of the square as a subset of `{0, 1}`. -/
def cornerSet (i j : Fin 2) : Finset (Fin 2) :=
  Finset.univ.filter fun k ↦ (k = 0 ∧ i = 1) ∨ (k = 1 ∧ j = 1)

theorem cornerSet_mono : ∀ i j i' j' : Fin 2, i ≤ i' → j ≤ j' →
    cornerSet i j ⊆ cornerSet i' j' := by decide

/-- The square as the cube of dimension two. -/
def squareCube : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ cube.{u} 2 where
  app _ := ↾fun s ↦ Monotone.functor (f := fun i ↦ ⟨cornerSet (stdSimplex.asOrderHom s.1 i)
    (stdSimplex.asOrderHom s.2 i)⟩) fun _ _ h ↦ cornerSet_mono _ _ _ _
      ((stdSimplex.asOrderHom s.1).monotone h) ((stdSimplex.asOrderHom s.2).monotone h)
  naturality _ _ _ := rfl

/-- The isomorphism from the horn to the cospan keeps the numbers of the vertices. -/
theorem cospanIndex_hornIsoCospan (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    cospanIndex (nerveEquiv (hornIsoCospan.hom.app _ k)).1.down = stdSimplex.asOrderHom k.1 0 :=
  congrArg (fun f : (Λ[2, 2] : SSet.{u}) ⟶ Λ[2, 2] ↦ stdSimplex.asOrderHom (f.app _ k).1 0)
    hornIsoCospan.hom_inv_id

/-- The value of the cone of the cube at a vertex of the horn. -/
theorem hornIsoCospan_overCone_app (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (l : Fin 3)
    (hl : stdSimplex.asOrderHom k.1 0 = l) (t : Fin 2) :
    (hornIsoCospan.{u}.hom ▷ Δ[1] ≫ overCone cospanSet.{u} ⟨∅⟩
        (fun U _ ↦ Finset.empty_subset U.down)).app _ (k, stdSimplex.obj₀Equiv.symm t) =
      nerveEquiv.symm ⟨if t = 0 then ∅ else cospanMember l⟩ := by
  have h := cospanIndex_hornIsoCospan k
  rw [hl, ← cospanIndex_cospanMember l] at h
  have hU := cospanIndex_injOn _ _ (nerveEquiv (hornIsoCospan.hom.app _ k)).2
    (nonempty_cospanMember l) h
  refine nerveEquiv.injective (ULift.ext _ _ ?_)
  fin_cases t
  · rfl
  · exact hU

/-- The cone of the cube is the cone of the square. -/
theorem hornIsoCospan_comp_overCone :
    hornIsoCospan.{u}.hom ▷ Δ[1] ≫ overCone cospanSet.{u} ⟨∅⟩
        (fun U _ ↦ Finset.empty_subset U.down) = cospanCollapse ≫ squareCube := by
  refine (horn₂₂.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
    (nerve_hom_ext_of_vertices ?_) (nerve_hom_ext_of_vertices ?_) <;> rintro ⟨x, y⟩ <;>
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x <;>
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  · refine (hornIsoCospan_overCone_app (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm a))
      (if a = 0 then 0 else 2) (by fin_cases a <;> rfl) t).trans (Eq.trans ?_ (congrArg
        (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] ↦ squareCube.app _ (f.app _
          (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm t))) ι₀₂_cospanCollapse).symm)
    refine nerveEquiv.injective (ULift.ext _ _ ?_)
    fin_cases a <;> fin_cases t <;> decide
  · refine (hornIsoCospan_overCone_app (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm a))
      (if a = 0 then 1 else 2) (by fin_cases a <;> rfl) t).trans (Eq.trans ?_ (congrArg
        (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] ↦ squareCube.app _ (f.app _
          (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm t))) ι₁₂_cospanCollapse).symm)
    refine nerveEquiv.injective (ULift.ext _ _ ?_)
    fin_cases a <;> fin_cases t <;> decide

/-- **A square is cartesian exactly when its two triangles form a pullback square.** -/
theorem isCartesianCube_iff_isPullbackSquare {X : SSet.{u}} [Quasicategory X]
    (q : cube.{u} 2 ⟶ X) :
    IsCartesianCube q ↔ IsPullbackSquare ((unitSquareTriangle 0 1).map (squareCube ≫ q))
      ((unitSquareTriangle 1 0).map (squareCube ≫ q)) := by
  have hv : (squareCube ≫ q).app (op ⦋0⦌) (unitSquareVertex 0 0) =
      q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) := rfl
  have hc := hornIsoCospan_comp_overCone.{u}
  rw [isPullbackSquare_iff_isFinalCone, IsCartesianCube, isLimitOver_iff_isFinalCone, hv,
    ← Category.assoc, ← hc, Category.assoc]
  refine ⟨fun h ↦ h.precomp_iso hornIsoCospan, fun h ↦ ?_⟩
  have h' := h.precomp_iso hornIsoCospan.symm
  rwa [← Category.assoc, ← comp_whiskerRight, Iso.symm_hom, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp] at h'

end Square

end SSet
