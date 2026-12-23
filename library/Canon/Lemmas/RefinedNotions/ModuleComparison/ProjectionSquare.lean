import Canon.Lemmas.DerivedGeometry.SimplicialModules.FlatTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairComplexIso
import Canon.Lemmas.RefinedNotions.ModuleComparison.PairSquare

/-!
# The projection formula for tuples of simplicial modules

Let `φ : A ⟶ B` be a map of simplicial algebras, `N` a module over `B` and `M` one over `A`.  The
tensor product over `A` of the restriction of `N` and `M` maps to the tensor product over `B` of
`N` and the base change of `M` by a total quasi-isomorphism.

## Main results

* `RefinedNotions.isTotalQuasiIso_of_members`: this map is a total quasi-isomorphism.
* `RefinedNotions.exists_projection_square`: the pairs and the maps between them.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Koszul DerivedGeometry.SimplicialModuleTuple SimplicialDifferential

namespace RefinedNotions

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- A map of algebras as a map of bases of tuples with `n` positions. -/
abbrev tupleBase (n : ℕ) :
    ((A, FinPtd.of n) : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) ⟶
      (B, FinPtd.of n) :=
  (φ, 𝟙 (FinPtd.of.{u + 1} n))

/-- A map over a map of algebras keeps the positions. -/
theorem fibre_fibrePos {n : ℕ} {Z : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
    {W : (base k).Fiber (B, FinPtd.of.{u + 1} n)} (h : Z.1 ⟶ W.1)
    [(base k).IsHomLift (tupleBase φ n) h] (i : Fin n) :
    fibre (h.hom.app (op ⦋0⦌)).indexHom (fibrePos W i) = {fibrePos Z i} := by
  have key : ∀ {a b : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
      (ha : a = (A, FinPtd.of.{u + 1} n)) (hb : b = (B, FinPtd.of.{u + 1} n)) (g : a ⟶ b)
      (_ : g = eqToHom ha ≫ tupleBase φ n ≫ eqToHom hb.symm) (c : Fin a.2.card),
      g.2 c = some (Fin.cast ((congrArg (fun z => z.2.card) ha).trans
        (congrArg (fun z => z.2.card) hb).symm) c) := by
    rintro a b rfl hb g hg c
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    subst hg
    rfl
  ext c
  rw [mem_fibre, Finset.mem_singleton]
  refine (Eq.congr_left (key Z.2 W.2 ((base k).map h) (IsHomLift.fac' (base k) _ h) c)).trans ?_
  refine Iff.trans ⟨fun e => (Option.some.inj e :), fun e => congrArg some e⟩ ?_
  exact ⟨fun e => Fin.ext (Fin.ext_iff.1 e :), fun e => Fin.ext (Fin.ext_iff.1 e :)⟩

/-- A map between members over a map of algebras fixes the position at every level. -/
theorem indexHom_member_hom {n m : ℕ} {Z : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
    {W : (base k).Fiber (B, FinPtd.of.{u + 1} m)} {i : Fin n} {j : Fin m}
    (g : (fibreMember Z i).1 ⟶ (fibreMember W j).1) [(base k).IsHomLift (pushBase φ) g]
    (l : SimplexCategoryᵒᵖ) : (g.hom.app l).indexHom = 𝟙 _ := by
  have e : ((base k).map g).2 = 𝟙 (FinPtd.of.{u + 1} 1) := by
    rw [IsHomLift.fac' (base k) (pushBase φ) g]
    simp only [CategoryTheory.prod_comp, eqToHom_snd, Category.id_comp, eqToHom_trans]
    exact eqToHom_refl _ _
  rw [(fibreMember Z i).1.indexHom_app g, show (g.hom.app (op ⦋0⦌)).indexHom = 𝟙 _ from e]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- A map of tuples has the values of the map of members. -/
theorem levelHom_eq_of_member {n : ℕ} {Z : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
    {W : (base k).Fiber (B, FinPtd.of.{u + 1} n)} (h : Z.1 ⟶ W.1)
    [(base k).IsHomLift (tupleBase φ n) h] (i : Fin n)
    (g : (fibreMember Z i).1 ⟶ (fibreMember W i).1) (hg : (base k).IsHomLift (pushBase φ) g)
    (e : Z.1.projMember (fibrePos Z i) ≫ g = h ≫ W.1.projMember (fibrePos W i))
    (l : SimplexCategoryᵒᵖ) (x : ((Z.1.obj.obj l).obj (Z.1.positionAt (fibrePos Z i) l)).carrier) :
    levelHom h (fibre_fibrePos φ h i) l x = levelHom g (fibre_onlyPosition g φ hg) l x :=
  (ModuleTuple.extend_member _ _ (h.hom.app l) (g.hom.app l) (indexHom_member_hom φ g l)
    (congrArg (fun t : Z.1 ⟶ W.1.member (fibrePos W i) => t.hom.app l) e) _ _ _ _ x).symm

/-- A map over a map of algebras that is a quasi-isomorphism of complexes is bijective on
homology at every level. -/
theorem isHomologyEquiv_levelHom {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (g : X.1 ⟶ Y.1) (hg : (base k).IsHomLift (pushBase φ) g)
    [QuasiIso (flatHom φ g hg)] (l : SimplexCategoryᵒᵖ) :
    IsHomologyEquiv (fibreLevel X l).d (fibreLevel Y l).d
      (levelHom g (fibre_onlyPosition g φ hg) l) :=
  (isHomologyEquiv_of_quasiIso (flatHom φ g hg) l).of_square (F := valueSum X l)
    (F' := valueSum Y l) (bijective_valueSum X l) (bijective_valueSum Y l)
    (valueSum_sumDifferential X l) (valueSum_sumDifferential Y l)
    fun x => (valueSum_flatHom φ g hg l x).symm

/-- A map over a map of positions has bijective maps of rings. -/
theorem ringMap_bijective_of_positionBase {n m : ℕ} (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)
    {X Y : SimplicialModuleTuple k} (η : X ⟶ Y) [(base k).IsHomLift (positionBase A f) η]
    (l : SimplexCategoryᵒᵖ) : Function.Bijective ((ringMap η).app l) := by
  have : IsIso ((toSimplicialAlgebra k).map η) := by
    have e := congrArg Prod.fst (IsHomLift.fac' (base k) (positionBase A f) η)
    simp only [Functor.prod'_map, prod_comp_fst, eqToHom_fst] at e
    rw [e]
    infer_instance
  exact ringMap_bijective_of_isIso l

variable {φ}

/-- **The projection formula for given pairs.**  Let `h` be a map of pairs over `φ` that is a
quasi-isomorphism at every level on the first members and the base change on the second.  Then
the map of their tensor products is a total quasi-isomorphism. -/
theorem isTotalQuasiIso_of_members {Z : (base k).Fiber (A, FinPtd.of.{u + 1} 2)}
    {W : (base k).Fiber (B, FinPtd.of.{u + 1} 2)} {Z' : (base k).Fiber (singleBase A)}
    {W' : (base k).Fiber (singleBase B)} (h : Z.1 ⟶ W.1) [(base k).IsHomLift (tupleBase φ 2) h]
    (c : Z.1 ⟶ Z'.1) [(base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) c]
    (d : W.1 ⟶ W'.1) [(base k).IsStronglyCocartesian (positionBase B (FinPtd.fold 2)) d]
    (h' : Z'.1 ⟶ W'.1) [hh' : (base k).IsHomLift (pushBase φ) h'] (hc : c ≫ h' = h ≫ d)
    (g₀ : (fibreMember Z 0).1 ⟶ (fibreMember W 0).1) [hg₀ : (base k).IsHomLift (pushBase φ) g₀]
    (e₀ : Z.1.projMember (fibrePos Z 0) ≫ g₀ = h ≫ W.1.projMember (fibrePos W 0))
    [QuasiIso (flatHom φ g₀ hg₀)] (g₁ : (fibreMember Z 1).1 ⟶ (fibreMember W 1).1)
    [hg₁ : (base k).IsStronglyCocartesian (pushBase φ) g₁]
    (e₁ : Z.1.projMember (fibrePos Z 1) ≫ g₁ = h ≫ W.1.projMember (fibrePos W 1)) :
    IsTotalQuasiIso h' := by
  refine (isTotalQuasiIso_iff_isHomologyEquiv h').2
    ⟨isIso_indexHom_of_isHomLift_pushBase h' hh', fun a b ha => ?_⟩
  obtain rfl := eq_onlyPosition Z' a
  obtain rfl := eq_onlyPosition W' b
  refine isHomologyEquiv_of_fibre_pair_of_basis (φ := c) (φ' := d) (w := h)
    (fibre_fibrePos φ h 1) (fibrePos_zero_lt_one W) (fibre_fold_position d)
    (isLevelLift_of_isStronglyCocartesian (positionBase A (FinPtd.fold 2)) c)
    (ringMap_bijective_of_positionBase (A := A) (FinPtd.fold 2) c)
    (isLevelLift_of_isStronglyCocartesian (positionBase B (FinPtd.fold 2)) d)
    (ringMap_bijective_of_positionBase (A := B) (FinPtd.fold 2) d) hc ha
    (fibrePos_zero_lt_one Z) (fibre_fibrePos φ h 0) (fibre_fold_position c) (fun l => ?_)
    fun l => ?_
  · exact (congrArg (IsHomologyEquiv _ _) (AddMonoidHom.ext
      (levelHom_eq_of_member φ h 0 g₀ hg₀ e₀ l))).mpr (isHomologyEquiv_levelHom φ g₀ hg₀ l)
  · have hg := hg₁.toIsHomLift
    obtain ⟨ι, e, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton
      ((fibreMember Z 1).1.property.2.2 l) (g₁.hom.app l)
      (isLevelLift_of_isStronglyCocartesian (pushBase φ) g₁ l)
      (fibre_app_positionAt g₁ (fibre_onlyPosition g₁ φ hg) l)
    exact ⟨ι, e, b, fun i => (levelHom_eq_of_member φ h 1 g₁ hg e₁ l (e i)).trans (hb i).symm⟩

/-- Maps of members over a map of algebras come from a map of tuples. -/
theorem exists_hom_of_members {n : ℕ} {Z : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
    {W : (base k).Fiber (B, FinPtd.of.{u + 1} n)}
    (g : ∀ i, (fibreMember Z i).1 ⟶ (fibreMember W i).1)
    (hg : ∀ i, (base k).IsHomLift (pushBase φ) (g i)) :
    ∃ h : Z.1 ⟶ W.1, (base k).IsHomLift (tupleBase φ n) h ∧
      ∀ i, Z.1.projMember (fibrePos Z i) ≫ g i = h ≫ W.1.projMember (fibrePos W i) := by
  let pos (x : Fin (W.1.obj.obj (op ⦋0⦌)).index.card) : Fin n :=
    Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) W.2 :) x
  obtain ⟨h, hh, hp⟩ := exists_comp_projMember (X := W.1) (Z := Z.1)
    (eqToHom Z.2 ≫ tupleBase φ n ≫ eqToHom W.2.symm)
    (fun x => Z.1.projMember (fibrePos Z (pos x)) ≫ g (pos x)) (fun x => by
      have := isStronglyCocartesian_fibreMember Z (pos x)
      have := isStronglyCocartesian_fibreMember W (pos x)
      have := hg (pos x)
      have h₁ := IsHomLift.fac' (base k) (positionBase A (FinPtd.rho n (pos x)) ≫ pushBase φ)
        (Z.1.projMember (fibrePos Z (pos x)) ≫ g (pos x))
      have h₂ : (base k).map (W.1.projMember x) = eqToHom W.2 ≫
          positionBase B (FinPtd.rho n (pos x)) ≫ eqToHom (fibreMember W (pos x)).2.symm :=
        IsHomLift.fac' (base k) (positionBase B (FinPtd.rho n (pos x)))
          (W.1.projMember (fibrePos W (pos x)))
      refine h₁.trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂).symm)
      refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
        (conj_comp_conj _ _ _ _ _ _).symm
      exact Prod.ext ((Category.id_comp φ).trans (Category.comp_id φ).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact ⟨h, IsHomLift.of_fac' (base k) _ h Z.2 W.2 hh, fun i => (hp (fibrePos W i)).symm⟩

/-- **The projection formula for tuples.**  Let `W` be a pair over `B` whose second member is
transported from `M` over `A` along `e`, and `d` the map to its tensor product.  Then the pair
`Z` over `A` of the restricted first member of `W` and of `M` has a tensor product that maps to
that of `W` by a total quasi-isomorphism. -/
theorem exists_projection_square (W : (base k).Fiber (B, FinPtd.of.{u + 1} 2))
    (M : (base k).Fiber (singleBase A)) (e : M.1 ⟶ (fibreMember W 1).1)
    [(base k).IsStronglyCocartesian (pushBase φ) e] (W' : (base k).Fiber (singleBase B))
    (d : W.1 ⟶ W'.1) [(base k).IsStronglyCocartesian (positionBase B (FinPtd.fold 2)) d] :
    ∃ (Z : (base k).Fiber (A, FinPtd.of.{u + 1} 2)) (Z' : (base k).Fiber (singleBase A))
      (h : Z.1 ⟶ W.1) (a₀ : Z.1 ⟶ ((restrictTuple φ).obj (fibreMember W 0)).1)
      (a₁ : Z.1 ⟶ M.1) (c : Z.1 ⟶ Z'.1) (h' : Z'.1 ⟶ W'.1),
      (base k).IsHomLift (tupleBase φ 2) h ∧
      (base k).IsStronglyCocartesian (positionBase A (FinPtd.rho 2 0)) a₀ ∧
      (base k).IsStronglyCocartesian (positionBase A (FinPtd.rho 2 1)) a₁ ∧
      (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) c ∧
      (base k).IsHomLift (pushBase φ) h' ∧
      a₀ ≫ restrictCounit φ (fibreMember W 0) = h ≫ W.1.projMember (fibrePos W 0) ∧
      a₁ ≫ e = h ≫ W.1.projMember (fibrePos W 1) ∧ c ≫ h' = h ≫ d ∧ IsTotalQuasiIso h' := by
  let N := (restrictTuple φ).obj (fibreMember W 0)
  let Z := (tupleOf A 2).obj ![N, M]
  let i₀ : fibreMember Z 0 ≅ N := (tupleOfMemberIso A (0 : Fin 2)).app ![N, M]
  let i₁ : fibreMember Z 1 ≅ M := (tupleOfMemberIso A (1 : Fin 2)).app ![N, M]
  have hi₀ := i₀.hom.2
  have hi₁ := i₁.hom.2
  have : IsIso i₀.hom.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map i₀.hom))
  have : IsIso i₁.hom.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map i₁.hom))
  have hr := isHomLift_restrictCounit φ (fibreMember W 0)
  let g₀ : (fibreMember Z 0).1 ⟶ (fibreMember W 0).1 :=
    i₀.hom.1 ≫ restrictCounit φ (fibreMember W 0)
  let g₁ : (fibreMember Z 1).1 ⟶ (fibreMember W 1).1 := i₁.hom.1 ≫ e
  have hg₀ : (base k).IsHomLift (pushBase φ) g₀ :=
    IsHomLift.comp_lift_id_left (base k) (pushBase φ) _ i₀.hom.1
  have hφ : 𝟙 (singleBase A) ≫ pushBase φ = pushBase φ := Category.id_comp _
  have hg₁ : (base k).IsStronglyCocartesian (pushBase φ) g₁ :=
    hφ ▸ (inferInstance : (base k).IsStronglyCocartesian (𝟙 (singleBase A) ≫ pushBase φ)
      (i₁.hom.1 ≫ e))
  have hq : QuasiIso (flatHom φ g₀ hg₀) := by
    have := quasiIso_resolutionCounit
      ((restrictComplex φ).obj ((fibreComplex B).obj (fibreMember W 0)))
    rw [← comp_flatHom φ (restrictCounit φ (fibreMember W 0)) hr i₀.hom hg₀,
      flatHom_restrictCounit]
    infer_instance
  obtain ⟨h, hh, hp⟩ := exists_hom_of_members (Z := Z) (W := W)
    (Fin.cons g₀ (Fin.cons g₁ finZeroElim))
    (Fin.forall_fin_two.2 ⟨hg₀, hg₁.toIsHomLift⟩)
  obtain ⟨Z', c, hc⟩ := exists_fibre_lift Z (positionBase A (FinPtd.fold 2))
  have hd : (base k).IsHomLift (positionBase A (FinPtd.fold 2) ≫ pushBase φ) (h ≫ d) := by
    rw [show positionBase A (FinPtd.fold 2) ≫ pushBase φ =
      tupleBase φ 2 ≫ positionBase B (FinPtd.fold 2) from
        Prod.ext ((Category.id_comp φ).trans (Category.comp_id φ).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)]
    infer_instance
  have hp₀ := isStronglyCocartesian_fibreMember Z 0
  have hp₁ := isStronglyCocartesian_fibreMember Z 1
  let h' := Functor.IsStronglyCocartesian.map (base k) (positionBase A (FinPtd.fold 2)) c
    (g := pushBase φ) rfl (h ≫ d)
  have hh' : (base k).IsHomLift (pushBase φ) h' :=
    Functor.IsStronglyCocartesian.map_isHomLift (base k) (positionBase A (FinPtd.fold 2)) c
      (g := pushBase φ) rfl (h ≫ d)
  have hch' : c ≫ h' = h ≫ d :=
    Functor.IsStronglyCocartesian.fac (base k) (positionBase A (FinPtd.fold 2)) c
      (g := pushBase φ) rfl (h ≫ d)
  refine ⟨Z, Z', h, Z.1.projMember (fibrePos Z 0) ≫ i₀.hom.1,
    Z.1.projMember (fibrePos Z 1) ≫ i₁.hom.1, c, h', hh, ?_, ?_, hc, hh',
    (Category.assoc _ _ _).trans (hp 0), (Category.assoc _ _ _).trans (hp 1), hch',
    isTotalQuasiIso_of_members (φ := φ) h c d h' hch' g₀ (hp 0) g₁ (hp 1)⟩
  · rw [← Category.comp_id (positionBase A (FinPtd.rho 2 0))]
    infer_instance
  · rw [← Category.comp_id (positionBase A (FinPtd.rho 2 1))]
    infer_instance

end RefinedNotions
