import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.PointedMorita.OpenCube
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# Factorization algebras on the open cube

Gwilliam and Scheimbauer have factorization algebras on the open cube `(0, 1)ⁿ`, constructible for
hyperplanes that are perpendicular to the axes.  An increasing bijection of the line with the open
interval makes them factorization algebras on `ℝⁿ`.

## Main definitions

* `PointedMorita.IsCubeConstructible`: the constructible factorization algebras on copies of the
  open cube.
* `PointedMorita.cubeCategories`: their infinity-categories.
* `PointedMorita.cubeCategoriesIso`: they are the infinity-categories of constructible
  factorization algebras on copies of `ℝⁿ`.

## Main results

* `PointedMorita.isCubeConstructible_iff`
-/

universe u

open CategoryTheory HigherCat SSet Simplicial Opposite TopologicalSpace InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace PointedMorita

variable {n m : ℕ} {r : SegalGamma}

/-- An open subset of the open cube is an *open box* if it is a product of open intervals whose ends
lie in `(0, 1)`. -/
def IsCubeBox (U : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))) : Prop :=
  ∃ lo hi : Fin n → Set.Ioo (0 : ℝ) 1, (∀ d, lo d < hi d) ∧
    (U : Set (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))) =
      ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (lo d) (hi d)

/-- The part of an open subset of the open cube in the copies that belong to `a`. -/
def cubeCopies (a : Set (Fin r)) :
    Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1)) →o Opens (CubeCopies.{u} n r) where
  toFun U := ⟨a ×ˢ (U : Set _), (isOpen_discrete a).prod U.isOpen⟩
  monotone' _ _ h := Set.prod_mono_right h

/-- A factorization algebra on `r` copies of the open cube is *constructible* for hyperplanes with
the coordinates `s d` in the direction `d` if the map from its value on some copies of an open box
`U` to its value on the same copies of an open box `W` that contains `U` is an equivalence whenever
`U` and `W` meet the same flats.  The flats are the intersections of hyperplanes, one in each of the
directions that belong to a member of `𝒯`.

See more: gwilliam-scheimbauer-duals-adjoints p.21 -/
def IsCubeConstructible (𝒯 : Set (Set (Fin n))) (s : Fin n → Set (Set.Ioo (0 : ℝ) 1))
    (C : SymmetricMonoidalInfinityCategory.{u})
    (A : nerve (OpenFam (CubeCopies.{u} n r)) ⟶ C.total) : Prop :=
  IsFactorizationAlgebra C A ∧
    ∀ (a : Set (Fin r)) (U W : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))) (h : U ≤ W),
      IsCubeBox U → IsCubeBox W →
      (∀ T ∈ 𝒯, ∀ x : Fin n → Set.Ioo (0 : ℝ) 1, (∀ d ∈ T, x d ∈ s d) →
        ((∃ y ∈ U, ∀ d ∈ T, y.down d = x d) ↔ ∃ y ∈ W, ∀ d ∈ T, y.down d = x d)) →
      IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((cubeCopies a).monotone h))))))

variable (n) in
/-- Open subsets of the open cube, as open subsets of `ℝⁿ`. -/
def spaceComap : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1)) →o Opens (ULift.{u} (Fin n → ℝ)) :=
  OrderHomClass.toOrderHom (Opens.comap (spaceHomeo n : C(_, _)))

theorem surjective_spaceComap : Function.Surjective (spaceComap.{u} n) := fun U =>
  ⟨⟨(spaceHomeo n).symm ⁻¹' U, U.isOpen.preimage (spaceHomeo n).symm.continuous⟩,
    Opens.ext ((spaceHomeo n).toEquiv.preimage_symm_preimage _)⟩

theorem spaceComap_le_iff {U W : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))} :
    spaceComap n U ≤ spaceComap n W ↔ U ≤ W :=
  (spaceHomeo n).surjective.preimage_subset_preimage_iff

theorem isCubeBox_iff {U : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))} :
    IsCubeBox U ↔ IsOpenBox (spaceComap n U) := by
  have key (lo hi : Fin n → Set.Ioo (0 : ℝ) 1) :
      ULift.down ⁻¹' (Set.univ.pi fun d => Set.Ioo (openLine.symm (lo d)) (openLine.symm (hi d))) =
        spaceHomeo.{u} n ⁻¹' (ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (lo d) (hi d)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, OrderIso.symm_apply_lt,
      OrderIso.lt_symm_apply]
    rfl
  constructor
  · rintro ⟨lo, hi, h, hU⟩
    exact ⟨_, _, fun d => openLine.symm.strictMono (h d), by
      rw [key, ← hU]
      rfl⟩
  · rintro ⟨lo, hi, h, hU⟩
    refine ⟨fun d => openLine (lo d), fun d => openLine (hi d), fun d => openLine.strictMono (h d),
      (spaceHomeo.{u} n).surjective.preimage_injective ?_⟩
    rw [← key]
    simp only [OrderIso.symm_apply_apply]
    exact hU

theorem exists_cube_iff {U : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))} {T : Set (Fin n)}
    {x : Fin n → ℝ} : (∃ y ∈ U, ∀ d ∈ T, y.down d = openLine (x d)) ↔
      ∃ y ∈ spaceComap n U, ∀ d ∈ T, y.down d = x d := by
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨(spaceHomeo n).symm y, show spaceHomeo n _ ∈ U by simpa using hy, fun d hd => ?_⟩
    exact openLine.symm_apply_eq.2 (h d hd)
  · rintro ⟨y, hy, h⟩
    exact ⟨spaceHomeo n y, hy, fun d hd => congrArg openLine (h d hd)⟩

variable (n r) in
/-- Copies of `ℝⁿ` go to copies of the open cube. -/
abbrev toCube : C(Copies.{u} n r, CubeCopies.{u} n r) := cubeHomeo n r

variable {𝒯 : Set (Set (Fin n))} {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}

theorem isFactorizationAlgebra_cube_iff :
    IsFactorizationAlgebra C (nerveMap (OpenFam.preimage (toCube n r)) ≫ A) ↔
      IsFactorizationAlgebra C A := by
  refine ⟨fun h => ?_, fun h => h.pushforward _⟩
  let g : C(CubeCopies.{u} n r, Copies.{u} n r) := (cubeHomeo n r).symm
  have e : nerveMap (OpenFam.preimage g) ≫ nerveMap (OpenFam.preimage (toCube n r)) = 𝟙 _ := by
    have h : (OrderHomClass.toOrderHom (Opens.comap (toCube.{u} n r))).comp
        (OrderHomClass.toOrderHom (Opens.comap g)) = OrderHom.id :=
      OrderHom.ext _ _ (funext fun U => Opens.ext
        ((cubeHomeo n r).toEquiv.preimage_symm_preimage _))
    exact (nerveMap_mapOpens_congr h (fun _ _ h => (h.preimage _).preimage _)
      fun _ _ h => h).trans rfl
  have := h.pushforward g
  rwa [← Category.assoc, e, Category.id_comp] at this

theorem isInvertibleEdge_cube_iff {a : Set (Fin r)}
    {U W : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))} (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' ((nerveMap (OpenFam.preimage (toCube n r)) ≫ A).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((cubeCopies a).monotone h)))))) ↔
      IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map
        (homOfLE ((copies a).monotone ((spaceComap n).monotone h))))))) := by
  have e : (nerveMap (OpenFam.preimage (toCube n r)) ≫ A).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((cubeCopies a).monotone h)))) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map
          (homOfLE ((copies a).monotone ((spaceComap n).monotone h))))) :=
    congrArg (A.app (op ⦋1⦌)) (nerveMap_app_mk₁ (OpenFam.preimage (toCube.{u} n r)) _)
  exact ⟨isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := Edge.mk' _) e,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := Edge.mk' _) e.symm⟩

/-- **The constructible factorization algebras on the open cube are those on `ℝⁿ`.** -/
theorem isCubeConstructible_iff {X : Stratification n m} :
    IsCubeConstructible 𝒯 (fun d => Set.range fun i => openLine (X.cut d i)) C
        (nerveMap (OpenFam.preimage (toCube n r)) ≫ A) ↔ X.IsConstructible 𝒯 C A := by
  refine and_congr isFactorizationAlgebra_cube_iff ?_
  have hM (U W : Opens (ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1))) :
      (∀ T ∈ 𝒯, ∀ y : Fin n → Set.Ioo (0 : ℝ) 1,
        (∀ d ∈ T, y d ∈ Set.range fun i => openLine (X.cut d i)) →
          ((∃ z ∈ U, ∀ d ∈ T, z.down d = y d) ↔ ∃ z ∈ W, ∀ d ∈ T, z.down d = y d)) ↔
        X.MeetSameFlats 𝒯 (spaceComap n U : Set (ULift.{u} (Fin n → ℝ))) (spaceComap n W) := by
    refine forall₂_congr fun T hT => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · exact exists_cube_iff.symm.trans ((h (fun d => openLine (y.down d)) fun d hd => by
        obtain ⟨i, hi⟩ := hy d hd
        exact ⟨i, congrArg openLine hi⟩).trans exists_cube_iff)
    · obtain ⟨y, rfl⟩ : ∃ y' : Fin n → ℝ, (fun d => openLine (y' d)) = y :=
        ⟨fun d => openLine.symm (y d), funext fun d => openLine.apply_symm_apply (y d)⟩
      exact exists_cube_iff.trans ((h ⟨y⟩ fun d hd => by
        obtain ⟨i, hi⟩ := hy d hd
        exact ⟨i, openLine.injective hi⟩).trans exists_cube_iff.symm)
  refine forall_congr' fun a => ⟨fun h U W hUW hU hW hm => ?_, fun h U W hUW hU hW hm => ?_⟩
  · obtain ⟨U, rfl⟩ := surjective_spaceComap U
    obtain ⟨W, rfl⟩ := surjective_spaceComap W
    have hUW' := spaceComap_le_iff.1 hUW
    exact (isInvertibleEdge_cube_iff hUW').1 (h U W hUW' (isCubeBox_iff.2 hU)
      (isCubeBox_iff.2 hW) ((hM U W).2 hm))
  · exact (isInvertibleEdge_cube_iff hUW).2 (h _ _ ((spaceComap n).monotone hUW)
      (isCubeBox_iff.1 hU) (isCubeBox_iff.1 hW) ((hM U W).1 hm))

section Rows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (𝒯 : Set (Set (Fin n)))
  (h : IsSymmetricMonoidal (π.app (op (zeroIndex m))))

/-- The factorization algebras on several copies of the open cube that are constructible for the
hyperplanes of a stratification, read in the rows. -/
def cubeRowAlgebras (x : SegalGamma × Stratification n m) :
    Set ((cubeOpens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x) :=
  {a | ∃ A, IsCubeConstructible 𝒯 (fun d => Set.range fun i => openLine (x.2.cut d i)) ⟨_, _, h⟩ A ∧
    A ≫ 𝒱.map (toZero ((rowIndex n m).obj x).unop).op = a}

variable {π 𝒯 h}

theorem exists_cubeOpensIso_comp {x : SegalGamma × Stratification n m} {T : SSet.{u}}
    (A : (cubeOpens n m).obj (op x) ⟶ T) : ∃ A', (cubeOpensIso n m).hom.app (op x) ≫ A' = A :=
  ⟨_, ((cubeOpensIso n m).app (op x)).hom_inv_id_assoc A⟩

theorem mem_cubeRowAlgebras_iff {x : SegalGamma × Stratification n m}
    {a : (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x} :
    (cubeOpensIso n m).hom.app (op x) ≫ a ∈ cubeRowAlgebras π 𝒯 h x ↔ a ∈ rowAlgebras π 𝒯 h x := by
  constructor
  · rintro ⟨A, hA, e⟩
    obtain ⟨A, rfl⟩ := exists_cubeOpensIso_comp (T := 𝒱.obj (op (zeroIndex m))) A
    have e : (cubeOpensIso n m).hom.app (op x) ≫
        A ≫ 𝒱.map (toZero ((rowIndex n m).obj x).unop).op =
          (cubeOpensIso n m).hom.app (op x) ≫ a := e
    exact ⟨A, isCubeConstructible_iff.1 hA,
      (Iso.cancel_iso_hom_left ((cubeOpensIso n m).app (op x)) _ _).1 e⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, isCubeConstructible_iff.2 hA, Category.assoc _ _ _⟩

theorem map_comp_mem_cubeRowAlgebras {x y : SegalGamma × Stratification n m} (f : x ⟶ y)
    {a : (cubeOpens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x} (ha : a ∈ cubeRowAlgebras π 𝒯 h x) :
    (cubeOpens n m).map f.op ≫ a ≫ (rowIndex n m ⋙ 𝒱).map f ∈ cubeRowAlgebras π 𝒯 h y := by
  obtain ⟨a, rfl⟩ := exists_cubeOpensIso_comp a
  rw [Category.assoc, (cubeOpensIso n m).hom.naturality_assoc, mem_cubeRowAlgebras_iff]
  exact map_comp_mem_rowAlgebras π f (mem_cubeRowAlgebras_iff.1 ha)

variable (π 𝒯 h) in
/-- The functor that sends `r` and a stratification to the infinity-category of constructible
factorization algebras on `r` copies of the open cube. -/
def cubeCategories : SegalGamma × Stratification n m ⥤ SSet.{u} :=
  mapsOverFunctor (S := cubeOpens n m) (T := rowIndex n m ⋙ 𝒱) { app := fun _ => OpenFam.proj _ }
    (Functor.whiskerLeft (rowIndex n m) π) (cubeRowAlgebras π 𝒯 h)
    fun _ _ f _ => map_comp_mem_cubeRowAlgebras f

variable (π 𝒯 h) in
/-- **Factorization algebras on the open cube are factorization algebras on `ℝⁿ`.** -/
def cubeCategoriesIso : cubeCategories π 𝒯 h ≅ factorizationCategories π 𝒯 h where
  hom := mapsOverNatTrans (cubeOpensIso n m).inv (𝟙 _) rfl rfl fun x a ha => by
    have e := ((cubeOpensIso n m).app (op x)).hom_inv_id_assoc a
    exact mem_cubeRowAlgebras_iff.1 (Set.mem_of_eq_of_mem e ha)
  inv := mapsOverNatTrans (cubeOpensIso n m).hom (𝟙 _) rfl rfl fun x a ha =>
    mem_cubeRowAlgebras_iff.2 ha
  hom_inv_id := by
    refine NatTrans.ext (funext fun x => (cancel_mono (mapsOver (OpenFam.proj _)
      (π.app ((rowIndex n m).obj x)) (cubeRowAlgebras π 𝒯 h x)).ι).1 ?_)
    have e : (cubeOpensIso.{u} n m).hom.app (op x) ≫ (cubeOpensIso n m).inv.app (op x) = 𝟙 _ :=
      ((cubeOpensIso n m).app (op x)).hom_inv_id
    exact (congrArg (Subcomplex.ι _ ≫ ·) ((ihomMap_comp _ _ _ _).symm.trans
      ((congrArg₂ ihomMap e (Category.comp_id _)).trans ihomMap_id))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  inv_hom_id := by
    refine NatTrans.ext (funext fun x => (cancel_mono (mapsOver (OpenFam.proj _)
      (π.app ((rowIndex n m).obj x)) (rowAlgebras π 𝒯 h x)).ι).1 ?_)
    have e : (cubeOpensIso.{u} n m).inv.app (op x) ≫ (cubeOpensIso n m).hom.app (op x) = 𝟙 _ :=
      ((cubeOpensIso n m).app (op x)).inv_hom_id
    exact (congrArg (Subcomplex.ι _ ≫ ·) ((ihomMap_comp _ _ _ _).symm.trans
      ((congrArg₂ ihomMap e (Category.comp_id _)).trans ihomMap_id))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)

end Rows

end PointedMorita
