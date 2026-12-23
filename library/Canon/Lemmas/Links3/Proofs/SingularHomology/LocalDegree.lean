/-
The local degree of a map of spheres.
-/
import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Published3.SingularHomology.LocalDegree

/-!
# The local degree of a map of spheres

The proofs take the local degree of a map of `Sⁿ` to itself in the relative homology of pairs of
spaces, the official notion in that of pairs of subsets of one space.  The two relative homologies
are naturally isomorphic, so that the two local degrees agree on the spheres of positive dimension,
for which the official one is defined.

* `exists_dataEquiv`: the neighbourhoods in which a local degree is taken are the same.
* `hasLocalDegree_iff`, `localDegree_eq`: the local degree taken in them is the same.
-/

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology

namespace Published3.Links.LocalDegree

/-! ### Two forms of relative homology -/

section Pairs

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} {A' B' : Set Y}

/-- The two forms of the coefficients `ℤ` give isomorphic complexes of singular chains. -/
def coefficientIso : (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅ TopCat.singularChainComplex ℤ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso

/-- The relative chains of two subsets `B ⊆ A` as those of a pair of spaces which is homeomorphic
to `(A, B)`. -/
def pairIso (h : B ⊆ A) (P : TopPair.{0}) (a : TopCat.of A ≅ P.fst) (b : TopCat.of B ≅ P.snd)
    (w : TopCat.ofHom (restrictPair (ContinuousMap.id X) h) ≫ a.hom = b.hom ≫ P.map) :
    relativeChainComplex ℤ A B h ≅ P.singularChainComplex ℤ :=
  cokernel.mapIso _ _ (coefficientIso.app _ ≪≫ (TopCat.singularChainComplex ℤ).mapIso b)
    (coefficientIso.app _ ≪≫ (TopCat.singularChainComplex ℤ).mapIso a) (by
      have h1 := coefficientIso.hom.naturality (TopCat.ofHom (restrictPair (ContinuousMap.id X) h))
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
      rw [← Functor.map_comp, ← w, Functor.map_comp]
      exact (reassoc_of% h1) _)

/-- The quotient map to the relative chains. -/
theorem toRelativeChainComplex_pairIso (h : B ⊆ A) (P : TopPair.{0}) (a : TopCat.of A ≅ P.fst)
    (b : TopCat.of B ≅ P.snd)
    (w : TopCat.ofHom (restrictPair (ContinuousMap.id X) h) ≫ a.hom = b.hom ≫ P.map) :
    toRelativeChainComplex ℤ A B h ≫ (pairIso h P a b w).hom =
      coefficientIso.hom.app (TopCat.of A) ≫ (TopCat.singularChainComplex ℤ).map a.hom ≫
        cokernel.π ((TopCat.singularChainComplex ℤ).map P.map) :=
  (cokernel.π_desc _ _ _).trans (Category.assoc _ _ _)

/-- The identification of relative chains is compatible with the maps of pairs. -/
theorem relativeHomology_map_pairIso (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {P Q : TopPair.{0}}
    {a : TopCat.of A ≅ P.fst} {b : TopCat.of B ≅ P.snd}
    (w : TopCat.ofHom (restrictPair (ContinuousMap.id X) h) ≫ a.hom = b.hom ≫ P.map)
    {a' : TopCat.of A' ≅ Q.fst} {b' : TopCat.of B' ≅ Q.snd}
    (w' : TopCat.ofHom (restrictPair (ContinuousMap.id Y) h') ≫ a'.hom = b'.hom ≫ Q.map)
    (g : P ⟶ Q) (hg : TopCat.ofHom (restrictPair f hA) ≫ a'.hom = a.hom ≫ TopPair.Hom.fst g)
    (k : ℕ) :
    relativeHomology.map ℤ f h h' hA hB k ≫
        HomologicalComplex.homologyMap (pairIso h' Q a' b' w').hom k =
      HomologicalComplex.homologyMap (pairIso h P a b w).hom k ≫
        TopPair.singularHomologyMap ℤ g k := by
  have e : relativeChainMap ℤ f h h' hA hB ≫ (pairIso h' Q a' b' w').hom =
      (pairIso h P a b w).hom ≫ cokernel.map _ _ ((TopCat.singularChainComplex ℤ).map g.hom.left)
        ((TopCat.singularChainComplex ℤ).map g.hom.right)
        (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]) := by
    apply relativeChainComplex_hom_ext
    rw [toRelativeChainComplex_relativeChainMap_assoc, toRelativeChainComplex_pairIso,
      ← Category.assoc _ (pairIso h P a b w).hom, toRelativeChainComplex_pairIso]
    have h1 := coefficientIso.hom.naturality (TopCat.ofHom (restrictPair f hA))
    simp only [Category.assoc]
    rw [cokernel.π_desc, ← Functor.map_comp_assoc]
    refine ((reassoc_of% h1) _).trans ?_
    rw [← Functor.map_comp_assoc, hg]
  exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · k) e).trans
      (HomologicalComplex.homologyMap_comp _ _ k))

/-- A subset without a point, as a subset of the subset. -/
def sdiffIso (W : Set X) (x : X) :
    TopCat.of (W \ {x} : Set X) ≅ TopCat.of {u : TopCat.of W | u.1 ≠ x} :=
  TopCat.isoOfHomeo
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Pairs

variable {n : ℕ} {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
  {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}

/-- The neighbourhoods in which a local degree is taken, in the form used by the proofs. -/
def toData (D : LocalDegreeData f x) : TopCat.LocalDegreeData (n := n + 1) (TopCat.ofHom f) x where
  U := D.source
  V := D.target
  isOpen_U := D.isOpen_source
  isOpen_V := D.isOpen_target
  mem_U := D.mem_source
  mapsTo := D.mapsTo
  eq_of_mem := D.eq_of_apply_eq

/-- **The neighbourhoods** in which a local degree is taken are the official ones. -/
theorem exists_dataEquiv :
    ∃ e : LocalDegreeData f x ≃ TopCat.LocalDegreeData (n := n + 1) (TopCat.ofHom f) x,
      ∀ D, e D = toData D ∧ (e D).U = D.source ∧ (e D).V = D.target :=
  ⟨{  toFun := toData
      invFun := fun E => ⟨E.U, E.V, E.isOpen_U, E.isOpen_V, E.mem_U, E.mapsTo, E.eq_of_mem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The relative homology of a neighbourhood. -/
def neighbourhoodIso (W : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    relativeChainComplex ℤ W (W \ {y}) Set.sdiff_subset ≅
      (TopPair.ofSubset (X := TopCat.of W) {u | u.1 ≠ y}).singularChainComplex ℤ :=
  pairIso _ _ (Iso.refl _) (sdiffIso W y) rfl

/-- The relative homology of the sphere and the complement of a point. -/
def sphereIso (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    relativeChainComplex ℤ Set.univ {y}ᶜ (Set.subset_univ _) ≅
      (TopCat.LocalDegreeData.spherePair (n := n + 1) y).singularChainComplex ℤ :=
  pairIso _ _ (TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (Homeomorph.Set.univ _))
    (Iso.refl _) rfl

/-- The chains of the sphere, taken as a subset of itself. -/
def univIso : singularChainComplexB ℤ
    (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ≅
      (TopCat.singularChainComplex ℤ).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
  coefficientIso.app _ ≪≫ (TopCat.singularChainComplex ℤ).mapIso (TopCat.isoOfHomeo
    (X := TopCat.of (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (Homeomorph.Set.univ _))

/-- An isomorphism of complexes is bijective on homology. -/
theorem bijective_homologyMap {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (i : K ≅ L) (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap i.hom k).hom :=
  ConcreteCategory.bijective_of_isIso (C := ModuleCat ℤ) (HomologicalComplex.homologyMap i.hom k)

/-- The identification of the homology of the sphere is compatible with the maps to the relative
homology. -/
theorem fromAbsolute_sphereIso (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (γ : (singularChainComplexB ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)) :
    (HomologicalComplex.homologyMap (sphereIso y).hom (n + 1)).hom
        ((relativeHomology.fromAbsolute ℤ Set.univ {y}ᶜ (Set.subset_univ _) (n + 1)).hom γ) =
      (TopCat.LocalDegreeData.toRel (n := n + 1) y).hom
        ((HomologicalComplex.homologyMap univIso.hom (n + 1)).hom γ) := by
  have e : toRelativeChainComplex ℤ Set.univ {y}ᶜ (Set.subset_univ _) ≫ (sphereIso y).hom =
      univIso.hom ≫ cokernel.π _ :=
    (toRelativeChainComplex_pairIso _ _ _ _ _).trans (Category.assoc _ _ _).symm
  have e' : relativeHomology.fromAbsolute ℤ Set.univ {y}ᶜ (Set.subset_univ _) (n + 1) ≫
      HomologicalComplex.homologyMap (sphereIso y).hom (n + 1) =
      HomologicalComplex.homologyMap univIso.hom (n + 1) ≫ TopCat.LocalDegreeData.toRel y :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · (n + 1)) e).trans
        (HomologicalComplex.homologyMap_comp _ _ _))
  exact congrArg (fun φ => φ.hom γ) e'

/-- **The local degree** taken in two neighbourhoods is the official one. -/
theorem hasLocalDegree_iff (D : LocalDegreeData f x) (d : ℤ) :
    (toData D).HasLocalDegree d ↔ D.HasLocalDegree d := by
  let a := TopCat.isoOfHomeo
    (X := TopCat.of (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (Homeomorph.Set.univ _)
  have s1 := relativeHomology_map_pairIso
    (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (Set.sdiff_subset : D.source \ {x} ⊆ D.source) (Set.subset_univ {x}ᶜ) (Set.mapsTo_univ _ _)
    (fun _ h => h.2) (a := Iso.refl _) (b := sdiffIso D.source x) rfl (a' := a) (b' := Iso.refl _)
    rfl (toData D).inclU rfl (n + 1)
  have s2 := relativeHomology_map_pairIso f (Set.sdiff_subset : D.source \ {x} ⊆ D.source)
    (Set.sdiff_subset : D.target \ {f x} ⊆ D.target) D.mapsTo D.mapsTo_sdiff
    (a := Iso.refl _) (b := sdiffIso D.source x) rfl (a' := Iso.refl _)
    (b' := sdiffIso D.target (f x)) rfl (toData D).restrict rfl (n + 1)
  have s3 := relativeHomology_map_pairIso
    (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (Set.sdiff_subset : D.target \ {f x} ⊆ D.target) (Set.subset_univ {f x}ᶜ)
    (Set.mapsTo_univ _ _) (fun _ h => h.2) (a := Iso.refl _) (b := sdiffIso D.target (f x)) rfl
    (a' := a) (b' := Iso.refl _) rfl (toData D).inclV rfl (n + 1)
  have hU := bijective_homologyMap (neighbourhoodIso D.source x) (n + 1)
  have hS := bijective_homologyMap (univIso (n := n)) (n + 1)
  have hf := bijective_homologyMap (sphereIso (f x)) (n + 1)
  have h1 : ∀ α, (HomologicalComplex.homologyMap (sphereIso (f x)).hom (n + 1)).hom
      ((relativeHomology.map ℤ (ContinuousMap.id _) _ (Set.subset_univ {f x}ᶜ)
        (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom
          ((relativeHomology.map ℤ f _ Set.sdiff_subset D.mapsTo D.mapsTo_sdiff (n + 1)).hom α)) =
      (TopPair.singularHomologyMap ℤ (toData D).inclV (n + 1)).hom
        ((TopPair.singularHomologyMap ℤ (toData D).restrict (n + 1)).hom
          ((HomologicalComplex.homologyMap (neighbourhoodIso D.source x).hom (n + 1)).hom α)) :=
    fun α => (congrArg (fun φ => φ.hom ((relativeHomology.map ℤ f _ Set.sdiff_subset D.mapsTo
      D.mapsTo_sdiff (n + 1)).hom α)) s3).trans
        (congrArg (TopPair.singularHomologyMap ℤ (toData D).inclV (n + 1)).hom
          (congrArg (fun φ => φ.hom α) s2))
  have h2 : ∀ γ, (HomologicalComplex.homologyMap (sphereIso (f x)).hom (n + 1)).hom (d •
      (relativeHomology.fromAbsolute ℤ Set.univ {f x}ᶜ (Set.subset_univ _) (n + 1)).hom γ) =
      (TopCat.LocalDegreeData.toRel (n := n + 1) (f x)).hom (d •
        (HomologicalComplex.homologyMap univIso.hom (n + 1)).hom γ) := fun γ =>
    (map_zsmul (HomologicalComplex.homologyMap (sphereIso (f x)).hom (n + 1)).hom d _).trans
      ((congrArg (d • ·) (fromAbsolute_sphereIso (f x) γ)).trans
        (map_zsmul (TopCat.LocalDegreeData.toRel (n := n + 1) (f x)).hom d _).symm)
  refine ⟨fun h α γ hαγ => hf.1 ?_, fun h p q hpq => ?_⟩
  · exact (h1 α).trans ((h _ _ ((congrArg (fun φ => φ.hom α) s1).symm.trans ((congrArg _ hαγ).trans
      (fromAbsolute_sphereIso x γ)))).trans (h2 γ).symm)
  · obtain ⟨α, rfl⟩ := hU.2 p
    obtain ⟨γ, rfl⟩ := hS.2 q
    exact (h1 α).symm.trans ((congrArg _ (h α γ
      ((bijective_homologyMap (sphereIso x) (n + 1)).1 ((congrArg (fun φ => φ.hom α) s1).trans
        (hpq.trans (fromAbsolute_sphereIso x γ).symm))))).trans (h2 γ))

/-- A map has one local degree only. -/
private theorem eq_of_hasLocalDegree {D : LocalDegreeData f x} {d d' : ℤ} (h : D.HasLocalDegree d)
    (h' : D.HasLocalDegree d') : d = d' := by
  obtain ⟨e⟩ := SpherePoint.nonempty_homology_univ_addEquiv (n := n)
  obtain ⟨α, hα⟩ := (SpherePoint.bijective_map_of_isOpen x D.isOpen_source D.mem_source
    (fun _ h => h.2) (n + 1)).2 ((relativeHomology.fromAbsolute ℤ Set.univ {x}ᶜ (Set.subset_univ _)
      (n + 1)).hom (e.symm 1))
  have h1 : d • e.symm 1 = d' • e.symm 1 := by
    apply (SpherePoint.bijective_fromAbsolute (f x)).1
    rw [map_zsmul, map_zsmul]
    exact (h α _ hα).symm.trans (h' α _ hα)
  have h2 := congrArg e h1
  rw [map_zsmul, map_zsmul, e.apply_symm_apply] at h2
  simpa using h2

/-- The local degree is the official one. -/
theorem localDegree_eq (D : LocalDegreeData f x) : (toData D).localDegree = D.localDegree := by
  have h0 : D.HasLocalDegree D.localDegree := D.exists_hasLocalDegree.choose_spec
  have h : ∃ d, (toData D).HasLocalDegree d := ⟨_, (hasLocalDegree_iff D _).2 h0⟩
  have h1 : ∃! d, (toData D).HasLocalDegree d := existsUnique_of_exists_of_unique h fun _ _ h h' =>
    eq_of_hasLocalDegree ((hasLocalDegree_iff D _).1 h) ((hasLocalDegree_iff D _).1 h')
  rw [TopCat.LocalDegreeData.localDegree, dif_pos h1]
  exact eq_of_hasLocalDegree ((hasLocalDegree_iff D _).1 h1.exists.choose_spec) h0

end Published3.Links.LocalDegree
