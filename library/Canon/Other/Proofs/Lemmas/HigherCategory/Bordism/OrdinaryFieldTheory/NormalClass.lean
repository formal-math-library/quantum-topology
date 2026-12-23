import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass

/-!
# Classes of elements between chosen thickenings

Every closed manifold has a chosen thickening. An element of the bordisms in one direction whose
ends are thickenings has a class between the chosen thickenings, its own class conjugated by the
canonical isomorphisms of thickenings. It is unchanged along paths of elements whose ends run
through thickened families, it is an identity at degenerate elements and composes along triangles.

## Main definitions

* `Canon.Bordism.centredGrid`: intervals of one radius around given times.
* `Canon.Bordism.chosenThickening`, `Canon.Bordism.chosenEmbedding`.
* `Canon.Bordism.normalClass`: the class between chosen thickenings.

## Main results

* `Canon.Bordism.normalClass_eq_of_path`, `Canon.Bordism.normalClass_comp`.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

open scoped _root_.Manifold ContDiff
open SimplicialSpace (HomotopyCategory)
open SimplicialSpace.HomotopyCategory (imageEdge)

variable {d : ℕ}

/-- The simplicial space of bordisms in one direction. -/
abbrev segalSpaceOne (d : ℕ) : SimplicialSpace :=
  (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)

/-- The identity of the bordisms in one direction, at the level `⟨1⟩`. -/
abbrev segalSpaceOneId (d : ℕ) : segalSpaceOne d ⟶ segalSpaceOne d :=
  (GammaSpace.segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)

/-! ### Grids around given times -/

/-- An index in one direction is the given length. -/
theorem stepIndex_apply (a : SimplexCategory) (i : Fin 1) : stepIndex a i = a.len := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The intervals of radius `r` around increasing times. -/
def centredGrid (a : SimplexCategory) (c : Fin (a.len + 1) → ℝ) (hc : Monotone c) {r : ℝ}
    (hr : 0 < r) (l : ℕ) : IntervalGrid (stepIndex a) l := fun i ↦
  { lo := fun j _ ↦ c (Fin.cast (congrArg (· + 1) (stepIndex_apply a i)) j) - r
    hi := fun j _ ↦ c (Fin.cast (congrArg (· + 1) (stepIndex_apply a i)) j) + r
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun _ _ ↦ by linarith
    monotone_lo := fun _ _ _ h ↦ sub_le_sub_right (hc h) r
    monotone_hi := fun _ _ _ h ↦ add_le_add (hc h) le_rfl }

/-- Reindexing the intervals around given times selects the times. -/
theorem centredGrid_reindex {a b : SimplexCategory} {l l' : SimplexCategory}
    (c : Fin (b.len + 1) → ℝ) (hc : Monotone c) {r : ℝ} (hr : 0 < r) (θ : a ⟶ b) (f : l' ⟶ l) :
    (centredGrid b c hc hr l.len).reindex (stepMap θ) f =
      centredGrid a (c ∘ θ.toOrderHom) (hc.comp θ.toOrderHom.monotone) hr l'.len :=
  funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-! ### The chosen thickening -/

/-- The chosen thickening of a closed manifold. -/
def chosenThickening (M : ClosedManifold d) : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌ :=
  (exists_thickening M).choose

/-- The embedding of the chosen thickening. -/
def chosenEmbedding (M : ClosedManifold d) : M.carrier → ℕ → ℝ :=
  (exists_thickening M).choose_spec.choose

/-- The chosen thickening is the thickening by the chosen embedding. -/
theorem isThickening_chosenThickening (M : ClosedManifold d) :
    IsThickening (chosenThickening M) M (chosenEmbedding M) :=
  (exists_thickening M).choose_spec.choose_spec

/-! ### Normal classes -/

variable (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)
  {M N L : ClosedManifold d}

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

include hP in
/-- The bordisms in one direction form a Segal space. -/
theorem isSegalSpace_segalSpaceOne : (segalSpaceOne d).IsSegalSpace :=
  hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)

/-- The class of an element, between its two ends. -/
def elementHom (σ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌) :
    (⟨((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ⟩ :
      HomotopyCategory (segalSpaceOne d) (isSegalSpace_segalSpaceOne hP)) ⟶
      ⟨((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ⟩ :=
  imageEdge (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d) σ

/-- Equal thickenings by one embedding are canonically isomorphic by their equality. -/
theorem thickeningObjIso_eq_eqToIso {x y : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌} {e : M.carrier → ℕ → ℝ}
    (hx : IsThickening x M e) (hy : IsThickening y M e) (h : x = y) :
    thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) hx hy =
      eqToIso (congrArg HomotopyCategory.mk h) := by
  subst h
  exact thickeningObjIso_refl hx

/-- The class of an element with thickened ends, between the chosen thickenings. -/
def normalClass {σ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌} {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b) :
    (⟨chosenThickening M⟩ : HomotopyCategory (segalSpaceOne d) (isSegalSpace_segalSpaceOne hP)) ⟶
      ⟨chosenThickening N⟩ :=
  (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP)
      (isThickening_chosenThickening M) t₀).hom ≫
    elementHom hP σ ≫ (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) t₁
      (isThickening_chosenThickening N)).hom

/-- The class of an element is its normal class, conjugated back. -/
theorem normalClass_comp_thickeningObjIso {σ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌}
    {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b) :
    normalClass hP t₀ t₁ ≫
        (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP)
          (isThickening_chosenThickening N) t₁).hom =
      (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP)
          (isThickening_chosenThickening M) t₀).hom ≫
        elementHom hP σ := by
  simp only [normalClass, Category.assoc]
  rw [← Iso.trans_hom, thickeningObjIso_trans, thickeningObjIso_refl, Iso.refl_hom,
    Category.comp_id]

/-- Equal elements have equal normal classes. -/
theorem normalClass_congr {σ τ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌} (h : σ = τ) {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b)
    (s₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ) M a)
    (s₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ) N b) :
    normalClass hP t₀ t₁ = normalClass hP s₀ s₁ := by
  subst h; rfl

/-- Along the identity the image of the canonical isomorphism is that isomorphism. -/
theorem thickeningImageIso_segalSpaceOneId {x y : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌}
    {e e' : M.carrier → ℕ → ℝ} (hx : IsThickening x M e) (hy : IsThickening y M e') :
    (thickeningImageIso (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d)
        hx hy).hom =
      (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) hx hy).hom := by
  obtain ⟨γ, hγ⟩ := exists_isThickeningPath hx hy
  refine (pathHom_map_eq_thickeningImageIso_hom _ (segalSpaceOneId d) hx hy hγ).symm.trans
    (Eq.trans ?_ (pathHom_eq_thickeningObjIso_hom
      (hX := isSegalSpace_segalSpaceOne hP) hx hy hγ))
  exact congrArg SimplicialSpace.HomotopyCategory.pathHom (SSet.Edge.ext rfl)

/-- Classes which commute with the canonical isomorphisms of their ends have one normal class. -/
theorem normalClass_eq_of_comm {σ τ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌}
    {a a' : M.carrier → ℕ → ℝ} {b b' : N.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b)
    (s₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ) M a')
    (s₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ) N b')
    (h : imageEdge (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d) σ ≫
        (thickeningImageIso (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d)
          t₁ s₁).hom =
      (thickeningImageIso (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d)
          t₀ s₀).hom ≫
        imageEdge (isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d) τ) :
    normalClass hP t₀ t₁ = normalClass hP s₀ s₁ := by
  have e₀ := thickeningImageIso_segalSpaceOneId hP t₀ s₀
  have e₁ := thickeningImageIso_segalSpaceOneId hP t₁ s₁
  rw [e₀, e₁] at h
  have key : elementHom hP σ ≫
      (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) t₁ s₁).hom =
      (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) t₀ s₀).hom ≫
        elementHom hP τ := h
  rw [normalClass, normalClass,
    ← thickeningObjIso_trans (hX := isSegalSpace_segalSpaceOne hP)
      (isThickening_chosenThickening M) t₀ s₀,
    ← thickeningObjIso_trans (hX := isSegalSpace_segalSpaceOne hP)
      t₁ s₁ (isThickening_chosenThickening N), Iso.trans_hom,
    Iso.trans_hom, Category.assoc, reassoc_of% key]

/-- The normal class is unchanged along a path of elements whose ends are thickened families. -/
theorem normalClass_eq_of_path {σ τ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌} (r : SSet.Edge σ τ)
    {a a' : M.carrier → ℕ → ℝ} {b b' : N.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b)
    (s₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ) M a')
    (s₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ) N b')
    (h₀ : IsThickeningPath a a' (r.map ((segalSpaceOne d).vertexMap ⦋1⦌ 0)))
    (h₁ : IsThickeningPath b b' (r.map ((segalSpaceOne d).vertexMap ⦋1⦌ 1))) :
    normalClass hP t₀ t₁ = normalClass hP s₀ s₁ :=
  normalClass_eq_of_comm hP t₀ t₁ s₀ s₁
    (imageEdge_comp_thickeningImageIso_of_edge _ _ r t₀ s₀ t₁ s₁ h₀ h₁)

/-- The normal class of a degenerate element is an identity. -/
theorem normalClass_degenerate {w : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌} {a : M.carrier → ℕ → ℝ}
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌)
      (((segalSpaceOne d).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w)) M a)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌)
      (((segalSpaceOne d).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w)) M a) :
    normalClass hP t₀ t₁ = 𝟙 _ := by
  obtain ⟨h, he⟩ : ∃ h, elementHom hP (((segalSpaceOne d).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w) = eqToHom h :=
    SimplicialSpace.HomotopyCategory.imageEdge_degenerate
      (hY := isSegalSpace_segalSpaceOne hP) (segalSpaceOneId d) w
  rw [normalClass, he]
  have hv : ((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌)
      (((segalSpaceOne d).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w) =
      ((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌)
      (((segalSpaceOne d).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w) :=
    congrArg HomotopyCategory.pt h
  rw [show eqToHom h = (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) t₀ t₁).hom from
    (congrArg Iso.hom (thickeningObjIso_eq_eqToIso hP t₀ t₁ hv)).symm, ← Iso.trans_hom,
    ← Iso.trans_hom, thickeningObjIso_trans, thickeningObjIso_trans, thickeningObjIso_refl]
  rfl

/-- Normal classes compose along triangles. -/
theorem normalClass_comp {σ₂ σ₀ σ₁ : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌} {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {c : L.carrier → ℕ → ℝ}
    (s₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ₂) M a)
    (s₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ₂) N b)
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ₀) N b)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ₀) L c)
    (u₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ₁) M a)
    (u₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ₁) L c)
    (h : ∃ e e' e'', elementHom hP σ₂ ≫ eqToHom e ≫ elementHom hP σ₀ =
      eqToHom e' ≫ elementHom hP σ₁ ≫ eqToHom e'') :
    normalClass hP s₀ s₁ ≫ normalClass hP t₀ t₁ = normalClass hP u₀ u₁ := by
  obtain ⟨e, e', e'', h⟩ := h
  have he : eqToHom e = (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) s₁ t₀).hom :=
    (congrArg Iso.hom
      (thickeningObjIso_eq_eqToIso hP s₁ t₀ (congrArg HomotopyCategory.pt e))).symm
  have he' : eqToHom e' = (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) s₀ u₀).hom :=
    (congrArg Iso.hom
      (thickeningObjIso_eq_eqToIso hP s₀ u₀ (congrArg HomotopyCategory.pt e'))).symm
  have he'' : eqToHom e'' = (thickeningObjIso (hX := isSegalSpace_segalSpaceOne hP) u₁ t₁).hom :=
    (congrArg Iso.hom
      (thickeningObjIso_eq_eqToIso hP u₁ t₁ (congrArg HomotopyCategory.pt e''))).symm
  rw [he, he', he''] at h
  simp only [normalClass, Category.assoc]
  rw [← Category.assoc (thickeningObjIso s₁ (isThickening_chosenThickening N)).hom,
    ← Iso.trans_hom, thickeningObjIso_trans, reassoc_of% h, ← Category.assoc,
    ← Iso.trans_hom, thickeningObjIso_trans, ← Iso.trans_hom (thickeningObjIso u₁ t₁),
    thickeningObjIso_trans]

end Canon.Bordism
