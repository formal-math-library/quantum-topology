import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.SSet.CoconeApexFixed
import Canon.Lemmas.SSet.CoconeSpaceMap

/-!
# The cocone space is the alternative slice

For a diagram `p : K ⟶ X` of simplicial sets, a map `f : Z ⟶ coconeSpace p` has an apex map
`Z ⟶ X` and legs, a map `(K ⊗ Z) ⊗ Δ[1] ⟶ X` from `p` on `K` to the apex map on `Z`
(`SSet.coconeSpaceCylinder`).  The two determine `f`, and every such pair comes from a map to the
cocone space.  Taken for the simplices `Z = Δ[n]`, this is an isomorphism from the cocone space to
the alternative slice `InfinityCat.altSlice p`, whose simplices are these pairs.

## Main results

* `SSet.coconeSpaceCylinder`: the legs of a family of cocones, with its two ends.
* `SSet.coconeSpace_hom_ext_cylinder`, `SSet.exists_coconeSpaceCylinder_eq`: a map to the cocone
  space is the same as an apex map with legs.
* `SSet.coconeSpaceToAltSlice`: the isomorphism `coconeSpace p ⟶ InfinityCat.altSlice p`.
* `SSet.coconeSpaceToAltSlice_app_zero`: on vertices, a cocone goes to the vertex of the slice
  given by its legs `SSet.coconeCylinder` and its apex.
* `SSet.exists_coconeCylinder_eq`: every map `K ⊗ Δ[1] ⟶ X` from `p` to a constant map is the
  legs of a cocone.
* `SSet.coconeSpace_vertex_ext`: a cocone is determined by its legs and its apex.
* `SSet.mapsToColimit_iff`: a map carries a cocone to a colimit cocone exactly when the image
  cocone is a colimit cocone.
-/

universe u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

variable {K X Y Z : SSet.{u}} {p : K ⟶ X}

section Cylinder

/-- The legs of a family of cocones `f : Z ⟶ coconeSpace p`, as a map `(K ⊗ Z) ⊗ Δ[1] ⟶ X`: over
the vertex `0` of `Δ[1]` it is `p` on `K`, over the vertex `1` the apex map on `Z`. -/
noncomputable def coconeSpaceCylinder (f : Z ⟶ coconeSpace p) : (K ⊗ Z) ⊗ Δ[1] ⟶ X :=
  lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫ uncurry (uncurry (f ≫ pullback.fst _ _))

/-- Exchanging the two factors twice is the identity. -/
theorem lift_snd_fst_comp_lift_snd_fst_eq_id (A B : SSet.{u}) :
    lift (snd A B) (fst A B) ≫ lift (snd B A) (fst B A) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, lift_snd, Category.id_comp]
  · rw [Category.assoc, lift_snd, lift_fst, Category.id_comp]

/-- The end of the cylinder over a vertex `i` of `Δ[1]`, in the two orders of the factors. -/
theorem whiskerRight_const_comp_lift_snd_fst (A : SSet.{u}) (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ A ≫
        lift (snd Δ[1] A) (fst Δ[1] A) =
      snd Δ[0] A ≫ lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm i)) := by
  ext n x <;> rfl

/-- The cylinder of a map to the cocone space starts at the diagram `p`, on the first factor. -/
theorem ι₀_coconeSpaceCylinder (f : Z ⟶ coconeSpace p) :
    ι₀ ≫ coconeSpaceCylinder f = fst K Z ≫ p := by
  have e : (ι₀ : K ⊗ Z ⟶ (K ⊗ Z) ⊗ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coconeSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_fst_ends p f).1, lift_snd_assoc, Category.id_comp]

/-- The cylinder of a map to the cocone space ends at the apex map, on the second factor. -/
theorem ι₁_coconeSpaceCylinder (f : Z ⟶ coconeSpace p) :
    ι₁ ≫ coconeSpaceCylinder f = snd K Z ≫ f ≫ pullback.snd _ _ := by
  have e : (ι₁ : K ⊗ Z ⟶ (K ⊗ Z) ⊗ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coconeSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_fst_ends p f).2, lift_snd_assoc, Category.id_comp]

/-- The legs of a restricted family of cocones. -/
theorem coconeSpaceCylinder_comp {Z' : SSet.{u}} (j : Z' ⟶ Z) (f : Z ⟶ coconeSpace p) :
    coconeSpaceCylinder (j ≫ f) = ((K ◁ j) ▷ Δ[1]) ≫ coconeSpaceCylinder f := by
  have e : lift (snd (K ⊗ Z') Δ[1]) (fst (K ⊗ Z') Δ[1]) ≫ Δ[1] ◁ (K ◁ j) =
      ((K ◁ j) ▷ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) := by
    ext n x <;> rfl
  have e' : uncurry (uncurry ((j ≫ f) ≫ pullback.fst _ _)) =
      Δ[1] ◁ (K ◁ j) ≫ uncurry (uncurry (f ≫ pullback.fst _ _)) :=
    (congrArg (fun t => uncurry (uncurry t)) (Category.assoc j f _)).trans
      ((congrArg uncurry (uncurry_natural_left _ _)).trans (uncurry_natural_left _ _))
  exact (congrArg (lift (snd (K ⊗ Z') Δ[1]) (fst (K ⊗ Z') Δ[1]) ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- A map `Δ[1] ⊗ A ⟶ X` is determined by its composite with the exchange of the factors. -/
theorem eq_of_lift_snd_fst_comp_eq {A B W : SSet.{u}} {g g' : B ⊗ A ⟶ W}
    (h : lift (snd A B) (fst A B) ≫ g = lift (snd A B) (fst A B) ≫ g') : g = g' := by
  have h1 := congrArg (lift (snd B A) (fst B A) ≫ ·) h
  exact (Category.id_comp g).symm.trans
    ((congrArg (· ≫ g) (lift_snd_fst_comp_lift_snd_fst_eq_id B A)).symm.trans
      ((Category.assoc _ _ _).trans (h1.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g') (lift_snd_fst_comp_lift_snd_fst_eq_id B A)).trans
          (Category.id_comp g'))))))

/-- A map to the cocone space is determined by its legs and its apex map. -/
theorem coconeSpace_hom_ext_cylinder {f f' : Z ⟶ coconeSpace p}
    (hc : coconeSpaceCylinder f = coconeSpaceCylinder f')
    (ha : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' :=
  pullback.hom_ext (uncurry_injective (uncurry_injective (eq_of_lift_snd_fst_comp_eq hc))) ha

/-- Every pair of an apex map `v : Z ⟶ X` and a map `(K ⊗ Z) ⊗ Δ[1] ⟶ X` from `p` on `K` to
`v` on `Z` is the pair of a map to the cocone space. -/
theorem exists_coconeSpaceCylinder_eq (G : (K ⊗ Z) ⊗ Δ[1] ⟶ X) (v : Z ⟶ X)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    ∃ f : Z ⟶ coconeSpace p, coconeSpaceCylinder f = G ∧ f ≫ pullback.snd _ _ = v := by
  have c := (coconeSpace_condition_iff p (lift (snd Δ[1] (K ⊗ Z)) (fst Δ[1] (K ⊗ Z)) ≫ G) v).2
    ⟨by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) h₀,
    by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) h₁⟩
  refine ⟨pullback.lift _ v c, ?_, pullback.lift_snd _ _ _⟩
  have e : uncurry (uncurry (pullback.lift _ v c ≫ pullback.fst _ _)) =
      lift (snd Δ[1] (K ⊗ Z)) (fst Δ[1] (K ⊗ Z)) ≫ G :=
    (congrArg (fun t => uncurry (uncurry t)) (pullback.lift_fst _ _ _)).trans
      ((congrArg uncurry (uncurry_curry _)).trans (uncurry_curry _))
  exact (congrArg (lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp G)))

end Cylinder

section AltSlice

open InfinityCat

/-- The map from the cocone space to the alternative slice: a simplex goes to the pair of its
legs and its apex map. -/
noncomputable def coconeSpaceToAltSlice (p : K ⟶ X) : coconeSpace p ⟶ altSlice p where
  app n := ↾fun s => ⟨⟨coconeSpaceCylinder (yonedaEquiv.symm s),
      yonedaEquiv.symm s ≫ pullback.snd _ _⟩,
    ι₀_coconeSpaceCylinder _, ι₁_coconeSpaceCylinder _⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => altSlice.obj_ext ?_ ?_
    · change coconeSpaceCylinder (yonedaEquiv.symm ((coconeSpace p).map φ s)) =
        ((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ coconeSpaceCylinder (yonedaEquiv.symm s)
      rw [← coconeSpaceCylinder_comp]
      exact congrArg coconeSpaceCylinder (yonedaEquiv_symm_naturality_left φ.unop s).symm
    · change yonedaEquiv.symm ((coconeSpace p).map φ s) ≫ pullback.snd _ _ =
        stdSimplex.map φ.unop ≫ yonedaEquiv.symm s ≫ pullback.snd _ _
      rw [← Category.assoc]
      exact congrArg (· ≫ pullback.snd _ _) (yonedaEquiv_symm_naturality_left φ.unop s).symm

/-- The first component of the image of a simplex in the alternative slice: its cylinder. -/
theorem coconeSpaceToAltSlice_app_fst {n : SimplexCategoryᵒᵖ} (s : (coconeSpace p).obj n) :
    ((coconeSpaceToAltSlice p).app n s).1.1 = coconeSpaceCylinder (yonedaEquiv.symm s) :=
  rfl

/-- The second component of the image of a simplex in the alternative slice: its apex. -/
theorem coconeSpaceToAltSlice_app_snd {n : SimplexCategoryᵒᵖ} (s : (coconeSpace p).obj n) :
    ((coconeSpaceToAltSlice p).app n s).1.2 = yonedaEquiv.symm s ≫ pullback.snd _ _ :=
  rfl

instance isIso_coconeSpaceToAltSlice (p : K ⟶ X) : IsIso (coconeSpaceToAltSlice p) := by
  have : ∀ n, IsIso ((coconeSpaceToAltSlice p).app n) := fun n => by
    rw [isIso_iff_bijective]
    constructor
    · intro s s' h
      apply yonedaEquiv.symm.injective
      exact coconeSpace_hom_ext_cylinder (congrArg (fun t => t.1.1) h)
        (congrArg (fun t => t.1.2) h)
    · rintro ⟨⟨G, v⟩, h₀, h₁⟩
      obtain ⟨f, hf, hv⟩ := exists_coconeSpaceCylinder_eq G v h₀ h₁
      refine ⟨yonedaEquiv f, altSlice.obj_ext ?_ ?_⟩
      · rw [coconeSpaceToAltSlice_app_fst, Equiv.symm_apply_apply]
        exact hf
      · rw [coconeSpaceToAltSlice_app_snd, Equiv.symm_apply_apply]
        exact hv
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism from the cocone space to the alternative slice lies over `X`. -/
theorem coconeSpaceToAltSlice_comp_proj (p : K ⟶ X) :
    coconeSpaceToAltSlice p ≫ altSlice.proj p = pullback.snd _ _ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  change yonedaEquiv (yonedaEquiv.symm s ≫ pullback.snd _ _) = _
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The apex map of a cocone is constant at its apex. -/
theorem yonedaEquiv_symm_comp_snd (c : (coconeSpace p) _⦋0⦌) :
    yonedaEquiv.symm c ≫ pullback.snd _ _ = (const (coconeApex c) : (Δ[0] : SSet.{u}) ⟶ X) := by
  rw [yonedaEquiv_symm_zero, const_comp]
  rfl

/-- The legs of a single cocone, in the two forms. -/
theorem coconeSpaceCylinder_yonedaEquiv_symm (c : (coconeSpace p) _⦋0⦌) :
    coconeSpaceCylinder (yonedaEquiv.symm c) = (fst K Δ[0] ▷ Δ[1]) ≫ coconeCylinder c := by
  have e : (fst K Δ[0] ▷ Δ[1]) ≫ lift (snd K Δ[1]) (lift (fst K Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) =
      lift (snd (K ⊗ Δ[0]) Δ[1]) (fst (K ⊗ Δ[0]) Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · simp
    · simp
  rw [coconeSpaceCylinder, coconeCylinder, ← Category.assoc, e]

/-- On vertices, the isomorphism to the alternative slice sends a cocone to the vertex of the
slice given by its legs and its apex. -/
theorem coconeSpaceToAltSlice_app_zero (c : (coconeSpace p) _⦋0⦌) :
    (coconeSpaceToAltSlice p).app _ c =
      altSlice.coconeVertexOf (coconeCylinder c) (coconeApex c) (ι₀_coconeCylinder c)
        (ι₁_coconeCylinder c) :=
  altSlice.obj_ext (coconeSpaceCylinder_yonedaEquiv_symm c) (yonedaEquiv_symm_comp_snd c)

/-- Every map `h : K ⊗ Δ[1] ⟶ X` that restricts to `p` over the vertex `0` of `Δ[1]` and is
constant at a vertex `x` over the vertex `1` is the legs of a cocone under `p` with apex `x`. -/
theorem exists_coconeCylinder_eq (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hp : ι₀ ≫ h = p)
    (hx : ι₁ ≫ h = const x) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeCylinder c = h ∧ coconeApex c = x := by
  obtain ⟨f, hf, hv⟩ := exists_coconeSpaceCylinder_eq (p := p) ((fst K Δ[0] ▷ Δ[1]) ≫ h)
    (const x) (by rw [ι₀_comp_assoc, hp]) (by rw [ι₁_comp_assoc, hx]; rfl)
  refine ⟨yonedaEquiv f, ?_, ?_⟩
  · have h1 := coconeSpaceCylinder_yonedaEquiv_symm (yonedaEquiv f)
    rw [Equiv.symm_apply_apply, hf] at h1
    have h2 := congrArg ((lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ Δ[1]) ≫ ·) h1
    simp only [← Category.assoc, ← comp_whiskerRight, lift_fst, id_whiskerRight,
      Category.id_comp] at h2
    exact h2.symm
  · have h1 := yonedaEquiv_symm_comp_snd (yonedaEquiv f)
    rw [Equiv.symm_apply_apply, hv] at h1
    have h2 := congrArg yonedaEquiv h1
    rw [yonedaEquiv_const, yonedaEquiv_const] at h2
    exact h2.symm

end AltSlice

section Map

/-- A cocone is determined by its legs and its apex. -/
theorem coconeSpace_vertex_ext {c c' : (coconeSpace p) _⦋0⦌} (hl : coconeLegs c = coconeLegs c')
    (ha : coconeApex c = coconeApex c') : c = c' := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ hl
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ ha

/-- The legs of the image of a cocone under a map `F` are its legs followed by `F`. -/
theorem coconeCylinder_coconeSpaceMap (F : X ⟶ Y) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
    coconeCylinder ((coconeSpaceMap F p).app _ c) = coconeCylinder c ≫ F := by
  have e : yonedaEquiv.symm ((coconeSpaceMap F p).app _ c) ≫ pullback.fst _ _ =
      (yonedaEquiv.symm c ≫ pullback.fst _ _) ≫ (ihom K).map ((ihom Δ[1]).map F) :=
    (congrArg (· ≫ pullback.fst _ _) (yonedaEquiv_symm_comp c (coconeSpaceMap F p)).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (yonedaEquiv.symm c ≫ ·) (pullback.lift_fst _ _ _)).trans
          (Category.assoc _ _ _).symm))
  have e' : uncurry (uncurry (yonedaEquiv.symm ((coconeSpaceMap F p).app _ c) ≫
      pullback.fst _ _)) = uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) ≫ F :=
    (congrArg (fun t => uncurry (uncurry t)) e).trans
      ((congrArg uncurry (uncurry_natural_right _ _)).trans (uncurry_natural_right _ _))
  exact (congrArg (lift (snd K Δ[1]) (lift (fst K Δ[1])
    (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) ≫ ·) e').trans
      (Category.assoc _ _ _).symm

/-- A map `F` carries a cocone to a colimit cocone exactly when the image cocone, with the legs
followed by `F` and the image of the apex, is a colimit cocone. -/
theorem mapsToColimit_iff (F : X ⟶ Y) (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit F c ↔ IsColimitCocone ((coconeSpaceMap F p).app _ c) := by
  constructor
  · rintro ⟨c', ha, hl, hc'⟩
    rwa [← coconeSpace_vertex_ext (hl.trans (coconeLegs_coconeSpaceMap F p c).symm)
      (ha.trans (coconeApex_coconeSpaceMap F p c).symm)]
  · exact fun h => ⟨_, coconeApex_coconeSpaceMap F p c, coconeLegs_coconeSpaceMap F p c, h⟩

end Map

end SSet
