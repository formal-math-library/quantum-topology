import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationPages

/-!
# Filtrations and their steps

The steps of a filtration of an object of a triangulated category form a functor. They determine the
complex of the graded pieces. A triangulated functor takes this complex to the complex of the graded
pieces of the image.

## Main definitions and results

* `WebsterWilliamson.SpectralObject.steps`: the steps of a filtration.
* `WebsterWilliamson.SpectralObject.nonempty_gradedComplex_iso`,
  `WebsterWilliamson.SpectralObject.nonempty_map_gradedComplex_iso`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

section

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- A shift can be undone in one or in two steps. -/
theorem map_shiftFunctorAdd'_comp_shiftFunctorCompIsoId {p q : ℤ} (h : 1 + p = q) (X : C) :
    (shiftFunctor C p).map ((shiftFunctorAdd' C (-q) 1 (-p) (by lia)).hom.app X) ≫
      (shiftFunctorAdd' C 1 p q h).inv.app (X⟦-q⟧) ≫
        (shiftFunctorCompIsoId C (-q) q (by lia)).hom.app X =
          (shiftFunctorCompIsoId C (-p) p (by lia)).hom.app X := by
  have := shiftFunctorAdd'_assoc_hom_app (-q) 1 p (-p) q 0 (by lia) (by lia) (by lia) X
  rw [← cancel_epi ((shiftFunctorAdd' C (-p) p 0 (by lia)).hom.app X), reassoc_of% this]
  simp [shiftFunctorCompIsoId]

theorem map_comp_commShiftIso {D : Type*} [Category* D] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ]
    {X Y : C} (f : X ⟶ Y⟦(1 : ℤ)⟧) (a b : ℤ) (h : 1 + a = b) :
    G.map (f⟦a⟧' ≫ (shiftFunctorAdd' C 1 a b h).inv.app Y) ≫ (G.commShiftIso b).hom.app Y =
      (G.commShiftIso a).hom.app X ≫ (G.map f ≫ (G.commShiftIso (1 : ℤ)).hom.app Y)⟦a⟧' ≫
        (shiftFunctorAdd' D 1 a b h).inv.app (G.obj Y) := by
  rw [G.commShiftIso_add' h]
  simp [← G.map_comp_assoc]

end

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {ι : Type*} [Preorder ι]
  (W : SpectralObject C ι)

theorem gradedComplex_d {a : ℤ → ι} (ha : Antitone a) (p : ℤ) :
    (gradedComplex W ha).d p (p + 1) =
      (gradedδ W ha p)⟦p⟧' ≫ (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app _ :=
  CochainComplex.of_d _ (fun p ↦ (gradedδ W ha p)⟦p⟧' ≫
    (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app _) p

/-- A triangulated functor takes the complex of the graded pieces of a filtration to that of the
image of the filtration. -/
theorem nonempty_map_gradedComplex_iso {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : C ⥤ D)
    [G.CommShift ℤ] [G.IsTriangulated] {a : ℤ → ι} (ha : Antitone a) :
    Nonempty (gradedComplex (W.mapTriangulatedFunctor G) ha ≅
      (G.mapHomologicalComplex _).obj (gradedComplex W ha)) := by
  refine ⟨(HomologicalComplex.Hom.isoOfComponents (fun p ↦ (G.commShiftIso p).app (W.quotient _))
    ?_).symm⟩
  rintro p _ rfl
  have := map_comp_commShiftIso G (gradedδ W ha p) p (p + 1) (by lia)
  exact (congrArg (_ ≫ ·) (gradedComplex_d (W.mapTriangulatedFunctor G) ha p)).trans
    (this.symm.trans (congrArg (G.map · ≫ _) (gradedComplex_d W ha p).symm))

section

variable (W : SpectralObject C EInt)

theorem nonempty_gradedComplex_X_iso (p : ℤ) :
    Nonempty ((gradedComplex W antitone_coe_neg).X p ≅ (W.graded (-p))⟦p⟧) := by
  have h : -(p + 1) = -p - 1 := by lia
  have key {i j : ℤ} (hij : i = j) (h₁ : (i : EInt) ≤ (-p : ℤ)) (h₂ : (j : EInt) ≤ (-p : ℤ)) :
      W.quotient h₁ = W.quotient h₂ := by
    subst hij
    rfl
  exact ⟨(shiftFunctor C p).mapIso (eqToIso (key h _ _))⟩

variable {W}

/-- The graded pieces are the shifted terms of their complex. -/
theorem nonempty_graded_iso_shift {M : CochainComplex C ℤ}
    (e : gradedComplex W antitone_coe_neg ≅ M) (i : ℤ) :
    Nonempty (W.graded i ≅ (M.X (-i))⟦i⟧) := by
  obtain ⟨e'⟩ := nonempty_gradedComplex_X_iso W (-i)
  rw [neg_neg] at e'
  exact ⟨(shiftFunctorCompIsoId C (-i) i (by lia)).symm.app _ ≪≫ (shiftFunctor C i).mapIso
    (e'.symm ≪≫ (HomologicalComplex.eval _ _ (-i)).mapIso e)⟩

end

variable [OrderBot ι]

/-- The steps of a filtration. -/
def steps : ι ⥤ C where
  obj i := W.quotient (bot_le : ⊥ ≤ i)
  map f := W.ω₁.map (homMk₁ (𝟙 _) f)
  map_id i := (congrArg W.ω₁.map (hom_ext₁ rfl rfl)).trans (W.ω₁.map_id _)
  map_comp f g := (congrArg W.ω₁.map (hom_ext₁ rfl rfl)).trans (W.ω₁.map_comp _ _)

/-- The complex of the graded pieces of a filtration is determined by the steps: it is a complex
`M` if the steps are those of a tower whose cones are the shifted terms of `M`, with the boundary
maps as differentials, in a range of positions outside of which all terms vanish. -/
theorem nonempty_gradedComplex_iso {a : ℤ → ι} (ha : Antitone a) {M : CochainComplex C ℤ}
    {T : ℤ → C} {i : ∀ p, T (p + 1) ⟶ T p} {g : ∀ p, T p ⟶ (M.X p)⟦-p⟧}
    {δ : ∀ p, (M.X p)⟦-p⟧ ⟶ (T (p + 1))⟦(1 : ℤ)⟧}
    (hT : ∀ p, Triangle.mk (i p) (g p) (δ p) ∈ distTriang C)
    (hd : ∀ p, δ p ≫ (shiftFunctor C 1).map (g (p + 1)) =
      (shiftFunctor C (-p)).map (M.d p (p + 1)) ≫
        (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (M.X (p + 1)))
    {I : ℤ → Prop} (e : ∀ p, I p → ((steps W).obj (a p) ≅ T p))
    (he : ∀ p (h : I p) (h' : I (p + 1)), (steps W).map (homOfLE (ha (Int.le.intro 1 rfl))) ≫
      (e p h).hom = (e (p + 1) h').hom ≫ i p)
    (hI : ∀ p, I p ∧ I (p + 1) ∨ IsZero ((gradedComplex W ha).X p) ∧ IsZero (M.X p)) :
    Nonempty (gradedComplex W ha ≅ M) := by
  let f (p : ℤ) : a (p + 1) ⟶ a p := homOfLE (ha (Int.le.intro 1 rfl))
  let G (p : ℤ) : C := W.quotient (f p).le
  let b (p : ℤ) : (steps W).obj (a p) ⟶ G p := W.ω₁.map (twoδ₁Toδ₀ (homOfLE bot_le) (f p) _ rfl)
  let c (p : ℤ) : G p ⟶ ((steps W).obj (a (p + 1)))⟦(1 : ℤ)⟧ := W.δ (homOfLE bot_le) (f p)
  have hW (p : ℤ) : Triangle.mk ((steps W).map (f p)) (b p) (c p) ∈ distTriang C :=
    W.triangle_distinguished (homOfLE bot_le) (f p)
  have hc (p : ℤ) : gradedδ W ha p = c p ≫ (b (p + 1))⟦(1 : ℤ)⟧' := by
    have := δ_naturality W (homOfLE (bot_le : ⊥ ≤ a (p + 1))) (f p) (f (p + 1)) (f p)
      (twoδ₁Toδ₀ (homOfLE bot_le) (f (p + 1)) _ rfl) (𝟙 _)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at this
  have h₀ (p : ℤ) (h : IsZero ((gradedComplex W ha).X p)) : IsZero (G p) :=
    ((shiftFunctor C (-p)).map_isZero h).of_iso
      ((shiftFunctorCompIsoId C p (-p) (by lia)).symm.app _)
  have key (p : ℤ) : ∃ v : G p ≅ (M.X p)⟦-p⟧, ∀ (h : I p) (h' : I (p + 1)),
      b p ≫ v.hom = (e p h).hom ≫ g p ∧ c p ≫ (e (p + 1) h').hom⟦(1 : ℤ)⟧' = v.hom ≫ δ p := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := hI p
    · let u := isoTriangleOfIso₁₂ _ _ (hW p) (hT p) (e (p + 1) h') (e p h) (he p h h')
      exact ⟨Triangle.π₃.mapIso u, fun _ _ ↦ ⟨u.hom.comm₂, u.hom.comm₃⟩⟩
    · have h' := (shiftFunctor C (-p)).map_isZero h'
      exact ⟨(h₀ p h).iso h', fun _ _ ↦ ⟨h'.eq_of_tgt _ _, (h₀ p h).eq_of_src _ _⟩⟩
  choose v hv using key
  have hv' (p : ℤ) : gradedδ W ha p ≫ (v (p + 1)).hom⟦(1 : ℤ)⟧' = (v p).hom ≫
      (shiftFunctor C (-p)).map (M.d p (p + 1)) ≫
        (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (M.X (p + 1)) := by
    obtain ⟨h, h'⟩ | ⟨h, -⟩ := hI p
    · obtain ⟨-, h''⟩ | ⟨-, h''⟩ := hI (p + 1)
      · rw [hc, Category.assoc, ← Functor.map_comp, (hv (p + 1) h' h'').1, Functor.map_comp,
          reassoc_of% (hv p h h').2, hd]
      · exact ((shiftFunctor C (1 : ℤ)).map_isZero
          ((shiftFunctor C (-(p + 1))).map_isZero h'')).eq_of_tgt _ _
    · exact (h₀ p h).eq_of_src _ _
  let κ (p : ℤ) := shiftFunctorCompIsoId C (-p) p (by lia)
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ (shiftFunctor C p).mapIso (v p) ≪≫ (κ p).app (M.X p)) ?_⟩
  rintro p _ rfl
  have h₁ := (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.naturality (v (p + 1)).hom
  have h₂ := (κ p).hom.naturality (M.d p (p + 1))
  have h₃ := congrArg (shiftFunctor C p).map (hv' p)
  dsimp only [Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₃
  have h : ((v p).hom⟦p⟧' ≫ (κ p).hom.app (M.X p)) ≫ M.d p (p + 1) = ((gradedδ W ha p)⟦p⟧' ≫
      (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app (G (p + 1))) ≫
        (v (p + 1)).hom⟦p + 1⟧' ≫ (κ (p + 1)).hom.app (M.X (p + 1)) := by
    rw [Category.assoc, Category.assoc, ← h₂, ← reassoc_of% h₁, reassoc_of% h₃,
      map_shiftFunctorAdd'_comp_shiftFunctorCompIsoId]
  exact h.trans (congrArg (· ≫ _) (gradedComplex_d W ha p).symm)

end WebsterWilliamson.SpectralObject
