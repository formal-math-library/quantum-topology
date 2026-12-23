import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals for loose associativity constraints

In a monoidal category let `d` have the right dual `e`. If an evaluation `c ⊗ d ⟶ 𝟙` and a
coevaluation `𝟙 ⟶ d ⊗ c` satisfy the two zigzag identities for reassociations and unit comparisons
that are natural but need not be coherent, nor those of the monoidal category, then `c` is
isomorphic to `e`.

* `Published3.Links.TensDuals.LooseConstraints`: such reassociations and comparisons.
* `Published3.Links.TensDuals.LooseConstraints.IsDuality.nonempty_iso`: the statement.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.TensDuals

variable {H : Type*} [Category* H] [MonoidalCategory H] {ι : Type*}

/-- Reassociations and comparisons with the unit object for the objects of a family, natural in
them and subject to no coherence. -/
structure LooseConstraints (o : ι → H) where
  /-- The reassociation. -/
  assoc (i j l : ι) : o i ⊗ o j ⊗ o l ≅ (o i ⊗ o j) ⊗ o l
  /-- It is natural. -/
  assoc_natural {i i' j j' l l' : ι} (f : o i ⟶ o i') (g : o j ⟶ o j') (h : o l ⟶ o l') :
    (f ⊗ₘ g ⊗ₘ h) ≫ (assoc i' j' l').hom = (assoc i j l).hom ≫ ((f ⊗ₘ g) ⊗ₘ h)
  /-- The comparison on the right. -/
  right (i : ι) : o i ⊗ 𝟙_ H ≅ o i
  /-- It is natural. -/
  right_natural {i j : ι} (f : o i ⟶ o j) : f ▷ 𝟙_ H ≫ (right j).hom = (right i).hom ≫ f
  /-- The comparison on the left. -/
  left (i : ι) : 𝟙_ H ⊗ o i ≅ o i
  /-- It is natural. -/
  left_natural {i j : ι} (f : o i ⟶ o j) : 𝟙_ H ◁ f ≫ (left j).hom = (left i).hom ≫ f

namespace LooseConstraints

variable {o : ι → H} (K : LooseConstraints o)

theorem assoc_natural_first {i i' : ι} (f : o i ⟶ o i') (j l : ι) :
    f ▷ (o j ⊗ o l) ≫ (K.assoc i' j l).hom = (K.assoc i j l).hom ≫ f ▷ o j ▷ o l := by
  simpa using K.assoc_natural f (𝟙 (o j)) (𝟙 (o l))

theorem assoc_inv_natural_first {i i' : ι} (f : o i ⟶ o i') (j l : ι) :
    f ▷ o j ▷ o l ≫ (K.assoc i' j l).inv = (K.assoc i j l).inv ≫ f ▷ (o j ⊗ o l) := by
  rw [Iso.comp_inv_eq, Category.assoc, assoc_natural_first, Iso.inv_hom_id_assoc]

theorem assoc_inv_natural_second (i : ι) {j j' : ι} (g : o j ⟶ o j') (l : ι) :
    (o i ◁ g) ▷ o l ≫ (K.assoc i j' l).inv = (K.assoc i j l).inv ≫ o i ◁ g ▷ o l := by
  have h := K.assoc_natural (𝟙 (o i)) g (𝟙 (o l))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

theorem assoc_natural_third (i j : ι) {l l' : ι} (h : o l ⟶ o l') :
    o i ◁ o j ◁ h ≫ (K.assoc i j l').hom = (K.assoc i j l).hom ≫ (o i ⊗ o j) ◁ h := by
  simpa using K.assoc_natural (𝟙 (o i)) (𝟙 (o j)) h

theorem assoc_inv_natural_third (i j : ι) {l l' : ι} (h : o l ⟶ o l') :
    (o i ⊗ o j) ◁ h ≫ (K.assoc i j l').inv = (K.assoc i j l).inv ≫ o i ◁ o j ◁ h := by
  have h := K.assoc_natural (𝟙 (o i)) (𝟙 (o j)) h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

theorem right_inv_natural {i j : ι} (f : o i ⟶ o j) :
    f ≫ (K.right j).inv = (K.right i).inv ≫ f ▷ 𝟙_ H := by
  rw [Iso.comp_inv_eq, Category.assoc, right_natural, Iso.inv_hom_id_assoc]

theorem left_inv_natural {i j : ι} (f : o i ⟶ o j) :
    f ≫ (K.left j).inv = (K.left i).inv ≫ 𝟙_ H ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, left_natural, Iso.inv_hom_id_assoc]

variable {c d e : ι}

/-- The zigzag identities of an evaluation and a coevaluation for loose constraints. -/
structure IsDuality (ev : o c ⊗ o d ⟶ 𝟙_ H) (coev : 𝟙_ H ⟶ o d ⊗ o c) : Prop where
  /-- The zigzag at the first object. -/
  zigzag : (K.right c).inv ≫ o c ◁ coev ≫ (K.assoc c d c).hom ≫ ev ▷ o c ≫ (K.left c).hom = 𝟙 _
  /-- The zigzag at the second object. -/
  zigzag' : (K.left d).inv ≫ coev ▷ o d ≫ (K.assoc d c d).inv ≫ o d ◁ ev ≫ (K.right d).hom = 𝟙 _

variable {K} {ev : o c ⊗ o d ⟶ 𝟙_ H} {coev : 𝟙_ H ⟶ o d ⊗ o c}

/-- A duality moves along an isomorphism of the first object. -/
theorem IsDuality.transport (h : K.IsDuality ev coev) (φ : o e ≅ o c) :
    K.IsDuality (φ.hom ▷ o d ≫ ev) (coev ≫ o d ◁ φ.inv) where
  zigzag := by
    rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (o e ◁ o d ◁ φ.inv), assoc_natural_third,
      Category.assoc, whisker_exchange_assoc, left_natural, comp_whiskerRight, Category.assoc,
      ← Category.assoc (K.assoc e d c).hom, ← assoc_natural_first, Category.assoc,
      whisker_exchange_assoc, ← Category.assoc (K.right e).inv, ← right_inv_natural, Category.assoc]
    have h := congrArg (φ.hom ≫ · ≫ φ.inv) h.zigzag
    simpa using h
  zigzag' := by
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc ((o d ◁ φ.inv) ▷ _),
      assoc_inv_natural_second, Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc,
      φ.inv_hom_id, id_whiskerRight, Category.id_comp, h.zigzag']

/-- An evaluation and a coevaluation that satisfy the zigzag identities of loose constraints exhibit
the dual. -/
theorem IsDuality.nonempty_iso [ExactPairing (o d) (o e)] (h : K.IsDuality ev coev) :
    Nonempty (o c ≅ o e) := by
  let : HasRightDual (o d) := ⟨o e⟩
  let : HasLeftDual (o e) := ⟨o d⟩
  obtain ⟨x, hx⟩ : ∃ x : o c ⟶ o e, x ▷ o d ≫ ε_ (o d) (o e) = ev :=
    ⟨tensorRightHomEquiv (o c) (o d) (o e) (𝟙_ H) ev ≫ (λ_ _).hom,
      (tensorRightHomEquiv (o c) (o d) (o e) (𝟙_ H)).injective
        ((tensorRightHomEquiv_whiskerRight_comp_evaluation (X := o d) _).trans
          ((Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans
            (Category.comp_id _))))⟩
  have hη {z : H} (w : 𝟙_ H ⟶ o d ⊗ z) : ∃ y : o e ⟶ z, η_ (o d) (o e) ≫ o d ◁ y = w :=
    ⟨(ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ H) (o d) (o e) z).symm w,
      (tensorLeftHomEquiv (𝟙_ H) (o d) (o e) z).symm.injective
        ((tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft _).trans (by simp))⟩
  have hη' {z : H} {a b : o e ⟶ z}
      (h : η_ (o d) (o e) ≫ o d ◁ a = η_ (o d) (o e) ≫ o d ◁ b) : a = b := by
    have h := congrArg (tensorLeftHomEquiv (𝟙_ H) (o d) (o e) z).symm h
    rwa [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
      tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, cancel_epi] at h
  obtain ⟨y, hy⟩ := hη coev
  -- the zigzag at `c` splits `x`
  obtain ⟨t, ht⟩ : ∃ t, x ≫ t = 𝟙 _ := by
    refine ⟨(K.right e).inv ≫ o e ◁ coev ≫ (K.assoc e d c).hom ≫ ε_ (o d) (o e) ▷ o c ≫
      (K.left c).hom, ?_⟩
    rw [← Category.assoc, right_inv_natural, Category.assoc, ← whisker_exchange_assoc,
      ← Category.assoc (x ▷ _), assoc_natural_first, Category.assoc, ← comp_whiskerRight_assoc, hx,
      h.zigzag]
  -- the mate of `y ≫ x`
  obtain ⟨f, hf, hf'⟩ : ∃ f : o d ⟶ o d,
      η_ (o d) (o e) ≫ f ▷ o e = η_ (o d) (o e) ≫ o d ◁ (y ≫ x) ∧
        o e ◁ f ≫ ε_ (o d) (o e) = (y ≫ x) ▷ o d ≫ ε_ (o d) (o e) :=
    ⟨ᘁ(y ≫ x), coevaluation_comp_leftAdjointMate (X := o e) (Y := o e) (y ≫ x),
      leftAdjointMate_comp_evaluation (X := o e) (Y := o e) (y ≫ x)⟩
  -- the loose zigzag of the pairing is inverse to it
  obtain ⟨s, hs⟩ : ∃ s, s = (K.left d).inv ≫ η_ (o d) (o e) ▷ o d ≫ (K.assoc d e d).inv ≫
      o d ◁ ε_ (o d) (o e) ≫ (K.right d).hom := ⟨_, rfl⟩
  have hsf : s ≫ f = (K.left d).inv ≫ (η_ (o d) (o e) ≫ o d ◁ (y ≫ x)) ▷ o d ≫
      (K.assoc d e d).inv ≫ o d ◁ ε_ (o d) (o e) ≫ (K.right d).hom := by
    simp only [hs, Category.assoc]
    rw [← right_natural, whisker_exchange_assoc, ← Category.assoc (K.assoc d e d).inv,
      ← assoc_inv_natural_first, ← hf, comp_whiskerRight, Category.assoc, Category.assoc]
  have hfs : f ≫ s = s ≫ f := by
    rw [hsf, hs, ← Category.assoc, left_inv_natural, Category.assoc, whisker_exchange_assoc,
      ← Category.assoc (_ ◁ f), assoc_inv_natural_third, Category.assoc,
      ← whiskerLeft_comp_assoc, hf', whiskerLeft_comp_assoc,
      ← Category.assoc (K.assoc d e d).inv, ← assoc_inv_natural_second, comp_whiskerRight,
      Category.assoc, Category.assoc]
  have hsf' : s ≫ f = 𝟙 _ := by
    rw [hsf, whiskerLeft_comp, ← Category.assoc (η_ _ _), hy, comp_whiskerRight, Category.assoc,
      ← Category.assoc ((o d ◁ x) ▷ _), assoc_inv_natural_second, Category.assoc,
      ← whiskerLeft_comp_assoc, hx, h.zigzag']
  obtain ⟨u, hu⟩ := hη (η_ (o d) (o e) ≫ s ▷ o e)
  have hux : (u ≫ y) ≫ x = 𝟙 _ := hη' (by
    rw [Category.assoc, whiskerLeft_comp, ← Category.assoc, hu, Category.assoc,
      ← whisker_exchange, ← Category.assoc, ← hf, Category.assoc, ← comp_whiskerRight, hfs, hsf']
    simp)
  exact ⟨x, t, ht, by
    rw [← Category.id_comp (t ≫ x), ← hux, Category.assoc, ← Category.assoc x t, ht,
      Category.id_comp]⟩

end LooseConstraints

end Published3.Links.TensDuals
