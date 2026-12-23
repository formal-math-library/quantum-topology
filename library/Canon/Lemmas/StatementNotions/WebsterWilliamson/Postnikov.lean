import Canon.Lemmas.StatementNotions.WebsterWilliamson.Localisation
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Complexes of graded pieces

A finite complex `K` of objects of a triangulated category is the complex of graded pieces of a
finite filtration of an object `F` if there are distinguished triangles
`S p ⟶ K.X p ⟶ S (p + 1) ⟶ (S p)⟦1⟧`, where `S p` is the `p`-th step of the filtration shifted by
`p`, whose maps compose to the differentials of `K`.

Let `A ⟶ 𝟭 ⟶ C` be a localisation.  Then the cone of `A K ⟶ K` consists of the graded pieces of a
filtration of `C F`, and the cone of `K ⟶ C K` of those of a filtration of `A F`, shifted by one.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.IsPostnikov K F`
* `StatementNotions.WebsterWilliamson.IsLocalisation.isPostnikov_right`
* `StatementNotions.WebsterWilliamson.IsLocalisation.isPostnikov_left`
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
theorem isIso_of_isZero {X Y : D} (f : X ⟶ Y) (hX : IsZero X) (hY : IsZero Y) : IsIso f :=
  ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

/-- The middle term of a distinguished triangle may be replaced by an isomorphic object. -/
theorem distTriang_of_iso {X Y Y' Z : D} (E : Y' ≅ Y) {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g k ∈ distTriang D) :
    Triangle.mk (f ≫ E.inv) (E.hom ≫ g) k ∈ distTriang D := by
  have h₁ : (f ≫ E.inv) ≫ E.hom = 𝟙 X ≫ f := by simp
  have h₂ : (E.hom ≫ g) ≫ 𝟙 Z = E.hom ≫ g := by simp
  have h₃ : k ≫ (𝟙 X)⟦(1 : ℤ)⟧' = 𝟙 Z ≫ k := by simp
  exact isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) E (Iso.refl _) h₁ h₂ h₃)

/-- The signs of two maps in a distinguished triangle may be changed. -/
theorem distTriang_neg {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g k ∈ distTriang D) : Triangle.mk f (-g) (-k) ∈ distTriang D := by
  let i : Z ≅ Z := ⟨-𝟙 Z, -𝟙 Z, by simp, by simp⟩
  have h₁ : f ≫ 𝟙 Y = 𝟙 X ≫ f := by simp
  have h₂ : (-g) ≫ i.hom = 𝟙 Y ≫ g := by simp [i]
  have h₃ : (-k) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = i.hom ≫ k := by simp [i]
  exact isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i h₁ h₂ h₃)

/-- A family over the integers from its values in large degrees, by descending recursion. -/
noncomputable def descendingFamily {X : ℤ → Type*} (b : ℤ) (z : ∀ p, b ≤ p → X p)
    (f : ∀ p, X (p + 1) → X p) (p : ℤ) : X p :=
  if h : b ≤ p then z p h else f p (descendingFamily b z f (p + 1))
termination_by (b - p).toNat

theorem exists_descending {X : ℤ → Type*} {R : ∀ p, X p → X (p + 1) → Prop} (b : ℤ)
    (z : ∀ p, b ≤ p → X p) (hz : ∀ p (hp : b ≤ p), R p (z p hp) (z (p + 1) (by lia)))
    (hs : ∀ p (y : X (p + 1)), ∃ x, R p x y) : ∃ x : ∀ p, X p, ∀ p, R p (x p) (x (p + 1)) := by
  choose f hf using hs
  refine ⟨descendingFamily b z f, fun p ↦ ?_⟩
  rw [descendingFamily]
  split_ifs with h
  · rw [descendingFamily, dif_pos (by lia)]
    exact hz p h
  · exact hf p _

/-- A family over the integers from its values in small degrees, by ascending recursion. -/
noncomputable def ascendingFamily {X : ℤ → Type*} (a : ℤ) (z : ∀ p, p ≤ a → X p)
    (f : ∀ p, X p → X (p + 1)) (p : ℤ) : X p :=
  if h : p ≤ a then z p h else
    (show p - 1 + 1 = p by lia) ▸ f (p - 1) (ascendingFamily a z f (p - 1))
termination_by (p - a).toNat

theorem exists_ascending {X : ℤ → Type*} {R : ∀ p, X p → X (p + 1) → Prop} (a : ℤ)
    (z : ∀ p, p ≤ a → X p) (hz : ∀ p (hp : p < a), R p (z p hp.le) (z (p + 1) hp))
    (hs : ∀ p (x : X p), ∃ y, R p x y) : ∃ x : ∀ p, X p, ∀ p, R p (x p) (x (p + 1)) := by
  choose f hf using hs
  refine ⟨ascendingFamily a z f, fun p ↦ ?_⟩
  by_cases h : p < a
  · rw [ascendingFamily, dif_pos (by lia), ascendingFamily, dif_pos (by lia)]
    exact hz p h
  · have h₁ : ascendingFamily a z f (p + 1) = f p (ascendingFamily a z f p) := by
      rw [ascendingFamily, dif_neg (by lia)]
      have h₂ (q : ℤ) (hq : q = p) (h : q + 1 = p + 1) :
          h ▸ f q (ascendingFamily a z f q) = f p (ascendingFamily a z f p) := by
        subst hq
        rfl
      exact h₂ _ (by lia) _
    rw [h₁]
    exact hf p _

/-- The complex `K` consists of the graded pieces of a finite filtration of `F`: the `p`-th step
of the filtration is `S p` shifted by `-p`. -/
def IsPostnikov (K : CochainComplex D ℤ) (F : D) : Prop :=
  ∃ (S : ℤ → D) (v : ∀ p, S p ⟶ K.X p) (u : ∀ p, K.X p ⟶ S (p + 1))
    (w : ∀ p, S (p + 1) ⟶ (S p)⟦(1 : ℤ)⟧),
    (∀ p, Triangle.mk (v p) (u p) (w p) ∈ distTriang D) ∧
    (∀ p, u p ≫ v (p + 1) = K.d p (p + 1)) ∧ (∃ b, ∀ p, b ≤ p → IsZero (S p)) ∧
    ∃ a, ∀ p, p ≤ a → IsZero (K.X p) ∧ Nonempty (S p ≅ F⟦p⟧)

/-- A natural map from a functor to the identity, on complexes. -/
def toComplex {A : D ⥤ D} [A.Additive] (τ : A ⟶ 𝟭 D) (K : CochainComplex D ℤ) :
    (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K where
  f p := τ.app (K.X p)
  comm' p q _ := (τ.naturality (K.d p q)).symm

/-- A natural map from the identity to a functor, on complexes. -/
def fromComplex {C : D ⥤ D} [C.Additive] (η : 𝟭 D ⟶ C) (K : CochainComplex D ℤ) :
    K ⟶ (C.mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f p := η.app (K.X p)
  comm' p q _ := (η.naturality (K.d p q)).symm

/-- The terms of a mapping cone. -/
noncomputable def coneIso {K L : CochainComplex D ℤ} (φ : K ⟶ L) (p : ℤ) :
    (CochainComplex.mappingCone φ).X p ≅ K.X (p + 1) ⊞ L.X p where
  hom := biprod.lift ((CochainComplex.mappingCone.fst φ).1.v p (p + 1) rfl)
    ((CochainComplex.mappingCone.snd φ).v p p (add_zero p))
  inv := biprod.desc ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by lia))
    ((CochainComplex.mappingCone.inr φ).f p)
  hom_inv_id := by
    rw [biprod.lift_desc, CochainComplex.mappingCone.id_X]
  inv_hom_id := by ext <;> simp

theorem coneIso_inv_d {K L : CochainComplex D ℤ} (φ : K ⟶ L) (p : ℤ) :
    (coneIso φ p).inv ≫ (CochainComplex.mappingCone φ).d p (p + 1) =
      biprod.desc (biprod.lift (-K.d (p + 1) (p + 1 + 1)) (φ.f (p + 1)))
        (biprod.lift 0 (L.d p (p + 1))) ≫ (coneIso φ (p + 1)).inv := by
  ext
  · simp [coneIso, CochainComplex.mappingCone.inl_v_d φ (p + 1) p (p + 1 + 1) (by lia) (by lia),
      biprod.lift_desc, add_comm, sub_eq_add_neg]
  · simp [coneIso, biprod.lift_desc]

/-- A step of the filtration of a cone. -/
structure RightStep {A C : D ⥤ D} (τ : A ⟶ 𝟭 D) (η : 𝟭 D ⟶ C) {K : CochainComplex D ℤ} {S : ℤ → D}
    (v : ∀ p, S p ⟶ K.X p) (p : ℤ) where
  /-- The object. -/
  U : D
  /-- The map to the term of the given complex. -/
  e : U ⟶ K.X p
  /-- The map to the other summand of the cone. -/
  q : U ⟶ A.obj (K.X (p + 1))
  /-- The map from the step of the given filtration. -/
  ι : S p ⟶ U
  isIso_e : IsIso (A.map e)
  isIso_ι : IsIso (C.map ι)
  ι_e : ι ≫ e = v p
  ι_q : ι ≫ q = 0
  e_d : e ≫ K.d p (p + 1) = q ≫ τ.app (K.X (p + 1))

/-- A step of the filtration of a fibre. -/
structure LeftStep (A C : D ⥤ D) (η : 𝟭 D ⟶ C) {K : CochainComplex D ℤ} {S : ℤ → D}
    (u : ∀ p, K.X p ⟶ S (p + 1)) (p : ℤ) where
  /-- The object. -/
  U : D
  /-- The map to the step of the given filtration. -/
  r : U ⟶ S (p + 1)
  /-- The map to the second summand of the fibre. -/
  g : U ⟶ C.obj (K.X p)
  isIso_r : IsIso (A.map r)
  isIso_g : IsIso (C.map g)
  r_η : r ≫ η.app (S (p + 1)) = -(g ≫ C.map (u p))

namespace IsLocalisation

variable {A C : D ⥤ D} [A.CommShift ℤ] [A.IsTriangulated] [C.CommShift ℤ] [C.IsTriangulated]
  {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

/-- If `K` consists of the graded pieces of a filtration of `F`, then the cone of `A K ⟶ K`
consists of those of a filtration of `C F`. -/
theorem isPostnikov_right [IsTriangulated D] {K : CochainComplex D ℤ} {F : D}
    (hK : IsPostnikov K F) :
    IsPostnikov (CochainComplex.mappingCone (toComplex τ K)) (C.obj F) := by
  obtain ⟨S, v, u, w, hT, hd, ⟨b, hb⟩, a, ha⟩ := hK
  have hKb (p : ℤ) (hp : b ≤ p) : IsZero (K.X p) :=
    Triangle.isZero₂_of_isZero₁₃ _ (hT p) (hb p hp) (hb (p + 1) (by lia))
  obtain ⟨x, hx⟩ := exists_descending (X := RightStep τ η v) (R := fun p x y ↦
    ∃ (c : A.obj (K.X (p + 1)) ⟶ y.U) (w' : y.U ⟶ x.U⟦(1 : ℤ)⟧), c ≫ y.e = τ.app (K.X (p + 1)) ∧
      c ≫ y.q = A.map (K.d (p + 1) (p + 1 + 1)) ∧
      Triangle.mk (biprod.lift (-x.q) x.e) (biprod.desc c (u p ≫ y.ι)) w' ∈ distTriang D) b
    (fun p hp ↦ ⟨S p, v p, 0, 𝟙 _, isIso_of_isZero _ (A.map_isZero (hb p hp))
      (A.map_isZero (hKb p hp)), inferInstance, by simp, by simp, (hb p hp).eq_of_src _ _⟩)
    (fun p hp ↦ ⟨0, 0, (A.map_isZero (hKb _ (by lia))).eq_of_src _ _,
      (A.map_isZero (hKb _ (by lia))).eq_of_src _ _,
      (Triangle.distinguished_iff_of_isZero₁ _ (hb p hp)).2 (isIso_of_isZero _
        ((biprod_isZero_iff _ _).2 ⟨A.map_isZero (hKb _ (by lia)), hKb p hp⟩)
        (hb (p + 1) (by lia)))⟩)
    (fun p y ↦ by
      obtain ⟨U, e, q, ι, c, w', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
        h.exists_step_right (hT p) y.isIso_e y.isIso_ι y.ι_e y.e_d
      exact ⟨⟨U, e, q, ι, h₁, h₂, h₃, h₄, by rw [← hd, h₅]⟩, c, w', h₆, h₇, h₈⟩)
  choose c w' hc₁ hc₂ hc₃ using hx
  let E (p : ℤ) : (CochainComplex.mappingCone (toComplex τ K)).X p ≅ A.obj (K.X (p + 1)) ⊞ K.X p :=
    coneIso (toComplex τ K) p
  have hE (p : ℤ) : (E p).inv ≫ (CochainComplex.mappingCone (toComplex τ K)).d p (p + 1) =
      biprod.desc (biprod.lift (-A.map (K.d (p + 1) (p + 1 + 1))) (τ.app (K.X (p + 1))))
        (biprod.lift 0 (K.d p (p + 1))) ≫ (E (p + 1)).inv :=
    coneIso_inv_d (toComplex τ K) p
  refine ⟨fun p ↦ (x p).U, fun p ↦ biprod.lift (-(x p).q) (x p).e ≫ (E p).inv,
    fun p ↦ (E p).hom ≫ biprod.desc (c p) (u p ≫ (x (p + 1)).ι), w', fun p ↦ ?_, fun p ↦ ?_,
    ⟨b, fun p hp ↦ ?_⟩, a - 1, fun p hp ↦ ⟨?_, ?_⟩⟩
  · exact distTriang_of_iso (E p) (hc₃ p)
  · rw [← cancel_epi (E p).inv, hE, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc]
    congr 1
    ext
    · simp [hc₂]
    · simp [hc₁]
    · simp [(x (p + 1)).ι_q]
    · simp [(x (p + 1)).ι_e, hd]
  · have := (x p).isIso_e
    have := (x p).isIso_ι
    exact h.isZero_of_obj ((A.map_isZero (hKb p hp)).of_iso (asIso (A.map (x p).e)))
      ((C.map_isZero (hb p hp)).of_iso (asIso (C.map (x p).ι)).symm)
  · exact (CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨A.map_isZero (ha _ (by lia)).1, (ha _ (by lia)).1⟩
  · obtain ⟨h₁, ⟨i⟩⟩ := ha p (by lia)
    obtain ⟨δ, hδ⟩ := h.1 (x p).U
    have := (x p).isIso_e
    have := (x p).isIso_ι
    have hz : IsZero (A.obj (x p).U) := (A.map_isZero h₁).of_iso (asIso (A.map (x p).e))
    have : IsIso (η.app (x p).U) := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hz
    exact ⟨asIso (η.app (x p).U) ≪≫ (asIso (C.map (x p).ι)).symm ≪≫ C.mapIso i ≪≫
      (C.commShiftIso p).app F⟩

/-- If `K` consists of the graded pieces of a filtration of `F`, then the cone of `K ⟶ C K`
consists of those of a filtration of `A F`, shifted by one. -/
theorem isPostnikov_left [IsTriangulated D] {K : CochainComplex D ℤ} {F : D}
    (hK : IsPostnikov K F) :
    IsPostnikov (CochainComplex.mappingCone (fromComplex η K)) ((A.obj F)⟦(1 : ℤ)⟧) := by
  obtain ⟨S, v, u, w, hT, hd, ⟨b, hb⟩, a, ha⟩ := hK
  have hKb (p : ℤ) (hp : b ≤ p) : IsZero (K.X p) :=
    Triangle.isZero₂_of_isZero₁₃ _ (hT p) (hb p hp) (hb (p + 1) (by lia))
  obtain ⟨x, hx⟩ := exists_ascending (X := LeftStep A C η u) (R := fun p x y ↦
    ∃ (s : K.X (p + 1) ⟶ y.U) (t : C.obj (K.X p) ⟶ y.U) (w' : y.U ⟶ x.U⟦(1 : ℤ)⟧),
      s ≫ y.r = u (p + 1) ∧ s ≫ y.g = -η.app (K.X (p + 1)) ∧ t ≫ y.r = 0 ∧
      t ≫ y.g = -C.map (K.d p (p + 1)) ∧
      Triangle.mk (biprod.lift (x.r ≫ v (p + 1)) x.g) (biprod.desc s t) w' ∈ distTriang D) (a - 1)
    (fun p hp ↦ ⟨A.obj (S (p + 1)), τ.app (S (p + 1)), 0, h.isIso_map_left _,
      isIso_of_isZero _ (h.2.2 _) (C.map_isZero (C.map_isZero (ha p (by lia)).1)), by
        obtain ⟨δ, hδ⟩ := h.1 (S (p + 1))
        rw [zero_comp, neg_zero]
        exact comp_distTriang_mor_zero₁₂ _ hδ⟩)
    (fun p hp ↦ by
      have h₁ : IsZero (K.X (p + 1)) := (ha _ (by lia)).1
      have h₂ : IsZero (C.obj (K.X p)) := C.map_isZero (ha _ (by lia)).1
      have h₃ : IsIso (w (p + 1)) := (Triangle.isZero₂_iff_isIso₃ _ (hT (p + 1))).1 h₁
      exact ⟨0, 0, A.map (w (p + 1)) ≫ (A.commShiftIso (1 : ℤ)).hom.app (S (p + 1)),
        h₁.eq_of_src _ _, h₁.eq_of_src _ _, h₂.eq_of_src _ _, h₂.eq_of_src _ _,
        (Triangle.distinguished_iff_of_isZero₂ _ ((biprod_isZero_iff _ _).2 ⟨h₁, h₂⟩)).2
          (inferInstanceAs (IsIso (A.map (w (p + 1)) ≫
            (A.commShiftIso (1 : ℤ)).hom.app (S (p + 1)))))⟩)
    (fun p x ↦ by
      obtain ⟨U, r, g, s, t, w', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
        h.exists_step_left (hT (p + 1)) x.isIso_r x.isIso_g x.r_η
      exact ⟨⟨U, r, g, h₁, h₂, h₃⟩, s, t, w', h₄, h₅, h₆, by rw [h₇, hd], h₈⟩)
  choose s t w' hs₁ hs₂ ht₁ ht₂ hw using hx
  let E (p : ℤ) : (CochainComplex.mappingCone (fromComplex η K)).X p ≅
      K.X (p + 1) ⊞ C.obj (K.X p) := coneIso (fromComplex η K) p
  have hE (p : ℤ) : (E p).inv ≫ (CochainComplex.mappingCone (fromComplex η K)).d p (p + 1) =
      biprod.desc (biprod.lift (-K.d (p + 1) (p + 1 + 1)) (η.app (K.X (p + 1))))
        (biprod.lift 0 (C.map (K.d p (p + 1)))) ≫ (E (p + 1)).inv :=
    coneIso_inv_d (fromComplex η K) p
  refine ⟨fun p ↦ (x p).U, fun p ↦ biprod.lift ((x p).r ≫ v (p + 1)) (x p).g ≫ (E p).inv,
    fun p ↦ (E p).hom ≫ (-biprod.desc (s p) (t p)), fun p ↦ -w' p, fun p ↦ ?_, fun p ↦ ?_,
    ⟨b, fun p hp ↦ ?_⟩, a - 1, fun p hp ↦ ⟨?_, ?_⟩⟩
  · exact distTriang_of_iso (E p) (distTriang_neg (hw p))
  · rw [← cancel_epi (E p).inv, hE, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc]
    congr 1
    ext
    · simp [reassoc_of% hs₁, hd]
    · simp [hs₂]
    · simp [reassoc_of% ht₁]
    · simp [ht₂]
  · have := (x p).isIso_r
    have := (x p).isIso_g
    exact h.isZero_of_obj ((A.map_isZero (hb _ (by lia))).of_iso (asIso (A.map (x p).r)))
      ((C.map_isZero (C.map_isZero (hKb p hp))).of_iso (asIso (C.map (x p).g)))
  · exact (CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨(ha _ (by lia)).1, C.map_isZero (ha _ (by lia)).1⟩
  · obtain ⟨i⟩ := (ha (p + 1) (by lia)).2
    obtain ⟨δ, hδ⟩ := h.1 (x p).U
    have := (x p).isIso_r
    have := (x p).isIso_g
    have hz : IsZero (C.obj (x p).U) := (C.map_isZero (C.map_isZero (ha p (by lia)).1)).of_iso
      (asIso (C.map (x p).g))
    have : IsIso (τ.app (x p).U) := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hz
    exact ⟨(asIso (τ.app (x p).U)).symm ≪≫ asIso (A.map (x p).r) ≪≫ A.mapIso i ≪≫
      (A.commShiftIso (p + 1)).app F ≪≫ (shiftFunctorAdd' D 1 p (p + 1) (by lia)).app (A.obj F)⟩

end IsLocalisation

end StatementNotions.WebsterWilliamson
