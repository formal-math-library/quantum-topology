import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Localisation triangles

Two triangulated endofunctors `A` and `C` of a triangulated category with maps `A ⟶ 𝟭 ⟶ C` form a
localisation if these maps fit into distinguished triangles and both composites of `A` and `C`
vanish.  Morphisms from a value of `A` then lift along every morphism that `A` inverts, and dually
for `C`.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Maps of functors `A ⟶ 𝟭 ⟶ C` that fit into distinguished triangles, such that both composites
of `A` and `C` vanish. -/
def IsLocalisation {A C : D ⥤ D} (τ : A ⟶ 𝟭 D) (η : 𝟭 D ⟶ C) : Prop :=
  (∀ X, ∃ δ, Triangle.mk (τ.app X) (η.app X) δ ∈ distTriang D) ∧
    (∀ X, IsZero (A.obj (C.obj X))) ∧ ∀ X, IsZero (C.obj (A.obj X))

namespace IsLocalisation

variable {A C : D ⥤ D} {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

theorem isIso_map_left [A.CommShift ℤ] [A.IsTriangulated] (X : D) : IsIso (A.map (τ.app X)) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Triangle.isZero₃_iff_isIso₁ _ (A.map_distinguished _ hδ)).1 (h.2.1 X)

theorem isIso_left (X : D) : IsIso (τ.app (A.obj X)) := by
  obtain ⟨δ, hδ⟩ := h.1 (A.obj X)
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 (h.2.2 X)

theorem isIso_map_right [C.CommShift ℤ] [C.IsTriangulated] (X : D) : IsIso (C.map (η.app X)) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Triangle.isZero₁_iff_isIso₂ _ (C.map_distinguished _ hδ)).1 (h.2.2 X)

theorem isIso_right (X : D) : IsIso (η.app (C.obj X)) := by
  obtain ⟨δ, hδ⟩ := h.1 (C.obj X)
  exact (Triangle.isZero₁_iff_isIso₂ _ hδ).1 (h.2.1 X)

/-- An object with zero values under both functors is zero. -/
theorem isZero_of_obj {X : D} (hA : IsZero (A.obj X)) (hC : IsZero (C.obj X)) : IsZero X := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact Triangle.isZero₂_of_isZero₁₃ _ hδ hA hC

/-- A morphism from a value of the first functor lifts along every morphism that it inverts. -/
theorem exists_lift {M U K : D} (e : U ⟶ K) [IsIso (A.map e)] (g : A.obj M ⟶ K) :
    ∃ b : A.obj M ⟶ U, b ≫ e = g := by
  have := h.isIso_left M
  refine ⟨inv (τ.app (A.obj M)) ≫ A.map g ≫ inv (A.map e) ≫ τ.app U, ?_⟩
  have h₁ := τ.naturality e
  have h₂ := τ.naturality g
  simp only [Functor.id_map] at h₁ h₂
  simp only [Category.assoc, ← h₁, IsIso.inv_hom_id_assoc, h₂]

theorem lift_unique {M U K : D} (e : U ⟶ K) [IsIso (A.map e)] {b b' : A.obj M ⟶ U}
    (hb : b ≫ e = b' ≫ e) : b = b' := by
  have := h.isIso_left M
  have h₁ := τ.naturality b
  have h₂ := τ.naturality b'
  simp only [Functor.id_map] at h₁ h₂
  have h₃ : A.map b = A.map b' := by
    rw [← cancel_mono (A.map e), ← A.map_comp, ← A.map_comp, hb]
  rw [← cancel_epi (τ.app (A.obj M)), ← h₁, ← h₂, h₃]

/-- A morphism to a value of the second functor extends along every morphism that it inverts. -/
theorem exists_desc {M U K : D} (s : K ⟶ U) [IsIso (C.map s)] (g : K ⟶ C.obj M) :
    ∃ b : U ⟶ C.obj M, s ≫ b = g := by
  have := h.isIso_right M
  refine ⟨η.app U ≫ inv (C.map s) ≫ C.map g ≫ inv (η.app (C.obj M)), ?_⟩
  have h₁ := η.naturality s
  have h₂ := η.naturality g
  simp only [Functor.id_map] at h₁ h₂
  simp [reassoc_of% h₁, ← reassoc_of% h₂]

theorem desc_unique {M U K : D} (s : K ⟶ U) [IsIso (C.map s)] {b b' : U ⟶ C.obj M}
    (hb : s ≫ b = s ≫ b') : b = b' := by
  have := h.isIso_right M
  have h₁ := η.naturality b
  have h₂ := η.naturality b'
  simp only [Functor.id_map] at h₁ h₂
  have h₃ : C.map b = C.map b' := by
    rw [← cancel_epi (C.map s), ← C.map_comp, ← C.map_comp, hb]
  rw [← cancel_mono (η.app (C.obj M)), h₁, h₂, h₃]

end IsLocalisation

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
theorem isIso_neg {X Y : D} (f : X ⟶ Y) (hf : IsIso f) : IsIso (-f) :=
  ⟨-inv f, by simp, by simp⟩

/-- A map between two distinguished triangles is inverted by a triangulated functor if its other
two components are. -/
theorem isIso_map_of_distTriang (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y Z X' Y' Z' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {k' : Z' ⟶ X'⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D)
    (hT' : Triangle.mk f' g' k' ∈ distTriang D) {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ c = b ≫ g') (h₃ : k ≫ a⟦(1 : ℤ)⟧' = c ≫ k')
    (hb : IsIso (F.map b)) (hc : IsIso (F.map c)) : IsIso (F.map a) :=
  let φ : Triangle.mk f g k ⟶ Triangle.mk f' g' k' :=
    { hom₁ := a, hom₂ := b, hom₃ := c, comm₁ := h₁, comm₂ := h₂, comm₃ := h₃ }
  isIso₁_of_isIso₂₃ (F.mapTriangle.map φ) (F.map_distinguished _ hT) (F.map_distinguished _ hT')
    hb hc

/-- A map between two distinguished triangles is inverted by a triangulated functor if its first
two components are. -/
theorem isIso_map_of_distTriang₃ (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y Z X' Y' Z' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {k' : Z' ⟶ X'⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D)
    (hT' : Triangle.mk f' g' k' ∈ distTriang D) {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ c = b ≫ g') (h₃ : k ≫ a⟦(1 : ℤ)⟧' = c ≫ k')
    (ha : IsIso (F.map a)) (hb : IsIso (F.map b)) : IsIso (F.map c) :=
  let φ : Triangle.mk f g k ⟶ Triangle.mk f' g' k' :=
    { hom₁ := a, hom₂ := b, hom₃ := c, comm₁ := h₁, comm₂ := h₂, comm₃ := h₃ }
  isIso₃_of_isIso₁₂ (F.mapTriangle.map φ) (F.map_distinguished _ hT) (F.map_distinguished _ hT')
    ha hb

/-- A triangulated functor that kills the middle term of a distinguished triangle inverts the
desuspension of its last map. -/
theorem isIso_map_of_isZero (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {X Y Z : D}
    {f : X ⟶ Y} {g : Y ⟶ Z⟦(1 : ℤ)⟧} {k : Z ⟶ X}
    (hT : Triangle.mk f g (-k⟦(1 : ℤ)⟧' ) ∈ distTriang D) (hY : IsZero (F.obj Y)) :
    IsIso (F.map k) := by
  have h₂ : IsIso (F.map (-k⟦(1 : ℤ)⟧' ) ≫ (F.commShiftIso (1 : ℤ)).hom.app X) :=
    (Triangle.isZero₂_iff_isIso₃ _ (F.map_distinguished _ hT)).1 hY
  have h₃ := isIso_neg _ (IsIso.of_isIso_comp_right (F.map (-k⟦(1 : ℤ)⟧' ))
    ((F.commShiftIso (1 : ℤ)).hom.app X))
  rw [Functor.map_neg, neg_neg] at h₃
  have h₄ : IsIso ((F.map k)⟦(1 : ℤ)⟧' ) :=
    (NatIso.isIso_map_iff (F.commShiftIso (1 : ℤ)) k).1 h₃
  exact isIso_of_reflects_iso _ (shiftFunctor D (1 : ℤ))

namespace IsLocalisation

variable {A C : D ⥤ D} [A.CommShift ℤ] [A.IsTriangulated] [C.CommShift ℤ] [C.IsTriangulated]
  {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

omit [A.CommShift ℤ] [A.IsTriangulated] in
theorem isIso_map_inr (K M : D) : IsIso (C.map (biprod.inr : K ⟶ A.obj M ⊞ K)) := by
  have hz : C.map (biprod.inl : A.obj M ⟶ A.obj M ⊞ K) = 0 := (h.2.2 M).eq_of_src _ _
  refine ⟨C.map biprod.snd, ?_, ?_⟩
  · rw [← C.map_comp, biprod.inr_snd, C.map_id]
  · rw [← C.map_comp, ← C.map_id, ← biprod.total, C.map_add, C.map_comp biprod.fst, hz,
      comp_zero, zero_add]

omit [C.CommShift ℤ] [C.IsTriangulated] in
theorem isIso_map_fst (K M : D) : IsIso (A.map (biprod.fst : K ⊞ C.obj M ⟶ K)) := by
  have hz : A.map (biprod.snd : K ⊞ C.obj M ⟶ C.obj M) = 0 := (h.2.1 M).eq_of_tgt _ _
  refine ⟨A.map biprod.inl, ?_, ?_⟩
  · rw [← A.map_comp, ← A.map_id, ← biprod.total, A.map_add, A.map_comp biprod.snd, hz,
      zero_comp, add_zero]
  · rw [← A.map_comp, biprod.inl_fst, A.map_id]

/-- The step of the filtration of a cone `cone (A K ⟶ K)`: from the object `U₁` over a term of the
complex one gets the object `U₀` over the previous term. -/
theorem exists_step_right [IsTriangulated D] {S₀ K₀ S₁ K₁ K₂ U₁ : D} {v₀ : S₀ ⟶ K₀}
    {u₀ : K₀ ⟶ S₁} {w₀ : S₁ ⟶ S₀⟦(1 : ℤ)⟧} (h₀ : Triangle.mk v₀ u₀ w₀ ∈ distTriang D)
    {v₁ : S₁ ⟶ K₁} {d₁ : K₁ ⟶ K₂} {e₁ : U₁ ⟶ K₁} {q₁ : U₁ ⟶ A.obj K₂} {ι₁ : S₁ ⟶ U₁}
    (he : IsIso (A.map e₁)) (hι : IsIso (C.map ι₁)) (hv : ι₁ ≫ e₁ = v₁)
    (hq : e₁ ≫ d₁ = q₁ ≫ τ.app K₂) :
    ∃ (U₀ : D) (e₀ : U₀ ⟶ K₀) (q₀ : U₀ ⟶ A.obj K₁) (ι₀ : S₀ ⟶ U₀) (b : A.obj K₁ ⟶ U₁)
      (w : U₁ ⟶ U₀⟦(1 : ℤ)⟧), IsIso (A.map e₀) ∧ IsIso (C.map ι₀) ∧ ι₀ ≫ e₀ = v₀ ∧ ι₀ ≫ q₀ = 0 ∧
        e₀ ≫ u₀ ≫ v₁ = q₀ ≫ τ.app K₁ ∧ b ≫ e₁ = τ.app K₁ ∧ b ≫ q₁ = A.map d₁ ∧
        Triangle.mk (biprod.lift (-q₀) e₀) (biprod.desc b (u₀ ≫ ι₁)) w ∈ distTriang D := by
  obtain ⟨b, hb⟩ := h.exists_lift e₁ (τ.app K₁)
  obtain ⟨U₀, α, w, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc b (u₀ ≫ ι₁))
  obtain ⟨ι₀, hι₁, hι₂⟩ : ∃ ι₀ : S₀ ⟶ U₀, v₀ ≫ biprod.inr = ι₀ ≫ α ∧
      w₀ ≫ ι₀⟦(1 : ℤ)⟧' = ι₁ ≫ w :=
    complete_distinguished_triangle_morphism₁ _ _ h₀ hT biprod.inr ι₁ (biprod.inr_desc _ _).symm
  have hα : α = biprod.lift (-(-(α ≫ biprod.fst))) (α ≫ biprod.snd) := by ext <;> simp
  have h₁ : α ≫ biprod.desc b (u₀ ≫ ι₁) = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨U₀, α ≫ biprod.snd, -(α ≫ biprod.fst), ι₀, b, w, ?_, ?_, ?_, ?_, ?_, hb, ?_, hα ▸ hT⟩
  · -- the octahedron on the inclusion of the first summand
    obtain ⟨N, g, k, hN⟩ := distinguished_cocone_triangle b
    have hA : IsIso (A.map b) := by
      have h₁ : IsIso (A.map b ≫ A.map e₁) := by
        rw [← A.map_comp, hb]
        exact h.isIso_map_left K₁
      exact IsIso.of_isIso_comp_right _ (A.map e₁)
    obtain ⟨m₁, m₃, hm⟩ : ∃ (m₁ : K₀ ⟶ N) (m₃ : N ⟶ U₀⟦(1 : ℤ)⟧),
        Triangle.mk m₁ m₃ ((-α⟦(1 : ℤ)⟧' ) ≫ biprod.snd⟦(1 : ℤ)⟧' ) ∈ distTriang D :=
      ⟨_, _, (Triangulated.someOctahedron (biprod.inl_desc b (u₀ ≫ ι₁))
        (binaryBiproductTriangle_distinguished (A.obj K₁) K₀) (rot_of_distTriang _ hT) hN).mem⟩
    refine isIso_map_of_isZero A (k := α ≫ biprod.snd) (f := m₁) (g := m₃) ?_
      ((Triangle.isZero₃_iff_isIso₁ _ (A.map_distinguished _ hN)).2 hA)
    rwa [Functor.map_comp, ← Preadditive.neg_comp]
  · exact isIso_map_of_distTriang C h₀ hT hι₁ (biprod.inr_desc _ _).symm hι₂
      (h.isIso_map_inr K₀ K₁) hι
  · rw [← Category.assoc, ← hι₁, Category.assoc, biprod.inr_snd, Category.comp_id]
  · rw [Preadditive.comp_neg, ← Category.assoc, ← hι₁, Category.assoc, biprod.inr_fst, comp_zero,
      neg_zero]
  · have h₂ : (α ≫ biprod.fst ≫ b + α ≫ biprod.snd ≫ u₀ ≫ ι₁) ≫ e₁ = 0 := by
      rw [← Preadditive.comp_add, ← biprod.desc_eq, h₁, zero_comp]
    rw [← hv, Preadditive.neg_comp, eq_neg_iff_add_eq_zero, add_comm, ← h₂, ← hb]
    simp
  · have := h.isIso_map_left K₂
    refine h.lift_unique (τ.app K₂) ?_
    rw [Category.assoc, ← hq, reassoc_of% hb]
    exact (τ.naturality d₁).symm

/-- The step of the filtration of a cone `cone (K ⟶ C K)`: from the object `U₀` over a term of the
complex one gets the object `U₁` over the next term. -/
theorem exists_step_left [IsTriangulated D] {S₀ K₀ S₁ L U₀ : D} {v₀ : S₀ ⟶ K₀} {u₀ : K₀ ⟶ S₁}
    {w₀ : S₁ ⟶ S₀⟦(1 : ℤ)⟧} (h₀ : Triangle.mk v₀ u₀ w₀ ∈ distTriang D) {x : L ⟶ S₀}
    {r₀ : U₀ ⟶ S₀} {g₀ : U₀ ⟶ C.obj L} (hr : IsIso (A.map r₀)) (hg : IsIso (C.map g₀))
    (hrg : r₀ ≫ η.app S₀ = -(g₀ ≫ C.map x)) :
    ∃ (U₁ : D) (r₁ : U₁ ⟶ S₁) (g₁ : U₁ ⟶ C.obj K₀) (s : K₀ ⟶ U₁) (t : C.obj L ⟶ U₁)
      (w : U₁ ⟶ U₀⟦(1 : ℤ)⟧), IsIso (A.map r₁) ∧ IsIso (C.map g₁) ∧
        r₁ ≫ η.app S₁ = -(g₁ ≫ C.map u₀) ∧ s ≫ r₁ = u₀ ∧ s ≫ g₁ = -η.app K₀ ∧ t ≫ r₁ = 0 ∧
        t ≫ g₁ = -C.map (x ≫ v₀) ∧
        Triangle.mk (biprod.lift (r₀ ≫ v₀) g₀) (biprod.desc s t) w ∈ distTriang D := by
  obtain ⟨U₁, β, w, hT⟩ := distinguished_cocone_triangle (biprod.lift (r₀ ≫ v₀) g₀)
  obtain ⟨r₁, hr₁, hr₂⟩ : ∃ r₁ : U₁ ⟶ S₁, β ≫ r₁ = biprod.fst ≫ u₀ ∧
      w ≫ r₀⟦(1 : ℤ)⟧' = r₁ ≫ w₀ :=
    complete_distinguished_triangle_morphism _ _ hT h₀ r₀ biprod.fst (biprod.lift_fst _ _)
  have hβ : β = biprod.desc (biprod.inl ≫ β) (biprod.inr ≫ β) := by ext <;> simp
  have h₁ : biprod.lift (r₀ ≫ v₀) g₀ ≫ β = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hs : IsIso (C.map (biprod.inl ≫ β)) := by
    -- the octahedron on the projection to the second summand
    obtain ⟨N, g, k, hN⟩ := distinguished_cocone_triangle g₀
    obtain ⟨m₁, m₃, hm⟩ : ∃ (m₁ : U₁ ⟶ N) (m₃ : N ⟶ K₀⟦(1 : ℤ)⟧),
        Triangle.mk m₁ m₃ ((-biprod.inl⟦(1 : ℤ)⟧' ) ≫ β⟦(1 : ℤ)⟧' ) ∈ distTriang D :=
      ⟨_, _, (Triangulated.someOctahedron (biprod.lift_snd (r₀ ≫ v₀) g₀) hT
        (rot_of_distTriang _ (binaryBiproductTriangle_distinguished K₀ (C.obj L))) hN).mem⟩
    refine isIso_map_of_isZero C (k := biprod.inl ≫ β) (f := m₁) (g := m₃) ?_
      ((Triangle.isZero₃_iff_isIso₁ _ (C.map_distinguished _ hN)).2 hg)
    rwa [Functor.map_comp, ← Preadditive.neg_comp]
  obtain ⟨g₁, hg₁⟩ := h.exists_desc (biprod.inl ≫ β) (-η.app K₀)
  have hsr : (biprod.inl ≫ β) ≫ r₁ = u₀ := by
    rw [Category.assoc, hr₁, biprod.inl_fst_assoc]
  have hη := η.naturality
  simp only [Functor.id_map] at hη
  refine ⟨U₁, r₁, g₁, biprod.inl ≫ β, biprod.inr ≫ β, w, ?_, ?_, ?_, hsr, hg₁, ?_, ?_, hβ ▸ hT⟩
  · exact isIso_map_of_distTriang₃ A hT h₀ (biprod.lift_fst _ _) hr₁ hr₂ hr (h.isIso_map_fst K₀ L)
  · have h₂ : IsIso (C.map (biprod.inl ≫ β) ≫ C.map g₁) := by
      rw [← C.map_comp, hg₁, C.map_neg]
      exact isIso_neg _ (h.isIso_map_right K₀)
    exact IsIso.of_isIso_comp_left (C.map (biprod.inl ≫ β)) _
  · refine h.desc_unique (biprod.inl ≫ β) ?_
    rw [← Category.assoc, hsr, Preadditive.comp_neg, ← Category.assoc _ g₁, hg₁,
      Preadditive.neg_comp, neg_neg, hη]
  · rw [Category.assoc, hr₁, biprod.inr_fst_assoc, zero_comp]
  · refine h.desc_unique g₀ ?_
    have h₂ : (r₀ ≫ v₀) ≫ biprod.inl ≫ β + g₀ ≫ biprod.inr ≫ β = 0 := by
      rw [← biprod.lift_desc, ← hβ, h₁]
    rw [← Category.assoc, eq_neg_of_add_eq_zero_right h₂, Preadditive.neg_comp, Category.assoc,
      hg₁, Preadditive.comp_neg, neg_neg, Category.assoc, hη, ← Category.assoc, hrg,
      Preadditive.neg_comp, Preadditive.comp_neg, C.map_comp, Category.assoc]

end IsLocalisation

end StatementNotions.WebsterWilliamson
