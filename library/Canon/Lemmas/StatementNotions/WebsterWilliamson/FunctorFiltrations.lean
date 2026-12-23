import Canon.Lemmas.CategoryTheory.Triangulated.OrthogonalCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationSteps

/-!
# Filtrations and functors

Let a functor to a pretriangulated category begin with a zero object. It consists of the steps of a
filtration, if there are no maps of degree `-1` from its values to the cones of its maps. This
filtration is unique. The octahedral axiom is not needed.

## Main results

* `WebsterWilliamson.SpectralObject.exists_steps_iso`: existence of the filtration.
* `WebsterWilliamson.SpectralObject.existsUnique_hom`: maps of the steps extend to the filtrations.
* `WebsterWilliamson.SpectralObject.exists_steps_iso_of_trW`: finite filtrations by objects without
  maps of degree `-1`.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section

variable {ι : Type*} [Preorder ι] [OrderBot ι]

/-- A functor that begins with a zero object consists of the steps of a filtration, if there are no
maps of degree `-1` from its values to the cones of its maps. -/
theorem exists_steps_iso (T : ι ⥤ C) (h₀ : IsZero (T.obj ⊥))
    (h : ∀ ⦃i j : ι⦄ (f : i ⟶ j) ⦃Z : C⦄ ⦃p : T.obj j ⟶ Z⦄ ⦃w : Z ⟶ (T.obj i)⟦(1 : ℤ)⟧⦄,
      Triangle.mk (T.map f) p w ∈ distTriang C → ∀ (k : ι) (g : (T.obj k)⟦(1 : ℤ)⟧ ⟶ Z), g = 0) :
    ∃ W : SpectralObject C ι, Nonempty (steps W ≅ T) := by
  have h₁ (D : ComposableArrows ι 1) := distinguished_cocone_triangle (T.map (D.map' 0 1))
  choose Z p w hT using h₁
  have eq {D D' : ComposableArrows ι 1} {x y : Z D ⟶ Z D'} (hxy : p D ≫ x = p D ≫ y) : x = y := by
    obtain ⟨g, hg⟩ : ∃ g : (T.obj (D.obj 0))⟦(1 : ℤ)⟧ ⟶ Z D', x - y = w D ≫ g :=
      Triangle.yoneda_exact₃ _ (hT D) _ (by
        change p D ≫ (x - y) = 0
        rw [Preadditive.comp_sub, hxy, sub_self])
    rwa [h _ (hT D') _ g, comp_zero, sub_eq_zero] at hg
  have h₂ {D D' : ComposableArrows ι 1} (φ : D ⟶ D') : ∃ m : Z D ⟶ Z D',
      p D ≫ m = T.map (φ.app 1) ≫ p D' ∧ w D ≫ (T.map (φ.app 0))⟦(1 : ℤ)⟧' = m ≫ w D' :=
    complete_distinguished_triangle_morphism _ _ (hT D) (hT D') (T.map (φ.app 0)) (T.map (φ.app 1))
      ((T.map_comp _ _).symm.trans ((congrArg T.map (Subsingleton.elim _ _)).trans
        (T.map_comp _ _)))
  choose m hm hm' using @h₂
  have comm {X X' Z₁ Z₁' Z₂ Z₂' : C} {x : X ⟶ X'} {p : X ⟶ Z₁} {p' : X' ⟶ Z₁'}
      {w : Z₂ ⟶ X⟦(1 : ℤ)⟧} {w' : Z₂' ⟶ X'⟦(1 : ℤ)⟧} {m₁ : Z₁ ⟶ Z₁'} {m₂ : Z₂ ⟶ Z₂'}
      (h₁ : p ≫ m₁ = x ≫ p') (h₂ : w ≫ x⟦(1 : ℤ)⟧' = m₂ ≫ w') :
      m₂ ≫ w' ≫ p'⟦(1 : ℤ)⟧' = (w ≫ (shiftFunctor C (1 : ℤ)).map p) ≫ m₁⟦(1 : ℤ)⟧' := by
    rw [← reassoc_of% h₂, ← Functor.map_comp, ← h₁, Functor.map_comp, Category.assoc]
  let W : SpectralObject C ι :=
    { ω₁ :=
        { obj := Z
          map := m
          map_id D := eq (by rw [hm, NatTrans.id_app, T.map_id, Category.id_comp, Category.comp_id])
          map_comp φ ψ := eq (by
            rw [hm, reassoc_of% (hm φ), hm, NatTrans.comp_app, T.map_comp, Category.assoc]) }
      δ' :=
        { app D := w ((functorArrows ι 1 2 2).obj D) ≫ (p ((functorArrows ι 0 1 2).obj D))⟦(1 : ℤ)⟧'
          naturality D D' φ :=
            comm (hm ((functorArrows ι 0 1 2).map φ)) (hm' ((functorArrows ι 1 2 2).map φ)) }
      distinguished' D := by
        let α := (mapFunctorArrows ι 0 1 0 2 2).app D
        let β := (mapFunctorArrows ι 0 2 1 2 2).app D
        have h₁ (i : ι) (f : i ⟶ i) : T.map f = 𝟙 _ :=
          (congrArg T.map (Subsingleton.elim _ _)).trans (T.map_id i)
        have h₃ : T.map (D.map' 0 1) ≫ T.map (D.map' 1 2) = T.map (D.map' 0 2) :=
          (T.map_comp _ _).symm.trans (congrArg T.map (Subsingleton.elim _ _))
        have h₁₃ := hT ((functorArrows ι 0 2 2).obj D)
        refine distinguished_of_comp (hT ((functorArrows ι 0 1 2).obj D))
          (hT ((functorArrows ι 1 2 2).obj D)) (h₃ ▸ h₁₃) (hm α) ((hm' α).symm.trans ?_)
            ((hm β).trans ?_) (hm' β) (h _ (hT _) _) (h _ (hT _) _)
        · exact ((congrArg (w _ ≫ (shiftFunctor C (1 : ℤ)).map ·) (h₁ _ _)).trans
            ((congrArg (w _ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans (Category.comp_id _)))
        · exact (congrArg (· ≫ _) (h₁ _ _)).trans (Category.id_comp _) }
  let D (i : ι) : ComposableArrows ι 1 := mk₁ (homOfLE (bot_le : ⊥ ≤ i))
  have hD (i : ι) : IsIso (p (D i)) := (Triangle.isZero₁_iff_isIso₂ _ (hT (D i))).1 h₀
  let e : T ≅ steps W := NatIso.ofComponents (fun i ↦ @asIso _ _ _ _ (p (D i)) (hD i)) fun {i j} f ↦
    (hm (homMk₁ (𝟙 _) f : D i ⟶ D j)).symm
  exact ⟨W, ⟨e.symm⟩⟩

/-- A step of a filtration. -/
abbrev step (i : ι) : ComposableArrows ι 1 := mk₁ (homOfLE (bot_le : ⊥ ≤ i))

/-- The map from a step to its quotient by a smaller one. -/
def fromStep (D : ComposableArrows ι 1) : step (D.obj 1) ⟶ D := homMk₁ (homOfLE bot_le) (𝟙 _)

/-- A map of the steps of two filtrations extends to the filtrations in exactly one way, if there
are no maps of degree `-1` from the steps of the first filtration to later quotients of the second
one. -/
theorem existsUnique_hom {W W' : SpectralObject C ι}
    (h : ∀ ⦃i j k : ι⦄, i ≤ j → ∀ (h : j ≤ k)
      (f : (W.quotient (bot_le : ⊥ ≤ i))⟦(1 : ℤ)⟧ ⟶ W'.quotient h), f = 0)
    (φ : steps W ⟶ steps W') : ∃! ψ : W ⟶ W', ∀ i, ψ.hom.app (step i) = φ.app i := by
  have hW (W : SpectralObject C ι) {D D' : ComposableArrows ι 1} (a b : D ⟶ D') :
      W.ω₁.map a = W.ω₁.map b :=
    congrArg W.ω₁.map (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))
  let u (i : ι) : W.ω₁.obj (step i) ⟶ W'.ω₁.obj (step i) := φ.app i
  have hu {i j : ι} (c : step i ⟶ step j) : W.ω₁.map c ≫ u j = u i ≫ W'.ω₁.map c := by
    rw [hW W c (homMk₁ (𝟙 _) (c.app 1)), hW W' c (homMk₁ (𝟙 _) (c.app 1))]
    exact φ.naturality (c.app 1)
  have eq {D D' : ComposableArrows ι 1} (c : D ⟶ D') {a b : W.ω₁.obj D ⟶ W'.ω₁.obj D'}
      (hab : W.ω₁.map (fromStep D) ≫ a = W.ω₁.map (fromStep D) ≫ b) : a = b := by
    obtain ⟨i, j, f, rfl⟩ := mk₁_surjective D
    obtain ⟨k, l, f', rfl⟩ := mk₁_surjective D'
    refine sub_eq_zero.1 ?_
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (W.triangle_distinguished (homOfLE bot_le) f) (a - b)
      (by
        change W.ω₁.map (fromStep (mk₁ f)) ≫ (a - b) = 0
        rw [Preadditive.comp_sub, hab, sub_self])
    exact hg.trans ((congrArg (_ ≫ ·) (h (c.app 0).le f'.le g)).trans comp_zero)
  -- the maps of the quotients
  have h₁ {i j : ι} (f : i ⟶ j) : ∃ v : W.ω₁.obj (mk₁ f) ⟶ W'.ω₁.obj (mk₁ f),
      W.ω₁.map (fromStep (mk₁ f)) ≫ v = u j ≫ W'.ω₁.map (fromStep (mk₁ f)) ∧
        W.δ (homOfLE bot_le) f ≫ (u i)⟦(1 : ℤ)⟧' = v ≫ W'.δ (homOfLE bot_le) f :=
    complete_distinguished_triangle_morphism _ _ (W.triangle_distinguished (homOfLE bot_le) f)
      (W'.triangle_distinguished (homOfLE bot_le) f) (u i) (u j) (φ.naturality f)
  have h₂ (D : ComposableArrows ι 1) : ∃ v : W.ω₁.obj D ⟶ W'.ω₁.obj D,
      W.ω₁.map (fromStep D) ≫ v = u (D.obj 1) ≫ W'.ω₁.map (fromStep D) := by
    obtain ⟨i, j, f, rfl⟩ := mk₁_surjective D
    exact (h₁ f).imp fun _ ↦ And.left
  choose v hv using h₂
  have hv' {i j : ι} (f : i ⟶ j) :
      W.δ (homOfLE bot_le) f ≫ (u i)⟦(1 : ℤ)⟧' = v (mk₁ f) ≫ W'.δ (homOfLE bot_le) f := by
    obtain ⟨x, hx, hx'⟩ := h₁ f
    rw [hx', eq (𝟙 _) (hx.trans (hv (mk₁ f)).symm)]
  have hδ {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) :
      W.δ f g ≫ (v (mk₁ f))⟦(1 : ℤ)⟧' = v (mk₁ g) ≫ W'.δ f g := by
    let a : step j ⟶ mk₁ f := fromStep (mk₁ f)
    have ha : W.ω₁.map a ≫ v (mk₁ f) = u j ≫ W'.ω₁.map a := hv (mk₁ f)
    have key (W : SpectralObject C ι) := δ_naturality W (homOfLE bot_le) g f g a (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at key
    rw [key, key, Category.assoc, ← Functor.map_comp, ha, Functor.map_comp, reassoc_of% (hv' g)]
  refine ⟨⟨⟨v, fun D D' c ↦ eq c ?_⟩, hδ⟩, fun i ↦ ?_, fun ψ hψ ↦ SpectralObject.hom_ext
    (NatTrans.ext (funext fun D ↦ eq (𝟙 D) ?_))⟩
  · let s : step (D.obj 1) ⟶ step (D'.obj 1) := homMk₁ (𝟙 _) (c.app 1)
    rw [reassoc_of% (hv D), ← Functor.map_comp_assoc, ← Functor.map_comp,
      hW W (fromStep D ≫ c) (s ≫ fromStep D'), hW W' (fromStep D ≫ c) (s ≫ fromStep D'),
      Functor.map_comp_assoc, hv, reassoc_of% (hu s), Functor.map_comp]
  · have h₃ (c : step i ⟶ step i) : W.ω₁.map c ≫ v (step i) = u i ≫ W'.ω₁.map c := by
      rw [hW W c (fromStep (step i)), hW W' c (fromStep (step i))]
      exact hv (step i)
    simpa using h₃ (𝟙 _)
  · rw [ψ.hom.naturality, hψ]
    exact (hv D).symm

/-- The quotient of two steps is the cone of the map between them. -/
theorem trW_map_iff (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] {W : SpectralObject C ι}
    {T : ι ⥤ C} (e : steps W ≅ T) {i j : ι} (h : i ≤ j) :
    P.trW (T.map (homOfLE h)) ↔ P (W.quotient h) :=
  (P.trW.arrow_mk_iso_iff (Arrow.isoMk (e.app i) (e.app j) (e.hom.naturality _).symm)).symm.trans
    (P.trW_iff_of_distinguished _ (W.triangle_distinguished (homOfLE bot_le) (homOfLE h)))

/-- The quotient of two steps vanishes if and only if the map between them is an isomorphism. -/
theorem isZero_quotient_iff {W : SpectralObject C ι} {T : ι ⥤ C} (e : steps W ≅ T) {i j : ι}
    (h : i ≤ j) : IsZero (W.quotient h) ↔ IsIso (T.map (homOfLE h)) :=
  (Triangle.isZero₃_iff_isIso₁ _ (W.triangle_distinguished (homOfLE bot_le) (homOfLE h))).trans
    (NatIso.isIso_map_iff e _)

/-- Two filtrations with isomorphic steps are isomorphic in exactly one way, if there are no maps of
degree `-1` between the quotients of the steps. -/
theorem existsUnique_iso {P : ObjectProperty C}
    (hP : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X⟦(1 : ℤ)⟧ ⟶ Y, f = 0) {W W' : SpectralObject C ι}
    (hW : ∀ ⦃i j : ι⦄ (h : i ≤ j), P (W.quotient h))
    (hW' : ∀ ⦃i j : ι⦄ (h : i ≤ j), P (W'.quotient h)) (φ : steps W ≅ steps W') :
    ∃! ψ : W ≅ W', ∀ i, ψ.hom.hom.app (step i) = φ.hom.app i := by
  obtain ⟨ψ, hψ, hψ'⟩ := existsUnique_hom (fun _ _ _ _ h ↦ hP (hW _) (hW' h)) φ.hom
  obtain ⟨χ, hχ, -⟩ := existsUnique_hom (fun _ _ _ _ h ↦ hP (hW' _) (hW h)) φ.inv
  have h₁ : ψ ≫ χ = 𝟙 W := (existsUnique_hom (fun _ _ _ _ h ↦ hP (hW _) (hW h)) (𝟙 _)).unique
    (fun i ↦ (congrArg₂ (· ≫ ·) (hψ i) (hχ i)).trans (φ.hom_inv_id_app i)) fun _ ↦ rfl
  have h₂ : χ ≫ ψ = 𝟙 W' := (existsUnique_hom (fun _ _ _ _ h ↦ hP (hW' _) (hW' h)) (𝟙 _)).unique
    (fun i ↦ (congrArg₂ (· ≫ ·) (hχ i) (hψ i)).trans (φ.inv_hom_id_app i)) fun _ ↦ rfl
  exact ⟨⟨ψ, χ, h₁, h₂⟩, hψ, fun e he ↦ Iso.ext (hψ' _ he)⟩

end

/-- A functor consists of the steps of a finite filtration with a property `P`, if the steps and the
cones of successive steps have it, and there are no maps of degree `-1` between objects with `P`. -/
theorem exists_steps_iso_of_trW {P : ObjectProperty C} [P.IsTriangulatedClosed₂]
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (hP : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X⟦(1 : ℤ)⟧ ⟶ Y, f = 0) {T : EInt ⥤ C}
    (hT : ∀ i, P (T.obj i)) (h₀ : IsZero (T.obj ⊥)) {b : ℤ}
    (hb : ∀ i ≥ b, IsIso (T.map (homOfLE (le_top : (i : EInt) ≤ ⊤))))
    (h : ∀ i : ℤ, P.trW (T.map (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt i).le)))) :
    ∃ W : SpectralObject C EInt,
      Nonempty (steps W ≅ T) ∧ ∀ ⦃i j⦄ (h : i ≤ j), P (W.quotient h) := by
  have comp {i j k : EInt} (f : i ⟶ j) (g : j ⟶ k) (hf : P.trW (T.map f)) (hg : P.trW (T.map g)) :
      P.trW (T.map (f ≫ g)) :=
    T.map_comp f g ▸ trW_comp (fun _ ↦ hP (hT i)) (fun _ ↦ hP (hT j)) hf hg
  have self {i : EInt} (f : i ⟶ i) : P.trW (T.map f) := by
    rw [Subsingleton.elim f (𝟙 i), T.map_id]
    exact P.trW_of_isIso _
  have hZ {m n : ℤ} (hmn : m ≤ n) :
      P.trW (T.map (homOfLE (WithBotTop.coe_le_coe.2 hmn : (m : EInt) ≤ n))) := by
    induction n, hmn using Int.leInduction with
    | base => exact self _
    | succ n hmn ih =>
      refine comp _ (homOfLE (WithBotTop.coe_le_coe.2 (by lia))) ih ?_
      have key {k : ℤ} (hk : k = n + 1 - 1) (hk' : (k : EInt) ≤ (n + 1 : ℤ)) :
          P.trW (T.map (homOfLE hk')) := by
        subst hk
        exact h (n + 1)
      exact key (by lia) _
  have h₁ {i j : EInt} (f : i ⟶ j) : P.trW (T.map f) := by
    induction i using WithBotTop.rec with
    | bot =>
      obtain ⟨Z, p, w, hZ⟩ := distinguished_cocone_triangle (T.map f)
      have := (Triangle.isZero₁_iff_isIso₂ _ hZ).1 h₀
      exact ⟨Z, p, w, hZ, P.prop_of_iso (@asIso _ _ _ _ p this) (hT j)⟩
    | coe m =>
      induction j using WithBotTop.rec with
      | bot => exact absurd f.le (by simp)
      | coe n => exact hZ (WithBotTop.coe_le_coe.1 f.le)
      | top =>
        have := hb _ (le_max_right m b)
        exact comp (homOfLE (WithBotTop.coe_le_coe.2 (le_max_left m b))) (homOfLE le_top)
          (hZ (le_max_left m b)) (P.trW_of_isIso _)
    | top =>
      obtain rfl := top_le_iff.1 f.le
      exact self f
  obtain ⟨W, ⟨e⟩⟩ := exists_steps_iso T h₀ fun i j f Z p w hZ k ↦
    hP (hT k) ((P.trW_iff_of_distinguished _ hZ).1 (h₁ f))
  exact ⟨W, ⟨e⟩, fun i j hij ↦ (trW_map_iff P e hij).1 (h₁ _)⟩

end WebsterWilliamson.SpectralObject
