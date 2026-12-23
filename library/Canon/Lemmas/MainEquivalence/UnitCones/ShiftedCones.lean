import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.MainEquivalence.CompactValues.IteratedFibre
import Canon.Lemmas.MainEquivalence.UnitCones.UnitCone

/-!
# Functors whose unit has shifts as cones

Let `H` have a right adjoint `G`, and let the unit `M ⟶ G (H M)` have a cone `Ω M`, naturally in
`M`, for an equivalence `Ω` that shifts each object.  Then the arrows `H M ⟶ H N` are the arrows
`G (H M) ⟶ Ω N`, so `H M` has a universal arrow to the value of a fibre of an endomorphism of `M`.

For a monoidal functor with the projection formula it is enough that the cone of the unit is a shift
of the unit object at the unit object.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_comp_of_cones`: the duality.
* `SatakeTheory.MainEquivalence.hasIteratedFibres_of_cones`: the universal arrows.
* `SatakeTheory.MainEquivalence.IsUnitCone.hasIteratedFibres`: monoidal functors.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D]
  [HasShift D ℤ] {H : C ⥤ D} [H.Additive] [H.CommShift ℤ]

/-- A functor that splits the first morphism of a distinguished triangle kills the last one. -/
theorem map_mor₃_eq_zero {M A K : C} {η : M ⟶ A} {g : A ⟶ K} {δ : K ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η g δ ∈ distTriang C) {r : H.obj A ⟶ H.obj M} (hr : H.map η ≫ r = 𝟙 _) :
    H.map δ = 0 := by
  have h : H.map (η⟦(1 : ℤ)⟧' ) ≫ (H.commShiftIso (1 : ℤ)).hom.app A ≫ r⟦(1 : ℤ)⟧' =
      (H.commShiftIso (1 : ℤ)).hom.app M := by
    rw [Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp, hr,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h₀ : δ ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  rw [← cancel_mono ((H.commShiftIso (1 : ℤ)).hom.app M), ← h, zero_comp, ← Category.assoc,
    ← H.map_comp, h₀, H.map_zero, zero_comp]

variable {G : D ⥤ C} (adj : H ⊣ G) {Ω S : C ⥤ C} [Ω.Full] {t : H ⋙ G ⟶ Ω} {δ : Ω ⟶ S}
  (hT : ∀ M, ∃ i : S.obj M ≅ M⟦(1 : ℤ)⟧,
    Triangle.mk (adj.unit.app M) (t.app M) (δ.app M ≫ i.hom) ∈ distTriang C)

omit [Preadditive D] [HasShift D ℤ] [H.Additive] [H.CommShift ℤ] [Ω.Full] in
include hT in
/-- The last morphism of the triangle of a pushed object vanishes. -/
theorem app_eq_zero_of_pushed {N : C} {P : D} (i : N ≅ G.obj P) : δ.app N = 0 := by
  obtain ⟨j, h⟩ := hT N
  have h₁ : adj.unit.app N ≫ G.map (H.map i.hom ≫ adj.counit.app P) ≫ i.inv = 𝟙 N := by simp
  have : Mono (adj.unit.app N) := ⟨fun a b hab => by
    simpa [h₁] using congrArg (· ≫ G.map (H.map i.hom ≫ adj.counit.app P) ≫ i.inv) hab⟩
  have h₀ : δ.app N ≫ j.hom = 0 := (Triangle.mor₃_eq_zero_iff_mono₁ _ h).2 this
  rw [← cancel_mono j.hom, zero_comp, h₀]

include hT in
/-- **Duality**: arrows between values of `H` are arrows to the cones of the unit. -/
theorem bijective_map_comp_of_cones {M M' N : C} {P : D} (e : Ω.obj N ≅ G.obj (H.obj M))
    (i : N ≅ G.obj P) (hH : ∀ f : M ⟶ M', H.map (Ω.map f) = 0 → H.map f = 0) :
    Function.Bijective fun g : H.obj M ⟶ H.obj M' => G.map g ≫ t.app M' := by
  have := adj.right_adjoint_additive
  obtain ⟨j, h⟩ := hT M
  obtain ⟨j', h'⟩ := hT M'
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.mk' (fun g : H.obj M ⟶ H.obj M' =>
    (G.map g ≫ t.app M' : G.obj (H.obj M) ⟶ Ω.obj M')) fun a b => by simp)).2 fun g hg => ?_,
    fun a => ?_⟩
  · change G.map g ≫ t.app M' = 0 at hg
    obtain ⟨f, hf⟩ : ∃ f : M ⟶ M', adj.unit.app M ≫ G.map g = f ≫ adj.unit.app M' :=
      Triangle.coyoneda_exact₂ _ h' _ ((Category.assoc _ _ _).trans
        ((congrArg _ hg).trans comp_zero))
    obtain rfl : g = H.map f := (adj.homEquiv _ _).injective (by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hf]
      exact adj.unit.naturality f)
    obtain ⟨s, hs⟩ : ∃ s : M⟦(1 : ℤ)⟧ ⟶ Ω.obj M', Ω.map f = (δ.app M ≫ j.hom) ≫ s :=
      Triangle.yoneda_exact₃ _ h (Ω.map f) ((t.naturality f).symm.trans hg)
    exact hH f (by rw [hs, H.map_comp, map_mor₃_eq_zero h (adj.left_triangle_components M),
      zero_comp])
  · change G.obj (H.obj M) ⟶ Ω.obj M' at a
    obtain ⟨b, hb⟩ := Ω.map_surjective (e.hom ≫ a)
    have ha : a ≫ δ.app M' = 0 := by
      rw [← cancel_epi e.hom, ← Category.assoc, ← hb, δ.naturality, app_eq_zero_of_pushed adj hT i,
        zero_comp, comp_zero]
    obtain ⟨u, hu⟩ : ∃ u : M ⟶ G.obj (H.obj M'), adj.unit.app M ≫ a = u ≫ t.app M' :=
      Triangle.coyoneda_exact₃ _ h' _ (by
        change (adj.unit.app M ≫ a) ≫ δ.app M' ≫ j'.hom = 0
        rw [Category.assoc, reassoc_of% ha, zero_comp, comp_zero])
    let g := (adj.homEquiv _ _).symm u
    have hg : adj.unit.app M ≫ G.map g = u :=
      (adj.homEquiv_unit _ _ g).symm.trans (Equiv.apply_symm_apply _ u)
    obtain ⟨v, hv⟩ : ∃ v : Ω.obj M ⟶ Ω.obj M', a - G.map g ≫ t.app M' = t.app M ≫ v :=
      Triangle.yoneda_exact₂ _ h _ (by
        change adj.unit.app M ≫ (a - G.map g ≫ t.app M') = 0
        rw [Preadditive.comp_sub, hu, ← hg, Category.assoc, sub_self])
    obtain ⟨f, rfl⟩ := Ω.map_surjective v
    refine ⟨g + H.map f, ?_⟩
    change G.map (g + H.map f) ≫ t.app M' = a
    rw [G.map_add, Preadditive.add_comp]
    exact (congrArg _ ((t.naturality f).trans hv.symm)).trans (by abel)

/-- A distinguished triangle can be moved along isomorphisms of its last two objects. -/
theorem exists_triangle_of_iso₂₃ {X Y Z Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (e : Y ≅ Y') (e' : Z ≅ Z') :
    ∃ (f' : X ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ distTriang C := by
  have h₁ : (f ≫ e.hom) ≫ e.inv = 𝟙 X ≫ f := by simp
  have h₂ : (e.inv ≫ g ≫ e'.hom) ≫ e'.inv = e.inv ≫ g := by simp
  have h₃ : (e'.inv ≫ h) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = e'.inv ≫ h := by simp
  exact ⟨f ≫ e.hom, e.inv ≫ g ≫ e'.hom, e'.inv ≫ h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl X) e.symm e'.symm h₁ h₂ h₃)⟩

include hT in
/-- **A functor whose unit has shifts as cones** has universal arrows from its values to those of
fibres of endomorphisms. -/
theorem hasIteratedFibres_of_cones [Ω.Faithful] {a : ℤ} (hΩ : ∀ M, Nonempty (Ω.obj M ≅ M⟦a⟧))
    (hH : ∀ {M M' : C} (f : M ⟶ M'), H.map (Ω.map f) = 0 → H.map f = 0) :
    HasIteratedFibres H [1 - a] := fun M => by
  let := adj.rightAdjointCommShift ℤ
  let N : C := (G.obj (H.obj M))⟦-a⟧
  obtain ⟨e₀⟩ := hΩ N
  let e : Ω.obj N ≅ G.obj (H.obj M) :=
    e₀ ≪≫ (shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)).app (G.obj (H.obj M))
  have hb (M' : C) := bijective_map_comp_of_cones adj hT (M' := M') e
    ((G.commShiftIso (-a)).app _).symm hH
  obtain ⟨η, hη⟩ := (hb N).2 e.inv
  refine ⟨N, η, fun Z => (Function.Bijective.of_comp_iff' (hb Z) _).1 ?_, ?_⟩
  · have h : ((fun g : H.obj M ⟶ H.obj Z => G.map g ≫ t.app Z) ∘ fun f : N ⟶ Z => η ≫ H.map f) =
        fun f => e.inv ≫ Ω.map f := funext fun f => by
      change G.map (η ≫ H.map f) ≫ t.app Z = _
      rw [G.map_comp, Category.assoc]
      exact (congrArg _ (t.naturality f)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Ω.map f) hη))
    rw [h]
    exact (e.symm.homFromEquiv (Z := Ω.obj Z)).symm.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful Ω).map_bijective N Z)
  · obtain ⟨i, h⟩ := hT M
    obtain ⟨e₁⟩ := hΩ M
    obtain ⟨p, φ, δ', h'⟩ := exists_triangle_of_iso₂₃ (X := N) (Y' := M) (Z' := M⟦1 - a⟧)
      (Triangle.shift_distinguished _ (rot_of_distTriang _ h) (-a))
      ((shiftFunctor C (-a)).mapIso e₁ ≪≫ (shiftFunctorCompIsoId C a (-a) (add_neg_cancel a)).app M)
      ((shiftFunctorAdd' C 1 (-a) (1 - a) (sub_eq_add_neg 1 a).symm).app M).symm
    exact .fibre (.of_iso (Iso.refl M)) h'

end

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {H : C ⥤ D} {G : D ⥤ C} [H.Monoidal] (adj : H ⊣ G)

/-- The unit of an adjunction with monoidal left adjoint, in terms of that at the unit. -/
theorem unit_comp_projectionMap (M : C) :
    (ρ_ M).inv ≫ M ◁ adj.homEquiv _ _ (η H) ≫ adj.projectionMap M (𝟙_ D) ≫
      G.map (ρ_ (H.obj M)).hom = adj.unit.app M := by
  have h : H.map (adj.homEquiv _ _ (η H)) ≫ adj.counit.app (𝟙_ D) = η H :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h' := congrArg (· ≫ (ρ_ (H.obj M)).hom) (oplax_right_unitality (F := H) M)
  simp only [Category.assoc, Iso.inv_hom_id] at h'
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [← Category.assoc, ← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_symm_comp_projectionMap, H.map_comp, Category.assoc, Category.assoc,
    Category.assoc, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    ← h', ← adj.homEquiv_id, Equiv.symm_apply_apply]

/-- Tensoring with an object and then with its inverse. -/
def tensorInverse {K L : C} (e : K ⊗ L ≅ 𝟙_ C) : 𝟭 C ≅ tensorRight K ⋙ tensorRight L :=
  (rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor K L

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]

omit [Pretriangulated C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ M : C, (tensorLeft M).IsTriangulated] [Preadditive C] in
/-- Shifts of the unit are inverse to each other. -/
theorem nonempty_shift_unit_tensor {a b : ℤ} (h : a + b = 0) :
    Nonempty ((𝟙_ C)⟦a⟧ ⊗ (𝟙_ C)⟦b⟧ ≅ 𝟙_ C) :=
  ⟨((tensorLeft ((𝟙_ C)⟦a⟧)).commShiftIso b).app (𝟙_ C) ≪≫
    (shiftFunctor C b).mapIso (ρ_ ((𝟙_ C)⟦a⟧)) ≪≫ (shiftFunctorCompIsoId C a b h).app (𝟙_ C)⟩

variable [Preadditive D] [HasShift D ℤ] [MonoidalPreadditive D] [H.Additive] [H.CommShift ℤ]

/-- The universal arrows of a monoidal functor, from a triangle of the unit. -/
theorem hasIteratedFibres_of_unit [∀ M, IsIso (adj.projectionMap M (𝟙_ D))] {a : ℤ}
    {g : G.obj (𝟙_ D) ⟶ (𝟙_ C)⟦a⟧} {d : (𝟙_ C)⟦a⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.homEquiv _ _ (η H)) g d ∈ distTriang C) :
    HasIteratedFibres H [1 - a] := by
  let K := (𝟙_ C)⟦a⟧
  obtain ⟨e⟩ := nonempty_shift_unit_tensor (C := C) (add_neg_cancel a)
  obtain ⟨e'⟩ := nonempty_shift_unit_tensor (C := C) (neg_add_cancel a)
  have : (tensorRight K).IsEquivalence := (CategoryTheory.Equivalence.mk _ _ (tensorInverse e)
    (tensorInverse e').symm).isEquivalence_functor
  have : ∀ M, IsIso ((adj.projectionNatTrans (𝟙_ D)).app M) := fun M =>
    inferInstanceAs (IsIso (adj.projectionMap M (𝟙_ D)))
  have := NatIso.isIso_of_isIso_app (adj.projectionNatTrans (𝟙_ D))
  let j : tensorRight (G.obj (𝟙_ D)) ≅ H ⋙ G := asIso (adj.projectionNatTrans (𝟙_ D)) ≪≫
    Functor.isoWhiskerLeft H (Functor.isoWhiskerRight (rightUnitorNatIso D) G)
  refine hasIteratedFibres_of_cones adj (Ω := tensorRight K) (S := tensorRight ((𝟙_ C)⟦(1 : ℤ)⟧))
    (t := j.inv ≫ (tensoringRight C).map g) (δ := (tensoringRight C).map d) (fun M => ?_)
    (fun M => ⟨((tensorLeft M).commShiftIso a).app (𝟙_ C) ≪≫ (shiftFunctor C a).mapIso (ρ_ M)⟩)
    fun {M M'} f hf => ?_
  · let i : M ⊗ (𝟙_ C)⟦(1 : ℤ)⟧ ≅ M⟦(1 : ℤ)⟧ :=
      ((tensorLeft M).commShiftIso (1 : ℤ)).app (𝟙_ C) ≪≫ (shiftFunctor C (1 : ℤ)).mapIso (ρ_ M)
    refine ⟨i, isomorphic_distinguished _ ((tensorLeft M).map_distinguished _ hT) _ ?_⟩
    have h₁ : adj.unit.app M ≫ j.inv.app M = (ρ_ M).inv ≫ M ◁ adj.homEquiv _ _ (η H) := by
      rw [← unit_comp_projectionMap, Category.assoc, Category.assoc]
      exact congrArg _ ((congrArg _ (j.hom_inv_id_app M)).trans (Category.comp_id _))
    have h₃ : (M ◁ d ≫ i.hom) ≫ (ρ_ M).inv⟦(1 : ℤ)⟧' =
        M ◁ d ≫ ((tensorLeft M).commShiftIso (1 : ℤ)).hom.app (𝟙_ C) := by
      simp [i, ← Functor.map_comp]
    exact Triangle.isoMk _ _ (ρ_ M).symm (j.symm.app M) (Iso.refl _) h₁ (Category.comp_id _)
      (h₃.trans (Category.id_comp _).symm)
  · have h : H.map ((f ▷ K) ▷ (𝟙_ C)⟦-a⟧) = 0 := by
      rw [Functor.Monoidal.map_whiskerRight, show H.map (f ▷ K) = 0 from hf]
      simp
    have h' := congrArg H.map ((tensorInverse e).hom.naturality f)
    rw [H.map_comp, H.map_comp] at h'
    rw [← cancel_mono (H.map ((tensorInverse e).hom.app M')), zero_comp]
    exact h'.trans ((congrArg _ h).trans comp_zero)

/-- **A monoidal functor with a shift of the unit object as cone** has universal arrows from its
values to those of fibres of endomorphisms. -/
theorem IsUnitCone.hasIteratedFibres [∀ M, IsIso (adj.projectionMap M (𝟙_ D))] {a : ℤ}
    (h : IsUnitCone H (𝟙_ C) ((𝟙_ C)⟦a⟧)) : HasIteratedFibres H [1 - a] := by
  obtain ⟨A, ε₀, u, g, d, hε, hu, hT⟩ := h
  let i : A ⟶ G.obj (𝟙_ D) := adj.homEquiv _ _ (ε₀ ≫ η H)
  have hi : IsIso i := by
    refine isIso_iff_yoneda_map_bijective i |>.2 fun N => ?_
    have : (fun f : N ⟶ A => f ≫ i) = adj.homEquiv N (𝟙_ D) ∘
        (fun f => f ≫ η H) ∘ fun f => H.map f ≫ ε₀ := by
      ext f
      simp [i, adj.homEquiv_naturality_left]
    rw [this]
    exact (adj.homEquiv N _).bijective.comp
      (((Functor.Monoidal.εIso H).symm.homToEquiv (Z := H.obj N)).bijective.comp (hε N))
  have h₁ : adj.homEquiv _ _ (η H) = u ≫ i := by
    rw [← adj.homEquiv_naturality_left, ← Category.assoc, hu, Category.id_comp]
  refine hasIteratedFibres_of_unit adj (g := inv i ≫ g) (d := d) (isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (asIso i).symm (Iso.refl _) ?_ (Category.comp_id _)
      ((congrArg _ ((shiftFunctor C (1 : ℤ)).map_id _)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm))))
  have h₂ : (u ≫ i) ≫ inv i = 𝟙 _ ≫ u := by simp
  rw [h₁]
  exact h₂

end Monoidal

end SatakeTheory.MainEquivalence
