/-
The induced modules give all modules over the functions on the group.
-/
import Canon.Lemmas.Published5.InductionAdjunction
import Canon.Lemmas.Published5.MonoidalComp
import Canon.Lemmas.TensorCat.Gauging.UnitMultiple
import Canon.Published5.InducedModule

/-!
# Induced modules give an equivalence of categories

Let a finite group `G` act on an idempotent complete linear monoidal category `C` by linear
functors. Sending an object of `C` to the module that it induces over the functions on `G` is an
equivalence of `C` with the modules in the category of equivariant objects: the functions that are
`1` at one element and `0` elsewhere split such a module into the translates of one summand.

* `Published5.IsRepCentralFunctor.act`: a function on the group as an endomorphism of a module.
* `Published5.IsRepCentralFunctor.full_inducedModule`, `faithful_inducedModule` and
  `essSurj_inducedModule`: the functor of induced modules is full, faithful and essentially
  surjective.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.Gauging
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [Finite G]

variable (e) in
/-- A function on the group as an endomorphism of the object under a module. -/
def act (M : Mod (Equivariant T) Φ.regularAlgebra.X) (f : G → k) : M.X.obj ⟶ M.X.obj :=
  (λ_ M.X.obj).inv ≫ point e f ▷ M.X.obj ≫ (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1

include h

/-- The unit of the algebra of functions is the constant function with value one. -/
theorem one_eq_point : (MonObj.one (X := Φ.regularAlgebra.X)).1 = point e 1 := by
  have h1 := h.isRepEmbeddingVia.1 _ _ (MonObj.one (X := (Rep.FinDim.regularAlgebraMon k G).X))
    (1 : k)
  rw [h.isRepEmbeddingVia.2.2.2.1] at h1
  exact h1.symm

/-- The product of the algebra of functions is the pointwise product. -/
theorem point_mul_point (f f' : G → k) : (λ_ (𝟙_ C)).inv ≫ (point (Φ := Φ) e f ⊗ₘ point e f') ≫
    (MonObj.mul (X := Φ.regularAlgebra.X)).1 = point e (f * f') := by
  have h1 (x y : (Rep.FinDim.regularAlgebraMon k G).X.obj.V) := h.isRepEmbeddingVia.1 _ _
    (MonObj.mul (X := (Rep.FinDim.regularAlgebraMon k G).X)) (x ⊗ₜ[k] y)
  simp only [h.isRepEmbeddingVia.2.2.2.2, Category.assoc] at h1
  exact (h1 f f').symm

/-- The constant function with value one acts as the identity. -/
theorem act_one (M : Mod (Equivariant T) Φ.regularAlgebra.X) : act e M 1 = 𝟙 _ := by
  have h1 : (MonObj.one (X := Φ.regularAlgebra.X)).1 ▷ M.X.obj ≫
      (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 = (λ_ M.X.obj).hom :=
    congrArg (fun f => f.1) (ModObj.one_smul (M := Φ.regularAlgebra.X) M.X)
  rw [act, ← one_eq_point h, h1, Iso.inv_hom_id]

/-- The actions of two functions compose to the action of their product. -/
theorem act_comp_act (M : Mod (Equivariant T) Φ.regularAlgebra.X) (f f' : G → k) :
    act e M f ≫ act e M f' = act e M (f * f') := by
  have h1 : (MonObj.mul (X := Φ.regularAlgebra.X)).1 ▷ M.X.obj ≫
      (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 = (α_ _ _ _).hom ≫
        Φ.regularAlgebra.X.obj ◁ (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 ≫
          (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 :=
    congrArg (fun f => f.1) (ModObj.mul_smul (M := Φ.regularAlgebra.X) M.X)
  rw [mul_comm, act, act, act, ← point_mul_point h, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, h1, MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, associator_naturality_left_assoc, ← whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc]
  simp

/-- The structure isomorphisms of a module carry the action of a function to the action of the
translated function. -/
theorem map_act (M : Mod (Equivariant T) Φ.regularAlgebra.X) (a : G) (f : G → k) :
    (T.F a).map (act e M f) ≫ (M.X.u a).hom = (M.X.u a).hom ≫ act e M fun t => f (a⁻¹ * t) := by
  have h1 : (T.F a).map (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 ≫ (M.X.u a).hom =
      (δ (T.F a) _ _ ≫ ((Φ.regularAlgebra.X.u a).hom ⊗ₘ (M.X.u a).hom)) ≫
        (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 :=
    (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).2 a
  have h2 : (T.F a).map (point (Φ := Φ) e f) ≫ (Φ.regularAlgebra.X.u a).hom =
      η (T.F a) ≫ point e fun t => f (a⁻¹ * t) := by
    rw [← cancel_epi (ε (T.F a)), ε_η_assoc]
    exact h.isRepEmbeddingVia.2.2.1 (Rep.FinDim.regularAlgebraMon k G).X a f
  have h3 : (T.F a).map (λ_ M.X.obj).inv ≫ δ (T.F a) (𝟙_ C) M.X.obj ≫ η (T.F a) ▷ _ =
      (λ_ ((T.F a).obj M.X.obj)).inv := (Functor.OplaxMonoidal.left_unitality (T.F a) _).symm
  rw [act, act, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h1,
    Category.assoc, ← δ_natural_left_assoc, whiskerRight_comp_tensorHom_assoc, h2,
    MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
    reassoc_of% h3, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

omit h in
/-- Morphisms of modules commute with the actions of the functions. -/
theorem comp_act {M N : Mod (Equivariant T) Φ.regularAlgebra.X} (φ : M ⟶ N) (f : G → k) :
    φ.hom.1 ≫ act e N f = act e M f ≫ φ.hom.1 := by
  have h1 : (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 ≫ φ.hom.1 =
      Φ.regularAlgebra.X.obj ◁ φ.hom.1 ≫ (ModObj.smul (M := Φ.regularAlgebra.X) (X := N.X)).1 :=
    congrArg (fun f => f.1) (IsModHom.smul_hom (A := Φ.regularAlgebra.X) (f := φ.hom))
  rw [act, act, Category.assoc, Category.assoc, h1, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- A morphism of equivariant objects that commutes with the actions of the functions is a morphism
of modules. -/
theorem smul_comp_of_act {M N : Mod (Equivariant T) Φ.regularAlgebra.X} (φ : M.X ⟶ N.X)
    (hφ : ∀ f, φ.1 ≫ act e N f = act e M f ≫ φ.1) :
    ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X) ≫ φ =
      Φ.regularAlgebra.X ◁ φ ≫ ModObj.smul (M := Φ.regularAlgebra.X) (X := N.X) :=
  Equivariant.hom_ext ((isUnitMultiple h.isRepEmbeddingVia _).map_hom_ext
    (tensorRight M.X.obj) fun f => by
    change point e f ▷ M.X.obj ≫ (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1 ≫ φ.1 =
      point e f ▷ M.X.obj ≫ Φ.regularAlgebra.X.obj ◁ φ.1 ≫
        (ModObj.smul (M := Φ.regularAlgebra.X) (X := N.X)).1
    have h1 : φ.1 ≫ (λ_ N.X.obj).inv ≫ point e f ▷ N.X.obj ≫
          (ModObj.smul (M := Φ.regularAlgebra.X) (X := N.X)).1 =
        ((λ_ M.X.obj).inv ≫ point e f ▷ M.X.obj ≫
          (ModObj.smul (M := Φ.regularAlgebra.X) (X := M.X)).1) ≫ φ.1 := hφ f
    rw [leftUnitor_inv_naturality_assoc, Category.assoc, Category.assoc, cancel_epi,
      whisker_exchange_assoc] at h1
    exact h1.symm)

omit h [MonoidalLinear k C] in
/-- The action of a sum of functions. -/
theorem act_sum (M : Mod (Equivariant T) Φ.regularAlgebra.X) {J : Type*} (s : Finset J)
    (f : J → G → k) : act e M (∑ j ∈ s, f j) = ∑ j ∈ s, act e M (f j) := by
  simp [act, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]

omit h in
/-- The action of a multiple of a function. -/
theorem act_smul (M : Mod (Equivariant T) Φ.regularAlgebra.X) (c : k) (f : G → k) :
    act e M (c • f) = c • act e M f := by
  simp [act]

variable [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]

/-- A function `f` acts on the summand `T_g X` of the module induced by `X` as multiplication by
`f g`. -/
theorem act_inducedModule_π (X : C) (f : G → k) (g : G) :
    act e (h.inducedModule.obj X) f ≫ biproduct.π (fun g => (T.F g).obj X) g =
      f g • biproduct.π (fun g => (T.F g).obj X) g := by
  change ((λ_ _).inv ≫ point e f ▷ _ ≫ h.smul X) ≫ _ = _
  rw [Category.assoc, Category.assoc, smul_π, whiskerRight_comp_tensorHom_assoc, point_eval]
  simp [MonoidalCategory.tensorHom_def]

open Classical in
/-- The function that is `1` at `g` and `0` elsewhere acts on an induced module as the projection to
the summand of `g`. -/
theorem act_inducedModule_single (X : C) (g : G) :
    act e (h.inducedModule.obj X) (Pi.single g 1) =
      biproduct.π (fun g => (T.F g).obj X) g ≫ biproduct.ι (fun g => (T.F g).obj X) g :=
  biproduct.hom_ext _ _ fun g' => by
    refine (h.act_inducedModule_π X _ g').trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    by_cases hg : g = g'
    · subst hg
      rw [biproduct.ι_π_self, Pi.single_eq_same, one_smul]
      exact (Category.comp_id _).symm
    · rw [biproduct.ι_π_ne _ hg, Pi.single_eq_of_ne' hg, zero_smul]
      exact comp_zero.symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The functor of induced modules is faithful. -/
theorem faithful_inducedModule : h.inducedModule.Faithful := ⟨fun {X Y f f'} hf => by
  have h1 : (biproduct.map fun g => (T.F g).map f) = biproduct.map fun g => (T.F g).map f' :=
    congrArg (fun φ => φ.hom.1) hf
  refine (T.F 1).map_injective ?_
  have h2 := congrArg (fun t => biproduct.ι (fun g => (T.F g).obj X) 1 ≫ t ≫
    biproduct.π (fun g => (T.F g).obj Y) 1) h1
  simpa using h2⟩

/-- The functor of induced modules is full. -/
theorem full_inducedModule : h.inducedModule.Full := ⟨fun {X Y} φ => by
  classical
  let φ' : inductionObj T X ⟶ inductionObj T Y := φ.hom
  let f : X ⟶ Y := inductionInclusion X ≫ φ'.1 ≫ inductionCounit Y
  have h1 : inductionInclusion X ≫ φ'.1 = f ≫ inductionInclusion Y := by
    have h2 : φ'.1 ≫ biproduct.π (fun g => (T.F g).obj Y) 1 ≫
          biproduct.ι (fun g => (T.F g).obj Y) 1 =
        (biproduct.π (fun g => (T.F g).obj X) 1 ≫ biproduct.ι (fun g => (T.F g).obj X) 1) ≫ φ'.1 :=
      (congrArg (φ'.1 ≫ ·) (h.act_inducedModule_single Y 1).symm).trans
        ((comp_act (e := e) φ (Pi.single (1 : G) (1 : k))).trans
          (congrArg (· ≫ φ'.1) (h.act_inducedModule_single X 1)))
    have h3 : inductionInclusion X ≫ φ'.1 = inductionInclusion X ≫
        (biproduct.π (fun g => (T.F g).obj X) 1 ≫ biproduct.ι (fun g => (T.F g).obj X) 1) ≫
          φ'.1 := by
      simp [inductionInclusion]
    rw [h3, ← h2]
    simp [f, inductionInclusion, inductionCounit]
  have h3 : inductionInclusion X ≫ ((induction T).map f).1 = f ≫ inductionInclusion Y := by
    change inductionInclusion X ≫ (biproduct.map fun g => (T.F g).map f) = _
    have h4 := T.unitIso.inv.naturality f
    rw [inductionInclusion, Category.assoc, biproduct.ι_map, inductionInclusion]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h4.symm).trans (Category.assoc _ _ _))
  refine ⟨f, Mod.hom_ext _ _ ?_⟩
  change (induction T).map f = φ'
  exact (fromInduction_inclusion _).symm.trans ((congrArg fromInduction (h3.trans h1.symm)).trans
    (fromInduction_inclusion φ'))⟩

/-- A function `f` acts on the summand `T_g X` of the module induced by `X` as multiplication by
`f g`. -/
theorem ι_act_inducedModule (X : C) (f : G → k) (g : G) :
    biproduct.ι (fun g => (T.F g).obj X) g ≫ act e (h.inducedModule.obj X) f =
      f g • biproduct.ι (fun g => (T.F g).obj X) g := by
  have h1 (a : (⨁ fun g => (T.F g).obj X) ⟶ ⨁ fun g => (T.F g).obj X)
      (ha : ∀ g, a ≫ biproduct.π (fun g => (T.F g).obj X) g =
        f g • biproduct.π (fun g => (T.F g).obj X) g) :
      biproduct.ι (fun g => (T.F g).obj X) g ≫ a = f g • biproduct.ι (fun g => (T.F g).obj X) g :=
    biproduct.hom_ext _ _ fun g' => by
      rw [Category.assoc, ha, Linear.comp_smul, Linear.smul_comp]
      by_cases hg : g = g'
      · rw [hg]
      · rw [biproduct.ι_π_ne _ hg, smul_zero, smul_zero]
  exact h1 _ (h.act_inducedModule_π X f)

variable [∀ g, Functor.Linear k (T.F g)]

open Classical in
/-- A module over the functions is induced from the image of the function that is `1` at the unit
element and `0` elsewhere. -/
theorem exists_iso_inducedModule (M : Mod (Equivariant T) Φ.regularAlgebra.X) {X : C}
    (s : X ⟶ M.X.obj) (r : M.X.obj ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hrs : r ≫ s = act e M (Pi.single 1 1)) : Nonempty (h.inducedModule.obj X ≅ M) := by
  have := Fintype.ofFinite G
  have h1 (g : G) : (fun t => Pi.single (M := fun _ => k) 1 1 (g⁻¹ * t)) = Pi.single g 1 :=
    funext fun t => by simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
  have hs (f : G → k) : s ≫ act e M f = f 1 • s := by
    have h2 : s = s ≫ act e M (Pi.single 1 1) := by rw [← hrs, reassoc_of% hsr]
    have h3 : Pi.single 1 1 * f = f 1 • (Pi.single 1 1 : G → k) := funext fun t => by
      by_cases ht : t = 1 <;> simp [ht]
    conv_lhs => rw [h2, Category.assoc, h.act_comp_act, h3, act_smul, Linear.comp_smul, ← h2]
  have hsu (g : G) (f : G → k) : (T.F g).map s ≫ (M.X.u g).hom ≫ act e M f =
      f g • (T.F g).map s ≫ (M.X.u g).hom := by
    have h2 := h.map_act M g fun t => f (g * t)
    simp only [mul_inv_cancel_left] at h2
    rw [← h2, ← Functor.map_comp_assoc, hs, Functor.map_smul, Linear.smul_comp, mul_one]
  have hur (g : G) : act e M (Pi.single g 1) ≫ (M.X.u g).inv ≫ (T.F g).map r =
      (M.X.u g).inv ≫ (T.F g).map r := by
    have h2 := h.map_act M g (Pi.single 1 1)
    rw [h1, ← Iso.inv_comp_eq] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← hrs,
      Category.assoc, hsr, Category.comp_id]
  let i : inductionObj T X ≅ M.X :=
    { hom := fromInduction s
      inv := toInduction r
      hom_inv_id := Equivariant.hom_ext (biproduct.hom_ext' _ _ fun g =>
        biproduct.hom_ext _ _ fun g' => by
        change (_ ≫ (fromInduction s).1 ≫ (toInduction r).1) ≫ _ = (_ ≫ 𝟙 _) ≫ _
        rw [Category.assoc, Category.assoc, toInduction_π, ι_fromInduction_assoc, Category.comp_id]
        by_cases hg : g = g'
        · subst hg
          rw [Iso.hom_inv_id_assoc, ← Functor.map_comp, hsr, biproduct.ι_π_self]
          exact (T.F g).map_id X
        · rw [biproduct.ι_π_ne _ hg, ← hur, reassoc_of% hsu, Pi.single_eq_of_ne hg, zero_smul,
            zero_comp])
      inv_hom_id := Equivariant.hom_ext (by
        change (biproduct.lift _) ≫ (biproduct.desc _) = 𝟙 _
        have h2 (g : G) : ((M.X.u g).inv ≫ (T.F g).map r) ≫ (T.F g).map s ≫ (M.X.u g).hom =
            act e M (Pi.single g 1) := by
          have h3 := h.map_act M g (Pi.single 1 1)
          rw [h1, ← Iso.inv_comp_eq] at h3
          rw [← h3, ← hrs, Functor.map_comp, Category.assoc, Category.assoc]
        rw [lift_desc, Finset.sum_congr rfl fun g _ => h2 g, ← act_sum, Finset.univ_sum_single,
          ← h.act_one]
        rfl) }
  refine ⟨modIsoMk i (h.smul_comp_of_act (M := h.inducedModule.obj X) i.hom fun f =>
    biproduct.hom_ext' _ _ fun g => ?_)⟩
  have h2 : (biproduct.ι (fun g => (T.F g).obj X) g ≫ act e (h.inducedModule.obj X) f) ≫
      (fromInduction s).1 = (f g • biproduct.ι (fun g => (T.F g).obj X) g) ≫ (fromInduction s).1 :=
    congrArg (· ≫ (fromInduction s).1) (h.ι_act_inducedModule X f g)
  have h3 : biproduct.ι (fun g => (T.F g).obj X) g ≫ (fromInduction s).1 ≫ act e M f =
      f g • biproduct.ι (fun g => (T.F g).obj X) g ≫ (fromInduction s).1 := by
    rw [ι_fromInduction_assoc, ι_fromInduction, hsu]
  refine h3.trans (Eq.trans ?_ (h2.symm.trans (Category.assoc _ _ _)))
  rw [Linear.smul_comp]

/-- Over an idempotent complete category every module over the functions is induced. -/
theorem essSurj_inducedModule [IsIdempotentComplete C] : h.inducedModule.EssSurj := ⟨fun M => by
  classical
  obtain ⟨X, s, r, hsr, hrs⟩ := IsIdempotentComplete.idempotents_split M.X.obj
    (act e M (Pi.single 1 1)) (by rw [h.act_comp_act, ← Pi.single_mul, one_mul])
  exact ⟨X, h.exists_iso_inducedModule M s r hsr hrs⟩⟩

end IsRepCentralFunctor

end Published5

end
