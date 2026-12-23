import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Functors that keep the sections of products

Let a functor `e` have a right adjoint `c`, and let `P` be a functor of two variables with values in
the source of `e`.  Suppose that the sections of `e ⋙ c` and of the identity are isomorphic on the
values of `P`, naturally in both variables, and that the sections of a value are sums of values of
maps.  Then `e` is bijective on these sections.  No compatibility with the unit of the adjunction is
needed.

## Main definitions and results

* `MainEquivalence.HasProductMaps`: the maps between two values are sums of values of maps.
* `MainEquivalence.bijective_map_of_iso`: the theorem.
* `MainEquivalence.exteriorCompIso`: monoidal functors keep exterior products.
-/

open CategoryTheory Function MonoidalCategory Functor.OplaxMonoidal

namespace MainEquivalence

section Monoidal

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {p : A ⥤ C} {q : B ⥤ C}
  {p' : A ⥤ D} {q' : B ⥤ D}

/-- Monoidal functors keep exterior products. -/
def exteriorCompIso (α : p ⋙ F ≅ p') (β : q ⋙ F ≅ q') :
    (p ⋙ curriedTensor C ⋙ (Functor.whiskeringLeft _ _ _).obj q) ⋙
        (Functor.whiskeringRight _ _ _).obj F ≅
      p' ⋙ curriedTensor D ⋙ (Functor.whiskeringLeft _ _ _).obj q' :=
  have h {N N' : A} (f : N ⟶ N') {K K' : B} (g : K ⟶ K') :
      F.map (p.map f ⊗ₘ q.map g) ≫ δ F _ _ ≫ (α.hom.app N' ⊗ₘ β.hom.app K') =
        (δ F _ _ ≫ (α.hom.app N ⊗ₘ β.hom.app K)) ≫ (p'.map f ⊗ₘ q'.map g) := by
    have h₁ : F.map (p.map f) ≫ α.hom.app N' = _ := α.hom.naturality f
    have h₂ : F.map (q.map g) ≫ β.hom.app K' = _ := β.hom.naturality g
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, h₁, h₂, Category.assoc,
      tensorHom_comp_tensorHom]
  NatIso.ofComponents (fun N => NatIso.ofComponents (fun K =>
    (Functor.Monoidal.μIso F _ _).symm ≪≫ (α.app N ⊗ᵢ β.app K)) fun g => by
      simpa using h (𝟙 N) g) fun f => by
        ext K
        simpa using h f (𝟙 K)

end Monoidal

/-- **Bijections in the place of a functor**: let the maps between the images of `O` and of `N` be
in bijection with those between `O` and `N`, naturally for maps from `O` to `N`.  Then the functor
is bijective on these. -/
theorem bijective_map_of_equiv {C D : Type*} [Category* C] [Category* D] {e : C ⥤ D} {O N : C}
    (hO : ∀ a b : O ⟶ O, a ≫ b = b ≫ a) (θ : (e.obj O ⟶ e.obj O) ≃ (O ⟶ O))
    (θ' : (e.obj O ⟶ e.obj N) ≃ (O ⟶ N)) (h : ∀ g f, θ' (g ≫ e.map f) = θ g ≫ f) :
    Bijective (e.map : (O ⟶ N) → _) := by
  let s := θ.symm (𝟙 O)
  have hs (f : O ⟶ N) : θ' (s ≫ e.map f) = f := by
    rw [h, θ.apply_symm_apply, Category.id_comp]
  have he (f : O ⟶ N) : θ' (e.map f) = θ (𝟙 _) ≫ f := by rw [← h, Category.id_comp]
  have ht (f : O ⟶ N) : θ (s ≫ s) ≫ θ (𝟙 _) ≫ f = f := by
    rw [← h, Category.assoc, ← θ'.injective ((he f).trans (hs _).symm), hs]
  refine ⟨fun f g hfg => ?_, fun x => ⟨θ (s ≫ s) ≫ θ' x, θ'.injective ?_⟩⟩
  · rw [← ht f, ← he, hfg, he, ht]
  · rw [he, ← Category.assoc, hO, Category.assoc, ht]

variable {T₁ T₂ C D V : Type*} [Category* T₁] [Category* T₂] [Category* C] [Category* D]
  [Category* V] [Preadditive C] [Preadditive D] [Preadditive V]

/-- Every map between the values of a functor of two variables is a sum of values of maps. -/
def HasProductMaps (P : T₁ ⥤ T₂ ⥤ C) (O₁ N₁ : T₁) (O₂ N₂ : T₂) : Prop :=
  AddSubgroup.closure (Set.range fun x : (O₁ ⟶ N₁) × (O₂ ⟶ N₂) =>
    (P.map x.1).app O₂ ≫ (P.obj N₁).map x.2) = ⊤

variable {P : T₁ ⥤ T₂ ⥤ C} {O₁ N₁ : T₁} {O₂ N₂ : T₂}

/-- Maps between values are sums of values of maps, if they are so before a full functor. -/
theorem HasProductMaps.of_iso {P' : T₁ ⥤ T₂ ⥤ D} {F : D ⥤ C} [F.Additive] [F.Full]
    (j : P' ⋙ (Functor.whiskeringRight _ _ _).obj F ≅ P) (h : HasProductMaps P' O₁ N₁ O₂ N₂) :
    HasProductMaps P O₁ N₁ O₂ N₂ := by
  let t (M₁ M₂) : F.obj ((P'.obj M₁).obj M₂) ≅ (P.obj M₁).obj M₂ := (j.app M₁).app M₂
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨g, hg⟩ := F.map_surjective ((t O₁ O₂).hom ≫ f ≫ (t N₁ N₂).inv)
  rw [show f = (t O₁ O₂).inv ≫ F.map g ≫ (t N₁ N₂).hom by simp [hg]]
  clear hg
  have hg : g ∈ AddSubgroup.closure (Set.range fun x : (O₁ ⟶ N₁) × (O₂ ⟶ N₂) =>
    (P'.map x.1).app O₂ ≫ (P'.obj N₁).map x.2) := h.ge (AddSubgroup.mem_top g)
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hg
    refine AddSubgroup.subset_closure ⟨(a, b), ?_⟩
    have h₁ : F.map ((P'.map a).app O₂) ≫ (t N₁ O₂).hom = (t O₁ O₂).hom ≫ (P.map a).app O₂ :=
      congrArg (fun s => s.app O₂) (j.hom.naturality a)
    have h₂ : F.map ((P'.obj N₁).map b) ≫ (t N₁ N₂).hom = (t N₁ O₂).hom ≫ (P.obj N₁).map b :=
      (j.hom.app N₁).naturality b
    simp only [Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁, Iso.inv_hom_id_assoc]
  | zero => simp
  | add f f' _ _ h h' =>
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem h h'
  | neg f _ h =>
    rw [F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_mem h

variable {e : C ⥤ D} [e.Additive] {c : D ⥤ C} (adj : e ⊣ c) {s : V ⥤ C} [s.Additive] {Γ : C ⥤ V}
  (adj' : s ⊣ Γ) (i : P ⋙ (Functor.whiskeringRight _ _ _).obj (e ⋙ c ⋙ Γ) ≅
    P ⋙ (Functor.whiskeringRight _ _ _).obj Γ) {v : V} (u : s.obj v ≅ (P.obj O₁).obj O₂)

include adj adj' i u

/-- **Functors that keep the sections of products** are bijective on them, if the sections of
`e ⋙ c` and of the identity are isomorphic on the values of a functor of two variables. -/
theorem bijective_map_of_iso (hO : ∀ a b : (P.obj O₁).obj O₂ ⟶ (P.obj O₁).obj O₂, a ≫ b = b ≫ a)
    (hN : HasProductMaps P O₁ N₁ O₂ N₂) :
    Bijective (e.map : ((P.obj O₁).obj O₂ ⟶ (P.obj N₁).obj N₂) → _) := by
  have := adj.right_adjoint_additive
  have := adj'.right_adjoint_additive
  let j (M₁ M₂) : Γ.obj (c.obj (e.obj ((P.obj M₁).obj M₂))) ≅ Γ.obj ((P.obj M₁).obj M₂) :=
    (i.app M₁).app M₂
  let θ (M₁ M₂) : (e.obj ((P.obj O₁).obj O₂) ⟶ e.obj ((P.obj M₁).obj M₂)) ≃
      ((P.obj O₁).obj O₂ ⟶ (P.obj M₁).obj M₂) :=
    (adj.homEquiv _ _).trans (u.symm.homFromEquiv.trans ((adj'.homEquiv _ _).trans
      ((j M₁ M₂).homToEquiv.trans ((adj'.homEquiv _ _).symm.trans u.homFromEquiv))))
  have hθ (M₁ M₂ g) : θ M₁ M₂ g = u.inv ≫ s.map (adj'.unit.app _ ≫ Γ.map (u.hom ≫
      adj.unit.app _ ≫ c.map g) ≫ (j M₁ M₂).hom) ≫ adj'.counit.app _ := by
    simp [θ, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  refine bijective_map_of_equiv hO (θ _ _) (θ _ _) fun g f => ?_
  have hf : f ∈ AddSubgroup.closure (Set.range fun x : (O₁ ⟶ N₁) × (O₂ ⟶ N₂) =>
    (P.map x.1).app O₂ ≫ (P.obj N₁).map x.2) := hN.ge (AddSubgroup.mem_top f)
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    have H : Γ.map (c.map (e.map f)) ≫ (j N₁ N₂).hom = (j O₁ O₂).hom ≫ Γ.map f := by
      obtain ⟨⟨a, b⟩, rfl⟩ := hf
      have h₁ : Γ.map (c.map (e.map ((P.map a).app O₂))) ≫ (j N₁ O₂).hom =
        (j O₁ O₂).hom ≫ Γ.map ((P.map a).app O₂) :=
          congrArg (fun t => t.app O₂) (i.hom.naturality a)
      have h₂ : Γ.map (c.map (e.map ((P.obj N₁).map b))) ≫ (j N₁ N₂).hom =
        (j N₁ O₂).hom ≫ Γ.map ((P.obj N₁).map b) := (i.hom.app N₁).naturality b
      simp only [Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁]
    have H' := congrArg s.map H
    simp only [Functor.map_comp] at H'
    have hc : s.map (Γ.map f) ≫ adj'.counit.app _ = adj'.counit.app _ ≫ f :=
      adj'.counit_naturality f
    simp only [hθ, Functor.map_comp, Category.assoc, reassoc_of% H', hc]
  | zero => simp [hθ]
  | add f f' _ _ h h' =>
    simp only [hθ, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp] at h h' ⊢
    rw [h, h']
  | neg f _ h =>
    simp only [hθ, Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp] at h ⊢
    rw [h]

end MainEquivalence
