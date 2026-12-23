import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.ExtendedUnitDisc
import Canon.StringNet.ExtendedClosedSpace

/-!
# String nets on an extended surface are functorial in the boundary values

A morphism of the Drinfeld centre between two boundary values of an embedded disc acts on the
coloured graphs by composition at the vertex of the disc, where the strand from the marked
point ends. Because a morphism of the centre commutes with the half-braidings, this respects
the relation that pulls a strand across the marked point. Hence a family of morphisms of the
centre, one for every embedded disc, induces a linear map between the string-net spaces, in
the direction opposite to the morphisms, and isomorphic boundary values give linearly
equivalent spaces.

An ordinary 2-cell is treated as a disc coloured by the unit of the centre: the crossing of
the strand from its (absent) marked point is the composite of the unitors.

## Main definitions and results

* `StringNet.discCross`: the crossing of the strand from the marked point of a 2-cell with
  another strand, the half-braiding for an embedded disc and the unitors for an ordinary cell.
* `StringNet.IsDiscHom`: a morphism between the sources of the vertices of two 2-cells that
  commutes with the crossings; a morphism of the centre is one.
* `StringNet.comp_crossClose`, `StringNet.comp_discCornerDress`: such a morphism passes through
  a strand laid around the vertex.
* `StringNet.extendedPrecomp`: the linear map between the spaces of coloured graphs.
* `StringNet.extendedClosedPrecomp`, `StringNet.extendedClosedPrecomp_mk`: the linear map
  between the string-net spaces, and its value on the class of a coloured graph.
* `StringNet.extendedClosedEquiv`: the linear equivalence for a family of isomorphisms.
* `StringNet.exists_extendedClosed_map_of_hom`, `StringNet.exists_extendedClosed_equiv_of_iso`,
  `StringNet.nonempty_extendedClosed_equiv_of_rel`: the statements for morphisms and
  isomorphisms of the centre.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The crossing of the strand from the marked point of a 2-cell with a strand `P`: for an
embedded disc with the boundary value `y` the half-braiding of `y`, and for an ordinary 2-cell,
whose vertex has the unit object as its source, the composite of the unitors. -/
def discCross : ∀ (y : Option (Center C)) (P : C), discSource y ⊗ P ⟶ P ⊗ discSource y
  | none, P => (λ_ P).hom ≫ (ρ_ P).inv
  | some y, P => (y.2.β P).hom

/-- For an ordinary 2-cell the crossing with a strand `P` is the composite of the unitors of `P`. -/
@[simp]
theorem discCross_none (P : C) :
    discCross (none : Option (Center C)) P = (λ_ P).hom ≫ (ρ_ P).inv :=
  rfl

/-- For an embedded disc with the boundary value `y` the crossing with a strand `P` is the
half-braiding of `y` at `P`. -/
@[simp]
theorem discCross_some (y : Center C) (P : C) : discCross (some y) P = (y.2.β P).hom :=
  rfl

/-- A morphism between the sources of the vertices of two 2-cells is a morphism of boundary
values when it commutes with the crossings of the strands from the marked points. -/
def IsDiscHom (y' y : Option (Center C)) (g : discSource y' ⟶ discSource y) : Prop :=
  ∀ P : C, g ▷ P ≫ discCross y P = discCross y' P ≫ P ◁ g

/-- The identity is a morphism of boundary values. -/
theorem isDiscHom_id (y : Option (Center C)) : IsDiscHom y y (𝟙 _) := fun P => by
  rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]

/-- Morphisms of boundary values compose. -/
theorem IsDiscHom.comp {y'' y' y : Option (Center C)} {g' : discSource y'' ⟶ discSource y'}
    {g : discSource y' ⟶ discSource y} (hg' : IsDiscHom y'' y' g') (hg : IsDiscHom y' y g) :
    IsDiscHom y'' y (g' ≫ g) := fun P => by
  rw [comp_whiskerRight, Category.assoc, hg P, reassoc_of% hg' P, whiskerLeft_comp]

/-- The inverse of an invertible morphism of boundary values is a morphism of boundary
values. -/
theorem IsDiscHom.inv {y' y : Option (Center C)} {g : discSource y' ⟶ discSource y}
    {g' : discSource y ⟶ discSource y'} (hg : IsDiscHom y' y g) (h₁ : g ≫ g' = 𝟙 _)
    (h₂ : g' ≫ g = 𝟙 _) : IsDiscHom y y' g' := fun P => by
  have e₁ : g' ▷ P ≫ g ▷ P = 𝟙 _ := by rw [← comp_whiskerRight, h₂, id_whiskerRight]
  have e₂ : P ◁ g ≫ P ◁ g' = 𝟙 _ := by rw [← whiskerLeft_comp, h₁, whiskerLeft_id]
  calc g' ▷ P ≫ discCross y' P
      = g' ▷ P ≫ discCross y' P ≫ P ◁ g ≫ P ◁ g' := by rw [e₂, Category.comp_id]
    _ = g' ▷ P ≫ (g ▷ P ≫ discCross y P) ≫ P ◁ g' := by
        rw [hg P, Category.assoc]
    _ = discCross y P ≫ P ◁ g' := by
        rw [Category.assoc, reassoc_of% e₁]

/-- A morphism of the Drinfeld centre is a morphism of boundary values of embedded discs. -/
theorem isDiscHom_some {y' y : Center C} (h : y' ⟶ y) : IsDiscHom (some y') (some y) h.f :=
  fun P => h.comm P

/-- A morphism into the source of a vertex passes through a strand laid around the vertex when
it commutes with the crossings. -/
theorem comp_crossClose {P H H' W L P' Q : C} (g : H' ⟶ H) {c : H ⊗ P ⟶ P ⊗ H}
    {c' : H' ⊗ P ⟶ P ⊗ H'} (hg : g ▷ P ≫ c = c' ≫ P ◁ g) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ : H ⟶ W) :
    g ≫ crossClose c cl ev t ψ = crossClose c' cl ev t (g ≫ ψ) := by
  unfold crossClose
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, reassoc_of% hg,
    ← whiskerLeft_comp_assoc]

end Cross

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex of a face with loops added around the vertices of the map, for an ordinary
2-cell and for an embedded disc alike: the loop around the vertex where `base f` starts is
laid around the vertex of the graph and crosses the strand that ends there by
`StringNet.discCross`. -/
theorem discCornerDress_eq_crossClose (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    discCornerDress o base a κ X f y ψ =
      crossClose (discCross y ((a (M.vert (base f)))ᘁ))
        (pivotalCoevaluation (a (M.vert (base f))))
        (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
            (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
          ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
        (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ := by
  cases y with
  | none =>
    have key : ∀ ψ : 𝟙_ C ⟶ boundaryWord M o base X f, cornerDress o base a κ X f ψ =
        crossClose ((λ_ ((a (M.vert (base f)))ᘁ)).hom ≫ (ρ_ ((a (M.vert (base f)))ᘁ)).inv)
          (pivotalCoevaluation (a (M.vert (base f))))
          (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
              (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
            ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
          (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
            (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
            (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ := fun ψ => by
      rw [crossClose_unit]
      rfl
    exact key ψ
  | some y => rfl

/-- A morphism of boundary values passes through the loops added around the vertices of the
map: composing it with the vertex of a face with loops is the vertex with loops of the
composite. -/
theorem comp_discCornerDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) {y' y : Option (Center C)} {g : discSource y' ⟶ discSource y}
    (hg : IsDiscHom y' y g) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    g ≫ discCornerDress o base a κ X f y ψ = discCornerDress o base a κ X f y' (g ≫ ψ) := by
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose, comp_crossClose g (hg _)]

end Dress

section Precomp

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y Y' Y'' : F → Option (Center C)}

/-- The linear map between the spaces of coloured graphs of an extended surface given by a
family of morphisms `g f` into the sources of the vertices: every vertex is composed with the
morphism of its 2-cell. -/
noncomputable def extendedPrecomp (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)) :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base Y' :=
  extendedLift (fun X ψ => extendedMk k M o base Y' X fun f => g f ≫ ψ f)
    (fun X ψ ψ₁ ψ₂ f h hf => extendedMk_add f
      (fun f' hf' => ⟨congrArg (g f' ≫ ·) (h f' hf').1, congrArg (g f' ≫ ·) (h f' hf').2⟩)
      (by rw [hf, Preadditive.comp_add]))
    (fun X ψ ψ₁ f c h hf => extendedMk_smul f c (fun f' hf' => congrArg (g f' ≫ ·) (h f' hf'))
      (by rw [hf, Linear.comp_smul]))
    (fun X X' g' ψ => by
      simpa only [Category.assoc] using
        extendedMk_slide (k := k) (Y := Y') g' (fun f => g f ≫ ψ f))

/-- The value of `StringNet.extendedPrecomp` on the class of a coloured graph. -/
@[simp]
theorem extendedPrecomp_mk (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedPrecomp g (extendedMk k M o base Y X ψ) =
      extendedMk k M o base Y' X fun f => g f ≫ ψ f :=
  extendedLift_mk _ _ _ _ X ψ

/-- Composing with identities is the identity map. -/
theorem extendedPrecomp_id :
    extendedPrecomp (k := k) (M := M) (o := o) (base := base) (Y := Y) (Y' := Y)
      (fun _ => 𝟙 _) = LinearMap.id :=
  extendedHom_ext fun X ψ => by
    rw [extendedPrecomp_mk, LinearMap.id_apply]
    simp only [Category.id_comp]

/-- Composing with two families of morphisms in turn is composing with their composites. -/
theorem extendedPrecomp_comp (g' : ∀ f : F, discSource (Y'' f) ⟶ discSource (Y' f))
    (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)) :
    (extendedPrecomp (k := k) (M := M) (o := o) (base := base) g').comp (extendedPrecomp g) =
      extendedPrecomp fun f => g' f ≫ g f :=
  extendedHom_ext fun X ψ => by
    rw [LinearMap.comp_apply, extendedPrecomp_mk, extendedPrecomp_mk, extendedPrecomp_mk]
    simp only [Category.assoc]

variable [PivotalCategoryB C]

/-- Composing the vertices with morphisms of boundary values respects the relations that fill
the vertices of the decomposition in. -/
theorem extendedCrossRelations_le_comap {g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)}
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) :
    extendedCrossRelations k C M o base Y ≤
      (extendedCrossRelations k C M o base Y').comap (extendedPrecomp g) := by
  rw [extendedCrossRelations_eq_span, extendedCrossRelations_eq_span, Submodule.span_le]
  rintro x ⟨A, G, d₀, φ, hd, rfl⟩
  unfold loopContraction
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, extendedPrecomp_mk, extendedPrecomp_mk]
  refine Submodule.subset_span ⟨A, ⟨G.1, fun f => g f ≫ G.2 f⟩, d₀, φ, hd, ?_⟩
  congr 2
  · funext f
    rw [← Category.assoc, comp_discCornerDress o base _ _ G.1 f (hg f)]
  · funext f
    rw [Category.assoc]

/-- The linear map between the string-net spaces of an extended surface given by a family of
morphisms of boundary values, in the direction opposite to the morphisms. -/
noncomputable def extendedClosedPrecomp (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) :
    (extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) →ₗ[k]
      extendedSpace k C M o base Y' ⧸ extendedCrossRelations k C M o base Y' :=
  Submodule.mapQ _ _ (extendedPrecomp g) (extendedCrossRelations_le_comap hg)

/-- The value of `StringNet.extendedClosedPrecomp` on the class of a coloured graph: every
vertex is composed with the morphism of its 2-cell. -/
@[simp]
theorem extendedClosedPrecomp_mk (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedClosedPrecomp g hg
        (Submodule.Quotient.mk (extendedMk k M o base Y X ψ)) =
      Submodule.Quotient.mk (extendedMk k M o base Y' X fun f => g f ≫ ψ f) := by
  rw [extendedClosedPrecomp, Submodule.mapQ_apply, extendedPrecomp_mk]

/-- The identities of the boundary values act by the identity map. -/
theorem extendedClosedPrecomp_id :
    extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) (Y := Y) (Y' := Y)
      (fun _ => 𝟙 _) (fun f => isDiscHom_id (Y f)) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (extendedHom_ext fun X ψ => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, extendedClosedPrecomp_mk,
    LinearMap.id_apply]
  simp only [Category.id_comp]

/-- The maps of two families of morphisms of boundary values compose to the map of the
composites. -/
theorem extendedClosedPrecomp_comp {g' : ∀ f : F, discSource (Y'' f) ⟶ discSource (Y' f)}
    {g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)}
    (hg' : ∀ f, IsDiscHom (Y'' f) (Y' f) (g' f)) (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) :
    (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) g' hg').comp
        (extendedClosedPrecomp g hg) =
      extendedClosedPrecomp (fun f => g' f ≫ g f) fun f => (hg' f).comp (hg f) := by
  refine Submodule.linearMap_qext _ (extendedHom_ext fun X ψ => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    extendedClosedPrecomp_mk, extendedClosedPrecomp_mk, extendedClosedPrecomp_mk]
  simp only [Category.assoc]

/-- Isomorphic boundary values have linearly equivalent string-net spaces: a family of
invertible morphisms of boundary values induces a linear equivalence. -/
noncomputable def extendedClosedEquiv (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f))
    (g' : ∀ f : F, discSource (Y f) ⟶ discSource (Y' f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (h₁ : ∀ f, g f ≫ g' f = 𝟙 _)
    (h₂ : ∀ f, g' f ≫ g f = 𝟙 _) :
    (extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) ≃ₗ[k]
      extendedSpace k C M o base Y' ⧸ extendedCrossRelations k C M o base Y' :=
  LinearEquiv.ofLinearMap (extendedClosedPrecomp g hg)
    (extendedClosedPrecomp g' fun f => (hg f).inv (h₁ f) (h₂ f))
    (by
      rw [extendedClosedPrecomp_comp]
      simp only [h₁]
      exact extendedClosedPrecomp_id)
    (by
      rw [extendedClosedPrecomp_comp]
      simp only [h₂]
      exact extendedClosedPrecomp_id)

/-- The value of `StringNet.extendedClosedEquiv` on the class of a coloured graph. -/
@[simp]
theorem extendedClosedEquiv_mk (g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f))
    (g' : ∀ f : F, discSource (Y f) ⟶ discSource (Y' f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (h₁ : ∀ f, g f ≫ g' f = 𝟙 _)
    (h₂ : ∀ f, g' f ≫ g f = 𝟙 _) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedClosedEquiv g g' hg h₁ h₂ (Submodule.Quotient.mk (extendedMk k M o base Y X ψ)) =
      Submodule.Quotient.mk (extendedMk k M o base Y' X fun f => g f ≫ ψ f) :=
  extendedClosedPrecomp_mk g hg X ψ

end Precomp

section Center

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The string-net space of an extended surface is a contravariant functor of the boundary
values: morphisms `h f : y' f ⟶ y f` of the Drinfeld centre induce a linear map from the space
with the boundary values `y` to the space with the boundary values `y'` that composes the
vertex of every disc with the morphism under `h f`. -/
theorem exists_extendedClosed_map_of_hom {y y' : F → Center C} (h : ∀ f, y' f ⟶ y f) :
    ∃ T : (extendedSpace k C M o base (fun f => some (y f)) ⧸
          extendedCrossRelations k C M o base fun f => some (y f)) →ₗ[k]
        extendedSpace k C M o base (fun f => some (y' f)) ⧸
          extendedCrossRelations k C M o base fun f => some (y' f),
      ∀ (X : E → C) (ψ : ∀ f : F, (y f).1 ⟶ boundaryWord M o base X f),
        T (Submodule.Quotient.mk (extendedMk k M o base (fun f => some (y f)) X ψ)) =
          Submodule.Quotient.mk
            (extendedMk k M o base (fun f => some (y' f)) X fun f => (h f).f ≫ ψ f) :=
  ⟨extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base)
      (Y := fun f => some (y f)) (Y' := fun f => some (y' f))
      (fun f => (h f).f) fun f => isDiscHom_some (h f),
    fun X ψ => extendedClosedPrecomp_mk (k := k) (M := M) (o := o) (base := base)
      (Y := fun f => some (y f)) (Y' := fun f => some (y' f)) (fun f => (h f).f)
      (fun f => isDiscHom_some (h f)) X ψ⟩

/-- Isomorphic boundary values in the Drinfeld centre have linearly equivalent string-net
spaces, by an equivalence that composes the vertex of every disc with the isomorphism. -/
theorem exists_extendedClosed_equiv_of_iso {y y' : F → Center C} (h : ∀ f, y' f ≅ y f) :
    ∃ T : (extendedSpace k C M o base (fun f => some (y f)) ⧸
          extendedCrossRelations k C M o base fun f => some (y f)) ≃ₗ[k]
        extendedSpace k C M o base (fun f => some (y' f)) ⧸
          extendedCrossRelations k C M o base fun f => some (y' f),
      ∀ (X : E → C) (ψ : ∀ f : F, (y f).1 ⟶ boundaryWord M o base X f),
        T (Submodule.Quotient.mk (extendedMk k M o base (fun f => some (y f)) X ψ)) =
          Submodule.Quotient.mk
            (extendedMk k M o base (fun f => some (y' f)) X fun f => (h f).hom.f ≫ ψ f) :=
  ⟨extendedClosedEquiv (k := k) (M := M) (o := o) (base := base)
      (Y := fun f => some (y f)) (Y' := fun f => some (y' f))
      (fun f => (h f).hom.f) (fun f => (h f).inv.f) (fun f => isDiscHom_some (h f).hom)
      (fun f => show (h f).hom.f ≫ (h f).inv.f = 𝟙 (y' f).1 by
        rw [← Center.comp_f, Iso.hom_inv_id, Center.id_f])
      (fun f => show (h f).inv.f ≫ (h f).hom.f = 𝟙 (y f).1 by
        rw [← Center.comp_f, Iso.inv_hom_id, Center.id_f]),
    fun X ψ => extendedClosedPrecomp_mk (k := k) (M := M) (o := o) (base := base)
      (Y := fun f => some (y f)) (Y' := fun f => some (y' f)) (fun f => (h f).hom.f)
      (fun f => isDiscHom_some (h f).hom) X ψ⟩

/-- The string-net space of an extended surface depends on the boundary values of its discs
only up to isomorphism in the Drinfeld centre: two assignments that have discs at the same
2-cells, with isomorphic boundary values, give linearly equivalent spaces. -/
theorem nonempty_extendedClosed_equiv_of_rel {Y Y' : F → Option (Center C)}
    (h : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f)) :
    Nonempty ((extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) ≃ₗ[k]
      extendedSpace k C M o base Y' ⧸ extendedCrossRelations k C M o base Y') := by
  have key : ∀ a b : Option (Center C), Option.Rel (fun y y' => Nonempty (y ≅ y')) a b →
      ∃ (g : discSource b ⟶ discSource a) (g' : discSource a ⟶ discSource b),
        IsDiscHom b a g ∧ g ≫ g' = 𝟙 _ ∧ g' ≫ g = 𝟙 _ := by
    intro a b hab
    cases hab with
    | @some y y' he =>
      obtain ⟨e⟩ := he
      exact ⟨e.inv.f, e.hom.f, isDiscHom_some e.inv,
        show e.inv.f ≫ e.hom.f = 𝟙 y'.1 by rw [← Center.comp_f, Iso.inv_hom_id, Center.id_f],
        show e.hom.f ≫ e.inv.f = 𝟙 y.1 by rw [← Center.comp_f, Iso.hom_inv_id, Center.id_f]⟩
    | none => exact ⟨𝟙 _, 𝟙 _, isDiscHom_id none, Category.id_comp _, Category.id_comp _⟩
  choose g g' hg h₁ h₂ using fun f => key (Y f) (Y' f) (h f)
  exact ⟨extendedClosedEquiv g g' hg h₁ h₂⟩

end Center

end StringNet
