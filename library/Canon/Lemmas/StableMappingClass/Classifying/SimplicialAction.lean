import Canon.Lemmas.StableMappingClass.Classifying.FreeQuotient
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Free actions of simplicial groups with contractible components

Let a simplicial group `D` act freely on a trivially fibrant simplicial set `E` with orbit space
`Q`, and let `π : D → G` be a surjection to a discrete group with trivially fibrant kernel.  Then
the orbits of the kernel form a trivially fibrant simplicial set on which `G` acts freely with
quotient `Q`, so `Q` maps to `BG` by a trivial fibration, naturally in equivariant maps.

## Main results

* `StableMappingClass.Classifying.SimplicialAction.exists_classifyingMap`: the trivial fibration.
* `StableMappingClass.Classifying.SimplicialAction.nonempty_homotopy_natural`: naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace StableMappingClass.Classifying

/-- A surjection `E ⟶ Q` that is the quotient by a free action of a simplicial group, together
with a surjection from that simplicial group to a discrete group `G`. -/
structure SimplicialAction (E Q : SSet.{u}) (G : Type u) [Group G] where
  /-- The acting simplicial group. -/
  sym : SimplexCategoryᵒᵖ ⥤ GrpCat.{u}
  /-- The quotient map. -/
  proj : E ⟶ Q
  /-- The action in each degree. -/
  act : ∀ d, sym.obj d → E.obj d → E.obj d
  /-- The action of one. -/
  act_one : ∀ d x, act d 1 x = x
  /-- The action of a product, the right factor first. -/
  act_mul : ∀ d (a b : sym.obj d) x, act d (a * b) x = act d a (act d b x)
  /-- The action commutes with the operators. -/
  act_map : ∀ {d d'} (θ : d ⟶ d') a x, E.map θ (act d a x) = act d' (sym.map θ a) (E.map θ x)
  /-- The action is free. -/
  free : ∀ d a x, act d a x = x → a = 1
  /-- The quotient map is surjective. -/
  surjective : ∀ d, Function.Surjective (proj.app d)
  /-- The fibres are the orbits. -/
  orbit : ∀ d x y, proj.app d x = proj.app d y ↔ ∃ a, act d a x = y
  /-- The class of an element. -/
  component : ∀ d, sym.obj d →* G
  /-- The class is invariant under the operators. -/
  component_map : ∀ {d d'} (θ : d ⟶ d') a, component d' (sym.map θ a) = component d a
  /-- Every class occurs. -/
  component_surjective : Function.Surjective (component (op ⦋0⦌))

namespace SimplicialAction

variable {E Q : SSet.{u}} {G : Type u} [Group G] (A : SimplicialAction E Q G)

/-- The kernel of the class map, as a simplicial set. -/
def kernel : SSet.{u} where
  obj d := (A.component d).ker
  map {d d'} θ := ↾fun a => ⟨A.sym.map θ a.1, by
    rw [MonoidHom.mem_ker, A.component_map]
    exact a.2⟩
  map_id d := by
    ext a
    exact ConcreteCategory.congr_hom (A.sym.map_id d) a.1
  map_comp θ θ' := by
    ext a
    exact ConcreteCategory.congr_hom (A.sym.map_comp θ θ') a.1

/-- The relation of lying in one orbit of the kernel. -/
def kernelSetoid (d : SimplexCategoryᵒᵖ) : Setoid (E.obj d) where
  r x y := ∃ a, A.component d a = 1 ∧ A.act d a x = y
  iseqv :=
    { refl := fun x => ⟨1, map_one _, A.act_one d x⟩
      symm := fun {x y} ⟨a, ha, h⟩ => ⟨a⁻¹, by rw [map_inv, ha, inv_one], by
        rw [← h, ← A.act_mul, inv_mul_cancel, A.act_one]⟩
      trans := fun {x y z} ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨b * a, by rw [map_mul, ha, hb, one_mul], by
        rw [A.act_mul, h, h']⟩ }

/-- The orbits of the kernel. -/
def kernelOrbits : SSet.{u} where
  obj d := Quotient (A.kernelSetoid d)
  map {d d'} θ := ↾(Quotient.map (E.map θ) fun x y ⟨a, ha, h⟩ =>
    ⟨A.sym.map θ a, (A.component_map θ a).trans ha, by rw [← A.act_map, h]⟩)
  map_id d := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (E.map_id d) x)
  map_comp θ θ' := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (E.map_comp θ θ') x)

/-- The map to the orbits of the kernel. -/
def toKernelOrbits : E ⟶ A.kernelOrbits where
  app d := ↾(Quotient.mk (A.kernelSetoid d))
  naturality _ _ _ := rfl

/-- Elements moving a simplex to the same simplex are equal. -/
theorem act_injective {d : SimplexCategoryᵒᵖ} {a b : A.sym.obj d} {x : E.obj d}
    (h : A.act d a x = A.act d b x) : a = b := by
  have : A.act d (b⁻¹ * a) x = x := by
    rw [A.act_mul, h, ← A.act_mul, inv_mul_cancel, A.act_one]
  exact (inv_mul_eq_one.1 (A.free d _ x this)).symm

/-- The action of the kernel, as a map of simplicial sets. -/
def kernelAct : E ⊗ A.kernel ⟶ E where
  app d := ↾fun z => A.act d z.2.1 z.1
  naturality d d' θ := by
    ext z
    exact (A.act_map θ z.2.1 z.1).symm

/-- If the kernel is trivially fibrant, then the map to its orbits is a trivial fibration. -/
theorem trivialFibrations_toKernelOrbits (hA : SSet.trivialFibrations (toUnit A.kernel)) :
    SSet.trivialFibrations A.toKernelOrbits := by
  refine trivialFibrations_of_torsor _ (fun d => Quotient.mk_surjective) A.kernelAct
    (fun d x a => Quotient.sound ⟨a.1⁻¹, by rw [map_inv, show A.component d a.1 = 1 from a.2,
      inv_one], ?_⟩) (fun d x y h => ?_) hA
  · show A.act d a.1⁻¹ (A.act d a.1 x) = x
    rw [← A.act_mul, inv_mul_cancel, A.act_one]
  · obtain ⟨a, ha, hay⟩ := Quotient.exact h
    exact ⟨⟨a, ha⟩, hay, fun b hb => Subtype.ext (A.act_injective (hb.trans hay.symm))⟩

/-- If the kernel and `E` are trivially fibrant, then so are the orbits of the kernel. -/
theorem trivialFibrations_toUnit_kernelOrbits (hE : SSet.trivialFibrations (toUnit E))
    (hA : SSet.trivialFibrations (toUnit A.kernel)) :
    SSet.trivialFibrations (toUnit A.kernelOrbits) :=
  trivialFibrations_toUnit_of_trivialFibrations (A.trivialFibrations_toKernelOrbits hA) hE

/-- Every class occurs in every degree. -/
theorem component_surjective_all (d : SimplexCategoryᵒᵖ) :
    Function.Surjective (A.component d) := fun g => by
  obtain ⟨a, rfl⟩ := A.component_surjective g
  exact ⟨A.sym.map (SimplexCategory.const d.unop ⦋0⦌ 0).op a, A.component_map _ a⟩

/-- The action of an element on kernel orbits, through any lift. -/
def actClass (g : G) (d : SimplexCategoryᵒᵖ) : A.kernelOrbits.obj d → A.kernelOrbits.obj d :=
  Quotient.map (A.act d (A.component_surjective_all d g).choose) fun x y ⟨a, ha, h⟩ =>
    ⟨(A.component_surjective_all d g).choose * a *
        ((A.component_surjective_all d g).choose)⁻¹, by
      rw [map_mul, map_mul, map_inv, ha, mul_one, mul_inv_cancel], by
      rw [← A.act_mul, inv_mul_cancel_right, A.act_mul, h]⟩

/-- The action on kernel orbits is that of any element of the class. -/
theorem actClass_mk {g : G} {d : SimplexCategoryᵒᵖ} {a : A.sym.obj d} (ha : A.component d a = g)
    (x : E.obj d) : A.actClass g d (A.toKernelOrbits.app d x) =
      A.toKernelOrbits.app d (A.act d a x) := by
  refine Quotient.sound ⟨a * ((A.component_surjective_all d g).choose)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, (A.component_surjective_all d g).choose_spec, ha, mul_inv_cancel]
  · rw [← A.act_mul, inv_mul_cancel_right]

/-- The map to the quotient by the whole group. -/
def orbitsProj : A.kernelOrbits ⟶ Q where
  app d := ↾(Quotient.lift (A.proj.app d) fun x y ⟨a, _, h⟩ => (A.orbit d x y).2 ⟨a, h⟩)
  naturality d d' θ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact NatTrans.naturality_apply A.proj θ x

/-- The action of a class, as a map of simplicial sets. -/
def actHom (g : G) : A.kernelOrbits ⟶ A.kernelOrbits where
  app d := ↾(A.actClass g d)
  naturality d d' θ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨a, ha⟩ := A.component_surjective_all d g
      show A.actClass g d' (A.toKernelOrbits.app d' (E.map θ x)) =
        A.kernelOrbits.map θ (A.actClass g d (A.toKernelOrbits.app d x))
      rw [A.actClass_mk ((A.component_map θ a).trans ha), A.actClass_mk ha, ← A.act_map]
      rfl

/-- The free action of the discrete group on the orbits of the kernel. -/
def freeQuotient : FreeQuotient A.kernelOrbits Q G where
  proj := A.orbitsProj
  act := A.actHom
  act_one := by
    ext d x
    induction x using Quotient.inductionOn with
    | h x => exact (A.actClass_mk (map_one _) x).trans (by rw [A.act_one]; rfl)
  act_mul g g' := by
    ext d x
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨a, ha⟩ := A.component_surjective_all d g
      obtain ⟨b, hb⟩ := A.component_surjective_all d g'
      show A.actClass (g * g') d (A.toKernelOrbits.app d x) =
        A.actClass g d (A.actClass g' d (A.toKernelOrbits.app d x))
      rw [A.actClass_mk hb, A.actClass_mk ha,
        A.actClass_mk (a := a * b) (by rw [map_mul, ha, hb]), A.act_mul]
  free g x hx := by
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨a, ha⟩ := A.component_surjective_all (op ⦋0⦌) g
      obtain ⟨b, hb, h⟩ := Quotient.exact ((A.actClass_mk ha x).symm.trans hx)
      have e : b * a = 1 := A.free _ _ x (by rw [A.act_mul]; exact h)
      have he := congrArg (A.component (op ⦋0⦌)) e
      rwa [map_mul, hb, one_mul, map_one, ha] at he
  surjective d y := by
    obtain ⟨x, rfl⟩ := A.surjective d y
    exact ⟨A.toKernelOrbits.app d x, rfl⟩
  orbit d x y := by
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        constructor
        · intro h
          obtain ⟨a, rfl⟩ := (A.orbit d x y).1 h
          exact ⟨A.component d a, A.actClass_mk rfl x⟩
        · rintro ⟨g, h⟩
          obtain ⟨a, ha⟩ := A.component_surjective_all d g
          obtain ⟨b, -, hb⟩ := Quotient.exact ((A.actClass_mk ha x).symm.trans h)
          exact (A.orbit d x y).2 ⟨b * a, by rw [A.act_mul]; exact hb⟩

/-- **The quotient has a classifying trivial fibration to `BG`.** -/
theorem exists_classifyingMap (hE : SSet.trivialFibrations (toUnit E))
    (hA : SSet.trivialFibrations (toUnit A.kernel)) :
    ∃ f, A.freeQuotient.IsClassifying f ∧ SSet.trivialFibrations f :=
  A.freeQuotient.exists_classifyingMap (A.trivialFibrations_toUnit_kernelOrbits hE hA)

variable {E' Q' : SSet.{u}} {H : Type u} [Group H] (B : SimplicialAction E' Q' H)

/-- The map of kernel orbits of an equivariant map. -/
theorem exists_equivariant_orbitsMap (φ : G →* H) (σ : ∀ d, A.sym.obj d → B.sym.obj d)
    (hσ : ∀ d a, B.component d (σ d a) = φ (A.component d a)) (u : E ⟶ E') (v : Q ⟶ Q')
    (huv : A.proj ≫ v = u ≫ B.proj)
    (hu : ∀ d a x, u.app d (A.act d a x) = B.act d (σ d a) (u.app d x)) :
    ∃ u' : A.kernelOrbits ⟶ B.kernelOrbits,
      A.freeQuotient.proj ≫ v = u' ≫ B.freeQuotient.proj ∧
      ∀ g x, u'.app _ ((A.freeQuotient.act g).app (op ⦋0⦌) x) =
        (B.freeQuotient.act (φ g)).app _ (u'.app _ x) := by
  let u' : A.kernelOrbits ⟶ B.kernelOrbits :=
    { app := fun d => ↾(Quotient.map (u.app d) fun x y ⟨b, hb, h⟩ =>
        ⟨σ d b, by rw [hσ, hb, map_one], by rw [← hu, h]⟩)
      naturality := fun d d' θ => by
        ext x
        induction x using Quotient.inductionOn with
        | h x => exact congrArg (Quotient.mk _) (NatTrans.naturality_apply u θ x) }
  refine ⟨u', ?_, ?_⟩
  · ext d x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (fun χ => χ.app d x) huv
  · intro g x
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨b, hb⟩ := A.component_surjective_all (op ⦋0⦌) g
      show u'.app _ (A.actClass g _ (A.toKernelOrbits.app _ x)) =
        B.actClass (φ g) _ (u'.app _ (A.toKernelOrbits.app _ x))
      rw [A.actClass_mk hb]
      refine Eq.trans ?_ (B.actClass_mk ((hσ _ b).trans (congrArg φ hb)) _).symm
      exact congrArg (Quotient.mk _) (hu _ b x)

/-- **Naturality:** an equivariant map commutes with the classifying maps up to homotopy. -/
theorem nonempty_homotopy_natural (φ : G →* H) (σ : ∀ d, A.sym.obj d → B.sym.obj d)
    (hσ : ∀ d a, B.component d (σ d a) = φ (A.component d a)) (u : E ⟶ E') (v : Q ⟶ Q')
    (huv : A.proj ≫ v = u ≫ B.proj)
    (hu : ∀ d a x, u.app d (A.act d a x) = B.act d (σ d a) (u.app d x))
    {f : Q ⟶ barSSet G} (hf : A.freeQuotient.IsClassifying f) {f' : Q' ⟶ barSSet H}
    (hf' : B.freeQuotient.IsClassifying f') :
    Nonempty (SSet.Homotopy (f ≫ barMap φ) (v ≫ f')) := by
  obtain ⟨u', h, h'⟩ := A.exists_equivariant_orbitsMap B φ σ hσ u v huv hu
  exact A.freeQuotient.nonempty_homotopy_natural B.freeQuotient φ u' v h h' hf hf'

end SimplicialAction

end StableMappingClass.Classifying
