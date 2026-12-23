/-
Finitely many separable algebra structures on an object of a linear monoidal category.
-/
import Canon.Lemmas.AlgebraicGeometry.OpenOrbits
import Canon.Lemmas.Ocneanu.HomPoly
import Canon.Lemmas.TensorCat.FullCentre.Existence

/-!
# Rigidity of separable algebras

Let `C` be a linear monoidal category with finite-dimensional spaces of morphisms over an
algebraically closed field. An object carries only finitely many separable algebra structures up
to isomorphism (`TensorCat.AlgebraRigidity.exists_finite_separable_algebras`).

Route: the structures are a subset of the zero set of a polynomial map on the finite-dimensional
space of pairs of a multiplication and a unit, stable under the units of the algebra of
endomorphisms of the object. A separable algebra has no second Hochschild cohomology
(`TensorCat.AlgebraRigidity.exists_end_of_linearised`: with `c` the value at the unit of a
bimodule section of the multiplication, a cocycle `a` is the coboundary of `x ↦ c₁ a(c₂, x)`), so
the tangent maps of the orbit maps are surjective and the orbits are open, hence finite in number.
-/

universe w v u

open CategoryTheory MonoidalCategory

open scoped MonObj

namespace TensorCat.AlgebraRigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

section Cohomology

variable [Preadditive C] [MonoidalPreadditive C] [MonObj X]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The value at the unit of a bimodule section of the multiplication commutes with the algebra. -/
theorem casimir {s : X ⟶ X ⊗ X}
    (hl : X ◁ s ≫ (α_ X X X).inv ≫ μ[X] ▷ X = μ[X] ≫ s)
    (hr : s ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = μ[X] ≫ s) :
    X ◁ (η[X] ≫ s) ≫ (α_ X X X).inv ≫ μ[X] ▷ X = (ρ_ X).hom ≫ s ∧
      (η[X] ≫ s) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = (λ_ X).hom ≫ s := by
  constructor
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl, MonObj.mul_one_assoc]
  · rw [comp_whiskerRight_assoc, hr, MonObj.one_mul_assoc]

/-- **A separable algebra has no infinitesimal deformations.** A first-order change `a` of the
multiplication and `b` of the unit satisfying the linearised associativity and left unit laws is
the first-order transport of the algebra by an endomorphism. -/
theorem exists_end_of_linearised (h : IsSeparableAlgebra X) (a : X ⊗ X ⟶ X) (b : 𝟙_ C ⟶ X)
    (hassoc : a ▷ X ≫ μ[X] + μ[X] ▷ X ≫ a =
      (α_ X X X).hom ≫ X ◁ a ≫ μ[X] + (α_ X X X).hom ≫ X ◁ μ[X] ≫ a)
    (hunit : b ▷ X ≫ μ[X] + η[X] ▷ X ≫ a = 0) :
    ∃ h : X ⟶ X, a = μ[X] ≫ h - (h ▷ X ≫ μ[X] + X ◁ h ≫ μ[X]) ∧ b = η[X] ≫ h := by
  obtain ⟨s, hs, hl, hr⟩ := h
  let c : 𝟙_ C ⟶ X ⊗ X := η[X] ≫ s
  have hc : c ≫ μ[X] = η[X] := by simp only [c, Category.assoc, hs, Category.comp_id]
  obtain ⟨hcl, hcr⟩ := casimir hl hr
  let f : X ⟶ X := (λ_ X).inv ≫ c ▷ X ≫ (α_ X X X).hom ≫ X ◁ a ≫ μ[X]
  let P : X ⊗ X ⟶ X ⊗ ((X ⊗ X) ⊗ X) :=
    (λ_ (X ⊗ X)).inv ≫ c ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv
  have hm : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by
    rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  have h1 : P ≫ X ◁ (a ▷ X ≫ μ[X]) ≫ μ[X] = f ▷ X ≫ μ[X] := by
    simp only [P, f, MonoidalCategory.whiskerLeft_comp, Category.assoc, hm]
    monoidal
  have hf : X ◁ f ≫ μ[X] = s ▷ X ≫ (α_ X X X).hom ≫ X ◁ a ≫ μ[X] := by
    calc X ◁ f ≫ μ[X]
        = X ◁ ((λ_ X).inv ≫ c ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv ≫
            ((X ⊗ X) ◁ a ≫ μ[X] ▷ X) ≫ μ[X] := by
          simp only [f, MonoidalCategory.whiskerLeft_comp, Category.assoc, hm]
          monoidal
      _ = ((ρ_ X).inv ≫ X ◁ c ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ▷ X ≫ (α_ X X X).hom ≫
            X ◁ a ≫ μ[X] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by rw [hcl, Iso.inv_hom_id_assoc]
  have h2 : P ≫ X ◁ (μ[X] ▷ X ≫ a) ≫ μ[X] = X ◁ f ≫ μ[X] := by
    rw [hf]
    calc P ≫ X ◁ (μ[X] ▷ X ≫ a) ≫ μ[X]
        = ((λ_ X).inv ≫ c ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]) ▷ X ≫ (α_ X X X).hom ≫
            X ◁ a ≫ μ[X] := by
          simp only [P]
          monoidal
      _ = _ := by rw [hcr, Iso.inv_hom_id_assoc]
  have hP : ∀ g : X ⊗ (X ⊗ X) ⟶ X, P ≫ X ◁ ((α_ X X X).hom ≫ g) =
      (λ_ (X ⊗ X)).inv ≫ c ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ g := fun g => by
    simp only [P, MonoidalCategory.whiskerLeft_comp]
    monoidal
  have h3 : P ≫ X ◁ ((α_ X X X).hom ≫ X ◁ a ≫ μ[X]) ≫ μ[X] = a := by
    rw [reassoc_of% (hP (X ◁ a ≫ μ[X]))]
    calc _ = (λ_ (X ⊗ X)).inv ≫ (c ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ a) ≫ μ[X] ▷ X ≫ μ[X] := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hm]
          monoidal
      _ = a ≫ (λ_ X).inv ≫ (c ≫ μ[X]) ▷ X ≫ μ[X] := by
          rw [← whisker_exchange]
          monoidal
      _ = a := by rw [hc, MonObj.one_mul, Iso.inv_hom_id, Category.comp_id]
  have h4 : P ≫ X ◁ ((α_ X X X).hom ≫ X ◁ μ[X] ≫ a) ≫ μ[X] = μ[X] ≫ f := by
    rw [reassoc_of% (hP (X ◁ μ[X] ≫ a))]
    calc _ = (λ_ (X ⊗ X)).inv ≫ (c ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ μ[X]) ≫ (α_ X X X).hom ≫
          X ◁ a ≫ μ[X] := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [f]
          monoidal
  have key : f ▷ X ≫ μ[X] + X ◁ f ≫ μ[X] = a + μ[X] ≫ f := by
    have := congrArg (fun t => P ≫ X ◁ t ≫ μ[X]) hassoc
    simpa only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      h1, h2, h3, h4] using this
  have ha : a = f ▷ X ≫ μ[X] + X ◁ f ≫ μ[X] - μ[X] ≫ f := eq_sub_of_add_eq key.symm
  have he : η[X] ▷ X ≫ a = (η[X] ≫ f) ▷ X ≫ μ[X] := by
    rw [ha, Preadditive.comp_sub, Preadditive.comp_add, MonObj.one_mul_assoc,
      ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
      ← leftUnitor_naturality]
    abel
  have hb : b + η[X] ≫ f = 0 := by
    have h0 : (b + η[X] ≫ f) ▷ X ≫ μ[X] = 0 := by
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, ← he]
      exact hunit
    have h' : 𝟙_ C ◁ η[X] ≫ (b + η[X] ≫ f) ▷ X ≫ μ[X] =
        (ρ_ (𝟙_ C)).hom ≫ (b + η[X] ≫ f) := by
      rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_naturality]
    rw [h0, Limits.comp_zero] at h'
    rw [← cancel_epi (ρ_ (𝟙_ C)).hom, Limits.comp_zero, h']
  refine ⟨-f, ?_, ?_⟩
  · have hr' : (-f) ▷ X = -(f ▷ X) := (tensorRight X).map_neg
    have hl' : X ◁ (-f) = -(X ◁ f) := (tensorLeft X).map_neg
    rw [hr', hl', ha, Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.neg_comp]
    abel
  · rw [Preadditive.comp_neg, eq_neg_iff_add_eq_zero]
    exact hb

end Cohomology

section Orbits

variable (X)

/-- The pairs of a multiplication and a unit. -/
abbrev Structure : Type v := (X ⊗ X ⟶ X) × (𝟙_ C ⟶ X)

variable {X}

/-- A pair is a separable algebra structure. -/
def IsSeparableStructure (x : Structure X) : Prop :=
  ∃ R : MonObj X, R.mul = x.1 ∧ R.one = x.2 ∧ @IsSeparableAlgebra C _ _ X R

/-- The transport of a pair by an endomorphism `u` with inverse `v`. -/
def transport (x : End X × End X × Structure X) : Structure X :=
  ((x.2.1 ▷ X ≫ X ◁ x.2.1) ≫ x.2.2.1 ≫ x.1, x.2.2.2 ≫ x.1)

theorem transport_one (x : Structure X) : transport (1, 1, x) = x := by
  simp [transport, End.one_def]

theorem transport_mul (u u' : (End X)ˣ) (x : Structure X) :
    transport ((↑(u * u') : End X), (↑(u * u')⁻¹ : End X), x) =
      transport ((↑u : End X), (↑u⁻¹ : End X), transport ((↑u' : End X), (↑u'⁻¹ : End X), x)) := by
  simp only [transport, Units.val_mul, mul_inv_rev, End.mul_def, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Prod.mk.injEq]
  exact ⟨by rw [whisker_exchange_assoc], trivial⟩

/-- The automorphism of an invertible endomorphism. -/
def isoOfUnit (u : (End X)ˣ) : X ≅ X := ⟨(↑u : End X), (↑u⁻¹ : End X), u.inv_mul, u.mul_inv⟩

/-- The transport by an automorphism of a separable algebra structure is one. -/
theorem isSeparableStructure_transport (u : (End X)ˣ) {x : Structure X}
    (h : IsSeparableStructure x) :
    IsSeparableStructure (transport ((↑u : End X), (↑u⁻¹ : End X), x)) := by
  obtain ⟨R, h1, h2, h3⟩ := h
  let _ := R
  refine ⟨MonObj.ofIso (isoOfUnit u), ?_, ?_, ?_⟩
  · simp only [MonObj.ofIso_mul, transport, ← h1, isoOfUnit, MonoidalCategory.tensorHom_def]
  · simp only [MonObj.ofIso_one, transport, ← h2, isoOfUnit]
  · let e := isoOfUnit u
    exact @FullCentre.isSeparableAlgebra_of_iso C _ _ X X R (MonObj.ofIso e) e (isMonHom_ofIso e) h3

variable [Preadditive C]

/-- The failure of a pair to be associative and unital. -/
def defect (x : Structure X) :
    ((X ⊗ X) ⊗ X ⟶ X) × (𝟙_ C ⊗ X ⟶ X) × (X ⊗ 𝟙_ C ⟶ X) :=
  (x.1 ▷ X ≫ x.1 - (α_ X X X).hom ≫ X ◁ x.1 ≫ x.1,
    x.2 ▷ X ≫ x.1 - (λ_ X).hom, X ◁ x.2 ≫ x.1 - (ρ_ X).hom)

theorem defect_eq_zero {x : Structure X} (h : IsSeparableStructure x) : defect x = 0 := by
  obtain ⟨R, h1, h2, -⟩ := h
  simp only [defect, ← h1, ← h2]
  simp [MonObj.mul_assoc]

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ Y Z : C, Module.Finite k (Y ⟶ Z)]

theorem isPolyMap_defect : PolyMap.IsPolyMap k (defect (X := X)) :=
  ((PolyMap.isPolyMap_fst.whiskerRight X).homComp PolyMap.isPolyMap_fst |>.sub
      ((PolyMap.isPolyMap_const (α_ X X X).hom).homComp
        ((PolyMap.isPolyMap_fst.whiskerLeft X).homComp PolyMap.isPolyMap_fst))).prodMk
    (((PolyMap.isPolyMap_snd.whiskerRight X).homComp PolyMap.isPolyMap_fst |>.sub
        (PolyMap.isPolyMap_const (λ_ X).hom)).prodMk
      ((PolyMap.isPolyMap_snd.whiskerLeft X).homComp PolyMap.isPolyMap_fst |>.sub
        (PolyMap.isPolyMap_const (ρ_ X).hom)))

/-- The derivative of the defect, and the linearised laws at its kernel. -/
theorem exists_hasPolyDeriv_defect (x : Structure X) :
    ∃ L, PolyMap.HasPolyDeriv k (defect (X := X)) x L ∧ ∀ δ : Structure X, L δ = 0 →
      (δ.1 ▷ X ≫ x.1 + x.1 ▷ X ≫ δ.1 =
        (α_ X X X).hom ≫ X ◁ δ.1 ≫ x.1 + (α_ X X X).hom ≫ X ◁ x.1 ≫ δ.1) ∧
      δ.2 ▷ X ≫ x.1 + x.2 ▷ X ≫ δ.1 = 0 := by
  have hf := (LinearMap.fst k (X ⊗ X ⟶ X) (𝟙_ C ⟶ X)).hasPolyDeriv x
  have hg := (LinearMap.snd k (X ⊗ X ⟶ X) (𝟙_ C ⟶ X)).hasPolyDeriv x
  refine ⟨_, ((((hf.whiskerRight X).homComp hf).sub
      ((PolyMap.hasPolyDeriv_const (α_ X X X).hom x).homComp
        ((hf.whiskerLeft X).homComp hf))).prodMk
    ((((hg.whiskerRight X).homComp hf).sub (PolyMap.hasPolyDeriv_const (λ_ X).hom x)).prodMk
      (((hg.whiskerLeft X).homComp hf).sub (PolyMap.hasPolyDeriv_const (ρ_ X).hom x)))), ?_⟩
  intro δ hδ
  have h1 := congrArg Prod.fst hδ
  have h2 := congrArg (fun t => t.2.1) hδ
  simp [Preadditive.comp_add, sub_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem isPolyMap_transport : PolyMap.IsPolyMap k (transport (X := X)) := by
  have hu : PolyMap.IsPolyMap k fun x : End X × End X × Structure X => (x.1 : X ⟶ X) :=
    PolyMap.isPolyMap_fst
  have hv : PolyMap.IsPolyMap k fun x : End X × End X × Structure X => (x.2.1 : X ⟶ X) :=
    PolyMap.isPolyMap_fst.comp PolyMap.isPolyMap_snd
  have hs : PolyMap.IsPolyMap k fun x : End X × End X × Structure X => x.2.2 :=
    PolyMap.isPolyMap_snd.comp PolyMap.isPolyMap_snd
  exact (((hv.whiskerRight X).homComp (hv.whiskerLeft X)).homComp
    ((PolyMap.isPolyMap_fst.comp hs).homComp hu)).prodMk
    ((PolyMap.isPolyMap_snd.comp hs).homComp hu)

/-- The derivative of the transport at the identity, in the directions of the group. -/
theorem exists_hasPolyDeriv_transport (x : Structure X) :
    ∃ L, PolyMap.HasPolyDeriv k (transport (X := X)) (1, 1, x) L ∧
      ∀ h : End X, L (h, -h, 0) =
        (x.1 ≫ (show X ⟶ X from h) - ((show X ⟶ X from h) ▷ X ≫ x.1 + X ◁ (show X ⟶ X from h) ≫ x.1),
          x.2 ≫ (show X ⟶ X from h)) := by
  let y : End X × End X × Structure X := (1, 1, x)
  let pu : End X × End X × Structure X →ₗ[k] (X ⟶ X) :=
    { toFun := fun z => z.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pv : End X × End X × Structure X →ₗ[k] (X ⟶ X) :=
    { toFun := fun z => z.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pm : End X × End X × Structure X →ₗ[k] (X ⊗ X ⟶ X) :=
    { toFun := fun z => z.2.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pe : End X × End X × Structure X →ₗ[k] (𝟙_ C ⟶ X) :=
    { toFun := fun z => z.2.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hv := pv.hasPolyDeriv y
  refine ⟨_, (((hv.whiskerRight X).homComp (hv.whiskerLeft X)).homComp
    ((pm.hasPolyDeriv y).homComp (pu.hasPolyDeriv y))).prodMk
      ((pe.hasPolyDeriv y).homComp (pu.hasPolyDeriv y)), fun h => ?_⟩
  have hr' : (-(show X ⟶ X from h)) ▷ X = -((show X ⟶ X from h) ▷ X) := (tensorRight X).map_neg
  have hl' : X ◁ (-(show X ⟶ X from h)) = -(X ◁ (show X ⟶ X from h)) := (tensorLeft X).map_neg
  simp [y, pu, pv, pm, pe, End.one_def, hr', hl']
  abel

/-- **Separable algebras are rigid.** Over an algebraically closed field an object carries only
finitely many separable algebra structures up to isomorphism. -/
theorem exists_finite_separable_algebras [IsAlgClosed k] (X : C) :
    ∃ (n : ℕ) (R : Fin n → Mon C), ∀ Q : Mon C, IsSeparableAlgebra Q.X → Nonempty (Q.X ≅ X) →
      ∃ i, Nonempty (Q ≅ R i) := by
  have : Module.Finite k (End X) := inferInstanceAs (Module.Finite k (X ⟶ X))
  choose dp hdp hker using exists_hasPolyDeriv_defect k (X := X)
  choose da hda hval using exists_hasPolyDeriv_transport k (X := X)
  obtain ⟨s, hsΞ, hs⟩ := PolyMap.finite_orbits_of_tangent_surjective (defect (X := X))
    (isPolyMap_defect k) transport (isPolyMap_transport k) {x | IsSeparableStructure x}
    (fun x hx => defect_eq_zero hx) (fun x _ => transport_one x)
    (fun u u' x _ => transport_mul u u' x) (fun u x hx => isSeparableStructure_transport u hx)
    dp (fun x _ => hdp x) da (fun x _ => hda x) fun x hx δ hδ => by
      obtain ⟨R, h1, h2, h3⟩ := hx
      let _ := R
      obtain ⟨ha, hb⟩ := hker x δ hδ
      rw [← h1] at ha hb
      rw [← h2] at hb
      obtain ⟨h, e1, e2⟩ := exists_end_of_linearised h3 δ.1 δ.2 ha hb
      exact ⟨h, (hval x h).trans (Prod.ext (e1.trans (by rw [← h1])).symm
        (e2.trans (by rw [← h2])).symm)⟩
  have hR : ∀ y : s, ∃ R : MonObj X, R.mul = y.1.1 ∧ R.one = y.1.2 := fun y =>
    let ⟨R, h1, h2, _⟩ := hsΞ (Finset.mem_coe.2 y.2)
    ⟨R, h1, h2⟩
  choose R hR1 hR2 using hR
  refine ⟨s.card, fun i => @Mon.mk C _ _ X (R (s.equivFin.symm i)), ?_⟩
  intro Q hQ ⟨φ⟩
  let _ : MonObj X := MonObj.ofIso φ
  have hQ' : IsSeparableAlgebra X :=
    @FullCentre.isSeparableAlgebra_of_iso C _ _ Q.X X Q.mon (MonObj.ofIso φ) φ (isMonHom_ofIso φ) hQ
  obtain ⟨y, hy, u, hu⟩ := hs (μ[X], η[X]) ⟨inferInstance, rfl, rfl, hQ'⟩
  refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
  let e : X ≅ X := isoOfUnit u
  dsimp only
  rw [show (s.equivFin.symm (s.equivFin ⟨y, hy⟩)) = ⟨y, hy⟩ from Equiv.symm_apply_apply _ _]
  refine ⟨(Mon.mkIso (M := @Mon.mk C _ _ X (R ⟨y, hy⟩)) (N := Q) (e ≪≫ φ.symm) ?_ ?_).symm⟩
  · change (R ⟨y, hy⟩).one ≫ e.hom ≫ φ.inv = η[Q.X]
    rw [hR2, ← Category.assoc, show y.2 ≫ e.hom = η[X] from congrArg Prod.snd hu,
      MonObj.ofIso_one, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change (R ⟨y, hy⟩).mul ≫ e.hom ≫ φ.inv = ((e ≪≫ φ.symm).hom ⊗ₘ (e ≪≫ φ.symm).hom) ≫ μ[Q.X]
    have h := congrArg Prod.fst hu
    simp only [transport, ← MonoidalCategory.tensorHom_def] at h
    rw [hR1, ← cancel_epi (e.inv ⊗ₘ e.inv)]
    have h' : (e.inv ⊗ₘ e.inv) ≫ y.1 ≫ e.hom = μ[X] := h
    rw [reassoc_of% h', MonObj.ofIso_mul]
    simp [tensorHom_comp_tensorHom_assoc]

end Orbits

end TensorCat.AlgebraRigidity
