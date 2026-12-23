/-
The vacuum state of a lattice with boundary and the values of insertions on it.
-/
import Canon.Lemmas.StringNet.GappedBoundary.InsertionTerm
import Canon.Lemmas.TensorCat.GappedBoundary.VacuumVertex

/-!
# The vacuum state of a lattice with boundary

The vacuum has the unit class on the bulk edges, one simple class `m₀` on the boundary edges and
the unitors at the vertices; the vacuum coefficient is the product of its dual functionals at all
sites.

* `StringNet.SurfaceLattice.vacuum`, `StringNet.SurfaceLattice.vacuumFun`: the vacuum and its
  coefficient.
* `StringNet.SurfaceLattice.vacuumFun_siteMap`: the coefficient after site operators is the
  product over the sites.
* `StringNet.SurfaceLattice.vacuumFun_insertionTerm`: the coefficient of a term of an insertion.
* `StringNet.SurfaceLattice.vacuumFun_resolved_eq_zero`: only the vacuum labelling counts.
* `StringNet.SurfaceLattice.prod_ends`: the ends of the edges, vertex by vertex.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat GappedBoundary
open BoundaryLattice (endEdgeOf leavesOf)
open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsLocallyFinite k M] {V W E : Type*}

section Vertex

variable (hu : UnitScalar k C) {y : M} (hy : Function.Bijective (algebraMap k (End y)))

/-- The unitor as a spin at a bulk vertex with edges isomorphic to the unit object. -/
def unitorSpin (split : Bool) {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) :
    bulkSpin k split a b c :=
  match split with
  | true => splitUnitor ua ub uc
  | false => mergeUnitor ua ub uc

/-- The coefficient of the unitor in a spin at a bulk vertex. -/
def unitorCoeff (split : Bool) {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) :
    bulkSpin k split a b c →ₗ[k] k :=
  match split with
  | true => splitCoeff hu ua ub uc
  | false => mergeCoeff hu ua ub uc

variable (y) in
/-- The unitor as a spin at a boundary vertex whose bulk edge is isomorphic to the unit object. -/
def unitorBoundarySpin (split : Bool) {x : C} (ux : x ≅ 𝟙_ C) :
    boundarySpin k split x y y :=
  match split with
  | true => (λₗ[C] y).inv ≫ ux.inv ⊵ₗ y
  | false => ux.hom ⊵ₗ y ≫ (λₗ[C] y).hom

/-- The coefficient of the unitor in a spin at a boundary vertex. -/
def unitorBoundaryCoeff (split : Bool) {x : C} {m n : M} (ux : x ≅ 𝟙_ C) (vm : m ≅ y)
    (vn : n ≅ y) : boundarySpin k split x m n →ₗ[k] k :=
  match split with
  | true => outCoeff hy ux vm vn
  | false => inCoeff hy ux vm vn

end Vertex

/-- The products of functionals on the images of a pure tensor over four families. -/
theorem mulFun_map_tprod {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {U₁ : ι₁ → Type*} {U₂ : ι₂ → Type*} {U₃ : ι₃ → Type*} {U₄ : ι₄ → Type*}
    [∀ i, AddCommGroup (U₁ i)] [∀ i, Module k (U₁ i)] [∀ i, AddCommGroup (U₂ i)]
    [∀ i, Module k (U₂ i)] [∀ i, AddCommGroup (U₃ i)] [∀ i, Module k (U₃ i)]
    [∀ i, AddCommGroup (U₄ i)] [∀ i, Module k (U₄ i)]
    (f₁ : ∀ i, U₁ i →ₗ[k] k) (f₂ : ∀ i, U₂ i →ₗ[k] k) (f₃ : ∀ i, U₃ i →ₗ[k] k)
    (f₄ : ∀ i, U₄ i →ₗ[k] k) (g₁ : ∀ i, U₁ i →ₗ[k] U₁ i) (g₂ : ∀ i, U₂ i →ₗ[k] U₂ i)
    (g₃ : ∀ i, U₃ i →ₗ[k] U₃ i) (g₄ : ∀ i, U₄ i →ₗ[k] U₄ i)
    (x₁ : ∀ i, U₁ i) (x₂ : ∀ i, U₂ i) (x₃ : ∀ i, U₃ i) (x₄ : ∀ i, U₄ i) :
    mulFun (mulFun (piFun f₁) (piFun f₂)) (mulFun (piFun f₃) (piFun f₄))
        (TensorProduct.map (TensorProduct.map (PiTensorProduct.map g₁) (PiTensorProduct.map g₂))
          (TensorProduct.map (PiTensorProduct.map g₃) (PiTensorProduct.map g₄))
          ((PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) ⊗ₜ
            (PiTensorProduct.tprod k x₃ ⊗ₜ PiTensorProduct.tprod k x₄))) =
      ((∏ i, f₁ i (g₁ i (x₁ i))) * ∏ i, f₂ i (g₂ i (x₂ i))) *
        ((∏ i, f₃ i (g₃ i (x₃ i))) * ∏ i, f₄ i (g₄ i (x₄ i))) := by
  simp [mulFun, piFun]

variable (k C) (L : SurfaceLattice V W E) (m₀ : SimpleClass M)

/-- The vacuum labelling. -/
abbrev vacuumLabels : Labels C M (W := W) (E := E) :=
  (fun _ => SimpleClass.unit k C, fun _ => m₀)

open Classical in
/-- The vacuum state. -/
def vacuum : L.Space k C M :=
  ((PiTensorProduct.tprod k fun _ : E => Pi.single (SimpleClass.unit k C) (1 : k)) ⊗ₜ
      PiTensorProduct.tprod k fun _ : W => Pi.single m₀ (1 : k)) ⊗ₜ
    ((PiTensorProduct.tprod k fun v =>
        Pi.single (M := fun t : Fin 3 → SimpleClass C =>
            bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out)
          (fun _ => SimpleClass.unit k C)
          (unitorSpin (L.split v) (unitOutIso (k := k)) (unitOutIso (k := k))
            (unitOutIso (k := k)))) ⊗ₜ
      PiTensorProduct.tprod k fun w =>
        Pi.single (M := fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
            boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
          (SimpleClass.unit k C, m₀, m₀)
          (unitorBoundarySpin (k := k) m₀.out (L.boundarySplit w) (unitOutIso (k := k))))

variable [IsAlgClosed k] [Fintype V] [Fintype W] [Fintype E]

/-- The coefficient of the vacuum. -/
def vacuumFun : L.Space k C M →ₗ[k] k :=
  mulFun
    (mulFun (piFun fun _ : E => LinearMap.proj (φ := fun _ : SimpleClass C => k)
        (SimpleClass.unit k C))
      (piFun fun _ : W => LinearMap.proj (φ := fun _ : SimpleClass M => k) m₀))
    (mulFun
      (piFun fun v => unitorCoeff IsFusion.unit_end (L.split v) unitOutIso unitOutIso unitOutIso ∘ₗ
        LinearMap.proj (φ := fun t : Fin 3 → SimpleClass C =>
            bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out)
          (fun _ => SimpleClass.unit k C))
      (piFun fun w => unitorBoundaryCoeff (IsLocallyFinite.bijective_algebraMap_end k m₀.out)
          (L.boundarySplit w) (unitOutIso (k := k)) (Iso.refl _) (Iso.refl _) ∘ₗ
        LinearMap.proj (φ := fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
            boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
          (SimpleClass.unit k C, m₀, m₀)))

variable {k C}

open Classical in
/-- The coefficient of the vacuum after site operators is the product over all sites. -/
theorem vacuumFun_siteMap (fE : E → Module.End k (SimpleClass C → k))
    (fW : W → Module.End k (SimpleClass M → k)) (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    vacuumFun k C L m₀ (L.siteMap k C M fE fW fV fB (vacuum k C L m₀)) =
      (∏ e, fE e (Pi.single (SimpleClass.unit k C) 1) (SimpleClass.unit k C)) *
        (∏ w, fW w (Pi.single m₀ 1) m₀) *
      ((∏ v, unitorCoeff IsFusion.unit_end (L.split v) unitOutIso unitOutIso unitOutIso
          (fV v (Pi.single (fun _ => SimpleClass.unit k C)
            (unitorSpin (L.split v) (unitOutIso (k := k)) (unitOutIso (k := k))
            (unitOutIso (k := k))))
          fun _ => SimpleClass.unit k C)) *
        ∏ w, unitorBoundaryCoeff (IsLocallyFinite.bijective_algebraMap_end k m₀.out)
          (L.boundarySplit w) (unitOutIso (k := k)) (Iso.refl _) (Iso.refl _)
          (fB w (Pi.single (SimpleClass.unit k C, m₀, m₀)
            (unitorBoundarySpin (k := k) m₀.out (L.boundarySplit w) (unitOutIso (k := k))))
          (SimpleClass.unit k C, m₀, m₀))) := by
  exact mulFun_map_tprod _ _ _ _ fE fW fV fB _ _ _ _

section Term

variable {act : V → Prop} {actB : W → Prop} {l : Labels C M (W := W) (E := E)}
  (I : L.Insertion k C M l) (l' : Labels C M (W := W) (E := E))
  (ι : ∀ e, (l'.1 e).out ⟶ I.obj e) (π : ∀ e, I.obj e ⟶ (l'.1 e).out)
  (κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w) (ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out)

/-- A term between labels other than the vacuum ones has coefficient zero. -/
theorem vacuumFun_insertionTerm_eq_zero
    (h : l ≠ vacuumLabels k C m₀ ∨ l' ≠ vacuumLabels k C m₀) :
    vacuumFun k C L m₀ (insertionTerm act actB I l' ι π κ ρ (vacuum k C L m₀)) = 0 := by
  rw [insertionTerm, vacuumFun_siteMap]
  have h' : (∃ e, l.1 e ≠ SimpleClass.unit k C ∨ l'.1 e ≠ SimpleClass.unit k C) ∨
      ∃ w, l.2 w ≠ m₀ ∨ l'.2 w ≠ m₀ := by
    by_contra hc
    push Not at hc
    exact h.elim (fun hl => hl (Prod.ext (funext fun e => (hc.1 e).1) (funext fun w => (hc.2 w).1)))
      fun hl => hl (Prod.ext (funext fun e => (hc.1 e).2) (funext fun w => (hc.2 w).2))
  refine mul_eq_zero_of_left ?_ _
  obtain ⟨e, he⟩ | ⟨w, hw⟩ := h'
  · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ e) ?_) _
    obtain he | he := he <;> simp [relabel, he, Ne.symm he]
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w) ?_)
    obtain hw | hw := hw <;> simp [relabel, hw, Ne.symm hw]

section Resolved

variable [IsSemisimple M] [DecidableEq E] [DecidableEq W]

/-- A resolved insertion at labels other than the vacuum ones has coefficient zero. -/
theorem vacuumFun_resolved_eq_zero (θ : ∀ e, I.obj e ⟶ I.obj e)
    (η : ∀ w, I.bdryObj w ⟶ I.bdryObj w) (h : l ≠ vacuumLabels k C m₀) :
    vacuumFun k C L m₀ (resolved act actB I θ η (vacuum k C L m₀)) = 0 := by
  simp only [resolved, sumTerm, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    vacuumFun_insertionTerm_eq_zero L m₀ I _ _ _ _ _ (.inl h)

end Resolved

end Term

section Vacuum

variable {act : V → Prop} {actB : W → Prop} (hact : ∀ v, act v) (hactB : ∀ w, actB w)
  (I : L.Insertion k C M (vacuumLabels k C m₀)) (l' : Labels C M (W := W) (E := E))
  (hl : ∀ e, l'.1 e = SimpleClass.unit k C) (hl' : ∀ w, l'.2 w = m₀)
  (ι : ∀ e, (l'.1 e).out ⟶ I.obj e) (π : ∀ e, I.obj e ⟶ (l'.1 e).out)
  (κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w) (ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out)

omit [Fintype V] [Fintype W] [Fintype E] [IsLocallyFinite k M] [IsAlgClosed k] in
/-- The vacuum entry of a bulk site with a single component. -/
theorem unitorCoeff_single (split : Bool) {t : Fin 3 → SimpleClass C}
    (ht : ∀ i, t i = SimpleClass.unit k C) [DecidableEq (Fin 3 → SimpleClass C)]
    (x : bulkSpin k split (t 0).out (t 1).out (t 2).out) :
    unitorCoeff IsFusion.unit_end split unitOutIso unitOutIso unitOutIso
        (Pi.single (M := fun t : Fin 3 → SimpleClass C =>
          bulkSpin k split (t 0).out (t 1).out (t 2).out) t x fun _ => SimpleClass.unit k C) =
      unitorCoeff IsFusion.unit_end split (unitIsoOf (ht 0)) (unitIsoOf (ht 1)) (unitIsoOf (ht 2))
        x := by
  obtain rfl : t = fun _ => SimpleClass.unit k C := funext ht
  simp [unitIsoOf]

omit [Fintype V] [Fintype W] [Fintype E] in
/-- The vacuum entry of a boundary site with a single component. -/
theorem unitorBoundaryCoeff_single (split : Bool) {a : SimpleClass C} {b c : SimpleClass M}
    (ha : a = SimpleClass.unit k C) (hb : b = m₀) (hc : c = m₀)
    [DecidableEq (SimpleClass C × SimpleClass M × SimpleClass M)]
    (x : boundarySpin k split a.out b.out c.out) :
    unitorBoundaryCoeff (IsLocallyFinite.bijective_algebraMap_end k m₀.out) split
        (unitOutIso (k := k)) (Iso.refl _) (Iso.refl _)
        (Pi.single (M := fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin k split t.1.out t.2.1.out t.2.2.out) (a, b, c) x
          (SimpleClass.unit k C, m₀, m₀)) =
      unitorBoundaryCoeff (IsLocallyFinite.bijective_algebraMap_end k m₀.out) split (unitIsoOf ha)
        (eqToIso (congrArg SimpleClass.out hb)) (eqToIso (congrArg SimpleClass.out hc)) x := by
  subst ha hb hc
  simp [unitIsoOf]

include hact hactB in
/-- **The coefficient of a term between vacuum labels** is the product over the vertices. -/
theorem vacuumFun_insertionTerm :
    vacuumFun k C L m₀ (insertionTerm act actB I l' ι π κ ρ (vacuum k C L m₀)) =
      (∏ v, unitorCoeff IsFusion.unit_end (L.split v) (unitIsoOf (hl (L.leg v 0)))
          (unitIsoOf (hl (L.leg v 1))) (unitIsoOf (hl (L.leg v 2)))
          (bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
            (ι (L.leg v 2), π (L.leg v 2))
            (I.bulk v (unitorSpin (L.split v) (unitOutIso (k := k)) (unitOutIso (k := k))
            (unitOutIso (k := k)))))) *
        ∏ w, unitorBoundaryCoeff (IsLocallyFinite.bijective_algebraMap_end k m₀.out)
          (L.boundarySplit w) (unitIsoOf (hl (L.boundaryLeg w)))
          (eqToIso (congrArg SimpleClass.out (hl' (L.next.symm w))))
          (eqToIso (congrArg SimpleClass.out (hl' w)))
          (boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
            (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, ρ w)
            (I.bdry w (unitorBoundarySpin (k := k) m₀.out (L.boundarySplit w) (unitOutIso (k := k))))) := by
  classical
  rw [insertionTerm, vacuumFun_siteMap]
  rw [Finset.prod_eq_one (fun e _ => by simp [relabel, hl]),
    Finset.prod_eq_one (fun w _ => by simp [relabel, hl']), one_mul, one_mul]
  refine congrArg₂ _ (Finset.prod_congr rfl fun v _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
  · simp only [bulkFactor, if_pos (hact v), LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same]
    exact unitorCoeff_single _ (fun i => hl _) _
  · simp only [bdryFactor, if_pos (hactB w), LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same]
    exact unitorBoundaryCoeff_single m₀ _ (hl _) (hl' _) (hl' _) _

end Vacuum

section Ends

variable {R : Type*} [CommMonoid R]

/-- A product over the ends of the edges, vertex by vertex. -/
theorem prod_ends (a : E → Bool → R) :
    (∏ v, a (L.leg v 0) (!L.split v) * a (L.leg v 1) (L.split v) * a (L.leg v 2) (L.split v)) *
        ∏ w, a (L.boundaryLeg w) (L.boundarySplit w) =
      ∏ e, a e true * a e false := by
  classical
  have hb : Function.Bijective fun x : V × Fin 3 ⊕ W =>
      (endEdgeOf L.leg L.boundaryLeg x, leavesOf L.split L.boundarySplit x) := by
    refine ⟨fun x y h => L.end_unique (congrArg Prod.fst h) (congrArg Prod.snd h), fun z => ?_⟩
    obtain ⟨x, hx, -⟩ := L.existsUnique_end z.1 z.2
    exact ⟨x, Prod.ext hx.1 hx.2⟩
  have h := hb.prod_comp fun z : E × Bool => a z.1 z.2
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_three,
    Fintype.prod_bool, endEdgeOf, leavesOf, Sum.elim_inl, Sum.elim_inr] at h
  simpa using h

end Ends

end StringNet.SurfaceLattice
