import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture
import Canon.Lemmas.MainEquivalence.Push.SectionOrders
import Canon.Lemmas.MainEquivalence.StandardChains.GluedMaps
import Canon.Lemmas.MainEquivalence.Zeros.DivisorMap

/-!
# Frames on the disc around the zeros of a section

Let a line on a curve over a base have a section with finitely many zeros, which may meet.  Smooth
locally on the base the line has a frame on the disc around the zeros in which the section is a
product of equations of the zeros.

## Main results

* `MainEquivalence.exists_smooth_tupleFrames`: bundles have frames on the disc around a tuple.
* `MainEquivalence.SectionOfLine.HasZeros.exists_tupleFrame`: frames of a bundle and of a line with
  a section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence
open LanglandsStatement.PuncturedDiscData (functionsFunctor testHom_comp)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype ι] in
theorem punctured_tupleDisc_empty [Finite ι] {A : CommAlgCat.{u} k} (x : ι → (testScheme A ⟶ X)) :
    (tupleDisc x ∅).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem (by simp)

/-- **Bundles have frames on the disc around a tuple of points** after a smooth cover of the
parameters and every further change of them. -/
theorem exists_smooth_tupleFrames [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {J : Type} [Finite J] {A : CommAlgCat.{u} k}
    (x : ULift.{u} ι → (testScheme A ⟶ X))
    (L : J → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)) :
    ∃ (W : CommAlgCat.{u} k) (φ : A ⟶ W), φ.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap φ.hom.toRingHom) ∧
      ∀ {B : CommAlgCat.{u} k} (g : A ⟶ B) (g' : W ⟶ B) (_ : φ ≫ g' = g)
        {y : ULift.{u} ι → (testScheme B ⟶ X)} (_ : ∀ i, y i = testHom g ≫ x i) (j : J),
        ∃ l : tupleDiscScheme (y ∘ ULift.up) ∅ ⟶ (L j).tot,
          l ≫ (L j).proj = tupleDiscToCurve y ≫ X ◁ testHom g := by
  induction J using Finite.induction_empty_option generalizing A with
  | @of_equiv J J' e h =>
    obtain ⟨W, φ, h₁, h₂, h₃⟩ := h x (L ∘ e)
    refine ⟨W, φ, h₁, h₂, fun g g' hg y hy j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    exact h₃ g g' hg hy j
  | h_empty =>
    refine ⟨A, 𝟙 A, ?_, fun p => ⟨p, rfl⟩, fun _ _ _ _ _ j => j.elim⟩
    exact RingHom.Smooth.of_bijective Function.bijective_id
  | @h_option J _ h =>
    let D := tupleDisc (x ∘ ULift.up) ∅
    obtain ⟨W, φ, h₁, h₂, h₃⟩ := LanglandsTheory.exists_section_after_smooth_cover D
      (punctured_tupleDisc_empty _) ((L none).pullback (tupleDiscToCurve x))
    obtain ⟨W', φ', h₁', h₂', h₃'⟩ := h (fun i => testHom φ ≫ x i)
      fun j => (L (some j)).pullback (X ◁ testHom φ)
    refine ⟨W', φ ≫ φ', h₁.comp h₁', h₂.comp h₂', fun g g' hg y hy j => ?_⟩
    cases j with
    | none =>
      obtain ⟨s, hs⟩ := h₃ (tupleDisc (y ∘ ULift.up) ∅)
        (tupleDiscHom g (fun i => hy ⟨i⟩) subset_rfl) (punctured_tupleDisc_empty _) (φ' ≫ g')
        ((Category.assoc _ _ _).symm.trans hg)
      refine ⟨s ≫ (L none).pullbackFst _, ?_⟩
      rw [Category.assoc, (L none).pullbackFst_proj, reassoc_of% hs]
      exact tupleDiscMap_toCurve g hy
    | some j =>
      have hg' : φ ≫ φ' ≫ g' = g := (Category.assoc _ _ _).symm.trans hg
      obtain ⟨l, hl⟩ := h₃' (φ' ≫ g') g' rfl (y := y) (fun i => by
        rw [hy, ← hg', testHom_comp, Category.assoc]) j
      refine ⟨l ≫ (L (some j)).pullbackFst _, ?_⟩
      rw [Category.assoc, (L (some j)).pullbackFst_proj, reassoc_of% hl, ← hg', testHom_comp φ,
        MonoidalCategory.whiskerLeft_comp]

/-- The ideal of the zeros of a section on a disc that has a frame of the line. -/
theorem SectionOfLine.HasZeros.comap_tupleDisc {A B : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s : SectionOfLine ℓ} {I : Type*}
    [Fintype I] {z : I → (testScheme A ⟶ X)} (hs : s.HasZeros z) {g : A ⟶ B}
    {y : ULift.{u} ι → (testScheme B ⟶ X)} {l : tupleDiscScheme (y ∘ ULift.up) ∅ ⟶ ℓ.tot}
    (hl : l ≫ ℓ.proj = tupleDiscToCurve y ≫ X ◁ testHom g) :
    (graphsIdeal fun i => testHom g ≫ z i).comap (tupleDiscToCurve y).left =
      .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso _).inv (lineMonoidEquiv
        (A := functionsFunctor.obj (tupleDisc (y ∘ ULift.up) ∅)) (l ≫ s.toFun))}) := by
  have h₁ := congrArg (fun J => J.comap l.left) hs
  simp only [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left] at h₁
  rw [hl, Over.comp_left, Scheme.IdealSheafData.comap_comp] at h₁
  have h₂ := comap_graphsIdeal (X := X) (testHom g) z
  refine (congrArg (Scheme.IdealSheafData.comap · (tupleDiscToCurve y).left) h₂.symm).trans
    (h₁.trans (Scheme.IdealSheafData.ext_of_isAffine ?_))
  exact (ideal_comap_lineZero_top _).trans
    (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm

/-- On an affine scheme, equations of ideals multiply. -/
theorem comap_prod_eq_ofIdealTop {R : CommRingCat.{u}} {Y : Scheme.{u}} (t : Spec R ⟶ Y)
    {J : Type*} [Fintype J] {I : J → Y.IdealSheafData} {f : J → R} (h : ∀ j, (I j).comap t =
      .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv (f j)})) :
    (∏ j, I j).comap t = .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv (∏ j, f j)}) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, map_one, Ideal.span_singleton_one, ← Ideal.one_eq_top]
    exact (Scheme.IdealSheafData.comap_top _).trans
      (map_one (Scheme.IdealSheafData.equivOfIsAffine (X := Spec R)).symm).symm
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Scheme.IdealSheafData.comap_mul, ih, map_mul,
      h, ← Ideal.span_singleton_mul_span_singleton]
    exact (map_mul (Scheme.IdealSheafData.equivOfIsAffine (X := Spec R)).symm _ _).symm

/-- The product of equations of points generates the ideal of the points. -/
theorem IsDiscEquation.comap_graphsIdeal {A : CommAlgCat.{u} k}
    {x : ULift.{u} ι → (testScheme A ⟶ X)}
    {f : ι → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅)} (hf : IsDiscEquation x f) :
    (graphsIdeal x).comap (tupleDiscToCurve x).left =
      .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso _).inv (∏ i, f i)}) := by
  refine Eq.trans ?_ (comap_prod_eq_ofIdealTop (tupleDiscToCurve x).left hf)
  exact congrArg (Scheme.IdealSheafData.comap · (tupleDiscToCurve x).left) (Fintype.prod_equiv
    Equiv.ulift _ (fun i => graphsIdeal fun _ : PUnit.{u + 1} => x ⟨i⟩)
      fun j => by rw [graphsIdeal, Fintype.prod_unique]; rfl)

/-- An equation of an ideal is invertible off the zeros of the ideal. -/
theorem isUnit_of_comap_eq_top {R S : CommRingCat.{u}} {Y : Scheme.{u}} {t : Spec R ⟶ Y} {g : R ⟶ S}
    {I : Y.IdealSheafData} {a : R}
    (h : I.comap t = .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv a}))
    (h' : I.comap (Spec.map g ≫ t) = ⊤) : IsUnit (g a) := by
  rw [Scheme.IdealSheafData.comap_comp, h, comap_ofIdealTop_span] at h'
  have h₁ := (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm.trans
    ((congrArg Scheme.IdealSheafData.equivOfIsAffine h').trans (rfl : _ = ⊤))
  simpa using (Ideal.span_singleton_eq_top.1 h₁).map (Scheme.ΓSpecIso S).hom.hom

/-- Equations of points are invertible off the points. -/
theorem IsDiscEquation.isUnit_offPoints {A : CommAlgCat.{u} k}
    {x : ULift.{u} ι → (testScheme A ⟶ X)}
    {f : ι → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅)} (hf : IsDiscEquation x f) :
    IsUnit ((offPoints (x ∘ ULift.up)).hom (∏ i, f i)) := by
  have h₀ : (graphsIdeal x).comap (graphsComplementι x).left = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    exact TopologicalSpace.Closeds.ext (Set.eq_empty_of_forall_notMem fun y hy => y.2 hy)
  refine isUnit_of_comap_eq_top (g := CommRingCat.ofHom (offPoints (x ∘ ULift.up)).hom.toRingHom)
    hf.comap_graphsIdeal ?_
  have h₁ := congrArg Over.Hom.left (tuplePuncturedToCurve_ι x)
  refine (congrArg (Scheme.IdealSheafData.comap (graphsIdeal x)) h₁.symm).trans ?_
  rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, h₀, Scheme.IdealSheafData.comap_top]
  rfl

/-- Two equations of an ideal that become invertible in a bigger ring differ by a unit. -/
theorem exists_units_mul_eq_of_comap_eq {R S : CommRingCat.{u}} {Y : Scheme.{u}} {t : Spec R ⟶ Y}
    {g : R ⟶ S} {I : Y.IdealSheafData} {a b : R}
    (h : I.comap t = .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv a}))
    (h' : I.comap t = .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv b}))
    (hg : Function.Injective g) (hb : IsUnit (g b)) : ∃ u : (R : Type u)ˣ, u * a = b := by
  have h₁ : Ideal.span {a} = Ideal.span {b} := by
    have h₂ := congrArg (fun I => Ideal.map (Scheme.ΓSpecIso R).hom.hom
      (Scheme.IdealSheafData.equivOfIsAffine I)) (h.symm.trans h')
    have h₃ (c : R) : Ideal.map (Scheme.ΓSpecIso R).hom.hom (Scheme.IdealSheafData.equivOfIsAffine
        (.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv c}))) = Ideal.span {c} := by
      refine (congrArg (Ideal.map _)
        (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _)).trans ?_
      rw [Ideal.map_span, Set.image_singleton]
      simp
    exact (h₃ a).symm.trans (h₂.trans (h₃ b))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h₁.ge (Ideal.mem_span_singleton_self b))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (h₁.le (Ideal.mem_span_singleton_self a))
  refine ⟨Units.mkOfMulEqOne c d (hg (hb.mul_right_cancel ?_)), hc⟩
  rw [← map_mul, ← map_mul, mul_assoc, hd, hc, one_mul]

open scoped MonObj in
omit [IsAlgClosed k] in
/-- Frames of a line are moved by invertible functions. -/
theorem SectionOfLine.exists_frame_mul {A : CommAlgCat.{u} k} {Y : Over (Spec (CommRingCat.of k))}
    {ℓ : SchemeTorsor (lineUnits k) Y} (s : SectionOfLine ℓ) (l : testScheme A ⟶ ℓ.tot)
    (u : (A : Type u)ˣ) : ∃ l' : testScheme A ⟶ ℓ.tot, l' ≫ ℓ.proj = l ≫ ℓ.proj ∧
      lineMonoidEquiv (A := A) (l' ≫ s.toFun) = u * lineMonoidEquiv (A := A) (l ≫ s.toFun) := by
  obtain ⟨τ, hτ⟩ := exists_comp_lineUnitsInclusion u⁻¹
  have hu : lineMonoidEquiv (A := A) (τ ≫ lineUnitsInclusion k) = (u⁻¹ : (A : Type u)ˣ) :=
    (congrArg (lineMonoidEquiv (A := A)) hτ).trans (lineMonoidEquiv_lineFunction _)
  refine ⟨lift l τ ≫ ℓ.act, by rw [Category.assoc, ℓ.act_proj, lift_fst_assoc], ?_⟩
  have e := (congrArg (lineMonoidEquiv (A := A) (lift l τ ≫ ℓ.act ≫ s.toFun) * ·) hu.symm).trans
    ((map_mul (lineMonoidEquiv (k := k) (A := A)) (lift l τ ≫ ℓ.act ≫ s.toFun)
      (τ ≫ lineUnitsInclusion k)).symm.trans (congrArg lineMonoidEquiv (s.lift_act_mul l τ)))
  rw [Units.mul_inv_eq_iff_eq_mul, mul_comm] at e
  exact (congrArg _ (Category.assoc _ _ _)).trans e

/-- A line with a section that has a frame on the disc around its zeros has one in which the section
is the product of given equations of the zeros. -/
theorem IsDiscEquation.exists_frame {A B : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s : SectionOfLine ℓ}
    {x : ULift.{u} ι → (testScheme A ⟶ X)} (hs : s.HasZeros x) {g : A ⟶ B}
    {f : ι → functionsFunctor.obj (tupleDisc ((fun i => testHom g ≫ x i) ∘ ULift.up) ∅)}
    (hf : IsDiscEquation (fun i => testHom g ≫ x i) f)
    {l : tupleDiscScheme ((fun i => testHom g ≫ x i) ∘ ULift.up) ∅ ⟶ ℓ.tot}
    (hl : l ≫ ℓ.proj = tupleDiscToCurve (fun i => testHom g ≫ x i) ≫ X ◁ testHom g) :
    ∃ l' : tupleDiscScheme ((fun i => testHom g ≫ x i) ∘ ULift.up) ∅ ⟶ ℓ.tot,
      l' ≫ ℓ.proj = tupleDiscToCurve (fun i => testHom g ≫ x i) ≫ X ◁ testHom g ∧
        lineMonoidEquiv (A := functionsFunctor.obj
          (tupleDisc ((fun i => testHom g ≫ x i) ∘ ULift.up) ∅)) (l' ≫ s.toFun) = ∏ i, f i := by
  let y : ULift.{u} ι → (testScheme B ⟶ X) := fun i => testHom g ≫ x i
  have hu : ∃ u : (functionsFunctor.obj (tupleDisc (y ∘ ULift.up) ∅) : Type u)ˣ,
      u * lineMonoidEquiv (A := functionsFunctor.obj (tupleDisc (y ∘ ULift.up) ∅)) (l ≫ s.toFun) =
        ∏ i, f i := by
    refine exists_units_mul_eq_of_comap_eq (t := (tupleDiscToCurve y).left) (I := graphsIdeal y)
      (g := CommRingCat.ofHom (offPoints (y ∘ ULift.up)).hom.toRingHom) ?_ ?_ ?_ ?_
    · exact hs.comap_tupleDisc hl
    · exact hf.comap_graphsIdeal
    · exact LanglandsTheory.pierce_injective (tupleDisc (y ∘ ULift.up) ∅)
    · exact hf.isUnit_offPoints
  obtain ⟨u, hu⟩ := hu
  have h := s.exists_frame_mul l u
  obtain ⟨l', hl', hu'⟩ := h
  exact ⟨l', hl'.trans hl, hu'.trans hu⟩

open scoped MonObj in
omit [IsAlgClosed k] in
/-- A function on an affine scheme is given by its value. -/
private theorem eq_lineFunction {A : CommAlgCat.{u} k} {t : testScheme A ⟶ lineMonoid k} {a : A}
    (h : lineMonoidEquiv (A := A) t = a) : t = lineFunction a :=
  lineMonoidEquiv.injective (h.trans (lineMonoidEquiv_lineFunction a).symm)

/-- **A bundle and a line with a section have frames on the disc around the zeros**, after a smooth
cover of the parameters.  The section becomes the product of equations of the zeros. -/
theorem SectionOfLine.HasZeros.exists_tupleFrame [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {A : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s : SectionOfLine ℓ}
    {x : ULift.{u} ι → (testScheme A ⟶ X)} (hs : s.HasZeros x)
    (Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)) :
    ∃ (W : CommAlgCat.{u} k) (φ : A ⟶ W), φ.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap φ.hom.toRingHom) ∧
      (∃ e : tupleDiscScheme ((fun i => testHom φ ≫ x i) ∘ ULift.up) ∅ ⟶ Q.tot,
        e ≫ Q.proj = tupleDiscToCurve (fun i => testHom φ ≫ x i) ≫ X ◁ testHom φ) ∧
      ∃ (f : ι → functionsFunctor.obj (tupleDisc ((fun i => testHom φ ≫ x i) ∘ ULift.up) ∅))
        (v : (functionsFunctor.obj
          (tupleDisc ((fun i => testHom φ ≫ x i) ∘ ULift.up) Set.univ) : Type u)ˣ)
        (l : tupleDiscScheme ((fun i => testHom φ ≫ x i) ∘ ULift.up) ∅ ⟶ ℓ.tot),
        IsDiscEquation (fun i => testHom φ ≫ x i) f ∧
          (offPoints ((fun i => testHom φ ≫ x i) ∘ ULift.up)).hom (∏ i, f i) = v ∧
          l ≫ ℓ.proj = tupleDiscToCurve (fun i => testHom φ ≫ x i) ≫ X ◁ testHom φ ∧
          l ≫ s.toFun = lineFunction (∏ i, f i) := by
  let L : Option ι → SchemeTorsor (lineUnits k) (X ⊗ testScheme A)
    | none => ℓ
    | some i => divisorLine fun _ : PUnit.{u + 1} => x ⟨i⟩
  obtain ⟨V, φ, h₁, h₂, h₃⟩ := exists_smooth_tupleFrames x L
  obtain ⟨W, ψ, h₁', h₂', h₃'⟩ := exists_smooth_tupleFrames (fun i => testHom φ ≫ x i)
    fun _ : Unit => Q.pullback (X ◁ testHom φ)
  let y : ULift.{u} ι → (testScheme W ⟶ X) := fun i => testHom (φ ≫ ψ) ≫ x i
  obtain ⟨e, he⟩ := h₃' ψ (𝟙 W) (Category.comp_id ψ) (y := y) (fun i => by
    rw [← Category.assoc, ← testHom_comp]) ()
  have h₄ := h₃ (φ ≫ ψ) ψ rfl (y := y) fun _ => rfl
  obtain ⟨l, hl⟩ := h₄ none
  choose d hd using fun i => h₄ (some i)
  clear h₃ h₄ h₃'
  let f i := lineMonoidEquiv (A := functionsFunctor.obj (tupleDisc (y ∘ ULift.up) ∅))
    (d i ≫ (divisorSection fun _ : PUnit.{u + 1} => x ⟨i⟩).toFun)
  have hf : IsDiscEquation y f := fun i => (hasZeros_divisorSection _).comap_tupleDisc (hd i)
  have hv := hf.isUnit_offPoints
  have h := hf.exists_frame hs hl
  obtain ⟨l', hl', hu⟩ := h
  refine ⟨W, φ ≫ ψ, h₁.comp h₁', h₂.comp h₂', ⟨e ≫ Q.pullbackFst _, ?_⟩, f, hv.unit, l', hf,
    hv.unit_spec.symm, hl', eq_lineFunction hu⟩
  rw [Category.assoc, Q.pullbackFst_proj, reassoc_of% he, ← MonoidalCategory.whiskerLeft_comp,
    ← testHom_comp]

end MainEquivalence

end
