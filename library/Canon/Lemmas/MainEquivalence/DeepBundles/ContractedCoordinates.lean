import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Contracting charts from coordinates

A smooth chart of a prestack in groupoids with polynomial coordinates that can be scaled by the
units of all algebras is a contracting chart.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_contractingChart_iso`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

/-- At a point over the ground field an ideal is zero or everything. -/
theorem map_ne_top_iff {k : Type u} [Field k] {X : ClassicalPrestack k} {a x : X.obj}
    (hx : Function.Bijective (algebraMap k (X.p.obj x))) (f : a ⟶ x) (I : Ideal (X.p.obj a)) :
    I.map (X.p.map f).hom ≠ ⊤ ↔ I.map (X.p.map f).hom = ⊥ := by
  rw [Ne, map_eq_top_iff hx, Ideal.map_eq_bot_iff_le_ker]
  exact ⟨fun h r hr ↦ by_contra fun h' ↦ h ⟨r, hr, h'⟩, fun h ⟨r, hr, h'⟩ ↦ h' (h hr)⟩

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

/-- The zero section of a contracting chart is where the coordinates are zero. -/
theorem ContractingChart.map_zeroIdeal_eq_bot_iff (c : X.ContractingChart) {y : X.obj}
    (f : c.point ⟶ y) : c.zeroIdeal.map (X.p.map f).hom = ⊥ ↔
      ∀ i, (X.p.map f).hom (c.coordinates.symm (MvPolynomial.X i)) = 0 := by
  rw [zeroIdeal, Ideal.map_span, Ideal.span_eq_bot, Set.forall_mem_image, Set.forall_mem_range]

/-- A smooth chart with coordinates that can be scaled by the units of all algebras is a contracting
chart. -/
theorem exists_contractingChart_iso {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) {x : X.obj} (hx : X.HasInfinitesimalLifting x)
    (e : MvPolynomial (Fin n) S ≃ₐ[k] X.p.obj x)
    (h : ∀ {B : CommAlgCat.{u} k} (b : X.p.obj x ⟶ B) (t : Bˣ),
      ∃ (y : X.obj) (e' : X.p.obj y ≅ B) (f g : x ⟶ y), X.p.map f ≫ e'.hom = b ∧
        (∀ s, (X.p.map g ≫ e'.hom).hom (e (MvPolynomial.C s)) = b.hom (e (MvPolynomial.C s))) ∧
        ∀ i, (X.p.map g ≫ e'.hom).hom (e (MvPolynomial.X i)) =
          ↑(t ^ w i) * b.hom (e (MvPolynomial.X i))) :
    ∃ (c : X.ContractingChart) (u : x ≅ c.point) (q : S →ₐ[k] c.base), Function.Bijective q ∧
      (∀ s, c.coordinates ((X.p.map u.hom).hom (e (MvPolynomial.C s))) = MvPolynomial.C (q s)) ∧
      ∀ {y : X.obj} (f : x ⟶ y), c.zeroIdeal.map (X.p.map (u.inv ≫ f)).hom = ⊥ ↔
        ∀ i, (X.p.map f).hom (e (MvPolynomial.X i)) = 0 := by
  let R := MvPolynomial (Fin n) S
  obtain ⟨y, e', f, g, hf, hg, hg'⟩ := h (B := .of k (LaurentPolynomial R))
    (CommAlgCat.ofHom ((IsScalarTower.toAlgHom k R (LaurentPolynomial R)).comp e.symm))
    (LaurentPolynomial.isUnit_T 1).unit
  let c : X.ContractingChart :=
    { base := S
      n := n
      weight := w
      weight_pos := hw
      point := x
      coordinates := e.symm
      hasInfinitesimalLifting := hx
      exists_scaling := by
        refine ⟨y, CommAlgCat.algEquivOfIso e', f, g, fun a ↦
          ⟨congrArg (fun f ↦ f.hom a) hf, ?_⟩⟩
        obtain ⟨a, rfl⟩ := e.surjective a
        rw [e.symm_apply_apply]
        induction a using MvPolynomial.induction_on with
        | C s =>
          refine (hg s).trans ?_
          rw [MvPolynomial.aeval_C]
          exact congrArg LaurentPolynomial.C (e.symm_apply_apply _)
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
          have h : CommAlgCat.algEquivOfIso e' ((X.p.map g).hom (e (MvPolynomial.X i))) =
              LaurentPolynomial.C (MvPolynomial.X i) * LaurentPolynomial.T (w i : ℤ) := by
            refine (hg' i).trans ((mul_comm _ _).trans (congrArg₂ (· * ·)
              (congrArg LaurentPolynomial.C (e.symm_apply_apply _)) ?_))
            rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
          simp only [map_mul, hp, h, MvPolynomial.aeval_X] }
  refine ⟨c, Iso.refl x, AlgHom.id k S, Function.bijective_id, fun s ↦ ?_, fun f ↦ ?_⟩
  · rw [Iso.refl_hom, X.p.map_id]
    exact e.symm_apply_apply _
  · rw [Iso.refl_inv, Category.id_comp]
    exact c.map_zeroIdeal_eq_bot_iff f

end DerivedGeometry.ClassicalPrestack

end
