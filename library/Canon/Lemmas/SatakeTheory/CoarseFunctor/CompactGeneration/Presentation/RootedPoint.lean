import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GeneratorPoint

/-!
# Charts of the gerbe of square roots with a generator of the root

Let `L` be a line on a prestack in groupoids and `a` a point. The morphisms from `a` to the points
under the square roots of `L`, together with a generator of the root, are the morphisms out of one
point of the gerbe of square roots, over an algebra smooth over that of `a`.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.IsRootedPoint`: the universal property.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.exists_isRootedPoint`: existence.
* `SatakeTheory.CoarseFunctor.Presentation.IsRootedPoint.hasInfinitesimalLifting`: lifting.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace SatakeTheory.CoarseFunctor.Presentation

open DerivedGeometry LanglandsStatement

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A point `b` of the gerbe with a generator `δ` of its root and a morphism from `a` to the point
under it, such that the morphisms out of `b` are the morphisms from `a` to the point under their
target with a generator of the root there. -/
structure IsRootedPoint {a : X.obj} {b : SquareRootPoint L} (m : a ⟶ b.point) (δ : b.root) :
    Prop where
  /-- The element of the root is a generator. -/
  span_eq_top : Submodule.span (X.p.obj b.point) {δ} = ⊤
  /-- The universal property. -/
  existsUnique : ∀ {Q : SquareRootPoint L} (f : a ⟶ Q.point) (ε : Q.root),
    Submodule.span (X.p.obj Q.point) {ε} = ⊤ → ∃! g : b ⟶ Q, m ≫ g.point = f ∧ g.root δ = ε

/-- The square of a generator of a root is a generator of the line. -/
theorem span_square_self (Q : SquareRootPoint L) {δ : Q.root}
    (hδ : Submodule.span (X.p.obj Q.point) {δ} = ⊤) :
    Submodule.span (X.p.obj Q.point) {Q.square δ δ} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨t, rfl⟩ := Q.square_surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := x))
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := y))
    rw [TensorProduct.lift.tmul, LinearMap.map_smul₂, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- A morphism of square roots carries generators to generators. -/
theorem span_root_eq_top {P Q : SquareRootPoint L} (f : P ⟶ Q) {δ : P.root}
    (hδ : Submodule.span (X.p.obj P.point) {δ} = ⊤) :
    Submodule.span (X.p.obj Q.point) {f.root δ} = ⊤ := by
  refine top_unique (f.span_range_root ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := x))
  exact f.root_smul r δ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable (L) in
/-- **Charts of the gerbe with a generator of the root.** -/
theorem exists_isRootedPoint (a : X.obj) :
    ∃ (b : SquareRootPoint L) (m : a ⟶ b.point) (δ : b.root), IsRootedPoint m δ ∧
      (X.p.map m).hom.toRingHom.Smooth := by
  obtain ⟨a₁, m, e, hsm, he, huniv⟩ := exists_generatorPoint L a
  refine ⟨.ofGenerator a₁ e he, m, (1 : X.p.obj a₁), ⟨Ideal.span_singleton_one, ?_⟩, hsm⟩
  intro Q f ε hε
  obtain ⟨g, ⟨hg, hge⟩, hgu⟩ := huniv f (Q.square ε ε) (span_square_self Q hε)
  obtain ⟨μ, hμ, hμ1⟩ := SquareRootPoint.exists_hom_ofGenerator (he := he) Q g ε hε hge.symm
  refine ⟨μ, ⟨hμ ▸ hg, hμ1⟩, fun ν ⟨hν, hν1⟩ => ?_⟩
  refine SquareRootPoint.hom_ofGenerator_ext ((hgu ν.point ⟨hν, ?_⟩).trans hμ.symm)
    (hν1.trans hμ1.symm)
  have h := ν.map_square (1 : X.p.obj a₁) (1 : X.p.obj a₁)
  rw [hν1] at h
  refine Eq.trans (congrArg (L.map ν.point) ?_) h
  exact (show ((1 : X.p.obj a₁) * 1) • e = e by rw [one_mul, one_smul]).symm

namespace IsRootedPoint

variable {a : X.obj} {b : SquareRootPoint L} {m : a ⟶ b.point} {δ : b.root}

/-- A chart of the gerbe lifts along square-zero thickenings when the point under it does. -/
theorem hasInfinitesimalLifting (h : IsRootedPoint m δ) (ha : X.HasInfinitesimalLifting a) :
    (squareRootGerbe L).HasInfinitesimalLifting b := by
  intro (Q : SquareRootPoint L) (Q₀ : SquareRootPoint L) (p : Q ⟶ Q₀) hs hz (f : b ⟶ Q₀)
  obtain ⟨χ, hχ⟩ := ha p.point hs hz (m ≫ f.point)
  let _ : Algebra (X.p.obj Q.point) (X.p.obj Q₀.point) := (X.p.map p.point).hom.toRingHom.toAlgebra
  obtain ⟨ε, hε, hpε⟩ := exists_generator_lift p.root_smul p.span_range_root hs hz
    (span_root_eq_top f h.span_eq_top)
  obtain ⟨g, ⟨hg, hgε⟩, -⟩ := h.existsUnique χ ε hε
  refine ⟨g, (h.existsUnique (m ≫ f.point) (f.root δ) (span_root_eq_top f h.span_eq_top)).unique
    ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
  · change m ≫ g.point ≫ p.point = m ≫ f.point
    rw [← Category.assoc, hg, hχ]
  · change p.root (g.root δ) = f.root δ
    rw [hgε, hpε]

end IsRootedPoint

end SatakeTheory.CoarseFunctor.Presentation

end
