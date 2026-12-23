import Canon.Lemmas.MainEquivalence.Slice.Proofs.ImageCoproduct

/-!
# Invariant functions on coproducts with the image of a classical point

Let a torus act on the maps from a classical point `A`.  Suppose that maps from `A` to a classical
point over `k⸨X⸩` whose image comes from a point of `Y` over `k⟦X⟧` come from maps over `k⟦X⟧`, up
to the torus.  Then the invariant functions on the coproduct of `A` and a point `w` of `Y` are
finite over the algebra of `w`.

## Main definitions and results

* `MainEquivalence.ExtendsUpToAction`
* `MainEquivalence.IsImageCoproduct.finite_invariants`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.CoarseFunctor
open scoped PowerSeries LaurentSeries

noncomputable section

namespace MainEquivalence

/-- Maps from `A` to a classical point over `K` whose image comes from a point of `Y` over `B` come
from maps over `B`, up to the torus, if their maps of algebras on `R` do. -/
def ExtendsUpToAction {k : Type u} [CommRing k] {Y : Prestack k} {P : ClassicalPrestack k}
    (η : P.animatedPoints ⟶ Y.obj) {B K : CommAlgCat.{u} k} (φ : B ⟶ K) {A : P.obj} {Λ : Type u}
    [AddCommGroup Λ] (T : MapAction P A Λ) {R : CommAlgCat.{u} k} (r : R ⟶ P.p.obj A) : Prop :=
  ∀ ⦃y : Y.points _⦋0⦌⦄ (hy : Y.proj.app _ y = discreteVertex B) ⦃ρ : P.obj⦄ (e : P.p.obj ρ ≅ K)
    (d : Edge y (imagePoint η ρ)) (m : A ⟶ ρ) (r' : R ⟶ B),
    DiscretePoint.hom (x := ⟨y, B, hy⟩) (y := discreteImage η ρ) d ≫ e.hom = φ →
    r ≫ P.p.map m ≫ e.hom = r' ≫ φ →
      ∃ (τ : P.obj) (θ : Edge y (imagePoint η τ)) (n : τ ⟶ ρ) (t : _) (i : A ⟶ τ),
        IsIso (DiscretePoint.hom (x := ⟨y, B, hy⟩) (y := discreteImage η τ) θ) ∧
          homotopyHom θ ≫ homotopyHom (imageEdge η n) = homotopyHom d ∧ i ≫ n = T.move t m

variable {k : Type u} [Field k] {Y : Prestack k} {P : ClassicalPrestack k}
  {η : P.animatedPoints ⟶ Y.obj} {R : CommAlgCat.{u} k} {A : P.obj} {r : R ⟶ P.p.obj A}
  {w : DiscretePoint Y.proj} {s : R ⟶ w.R} {υ : P.obj} {α : A ⟶ υ} {β : Edge w.pt (imagePoint η υ)}
  (h : IsImageCoproduct η r s α β) {Λ : Type u} [AddCommGroup Λ] (T : MapAction P A Λ)
  (hT : ∀ {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ),
    r ≫ P.p.map (T.move t m) = r ≫ P.p.map m)
  {b : w.R ⟶ P.p.obj υ} (hb : DiscretePoint.hom (y := discreteImage η υ) β = b)

include hb in
/-- Functions on `w` are invariant. -/
theorem IsImageCoproduct.mem_invariants (c : w.R) :
    b.hom c ∈ (T.action (h.existsUnique_moves η T hT)).invariants := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  refine T.mem_invariants _ fun ρ s m l hl => ?_
  obtain ⟨e, he, he'⟩ := exists_edge_image η β m
  obtain ⟨e₁, he₁, he₁'⟩ := exists_edge_image η β l
  have h := DiscretePoint.hom_eq_of_homMk_eq (y := discreteImage η ρ)
    (he₁.trans ((hl.right : _ = _).trans he.symm))
  rw [he', he₁', hb] at h
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) c

/-- **The invariant functions on the coproduct are finite** over the algebra of `w`. -/
theorem IsImageCoproduct.finite_invariants [IsAlgClosed k] [CharZero k] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ]
    (hext : ExtendsUpToAction η (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)) T r)
    [Algebra.FiniteType k w.R] [Algebra.FiniteType k (P.p.obj υ)] :
    (b.hom.codRestrict _ (h.mem_invariants T hT hb)).Finite := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  refine T.finite_invariants (h.existsUnique_moves η T hT) _ _ fun ρ e m f hf => ?_
  let φ := CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)
  let e₀ : P.p.obj ρ ≅ CommAlgCat.of k k⸨X⸩ := CommAlgCat.isoMk e
  have hf' : b ≫ P.p.map m ≫ e₀.hom = CommAlgCat.ofHom f ≫ φ :=
    CommAlgCat.hom_ext (AlgHom.ext hf)
  obtain ⟨y, hy, d, -, hd⟩ := DiscretePoint.exists_lift Y.property w (CommAlgCat.ofHom f)
  let y' : DiscretePoint Y.proj := ⟨y, CommAlgCat.of k k⟦X⟧, hy⟩
  obtain ⟨m', hm, hm'⟩ := exists_edge_image η β m
  obtain ⟨v, hv, ⟨t⟩⟩ := DiscretePoint.exists_factor Y.property (y := y')
    (z := discreteImage η ρ) d m' (φ := φ ≫ e₀.inv) (by
      rw [hm', hb, hd, ← Category.assoc, ← hf']
      simp)
  replace hv := DiscretePoint.hom_eq_of_edge (x := y') (y := discreteImage η ρ) hv
  have hrs : r ≫ P.p.map α = s ≫ b := h.comp_eq.trans (congrArg (s ≫ ·) hb)
  have hm₀ : r ≫ P.p.map (α ≫ m) ≫ e₀.hom = (s ≫ CommAlgCat.ofHom f) ≫ φ := by
    rw [P.p.map_comp, Category.assoc, ← Category.assoc, hrs, Category.assoc, hf', Category.assoc]
  obtain ⟨τ, θ, n, t', i, hθ, hn, hi⟩ := hext hy e₀ v (α ≫ m) (s ≫ CommAlgCat.ofHom f)
    (by rw [hv]; simp [φ]) hm₀
  let θ' : CommAlgCat.of k k⟦X⟧ ⟶ P.p.obj τ :=
    DiscretePoint.hom (x := y') (y := discreteImage η τ) θ
  have : IsIso θ' := hθ
  have hθn : θ' ≫ P.p.map n = φ ≫ e₀.inv := by
    obtain ⟨c, hc, hc'⟩ := exists_edge_image η (w := y') θ n
    exact hc'.symm.trans ((DiscretePoint.hom_eq_of_homMk_eq (x := y') (y := discreteImage η ρ)
      (hc.trans hn)).trans hv)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (homotopyHom d ≫ homotopyHom θ)
  have hg' : DiscretePoint.hom (y := discreteImage η τ) g = CommAlgCat.ofHom f ≫ θ' :=
    (DiscretePoint.hom_eq_of_comp_eq (y := y') (z := discreteImage η τ) hg.symm).symm.trans
      (congrArg (· ≫ θ') hd)
  have : Mono φ := ConcreteCategory.mono_of_injective _ (IsFractionRing.injective k⟦X⟧ k⸨X⸩)
  have hn' : P.p.map n = inv θ' ≫ φ ≫ e₀.inv := by rw [← hθn, IsIso.inv_hom_id_assoc]
  have : Mono (P.p.map n) := hn' ▸ inferInstance
  obtain ⟨j, ⟨hj, hj'⟩, -⟩ := h.existsUnique i g (by
    rw [hg', ← cancel_mono (P.p.map n), Category.assoc, ← P.p.map_comp, hi, hT]
    simp only [Category.assoc, hθn]
    rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    exact hm₀)
  refine ⟨τ, CommAlgCat.algEquivOfIso (asIso θ').symm, n, t', j, fun x => ?_, ⟨?_, ?_⟩⟩
  · have h : P.p.map n ≫ e₀.hom = inv θ' ≫ φ := by simp [hn']
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  · rw [← Category.assoc, hj, hi]
  · change homotopyHom β ≫ homotopyHom (imageEdge η (j ≫ n)) =
      homotopyHom β ≫ homotopyHom (imageEdge η m)
    rw [homotopyHom_imageEdge_comp, ← Category.assoc, hj', ← hm]
    exact (congrArg (· ≫ _) hg).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)))

end MainEquivalence
