import Canon.Lemmas.MainEquivalence.Levels.VersalGlueings

/-!
# Charts with infinitesimal lifting relative to an algebra

Infinitesimal lifting relative to an algebra `B` passes to smooth extensions, and holds for the
products of a chart with `Spec B`.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.of_smooth`: smooth extensions.
* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.hasInfinitesimalLifting`,
  `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.of_productMap`: smooth algebras may be left
  out.
* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.hasRelativeLifting`: products.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

/-- Kernels of square zero are nilpotent. -/
theorem RingHom.isNilpotent_ker {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : ∀ x y, f x = 0 → f y = 0 → x * y = 0) : IsNilpotent (RingHom.ker f) :=
  ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy =>
    Ideal.mem_bot.2 (h x y hx hy)))⟩

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k]

/-- Maps from a smooth extension lift along thickenings. -/
theorem exists_lift_of_formallySmooth {P R A A₀ : CommAlgCat.{u} k} {e : P ⟶ R}
    (h : e.hom.toRingHom.FormallySmooth) {f : A ⟶ A₀} (hf : squareZeroThickenings k f) {z : P ⟶ A}
    {w₀ : R ⟶ A₀} (hz : z ≫ f = e ≫ w₀) : ∃ w : R ⟶ A, e ≫ w = z ∧ w ≫ f = w₀ := by
  have h₁ : Algebra.TensorProduct.productMap (Algebra.ofId k R) e.hom =
      e.hom.comp (Algebra.TensorProduct.lid k P).toAlgHom :=
    Algebra.TensorProduct.ext' fun a x => by simp [Algebra.ofId_apply, Algebra.smul_def]
  have h' : (Algebra.TensorProduct.productMap (Algebra.ofId k R) e.hom).toRingHom.FormallySmooth :=
    h₁ ▸ (RingHom.FormallySmooth.of_bijective (Algebra.TensorProduct.lid k P).bijective).comp h
  obtain ⟨w, -, hw⟩ := exists_lift_of_productMap (r := CommAlgCat.ofHom (Algebra.ofId k R)) h' hf
    (b := CommAlgCat.ofHom (Algebra.ofId k A)) (w₀ := w₀)
    (CommAlgCat.hom_ext (Subsingleton.elim _ _)) hz
  exact ⟨w, hw⟩

variable {W : ClassicalPrestack k} {a w : W.obj} {B : CommAlgCat.{u} k}

/-- **Products of charts with an affine scheme** have infinitesimal lifting relative to it. -/
theorem HasInfinitesimalLifting.hasRelativeLifting (ha : W.HasInfinitesimalLifting a) (m : a ⟶ w)
    {ρ : B ⟶ W.p.obj w}
    (h : (Algebra.TensorProduct.productMap ρ.hom (W.p.map m).hom).toRingHom.FormallySmooth) :
    HasRelativeLifting ρ := by
  intro t t₀ p hp hz f b hb
  obtain ⟨g, hg⟩ := ha p hp hz (m ≫ f)
  obtain ⟨v, hv, hv', hvp⟩ := exists_lift_of_productMap h ⟨hp, hz⟩ hb
    (z := W.p.map g) (by rw [← W.p.map_comp, hg, W.p.map_comp])
  obtain ⟨χ, rfl, hχ⟩ := W.exists_factor m g v hv'.symm
  exact ⟨χ, W.hom_ext_of_factor m (by rw [W.p.map_comp, hvp]) (by rw [← Category.assoc, hχ, hg]),
    hv⟩

/-- **Relative lifting passes to smooth extensions.** -/
theorem HasRelativeLifting.of_smooth {ρ : B ⟶ W.p.obj a} (ha : HasRelativeLifting ρ) (m : a ⟶ w)
    (h : (W.p.map m).hom.toRingHom.FormallySmooth) : HasRelativeLifting (ρ ≫ W.p.map m) := by
  intro t t₀ p hp hz f b hb
  obtain ⟨g, hg, hg'⟩ := ha p hp hz (m ≫ f) b (by rw [hb, Category.assoc, W.p.map_comp])
  obtain ⟨v, hv, hvp⟩ := exists_lift_of_formallySmooth h ⟨hp, hz⟩
    (z := W.p.map g) (by rw [← W.p.map_comp, hg, W.p.map_comp])
  obtain ⟨χ, rfl, hχ⟩ := W.exists_factor m g v hv.symm
  refine ⟨χ, W.hom_ext_of_factor m (by rw [W.p.map_comp, hvp]) (by rw [← Category.assoc, hχ, hg]),
    ?_⟩
  rw [Category.assoc, ← W.p.map_comp, hχ, hg']

/-- Maps from smooth algebras lift along thickenings. -/
theorem exists_lift_of_smooth {C A A₀ : CommAlgCat.{u} k} [Algebra.FormallySmooth k C] {f : A ⟶ A₀}
    (hf : squareZeroThickenings k f) (c : C ⟶ A₀) : ∃ d : C ⟶ A, d ≫ f = c :=
  ⟨CommAlgCat.ofHom (Algebra.FormallySmooth.liftOfSurjective c.hom f.hom hf.1
    (f.hom.toRingHom.isNilpotent_ker hf.2)), CommAlgCat.hom_ext
      (Algebra.FormallySmooth.comp_liftOfSurjective c.hom f.hom hf.1
        (f.hom.toRingHom.isNilpotent_ker hf.2))⟩

variable {C : CommAlgCat.{u} k} [Algebra.FormallySmooth k C] {c : C ⟶ W.p.obj a}

/-- Lifting relative to a smooth algebra. -/
theorem HasRelativeLifting.hasInfinitesimalLifting (ha : HasRelativeLifting c) :
    W.HasInfinitesimalLifting a := fun _ _ p hp hz f =>
  let ⟨d, hd⟩ := exists_lift_of_smooth ⟨hp, hz⟩ (c ≫ W.p.map f)
  let ⟨g, hg, _⟩ := ha p hp hz f d hd
  ⟨g, hg⟩

/-- Lifting relative to the product with a smooth algebra. -/
theorem HasRelativeLifting.of_productMap {ρ : B ⟶ W.p.obj a} (ha : HasRelativeLifting (W := W)
      (w := a) (B := .of k (B ⊗[k] C))
      (CommAlgCat.ofHom (Algebra.TensorProduct.productMap ρ.hom c.hom))) :
    HasRelativeLifting ρ := by
  intro t t₀ p hp hz f b hb
  obtain ⟨d, hd⟩ := exists_lift_of_smooth ⟨hp, hz⟩ (c ≫ W.p.map f)
  obtain ⟨g, hg, hg'⟩ := ha p hp hz f
    (CommAlgCat.ofHom (Algebra.TensorProduct.productMap b.hom d.hom))
    (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun x y => by
      change (W.p.map p).hom (b.hom x * d.hom y) = (W.p.map f).hom (ρ.hom x * c.hom y)
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (congrArg (fun g : B ⟶ W.p.obj t₀ => g.hom x) hb)
        (congrArg (fun g : C ⟶ W.p.obj t₀ => g.hom y) hd)))
  refine ⟨g, hg, CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩
  have h := congrArg (fun g : CommAlgCat.of k (B ⊗[k] C) ⟶ W.p.obj t => g.hom (x ⊗ₜ 1)) hg'
  change (W.p.map g).hom (ρ.hom x * c.hom 1) = b.hom x * d.hom 1 at h
  rwa [map_one, map_one, mul_one, mul_one] at h

end DerivedGeometry.ClassicalPrestack

end
