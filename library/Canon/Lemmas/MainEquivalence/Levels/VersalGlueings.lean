import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.Lemmas.MainEquivalence.Uniformisation.Versal

/-!
# Versal families changed by a universal loop

Let a family of bundles with sections on the disc at a rational point be versal for bundles with a
section up to a set `K` of changes on the disc.  Loops that carry `K` to changes on the disc make of
it a family of bundles that is versal relative to the parameters of the loops.

## Main results

* `ClassicalLanglands.Glueing.hasRelativeLifting_of_isVersal`
* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.of_hom`: isomorphic points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsStatement DerivedGeometry
open scoped MonObj TensorProduct

/-- Relative lifting passes along isomorphisms of points. -/
theorem DerivedGeometry.ClassicalPrestack.HasRelativeLifting.of_hom {k : Type u} [CommRing k]
    {W : ClassicalPrestack k} {w w' : W.obj} {B : CommAlgCat.{u} k} {ρ : B ⟶ W.p.obj w}
    (h : HasRelativeLifting ρ) (m : w ⟶ w') [IsIso (W.p.map m)] :
    HasRelativeLifting (ρ ≫ W.p.map m) := by
  intro t t₀ p hs hz f b hb
  obtain ⟨g, hg, hgb⟩ := h p hs hz (m ≫ f) b (by rw [hb, Functor.map_comp, Category.assoc])
  obtain ⟨χ, hχ, hmχ⟩ := W.exists_factor m g (inv (W.p.map m) ≫ W.p.map g)
    (IsIso.hom_inv_id_assoc _ _).symm
  refine ⟨χ, W.hom_ext_of_factor m ?_ (by rw [← Category.assoc, hmχ, hg]), ?_⟩
  · rw [Functor.map_comp, hχ, Category.assoc, ← Functor.map_comp, hg, Functor.map_comp,
      IsIso.inv_hom_id_assoc]
  · rw [hχ, Category.assoc, IsIso.hom_inv_id_assoc, hgb]

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- Surjections of algebras whose kernel has square zero. -/
abbrev squareZeroThickenings (k : Type u) [CommRing k] : MorphismProperty (CommAlgCat.{u} k) :=
  fun _ _ f => Function.Surjective f.hom ∧ ∀ x y, f.hom x = 0 → f.hom y = 0 → x * y = 0

/-- Maps out of an algebra that is formally smooth over a tensor product lift along thickenings. -/
theorem exists_lift_of_productMap {B P R A A₀ : CommAlgCat.{u} k} {r : B ⟶ R} {e : P ⟶ R}
    (h : (Algebra.TensorProduct.productMap r.hom e.hom).toRingHom.FormallySmooth) {f : A ⟶ A₀}
    (hf : squareZeroThickenings k f) {b : B ⟶ A} {z : P ⟶ A} {w₀ : R ⟶ A₀}
    (hb : b ≫ f = r ≫ w₀) (hz : z ≫ f = e ≫ w₀) :
    ∃ w : R ⟶ A, r ≫ w = b ∧ e ≫ w = z ∧ w ≫ f = w₀ := by
  let φ := Algebra.TensorProduct.productMap r.hom e.hom
  let ψ := Algebra.TensorProduct.productMap b.hom z.hom
  have hψ : f.hom.comp ψ = w₀.hom.comp φ := Algebra.TensorProduct.ext
    (by
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, Algebra.TensorProduct.productMap_left,
        Algebra.TensorProduct.productMap_left]
      exact congrArg CommAlgCat.Hom.hom hb)
    (AlgHom.ext fun x => by
      have h := congrArg (fun z => z.hom x) hz
      simpa [φ, ψ] using h)
  let _ : Algebra (B ⊗[k] P) R := φ.toRingHom.toAlgebra
  let _ : Algebra (B ⊗[k] P) A := ψ.toRingHom.toAlgebra
  let _ : Algebra (B ⊗[k] P) A₀ := (f.hom.comp ψ).toRingHom.toAlgebra
  have : Algebra.FormallySmooth (B ⊗[k] P) R := h
  have : IsScalarTower k (B ⊗[k] P) R := .of_algebraMap_eq fun x => (φ.commutes x).symm
  have : IsScalarTower k (B ⊗[k] P) A := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  let w₀' : R →ₐ[B ⊗[k] P] A₀ :=
    { w₀.hom with commutes' := fun x => (AlgHom.congr_fun hψ x).symm }
  let f' : A →ₐ[B ⊗[k] P] A₀ := { f.hom with commutes' := fun _ => rfl }
  have hn : IsNilpotent (RingHom.ker f') := ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => hf.2 x y hx hy⟩
  let w := Algebra.FormallySmooth.liftOfSurjective w₀' f' hf.1 hn
  have hw (x : B ⊗[k] P) : w (φ x) = ψ x := w.commutes x
  refine ⟨CommAlgCat.ofHom (w.restrictScalars k), ?_, ?_, ?_⟩
  · ext x
    simpa [φ, ψ] using hw (x ⊗ₜ 1)
  · ext x
    simpa [φ, ψ] using hw (1 ⊗ₜ x)
  · exact CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Algebra.FormallySmooth.liftOfSurjective_apply w₀' f' hf.1 hn x)

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P R : OffPoint (hopfGroup k H) (pointCover ht)}
  {K : ∀ A : CommAlgCat.{u} k, Set ((pointCover ht).disc.obj (op A) ⟶ hopfGroup k H)}

/-- **Versal families changed by a universal loop** are versal relative to its parameters. -/
theorem Glueing.hasRelativeLifting_of_isVersal (hP : P.IsVersal (squareZeroThickenings k) K)
    (M : Glueing R) {δ : (pointCover ht).meet.obj (op R.algebra) ⟶ hopfGroup k H}
    (e : P ⟶ R.move δ) {B : CommAlgCat.{u} k} (r : B ⟶ R.algebra)
    (hr : (Algebra.TensorProduct.productMap r.hom e.map.hom).toRingHom.FormallySmooth)
    (γ : (pointCover ht).meet.obj (op B) ⟶ hopfGroup k H)
    (hγ : (pointCover ht).meet.map r.op ≫ γ = δ)
    (hK : ∀ (A : CommAlgCat.{u} k) (b : B ⟶ A), ∀ h ∈ K A,
      ∃ h' : (pointCover ht).disc.obj (op A) ⟶ hopfGroup k H, (pointCover ht).toDisc.app _ ≫ h' =
        ((pointCover ht).meet.map b.op ≫ γ) * ((pointCover ht).toDisc.app _ ≫ h) *
          ((pointCover ht).meet.map b.op ≫ γ)⁻¹) :
    ClassicalPrestack.HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := M.toBun) r := by
  intro (N : BunPoint X _) (N₀ : BunPoint X _) (q : N ⟶ N₀) hq hq' (t₀ : M.toBun ⟶ N₀)
    (b : B ⟶ N.algebra) (hb : b ≫ q.map = r ≫ t₀.map)
  have hg : (pointCover ht).meet.map q.map.op ≫ (pointCover ht).meet.map b.op ≫ γ =
      (pointCover ht).meet.map t₀.map.op ≫ δ := by
    rw [← hγ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, hb]
  obtain ⟨z, hz, key⟩ := M.exists_lift_of_isVersal t₀.map t₀.torsor hP e q.map ⟨hq, hq'⟩
    (fun T s₀ hs₀ => T.exists_lift_disc_point hq ⟨2, (pow_two _).trans (le_bot_iff.1
      (Ideal.mul_le.2 fun z hz w hw => Ideal.mem_bot.2 (hq' z w hz hw)))⟩ (𝟙 _)
        (hs₀.trans (Category.comp_id _).symm)) q.torsor _ hg (hK _ b)
  obtain ⟨w, hwb, hwz, hw⟩ := exists_lift_of_productMap (f := q.map) hr ⟨hq, hq'⟩ hb hz
  obtain ⟨T, hT⟩ := key w hwz hw (by
    rw [← hγ, ← Functor.map_comp_assoc, ← op_comp, hwb])
  exact ⟨⟨w, T⟩, BunPoint.Hom.ext hw hT, hwb⟩

end ClassicalLanglands

end
