/-
The module of the classical limit of the skein algebra of arcs and links.
-/
import Canon.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RelatorAlgebra

/-!
# The classical limit as a module and as an algebra

The relations of Roger and Yang are stable under stacking, so dividing the algebra of isotopy
classes by the two-sided ideal of the relations is the same as dividing the free module by their
span: the module of the classical limit is the skein module at `q ^ (1/2) = 1`.

## Main results

* `Skein.RogerYang.ClassicalLimit.exists_linearEquiv_skeinModule`.
* `Skein.RogerYang.ClassicalLimit.exists_algHom`: the universal property.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang.ClassicalLimit

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ)

/-- Stacking links multiplies their classes. -/
theorem mk_stack (α β : Link V) : mk o R u (α.stack β) = mk o R u α * mk o R u β := by
  let π : MonoidAlgebra R (LinkClass V) →ₐ[R] ClassicalLimit o R u := RingQuot.mkAlgHom R _
  show π (MonoidAlgebra.of R _ (LinkClass.mk α * LinkClass.mk β)) =
    π (MonoidAlgebra.of R _ (LinkClass.mk α)) * π (MonoidAlgebra.of R _ (LinkClass.mk β))
  rw [map_mul (MonoidAlgebra.of R _), map_mul π]

/-- The class of the empty link is the unit. -/
theorem mk_empty : mk o R u (Link.empty V) = 1 := by
  rw [mk, show LinkClass.mk (Link.empty V) = (1 : LinkClass V) from rfl, map_one, map_one]
  rfl

/-- The classes of links generate the classical limit as a module. -/
theorem induction_on {motive : ClassicalLimit o R u → Prop} (a : ClassicalLimit o R u)
    (mk : ∀ L, motive (mk o R u L)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (r : R) a, motive a → motive (r • a)) : motive a := by
  let π : MonoidAlgebra R (LinkClass V) →ₐ[R] ClassicalLimit o R u := RingQuot.mkAlgHom R _
  obtain ⟨x, rfl⟩ : ∃ x, π x = a := RingQuot.mkAlgHom_surjective R _ a
  induction x using MonoidAlgebra.induction_on with
  | of q =>
    induction q using Quot.ind with | _ L =>
    exact mk L
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy
  | smul r x hx => simpa only [map_smul] using smul r _ hx

/-- A map that respects stacking on the classes of links is multiplicative. -/
theorem map_mul_of_mk {M : Type*} [AddCommGroup M] [Module R M]
    (g : ClassicalLimit o R u →ₗ[R] M) (m : M →ₗ[R] M →ₗ[R] M)
    (h : ∀ α β : Link V, g (mk o R u (α.stack β)) = m (g (mk o R u α)) (g (mk o R u β)))
    (a b : ClassicalLimit o R u) : g (a * b) = m (g a) (g b) := by
  induction a using induction_on with
  | mk α =>
    induction b using induction_on with
    | mk β => rw [← mk_stack, h]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smul r y hy => rw [mul_smul_comm, map_smul, map_smul, hy, map_smul]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
  | smul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, map_smul, LinearMap.smul_apply]

/-- The module of the classical limit is the skein module at `q ^ (1/2) = 1`. -/
theorem exists_linearEquiv_skeinModule :
    ∃ e : ClassicalLimit o R u ≃ₗ[R] SkeinModule o R 1 u,
      ∀ L, e (mk o R u L) = SkeinModule.mk o R 1 u L := by
  let N := Submodule.span R (relators o R (1 : Rˣ) u)
  have hl := mapDomain_mul_left_mem_span o R (1 : Rˣ) u
  have hr := mapDomain_mul_right_mem_span o R (1 : Rˣ) u
  let := RelatorAlgebra.ring N hl hr
  let := RelatorAlgebra.algebra N hl hr
  let F : MonoidAlgebra R (LinkClass V) →ₐ[R] (LinkClass V →₀ R) ⧸ N :=
    MonoidAlgebra.lift R _ _
      { toFun := fun q => Submodule.Quotient.mk (Finsupp.single q 1)
        map_one' := rfl
        map_mul' := fun a b =>
          ((RelatorAlgebra.mul_mk_single N hl hr a b 1 1).trans (by rw [one_mul])).symm }
  have hF : ∀ x, F x = Submodule.Quotient.mk x.coeff := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of q => exact MonoidAlgebra.lift_of _ q
    | add a b ha hb => simp [ha, hb, Submodule.Quotient.mk_add]
    | smul r a ha => rw [map_smul, ha, MonoidAlgebra.coeff_smul]; rfl
  let p : ClassicalLimit o R u →ₐ[R] (LinkClass V →₀ R) ⧸ N :=
    RingQuot.liftAlgHom R ⟨F, fun x y h => by
      rw [hF, hF, Submodule.Quotient.eq, ← MonoidAlgebra.coeff_sub]
      exact Submodule.subset_span h⟩
  let G : (LinkClass V →₀ R) →ₗ[R] ClassicalLimit o R u :=
    (RingQuot.mkAlgHom R _).toLinearMap ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap
  have hG : N ≤ LinearMap.ker G := Submodule.span_le.2 fun x hx => by
    refine LinearMap.mem_ker.2 (Eq.trans (RingQuot.mkAlgHom_rel R ?_) (map_zero (RingQuot.mkAlgHom R _)))
    rw [sub_zero]
    exact hx
  refine ⟨LinearEquiv.ofLinearMap p.toLinearMap (N.liftQ G hG) ?_ ?_, fun L =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R F _ _).trans (hF _)⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact (RingQuot.liftAlgHom_mkAlgHom_apply R F _ _).trans (hF _)
  · refine LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
    show N.liftQ G hG (p _) = _
    rw [show p (RingQuot.mkAlgHom R _ x) = _ from
      (RingQuot.liftAlgHom_mkAlgHom_apply R F _ x).trans (hF x)]
    rfl

/-- A linear map on the skein module at `q ^ (1/2) = 1` that turns stacking into products and the
empty link into `1` gives a homomorphism of algebras on the classical limit. -/
theorem exists_algHom {A : Type*} [Ring A] [Algebra R A] (g : SkeinModule o R 1 u →ₗ[R] A)
    (hmul : ∀ α β : Link V, g (SkeinModule.mk o R 1 u (α.stack β)) =
      g (SkeinModule.mk o R 1 u α) * g (SkeinModule.mk o R 1 u β))
    (hone : g (SkeinModule.mk o R 1 u (Link.empty V)) = 1) :
    ∃ φ : ClassicalLimit o R u →ₐ[R] A, ∀ L, φ (mk o R u L) = g (SkeinModule.mk o R 1 u L) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_skeinModule o R u
  let f := g ∘ₗ e.toLinearMap
  have hf : ∀ L, f (mk o R u L) = g (SkeinModule.mk o R 1 u L) := fun L => congrArg g (he L)
  refine ⟨AlgHom.ofLinearMap f ?_ ?_, hf⟩
  · rw [← mk_empty o R u, hf, hone]
  · exact map_mul_of_mk o R u f (LinearMap.mul R A) fun α β =>
      (hf (α.stack β)).trans ((hmul α β).trans (congrArg₂ (· * ·) (hf α) (hf β)).symm)

end Skein.RogerYang.ClassicalLimit
