import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Classification
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction

/-!
# Reductions of a bundle on a curve lift along thickenings

Let `P` be a closed subgroup of a reductive group `G`, and let a family of `G`-torsors on a curve
have a reduction to `P` modulo a square-zero ideal of the parameters. The reduction lifts as soon
as every adjoint form over the overlap with values in the ideal is a Čech difference up to a form of
the reduction, that is as soon as the quotient of the adjoint bundles has no first cohomology.

## Main definitions

* `LanglandsSpectral.HomAlong.IsReductionForm`: adjoint forms that come from the reduction.

## Main results

* `LanglandsSpectral.exists_familyAlong_lift`: reductions lift.
-/

noncomputable section

universe u

open RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

namespace HomAlong

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {T : AffineTorsor k H B} {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U)
  {I : Ideal T.A} {J : Ideal U.A}

/-- The adjoint form `δ` of a torsor comes from the adjoint form `ε` of a reduction. -/
def IsReductionForm (δ : adjointForms T.coaction I) (ε : adjointForms U.coaction J) : Prop :=
  ∀ f, r.toAlgHom (δ.1 f) = ε.1 (π f)

/-- A twist by a form of the reduction restricts to the twist of the reduction. -/
theorem IsReductionForm.apply_twist {r : HomAlong π (AlgHom.id k B) T U}
    {δ : adjointForms T.coaction I} {ε : adjointForms U.coaction J} (h : r.IsReductionForm δ ε)
    (hI : I ^ 2 = ⊥) (hJ : J ^ 2 = ⊥) {ψ : B' →ₐ[k] B} {T₁ : AffineTorsor k H B'}
    {U₁ : AffineTorsor k H' B'} {r₁ : HomAlong π (AlgHom.id k B') T₁ U₁}
    {g : AffineTorsor.Hom ψ T₁ T} {g' : AffineTorsor.Hom ψ U₁ U}
    (hg : r.toAlgHom.comp g.toAlgHom = g'.toAlgHom.comp r₁.toAlgHom) (a : T₁.A) :
    r.toAlgHom ((g.twist hI δ).toAlgHom a) = (g'.twist hJ ε).toAlgHom (r₁.toAlgHom a) := by
  have h₁ : r.toAlgHom.comp (formPoint hI δ).ofConv =
      (formPoint hJ ε).ofConv.comp (π : H →ₐ[k] H') := by
    refine AlgHom.ext fun f ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, formPoint_apply, formPoint_apply, map_add, h,
      AlgHom.commutes]
    congr 2
    exact (CoalgHomClass.counit_comp_apply π f).symm
  refine (DFunLike.congr_fun (T₁.isAlgebraCoaction.comp_act r.toAlgHom g.toAlgHom
    (formPoint hI δ)) a).trans ?_
  show T₁.isAlgebraCoaction.act _ _ a = U₁.isAlgebraCoaction.act _ _ _
  rw [IsAlgebraCoaction.act_apply, IsAlgebraCoaction.act_apply, r₁.coact_apply, hg, h₁]
  induction T₁.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f => simp

end HomAlong

variable {C : TwoChartCurve k} {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀]
  [Algebra k R₀] {p : R →ₐ[k] R₀} {E T : TwoChartTorsor H C R} {E₀ : TwoChartTorsor H C R₀}
  {U : TwoChartTorsor H' C R} {U₀ : TwoChartTorsor H' C R₀}

/-- Every adjoint form of `T` over the overlap with values in the kernel of the thickening is a
Čech difference up to a form of the reduction `U`. -/
def FamilyAlong.FormsReduce (r : FamilyAlong π T U) (q : TwoChartTorsor.Hom p T E₀)
    (u : TwoChartTorsor.Hom p U U₀) : Prop :=
  ∀ δ : adjointForms T.P.coaction q.homOverlap.ker, ∃ ε₀ ε₁,
    ∃ ε : adjointForms U.P.coaction u.homOverlap.ker,
      r.hom.IsReductionForm (δ - q.formsCech (ε₀, ε₁)) ε

/-- **Reductions lift along thickenings.** Let `E` be a lift of `E₀` and let `U` be a lift of a
reduction of `E₀`. If the adjoint forms of the family induced from `U` reduce, then `E` has a
reduction that lifts the given one. -/
theorem exists_familyAlong_lift [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hp : Function.Surjective p)
    (sq : RingHom.ker p.toRingHom ^ 2 = ⊥) (q : TwoChartTorsor.Hom p E E₀)
    {r₀ : FamilyAlong π E₀ U₀} {r : FamilyAlong π T U} {t : TwoChartTorsor.Hom p T E₀}
    {u : TwoChartTorsor.Hom p U U₀} (hr : r.Commutes r₀ t u) (h : r.FormsReduce t u) :
    ∃ (V : TwoChartTorsor H' C R) (v : TwoChartTorsor.Hom p V U₀) (s : FamilyAlong π E V),
      s.Commutes r₀ q v := by
  have ht := t.isSquareZero hp sq
  have hu := u.isSquareZero hp sq
  obtain ⟨δ, hδ⟩ := TwoChartTorsor.Hom.exists_hasClass ht hμ hp sq q
  obtain ⟨ε₀, ε₁, ε, hε⟩ := h δ
  obtain ⟨D⟩ : t.HasClass ht q (δ - t.formsCech (ε₀, ε₁)) :=
    hδ.iff_sub_mem_range.2 ⟨(ε₀, ε₁), Subtype.ext (sub_sub_cancel _ _).symm⟩
  let V : TwoChartTorsor H' C R := ⟨U.P₀, U.P₁, U.P, U.ι₀, U.ι₁.twist hu.sq ε⟩
  let v : TwoChartTorsor.Hom p V U₀ :=
    ⟨u.map₀, u.map₁, u.map, u.map_algebraMap₀, u.map_algebraMap₁, u.map_algebraMap,
      u.isEquivariant₀, u.isEquivariant₁, u.isEquivariant, u.comm₀,
      AlgHom.ext fun a ↦
        ((RingHom.sub_mem_ker_iff _).1 (U.ι₁.twist_apply_sub_mem hu.sq ε a)).trans (u.map_ι₁ a)⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : AffineTorsor.Hom (AlgHom.id k _) E.P₀ T.P₀,
      ∀ a, i.toAlgHom (D.e₀.toAlgHom a) = a := ⟨_, D.e₀.inv_apply_apply AlgHom.id_apply⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : AffineTorsor.Hom (AlgHom.id k _) E.P₁ T.P₁,
      ∀ a, i.toAlgHom (D.e₁.toAlgHom a) = a := ⟨_, D.e₁.inv_apply_apply AlgHom.id_apply⟩
  obtain ⟨i, hi⟩ : ∃ i : AffineTorsor.Hom (AlgHom.id k _) E.P T.P,
      ∀ a, i.toAlgHom (D.e.toAlgHom a) = a := ⟨_, D.e.inv_apply_apply AlgHom.id_apply⟩
  let s : FamilyAlong π E V :=
    { hom₀ := r.hom₀.compHom i₀ fun _ ↦ rfl
      hom₁ := r.hom₁.compHom i₁ fun _ ↦ rfl
      hom := r.hom.compHom i fun _ ↦ rfl
      comm₀ := AlgHom.ext fun a ↦ by
        obtain ⟨a, rfl⟩ := (D.e₀.bijective fun _ ↦ rfl).2 a
        show r.hom.toAlgHom (i.toAlgHom (E.ι₀.toAlgHom (D.e₀.toAlgHom a))) =
          U.ι₀.toAlgHom (r.hom₀.toAlgHom (i₀.toAlgHom (D.e₀.toAlgHom a)))
        rw [← D.comm₀, hi, hi₀]
        exact DFunLike.congr_fun r.comm₀ a
      comm₁ := AlgHom.ext fun a ↦ by
        obtain ⟨a, rfl⟩ := (D.e₁.bijective fun _ ↦ rfl).2 a
        show r.hom.toAlgHom (i.toAlgHom (E.ι₁.toAlgHom (D.e₁.toAlgHom a))) =
          (U.ι₁.twist hu.sq ε).toAlgHom
            (r.hom₁.toAlgHom (i₁.toAlgHom (D.e₁.toAlgHom a)))
        rw [← D.comm₁, hi, hi₁]
        exact hε.apply_twist ht.sq hu.sq r.comm₁ a }
  have h₀ : r₀.hom₀.toAlgHom.comp q.map₀ = v.map₀.comp s.hom₀.toAlgHom := AlgHom.ext fun a ↦ by
    obtain ⟨a, rfl⟩ := (D.e₀.bijective fun _ ↦ rfl).2 a
    show r₀.hom₀.toAlgHom (q.map₀ (D.e₀.toAlgHom a)) =
      u.map₀ (r.hom₀.toAlgHom (i₀.toAlgHom (D.e₀.toAlgHom a)))
    rw [D.proj₀, hi₀]
    exact DFunLike.congr_fun hr.comp₀ a
  refine ⟨V, v, s, h₀, AlgHom.ext fun a ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (D.e₁.bijective fun _ ↦ rfl).2 a
    show r₀.hom₁.toAlgHom (q.map₁ (D.e₁.toAlgHom a)) =
      u.map₁ (r.hom₁.toAlgHom (i₁.toAlgHom (D.e₁.toAlgHom a)))
    rw [D.proj₁, hi₁]
    exact DFunLike.congr_fun hr.comp₁ a
  · refine algHom_ext_of_hom E.ι₀ (fun b ↦ ?_) (AlgHom.ext fun a ↦ ?_)
    · simp [q.map_algebraMap, v.map_algebraMap, r₀.hom.map_algebraMap, s.hom.map_algebraMap]
    · show r₀.hom.toAlgHom (q.map (E.ι₀.toAlgHom a)) = v.map (s.hom.toAlgHom (E.ι₀.toAlgHom a))
      rw [q.map_ι₀, show s.hom.toAlgHom (E.ι₀.toAlgHom a) = V.ι₀.toAlgHom (s.hom₀.toAlgHom a) from
        DFunLike.congr_fun s.comm₀ a, v.map_ι₀]
      exact (DFunLike.congr_fun r₀.comm₀ (q.map₀ a)).trans
        (congrArg U₀.ι₀.toAlgHom (DFunLike.congr_fun h₀ a))

end LanglandsSpectral

end
