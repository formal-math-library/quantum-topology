import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.MainEquivalence.Uniformisation.IsomPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.MainEquivalence.RationalPoint

/-!
# Maps of torsors from rational points

Two torsors on a curve with rational points are isomorphic if the functions on their isomorphisms
have no pole at these points. This is so if at each place one translate of the two points is
regular.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_hom_of_forall_pairing_mem`
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_hom_of_isRegularAt`: **isomorphisms
  from translates that are regular.**
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor (isom pairing pairing_act)

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T T' : TwoChartTorsor H C k}
  (s : T.RationalPoint ψ) (s' : T'.RationalPoint ψ)

/-- A rational point lies over the generic point of the first chart. -/
theorem eval_algebraMap₀ (a : k ⊗[k] C.A₀) :
    s.eval.comp T.ι₀.toAlgHom (algebraMap _ T.P₀ a) = ψ (C.res₀ k a) :=
  (congrArg s.eval (T.ι₀.map_algebraMap a)).trans (s.eval_algebraMap _)

/-- A rational point lies over the generic point of the second chart. -/
theorem eval_algebraMap₁ (a : k ⊗[k] C.A₁) :
    s.eval.comp T.ι₁.toAlgHom (algebraMap _ T.P₁ a) = ψ (C.res₁ k a) :=
  (congrArg s.eval (T.ι₁.map_algebraMap a)).trans (s.eval_algebraMap _)

variable [IsAlgClosed k] (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- **Maps of torsors from rational points**: the functions on isomorphisms have no pole at the two
points. -/
theorem exists_hom_of_forall_pairing_mem
    (h₀ : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → ∀ b : isom T'.P₀ T.P₀,
      pairing (s'.eval.comp T'.ι₀.toAlgHom) (s.eval.comp T.ι₀.toAlgHom)
        (fun a => (s'.eval_algebraMap₀ a).trans (s.eval_algebraMap₀ a).symm) b ∈ x.ring)
    (h₁ : ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → ∀ b : isom T'.P₁ T.P₁,
      pairing (s'.eval.comp T'.ι₁.toAlgHom) (s.eval.comp T.ι₁.toAlgHom)
        (fun a => (s'.eval_algebraMap₁ a).trans (s.eval_algebraMap₁ a).symm) b ∈ x.ring) :
    ∃ φ : TwoChartTorsor.Hom (AlgHom.id k k) T T', s'.eval.comp φ.map = s.eval := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hi₀ : Function.Injective (ψ.comp ((C.res₀ k).restrictScalars k)) :=
    hψ.injective.comp (C.res₀_injective k)
  have hi₁ : Function.Injective (ψ.comp ((C.res₁ k).restrictScalars k)) :=
    hψ.injective.comp (C.res₁_injective k)
  obtain ⟨f₀, hf₀⟩ := AffineTorsor.exists_hom_of_forall_mem_range hi₀ s'.eval_algebraMap₀
    s.eval_algebraMap₀ fun b => (hψ.mem_range_iff₀ _).2 fun x hx => h₀ x hx b
  obtain ⟨f₁, hf₁⟩ := AffineTorsor.exists_hom_of_forall_mem_range hi₁ s'.eval_algebraMap₁
    s.eval_algebraMap₁ fun b => (hψ.mem_range_iff₁ _).2 fun x hx => h₁ x hx b
  obtain ⟨f, hf, -⟩ := T.ι₀.existsUnique_extend (χ := AlgHom.id k _) (fun _ => rfl)
    (T'.ι₀.comp f₀ fun _ => rfl)
  have hs : s'.eval.comp f.toAlgHom = s.eval := by
    refine T.ι₀.algHom_ext (fun a => ?_) fun b => ?_
    · refine (congrArg s'.eval (DFunLike.congr_fun hf a)).trans (DFunLike.congr_fun hf₀ a)
    · exact (congrArg s'.eval (f.map_algebraMap b)).trans
        ((s'.eval_algebraMap b).trans (s.eval_algebraMap b).symm)
  have hf' : f.comp T.ι₁ (χ := (C.res₁ k).restrictScalars k) (fun _ => rfl) =
      T'.ι₁.comp f₁ fun _ => rfl := by
    refine AffineTorsor.Hom.eq_of_comp_eq hψ.injective s'.eval_algebraMap ?_
    refine (AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (·.comp T.ι₁.toAlgHom) hs).trans ?_)
    exact hf₁.symm.trans (AlgHom.comp_assoc _ _ _)
  exact ⟨{
    map₀ := f₀.toAlgHom
    map₁ := f₁.toAlgHom
    map := f.toAlgHom
    map_algebraMap₀ b := by simp [f₀.map_algebraMap]
    map_algebraMap₁ b := by simp [f₁.map_algebraMap]
    map_algebraMap b := by simp [f.map_algebraMap]
    isEquivariant₀ := f₀.isEquivariant
    isEquivariant₁ := f₁.isEquivariant
    isEquivariant := f.isEquivariant
    comm₀ := hf
    comm₁ := congrArg AffineTorsor.Hom.toAlgHom hf' }, hs⟩

/-- **Maps of torsors from rational points** with one translate that is regular at each place. -/
theorem exists_hom_of_isRegularAt
    (h : ∀ x, ∃ g, (s.act g).IsRegularAt x ∧ (s'.act g).IsRegularAt x) :
    ∃ φ : TwoChartTorsor.Hom (AlgHom.id k k) T T', s'.eval.comp φ.map = s.eval := by
  have key {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
      {χ : B →ₐ[k] B'} {P P' : AffineTorsor k H B} {Q Q' : AffineTorsor k H B'}
      (i : AffineTorsor.Hom χ P Q) (i' : AffineTorsor.Hom χ P' Q') {p : Q →ₐ[k] F} {p' : Q' →ₐ[k] F}
      (hp : ∀ b, p.comp i.toAlgHom (algebraMap B P b) = p'.comp i'.toAlgHom (algebraMap B P' b))
      {x : Place k F} (g : Points k H F) (h : ∀ a, Q.act p g (i.toAlgHom a) ∈ x.ring)
      (h' : ∀ a, Q'.act p' g (i'.toAlgHom a) ∈ x.ring) (b : isom P P') :
      pairing (p.comp i.toAlgHom) (p'.comp i'.toAlgHom) hp b ∈ x.ring := by
    have e (a) : Q.act p g (i.toAlgHom a) = P.act (p.comp i.toAlgHom) g a :=
      DFunLike.congr_fun (P.isAlgebraCoaction.act_comp_of_isEquivariant Q.isAlgebraCoaction
        i.isEquivariant p g.val) a
    have e' (a) : Q'.act p' g (i'.toAlgHom a) = P'.act (p'.comp i'.toAlgHom) g a :=
      DFunLike.congr_fun (P'.isAlgebraCoaction.act_comp_of_isEquivariant Q'.isAlgebraCoaction
        i'.isEquivariant p' g.val) a
    have hg (b) : P.act (p.comp i.toAlgHom) g (algebraMap B P b) =
        P'.act (p'.comp i'.toAlgHom) g (algebraMap B P' b) := by
      rw [P.act_algebraMap, P'.act_algebraMap, hp]
    have hz (z : P.A ⊗[B] P'.A) : pairing (P.act (p.comp i.toAlgHom) g)
        (P'.act (p'.comp i'.toAlgHom) g) hg z ∈ x.ring := by
      induction z with
      | zero => exact (map_zero (pairing _ _ hg)).symm ▸ zero_mem _
      | add a b ha hb => exact (map_add (pairing _ _ hg) a b).symm ▸ add_mem ha hb
      | tmul a b =>
        rw [AffineTorsor.pairing_tmul, ← e, ← e']
        exact mul_mem (h a) (h' b)
    exact pairing_act hp g.val hg b ▸ hz b
  refine exists_hom_of_forall_pairing_mem s s' hψ (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨g, hg, hg'⟩ := h x
    exact key _ _ _ g (hg'.1 hx) (hg.1 hx)
  · obtain ⟨g, hg, hg'⟩ := h x
    exact key _ _ _ g (hg'.2 hx) (hg.2 hx)

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

end
