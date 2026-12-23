import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.InvariantTheory.Restriction.Image
import Canon.Lemmas.MainEquivalence.Chart.WeightZero
import Canon.Lemmas.MainEquivalence.DeepBundles.SectionMaps
import Canon.Lemmas.RingTheory.TensorPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Reductions of families, tested at the members

A reduction of a torsor to a closed subgroup is a closed part of the torsor. A reduction of a family
to a smaller subgroup factors through one to a larger subgroup if it lies in this closed part. For
families over a reduced algebra of finite type this is tested at the members.

## Main results

* `HopfAlgebra.AffineTorsor.eq_zero_of_forall_hom`: functions that vanish on all members.
* `LanglandsSpectral.exists_familyAlong_comp_eq`: reductions factor.
* `LanglandsSpectral.exists_familyAlong_comp_eq_of_members`: the test at the members.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

variable {k : Type u} [Field k]

/-- A function on a torsor over a reduced family of affine schemes is zero if it vanishes on all
members. -/
theorem HopfAlgebra.AffineTorsor.eq_zero_of_forall_hom [IsAlgClosed k] [CharZero k] {K A B : Type u}
    [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsReduced B] {V : AffineTorsor k K (A ⊗[k] B)} {a : V.A}
    (h : ∀ x : A →ₐ[k] k, ∃ (V' : AffineTorsor k K (k ⊗[k] B))
      (f : AffineTorsor.Hom (Algebra.TensorProduct.map x (AlgHom.id k B)) V V'),
      f.toAlgHom a = 0) : a = 0 := by
  have : IsReduced (A ⊗[k] B) := Algebra.TensorProduct.isReduced
  have : Algebra.Smooth k K := smooth_of_charZero
  have : Algebra.Smooth (A ⊗[k] B) V.A := V.isTorsor.smooth
  have : IsReduced V.A := SatakeTheory.isReduced_of_smooth (A ⊗[k] B) V.A
  have : Algebra.FiniteType k (A ⊗[k] B) := .trans (S := A) ‹_› inferInstance
  have : Algebra.FiniteType k V.A := .trans (S := A ⊗[k] B) ‹_› inferInstance
  refine MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun χ ↦ ?_
  let c := χ.comp (IsScalarTower.toAlgHom k (A ⊗[k] B) V.A)
  obtain ⟨V', f, hf⟩ := h (c.comp Algebra.TensorProduct.includeLeft)
  let v : k ⊗[k] B →ₐ[k] k := Algebra.TensorProduct.lift (AlgHom.id k k)
    (c.comp Algebra.TensorProduct.includeRight) fun _ _ ↦ Commute.all _ _
  have hv : c = v.comp (Algebra.TensorProduct.map (c.comp Algebra.TensorProduct.includeLeft)
      (AlgHom.id k B)) := Algebra.TensorProduct.ext' fun x y ↦ by simp [v, ← map_mul]
  obtain ⟨g, ⟨hg, -⟩, -⟩ := f.existsUnique_algHom χ v (DFunLike.congr_fun hv)
  rw [← hg, AlgHom.comp_apply, hf, map_zero]

namespace LanglandsSpectral

variable {H L K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] [CommRing K]
  [HopfAlgebra k K] {π : H →ₐc[k] L} {i : L →ₐc[k] K} {π' : H →ₐc[k] K} (hi : ∀ a, i (π a) = π' a)

include hi

/-- Maps of a torsor that vanish where a closed reduction does factor through it. -/
theorem HomAlong.exists_comp_eq_of_surjective {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {E : AffineTorsor k L B}
    {W : AffineTorsor k K B'} {e : HomAlong π (AlgHom.id k B) T E}
    (he : Function.Surjective e.toAlgHom) (r : HomAlong π' ψ T W)
    (hr : ∀ a, e.toAlgHom a = 0 → r.toAlgHom a = 0) :
    ∃ q : HomAlong i ψ E W, q.toAlgHom.comp e.toAlgHom = r.toAlgHom := by
  let f := AlgHom.liftOfSurjective e.toAlgHom he r.toAlgHom hr
  have hf := AlgHom.liftOfSurjective_apply e.toAlgHom he r.toAlgHom hr
  refine ⟨⟨f, fun x ↦ ?_, fun b ↦ ?_⟩, AlgHom.ext hf⟩
  · obtain ⟨a, rfl⟩ := he x
    rw [hf, r.coact_apply, e.coact_apply]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp [f, hf, hi]
  · rw [← r.map_algebraMap, ← hf, e.map_algebraMap]
    rfl

variable [Algebra.FiniteType k H] (hπ : Function.Surjective π) {C : TwoChartCurve k} {A : Type u}
  [CommRing A] [Algebra k A] {T : TwoChartTorsor H C A} {E : TwoChartTorsor L C A}
  {W : TwoChartTorsor K C A} (e : FamilyAlong π T E) (r : FamilyAlong π' T W)

include hπ

/-- **Reductions of families factor through a closed reduction** if they vanish where it does. -/
theorem exists_familyAlong_comp_eq (h₀ : ∀ a, e.hom₀.toAlgHom a = 0 → r.hom₀.toAlgHom a = 0)
    (h₁ : ∀ a, e.hom₁.toAlgHom a = 0 → r.hom₁.toAlgHom a = 0) :
    ∃ q : FamilyAlong i E W, q.hom₀.toAlgHom.comp e.hom₀.toAlgHom = r.hom₀.toAlgHom ∧
      q.hom₁.toAlgHom.comp e.hom₁.toAlgHom = r.hom₁.toAlgHom := by
  obtain ⟨q₀, e₀⟩ := HomAlong.exists_comp_eq_of_surjective hi (e.hom₀.surjective_toAlgHom hπ)
    r.hom₀ h₀
  obtain ⟨q₁, e₁⟩ := HomAlong.exists_comp_eq_of_surjective hi (e.hom₁.surjective_toAlgHom hπ)
    r.hom₁ h₁
  have he : (q₀.map E.ι₀ W.ι₀).toAlgHom.comp e.hom.toAlgHom = r.hom.toAlgHom :=
    algHom_ext_of_hom T.ι₀ (fun b ↦ by simp [HomAlong.map_algebraMap]) (by
      rw [AlgHom.comp_assoc, e.comm₀, ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, e₀,
        r.comm₀])
  refine ⟨⟨q₀, q₁, q₀.map E.ι₀ W.ι₀, HomAlong.map_comp .., ?_⟩, e₀, e₁⟩
  refine (AlgHom.cancel_right (e.hom₁.surjective_toAlgHom hπ)).1 ?_
  rw [AlgHom.comp_assoc, ← e.comm₁, ← AlgHom.comp_assoc, he, r.comm₁, AlgHom.comp_assoc, e₁]

/-- For families over a reduced algebra of finite type this is tested at the members. -/
theorem exists_familyAlong_comp_eq_of_members [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k K]
    [Algebra.FiniteType k A] [IsReduced A] (h : ∀ (x : A →ₐ[k] k) {T' : TwoChartTorsor H C k}
      {E' : TwoChartTorsor L C k} {W' : TwoChartTorsor K C k}, TwoChartTorsor.Hom x T T' →
      TwoChartTorsor.Hom x E E' → TwoChartTorsor.Hom x W W' → ∀ (e' : FamilyAlong π T' E')
      (r' : FamilyAlong π' T' W'), (∀ a, e'.hom₀.toAlgHom a = 0 → r'.hom₀.toAlgHom a = 0) ∧
        ∀ a, e'.hom₁.toAlgHom a = 0 → r'.hom₁.toAlgHom a = 0) :
    ∃ q : FamilyAlong i E W, q.hom₀.toAlgHom.comp e.hom₀.toAlgHom = r.hom₀.toAlgHom ∧
      q.hom₁.toAlgHom.comp e.hom₁.toAlgHom = r.hom₁.toAlgHom := by
  have := C.finiteType₀
  have := C.finiteType₁
  have key (x : A →ₐ[k] k) : ∃ (W' : TwoChartTorsor K C k) (w : TwoChartTorsor.Hom x W W'),
      (∀ a, e.hom₀.toAlgHom a = 0 → w.map₀ (r.hom₀.toAlgHom a) = 0) ∧
        ∀ a, e.hom₁.toAlgHom a = 0 → w.map₁ (r.hom₁.toAlgHom a) = 0 := by
    obtain ⟨T', ⟨t⟩⟩ := T.exists_hom x
    obtain ⟨E', ⟨ε⟩⟩ := E.exists_hom x
    obtain ⟨W', ⟨w⟩⟩ := W.exists_hom x
    obtain ⟨e', he⟩ := e.exists_familyAlong_hom t ε
    obtain ⟨r', hr⟩ := r.exists_familyAlong_hom t w
    refine ⟨W', w, fun a ha ↦ (DFunLike.congr_fun hr.comp₀ a).symm.trans ((h x t ε w e' r').1 _ ?_),
      fun a ha ↦ (DFunLike.congr_fun hr.comp₁ a).symm.trans ((h x t ε w e' r').2 _ ?_)⟩
    · exact (DFunLike.congr_fun he.comp₀ a).trans ((congrArg ε.map₀ ha).trans (map_zero _))
    · exact (DFunLike.congr_fun he.comp₁ a).trans ((congrArg ε.map₁ ha).trans (map_zero _))
  exact exists_familyAlong_comp_eq hi hπ e r
    (fun a ha ↦ AffineTorsor.eq_zero_of_forall_hom fun x ↦
      have ⟨W', w, hw, _⟩ := key x
      ⟨W'.P₀, w.hom₀, hw a ha⟩)
    fun a ha ↦ AffineTorsor.eq_zero_of_forall_hom fun x ↦
      have ⟨W', w, _, hw⟩ := key x
      ⟨W'.P₁, w.hom₁, hw a ha⟩

end LanglandsSpectral
