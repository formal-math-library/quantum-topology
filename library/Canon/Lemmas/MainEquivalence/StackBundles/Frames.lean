import Canon.MainEquivalence.StackBundle
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Frames of vector bundles on prestacks in groupoids

A frame of a vector bundle is a basis.  A frame of a bundle of rank `r + 1` is a dual pair with a
frame of the kernel of its linear form: the first vector, the first coordinate and the other
vectors.

## Main definitions

* `LanglandsStatement.StackBundle.basis`: the basis of a frame.
* `LanglandsStatement.StackBundle.consFrame`: the frames of the kernels are those of the bundle.

## Main results

* `LanglandsStatement.StackBundle.bijective_consFrame_map`,
  `LanglandsStatement.StackBundle.exists_hom_consFrame`: it is an equivalence.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace LanglandsStatement.StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ}

/-- The basis of a frame. -/
def basis (V : StackBundle X r) {a : X.obj} (v : V.frames.obj a) :
    Module.Basis (Fin r) (X.p.obj a) (V.module a) :=
  .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination (X.p.obj a) v.1)
    (Module.bijective_of_surjective_of_rankAtStalk_eq
      (LinearMap.range_eq_top.1 ((Fintype.range_linearCombination _ _).trans v.2))
      fun m hm => by
        have := PrimeSpectrum.nontrivial ⟨m, hm.isPrime⟩
        rw [V.rankAtStalk_eq, Module.rankAtStalk_eq_finrank_of_free]
        simp)).symm

@[simp]
theorem basis_apply (V : StackBundle X r) {a : X.obj} (v : V.frames.obj a) (i : Fin r) :
    V.basis v i = v.1 i := by
  simp [basis]

/-- A vector and a spanning family of the kernel of a linear form that is one on it span. -/
theorem span_range_cons {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : M}
    {ξ : Module.Dual R M} (h : ξ v = 1) {w : Fin r → LinearMap.ker ξ}
    (hw : Submodule.span R (Set.range w) = ⊤) :
    Submodule.span R (Set.range (Fin.cons v (fun i => (w i).1) : Fin (r + 1) → M)) = ⊤ := by
  have hk : LinearMap.ker ξ ≤ Submodule.span R
      (Set.range (Fin.cons v (fun i => (w i).1) : Fin (r + 1) → M)) := by
    have := congrArg (Submodule.map (LinearMap.ker ξ).subtype) hw
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    refine this.ge.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, Fin.cons_succ ..⟩
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x = (x - ξ x • v) + ξ x • v := by simp
  rw [hx]
  exact add_mem (hk (by simp [h])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

variable (V : StackBundle X (r + 1))

/-- **A dual pair with a frame of the kernel** of its linear form, as a frame of the bundle. -/
def consFrame :
    ((X.elementsPrestack V.dualPairs).elementsPrestack V.kernel.frames).toBasedCategory ⥤ᵇ
      (X.elementsPrestack V.frames).toBasedCategory where
  obj P := ⟨P.1.1, ⟨Fin.cons P.1.2.1.1 fun i => (P.2.1 i).1, span_range_cons P.1.2.2 P.2.2⟩⟩
  map {P Q} φ := ⟨φ.1.1, Subtype.ext (funext (Fin.cases (V.dualPairs_vector φ.1)
    fun i => congrArg (fun w => (w.1 i).1) φ.2))⟩
  w := rfl

/-- Maps of dual pairs with frames of the kernels are those of the frames of the bundle. -/
theorem bijective_consFrame_map
    (P Q : ((X.elementsPrestack V.dualPairs).elementsPrestack V.kernel.frames).obj) :
    Function.Bijective (V.consFrame.map : (P ⟶ Q) → _) := by
  refine ⟨fun φ ψ h => CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (congrArg (·.val) h)), fun φ => ?_⟩
  have hφ (i : Fin (r + 1)) := congrFun (congrArg Subtype.val φ.2) i
  have h₀ : V.map φ.val P.1.2.1.1 = Q.1.2.1.1 := hφ 0
  have h₁ (i : Fin r) : V.map φ.val (P.2.1 i).1 = (Q.2.1 i).1 := hφ i.succ
  have h : V.dualMap φ.val P.1.2.1.2 = Q.1.2.1.2 := by
    refine LinearMap.ext_on (span_range_cons Q.1.2.2 Q.2.2) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (congrArg _ h₀.symm).trans ((V.dualMap_map _ _ _).trans
        ((congrArg _ P.1.2.2).trans ((map_one _).trans Q.1.2.2.symm)))
    · exact (congrArg _ (h₁ i).symm).trans ((V.dualMap_map _ _ _).trans
        ((congrArg _ (P.2.1 i).2).trans ((map_zero _).trans (Q.2.1 i).2.symm)))
  exact ⟨⟨⟨φ.val, Subtype.ext (Prod.ext h₀ h)⟩,
    Subtype.ext (funext fun i => Subtype.ext (h₁ i))⟩, rfl⟩

/-- Every frame of the bundle is a dual pair with a frame of the kernel. -/
theorem exists_hom_consFrame (P : (X.elementsPrestack V.frames).obj) :
    ∃ Q, V.consFrame.obj Q = P := by
  obtain ⟨a, v⟩ := P
  let b := V.basis v
  have hb (i : Fin (r + 1)) : b.coord 0 (v.1 i) = if i = 0 then 1 else 0 := by
    rw [← V.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hw : Submodule.span (X.p.obj a) (Set.range fun i : Fin r =>
      (⟨v.1 i.succ, (hb i.succ).trans (if_neg i.succ_ne_zero)⟩ : LinearMap.ker (b.coord 0))) =
        ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hx : x = ∑ i : Fin r, b.repr x.1 i.succ •
        (⟨v.1 i.succ, (hb i.succ).trans (if_neg i.succ_ne_zero)⟩ : LinearMap.ker (b.coord 0)) := by
      refine Subtype.ext ?_
      have h₀ : b.repr x.1 0 = 0 := x.2
      have h := b.sum_repr x.1
      rw [Fin.sum_univ_succ, h₀, zero_smul, zero_add] at h
      simpa [b] using h.symm
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨⟨⟨a, ⟨(v.1 0, b.coord 0), (hb 0).trans (if_pos rfl)⟩⟩, ⟨_, hw⟩⟩,
    congrArg (Sigma.mk a) (Subtype.ext (Fin.cons_self_tail v.1))⟩

end LanglandsStatement.StackBundle

end
