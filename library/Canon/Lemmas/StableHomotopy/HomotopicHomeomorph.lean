import Canon.Lemmas.StableHomotopy.Basic

/-!
# Maps of spectra that are homotopic to homeomorphisms level by level

A map of spectra that is on every level homotopic, relative to the base point, to a homeomorphism
is a weak equivalence, although the homotopies and homeomorphisms need not commute with the
structure maps.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- A map that is on every level based homotopic to a homeomorphism is a weak equivalence. -/
theorem weakEquivalences_of_homotopic_homeomorph (f : X ⟶ Y)
    (e : ∀ k, X.space k ≃ₜ Y.space k) (H : ∀ k, C(X.space k × I, Y.space k))
    (h0 : ∀ k x, H k (x, 0) = Hom.app f k x) (h1 : ∀ k x, H k (x, 1) = e k x)
    (hb : ∀ k t, H k (X.base k, t) = Y.base k) : weakEquivalences f := by
  refine weakEquivalences_of_bijective f fun k m _ => ?_
  have heb : e k (X.base k) = Y.base k := (h1 k _).symm.trans (hb k 1)
  let push : GenLoop (Fin m) (X.space k) (X.base k) → GenLoop (Fin m) (Y.space k) (Y.base k) :=
    fun γ => ⟨(ContinuousMap.mk (e k) (e k).continuous).comp γ.1,
      fun y hy => (congrArg (e k) (γ.2 y hy)).trans heb⟩
  let pull : GenLoop (Fin m) (Y.space k) (Y.base k) → GenLoop (Fin m) (X.space k) (X.base k) :=
    fun γ => ⟨(ContinuousMap.mk (e k).symm (e k).symm.continuous).comp γ.1,
      fun y hy => (congrArg (e k).symm (γ.2 y hy)).trans ((e k).symm_apply_eq.2 heb.symm)⟩
  have hpush : ∀ γ, GenLoop.Homotopic (f.mapLoop k γ) (push γ) := fun γ =>
    ⟨{ toFun := fun p => H k (γ p.2, p.1)
       continuous_toFun := (H k).continuous.comp
        ((γ.1.continuous.comp continuous_snd).prodMk continuous_fst)
       map_zero_left := fun y => h0 k _
       map_one_left := fun y => h1 k _
       prop' := fun t y hy => by
        show H k (γ y, t) = Hom.app f k (γ y)
        rw [show γ y = X.base k from γ.2 y hy, hb, f.app_base] }⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨γ⟩ ⟨δ⟩ h
    have h' : GenLoop.Homotopic (push γ) (push δ) :=
      ((hpush γ).symm.trans (Quotient.exact h)).trans (hpush δ)
    have h'' := ContinuousMap.HomotopicRel.comp_continuousMap h'
      (ContinuousMap.mk (e k).symm (e k).symm.continuous)
    have he : ∀ g, (ContinuousMap.mk (e k).symm (e k).symm.continuous).comp (push g).1 = g.1 :=
      fun g => ContinuousMap.ext fun y => (e k).symm_apply_apply _
    rw [he, he] at h''
    exact Quotient.sound h''
  · rintro ⟨δ⟩
    refine ⟨Quotient.mk' (pull δ), Quotient.sound ((hpush (pull δ)).trans ?_)⟩
    rw [show push (pull δ) = δ from GenLoop.ext _ _ fun y => (e k).apply_symm_apply _]

end SequentialSpectrum
