/-
The value of a stated web of the thickened half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.ReadingValue
import Canon.Lemmas.Skein.SLnCounit.WebReadingFamily
import Canon.Lemmas.Skein.SLnCounit.WebReadingUnique

/-!
# The value of a stated web of the half-plane

A stated web is presented by a reading with states.  The entry of the value of the reading at the
states, listed by increasing height, is independent of the presentation and invariant under
isotopy: it is the value of the web.

## Main definitions

* `Skein.SLnCounit.webVal`: the value.

## Main results

* `Skein.SLnCounit.webVal_eq`: every presentation gives it.
* `Skein.SLnCounit.webVal_eq_of_isotopic`: isotopy invariance.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N N' : Net n}

/-- A renumbering keeps the entries of the value of a reading. -/
theorem entry_readingVal_pull (r : N.Renumbering N') {γ : Reading N'} (hγ : γ.IsWeb)
    (a b : List (Fin n)) :
    entry (readingVal v (r.pull γ)) a b = entry (readingVal v γ) a b := by
  obtain ⟨m, hm, h⟩ := readingVal_eq v hγ
  obtain ⟨m', hm', h'⟩ := readingVal_eq v (r.isWeb_pull hγ)
  obtain ⟨D, hn, hD⟩ := hγ.exists_near_isShaped (lt_min hm hm')
  obtain ⟨hgood, hval⟩ := h D (hn.mono (min_le_left _ _)) hD
  have hnear : (r.pull γ).Near m' (r.pullDrawing D) :=
    ⟨fun i => (hn.mono (min_le_right _ _)).1 (r.loops i),
      fun j => (hn.mono (min_le_right _ _)).2 (r.edges j)⟩
  obtain ⟨hgood', hval'⟩ := h' _ hnear (r.isGood_pullDrawing hgood).toIsShaped
  obtain ⟨up, hup⟩ := IsUp.exists_isUp hgood
  obtain ⟨C, hC, -⟩ := hup.exists_isAdapted hgood
  rw [← hval, ← hval', ← drawingVal_eq_goodVal v hgood hC,
    ← drawingVal_eq_goodVal v hgood' (r.isAdapted_pullChoice hC),
    r.entry_drawingVal_pull v hgood hC]

/-- **Two presentations of one web give the same entry.** -/
theorem entry_readingVal_eq_of_presents {γ : Reading N} {γ' : Reading N'}
    {σ : Fin N.ends → Fin n} {σ' : Fin N'.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    (h' : γ'.Presents σ' W) :
    entry (readingVal v γ) [] (List.ofFn σ) = entry (readingVal v γ') [] (List.ofFn σ') := by
  obtain ⟨r, hσ, Γ, hΓ, hweb, h0, h1⟩ := h.exists_renumbering_family (NeZero.ne n) h'
  have key := readingVal_eq_of_family v isPreconnected_Icc hΓ hweb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [h0, h1] at key
  have hl : List.ofFn σ = List.ofFn σ' := by
    rw [List.ofFn_congr r.ends_eq σ]
    exact congrArg List.ofFn (funext fun i => by rw [← hσ]; simp)
  rw [key, entry_readingVal_pull v r h'.isWeb, hl]

/-- **The value of a stated web**: the entry of the value of a presenting reading at the states. -/
def webVal (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) : R :=
  entry (readingVal v (exists_presents W).choose_spec.choose) []
    (List.ofFn (exists_presents W).choose_spec.choose_spec.choose)

/-- **Every presentation gives the value.** -/
theorem webVal_eq {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W) :
    webVal v W = entry (readingVal v γ) [] (List.ofFn σ) :=
  entry_readingVal_eq_of_presents v
    (exists_presents W).choose_spec.choose_spec.choose_spec.2 h

/-- The value is constant along a deformation. -/
theorem webVal_eq_of_deformation (hn : 2 ≤ n)
    {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : FramedWeb.Deformation W W') :
    webVal v W = webVal v W' := by
  obtain ⟨N, γ, σ, hγ, hweb, h0, h1⟩ := exists_family_presents hn h
  rw [webVal_eq v h0, webVal_eq v h1, readingVal_eq_of_family v isPreconnected_Icc hγ hweb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)]

/-- **The value is invariant under isotopy.** -/
theorem webVal_eq_of_isotopic (hn : 2 ≤ n)
    {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : W.Isotopic W') :
    webVal v W = webVal v W' := by
  induction h with
  | rel _ _ h => exact webVal_eq_of_deformation v hn h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Skein.SLnCounit

end
