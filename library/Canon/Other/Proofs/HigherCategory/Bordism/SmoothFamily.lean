import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Fibrewise smooth submanifolds of a trivial vector bundle

A subset of `E × P` is a fibrewise smooth `d`-dimensional submanifold over the topological
parameter space `P` when near each of its points it can be straightened over `P` by local
diffeomorphisms of `E` depending continuously on the parameter in the `C^∞` topology.
-/

open scoped ContDiff
open Set

namespace Canon.Bordism

variable {E E' F F' P P' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace P] [TopologicalSpace P']

/-- `f` is smooth on `U` along `E`, continuously in the parameter: each restriction to a slice
`E × {s}` is `C^∞` at the points of `U`, and all its derivatives are continuous on `U` jointly in
the point and the parameter. -/
def IsSmoothAlongFibres (f : E × P → F) (U : Set (E × P)) : Prop :=
  (∀ q ∈ U, ContDiffAt ℝ ∞ (fun e ↦ f (e, q.2)) q.1) ∧
    ∀ i : ℕ, ContinuousOn (fun q : E × P ↦ iteratedFDeriv ℝ i (fun e ↦ f (e, q.2)) q.1) U

namespace IsSmoothAlongFibres

variable {f : E × P → F} {U : Set (E × P)}

theorem mono (h : IsSmoothAlongFibres f U) {V : Set (E × P)} (hV : V ⊆ U) :
    IsSmoothAlongFibres f V :=
  ⟨fun q hq ↦ h.1 q (hV hq), fun i ↦ (h.2 i).mono hV⟩

theorem pullback (h : IsSmoothAlongFibres f U) {g : P' → P} (hg : Continuous g) :
    IsSmoothAlongFibres (fun q : E × P' ↦ f (q.1, g q.2)) {q | (q.1, g q.2) ∈ U} :=
  ⟨fun q hq ↦ h.1 (q.1, g q.2) hq, fun i ↦
    (h.2 i).comp (continuous_fst.prodMk (hg.comp continuous_snd)).continuousOn fun _ hq ↦ hq⟩

theorem add {g : E × P → F} (hf : IsSmoothAlongFibres f U) (hg : IsSmoothAlongFibres g U) :
    IsSmoothAlongFibres (f + g) U := by
  refine ⟨fun q hq ↦ (hf.1 q hq).add (hg.1 q hq), fun i ↦
    ((hf.2 i).add (hg.2 i)).congr fun q hq ↦ ?_⟩
  exact iteratedFDeriv_add_apply ((hf.1 q hq).of_le (mod_cast le_top))
    ((hg.1 q hq).of_le (mod_cast le_top))

theorem of_contDiff {g : E → F} (hg : ContDiff ℝ ∞ g) :
    IsSmoothAlongFibres (fun q : E × P ↦ g q.1) U :=
  ⟨fun _ _ ↦ hg.contDiffAt, fun _ ↦
    ((hg.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_fst).continuousOn⟩

theorem comp_left (h : IsSmoothAlongFibres f U) (L : F →L[ℝ] F') :
    IsSmoothAlongFibres (fun q ↦ L (f q)) U := by
  refine ⟨fun q hq ↦ L.contDiff.contDiffAt.comp q.1 (h.1 q hq), fun i ↦ ?_⟩
  refine ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ E) F F'
    L).continuous.comp_continuousOn (h.2 i)).congr fun q hq ↦ ?_
  exact L.iteratedFDeriv_comp_left (h.1 q hq) (i := i) (mod_cast le_top)

theorem comp_right (hU : IsOpen U) (h : IsSmoothAlongFibres f U) (r : E' →L[ℝ] E) :
    IsSmoothAlongFibres (fun q : E' × P ↦ f (r q.1, q.2)) {q | (r q.1, q.2) ∈ U} := by
  refine ⟨fun q hq ↦ ContDiffAt.comp (g := fun e ↦ f (e, q.2)) q.1
    (h.1 (r q.1, q.2) hq) r.contDiff.contDiffAt, fun i ↦ ?_⟩
  refine (((ContinuousMultilinearMap.continuous_precomp (fun _ : Fin i ↦ r)).comp_continuousOn
    ((h.2 i).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q (hq : (r q.1, q.2) ∈ U) ↦ hq))).congr fun q hq ↦ ?_
  have ho : IsOpen {e : E | (e, q.2) ∈ U} := hU.preimage (Continuous.prodMk_left q.2)
  have ho' : IsOpen (r ⁻¹' {e : E | (e, q.2) ∈ U}) := ho.preimage r.continuous
  have hd : ContDiffOn ℝ ∞ (fun e ↦ f (e, q.2)) {e : E | (e, q.2) ∈ U} :=
    fun e he ↦ (h.1 (e, q.2) he).contDiffWithinAt
  have := r.iteratedFDerivWithin_comp_right hd ho.uniqueDiffOn ho'.uniqueDiffOn
    (x := q.1) hq (i := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i ho' hq, iteratedFDerivWithin_of_isOpen i ho hq] at this
  exact this

end IsSmoothAlongFibres

/-- `S ⊆ E × P` is a fibrewise smooth `d`-dimensional submanifold of the trivial bundle `E × P`
over the topological space `P`, for `E` finite-dimensional: every point of `S` lies in the
source of a homeomorphism between open subsets of `E × P` which commutes with the projection to
`P`, is smooth with smooth inverse along `E`, continuously in the parameter, and carries `S` onto
`L × P`, for a `d`-dimensional linear subspace `L` of `E`. Like being a submanifold, the notion
is local on `S`: `S` need not be closed, and a member may be empty next to non-empty ones.


-/
def IsFibrewiseSubmanifold [FiniteDimensional ℝ E] (d : ℕ) (S : Set (E × P)) : Prop :=
  ∀ p ∈ S, ∃ (Φ : OpenPartialHomeomorph (E × P) (E × P)) (L : Submodule ℝ E),
    p ∈ Φ.source ∧ Module.finrank ℝ L = d ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      ∀ q ∈ Φ.source, (q ∈ S ↔ (Φ q).1 ∈ L)

namespace IsFibrewiseSubmanifold

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {d : ℕ} {S : Set (E × P)}

/-- Being a fibrewise submanifold is local. -/
theorem of_local (h : ∀ p ∈ S, ∃ (T : Set (E × P)) (W : Set (E × P)),
    IsFibrewiseSubmanifold d T ∧ p ∈ T ∧ IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, (q ∈ S ↔ q ∈ T)) :
    IsFibrewiseSubmanifold d S := by
  intro p hp
  obtain ⟨T, W, hT, hpT, hW, hpW, hST⟩ := h p hp
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hT p hpT
  refine ⟨Φ.restrOpen W hW, L, ⟨hpΦ, hpW⟩, hL, fun q hq ↦ hfst q hq.1, hs.mono fun q hq ↦ hq.1,
    hs'.mono fun q hq ↦ hq.1, fun q hq ↦ (hST q hq.2).trans (hmem q hq.1)⟩

theorem empty : IsFibrewiseSubmanifold d (∅ : Set (E × P)) := fun _ h ↦ h.elim

/-- The local diffeomorphism over `P'` pulled back along a continuous map of parameters. -/
private def pullChart (Φ : OpenPartialHomeomorph (E × P) (E × P))
    (hfst : ∀ q ∈ Φ.source, (Φ q).2 = q.2) {f : P' → P} (hf : Continuous f) :
    OpenPartialHomeomorph (E × P') (E × P') where
  toFun q := ((Φ (q.1, f q.2)).1, q.2)
  invFun q := ((Φ.symm (q.1, f q.2)).1, q.2)
  source := {q | (q.1, f q.2) ∈ Φ.source}
  target := {q | (q.1, f q.2) ∈ Φ.target}
  map_source' q hq := by
    have h := Φ.map_source hq
    rwa [← Prod.mk.eta (p := Φ (q.1, f q.2)), hfst _ hq] at h
  map_target' q hq := by
    have h := Φ.map_target hq
    have h2 : (Φ.symm (q.1, f q.2)).2 = f q.2 := by
      rw [← hfst _ h, Φ.right_inv hq]
    rwa [← Prod.mk.eta (p := Φ.symm (q.1, f q.2)), h2] at h
  left_inv' q hq := by
    ext1
    · have h : ((Φ (q.1, f q.2)).1, f q.2) = Φ (q.1, f q.2) := by
        ext1
        · rfl
        · exact (hfst _ hq).symm
      simp only [h, Φ.left_inv hq]
    · rfl
  right_inv' q hq := by
    ext1
    · have h : ((Φ.symm (q.1, f q.2)).1, f q.2) = Φ.symm (q.1, f q.2) := by
        ext1
        · rfl
        · simp only
          rw [← hfst _ (Φ.map_target hq), Φ.right_inv hq]
      simp only [h, Φ.right_inv hq]
    · rfl
  open_source := Φ.open_source.preimage (continuous_fst.prodMk (hf.comp continuous_snd))
  open_target := Φ.open_target.preimage (continuous_fst.prodMk (hf.comp continuous_snd))
  continuousOn_toFun := ((continuous_fst.comp_continuousOn (Φ.continuousOn.comp
    (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun _ h ↦ h)).prodMk
      continuous_snd.continuousOn)
  continuousOn_invFun := ((continuous_fst.comp_continuousOn (Φ.symm.continuousOn.comp
    (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun _ h ↦ h)).prodMk
      continuous_snd.continuousOn)

/-- Fibrewise submanifolds pull back along continuous maps of parameters. -/
theorem preimage (hS : IsFibrewiseSubmanifold d S) {f : P' → P} (hf : Continuous f) :
    IsFibrewiseSubmanifold d (Prod.map id f ⁻¹' S) := by
  intro p hp
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS _ hp
  exact ⟨pullChart Φ hfst hf, L, hpΦ, hL, fun q _ ↦ rfl, hs.pullback hf, hs'.pullback hf,
    fun q hq ↦ hmem _ hq⟩

/-- The local diffeomorphism of a larger space extending one of a retract. -/
private def enlargeChart (ι : E →L[ℝ] E') (r : E' →L[ℝ] E) (hr : ∀ e, r (ι e) = e)
    (Φ : OpenPartialHomeomorph (E × P) (E × P)) (hfst : ∀ q ∈ Φ.source, (Φ q).2 = q.2) :
    OpenPartialHomeomorph (E' × P) (E' × P) where
  toFun q := (ι (Φ (r q.1, q.2)).1 + (q.1 - ι (r q.1)), q.2)
  invFun q := (ι (Φ.symm (r q.1, q.2)).1 + (q.1 - ι (r q.1)), q.2)
  source := {q | (r q.1, q.2) ∈ Φ.source}
  target := {q | (r q.1, q.2) ∈ Φ.target}
  map_source' q hq := by
    have h := Φ.map_source hq
    rw [← Prod.mk.eta (p := Φ (r q.1, q.2)), hfst _ hq] at h
    simpa [hr] using h
  map_target' q hq := by
    have h := Φ.map_target hq
    have h2 : (Φ.symm (r q.1, q.2)).2 = q.2 := by rw [← hfst _ h, Φ.right_inv hq]
    rw [← Prod.mk.eta (p := Φ.symm (r q.1, q.2)), h2] at h
    simpa [hr] using h
  left_inv' q hq := by
    have h : ((Φ (r q.1, q.2)).1, q.2) = Φ (r q.1, q.2) := by
      ext1
      · rfl
      · exact (hfst _ hq).symm
    ext1 <;> simp [hr, h, Φ.left_inv hq]
  right_inv' q hq := by
    have h : ((Φ.symm (r q.1, q.2)).1, q.2) = Φ.symm (r q.1, q.2) := by
      ext1
      · rfl
      · simp only
        rw [← hfst _ (Φ.map_target hq), Φ.right_inv hq]
    ext1 <;> simp [hr, h, Φ.right_inv hq]
  open_source := Φ.open_source.preimage (by fun_prop)
  open_target := Φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := ((((ι.continuous.comp continuous_fst).comp_continuousOn
    (Φ.continuousOn.comp (by fun_prop : Continuous fun q : E' × P ↦ (r q.1, q.2)).continuousOn
      fun _ h ↦ h)).add (by fun_prop)).prodMk continuous_snd.continuousOn)
  continuousOn_invFun := ((((ι.continuous.comp continuous_fst).comp_continuousOn
    (Φ.symm.continuousOn.comp (by fun_prop : Continuous fun q : E' × P ↦ (r q.1, q.2)).continuousOn
      fun _ h ↦ h)).add (by fun_prop)).prodMk continuous_snd.continuousOn)

/-- A fibrewise submanifold of a subspace is one of the whole space. -/
theorem image_of_retraction (hS : IsFibrewiseSubmanifold d S) (ι : E →L[ℝ] E') (r : E' →L[ℝ] E)
    (hr : ∀ e, r (ι e) = e) : IsFibrewiseSubmanifold d (Prod.map ι id '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS p hp
  have hres : IsSmoothAlongFibres (fun q : E' × P ↦ q.1 - ι (r q.1)) univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e - ι (r e))
      (contDiff_id.sub (ι.contDiff.comp r.contDiff))
  have hinj : Function.Injective ι.toLinearMap := fun a b h ↦ by
    simpa [hr] using congrArg r h
  refine ⟨enlargeChart ι r hr Φ hfst, L.map ι.toLinearMap, by simpa [enlargeChart, hr] using hpΦ,
    ?_, fun q _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [← hL]
    exact (Submodule.equivMapOfInjective ι.toLinearMap hinj L).finrank_eq.symm
  · exact ((hs.comp_right Φ.open_source r).comp_left ι).add (hres.mono (subset_univ _))
  · exact ((hs'.comp_right Φ.open_target r).comp_left ι).add (hres.mono (subset_univ _))
  · have hc : (enlargeChart ι r hr Φ hfst q).1 = ι (Φ (r q.1, q.2)).1 + (q.1 - ι (r q.1)) := rfl
    rw [hc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(Φ a).1, (hmem _ ?_).1 ha, ?_⟩
      · simpa [enlargeChart, hr] using hq
      · simp [hr]
    · rintro ⟨b, hb, hbq⟩
      replace hbq : ι b = ι (Φ (r q.1, q.2)).1 + (q.1 - ι (r q.1)) := hbq
      have hb' : b = (Φ (r q.1, q.2)).1 := by
        simpa [hr] using congrArg r hbq
      have hq1 : ι (r q.1) = q.1 := by
        subst hb'
        exact (sub_eq_zero.1 (add_eq_left.1 hbq.symm)).symm
      exact ⟨(r q.1, q.2), (hmem _ hq).2 (hb' ▸ hb), by ext1 <;> simp [hq1]⟩

end IsFibrewiseSubmanifold

end Canon.Bordism
