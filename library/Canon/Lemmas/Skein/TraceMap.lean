/-
Values, surjectivity and the unitary restriction of the trace map.
-/
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.TraceAlgebraMap
import Canon.Skein.TraceMap

/-!
# The trace map: values on links, surjectivity, unitary restriction

Let `M` be a connected oriented Hausdorff manifold and `ι` a homomorphism from a group `G` to the
two-by-two complex matrices with values of determinant one.

## Main statements

* `Skein.SkeinModule.traceMap_mk_link`, `Skein.SkeinModule.traceMap_mk_knot`: the trace map sends
  a framed link to the product of the functions `-tr_γ` of its core curves.
* `Skein.SkeinModule.traceMap_su2_eq_unitaryRestriction`: the trace map of `SU(2)` is the trace
  map of `SL₂(ℂ)` followed by the restriction of functions to the unitary representations.
* `Skein.SkeinModule.traceMap_surjective`: for a 3-manifold the trace map is surjective.
-/

open scoped Manifold ContDiff
open CharacterVariety

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (x : M)
  {G : Type*} [Group G] (ι : G →* Matrix (Fin 2) (Fin 2) ℂ)
  [T2Space M] [ConnectedSpace M] (hι : ∀ g, (ι g).det = 1)

include hι in
/-- The value of the trace map on a framed link: the product over its components of the
functions `-tr_γ` of elements represented by its core curves. -/
theorem traceMap_mk_link {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    (traceMap o x ι (mk o ℂ (-1) L) : (FundamentalGroup M x →* G) → ℂ) =
      ∏ i, -traceFun ι (γ i) :=
  ((Classical.choose_spec (exists_traceMap o x ι)).1 ⟨‹_›, ‹_›, hι⟩).1 k L c hL γ hγ

include hι in
/-- The value of the trace map on a framed knot: minus the trace function of an element
represented by its core curve. -/
theorem traceMap_mk_knot {K : FramedLink I M} {c : C(Circle, M)} {γ : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hγ : FundamentalGroup.RepresentsLoop γ c) :
    (traceMap o x ι (mk o ℂ (-1) K) : (FundamentalGroup M x →* G) → ℂ) = -traceFun ι γ := by
  rw [traceMap_mk_link o x ι hι hK (γ := fun _ => γ) fun _ => hγ, Fin.prod_univ_one]

/-- **The trace map of `SU(2)`** is the trace map of `SL₂(ℂ)` followed by the restriction of
functions to the unitary representations. -/
theorem traceMap_su2_eq_unitaryRestriction (a : SkeinModule o ℂ (-1)) :
    (traceMap o x (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype a :
        (FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℂ) =
      unitaryRestriction (FundamentalGroup M x)
        (traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
          (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have h : (traceAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype
        (FundamentalGroup M x)).val.toLinearMap ∘ₗ
      traceMap o x (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype =
      ((unitaryRestriction (FundamentalGroup M x)).toLinearMap ∘ₗ
        (traceAlgebra (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
          (FundamentalGroup M x)).val.toLinearMap) ∘ₗ
      traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) :=
    hom_ext o ℂ (-1) fun L => by
      obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
      choose g hg using fun i => FundamentalGroup.exists_representsLoop x (c i)
      show (traceMap o x (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype (mk o ℂ (-1) L) :
          (FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℂ) =
        unitaryRestriction (FundamentalGroup M x)
          (traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
            (mk o ℂ (-1) L) :
            (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ)
      rw [traceMap_mk_link o x _ (fun g => (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2) hc hg,
        traceMap_mk_link o x _ (fun g => g.det_coe) hc hg, map_prod]
      rfl
  exact DFunLike.congr_fun h a

include hι in
/-- For a 3-manifold the trace map is surjective: every element of the algebra of trace
functions is the image of a skein. -/
theorem traceMap_surjective (hE : Module.finrank ℝ E = 3) :
    Function.Surjective (traceMap o x ι) := by
  have hrange : ∀ f ∈ Submodule.span ℂ (Set.range (traceFun (Γ := FundamentalGroup M x) ι)),
      ∃ a, (traceMap o x ι a : (FundamentalGroup M x →* G) → ℂ) = f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨γ, rfl⟩ := hf
      obtain ⟨K, c, hK, hc⟩ := Homotopy.exists_hasCores_representsLoop (I := I) hE x
        (fun _ : Fin 1 => γ)
      refine ⟨-mk o ℂ (-1) K, ?_⟩
      have hK' : K.HasCores fun _ : Fin 1 => c 0 := by
        have hc0 : c = fun _ : Fin 1 => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
        rwa [← hc0]
      rw [map_neg, NegMemClass.coe_neg, traceMap_mk_knot o x ι hι hK' (hc 0), neg_neg]
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, by rw [map_add]; rfl⟩
    | smul t f _ hf =>
      obtain ⟨a, rfl⟩ := hf
      exact ⟨t • a, by rw [map_smul]; rfl⟩
  intro f
  have hf : (f : (FundamentalGroup M x →* G) → ℂ) ∈
      Submodule.span ℂ (Set.range (traceFun (Γ := FundamentalGroup M x) ι)) := by
    rw [← traceAlgebra_toSubmodule_eq_span ι hι]
    exact f.2
  obtain ⟨a, ha⟩ := hrange f hf
  exact ⟨a, Subtype.ext ha⟩

end Skein.SkeinModule
