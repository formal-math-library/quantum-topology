import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.Lemmas.StableHomotopy.PathSpectrum

/-!
# Equivariant homotopies of maps of naive equivariant spectra

For a naive `G`-spectrum `Y` the path spectrum `Y^I` is a naive `G`-spectrum, with `G` acting on
paths pointwise; the evaluations `Y^I → Y` and the constant paths `Y → Y^I` are equivariant, and
the latter is a Borel weak equivalence.  Hence two maps of naive `G`-spectra that are homotopic
through equivariant maps have the same image in the homotopy category `ho Sh_G`.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] (Y : GSpectrum.{u} G)

/-- The path spectrum `Y^I` of a naive `G`-spectrum: the path spectrum of the underlying
spectrum, with the action of `G` on paths pointwise, `(g • p) r = g • p r`. -/
abbrev pathSpectrum : GSpectrum.{u} G where
  toSequentialSpectrum := Y.toSequentialSpectrum.pathSpectrum
  act n g p := ⟨fun r => Y.act n g (p r),
    (Y.continuous_act n).comp (continuous_const.prodMk p.continuous)⟩
  act_one n p := ContinuousMap.ext fun r => Y.act_one n (p r)
  act_mul n g h p := ContinuousMap.ext fun r => Y.act_mul n g h (p r)
  continuous_act n := ContinuousMap.continuous_of_continuous_uncurry _
    ((Y.continuous_act n).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  act_base n g := ContinuousMap.ext fun _ => Y.act_base n g
  act_structMap n g s p := ContinuousMap.ext fun r => Y.act_structMap n g s (p r)

/-- Evaluation of paths at the time `t`, a map of naive `G`-spectra `Y^I → Y`. -/
def pathEval (t : I) : Y.pathSpectrum ⟶ Y :=
  ⟨Y.toSequentialSpectrum.pathEval t, fun _ _ _ => rfl⟩

/-- The constant paths, a map of naive `G`-spectra `Y → Y^I`. -/
def pathConst : Y ⟶ Y.pathSpectrum :=
  ⟨Y.toSequentialSpectrum.pathConst, fun _ _ _ => ContinuousMap.ext fun _ => rfl⟩

/-- Evaluating a constant path gives back the point. -/
@[simp, reassoc]
theorem pathConst_pathEval (t : I) : Y.pathConst ≫ Y.pathEval t = 𝟙 Y := rfl

/-- The map `Y → Y^I` of constant paths is a Borel weak equivalence. -/
theorem borelWeakEquivalences_pathConst : borelWeakEquivalences G Y.pathConst :=
  Y.toSequentialSpectrum.weakEquivalences_pathConst

/-- Every functor that inverts the Borel weak equivalences identifies the evaluations of the
path spectrum at any two times: both are inverse to the image of the map of constant paths. -/
theorem map_pathEval_eq {D : Type*} [Category D] (F : GSpectrum.{u} G ⥤ D)
    (hF : (borelWeakEquivalences.{u} G).IsInvertedBy F) (s t : I) :
    F.map (Y.pathEval s) = F.map (Y.pathEval t) := by
  have : IsIso (F.map Y.pathConst) := hF _ Y.borelWeakEquivalences_pathConst
  rw [← cancel_epi (F.map Y.pathConst), ← F.map_comp, ← F.map_comp, pathConst_pathEval,
    pathConst_pathEval]

variable {Y} {A : GSpectrum.{u} G} {f g : A ⟶ Y}

/-- Two maps of naive `G`-spectra with a homotopy between the underlying maps of spectra that is
equivariant at each time have the same image under every functor that inverts the Borel weak
equivalences. -/
theorem map_eq_of_homotopy (h : SequentialSpectrum.Homotopy f.hom g.hom)
    (hh : ∀ n γ a, SequentialSpectrum.Hom.app h.hom n (A.act n γ a) =
      Y.pathSpectrum.act n γ (SequentialSpectrum.Hom.app h.hom n a))
    {D : Type*} [Category D] (F : GSpectrum.{u} G ⥤ D)
    (hF : (borelWeakEquivalences.{u} G).IsInvertedBy F) : F.map f = F.map g := by
  let H : A ⟶ Y.pathSpectrum := ⟨h.hom, hh⟩
  have h0 : H ≫ Y.pathEval 0 = f := hom_ext h.eval_zero
  have h1 : H ≫ Y.pathEval 1 = g := hom_ext h.eval_one
  rw [← h0, ← h1, F.map_comp, F.map_comp, Y.map_pathEval_eq F hF 0 1]

/-- Two maps of naive `G`-spectra with a homotopy between the underlying maps of spectra that is
equivariant at each time are equal in the homotopy category `ho Sh_G`. -/
theorem eq_in_ho_of_homotopy (h : SequentialSpectrum.Homotopy f.hom g.hom)
    (hh : ∀ n γ a, SequentialSpectrum.Hom.app h.hom n (A.act n γ a) =
      Y.pathSpectrum.act n γ (SequentialSpectrum.Hom.app h.hom n a)) :
    (toBorelHomotopyCategory G).map f = (toBorelHomotopyCategory G).map g :=
  map_eq_of_homotopy h hh _ (borelWeakEquivalences G).Q_inverts

end GSpectrum
