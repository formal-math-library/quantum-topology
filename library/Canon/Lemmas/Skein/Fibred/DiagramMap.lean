/-
The diagram map of a fibred three-manifold.
-/
import Canon.Lemmas.Skein.Fibred.SkeinRelation
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.ModuleLift

/-!
# The diagram map

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  The value
of framed links is the same for isotopic links, satisfies the Kauffman relation on skein triples
and multiplies by `-(A² + A⁻²)` when a trivial component is added.  It therefore defines a linear
map from the Kauffman bracket skein module of `M` to the module of link diagrams of `F`.  This
map sends the class of a framed link whose cores have a regular shadow to a power of `-A³` times
the class of a shadow diagram of the cores.

## Main results

* `Skein.Fibred.exists_linearMap_shadow`: the diagram map.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **The diagram map.**  For a smoothly fibred map `p : M → F` there is a linear map
from the skein module of `M` to the diagram module of `F` which sends the class of every framed
link with regular shadow to a power of `-A³` times the class of any shadow diagram of its
cores. -/
theorem exists_linearMap_shadow [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) :
    ∃ Φ : SkeinModule o R A →ₗ[R] LoopSkein T R A (∅ : Set F),
      (∀ (L : FramedLink I M), IsLinkValue R A T o p L (Φ (SkeinModule.mk o R A L))) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M) (D : SurfaceDiagram (∅ : Set F)),
        IsBandFamily I b → (L : Set M) = bandSet b →
        IsRegularOver o p (fun i s => b i (s, 0)) Set.univ →
        IsShadowDiagram o p (fun i s => b i (s, 0)) D →
        ∃ k : ℤ, Φ (SkeinModule.mk o R A L) =
          (((-(A ^ 3)) ^ k : Rˣ) : R) • LoopSkein.mk T R A D := by
  classical
  choose f hf using fun L : FramedLink I M =>
    exists_isLinkValue (R := R) (A := A) (T := T) hp hT L
  have hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L' := fun L L' h =>
    IsLinkValue.eq_of_isotopic hp hT h (hf L) (hf L')
  have hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li := fun Lp L0 Li h =>
    IsLinkValue.eq_of_isSkeinTriple hp hT h (hf Lp) (hf L0) (hf Li)
  have htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L) := by
    intro L L' h
    rw [IsLinkValue.eq_of_isTrivialUnion hp hT h (hf L) (hf L'), neg_smul]
  refine ⟨SkeinModule.lift o R A f hiso hskein htriv, fun L => ?_, fun n b L D hb hL hreg hD => ?_⟩
  · rw [SkeinModule.lift_mk]
    exact hf L
  rw [SkeinModule.lift_mk]
  obtain ⟨g, hreach, hg, hcore⟩ := exists_reaches_of_isBandFamily hp hb hreg hL
  obtain ⟨x, D', h, hD', hh, rfl⟩ := hg.exists_isValue (R := R) (A := A) (T := T) hp
  have hfun : (fun i s => g i (s, 0)) = fun i s => b i (s, 0) :=
    funext fun i => funext fun s => hcore i s
  have hv : IsValue R A T o p g ((((-(A ^ 3)) ^ (h / 2) : Rˣ) : R) • LoopSkein.mk T R A D) :=
    ⟨D, h, hfun ▸ hD, hh, rfl⟩
  exact ⟨h / 2, IsLinkValue.unique hp hT (hf L) (hreach.isLinkValue hp hT hg hv)⟩

end Skein.Fibred
