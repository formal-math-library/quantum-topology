/-
The basis of the skein module of a three-manifold fibred over a surface with a section.
-/
import Canon.Lemmas.Skein.Fibred.DiagramMap
import Canon.Lemmas.Skein.Fibred.Multicurve
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve

/-!
# The basis theorem for a fibred map with a section

Let `p : M → F` be a fibred smooth map from an oriented three-manifold to a surface, with a
smooth section `s`, both preserving interior points.  Framings of the copies `s '' C` of the
smooth multicurves `C` of the surface, one for each isotopy class, form a basis of the Kauffman
bracket skein module of `M`.  This is the common core of Przytycki's theorem for `I`-bundles and
of the multicurve basis of the skein algebra of a surface, whose thickening `F × ℝ` is fibred by
the first projection.

## Main results

* `Skein.Fibred.exists_basis_mk_of_isSectioned`: the basis theorem.
-/

open scoped Manifold ContDiff

namespace Skein.Fibred

open Surface SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The basis theorem for a fibred map with a section.**  Let the oriented three-manifold `M`
be fibred over the surface `F` by a smooth map `p` with a smooth section `s`, both preserving
interior points, and for every isotopy class `c` of smooth multicurves of `F` let `L c` be a
framed link which is a framing of the copy `s '' C` of some multicurve `C` of the class.  Then
the classes of the framed links `L c` form a basis of the Kauffman bracket skein module of `M`:
they span it by the skein relation at the crossings of the shadows and the removal of the
components whose shadows bound discs, and they are independent since the diagram map sends them
to unit multiples of the basis of the module of diagrams without crossings. -/
theorem exists_basis_mk_of_isSectioned [T2Space M] (hE : Module.finrank ℝ E = 3) {p : M → F}
    {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s) (o : Manifold.Orientation I M)
    (hfib : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {L : SmoothMulticurveClass F → FramedLink I M}
    (hL : ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule o R A),
      ∀ c, b c = SkeinModule.mk o R A (L c) := by
  classical
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  obtain ⟨Φ, -, hΦ⟩ := exists_linearMap_shadow hp R A (T := IsTrivialLoop)
    fun C hC => Or.inl hC
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_smoothMulticurveClass (F := F) R A
  have hval : ∀ c, ∃ k : ℤ, Φ (SkeinModule.mk o R A (L c)) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • b₀ c := fun c => by
    obtain ⟨C, ⟨hC, hCc⟩, hfr⟩ := hL c
    obtain ⟨D, k, hDC, hD0, hk⟩ := exists_surfaceDiagram_of_isSectioned hps o hfib hΦ hfr
    subst hDC
    refine ⟨k, ?_⟩
    rw [hk, ← hCc, hb₀ D hC hD0]
  choose k hk using hval
  have hli : LinearIndependent R fun c => SkeinModule.mk o R A (L c) := by
    have h1 : LinearIndependent R (fun c => (-(A ^ 3)) ^ k c • b₀ c) :=
      b₀.linearIndependent.units_smul fun c => (-(A ^ 3)) ^ k c
    refine LinearIndependent.of_comp Φ ?_
    convert h1 using 1
    funext c
    rw [Function.comp_apply, hk c]
    rfl
  have hsp := span_range_mk_eq_top hE hps o hfib R A hL
  exact ⟨Module.Basis.mk hli hsp.ge, fun c => by rw [Module.Basis.mk_apply]⟩

end Skein.Fibred
