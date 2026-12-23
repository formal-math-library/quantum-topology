/-
The Torelli group is the kernel of the action on the first homology of the punctured surface.
-/
import Canon.Surface.Torelli
import Canon.Lemmas.SingularHomology.Basic

/-!
# The Torelli group as a kernel

Let `S` be an oriented smooth surface with a set `P` of marked points.  An isotopy through
diffeomorphisms that map `P` onto itself restricts to a homotopy of self-maps of `S ∖ P`, so
`Surface.homologyAction` has the same value on all diffeomorphisms of a mapping class.  It is
therefore a homomorphism from `Surface.Mod o P` to the automorphism group of `H₁(S ∖ P; ℤ)`, and
`Surface.torelli o P` is its kernel.

## Main results

* `Surface.mk_mem_torelli_iff_homologyAction`: a mapping class is in the Torelli group if and only
  if each of its diffeomorphisms acts trivially on homology.
* `Surface.exists_ker_eq_torelli`: the Torelli group is the kernel of the action of the mapping
  class group on homology.
-/

universe u

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- Two diffeomorphisms in the same mapping class induce the same map on the first homology of
the punctured surface. -/
theorem homologyAction_congr {f g : diffeoGroup o P}
    (h : (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g) :
    homologyAction o P f = homologyAction o P g := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hc : Continuous fun p : ℝ × S => F p.1 p.2 := hs.continuous
  let K : unitInterval × ↥Pᶜ → ↥Pᶜ := fun p =>
    ⟨F p.1 p.2, Homeomorph.mapsTo_compl_of_mem_preserving (hF p.1).2 p.2.2⟩
  have hK : Continuous K :=
    (hc.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  refine singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨⟨⟨K, hK⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact Subtype.ext (congrArg (fun k : S ≃ₜ S => k x) h0)
  · exact Subtype.ext (congrArg (fun k : S ≃ₜ S => k x) h1)

/-- The mapping class of the diffeomorphism `f` is in the Torelli group if and only if `f` itself
acts as the identity on the first homology of the punctured surface. -/
theorem mk_mem_torelli_iff_homologyAction (f : diffeoGroup o P) :
    (QuotientGroup.mk f : Mod o P) ∈ torelli o P ↔ homologyAction o P f = 𝟙 _ :=
  ⟨fun ⟨_, hg, h⟩ => (homologyAction_congr o P hg).symm.trans h, fun h => ⟨f, rfl, h⟩⟩

/-- The Torelli group is the kernel of the action of the mapping class group on the first homology
of the punctured surface: there is a homomorphism from `Surface.Mod o P` to the automorphism group
of `H₁(S ∖ P; ℤ)` that sends the class of each diffeomorphism to the map it induces, and its
kernel is `Surface.torelli o P`. -/
theorem exists_ker_eq_torelli :
    ∃ ρ : Mod o P →* Aut (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥Pᶜ)),
      (∀ f : diffeoGroup o P, (ρ (QuotientGroup.mk f)).hom = homologyAction o P f) ∧
        ρ.ker = torelli o P := by
  have hinv (f : diffeoGroup o P) : homologyAction o P f ≫ homologyAction o P f⁻¹ = 𝟙 _ := by
    rw [← homologyAction_mul, inv_mul_cancel, homologyAction_one]
  let φ : diffeoGroup o P →* Aut (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥Pᶜ)) :=
    MonoidHom.mk' (fun f => ⟨homologyAction o P f, homologyAction o P f⁻¹, hinv f, by
      simpa only [inv_inv] using hinv f⁻¹⟩) fun f g => Iso.ext (homologyAction_mul o P f g)
  have hφ : smoothIsotopicToOne o P ≤ φ.ker := fun f hf => Iso.ext <|
    (homologyAction_congr o P (g := 1) ((QuotientGroup.eq_one_iff f).2 hf)).trans
      (homologyAction_one o P)
  refine ⟨QuotientGroup.lift _ φ hφ, fun f => rfl, Subgroup.ext fun x => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mk_mem_torelli_iff_homologyAction, MonoidHom.mem_ker]
  exact ⟨congrArg Iso.hom, fun h => Iso.ext h⟩

end Surface
