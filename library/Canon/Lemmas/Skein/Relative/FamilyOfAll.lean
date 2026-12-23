/-
The skein module of the family of all relative framed links.
-/
import Canon.Lemmas.Skein.Relative.FamilyClasses

/-!
# The family of all relative framed links

## Main results

* `Skein.FamilySkeinModule.exists_linearEquiv_all`: its skein module is the relative Kauffman
  bracket skein module.
-/

open scoped Manifold ContDiff

namespace Skein.FamilySkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **The family of all relative framed links** has the relative Kauffman bracket skein module as
its module, with the same class for every link. -/
theorem exists_linearEquiv_all (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : FamilySkeinModule o N ξ R A {L | IsRelLink I N ξ L} ≃ₗ[R] RelSkeinModule o N ξ R A,
      ∀ L, IsRelLink I N ξ L →
        e (mk o N ξ R A {L | IsRelLink I N ξ L} L) = RelSkeinModule.mk o N ξ R A L := by
  let u {L : Set W} (h : IsRelLink I N ξ L) : Link I N ξ {L | IsRelLink I N ξ L} := .ofMem h h
  let f := lift (o := o) (N := N) (ξ := ξ) (R := R) (A := A) (𝓛 := {L | IsRelLink I N ξ L})
    (RelSkeinModule.mk o N ξ R A)
    (fun _ _ h => RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h)
    (fun _ _ _ h => RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ h)
    fun _ _ h => RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ h
  let g := RelSkeinModule.lift (o := o) (N := N) (ξ := ξ) (R := R) (A := A)
    (mk o N ξ R A {L | IsRelLink I N ξ L})
    (fun _ _ h => mk_eq_mk_of_relBandIsotopic _ _ _ _ _ _ h)
    (fun _ _ _ h => mk_eq_of_isRelSkeinTriple _ _ _ _ _ _
      (Lp := u h.isRelLink_pos) (L0 := u h.1) (Li := u h.2.1) h)
    fun _ _ h => mk_eq_of_isRelTrivialUnion _ _ _ _ _ _ (L := u h.1) (L' := u h.2.1) h
  have hf {L : Set W} (h : IsRelLink I N ξ L) :
      f (mk o N ξ R A _ L) = RelSkeinModule.mk o N ξ R A L := lift_mk _ _ _ _ (u h)
  have hg {L : Set W} (h : IsRelLink I N ξ L) :
      g (RelSkeinModule.mk o N ξ R A L) = mk o N ξ R A _ L := RelSkeinModule.lift_mk _ _ _ _ h
  exact ⟨.ofLinearMap f g
    (RelSkeinModule.hom_ext fun L h => (congrArg f (hg h)).trans (hf h))
    (hom_ext fun L _ h => (congrArg g (hf h)).trans (hg h)), fun L h => hf h⟩

end Skein.FamilySkeinModule
