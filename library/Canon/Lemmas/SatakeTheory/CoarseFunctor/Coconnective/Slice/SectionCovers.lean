import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscSections
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting

/-!
# Bundles on the curve have sections over a disc, smooth locally

A section of a bundle on the curve over the disc at a rational point gives one of each base change.
Every bundle has such a section on a smooth covering of its base, and so has every bundle with a
square root of a line.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.DiscSection.map`: base changes of sections;
* `SatakeTheory.CoarseFunctor.DiscSection.exists_of_smooth`: sections exist smooth locally;
* `SatakeTheory.CoarseFunctor.DiscSection.exists_root_of_smooth`: on the gerbe of square roots.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X)

namespace DiscSection

variable {x} {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {P Q : BunPoint X G}

/-- The map of discs of an algebra map. -/
abbrev discMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) : discAt x R ⟶ discAt x S :=
  discAtHom (D := discAt x S) φ fun _ => Finset.mem_singleton.1

/-- The discs map to the curve compatibly. -/
theorem discMap_comp {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    {b : testScheme (functionsFunctor.obj (discAt x R)) ⟶ X ⊗ testScheme R}
    (hb : IsDiscToCurve (discAt x R) (𝟙 R) b)
    {b' : testScheme (functionsFunctor.obj (discAt x S)) ⟶ X ⊗ testScheme S}
    (hb' : IsDiscToCurve (discAt x S) (𝟙 S) b') :
    functionsTestHom X (discMap φ) ≫ b = b' ≫ X ◁ testHom φ := by
  have h₁ := hb.functionsTestHom_comp (discMap φ)
  have h₂ := hb'.comp_testHom φ
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  exact discToCurve_eq h₁ h₂

/-- A section of a bundle gives one of each base change. -/
def map (σ : DiscSection x P) (m : P ⟶ Q) : DiscSection x Q :=
  let b := (exists_isDiscToCurve (discAt x Q.algebra)).choose
  let hb := (exists_isDiscToCurve (discAt x Q.algebra)).choose_spec
  { hom := m.torsor.isPullback.lift (functionsTestHom X (discMap m.map) ≫ σ.hom) b
      ((Category.assoc _ _ _).trans (discMap_comp m.map σ.isDiscToCurve hb))
    isDiscToCurve := by
      rw [m.torsor.isPullback.lift_snd]
      exact hb }

/-- It maps to the section of the bundle. -/
theorem map_hom (σ : DiscSection x P) (m : P ⟶ Q) :
    (σ.map m).hom ≫ m.torsor.hom = functionsTestHom X (discMap m.map) ≫ σ.hom :=
  m.torsor.isPullback.lift_fst _ _ _

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

variable (x) in
/-- **Every bundle has a section over the disc on a smooth covering of its base.** -/
theorem exists_of_smooth (P : BunPoint X (hopfGroup k H)) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (m : P ⟶ Q), m.map.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap m.map.hom.toRingHom) ∧
      Nonempty (DiscSection x Q) := by
  obtain ⟨b, hb⟩ := exists_isDiscToCurve (discAt x P.algebra)
  let N := P.torsor.pullback b
  obtain ⟨W, ι, hι, hι', h⟩ := LanglandsTheory.exists_section_after_smooth_cover (discAt x P.algebra)
    rfl N
  obtain ⟨s, hs⟩ := h (discAt x W) (discMap ι) rfl (𝟙 W) (Category.comp_id ι)
  obtain ⟨b', hb'⟩ := exists_isDiscToCurve (discAt x W)
  let T : MapOver b N P.torsor := .ofPullback _ _
  let m : P ⟶ ⟨W, P.torsor.pullback (X ◁ testHom ι)⟩ := { map := ι, torsor := .ofPullback _ _ }
  have hw : (s ≫ T.hom) ≫ P.torsor.proj = b' ≫ X ◁ testHom ι := by
    rw [Category.assoc, T.isPullback.w, ← Category.assoc, hs]
    exact discMap_comp ι hb hb'
  refine ⟨_, m, hι, hι', ⟨⟨m.torsor.isPullback.lift (s ≫ T.hom) b' hw, ?_⟩⟩⟩
  rw [m.torsor.isPullback.lift_snd]
  exact hb'

variable (x) in
/-- So does every bundle with a square root of a line. -/
theorem exists_root_of_smooth (L : StackLine (bunStack X (hopfGroup k H)))
    (b : (squareRootGerbe L).obj) :
    ∃ (c : (squareRootGerbe L).obj) (m : b ⟶ c),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
        Nonempty (DiscSection x ((squareRootGerbeProj L).obj c)) := by
  obtain ⟨Q, m, hm, hm', ⟨σ⟩⟩ := exists_of_smooth x ((squareRootGerbeProj L).obj b)
  obtain ⟨c, n, e, hn⟩ := (squareRootGerbe L).exists_lift_iso b m.map
  obtain ⟨χ, -, -⟩ := (bunStack X (hopfGroup k H)).exists_factor m ((squareRootGerbeProj L).map n)
    e.hom hn
  refine ⟨c, n, ?_, fun p => ?_, ⟨σ.map χ⟩⟩
  · rw [hn]
    exact hm.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  · obtain ⟨q, rfl⟩ := hm' p
    refine ⟨q.comap e.inv.hom.toRingHom, ?_⟩
    rw [hn]
    have he : (e.hom ≫ e.inv).hom = AlgHom.id k _ := congrArg CommAlgCat.Hom.hom e.hom_inv_id
    ext r
    exact iff_of_eq (congrArg (· ∈ q.asIdeal) (AlgHom.congr_fun he (m.map.hom r)))

end DiscSection

end SatakeTheory.CoarseFunctor

end
