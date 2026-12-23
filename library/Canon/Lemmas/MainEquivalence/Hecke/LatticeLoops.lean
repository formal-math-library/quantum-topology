import Canon.Lemmas.MainEquivalence.DirectImages.SupportCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers

/-!
# Lattices that come from loops

The lattices of a Schubert variety come from loops, locally for the Zariski topology on reduced
algebras.

## Main definition

* `SatakeTheory.MainEquivalence.HasLoops`: sets of lattices that come from loops locally.

## Main results

* `SatakeTheory.MainEquivalence.HasLoops.exists_loop`: over fields they come from loops.
* `SatakeTheory.MainEquivalence.hasLoops_schubertVariety`: the lattices of a Schubert variety.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory ClassicalLanglands
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

section Away

variable {k : Type u} [Field k] {B K : CommAlgCat.{u} k} {f : B}

/-- Maps to algebras where `f` is a unit extend to the localisation. -/
theorem exists_toAway_comp_eq (b : B ⟶ K) (h : IsUnit (b.hom f)) :
    ∃ t : awayAlgebra f ⟶ K, toAway f ≫ t = b :=
  ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := .powers f) (f := b.hom) (by
    rintro ⟨_, n, rfl⟩
    exact (map_pow b.hom f n).symm ▸ h.pow n)),
    CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.lift_eq _ x)⟩

/-- Maps of schemes at points of the localisation. -/
theorem testHom_comp_toAway {t : awayAlgebra f ⟶ K} {b : B ⟶ K} (h : toAway f ≫ t = b)
    {T : Over (Spec (CommRingCat.of k))} (a : testScheme B ⟶ T) :
    testHom t ≫ testHom (toAway f) ≫ a = testHom b ≫ a := by
  have h₁ : testHom (toAway f ≫ t) = testHom t ≫ testHom (toAway f) :=
    (algSpec (CommRingCat.of k)).map_comp _ _
  rw [← h, h₁, Category.assoc]

end Away

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {S : Set (ρ.latticeAmbient N k).left}

/-- The lattices of a set **come from loops** of level `N`, locally on reduced algebras. -/
def HasLoops (S : Set (ρ.latticeAmbient N k).left) : Prop :=
  ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (a : testScheme B ⟶ ρ.latticeAmbient N k),
    Set.range a.left ⊆ S → ∀ p : PrimeSpectrum B, ∃ f ∉ p.asIdeal,
      ∃ (g : LoopGroup k H (awayAlgebra f)) (hg : HasLevel ρ N g),
        loopPointOver hg = testHom (toAway f) ≫ a

/-- Points over fields come from loops. -/
theorem HasLoops.exists_loop (h : HasLoops S) {K : Type u} [Field K] [Algebra k K]
    (a : testScheme (.of k K) ⟶ ρ.latticeAmbient N k) (ha : Set.range a.left ⊆ S) :
    ∃ (g : LoopGroup k H (CommAlgCat.of k K)) (hg : HasLevel ρ N g), loopPointOver hg = a := by
  obtain ⟨f, hf, g, hg, e⟩ := h (B := .of k K) a ha ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨t, ht⟩ := exists_toAway_comp_eq (𝟙 (CommAlgCat.of k K)) (f := f)
    (isUnit_iff_ne_zero (G₀ := K).2 hf)
  refine ⟨_, hg.push t, (map_loopPointOver hg t).symm.trans ((congrArg (_ ≫ ·) e).trans
    ((testHom_comp_toAway ht a).trans ?_))⟩
  exact (congrArg (· ≫ a) ((algSpec (.of k)).map_id _)).trans (Category.id_comp a)

theorem HasLoops.mono (h : HasLoops S) {S' : Set (ρ.latticeAmbient N k).left} (hS : S' ⊆ S) :
    HasLoops S' :=
  fun a ha => h a (ha.trans hS)

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  (T : HopfAlgebra.BorelTorus k H Λ)

include hG T

/-- The closure of the lattices of loops. -/
theorem hasLoops_closure_levelPoints : HasLoops (closure (ρ.levelPoints N Set.univ)) :=
  fun a ha p => exists_loop_of_lattice hG T le_rfl a
    (ha.trans (closure_mono (Set.image_mono fun _ h => h.1))) p

theorem hasLoops_schubertVariety (l : Λ →+ ℤ) : HasLoops (ρ.schubertVariety T N l) :=
  HasLoops.mono (hasLoops_closure_levelPoints hG T)
    (closure_mono (Set.image_mono fun _ h => ⟨h.1, trivial⟩))

end SatakeTheory.MainEquivalence

end
