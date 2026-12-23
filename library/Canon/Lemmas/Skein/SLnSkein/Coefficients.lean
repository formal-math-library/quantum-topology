import Canon.Skein.SLn.Stated
import Canon.Lemmas.SLnSkein.InteriorStates

/-!
# Change of coefficients in the `SLₙ` skein algebras

The relators between webs are natural in the ring of coefficients, and a relator between webs
involves either only closed webs or none, because a move in a ball does not touch the end points.
So a homomorphism on the skein algebra of closed webs over one ring induces one over any other
ring to which the first maps, and closed webs map to the stated skein algebra.

## Main results

* `Skein.FramedWeb.interiorRelators_map`: the interior relators over an image of the parameter.
* `Skein.SLnSkeinAlgebra.exists_algHom_of_ringHom`: an algebra map induced along a change of
  coefficients.
* `Skein.SLnSkeinAlgebra.exists_algHom_stated`: closed webs as stated webs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} {o : Manifold.Orientation I S} {R R' : Type*} [CommRing R] [CommRing R']

namespace FramedWeb

/-- The webs of one interior relator are all closed or all not closed. -/
theorem interiorRelators_support {p : Rˣ} {y : FramedWeb I S n →₀ R}
    (hy : y ∈ interiorRelators n o p) :
    (∀ W ∈ y.support, W.IsClosed) ∨ ∀ W ∈ y.support, ¬ W.IsClosed := by
  classical
  obtain ⟨W₀, h⟩ := interiorRelators_states_eq hy
  by_cases hc : W₀.IsClosed
  · exact .inl fun W hW k => by rw [h W hW]; exact hc k
  · exact .inr fun W hW hW' => hc fun k => by rw [← h W hW]; exact hW' k

/-- The interior relators at the image of the parameter are the images of the relators. -/
theorem interiorRelators_map (f : R →+* R') (p : Rˣ) :
    interiorRelators (I := I) (S := S) n o (Units.map (f : R →* R') p) =
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom '' interiorRelators n o p := by
  ext x
  have hs : ∀ (V : FramedWeb I S n) (r : R),
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (Finsupp.single V r) =
        Finsupp.single V (f r) := fun V r => Finsupp.mapRange_single (f := f) (hf := map_zero f)
  have hu : ∀ u : Rˣ, ((Units.map (f : R →* R') u : R'ˣ) : R') = f u := fun _ => rfl
  simp only [interiorRelators, Set.mem_image, Set.mem_union]
  constructor
  · rintro (((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩)
    · exact ⟨_, .inl (.inl (.inl ⟨W, hW, rfl⟩)), by simp only [map_sub, hs, ← hu, map_pow, map_inv]⟩
    · exact ⟨_, .inl (.inl (.inr ⟨W, hW, rfl⟩)), by simp only [map_sub, hs, ← hu, map_pow, map_one, map_mul, map_neg]⟩
    · exact ⟨_, .inl (.inr ⟨W, hW, rfl⟩), by simp only [map_sub, map_sum, hs, ← hu, map_pow, map_zpow, map_one, map_mul, map_neg]⟩
    · exact ⟨_, .inr ⟨W₀, W, hW, rfl⟩, by simp only [map_sub, map_sum, hs, ← hu, map_pow, map_zpow, map_one, map_mul, map_neg]⟩
  · rintro ⟨y, ((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩, rfl⟩
    · exact .inl (.inl (.inl ⟨W, hW, by simp only [map_sub, hs, ← hu, map_pow, map_inv]⟩))
    · exact .inl (.inl (.inr ⟨W, hW, by simp only [map_sub, hs, ← hu, map_pow, map_one, map_mul, map_neg]⟩))
    · exact .inl (.inr ⟨W, hW, by simp only [map_sub, map_sum, hs, ← hu, map_pow, map_zpow, map_one, map_mul, map_neg]⟩)
    · exact .inr ⟨W₀, W, hW, by simp only [map_sub, map_sum, hs, ← hu, map_pow, map_zpow, map_one, map_mul, map_neg]⟩

end FramedWeb

namespace SLnSkeinAlgebra

/-- A homomorphism on the skein algebra of closed webs followed by a ring homomorphism over `f`
gives one on the skein algebra with the coefficients changed along `f`. -/
theorem exists_algHom_of_ringHom (f : R →+* R') (p : Rˣ) {A A' : Type*} [Ring A] [Ring A']
    [Algebra R A] [Algebra R' A'] (T : SLnSkeinAlgebra n o R p →ₐ[R] A) (s : A →+* A')
    (hs : ∀ r, s (algebraMap R A r) = algebraMap R' A' (f r)) :
    ∃ T' : SLnSkeinAlgebra n o R' (Units.map (f : R →* R') p) →ₐ[R'] A',
      ∀ W, T' (mk o R' _ W) = s (T (mk o R p W)) := by
  classical
  let g : FreeAlgebra R' {W : FramedWeb I S n // W.IsClosed} →ₐ[R'] A' :=
    FreeAlgebra.lift R' fun W => s (T (mk o R p W))
  have hg : ∀ W, g (FreeAlgebra.ι R' W) = s (T (mk o R p W)) := fun W => by simp [g]
  have key : ∀ x y, slnSkeinRel n o R p x y →
      RingQuot.mkAlgHom R (slnSkeinRel n o R p) x = RingQuot.mkAlgHom R _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R h
  refine ⟨RingQuot.liftAlgHom R' ⟨g, fun {x y} h => ?_⟩, fun W => ?_⟩
  · rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩
    · rw [hg, hg]
      exact congrArg s (congrArg T (key _ _ (.inl ⟨W, W', hi, rfl, rfl⟩)))
    · rw [FramedWeb.interiorRelators_map] at hc
      obtain ⟨y, hy, hyc⟩ := hc
      rcases FramedWeb.interiorRelators_support hy with hcl | hop
      · obtain ⟨c', hc'⟩ : ∃ c' : {W : FramedWeb I S n // W.IsClosed} →₀ R,
            c'.mapDomain Subtype.val = y := by
          refine ⟨y.comapDomain Subtype.val Subtype.val_injective.injOn,
            Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun W hW => ?_⟩
          exact ⟨⟨W, hcl W hW⟩, rfl⟩
        have h0 : RingQuot.mkAlgHom R (slnSkeinRel n o R p)
            (Finsupp.linearCombination R (FreeAlgebra.ι R) c') = 0 :=
          (key _ _ (.inr (.inl ⟨c', hc' ▸ hy, rfl, rfl⟩))).trans (map_zero _)
        have hcc : c = c'.mapRange f (map_zero f) :=
          Finsupp.mapDomain_injective Subtype.val_injective
            ((hyc.symm.trans (by rw [← hc']; rfl)).trans
              (Finsupp.mapDomain_mapRange _ _ _ (map_zero f) (map_add f)).symm)
        have h2 : g (Finsupp.linearCombination R' (FreeAlgebra.ι R') c) =
            s (T (RingQuot.mkAlgHom R (slnSkeinRel n o R p)
              (Finsupp.linearCombination R (FreeAlgebra.ι R) c'))) := by
          rw [hcc, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
            Finsupp.sum_mapRange_index]
          · simp only [Finsupp.sum, map_sum, map_smul, hg]
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def (c' W), map_mul, hs]
            rfl
          · simp
        rw [h2, h0, map_zero, map_zero, map_zero]
      · have hc0 : c = 0 := by
          ext W
          rw [← Finsupp.mapDomain_apply Subtype.val_injective c W, ← hyc]
          by_contra h
          exact hop W.1 (Finsupp.mem_support_iff.2 fun h' => h (by simp [h'])) W.2
        simp [hc0]
    · rw [hg, map_one]
      exact (congrArg s (congrArg T ((key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans
        (map_one _)))).trans (by simp)
    · rw [map_mul, hg, hg, hg]
      refine ((map_mul s _ _).symm.trans ?_)
      refine congrArg s ((map_mul T _ _).symm.trans (congrArg T ?_))
      exact (map_mul _ _ _).symm.trans (key _ _ (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩))))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply R' g _ _).trans (hg W)

/-- Closed webs at `p = v²` map to the stated skein algebra at `v`, a web to its class. -/
theorem exists_algHom_stated (v : Rˣ) :
    ∃ ι : SLnSkeinAlgebra n o R (v ^ 2) →ₐ[R] StatedSLnSkein n o R v,
      ∀ W, ι (mk o R _ W) = StatedSLnSkein.mk o R v W.1 := by
  let g : FreeAlgebra R {W : FramedWeb I S n // W.IsClosed} →ₐ[R] StatedSLnSkein n o R v :=
    FreeAlgebra.lift R fun W => StatedSLnSkein.mk o R v W.1
  have hg : ∀ W, g (FreeAlgebra.ι R W) = StatedSLnSkein.mk o R v W.1 := fun W => by simp [g]
  have key : ∀ x y, statedSLnSkeinRel n o R v x y →
      RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v) x = RingQuot.mkAlgHom R _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R h
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩, fun W => ?_⟩
  · rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩
    · rw [hg, hg]; exact key _ _ (.inl ⟨W.1, W'.1, hi, rfl, rfl⟩)
    · rw [map_zero]
      refine Eq.trans ?_ ((key _ _ (.inr (.inl ⟨_, .inl hc, rfl, rfl⟩))).trans (map_zero _))
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, map_sum, map_smul, hg]
      rfl
    · rw [hg, map_one]; exact (key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    · rw [map_mul, hg, hg, hg]
      exact (map_mul _ _ _).symm.trans
        (key _ _ (.inr (.inr (.inr ⟨W₁.1, W₂.1, W.1, hW, rfl, rfl⟩))))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)

end SLnSkeinAlgebra

end Skein
