import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderConwayIdentity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingOneLine
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorresRelation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryKnot

/-!
# The function of a link with an auxiliary knot

A link with one more component that links every component once has an Alexander–Conway function.
On the line of the new component it is fixed near `t = 1`, and at the value one of that variable
it is a multiple of the function of the link.

## Main results

* `Canon.Link.exists_isAlexanderConwayFunction`
* `Canon.Link.exists_auxiliaryLink`
-/

noncomputable section

open Complex

namespace Canon.Link

/-- A link with a component has an Alexander–Conway function. -/
theorem exists_isAlexanderConwayFunction (L : Link) (hL : L.numComponents ≠ 0) :
    ∃ f, L.IsAlexanderConwayFunction f := by
  obtain ⟨L₁, hiso, hg⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨F, rfl, -⟩ := (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨f, hf, -⟩ := exists_isAlexanderConwayFunction_renormalizedValue F hL
  exact ⟨f, hf⟩

/-- One more component linking each of `n + 1` components once gives a link whose function has
the line and the relation of Torres that fix the sign. -/
theorem exists_auxiliaryLink {L U : Link} {n : ℕ} (hn : L.numComponents = n + 1)
    (u : Fin U.numComponents)
    (hlk : ∀ i, ∃ hd : AreDisjointLoops (U.curve u) (L.curve i), Canon.linkingNumber hd = 1)
    {f₀ : (Fin L.numComponents → ℂ) → ℂ} (hf₀ : L.IsAlexanderConwayFunction f₀) :
    ∃ (L' : Link) (hn' : L'.numComponents = n + 2) (f : (Fin L'.numComponents → ℂ) → ℂ)
      (gf : ℂ → ℂ),
      (∀ i : Fin (n + 1), L'.curve (i.castSucc.cast hn'.symm) = L.curve (i.cast hn.symm)) ∧
      L'.curve ((Fin.last (n + 1)).cast hn'.symm) = U.curve u ∧
      L'.sphereImage = L.sphereImage ∪ toSphereThree '' Set.range (U.curve u) ∧
      L'.IsAlexanderConwayFunction f ∧ Continuous gf ∧ gf 0 = 1 ∧
      (∀ t, f ((Pi.single (Fin.last (n + 1)) t : Fin (n + 2) → ℂ) ∘ Fin.cast hn') =
        (exp t - exp (-t)) ^ n * gf t) ∧
      ∀ w : Fin (n + 1) → ℂ, (∀ i, exp (2 * w i) ≠ 1) →
        f ((Fin.snoc w 0 : Fin (n + 2) → ℂ) ∘ Fin.cast hn') =
          (exp (∑ i, w i) - exp (-∑ i, w i)) * f₀ (w ∘ Fin.cast hn) := by
  obtain ⟨L', h', hL, hU⟩ := L.exists_snoc_component U u
    fun i s t e => (hlk i).choose.apply_ne t s e.symm
  have hn' : L'.numComponents = n + 2 := by omega
  have hcurve : ∀ i : Fin (n + 1),
      L'.curve (i.castSucc.cast hn'.symm) = L.curve (i.cast hn.symm) := fun i => hL (i.cast hn.symm)
  have hlast : L'.curve ((Fin.last (n + 1)).cast hn'.symm) = U.curve u :=
    (congrArg L'.curve (Fin.ext (by simp [hn]))).trans hU
  have hlink : ∀ (i : Fin (n + 1))
      (hd : AreDisjointLoops (L'.curve (i.castSucc.cast hn'.symm))
        (L'.curve ((Fin.last (n + 1)).cast hn'.symm))), Canon.linkingNumber hd = 1 := fun i hd => by
    obtain ⟨hd', h1⟩ := hlk (i.cast hn.symm)
    rw [← linkingNumber_comm] at h1
    refine Eq.trans ?_ h1
    unfold Canon.linkingNumber
    rw [hcurve, hlast]
  have hcases : ∀ j : Fin L'.numComponents, j ≠ (Fin.last (n + 1)).cast hn'.symm →
      ∃ i : Fin (n + 1), j = i.castSucc.cast hn'.symm := fun j hj => by
    obtain ⟨i, hi⟩ | hl := Fin.eq_castSucc_or_eq_last (j.cast hn')
    · exact ⟨i, Fin.cast_injective hn' (by simpa using hi)⟩
    · exact absurd (Fin.cast_injective hn' (by simpa using hl)) hj
  obtain ⟨f, hf⟩ := L'.exists_isAlexanderConwayFunction (by omega)
  obtain ⟨gf, hgc, hg0, hline⟩ := hf.exists_restrict_of_linking_one (by omega)
    ((Fin.last (n + 1)).cast hn'.symm) (fun i hi => L'.areDisjointLoops hi) fun i hi => by
      obtain ⟨i, rfl⟩ := hcases i hi
      exact hlink i _
  refine ⟨L', hn', f, gf, hcurve, hlast, ?_, hf, hgc, hg0, fun t => ?_, fun w hw => ?_⟩
  · rw [sphereImage, sphereImage, ← Set.image_union]
    refine congrArg _ (Set.ext fun x => ?_)
    simp only [image, Set.mem_union, Set.mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
    · by_cases hl : j = (Fin.last (n + 1)).cast hn'.symm
      · exact Or.inr (hlast ▸ hl ▸ hj)
      · obtain ⟨i, rfl⟩ := hcases j hl
        exact Or.inl ⟨_, hcurve i ▸ hj⟩
    · rintro (⟨i, hi⟩ | hi)
      · exact ⟨(i.cast hn).castSucc.cast hn'.symm, by rw [hcurve]; simpa using hi⟩
      · exact ⟨_, hlast.symm ▸ hi⟩
  · rw [show (Pi.single (Fin.last (n + 1)) t : Fin (n + 2) → ℂ) ∘ Fin.cast hn' =
        Pi.single ((Fin.last (n + 1)).cast hn'.symm) t from funext fun j => by
      simp [Pi.single_apply, Fin.ext_iff], hline t, show L'.numComponents - 2 = n by omega]
  · have h := IsAlexanderConwayFunction.apply_snoc_zero hn hn' hcurve hf₀ hf (fun _ => 1)
      (fun i hi => hlink i _) (w ∘ Fin.cast hn) fun i e => hw (i.cast hn) (by
        rw [two_mul, exp_add]
        nth_rewrite 2 [show w (i.cast hn) = (w ∘ Fin.cast hn) i from rfl]
        rw [e, ← exp_add]
        simp)
    simpa [Function.comp_def] using h

end Canon.Link

end
