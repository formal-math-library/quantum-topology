/-
Twisted products of a surface with the circle are determined by the genus.
-/
import Canon.Lemmas.Supplements.InstantonKnot.ClassFunctions
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CircleCovers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SimilarCurves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.GroupMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent

/-!
# Twisted products of one genus are similar

The bundle of a twisted product gives a function on the classes of maps of the surface to the
circle: the degree along the curve of the bundle.  It has odd values, so a diffeomorphism of the
surfaces carries the function of one twisted product to that of another one, modulo two.  Its
product with the circle carries the curve to one on which all double covers have the same values,
and so to the class of the second curve.

## Main results

* `Supplements.exists_toFun_circleLoop_eq`: the double covers of the product of a closed surface
  and the circle.
* `Supplements.exists_oddFunction`: the function on the classes.
* `Supplements.isSimilar_of_isTwistedProduct`: twisted products of one genus are similar.
-/

open scoped Manifold ContDiff
open Set Topology Function Bruschlinsky FundamentalGroup StatementNotions.NullType
open InstantonFloer.Admissible FurtherProofs.InstantonKnot
open Manifold (lineOrientation)
open FurtherTheory (nonempty_homeomorph_standard)
open FurtherProofs.PropertyP (HasDegree hasDegree_circle exists_form_expo_eq)

noncomputable section

namespace Supplements

/-- A map of the group of a closed surface to the signs is the parity of a map to the integers. -/
private theorem exists_zpowersHom_comp_eq {n : ℕ}
    (ξ : PresentedGroup {Surface.surfaceRelator n} →* ℤˣ) :
    ∃ φ : PresentedGroup {Surface.surfaceRelator n} →* Multiplicative ℤ,
      (zpowersHom ℤˣ (-1)).comp φ = ξ := by
  choose e he using exists_neg_one_zpow_eq
  obtain ⟨v, hv⟩ := exists_form_expo_eq (FreeGroup.lift fun p => .ofAdd (e (ξ (.of p))))
  refine ⟨PresentedGroup.toGroup (f := fun p => .ofAdd (e (ξ (.of p)))) ?_,
    PresentedGroup.ext fun p => ?_⟩
  · rintro _ rfl
    refine Multiplicative.toAdd.injective ((hv _).trans ?_)
    rw [StableMappingClass.expo_surfaceRelator, map_zero, toAdd_one]
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact he _

/-- **Double covers of the product of a closed surface and the circle** are given by a map of the
surface to the circle and a number. -/
theorem exists_toFun_circleLoop_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {n : ℕ} (hS : Surface.IsOfType S n 0 0) (ρ : PathTransport (S × Circle) ℤˣ) :
    ∃ (d : C(S, Circle)) (k : ℤ), ∀ γ : C(Circle, S × Circle), ρ.toFun (circleLoop γ) =
      (-1) ^ (Circle.degree (d.comp (ContinuousMap.fst.comp γ)) +
        k * Circle.degree (ContinuousMap.snd.comp γ)) := by
  have := hS.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨k, hk⟩ := exists_toFun_circleLoop_prod_eq ρ
  obtain ⟨e⟩ := nonempty_homeomorph_standard hS
  obtain ⟨E'⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv n (e x)
  let E := (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans E'
  obtain ⟨φ, hφ⟩ := exists_zpowersHom_comp_eq
    (((ρ.comap (sliceLeft 1)).holonomyHom x).comp E.symm.toMonoidHom)
  obtain ⟨d, -, hd⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 2)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S) (φ.comp E.toMonoidHom)
  refine ⟨d, k, fun γ => (hk γ).trans ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x (ContinuousMap.fst.comp γ)
  have h1 : φ (E g) = .ofAdd (Circle.degree (d.comp (ContinuousMap.fst.comp γ))) :=
    (hd _).symm.trans ((Circle.representsLoop_iff _ _).1 (hg.map d))
  have h2 := DFunLike.congr_fun hφ (E g)
  rw [MonoidHom.comp_apply, h1, zpowersHom_apply] at h2
  rw [zpow_add, toFun_eq_holonomyHom _ hg]
  exact congrArg (· * _) ((congrArg _ (E.symm_apply_apply _)).symm.trans h2.symm)

variable {A B : Marked} {g : ℕ}

/-- **The function of a twisted product.**  A twisted product is the product of a closed surface and
the circle.  The degree along its curve is a function with odd values on the classes of maps of the
surface to the circle, and it gives the values of the double covers. -/
theorem exists_oddFunction (hA : A.IsTwistedProduct g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
      (o : Manifold.Orientation (𝓡 2) S) (F : (S × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ A.Y)
      (a : H1 S →+ ℤ), Surface.IsOfType S g 0 0 ∧ (∀ p, A.surface (F p) = p.2) ∧
        (o.prod lineOrientation).Preserves A.orientation
          (fun p : S × ℝ => F (p.1, Circle.exp p.2)) ∧ (∃ c, Odd (a c)) ∧
        ∀ (ρ : PathTransport A.Y ℤˣ) (d : C(S, Circle)) (k : ℤ), (∀ γ : C(Circle, S × Circle),
          ρ.toFun (circleLoop ((F.toHomeomorph : C(S × Circle, A.Y)).comp γ)) =
            (-1) ^ (Circle.degree (d.comp (ContinuousMap.fst.comp γ)) +
              k * Circle.degree (ContinuousMap.snd.comp γ))) →
                HasSign ρ A.curve ((-1) ^ (a (cls d) + k)) := by
  obtain ⟨hS, act, hact, τ, hτ, hτa⟩ := hA
  obtain ⟨S, _, _, _, _, _, _, o, F, ⟨e⟩, hF, hFa, ho⟩ :=
    hact.exists_diffeomorph (isConnected_iff_connectedSpace.2 hS.isOfType.connectedSpace)
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hS.isTransverseCurve
  have hc : IsCircles A.curve c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  let b (k : Fin n) : C(Circle, S × Circle) :=
    (F.symm.toHomeomorph : C(A.Y, S × Circle)).comp (c k)
  have hb (k z) : F (b k z) = c k z := F.apply_symm_apply _
  let a : H1 S →ₗ[ℤ] ℤ := ∑ k, degree (ContinuousMap.fst.comp (b k))
  have ha (d : C(S, Circle)) : a (cls d) =
      ∑ k, Circle.degree (d.comp (ContinuousMap.fst.comp (b k))) := by
    simp [a]
  have key : ∀ {E : A.Y → ℂ} {G : C(S × Circle, Circle)}, (∀ p, E (F p) = G p) → ∀ k,
      HasDegree E (fun t => c k (Circle.exp (2 * Real.pi * t))) (Circle.degree (G.comp (b k))) :=
      fun {E G} h k => by
    obtain ⟨θ, hθ, hθ1, hθE⟩ := hasDegree_circle G (b k)
    exact ⟨θ, hθ, hθ1, fun t => (congrArg E (hb k _).symm).trans ((h _).trans (hθE t))⟩
  let t : C(S, Circle) := ⟨fun s => ⟨τ (F (s, 1)), mem_sphere_zero_iff_norm.2 (hτ.norm_eq_one _)⟩,
    (hτ.contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, o, F, a.toAddMonoidHom, hS.isOfType.of_homeomorph e.symm, hF, ho,
    ⟨cls t, ?_⟩, fun ρ d k hρ => ⟨n, fun k => c k, h1, h2, h3, ?_⟩⟩
  · rw [LinearMap.toAddMonoidHom_coe, ha]
    refine (hc.odd_ncard_iff hτ.toIsCircleMap hτ.isTransverseCurve
      (key (G := t.comp .fst) fun p => ?_)).1 hτ.odd_ncard
    have h5 := hτa p.2 (F (p.1, 1))
    rwa [hFa, mul_one] at h5
  · obtain ⟨m, hm⟩ := (hc.odd_ncard_iff hS.toIsCircleMap hS.isTransverseCurve
      (key (G := .snd) hF)).1 hS.odd_ncard
    have h5 (l) : ρ.toFun (circleLoop (c l : C(Circle, A.Y))) = zpowersHom ℤˣ (-1)
        (.ofAdd (Circle.degree (d.comp (ContinuousMap.fst.comp (b l))) +
          k * Circle.degree (ContinuousMap.snd.comp (b l)))) :=
      (ρ.toFun_congr _ _ fun z => (hb l _).symm).trans (hρ (b l))
    rw [Finset.prod_congr rfl fun l _ => h5 l, ← map_prod, ← ofAdd_sum, Finset.sum_add_distrib,
      ← ha, ← Finset.mul_sum, hm, zpowersHom_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
      show a (cls d) + k * (2 * m + 1) = a (cls d) + k + (k * m + k * m) by ring, zpow_add,
      zpow_add _ (k * m), Int.units_mul_self, mul_one]

/-- **Twisted products of one genus are similar.** -/
theorem isSimilar_of_isTwistedProduct (hA : A.IsTwistedProduct g) (hB : B.IsTwistedProduct g) :
    A.IsSimilar B := by
  obtain ⟨S, _, _, _, _, _, o, F, a, hS, hF, ho, ha, hFa⟩ := exists_oddFunction hA
  obtain ⟨S', _, _, _, _, _, o', F', a', hS', hF', ho', ha', hFa'⟩ := exists_oddFunction hB
  obtain ⟨φ, hφ, hφa⟩ := exists_diffeomorph_even o o' hS hS' ha ha'
  let f : A.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ B.Y :=
    F.symm.trans ((φ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans F')
  have hf (p) : f (F p) = F' (φ p.1, p.2) := by
    show F' (Prod.map φ id (F.symm (F p))) = _
    rw [F.symm_apply_apply]
    rfl
  refine Marked.isSimilar_of_forall_hasSign (preserves_of_apply_eq ho ho' hφ hf) (fun y => ?_)
    fun ρ => ?_
  · rw [← F.apply_symm_apply y, hf, hF', hF]
  obtain ⟨d, k, hd⟩ := exists_toFun_circleLoop_eq hS' (ρ.comap (F'.toHomeomorph : C(_, B.Y)))
  have h1 := hFa' ρ d k fun γ => (ρ.toFun_congr _ _ fun _ => rfl).trans (hd γ)
  have h2 := hFa (ρ.comap (f.toHomeomorph : C(A.Y, B.Y))) (d.comp (φ.toHomeomorph : C(S, S'))) k
    fun γ => (ρ.toFun_congr _ _ fun t => hf _).trans
      (hd ⟨fun z => (φ (γ z).1, (γ z).2), by fun_prop⟩)
  refine ⟨_, by simpa using h2.image f.toHomeomorph.isEmbedding, ?_⟩
  obtain ⟨m, hm⟩ := hφa (cls d)
  rw [pullback_cls] at hm
  have h3 : a (cls (d.comp (φ.toHomeomorph : C(S, S')))) + k =
      a' (cls d) + k + (m - a' (cls d) + (m - a' (cls d))) := by linarith
  rwa [h3, zpow_add, zpow_add _ (m - _), Int.units_mul_self, mul_one]

end Supplements
