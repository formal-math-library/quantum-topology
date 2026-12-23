import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CircleDegree

/-!
# Disjoint essential curves on the torus have the same class up to sign

Two disjoint simple closed curves of the torus `Circle × Circle` that are not null-homotopic are
ambient isotopic, so their parametrisations are freely homotopic up to a reparametrisation of the
circle. Hence every map from the torus to the circle has, up to sign, the same degree along both
curves.

## Main results

* `Torus.degree_comp_eq_or_eq_neg_of_disjoint`: for disjoint embedded circles `γ`, `κ` of the
  torus that are not null-homotopic and every map `f` from the torus to the circle, the degree of
  `f ∘ κ` is the degree of `f ∘ γ` or its negative.
* `Torus.false_of_degree_eq_two_mul`: an embedded circle disjoint from an embedded circle `γ` on
  which `f` has non-zero degree cannot have twice the degree of `γ`.
-/

open Set

namespace Torus

/-- A loop on the torus along which some map to the circle has non-zero degree is not
null-homotopic. -/
theorem not_nullhomotopic_of_degree_comp_ne_zero (γ : C(Circle, Circle × Circle))
    (f : C(Circle × Circle, Circle)) (hne : Circle.degree (f.comp γ) ≠ 0) :
    ¬ γ.Nullhomotopic := fun hn =>
  hne (Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right f))

/-- Two disjoint embedded circles of the torus, neither of them null-homotopic, have up to sign
the same degree under every map from the torus to the circle. -/
theorem degree_comp_eq_or_eq_neg_of_disjoint (γ κ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ) (hκ : Function.Injective κ)
    (hdisj : Disjoint (range γ) (range κ)) (hγn : ¬ γ.Nullhomotopic)
    (hκn : ¬ κ.Nullhomotopic) (f : C(Circle × Circle, Circle)) :
    Circle.degree (f.comp γ) = Circle.degree (f.comp κ) ∨
      Circle.degree (f.comp γ) = -Circle.degree (f.comp κ) := by
  have hγe : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hκe : Topology.IsEmbedding κ := (κ.continuous.isClosedEmbedding hκ).isEmbedding
  -- neither curve bounds a disc, so the two curves are ambient isotopic
  have hγd : ¬ Surface.BoundsDisk (range γ) := fun hb => hγn <| loopClass_eq_zero_iff.1 <|
    (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hγe).1 hb
  have hκd : ¬ Surface.BoundsDisk (range κ) := fun hb => hκn <| loopClass_eq_zero_iff.1 <|
    (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hκe).1 hb
  obtain ⟨H, hH, hH0, hH1⟩ := Surface.ambientIsotopic_torus_of_disjoint ⟨γ, hγe, rfl⟩ hγd
    ⟨κ, hκe, rfl⟩ hκd hdisj
  -- the isotopy moves `γ` to a parametrisation `γ'` of the second curve
  let γ' : C(Circle, Circle × Circle) :=
    ⟨fun z => H 1 (γ z), (H 1).continuous.comp γ.continuous⟩
  have hγ'e : Topology.IsEmbedding γ' := (H 1).isEmbedding.comp hγe
  have hrange : range κ = range γ' := by
    rw [← hH1]
    ext p
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨γ z, ⟨z, rfl⟩, rfl⟩
  have hhom : γ.Homotopic γ' := by
    refine ⟨{ toFun := fun p => H p.1 (γ p.2)
              continuous_toFun := hH.comp
                (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
              map_zero_left := fun z => ?_
              map_one_left := fun z => rfl }⟩
    show H 0 (γ z) = γ z
    rw [hH0]
    rfl
  have hdeg : Circle.degree (f.comp γ) = Circle.degree (f.comp γ') :=
    Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp hhom)
  -- `γ'` is `κ` up to a homeomorphism of the circle, which has degree `1` or `-1`
  obtain ⟨φ, hφ⟩ := Circle.exists_homeomorph_of_range_eq hκe hγ'e hrange
  have hcomp : f.comp γ' = (f.comp κ).comp (φ : C(Circle, Circle)) := by
    ext z : 1
    show f (γ' z) = f (κ (φ z))
    rw [hφ z]
  rw [hdeg, hcomp, Circle.degree_comp]
  rcases Circle.degree_homeomorph φ with hs | hs
  · left
    rw [hs, mul_one]
  · right
    rw [hs, mul_neg, mul_one]

/-- On the torus, an embedded circle `κ` that is disjoint from an embedded circle `γ` cannot have
twice the degree of `γ` under a map `f` to the circle for which the degree of `f ∘ γ` is not
zero: the two curves are then not null-homotopic, hence ambient isotopic, and the degrees agree
up to sign. -/
theorem false_of_degree_eq_two_mul (γ κ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ) (hκ : Function.Injective κ)
    (hdisj : Disjoint (range γ) (range κ)) (f : C(Circle × Circle, Circle))
    (hne : Circle.degree (f.comp γ) ≠ 0)
    (h : Circle.degree (f.comp κ) = 2 * Circle.degree (f.comp γ)) : False := by
  have hκne : Circle.degree (f.comp κ) ≠ 0 := by
    rw [h]
    exact mul_ne_zero two_ne_zero hne
  rcases degree_comp_eq_or_eq_neg_of_disjoint γ κ hγ hκ hdisj
    (not_nullhomotopic_of_degree_comp_ne_zero γ f hne)
    (not_nullhomotopic_of_degree_comp_ne_zero κ f hκne) f with h' | h'
  · rw [h] at h'
    exact hne (by linarith)
  · rw [h] at h'
    exact hne (by linarith)

end Torus
