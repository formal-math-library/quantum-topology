/-
Diffeomorphisms carry the systems of pairs of handlebodies to each other.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedStructures
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps

/-!
# Diffeomorphisms and the systems of pairs

A pair of handlebodies is read on the surface of a diagram.  A diffeomorphism of the boundaries of
the handlebodies, read on the surfaces of two diagrams, carries the circles, the generators and the
settings of the pair to those of the image, also when the circles get another order.

## Main definition

* `RefinedNotions.SignedNaturality.pairMotion`: the diffeomorphism, read on the surfaces.

## Main results

* `RefinedNotions.SignedNaturality.isCarriedSystem_pair`: the system of a pair is carried along.
* `RefinedNotions.SignedNaturality.isSystemMap_pair`: the same with classes of degree one.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' : BasedSurface} {D E : PointedDiagram} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {m : Fin D.k} {m' : Fin E.k}

variable (d e) in
/-- **The diffeomorphism of two based surfaces**, read on the surfaces of two diagrams. -/
def pairMotion (g : Diffeo F F') : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface :=
  (d.trans g.toDiffeomorph).trans e.symm

/-- Its values. -/
theorem apply_pairMotion (g : Diffeo F F') (x : D.Surface) : e (pairMotion d e g x) = g (d x) :=
  e.apply_symm_apply _

/-- The chosen circles of a handlebody are circles of a diagram. -/
theorem isDiagramFamily_bodyCircles (hk : D.k = 1) (hd : F.IsReadOn (D.w m) d) {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a) :
    IsDiagramFamily D (bodyCircles d m V) :=
  (isDiagramFamily_iff_isSystem hk).2
    (range_w_eq_singleton hk D.w m ▸ (bodyCircles_spec hk hd hV).1)

variable (hk : D.k = 1) (hk' : E.k = 1) (hd : F.IsReadOn (D.w m) d) (he : F'.IsReadOn (E.w m') e)
  (g : Diffeo F F')
include hd he

/-- It preserves the orientation. -/
theorem isOrientationPreservingOn_pairMotion : IsOrientationPreservingOn (pairMotion d e g) univ :=
  (hd.trans g).isOrientationPreservingOn he

/-- It carries the basepoint to the basepoint. -/
theorem pairMotion_basepoint : pairMotion d e g (D.w m) = E.w m' :=
  e.injective ((apply_pairMotion g _).trans
    ((congrArg g hd.map_point).trans (g.map_point.trans he.map_point.symm)))

include hk hk'

omit hd he in
variable (d e) in
include d e g in
/-- The numbers of circles are equal. -/
theorem d_eq_of_pairMotion : E.d = D.d := by
  have h1 := E.isOfType.genus_unique (D.isOfType.of_homeomorph (pairMotion d e g).toHomeomorph)
  have h2 := E.d_add_one
  have h3 := D.d_add_one
  omega

/-- Circles related to those of a handlebody are carried to circles related to those of its
image. -/
theorem areEquivalentFamilies_pair {V : Body F}
    (hV : ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    {a : CircleFamily D} {a' : CircleFamily E}
    (hr : AreEquivalentFamilies (D.w m) (bodyCircles d m V) a) (ha' : IsDiagramFamily E a')
    (hc : (range fun k => range (pairMotion d e g ∘ a k)) = range (range ∘ a')) :
    AreEquivalentFamilies (E.w m') (bodyCircles e m' (V.map g.loops)) a' := by
  have hw := pairMotion_basepoint hd he g
  have hdE := d_eq_of_pairMotion d e hk hk' g
  have ha₀ := isDiagramFamily_bodyCircles hk hd hV
  have h₁ := isDiagramFamily_imageCircles hdE hk hk' hw ha₀
  obtain ⟨σ, hσ⟩ := exists_equiv_of_carried ha₀ h₁ (range_imageCircles hdE _)
  exact ((((bodyCircles_spec hk hd hV).2.map g).of_carried (apply_pairMotion g)
    hσ).areEquivalentFamilies_bodyCircles hk' he h₁.isSmoothEmbedding).trans
      (areEquivalentFamilies_of_image hdE hk' hw hr h₁ ha' (range_imageCircles hdE _) hc)

omit hk hk' hd he in
/-- Classes of degree one, read on the two surfaces. -/
theorem pullback_pairMotion (κ : H1 F') :
    pullback ((pairMotion d e g).toHomeomorph : C(D.Surface, E.Surface))
      (pullback (e.toHomeomorph : C(E.Surface, F')) κ) =
        pullback (d.toHomeomorph : C(D.Surface, F)) (g.pullback κ) := by
  rw [← pullback_comp]
  refine Eq.trans ?_ (pullback_comp _ _ _)
  exact congrArg (pullback · κ) (ContinuousMap.ext (apply_pairMotion g))

omit hk hk' in
/-- A diffeomorphism carries the pairings of a pair to those of its image. -/
theorem comp_mem_pairPairings {P : BodyPair F} {χ : C(D.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : χ ∈ pairPairings d P) : χ.comp (ContinuousMap.compAddMonoidHom'
      ((pairMotion d e g).toHomeomorph : C(D.Surface, E.Surface))) ∈
        pairPairings e (P.move g) := by
  obtain ⟨κ, hκ, hχ⟩ := hχ
  obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
  exact ⟨κ, (congrArg g.label hκ).trans (g.label_chernLabel _ _ _),
    .of_carried (isOrientationPreservingOn_pairMotion hd he g)
      ((pullback_pairMotion g κ).symm ▸ hχ)⟩

omit hk hk' in
/-- Families in general position are carried to such families. -/
theorem areFamilies_pair {N : ℕ} {c : Fin N → CircleFamily D} {c' : Fin N → CircleFamily E}
    (h : AreFamilies D c) (hc' : ∀ a, IsDiagramFamily E (c' a))
    (hc : ∀ a, (range fun k => range (pairMotion d e g ∘ c a k)) = range (range ∘ c' a)) :
    AreFamilies E c' :=
  areFamilies_of_range_eq h.multi (Φ := (pairMotion d e g).symm)
    (MOV.isOrientationPreservingOn_symm (isOrientationPreservingOn_pairMotion hd he g)) hc' fun a =>
      range_range_symm_comp (pairMotion d e g).toEquiv (hc a)

/-- **A diffeomorphism carries the system of a pair** to that of its image. -/
theorem isCarriedSystem_pair (P : BodyPair F) : IsCarriedSystem (pairMotion d e g) m
    (pairTuples d m P) (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) m'
    (pairTuples e m' (P.move g)) (IsPairSetting e m' (P.move g))
    (bodyCircles e m' (P.move g).lower) (bodyCircles e m' (P.move g).upper) := by
  have hw := pairMotion_basepoint hd he g
  have hdE := d_eq_of_pairMotion d e hk hk' g
  have hlower := fun {a a'} => areEquivalentFamilies_pair hk hk' hd he g P.exists_lower (a := a)
    (a' := a')
  have hupper := fun {a a'} => areEquivalentFamilies_pair hk hk' hd he g P.exists_upper (a := a)
    (a' := a')
  refine ⟨hlower, hupper, fun {N f c c' T T'} ⟨χ, hχ, hs⟩ hc' hc => ?_,
    fun {a b a' b'} ha hb hab hra hrb ha' hb' hca hcb x y hx ⟨κ, hκ, hxs⟩ hxy => ?_⟩
  · exact ⟨_, comp_mem_pairPairings hd he g hχ, areFamilies_pair hd he g hs.areFamilies hc' hc,
      hs.disjoint, fun a ha => hlower (hs.lower a ha) (hc' a) (hc a),
      fun a ha => hupper (hs.upper a ha) (hc' a) (hc a), .of_carried hdE hw hs.isGuarded hc⟩
  · obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
    refine ⟨κ, (congrArg g.label hκ).trans (g.label_chernLabel _ _ _), HasLabel.of_carried
      (isOrientationPreservingOn_pairMotion hd he g) hk hk' hw ha hb hab ha' hb' hca hcb hx hxy ?_⟩
    rw [pullback_pairMotion]
    exact hxs

/-- **A diffeomorphism carries the system of a pair** with a class of degree one to that of its
image, when the classes agree on the windings that die in both handlebodies. -/
theorem isSystemMap_pair {g : Diffeo F F'} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hΦ : ∀ x, e (Φ x) = g (d x)) {P : BodyPair F} {P' : BodyPair F'} (hP : P.move g = P')
    {κ : H1 D.Surface} {κ' : H1 E.Surface} (hκ : AgreeOn Φ (circleSpan (bodyCircles d m P.lower) ⊓
      circleSpan (bodyCircles d m P.upper)) κ κ') : IsSystemMap Φ m κ (pairTuples d m P)
    (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) m' κ'
    (pairTuples e m' P') (IsPairSetting e m' P') (bodyCircles e m' P'.lower)
    (bodyCircles e m' P'.upper) := by
  obtain rfl : Φ = pairMotion d e g :=
    Diffeomorph.ext fun x => e.injective ((hΦ x).trans (apply_pairMotion g x).symm)
  subst hP
  exact ⟨isCarriedSystem_pair hk hk' hd he g P, hk, hk',
    isOrientationPreservingOn_pairMotion hd he g, pairMotion_basepoint hd he g,
    d_eq_of_pairMotion d e hk hk' g, hκ⟩

end RefinedNotions.SignedNaturality
