/-
Diffeomorphisms act on the objects of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.Isotopies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SignedPairs

/-!
# Diffeomorphisms and the objects of pairs

A pair of handlebodies with signs is read on the surface of a diagram.  In a theory of surfaces its
circles have objects, formed with a class that has the values of the signs.  A diffeomorphism of
based surfaces gives isomorphisms between the objects of a pair and those of its image.  They
compose, and for a diffeomorphism that is isotopic to the identity they are the identifications of
the transitive system.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedPair.signClass`: the class.
* `RefinedNotions.SignedNaturality.SurfaceTheory.pairMap`: the isomorphisms.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.pairHom_comp`: morphisms of diffeomorphisms compose.
* `RefinedNotions.SignedNaturality.SurfaceTheory.pairHom_of_isTrivial`: isotopies.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' F'' : BasedSurface} {D E G : PointedDiagram} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {k : G.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F''} {m : Fin D.k}
  {m' : Fin E.k} {m'' : Fin G.k} {g : Diffeo F F'} {g' : Diffeo F' F''}
  {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hk : D.k = 1) (hk' : E.k = 1) (hk'' : G.k = 1)
  (hd : F.IsReadOn (D.w m) d) (he : F'.IsReadOn (E.w m') e) (hG : F''.IsReadOn (G.w m'') k)

/-- A winding along the circles of a complete system dies in the handlebody. -/
theorem comp_pullback_mem_windings_of_isReadBy {V : Body F} {c : CircleFamily D}
    (h : V.IsReadBy d c) {L : H1 D.Surface →ₗ[ℤ] ℤ} (hL : L ∈ circleSpan c) :
    L.comp (pullback (d.toHomeomorph : C(D.Surface, F))) ∈ V.windings := by
  obtain ⟨a, ha, hr⟩ := h
  have e : (range fun i => (a i).range) = range (range ∘ fun i => d ∘ c i) :=
    congrArg range (funext fun i => (hr i).trans (range_comp d (c i)).symm)
  rw [ha.isOfSystem.windings_eq, e]
  exact comp_pullback_mem_windingSpan d.toHomeomorph _ hL

namespace SignedPair

/-- A class with the values of the signs of the pair `P`, on the surface of a diagram. -/
def signClass (P : SignedPair F) (d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) : H1 D.Surface :=
  pullback (d.toHomeomorph : C(D.Surface, F)) P.exists_sign.choose

include hk hd

/-- The windings that the circles of the two handlebodies have in common are those of the pair. -/
theorem comp_pullback_mem_windings (P : BodyPair F) {L : H1 D.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ circleSpan (bodyCircles d m P.lower) ⊓ circleSpan (bodyCircles d m P.upper)) :
    L.comp (pullback (d.toHomeomorph : C(D.Surface, F))) ∈ P.lower.windings ⊓ P.upper.windings :=
  ⟨comp_pullback_mem_windings_of_isReadBy (bodyCircles_spec hk hd P.exists_lower).2 hL.1,
    comp_pullback_mem_windings_of_isReadBy (bodyCircles_spec hk hd P.exists_upper).2 hL.2⟩

/-- The values of the class of signs. -/
theorem mem_sign (P : SignedPair F) {L : H1 D.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) :
    (L.comp (pullback (d.toHomeomorph : C(D.Surface, F))), L (P.signClass d)) ∈ P.sign :=
  P.exists_sign.choose_spec ▸ ⟨comp_pullback_mem_windings hk hd P.chern hL, .refl _⟩

/-- **The class has the values of every class of signs** on the windings that die in both
handlebodies. -/
theorem apply_signClass (P : SignedPair F) {κ : H1 F}
    (hκ : P.sign = signLabel P.chern.lower P.chern.upper κ) {L : H1 D.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) :
    L (P.signClass d) ≡ L (pullback (d.toHomeomorph : C(D.Surface, F)) κ) [ZMOD 2] :=
  (hκ ▸ P.mem_sign hk hd hL).2.symm

/-- **The classes of a pair and of its image** agree. -/
theorem agreeOn_signClass {P : SignedPair F} {P' : SignedPair F'} (hP : P.move g = P')
    (hΦ : ∀ x, e (Φ x) = g (d x)) : AgreeOn Φ (circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) (P.signClass d) (P'.signClass e) := by
  subst hP
  intro L hL
  have h : (_, L (P.signClass d)) ∈ (P.move g).sign := ⟨_, P.mem_sign hk hd hL, rfl⟩
  rw [(P.move g).exists_sign.choose_spec] at h
  have e₁ : pullback (Φ.toHomeomorph : C(D.Surface, E.Surface)) ((P.move g).signClass e) =
      pullback (d.toHomeomorph : C(D.Surface, F)) (g.pullback (P.move g).exists_sign.choose) := by
    rw [signClass, ← pullback_comp]
    refine Eq.trans ?_ (pullback_comp _ _ _)
    exact congrArg (pullback · _) (ContinuousMap.ext hΦ)
  rw [e₁]
  exact h.2.symm

end SignedPair

namespace SurfaceTheory

variable {f : Flavour} {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))]
  (T : SurfaceTheory f C)

variable {P : SignedPair F} {P' : SignedPair F'} {P'' : SignedPair F''} (hP : P.move g = P')

/-- The object of circles of a pair with signs. -/
abbrev pairObj (P : SignedPair F) (v : PairVertex d m f P.chern) : C :=
  (T.on D m (P.signClass d)).complex v

/-- The identification of two objects of a pair. -/
abbrev pairIso (P : SignedPair F) (v v' : PairVertex d m f P.chern) :
    T.pairObj P v ≅ T.pairObj P v' :=
  (T.on D m (P.signClass d)).vertexIso (isSidedClass_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) v v'

/-- The morphism of a diffeomorphism of based surfaces. -/
def pairHom (v : PairVertex d m f P.chern) (v' : PairVertex e m' f P'.chern) :
    T.pairObj P v ⟶ T.pairObj P' v' :=
  T.carryHom (isSystemMap_pair hk hk' hd he (apply_pairMotion g) (congrArg SignedPair.chern hP)
    (SignedPair.agreeOn_signClass hk hd hP (apply_pairMotion g)))
    (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) v v'

/-- **The morphisms compose.** -/
theorem pairHom_comp (hP' : P'.move g' = P'') (hP'' : P.move (g.trans g') = P'')
    (v : PairVertex d m f P.chern) (v' : PairVertex e m' f P'.chern)
    (v'' : PairVertex k m'' f P''.chern) :
    T.pairHom hk hk' hd he hP v v' ≫ T.pairHom hk' hk'' he hG hP' v' v'' =
      T.pairHom hk hk'' hd hG hP'' v v'' :=
  T.carryHom_comp _ _ _ _ _ _ _ _ _ (fun x => k.injective ((apply_pairMotion (g.trans g') x).trans
    ((congrArg g' (apply_pairMotion g x)).symm.trans (apply_pairMotion g' _).symm))) v v' v''

/-- **Isotopies act as the identifications.** -/
theorem pairHom_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) (hP : P.move g = P)
    (v v' : PairVertex d m f P.chern) :
    T.pairHom hk hk hd hd hP v v' = (T.pairIso hk hd P v v').hom :=
  T.carryHom_eq_vertexIso _ _ (fun _ => carries_pair_of_isTrivial hk hd)
    (fun _ hX => have h := hX.exists_diffeo hd
      have hP := signedPairs.move_of_isTrivial _ h.choose_spec.1 P
      isSystemMap_pair hk hk hd hd (fun x => (h.choose_spec.2 x).symm)
        (congrArg SignedPair.chern hP) (SignedPair.agreeOn_signClass hk hd hP
          fun x => (h.choose_spec.2 x).symm)) (isTrivial_readMotion hk hd hg) v v'

/-- **The isomorphism of a diffeomorphism** of based surfaces. -/
def pairMap (v : PairVertex d m f P.chern) (v' : PairVertex e m' f P'.chern) :
    T.pairObj P v ≅ T.pairObj P' v' :=
  have hg := Diffeo.isTrivial_of_apply_eq (g.trans g.symm) g.toDiffeomorph.symm_apply_apply
  have hg' := Diffeo.isTrivial_of_apply_eq (g.symm.trans g) g.toDiffeomorph.apply_symm_apply
  have h₁ : P.move (g.trans g.symm) = P := signedPairs.move_of_isTrivial _ hg P
  have h₂ : P'.move (g.symm.trans g) = P' := signedPairs.move_of_isTrivial _ hg' P'
  have h₃ : P'.move g.symm = P := by
    rw [← hP]
    exact (signedPairs.move_trans g g.symm P).symm.trans h₁
  { hom := T.pairHom hk hk' hd he hP v v'
    inv := T.pairHom hk' hk he hd h₃ v' v
    hom_inv_id := (T.pairHom_comp hk hk' hk hd he hd hP h₃ h₁ v v' v).trans
      ((T.pairHom_of_isTrivial hk hd hg h₁ v v).trans
        (congrArg Iso.hom ((T.on D m _).vertexIso_self _ _ v)))
    inv_hom_id := (T.pairHom_comp hk' hk hk' he hd he h₃ hP h₂ v' v v').trans
      ((T.pairHom_of_isTrivial hk' he hg' h₂ v' v').trans
        (congrArg Iso.hom ((T.on E m' _).vertexIso_self _ _ v'))) }

end SurfaceTheory

end RefinedNotions.SignedNaturality
