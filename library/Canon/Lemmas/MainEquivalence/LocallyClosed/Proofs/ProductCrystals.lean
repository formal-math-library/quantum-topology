import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.LocallyClosed.ClosedLoci
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor

/-!
# Crystals with parameters on a locally closed part

Let a morphism `F : A ⟶ B` of prestacks in groupoids be fully faithful, and let its values over
reduced algebras be the points of a cut-out locus that avoid a second one.  Then for every prestack
`Z` the sheaves of crystals on `B × Z` that vanish off these points are those on `A × Z`.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_avoiding_iff`: crystals that vanish off such a part.
* `SatakeTheory.MainEquivalence.isEquivalenceOnto_of_cutOut`,
  `SatakeTheory.MainEquivalence.isEquivalenceOnto_timesMap`: sheaves of crystals on such a part.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory.BunPicard (exists_prod_point exists_prod_hom)
open LanglandsTheory.Kashiwara (CutOut avoiding mem_avoiding_iff)
open LanglandsSpectral (sheafColours toSheafColours colourPullback sheafTensor
  isSymmetricMonoidalFunctor_pullback)
open SatakeTheory.OneLabel (ZeroOver zeroColours IsEquivalenceOnto)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [CommRing k] {A B Z : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- Products of a map with a prestack are bijective on maps if the map is. -/
theorem bijective_map_timesMap {x y : (A.prod Z).obj}
    (h : Function.Bijective (F.map : (x.fst ⟶ y.fst) → _)) :
    Function.Bijective ((timesMap F Z).map : (x ⟶ y) → _) := by
  refine ⟨fun f g e => FiberProductPoint.Hom.ext (h.1 (congrArg FiberProductPoint.Hom.fst e))
    (congrArg FiberProductPoint.Hom.snd e :), fun f => ?_⟩
  obtain ⟨g, hg⟩ := h.2 f.fst
  obtain ⟨n, h₁, h₂⟩ := exists_prod_hom_of_isHomLift (P := x) (Q := y) (B.p.map f.fst) g f.snd
    ((F.isHomLift_iff _ g).1 (hg ▸ IsHomLift.map B.p (F.map g)))
    (FiberProductPoint.isHomLift_snd f)
  exact ⟨n, FiberProductPoint.Hom.ext ((congrArg F.map h₁).trans hg) h₂⟩

/-- A locus is covered by a map if its points over reduced algebras are those under the values. -/
theorem coversLocus_of_forall {S : Set B.obj} (hS : ∀ b, IsReduced (B.p.obj b) →
    (b ∈ S ↔ ∃ a, Nonempty (F.obj a ⟶ b))) : CoversLocus F S where
  mem a ha := (hS _ ((F.w_obj a).symm ▸ ha)).2 ⟨a, ⟨𝟙 _⟩⟩
  exists_smooth b hb hred p := by
    obtain ⟨a, ⟨g⟩⟩ := (hS b hred).1 hb
    obtain ⟨a, -, θ, hθ, -⟩ := LanglandsTheory.Kashiwara.CutOut.exists_hom_map_lift F g
    have := B.isStronglyCocartesian_of_isHomLift (𝟙 (B.p.obj b)) θ
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p (𝟙 (B.p.obj b)) θ
    have h := IsHomLift.fac' B.p (𝟙 (B.p.obj b)) (inv θ)
    exact ⟨a, inv θ, h ▸ smooth_eqToHom_comp _ _ (RingHom.Smooth.id _) ⟨_, rfl⟩⟩

/-- The points under the values of a product of a map with a prestack. -/
theorem nonempty_hom_timesMap_iff {Q : (B.prod Z).obj} :
    (∃ e, Nonempty ((timesMap F Z).obj e ⟶ Q)) ↔ ∃ a, Nonempty (F.obj a ⟶ Q.fst) := by
  refine ⟨fun ⟨e, ⟨f⟩⟩ => ⟨e.fst, ⟨f.fst⟩⟩, fun ⟨a, ⟨g⟩⟩ => ?_⟩
  obtain ⟨a, -, θ, hθ, -⟩ := LanglandsTheory.Kashiwara.CutOut.exists_hom_map_lift F g
  obtain ⟨e, rfl, he⟩ := exists_prod_point a Q.snd (Q.base_eq.trans
    ((IsHomLift.domain_eq B.p (𝟙 (B.p.obj Q.fst)) θ).symm.trans (F.w_obj a)))
  obtain ⟨n, -⟩ := exists_prod_hom (P := (timesMap F Z).obj e) (Q := Q) (R := B.p.obj Q.fst) θ
    (eqToHom he) (hφ := hθ) (hψ := IsHomLift.eqToHom_codomain_lift_id he Q.base_eq)
  exact ⟨e, ⟨n⟩⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {S O S' O' V : Set X.obj}
  (h : CutOut X S O) (h' : CutOut X S' O') (hV : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ V → b ∈ V)
  (hV' : ∀ a, IsReduced (X.p.obj a) → (a ∈ V ↔ a ∈ S ∩ O'))

include h h' hV hV'

/-- **Crystals vanish off a locally closed part** when they vanish over the two loci outside. -/
theorem zeroOver_avoiding_iff {M : HoCrystals X} :
    ZeroOver (avoiding X V) M ↔ ZeroOver O M ∧ ZeroOver S' M := by
  have hr := LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt (W := X)
  refine ⟨fun hM => ⟨fun y hy => hM y ((mem_avoiding_iff hV).2 fun c f hc hn hcV => ?_),
    fun y hy => hM y ((mem_avoiding_iff hV).2 fun c f hc hn hcV => ?_)⟩, fun hM y hy n => ?_⟩
  · exact (h.mem_open_iff (hr y)).1 hy c f hc hn ((hV' c hc).1 hcV).1
  · exact (h'.mem_open_iff hc).1 ((hV' c hc).1 hcV).2 c (𝟙 c) hc hn (h'.mem_of_hom f (hr y) hc hy)
  · refine h'.homologyVanishes_of_subset (𝟙 _) M.as.as
      (Q := LanglandsTheory.Kashiwara.deRhamSet X (avoiding X V)) (fun a b g ha => ?_)
      (fun z _ hz => hM.2 z hz) (fun z hz hz' => hM.1 z ?_) hy n
    · exact OneLabel.mem_avoiding_of_hom
        (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints X))) ha
    · exact (h.mem_open_iff (hr z)).2 fun c f hc hn hcS => hz c f hn
        ((hV' c hc).2 ⟨hcS, h'.mem_open_of_hom f (hr z) hc hz'⟩)

variable {E : ClassicalPrestack k} {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  (hΦ : CoversLocus Φ (S ∩ O'))
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include hΦ hff

/-- **Sheaves of crystals that vanish off a locally closed part** are those on a cover of it. -/
theorem isEquivalenceOnto_colourPullback :
    IsEquivalenceOnto (colourPullback (deRhamMap Φ)) (zeroColours (avoiding X V)) ⊤ := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have : (toSheafColours E.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor E.deRham)
  let α := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap Φ))
  constructor
  · rintro M N ⟨M', hM, ⟨e⟩⟩ ⟨N', hN, ⟨e'⟩⟩
    exact bijective_map_of_square (F := toSheafColours X.deRham) (F' := toSheafColours E.deRham) α
      (bijective_hoPullback_map_inter h h' hΦ hff ((zeroOver_avoiding_iff h h' hV hV').1 hM).1
        ((zeroOver_avoiding_iff h h' hV hV').1 hN).2) e.symm e'.symm
  · intro K _
    obtain ⟨M, hO, hS', ⟨i⟩⟩ := exists_hoPullback_iso_inter h h' hΦ hff
      ((toSheafColours E.deRham).objPreimage K)
    exact ⟨(toSheafColours X.deRham).obj M,
      ⟨M, (zeroOver_avoiding_iff h h' hV hV').2 ⟨hO, hS'⟩, ⟨Iso.refl _⟩⟩,
      ⟨α.app M ≪≫ (toSheafColours E.deRham).mapIso i ≪≫
        (toSheafColours E.deRham).objObjPreimageIso K⟩⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {S O S' O' : Set B.obj} (h : CutOut B S O)
  (h' : CutOut B S' O') (hff : ∀ a a' : A.obj, Function.Bijective (F.map : (a ⟶ a') → _))
  (hF : ∀ b, IsReduced (B.p.obj b) → (b ∈ S ∩ O' ↔ ∃ a, Nonempty (F.obj a ⟶ b)))

include h h' hff hF

/-- **Sheaves of crystals on a locally closed part.** -/
theorem isEquivalenceOnto_of_cutOut : IsEquivalenceOnto (colourPullback (deRhamMap F))
    (zeroColours (avoiding B {b | ∃ a, Nonempty (F.obj a ⟶ b)})) ⊤ :=
  isEquivalenceOnto_colourPullback (V := {b | ∃ a, Nonempty (F.obj a ⟶ b)}) h h'
    (fun f ⟨a, ⟨g⟩⟩ => ⟨a, ⟨g ≫ f⟩⟩) (fun b hb => (hF b hb).symm) (coversLocus_of_forall hF)
      fun a a' _ => hff a a'

/-- **Sheaves of crystals with parameters on a locally closed part.** -/
theorem isEquivalenceOnto_timesMap (Z : ClassicalPrestack k) :
    IsEquivalenceOnto (colourPullback (deRhamMap (timesMap F Z)))
      (zeroColours (avoiding (B.prod Z) {Q | ∃ a, Nonempty (F.obj a ⟶ Q.fst)})) ⊤ := by
  have := isEquivalenceOnto_of_cutOut (F := timesMap F Z) (h.preimage (prodFst B Z))
    (h'.preimage (prodFst B Z)) (fun _ _ => bijective_map_timesMap (hff _ _))
    fun Q hQ => (hF Q.fst hQ).trans nonempty_hom_timesMap_iff.symm
  simpa only [nonempty_hom_timesMap_iff] using this

end

end SatakeTheory.MainEquivalence
