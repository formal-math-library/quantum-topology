import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Crystals on pairs of loops

A pair of points of the affine Grassmannian is a framed chain of two bundles.  If two families of
points are reached smooth locally by points with canonical roots, so are the pairs, and crystals on
pairs of loops with parameters are those on the pairs of points with canonical roots.

## Main results

* `SatakeTheory.MainEquivalence.exists_lift_of_reached`: points that are reached smooth locally.
* `SatakeTheory.MainEquivalence.bijective_pairLoops_map`: maps of pairs of points.
* `SatakeTheory.MainEquivalence.exists_pairLoops_hom`: the pairs of loops that are reached.
* `SatakeTheory.MainEquivalence.isEquivalence_dmodPullback_pairLoops`: crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd prodLift FiberProductPoint)
open LanglandsTheory.BunPicard (exists_prod_point isIso_of_isHomLift_id)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- A morphism between points that are moved over the identities. -/
theorem isHomLift_conj {k : Type u} [CommRing k] {B : ClassicalPrestack k} {x y a b : B.obj}
    (t : x ⟶ a) (s : y ⟶ b) (v : x ⟶ y) [IsIso t] (ht : B.p.IsHomLift (𝟙 (B.p.obj x)) t)
    (hs : B.p.IsHomLift (𝟙 (B.p.obj y)) s) : B.p.IsHomLift (B.p.map v) (inv t ≫ v ≫ s) :=
  have := IsHomLift.lift_id_inv_isIso B.p (B.p.obj x) t
  have := IsHomLift.comp_lift_id_right' B.p (B.p.map v) v (B.p.obj y) s
  IsHomLift.comp_lift_id_left' B.p (B.p.obj x) (inv t) (B.p.map v) (v ≫ s)

/-- Pairs of loops are isomorphic if both loops are. -/
theorem exists_hom_of_restrict {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {x y : FramedChain k H 2} {R : CommAlgCat.{u} k}
    (f : FramedChain.Hom ⟨x.base, x.loop ∘ ![0]⟩ ⟨y.base, y.loop ∘ ![0]⟩)
    (g : FramedChain.Hom ⟨x.base, x.loop ∘ ![1]⟩ ⟨y.base, y.loop ∘ ![1]⟩)
    (hf : (framedChains k H 1).p.IsHomLift (𝟙 R) f)
    (hg : (framedChains k H 1).p.IsHomLift (𝟙 R) g) :
    ∃ s : FramedChain.Hom x y, (framedChains k H 2).p.IsHomLift (𝟙 R) s := by
  have e := IsHomLift.fac' (framedChains k H 1).p (𝟙 R) f
  have h : f.base = g.base := e.trans (IsHomLift.fac' (framedChains k H 1).p (𝟙 R) g).symm
  have h₁ := g.isArc 0
  rw [← h] at h₁
  exact ⟨⟨f.base, Fin.forall_fin_two.2 ⟨f.isArc 0, h₁⟩⟩,
    IsHomLift.of_fac' (framedChains k H 2).p _ _
      (IsHomLift.domain_eq (framedChains k H 1).p (𝟙 R) f)
      (IsHomLift.codomain_eq (framedChains k H 1).p (𝟙 R) f) e⟩

section Reached

variable {k : Type u} [Field k] {A B : ClassicalPrestack k}
  {L : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
  (hL : ∀ x : B.obj, IsReduced (B.p.obj x) → ∀ p : PrimeSpectrum (B.p.obj x),
    ∃ (y : B.obj) (m : x ⟶ y), (∃ z, Nonempty (L.obj z ⟶ y)) ∧
      (B.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (B.p.map m).hom.toRingHom))

include hL

/-- A point that is reached smooth locally is an image over the algebras over a smooth one. -/
theorem exists_lift_of_reached (x : B.obj) (hx : IsReduced (B.p.obj x))
    (p : PrimeSpectrum (B.p.obj x)) : ∃ (S : CommAlgCat.{u} k) (φ : B.p.obj x ⟶ S),
      φ.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧
        ∀ {T : CommAlgCat.{u} k} (ψ : S ⟶ T) {y : B.obj} (m : x ⟶ y), B.p.IsHomLift (φ ≫ ψ) m →
          ∃ (a : A.obj) (v : L.obj a ⟶ y), B.p.IsHomLift (𝟙 T) v := by
  obtain ⟨z, n, ⟨a, ⟨g⟩⟩, hn, hp⟩ := hL x hx p
  refine ⟨_, B.p.map n, hn, hp, fun {T} ψ {y} m h => ?_⟩
  have := B.isStronglyCocartesian n
  let χ : z ⟶ y := Functor.IsStronglyCocartesian.map B.p (B.p.map n) n (g := ψ) rfl m
  have : B.p.IsHomLift ψ χ := inferInstance
  obtain ⟨b, α, hα⟩ := A.exists_lift a (eqToHom (L.w_obj a).symm ≫ B.p.map g ≫ ψ)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hα
  have := (L.isHomLift_iff (B.p.map g ≫ ψ) α).2 hα
  have := B.isStronglyCocartesian_of_isHomLift (B.p.map g ≫ ψ) (L.map α)
  exact ⟨b, Functor.IsCocartesian.map B.p (B.p.map g ≫ ψ) (L.map α) (g ≫ χ), inferInstance⟩

end Reached

section Pairs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A Z : ClassicalPrestack k}
  {L : A.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory}
  (hL : ∀ x : (framedChains k H 1).obj, IsReduced ((framedChains k H 1).p.obj x) →
    ∀ p : PrimeSpectrum ((framedChains k H 1).p.obj x),
      ∃ (y : (framedChains k H 1).obj) (m : x ⟶ y), (∃ z, Nonempty (L.obj z ⟶ y)) ∧
        ((framedChains k H 1).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((framedChains k H 1).p.map m).hom.toRingHom))

include hL

/-- Pairs of loops are reached smooth locally, one after the other. -/
theorem exists_pair_of_reached (x : (framedChains k H 2).obj)
    (hx : IsReduced ((framedChains k H 2).p.obj x))
    (p : PrimeSpectrum ((framedChains k H 2).p.obj x)) :
    ∃ (y : (framedChains k H 2).obj) (m : x ⟶ y) (a b : A.obj)
      (v : L.obj a ⟶ (framedRestrict k H ![(0 : Fin 2)]).obj y)
      (w : L.obj b ⟶ (framedRestrict k H ![(1 : Fin 2)]).obj y),
      (framedChains k H 1).p.IsHomLift (𝟙 ((framedChains k H 2).p.obj y)) v ∧
        (framedChains k H 1).p.IsHomLift (𝟙 ((framedChains k H 2).p.obj y)) w ∧
          ((framedChains k H 2).p.map m).hom.toRingHom.Smooth ∧
            p ∈ Set.range (PrimeSpectrum.comap ((framedChains k H 2).p.map m).hom.toRingHom) := by
  let r₀ : (framedChains k H 2).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
    framedRestrict k H ![0]
  let r₁ : (framedChains k H 2).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
    framedRestrict k H ![1]
  obtain ⟨S, φ, hφ, ⟨q, rfl⟩, h₀⟩ := exists_lift_of_reached hL (r₀.obj x) hx p
  have hS : IsReduced S :=
    let : Algebra ((framedChains k H 2).p.obj x) S := φ.hom.toRingHom.toAlgebra
    have : Algebra.Smooth ((framedChains k H 2).p.obj x) S := RingHom.smooth_algebraMap.1 hφ
    isReduced_of_smooth ((framedChains k H 2).p.obj x) S
  let c : FramedChain k H 2 := FramedChain.push x φ
  obtain ⟨T, ψ, hψ, ⟨q', rfl⟩, h₁⟩ := exists_lift_of_reached hL (r₁.obj c) hS q
  let m₁ : x ⟶ c := FramedChain.toPush x φ
  let m₂ : c ⟶ FramedChain.push c ψ := FramedChain.toPush c ψ
  obtain ⟨a, v, hv⟩ := h₀ ψ (r₀.map (m₁ ≫ m₂))
    (IsHomLift.map (framedChains k H 1).p (r₀.map (m₁ ≫ m₂)))
  obtain ⟨b, w, hw⟩ := h₁ (𝟙 T) (r₁.map m₂)
    ((Category.comp_id ψ).symm ▸ IsHomLift.map (framedChains k H 1).p (r₁.map m₂))
  exact ⟨FramedChain.push c ψ, m₁ ≫ m₂, a, b, v, w, hv, hw, hφ.comp hψ, q', rfl⟩

variable {G : (A.prod (A.prod Z)).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory}
  (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶ (fiberProductFst _ _).comp L)
  (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
    ((fiberProductSnd _ _).comp (fiberProductFst _ _)).comp L)

include θ₀ θ₁

/-- Pairs of loops with parameters are reached smooth locally. -/
theorem exists_pairLoops_hom (x : ((framedChains k H 2).prod Z).obj)
    (hx : IsReduced (((framedChains k H 2).prod Z).p.obj x))
    (p : PrimeSpectrum (((framedChains k H 2).prod Z).p.obj x)) :
    ∃ (y : ((framedChains k H 2).prod Z).obj) (m : x ⟶ y),
      (∃ z, Nonempty ((prodLift G ((fiberProductSnd _ _).comp (fiberProductSnd _ _))).obj z ⟶ y)) ∧
        (((framedChains k H 2).prod Z).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range
            (PrimeSpectrum.comap (((framedChains k H 2).prod Z).p.map m).hom.toRingHom) := by
  let D := framedChains k H 2
  let B := framedChains k H 1
  obtain ⟨d, m₁, a, b, v, w, hv, hw, hm, hp⟩ := exists_pair_of_reached hL x.fst hx p
  obtain ⟨e, ω, hω⟩ := Z.exists_lift x.snd (eqToHom x.base_eq ≫ D.p.map m₁)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hω
  have he : Z.p.obj e = D.p.obj d := IsHomLift.codomain_eq Z.p (D.p.map m₁) ω
  have ha : A.p.obj a = D.p.obj d := (L.w_obj a).symm.trans (IsHomLift.domain_eq B.p (𝟙 _) v)
  have hb : A.p.obj b = D.p.obj d := (L.w_obj b).symm.trans (IsHomLift.domain_eq B.p (𝟙 _) w)
  obtain ⟨y, rfl, rfl⟩ := exists_prod_point d e he
  obtain ⟨z₁, rfl, hz₁⟩ := exists_prod_point b y.snd (he.trans hb.symm)
  obtain ⟨z, rfl, rfl⟩ := exists_prod_point a z₁ (hb.trans ha.symm)
  obtain ⟨m, rfl, -⟩ := exists_prod_hom_of_isHomLift (P := x) (Q := y) (D.p.map m₁) m₁ ω
    (IsHomLift.map D.p m₁) hω
  obtain ⟨s, hs⟩ := exists_hom_of_restrict (x := G.obj z) (y := y.fst) _ _
    (@IsHomLift.comp_lift_id_right' _ _ _ _ B.p _ _ _ _ _ (𝟙 (D.p.obj y.fst))
      (θ₀.toNatTrans.app z) (ha ▸ θ₀.isHomLift' z) _ v hv)
    (@IsHomLift.comp_lift_id_right' _ _ _ _ B.p _ _ _ _ _ (𝟙 (D.p.obj y.fst))
      (θ₁.toNatTrans.app z) (ha ▸ θ₁.isHomLift' z) _ w hw)
  obtain ⟨n, -⟩ := exists_prod_hom_of_isHomLift
    (P := (prodLift G ((fiberProductSnd _ _).comp (fiberProductSnd _ _))).obj z) (Q := y)
    (𝟙 _) s (eqToHom hz₁) hs (IsHomLift.eqToHom_codomain_lift_id hz₁ he)
  exact ⟨y, m, ⟨z, ⟨n⟩⟩, hm, hp⟩

omit hL

/-- Maps of pairs of points are the maps of their loops. -/
theorem bijective_pairLoops_map
    (hL : ∀ a b : A.obj, Function.Bijective (L.map : (a ⟶ b) → (L.obj a ⟶ L.obj b)))
    (P Q : (A.prod (A.prod Z)).obj) :
    Function.Bijective ((prodLift G ((fiberProductSnd _ _).comp (fiberProductSnd _ _))).map :
      (P ⟶ Q) → _) := by
  let B := framedChains k H 1
  let r₀ : (framedChains k H 2).toBasedCategory ⥤ᵇ B.toBasedCategory := framedRestrict k H ![0]
  let r₁ : (framedChains k H 2).toBasedCategory ⥤ᵇ B.toBasedCategory := framedRestrict k H ![1]
  let t₀ (P) : r₀.obj (G.obj P) ⟶ L.obj P.fst := θ₀.toNatTrans.app P
  let t₁ (P) : r₁.obj (G.obj P) ⟶ L.obj P.snd.fst := θ₁.toNatTrans.app P
  have i₀ (P) : B.p.IsHomLift (𝟙 ((framedChains k H 2).p.obj (G.obj P))) (t₀ P) :=
    (G.w_obj P).symm ▸ θ₀.isHomLift' P
  have i₁ (P) : B.p.IsHomLift (𝟙 ((framedChains k H 2).p.obj (G.obj P))) (t₁ P) :=
    (G.w_obj P).symm ▸ θ₁.isHomLift' P
  have j₀ (P) : IsIso (t₀ P) :=
    isIso_of_isHomLift_id B (t₀ P) (R := (framedChains k H 2).p.obj (G.obj P))
  have j₁ (P) : IsIso (t₁ P) :=
    isIso_of_isHomLift_id B (t₁ P) (R := (framedChains k H 2).p.obj (G.obj P))
  have e₀ (m : P ⟶ Q) : r₀.map (G.map m) ≫ t₀ Q = t₀ P ≫ L.map m.fst := θ₀.toNatTrans.naturality m
  have e₁ (m : P ⟶ Q) : r₁.map (G.map m) ≫ t₁ Q = t₁ P ≫ L.map m.snd.fst :=
    θ₁.toNatTrans.naturality m
  refine ⟨fun m m' e => ?_, fun n => ?_⟩
  · have h : G.map m = G.map m' := congrArg (prodFst _ Z).map e
    refine FiberProductPoint.Hom.ext ((hL _ _).1 ?_) (FiberProductPoint.Hom.ext ((hL _ _).1 ?_)
      (congrArg (prodSnd (framedChains k H 2) Z).map e))
    · rw [← cancel_epi (t₀ P), ← e₀, ← e₀, h]
    · rw [← cancel_epi (t₁ P), ← e₁, ← e₁, h]
  · let n₁ : G.obj P ⟶ G.obj Q := n.fst
    let n₂ : P.snd.snd ⟶ Q.snd.snd := n.snd
    let g := (framedChains k H 2).p.map n₁
    obtain ⟨φ₀, h₀⟩ := (hL P.fst Q.fst).2 (inv (t₀ P) ≫ r₀.map n₁ ≫ t₀ Q)
    obtain ⟨φ₁, h₁⟩ := (hL P.snd.fst Q.snd.fst).2 (inv (t₁ P) ≫ r₁.map n₁ ≫ t₁ Q)
    have l₀ : A.p.IsHomLift g φ₀ := (L.isHomLift_iff g φ₀).1
      (h₀ ▸ isHomLift_conj (t₀ P) (t₀ Q) (r₀.map n₁) (i₀ P) (i₀ Q))
    have l₁ : A.p.IsHomLift g φ₁ := (L.isHomLift_iff g φ₁).1
      (h₁ ▸ isHomLift_conj (t₁ P) (t₁ Q) (r₁.map n₁) (i₁ P) (i₁ Q))
    obtain ⟨m₁, rfl, hm₁⟩ := exists_prod_hom_of_isHomLift (P := P.snd) (Q := Q.snd) g φ₁ n₂ l₁
      (FiberProductPoint.isHomLift_snd n)
    obtain ⟨m, rfl, rfl⟩ := exists_prod_hom_of_isHomLift (P := P) (Q := Q) g φ₀ m₁ l₀
      (((fiberProductFst _ _).isHomLift_iff g m₁).1 l₁)
    have : r₀.map (G.map m) = r₀.map n₁ := by
      rw [← cancel_mono (t₀ Q), e₀, h₀, IsIso.hom_inv_id_assoc]
    have h : G.map m = n₁ := FramedChain.Hom.ext (congrArg B.p.map this :)
    exact ⟨m, FiberProductPoint.Hom.ext h hm₁⟩

end Pairs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X} {Z : ClassicalPrestack k}
  [Algebra.FinitePresentation k H]
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **Crystals on pairs of loops, with parameters**, are those on the pairs of points with canonical
roots. -/
theorem isEquivalence_dmodPullback_pairLoops
    (G : ((canonicalFibre hH 𝒜 F x).prod
      ((canonicalFibre hH 𝒜 F x).prod Z)).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory)
    (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶
      (fiberProductFst _ _).comp (canonicalLoops hH 𝒜 F ht))
    (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
      ((fiberProductSnd _ _).comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht)) :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
      (prodLift G ((fiberProductSnd _ _).comp (fiberProductSnd _ _)))) :=
  isEquivalence_dmodPullback_of_reached _
    (fun P Q _ _ => bijective_pairLoops_map θ₀ θ₁ (bijective_canonicalLoops_map hH 𝒜 F ht) P Q)
    (exists_pairLoops_hom (exists_canonicalLoops_hom hH 𝒜 F ht) θ₀ θ₁)

end SatakeTheory.MainEquivalence

end
