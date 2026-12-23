/-
The morphism of an exchange of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedExchanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism

/-!
# Exchanges of pairs of handlebodies with signs

Let some circles of the second handlebody of a pair be exchanged for dual circles that bound in the
first one.  The classes of signs of the two pairs agree on the windings that die in both
handlebodies of the first pair, so its objects can be formed with the class of the second pair.
Then the morphisms of the exchanges of circles are one morphism between the objects of the two
pairs.  For the exchange of no circles it is the identification of the objects of one pair, and it
commutes with diffeomorphisms of the based surface.

## Main definitions

* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom`: the morphism.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_refl`: the exchange of no circles.
* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_comp_pairHom`: the morphisms are natural.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom exchangeHom
  IsExchangeClass
open BasedSurface
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {f : Flavour} {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {m : Fin E.k}

/-- **The morphism of exchanges** from a handlebody to itself is the identification, when three of
the families are a setting. -/
theorem CircleTheory.IsExchangeClass.exchangeHom_eq_vertexIso {K : CircleTheory f m C}
    {S : TupleSystem E}
    {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ : CircleFamily E} {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX : K.IsExchangeClass S S Q Q a₀ b₀ b₀ R) {a b b' : CircleFamily E}
    (h : R ![a, b, b'] ![0, 1, 2]) (hs : Q .minus ![a, b, b'] {0} {1, 2})
    (v w : CircleVertex m f S Q a₀ b₀) :
    hX.exchangeHom v w = (K.vertexIso hX.isSided_fst hX.references_fst v w).hom := by
  have hm := (hX.isExchanged h).choose
  have hs' := hX.isSided_fst.of_minus (f := f) hs
  have H := hX.isSided_fst.isSided hs'
  have Z : MarkedSurface E.Surface := .refl E.Surface
  obtain ⟨r⟩ : Nonempty (CirclePath S (hm.isDiagramFamily 0) (hm.isDiagramFamily 1)
    (hm.crosses 0 1 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S (hm.isDiagramFamily 0) (hm.isDiagramFamily 2)
    (hm.crosses 0 2 (by decide)) Z) := nonempty_pathDatum _ _
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, hm.isDiagramFamily 0, hm.isDiagramFamily 1,
    hm.crosses 0 1 (by decide), hX.related h 0, hX.related h 1,
    hX.isSided_fst.pair hs' (i := 0) (j := 1) (by decide) (by simp) (by simp), _, r⟩
  let t : CircleVertex m f S Q a₀ b₀ := ⟨a, b', hm.isDiagramFamily 0, hm.isDiagramFamily 2,
    hm.crosses 0 2 (by decide), hX.related h 0, hX.related h 2,
    hX.isSided_fst.pair hs' (i := 0) (j := 2) (by decide) (by simp) (by simp), _, q⟩
  have key : hX.exchangeHom u t = (K.vertexIso hX.isSided_fst hX.references_fst u t).hom :=
    (hX.exchangeHom_eq_turnHom h r q).trans ((K.turnHom_eq_upperHom _ H r q).trans
      ((K.isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper u q H hs').symm)
  rw [← hX.vertexIso_comp_exchangeHom v u, ← hX.exchangeHom_comp_vertexIso u t, key,
    K.vertexIso_comp, K.vertexIso_comp]

variable {F F' : BasedSurface} {D : PointedDiagram} {m' : Fin D.k}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hk : E.k = 1)
  (hk' : D.k = 1) (hd : F.IsReadOn (E.w m) d) (he : F'.IsReadOn (D.w m') e)

section Bodies

variable {P Q : BodyPair F} (h : P.IsExchange Q)

omit h [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hk' hd he in
/-- **Guarded circles of three handlebodies** are carried to those of their images. -/
theorem isGuardedFamily_pair (g : Diffeo F F') {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {N : ℕ}
    {c : Fin N → CircleFamily E} {c' : Fin N → CircleFamily D} {σ : Fin N → Fin 3}
    (hg : IsGuardedFamily χ m (exchangeSides d m P Q) 0 c σ) (hc' : ∀ a, IsDiagramFamily D (c' a))
    (hcc : ∀ a, (range fun k => range (pairMotion d e g ∘ c a k)) = range (range ∘ c' a)) :
    IsGuardedFamily (χ.comp (ContinuousMap.compAddMonoidHom'
      ((pairMotion d e g).toHomeomorph : C(E.Surface, D.Surface)))) m'
        (exchangeSides e m' (P.move g) (Q.move g)) 0 c' σ := by
  refine ⟨areFamilies_pair hd he g hg.areFamilies hc' hcc, fun a => ?_,
    .of_carried (d_eq_of_pairMotion d e hk hk' g) (pairMotion_basepoint hd he g) hg.isGuarded hcc⟩
  have key : ∀ i, AreEquivalentFamilies (E.w m) (exchangeSides d m P Q i) (c a) →
      AreEquivalentFamilies (D.w m') (exchangeSides e m' (P.move g) (Q.move g) i) (c' a) :=
    fun i h => by
      fin_cases i
      exacts [areEquivalentFamilies_pair hk hk' hd he g P.exists_lower h (hc' a) (hcc a),
        areEquivalentFamilies_pair hk hk' hd he g P.exists_upper h (hc' a) (hcc a),
        areEquivalentFamilies_pair hk hk' hd he g Q.exists_upper h (hc' a) (hcc a)]
  exact key _ (hg.joined a)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hk' hd he in
/-- **Circles of the three handlebodies** are carried to those of their images. -/
theorem isExchangeFamily_pair (g : Diffeo F F') {N : ℕ} {c : Fin N → CircleFamily E}
    {c' : Fin N → CircleFamily D} {σ : Fin N → Fin 3} (hc : IsExchangeFamily d m P Q c σ)
    (hc' : ∀ a, IsDiagramFamily D (c' a))
    (hcc : ∀ a, (range fun k => range (pairMotion d e g ∘ c a k)) = range (range ∘ c' a)) :
    IsExchangeFamily e m' (P.move g) (Q.move g) c' σ :=
  let ⟨_, hχ, hg⟩ := hc
  ⟨_, comp_mem_pairPairings hd he g hχ, isGuardedFamily_pair hk hk' hd he g hg hc' hcc⟩

omit h [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hk' hd he in
/-- The inverse diffeomorphism carries the system of the image of a pair back. -/
theorem isCarriedSystem_pair_symm (g : Diffeo F F') (P : BodyPair F) :
    IsCarriedSystem (pairMotion d e g).symm m' (pairTuples e m' (P.move g))
      (IsPairSetting e m' (P.move g)) (bodyCircles e m' (P.move g).lower)
      (bodyCircles e m' (P.move g).upper) m (pairTuples d m P) (IsPairSetting d m P)
      (bodyCircles d m P.lower) (bodyCircles d m P.upper) := by
  have h := isCarriedSystem_pair hk' hk he hd g.symm (P.move g)
  have hP : (P.move g).move g.symm = P := (bodyPairs.move_trans g g.symm P).symm.trans
    ((congrArg (bodyPairs.move · P) g.self_trans_symm).trans (bodyPairs.move_refl P))
  rwa [hP] at h

include hk hd h

/-- **The circles of the three handlebodies** are a class of exchanges of each theory. -/
theorem isExchangeClass_pair (K : CircleTheory f m C) : K.IsExchangeClass (pairTuples d m P)
    (pairTuples d m Q) (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower)
    (bodyCircles d m P.upper) (bodyCircles d m Q.upper) (IsExchangeFamily d m P Q) where
  toIsExchangeClass := isExchangeClass_isExchangeFamily hk hd h
  exchanged hc := K.exchanged_of ⟨hk, F, d, P, Q, hd, h, rfl, rfl, hc⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The windings that the circles of the first handlebody have in common with those of the two
second ones die in the second pair. -/
theorem inf_sup_circleSpan_le : circleSpan (bodyCircles d m P.lower) ⊓
    (circleSpan (bodyCircles d m P.upper) ⊔ circleSpan (bodyCircles d m Q.upper)) ≤
      circleSpan (bodyCircles d m Q.lower) ⊓ circleSpan (bodyCircles d m Q.upper) := by
  rintro L ⟨h₁, h₂⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 h₂
  refine ⟨h.lower_eq ▸ h₁,
    Submodule.add_mem _ ((hasExchangeSpan_exchangeSides hk hd h).span ⟨hx, ?_⟩) hy⟩
  exact Submodule.mem_sup.2 ⟨x + y, h₁, -y, Submodule.neg_mem _ hy, add_neg_cancel_right x y⟩

end Bodies

variable {P Q : SignedPair F} {P' Q' : SignedPair F'}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hd in
/-- The classes of two exchanged pairs have the same values on the windings that die in both
handlebodies of the first one. -/
theorem SignedPair.apply_signClass_exchange (h : signedPairs.Exchange P Q)
    {L : H1 E.Surface →ₗ[ℤ] ℤ} (hL : L ∈ circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) :
    L (P.signClass d) ≡ L (Q.signClass d) [ZMOD 2] := by
  have h' := h.2 (P.mem_sign hk hd hL)
  rw [Q.exists_sign.choose_spec] at h'
  exact h'.2.symm

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hd in
/-- **The classes of two exchanged pairs** agree on the windings that die in both handlebodies of
the first one. -/
theorem SignedPair.agreeOn_exchange (h : signedPairs.Exchange P Q) :
    AgreeOn (.refl _ E.Surface _) (circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) (P.signClass d) (Q.signClass d) := fun L hL =>
  (SignedPair.apply_signClass_exchange hk hd h hL).trans
    (congrArg (L · % 2) (pullback_id (Q.signClass d)).symm)

namespace SurfaceTheory

variable (T : SurfaceTheory f C)

/-- **The morphism of an exchange of pairs.** -/
def rightHom (h : signedPairs.Exchange P Q) (v : PairVertex d m f P.chern)
    (w : PairVertex d m f Q.chern) : T.pairObj P v ⟶ T.pairObj Q w :=
  T.carryHom (isSystemMap_pair hk hk hd hd (g := .refl F) (fun _ => rfl)
    (congrArg SignedPair.chern (signedPairs.move_of_isTrivial _
      (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) P)) (SignedPair.agreeOn_exchange hk hd h))
    (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v ≫
      (isExchangeClass_pair hk hd h.1 (T.on E m (Q.signClass d))).exchangeHom v
        (w.rename (congrArg (bodyCircles d m) h.1.lower_eq))

/-- It can be read with every vertex of the first pair. -/
theorem rightHom_eq (h : signedPairs.Exchange P Q)
    (M : IsSystemMap (.refl _ E.Surface _) m (P.signClass d) (pairTuples d m P.chern)
      (IsPairSetting d m P.chern) (bodyCircles d m P.chern.lower) (bodyCircles d m P.chern.upper) m
      (Q.signClass d) (pairTuples d m P.chern) (IsPairSetting d m P.chern)
      (bodyCircles d m P.chern.lower) (bodyCircles d m P.chern.upper))
    (v u : PairVertex d m f P.chern) (w : PairVertex d m f Q.chern) :
    T.rightHom hk hd h v w = T.carryHom M (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v u ≫
        (isExchangeClass_pair hk hd h.1 (T.on E m (Q.signClass d))).exchangeHom u
          (w.rename (congrArg (bodyCircles d m) h.1.lower_eq)) := by
  rw [← T.carryHom_comp_vertexIso M (isSidedClass_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) (isSidedClass_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) v v u, Category.assoc,
    (isExchangeClass_pair hk hd h.1 (T.on E m (Q.signClass d))).vertexIso_comp_exchangeHom]
  rfl

/-- **The exchange of no circles** is the identification of the objects of the pair. -/
theorem rightHom_refl (h : signedPairs.Exchange P P) (v w : PairVertex d m f P.chern) :
    T.rightHom hk hd h v w = (T.pairIso hk hd P v w).hom := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings P.chern hk (d := d)
  obtain ⟨a, b, b', hg⟩ := exists_isGuardedFamily (o := 0) (i := 1) (j := 2) hk
    hχ.choose_spec.2.apply_realClass (isSystem_exchangeSides P.chern P.chern hk hd) (by decide)
  have hX := isExchangeClass_pair hk hd h.1 (T.on E m (P.signClass d))
  have e : hX.exchangeHom v w = (T.pairIso hk hd P v w).hom := by
    refine hX.exchangeHom_eq_vertexIso ⟨χ, hχ, hg⟩ ⟨χ, hχ, hg.areFamilies, by simp,
      by rintro _ rfl; exact hg.joined 0, ?_, ?_⟩ v w
    · rintro _ (rfl | rfl)
      exacts [hg.joined 1, hg.joined 2]
    · convert hg.isGuarded using 1 <;> ext i <;> fin_cases i <;> simp
  have hg := Diffeo.isTrivial_of_apply_eq (.refl F) fun _ => rfl
  have hP := signedPairs.move_of_isTrivial _ hg P
  have e' := T.pairHom_of_isTrivial hk hd hg hP v v
  refine (congrArg₂ CategoryStruct.comp ((T.carryHom_congr _ _ _ _ _ _ (fun x => ?_) v v).trans e')
    e).trans ((T.on E m _).vertexIso_comp _ _ v v w)
  exact d.injective (apply_pairMotion (d := d) (e := d) (.refl F) x).symm

/-- **The morphisms of exchanges** of circles of pairs of handlebodies commute with diffeomorphisms
that carry the circles of one exchange to those of another one. -/
theorem exchangeHom_rename_comp_carryHom {P Q : BodyPair F} {P' Q' : BodyPair F'}
    (h : Q.lower = P.lower) (h' : Q'.lower = P'.lower) {g : Diffeo F F'} (hQ : Q.move g = Q')
    {κ : H1 E.Surface} {κ' : H1 D.Surface}
    {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    {R' : ∀ {N : ℕ}, (Fin N → CircleFamily D) → (Fin N → Fin 3) → Prop}
    (hX : (T.on E m κ).IsExchangeClass (pairTuples d m P) (pairTuples d m Q) (IsPairSetting d m P)
      (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
      (bodyCircles d m Q.upper) R)
    (hX' : (T.on D m' κ').IsExchangeClass (pairTuples e m' P') (pairTuples e m' Q')
      (IsPairSetting e m' P') (IsPairSetting e m' Q') (bodyCircles e m' P'.lower)
      (bodyCircles e m' P'.upper) (bodyCircles e m' Q'.upper) R')
    (hR : ∀ {c : Fin 3 → CircleFamily E} {c' : Fin 3 → CircleFamily D}, R c ![0, 1, 2] →
      (∀ a, IsDiagramFamily D (c' a)) →
      (∀ a, (range fun k => range (pairMotion d e g ∘ c a k)) = range (range ∘ c' a)) →
        R' c' ![0, 1, 2])
    (hκ : AgreeOn (pairMotion d e g) (circleSpan (bodyCircles d m P.lower) ⊓
      (circleSpan (bodyCircles d m P.upper) ⊔ circleSpan (bodyCircles d m Q.upper))) κ κ')
    (M : IsSystemMap (pairMotion d e g) m κ (pairTuples d m P) (IsPairSetting d m P)
      (bodyCircles d m P.lower) (bodyCircles d m P.upper) m' κ' (pairTuples e m' P')
      (IsPairSetting e m' P') (bodyCircles e m' P'.lower) (bodyCircles e m' P'.upper))
    (M' : IsSystemMap (pairMotion d e g) m κ (pairTuples d m Q) (IsPairSetting d m Q)
      (bodyCircles d m Q.lower) (bodyCircles d m Q.upper) m' κ' (pairTuples e m' Q')
      (IsPairSetting e m' Q') (bodyCircles e m' Q'.lower) (bodyCircles e m' Q'.upper))
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex e m' f P')
    (w' : PairVertex e m' f Q') :
    hX.exchangeHom v (w.rename (congrArg (bodyCircles d m) h)) ≫
      T.carryHom M' (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) w w' =
    T.carryHom M (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) v v' ≫
      hX'.exchangeHom v' (w'.rename (congrArg (bodyCircles e m') h')) := by
  subst hQ
  have M₂ := isCarriedSystem_pair_symm hk hk' hd he g Q
  have key : ∀ {a₀ a₀'} (e₁ : bodyCircles d m Q.lower = a₀)
      (e₂ : bodyCircles e m' (Q.move g).lower = a₀'),
      (∃ M₁ : IsSystemMap (pairMotion d e g) m κ (pairTuples d m Q) (IsPairSetting d m Q) a₀
        (bodyCircles d m Q.upper) m' κ' (pairTuples e m' (Q.move g)) (IsPairSetting e m' (Q.move g))
        a₀' (bodyCircles e m' (Q.move g).upper), ∀ hR hR',
          T.carryHom M₁ (isSidedClass_isPairSetting hk hd) hR (isSidedClass_isPairSetting hk' he)
            hR' (w.rename e₁) (w'.rename e₂) = T.carryHom M' (isSidedClass_isPairSetting hk hd)
              (hasReferences_isPairSetting hk hd) (isSidedClass_isPairSetting hk' he)
              (hasReferences_isPairSetting hk' he) w w') ∧
        IsCarriedSystem (pairMotion d e g).symm m' (pairTuples e m' (Q.move g))
          (IsPairSetting e m' (Q.move g)) a₀' (bodyCircles e m' (Q.move g).upper) m
          (pairTuples d m Q) (IsPairSetting d m Q) a₀ (bodyCircles d m Q.upper) := by
    rintro _ _ rfl rfl
    exact ⟨⟨M', fun _ _ => rfl⟩, M₂⟩
  obtain ⟨⟨M₁, e₁⟩, M₂⟩ := key (congrArg (bodyCircles d m) h) (congrArg (bodyCircles e m') h')
  rw [← e₁ hX.references_snd hX'.references_snd]
  refine T.exchangeHom_comp_carryHom M M₁ M₂ hX hX' (fun {a b c} hc => ?_) hκ v _ v' _
  have hf := (hX.isExchanged hc).choose
  exact hR hc (Fin.forall_fin_succ.2 ⟨isDiagramFamily_imageCircles _ hk hk' M.basepoint
      (hf.isDiagramFamily 0), Fin.forall_fin_two.2
        ⟨isDiagramFamily_imageCircles _ hk hk' M.basepoint (hf.isDiagramFamily 1),
          isDiagramFamily_imageCircles _ hk hk' M.basepoint (hf.isDiagramFamily 2)⟩⟩)
    (Fin.forall_fin_succ.2 ⟨range_imageCircles _ _,
      Fin.forall_fin_two.2 ⟨range_imageCircles _ _, range_imageCircles _ _⟩⟩)

/-- **The morphisms of exchanges** of circles of pairs of handlebodies commute with diffeomorphisms,
for any classes of degree one that agree. -/
theorem exchangeHom_comp_carryHom_pair {P Q : BodyPair F} {P' Q' : BodyPair F'} {g : Diffeo F F'}
    {Φ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hΦ : ∀ x, e (Φ x) = g (d x))
    (h : P.IsExchange Q) (h' : P'.IsExchange Q') (hP : P.move g = P') (hQ : Q.move g = Q')
    {κ : H1 E.Surface} {κ' : H1 D.Surface} (M : IsSystemMap Φ m κ (pairTuples d m P)
      (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) m' κ'
      (pairTuples e m' P') (IsPairSetting e m' P') (bodyCircles e m' P'.lower)
      (bodyCircles e m' P'.upper)) (M' : IsSystemMap Φ m κ (pairTuples d m Q) (IsPairSetting d m Q)
      (bodyCircles d m Q.lower) (bodyCircles d m Q.upper) m' κ' (pairTuples e m' Q')
      (IsPairSetting e m' Q') (bodyCircles e m' Q'.lower) (bodyCircles e m' Q'.upper))
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex e m' f P')
    (w' : PairVertex e m' f Q') :
    (isExchangeClass_pair hk hd h (T.on E m κ)).exchangeHom v
        (w.rename (congrArg (bodyCircles d m) h.lower_eq)) ≫
      T.carryHom M' (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) w w' =
    T.carryHom M (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) v v' ≫
      (isExchangeClass_pair hk' he h' (T.on D m' κ')).exchangeHom v'
        (w'.rename (congrArg (bodyCircles e m') h'.lower_eq)) := by
  obtain rfl : Φ = pairMotion d e g :=
    Diffeomorph.ext fun x => e.injective ((hΦ x).trans (apply_pairMotion g x).symm)
  subst hP
  exact T.exchangeHom_rename_comp_carryHom hk hk' hd he h.lower_eq h'.lower_eq hQ
    (isExchangeClass_pair hk hd h _) (isExchangeClass_pair hk' he h' _)
    (fun hc hc' hcc => hQ ▸ isExchangeFamily_pair hk hk' hd he g hc hc' hcc)
    (fun L hL => M'.agreeOn L (inf_sup_circleSpan_le hk hd h hL)) M M' v w v' w'

/-- **The morphisms of exchanges of pairs are natural.** -/
theorem rightHom_comp_pairHom {g : Diffeo F F'} (h : signedPairs.Exchange P Q)
    (h' : signedPairs.Exchange P' Q') (hP : P.move g = P') (hQ : Q.move g = Q')
    (v : PairVertex d m f P.chern) (w : PairVertex d m f Q.chern) (v' : PairVertex e m' f P'.chern)
    (w' : PairVertex e m' f Q'.chern) :
    T.rightHom hk hd h v w ≫ T.pairHom hk hk' hd he hQ w w' =
      T.pairHom hk hk' hd he hP v v' ≫ T.rightHom hk' he h' v' w' := by
  have hκ : AgreeOn (pairMotion d e g) (circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) (Q.signClass d) (Q'.signClass e) := fun L hL =>
    SignedPair.agreeOn_signClass hk hd hQ (apply_pairMotion g) L
      (inf_sup_circleSpan_le hk hd h.1 ⟨hL.1, Submodule.mem_sup_left hL.2⟩)
  have M := isSystemMap_pair hk hk' hd he (apply_pairMotion g) (congrArg SignedPair.chern hP) hκ
  have M' := isSystemMap_pair hk hk' hd he (apply_pairMotion g) (congrArg SignedPair.chern hP)
    (κ := P.signClass d) (κ' := Q'.signClass e) fun L hL =>
      (SignedPair.apply_signClass_exchange hk hd h hL).trans (hκ L hL)
  have e₁ := T.exchangeHom_comp_carryHom_pair hk hk' hd he (apply_pairMotion g) h.1 h'.1
    (congrArg SignedPair.chern hP) (congrArg SignedPair.chern hQ) M (isSystemMap_pair hk hk' hd he
      (apply_pairMotion g) (congrArg SignedPair.chern hQ)
        (SignedPair.agreeOn_signClass hk hd hQ (apply_pairMotion g))) v w v' w'
  rw [rightHom, Category.assoc, pairHom, e₁, ← Category.assoc,
    T.carryHom_comp _ M M' _ _ _ _ _ _ (fun _ => rfl), rightHom, ← Category.assoc, pairHom,
    T.carryHom_comp _ _ M' _ _ _ _ _ _ fun _ => rfl]

end SurfaceTheory

end RefinedNotions.SignedNaturality
