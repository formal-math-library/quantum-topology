/-
Composites of the morphisms of two exchanges of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairRights
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ComposedRights

/-!
# Composites of exchanges of pairs with signs

The morphism of an exchange of pairs with one more handle, over which a dual circle is exchanged for
the circle of the cut, is the composite of the old exchange and that of the dual circle, in both
orders.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_comp_rightHom`: two exchanges in a row;
* `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_bend_sum`,
  `RefinedNotions.SignedNaturality.SurfaceTheory.rightHom_bend_sum'`: the two orders.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom exchangeHom
  IsExchangeClass
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {f : Flavour} {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))]
  {F : BasedSurface} {E : PointedDiagram} {m : Fin E.k} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)

section Bodies

variable {P Q R : BodyPair F} (hPQ : P.IsExchange Q) (hQR : Q.IsExchange R) {n : ℕ}
  {x y z : Fin n → SimpleClosedCurve (𝓡 2) F}
  (hb : IsDoubleExchangeSystem P.lower P.upper Q.upper R.upper x y z)
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} (hχ : χ ∈ pairPairings d R)
include hk hd

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
variable (P Q R) in
/-- The circles of the four handlebodies are systems that are read by them. -/
theorem doubleSides_spec : (∀ i, MOV.IsSystem {E.w m} (doubleSides d m P Q R i)) ∧
    ∀ i, ((![P.lower, P.upper, Q.upper, R.upper] : Fin 4 → Body F) i).IsReadBy d
      (doubleSides d m P Q R i) := by
  have h₀ := bodyCircles_spec hk hd P.exists_lower
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  have h₃ := bodyCircles_spec hk hd R.exists_upper
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  exacts [h₀.1, h₁.1, h₂.1, h₃.1, h₀.2, h₁.2, h₂.2, h₃.2]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hPQ hQR hb hχ in
/-- **Guarded families of the four handlebodies** make a double exchange between the generators of
the three pairs. -/
theorem isDoubleExchange_doubleTuples {c : Fin 4 → CircleFamily E}
    (hg : IsGuardedFamily χ m (doubleSides d m P Q R) 0 c id) (f : Flavour) :
    IsDoubleExchange hg.areFamilies.multi m f {0} {1} {2} {3}
      fun i j => {x | x.1 ∈ doubleTuples d m P Q R j (c i) (c j)} := by
  obtain ⟨κ, hκ, hχ⟩ := hχ
  have := E.isOfType.compactSpace
  obtain rfl : n = E.d := by
    have := hb.fst.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  obtain ⟨hβ, hr⟩ := doubleSides_spec hk hd P Q R (m := m)
  have hspan := hb.hasDoubleExchangeSpan hd (hr 0) (hr 1) (hr 2) (hr 3) (hβ 0).isSmoothEmbedding
    (hβ 1).isSmoothEmbedding (hβ 2).isSmoothEmbedding (hβ 3).isSmoothEmbedding
  have H := hg.isDoubleExchange (i := 1) (j := 2) (l := 3) hk hχ.apply_realClass hβ
    (fun a₀ b₀ : CircleFamily E => hχ.isPairedSystem hk m a₀ b₀) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hspan f
  refine H.congr fun i hi j hj' => ?_
  have hij : i ≠ j := by
    rintro rfl
    rcases hj' with (hb | hb) | hb <;> exact absurd (hi.symm.trans hb) (by decide)
  have ha := hg.joined i
  have hb := hg.joined j
  have hcr := hg.areFamilies.crosses i j hij
  have hdi := hg.areFamilies.isDiagramFamily i
  have hdj := hg.areFamilies.isDiagramFamily j
  have hκ' := hQR.label_eq hκ
  obtain rfl : i = 0 := hi
  rcases hj' with (rfl | rfl) | rfl
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd (hPQ.label_eq hκ') hdi hdj hcr ha hb).symm
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd hκ' hdi hdj hcr (hPQ.lower_eq ▸ ha) hb).symm
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd hκ hdi hdj hcr ((hQR.lower_eq.trans hPQ.lower_eq) ▸ ha) hb).symm

omit hd [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Lower circles that join admissible circles of three upper handlebodies. -/
theorem exists_isGuardedFamily_of_isAdmissible {β : Fin 4 → CircleFamily E}
    (hχ : ∀ g, χ (realClass g) = 0) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    {c : Fin 3 → CircleFamily E} (hc : AreFamilies E c) (hadm : hc.multi.IsAdmissible)
    (h : ∀ i : Fin 3, AreEquivalentFamilies (E.w m) (β i.succ) (c i)) :
    ∃ a, IsGuardedFamily χ m β 0 ![a, c 0, c 1, c 2] id := by
  have hg : IsGuardedFamily χ m β 0 c Fin.succ := by
    refine ⟨hc, h, ?_⟩
    have e : Fin.succ ⁻¹' {(0 : Fin 4)} = ∅ :=
      eq_empty_of_forall_notMem fun a ha => Fin.succ_ne_zero a ha
    rw [e]
    exact hc.areGuarded hk hadm _
  obtain ⟨F₀, hF₀⟩ := Isotopy.exists_cutFamily_of_circles (hβ 0).isSmoothEmbedding (hβ 0).disjoint
  have := neBot_woundFamilies (hβ 0) hF₀
  obtain ⟨a, ha⟩ := (hg.eventually_snoc hk hχ (hβ 0) F₀).exists
  refine ⟨a, ?_⟩
  have h := ha.comp (e := ![3, 0, 1, 2]) (by decide) (by norm_num)
  convert h using 1 <;> funext i <;> fin_cases i <;> rfl

include hPQ hQR hb in
/-- **Two exchanges of circles of pairs in a row** are one exchange, when the product of the top
generators is the top generator. -/
theorem exchangeHom_comp_pair (K : CircleTheory f m C) (hPR : P.IsExchange R)
    (ht : K.HasTopTriple d P.upper Q.upper R.upper) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (u : PairVertex d m f R) :
    (isExchangeClass_pair hk hd hPQ K).exchangeHom v
        (w.rename (congrArg (bodyCircles d m) hPQ.lower_eq)) ≫
      (isExchangeClass_pair hk hd hQR K).exchangeHom w
        (u.rename (congrArg (bodyCircles d m) hQR.lower_eq)) =
    (isExchangeClass_pair hk hd hPR K).exchangeHom v
      (u.rename (congrArg (bodyCircles d m) hPR.lower_eq)) := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings R hk (d := d)
  obtain ⟨c, hc, hadm, h₁, h₂, h₃, _, ht⟩ := ht
  obtain ⟨hβ, hr⟩ := doubleSides_spec hk hd P Q R (m := m)
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  obtain ⟨a, hg⟩ := exists_isGuardedFamily_of_isAdmissible hk hχ.choose_spec.2.apply_realClass hβ hc
    hadm (Fin.forall_fin_succ.2
      ⟨(hr 1).areEquivalentFamilies h₁ hd (hβ 1).isSmoothEmbedding (hsm 0), Fin.forall_fin_two.2
        ⟨(hr 2).areEquivalentFamilies h₂ hd (hβ 2).isSmoothEmbedding (hsm 1),
          (hr 3).areEquivalentFamilies h₃ hd (hβ 3).isSmoothEmbedding (hsm 2)⟩⟩)
  have key : ∀ {a₀} (e : bodyCircles d m Q.lower = a₀),
      ∃ hX : K.IsExchangeClass (pairTuples d m Q) (pairTuples d m R) (IsPairSetting d m Q)
        (IsPairSetting d m R) a₀ (bodyCircles d m Q.upper) (bodyCircles d m R.upper)
        (IsExchangeFamily d m Q R),
        hX.exchangeHom (w.rename e) (u.rename ((congrArg (bodyCircles d m) hQR.lower_eq).trans e)) =
          (isExchangeClass_pair hk hd hQR K).exchangeHom w
            (u.rename (congrArg (bodyCircles d m) hQR.lower_eq)) := by
    rintro _ rfl
    exact ⟨_, rfl⟩
  obtain ⟨hX, e⟩ := key (congrArg (bodyCircles d m) hPQ.lower_eq)
  have ec : ![c 0, c 1, c 2] = c :=
    funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
  rw [← e]
  refine CircleTheory.exchangeHom_comp (isExchangeClass_pair hk hd hPQ K) hX
    (isExchangeClass_pair hk hd hPR K) hg.areFamilies
    ⟨χ, hQR.pairPairings_subset hχ, hg.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide)⟩ ⟨χ, hχ, ?_⟩
    ⟨χ, hχ, hg.triple (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) rfl (by decide)
      (by decide)⟩ (isDoubleExchange_doubleTuples hk hd hPQ hQR hb hχ hg f) (ec ▸ ht) v _ _
  rw [exchangeSides, hPQ.lower_eq]
  exact hg.triple (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide) rfl (by decide)
    (by decide)

end Bodies

namespace SurfaceTheory

variable (T : SurfaceTheory f C)

/-- **Two exchanges of pairs in a row** are one exchange, when the product of the top generators is
the top generator. -/
theorem rightHom_comp_rightHom {P Q R : SignedPair F} (hPQ : signedPairs.Exchange P Q)
    (hQR : signedPairs.Exchange Q R) (hPR : signedPairs.Exchange P R) {n : ℕ}
    {x y z : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hb : IsDoubleExchangeSystem P.chern.lower P.chern.upper Q.chern.upper R.chern.upper x y z)
    (ht : (T.on E m (R.signClass d)).HasTopTriple d P.chern.upper Q.chern.upper R.chern.upper)
    (v : PairVertex d m f P.chern) (w : PairVertex d m f Q.chern) (u : PairVertex d m f R.chern) :
    T.rightHom hk hd hPQ v w ≫ T.rightHom hk hd hQR w u = T.rightHom hk hd hPR v u := by
  have hid : ∀ x, d ((.refl _ E.Surface _ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) x) =
      (Diffeo.refl F) (d x) := fun _ => rfl
  have hmv : ∀ P : BodyPair F, P.move (.refl F) = P :=
    bodyPairs.move_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl)
  have hκ := SignedPair.agreeOn_exchange hk hd hQR (m := m)
  have M := isSystemMap_pair hk hk hd hd hid (hmv P.chern) (κ := Q.signClass d)
    (κ' := R.signClass d) fun L hL =>
      hκ L (inf_sup_circleSpan_le hk hd hPQ.1 ⟨hL.1, Submodule.mem_sup_left hL.2⟩)
  have M' := isSystemMap_pair hk hk hd hd hid (hmv P.chern)
    (SignedPair.agreeOn_exchange hk hd hPR (m := m))
  have e := T.exchangeHom_comp_carryHom_pair hk hk hd hd hid hPQ.1 hPQ.1 (hmv _) (hmv _) M
    (isSystemMap_pair hk hk hd hd hid (hmv Q.chern) hκ) v w v w
  have e' := exchangeHom_comp_pair hk hd hPQ.1 hQR.1 hb (T.on E m (R.signClass d)) hPR.1 ht v w u
  rw [rightHom, rightHom, Category.assoc, reassoc_of% e, ← Category.assoc,
    T.carryHom_comp _ M M' _ _ _ _ _ _ (fun _ => rfl), e']
  rfl

open SignedPair

variable {K : Cut F} (e : K.Dual) {P Q : SignedPair K.base} (h : signedPairs.Exchange P Q)

/-- **The exchange of a dual circle** after another one. -/
theorem rightHom_bend_sum (v : PairVertex d m f (bend K e P).chern)
    (w : PairVertex d m f (bend K e Q).chern) (u : PairVertex d m f (sum K Q).chern) :
    T.rightHom hk hd (signedPairs.exchange_bend_sum K e h) v u =
      T.rightHom hk hd (signedPairs.exchange_bend K e h) v w ≫
        T.rightHom hk hd (signedPairs.exchange_bend_sum K e (signedPairs.exchange_refl Q)) w u := by
  obtain ⟨n, x, y, hb⟩ := h.1.exists_system
  obtain ⟨c, c', c'', hc⟩ := (hb.exists_double_handle P.chern.normal_lower e).1
  exact (T.rightHom_comp_rightHom hk hd _ _ _ hc ((T.on E m _).hasTopTriple hk hd hb e).1 v w
    u).symm

/-- **The exchange of a dual circle** before another one. -/
theorem rightHom_bend_sum' (v : PairVertex d m f (bend K e P).chern)
    (w : PairVertex d m f (sum K P).chern) (u : PairVertex d m f (sum K Q).chern) :
    T.rightHom hk hd (signedPairs.exchange_bend_sum K e h) v u =
      T.rightHom hk hd (signedPairs.exchange_bend_sum K e (signedPairs.exchange_refl P)) v w ≫
        T.rightHom hk hd (signedPairs.exchange_sum K h) w u := by
  obtain ⟨n, x, y, hb⟩ := h.1.exists_system
  obtain ⟨c, c', c'', hc⟩ := (hb.exists_double_handle P.chern.normal_lower e).2
  exact (T.rightHom_comp_rightHom hk hd _ _ _ hc ((T.on E m _).hasTopTriple hk hd hb e).2 v w
    u).symm

end SurfaceTheory

end RefinedNotions.SignedNaturality
