import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscCoordinate
import Mathlib.RingTheory.Nakayama

/-!
# Coordinates less their values on punctured discs

On a disc around moving points of a curve, punctured at one of them, a coordinate less its value at
this point is invertible, as soon as it takes other values at the points of the disc away from it.
For the coordinate less its value generates the ideal of the graph of the point near the graph, and
away from the graph it has no zeros on the disc, as every closed point of the disc lies on the graph
of one of its points.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.graphValue`: values at the graph of a point.

## Main results

* `SatakeTheory.isUnit_curveValue_sub`: the coordinate less its value is invertible.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

/-- A function that generates the ideal of a section modulo its square is invertible off the
section, when other sections at which it vanishes meet this one. -/
theorem isUnit_of_separated {R B S F P : Type*} [CommRing R] [CommRing B] [CommRing S] [CommRing F]
    {v : P → B →+* R} {w : B →+* R} {σ : B →+* S} {ψ : S →+* F} {e : B} {Q : Prop}
    (hv : ∀ p, Function.Surjective (v p)) (hfg : (RingHom.ker w).FG)
    (hsq : RingHom.ker w ≤ Ideal.span {e} ⊔ RingHom.ker w ^ 2)
    (hmax : ∀ m : Ideal S, m.IsMaximal → ∃ p, RingHom.ker (v p) ≤ m.comap σ)
    (hsep : ∀ p (m : Ideal R), m.IsPrime → v p e ∈ m → Q ∧ ∀ b, v p b - w b ∈ m)
    (hQ : Q → ∀ m : Ideal F, m.IsMaximal → ∃ b ∈ RingHom.ker w, ψ (σ b) ∉ m) :
    IsUnit (ψ (σ e)) := by
  have key : ∀ m : Ideal S, m.IsMaximal → σ e ∈ m → Q ∧ ∀ b, σ b ∈ m → w b = 1 → False := by
    intro m hm he
    obtain ⟨p, hp⟩ := hmax m hm
    have hmem : ∀ b, σ b ∈ m → v p b ∈ (m.comap σ).map (v p) := fun b hb =>
      Ideal.mem_map_of_mem _ hb
    have hprime : ((m.comap σ).map (v p)).IsPrime :=
      Ideal.map_isPrime_of_surjective (hv p) hp
    obtain ⟨hq, hb⟩ := hsep p _ hprime (hmem e he)
    refine ⟨hq, fun b h h1 => hprime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := sub_mem (hmem b h) (hb b)
    rwa [sub_sub_cancel, h1] at this
  by_contra h
  obtain ⟨n, hn, hen⟩ := exists_max_ideal_of_mem_nonunits h
  obtain ⟨m, hm, hem⟩ := exists_max_ideal_of_mem_nonunits fun he : IsUnit (σ e) => h (he.map ψ)
  obtain ⟨f, hf, hfn⟩ := hQ (key m hm hem).1 n hn
  -- near the section the function generates its ideal
  obtain ⟨r, hr, hrw⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl
    (by rwa [smul_eq_mul, ← pow_two])
  have hr1 : w r = 1 := by rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hrw (Submodule.smul_mem_pointwise_smul f r _ hf))
  have hrn : ψ (σ r) ∈ n := by
    refine (hn.isPrime.mem_or_mem (?_ : ψ (σ r) * ψ (σ f) ∈ n)).resolve_right hfn
    rw [← map_mul, ← map_mul, ← smul_eq_mul r f, ← hc, map_mul, map_mul]
    exact n.mul_mem_left _ hen
  -- away from the section it has no zeros
  have htop : Ideal.span {σ e, σ r} = ⊤ := by
    by_contra hne
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ hne
    rw [Ideal.span_le] at hle
    exact (key m' hm' (hle (by simp))).2 r (hle (by simp)) hr1
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (htop.ge (Submodule.mem_top (x := (1 : S))))
  refine hn.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← map_one ψ, ← hab, map_add, map_mul, map_mul]
  exact add_mem (n.mul_mem_left _ hen) (n.mul_mem_left _ hrn)

/-- A function read on an affine scheme is invertible at the points in its basic open. -/
theorem mem_basicOpen_iff_notMem {A : CommRingCat.{u}} {Y : Scheme.{u}} {i : Spec A ⟶ Y}
    {W : Y.Opens} (hW : ⊤ ≤ i ⁻¹ᵁ W) (b : Γ(Y, W)) (s : Spec A) :
    i s ∈ Y.basicOpen b ↔ (i.appLE W ⊤ hW ≫ (Scheme.ΓSpecIso A).hom).hom b ∉ s.asIdeal := by
  have h : i s ∈ Y.basicOpen b ↔ s ∈ (Spec A).basicOpen (i.appLE W ⊤ hW b) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, top_inf_eq,
      ← Scheme.preimage_basicOpen]
    rfl
  rw [h, basicOpen_eq_of_affine']
  rfl

section Graph

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  (q : testScheme R ⟶ X)

/-- The graph of a point over an algebra. -/
abbrev pointGraph : (testScheme R).left ⟶ pullback X.hom (testScheme R).hom :=
  pullback.lift q.left (𝟙 _) ((Over.w q).trans (Category.id_comp _).symm)

/-- The value of a function on the product at the graph of a point. -/
def graphValue {W : (pullback X.hom (testScheme R).hom).Opens} (h : ⊤ ≤ pointGraph q ⁻¹ᵁ W) :
    Γ(pullback X.hom (testScheme R).hom, W) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp ((pointGraph q).appLE W ⊤ h).hom

theorem le_preimage_pointGraph {V : X.left.Opens} (h : ⊤ ≤ q.left ⁻¹ᵁ V) :
    ⊤ ≤ pointGraph q ⁻¹ᵁ (pullback.fst X.hom (testScheme R).hom ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, pullback.lift_fst]
  exact h

/-- Functions on the curve. -/
theorem graphValue_fst {V : X.left.Opens} (h : ⊤ ≤ q.left ⁻¹ᵁ V) (a : Γ(X.left, V)) :
    graphValue q (le_preimage_pointGraph q h)
      ((pullback.fst X.hom (testScheme R).hom).app V a) = curveValue q h a := by
  have h₁ : (pullback.fst X.hom (testScheme R).hom).app V ≫
      (pointGraph q).appLE _ ⊤ (le_preimage_pointGraph q h) = q.left.appLE V ⊤ h := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, pullback.lift_fst]
  exact congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (φ.hom a)) h₁

/-- Functions of the parameters. -/
theorem graphValue_snd {W : (pullback X.hom (testScheme R).hom).Opens}
    (h : ⊤ ≤ pointGraph q ⁻¹ᵁ W) (r : R) :
    graphValue q h ((pullback.snd X.hom (testScheme R).hom).appLE ⊤ W le_top
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = r := by
  have h₁ : (pullback.snd X.hom (testScheme R).hom).appLE ⊤ W le_top ≫
      (pointGraph q).appLE W ⊤ h = 𝟙 _ := by
    refine (Scheme.Hom.appLE_comp_appLE ..).trans ?_
    have h₀ : ∀ (f : (testScheme R).left ⟶ (testScheme R).left) (_ : f = 𝟙 _) (h : ⊤ ≤ f ⁻¹ᵁ ⊤),
        f.appLE ⊤ ⊤ h = 𝟙 _ := by
      rintro _ rfl _
      exact (Category.id_comp _).trans ((testScheme R).left.presheaf.map_id _)
    exact h₀ _ (pullback.lift_snd _ _ _) _
  refine (congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (φ.hom
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))) h₁).trans ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id r

/-- The functions that vanish on the graph. -/
theorem ker_graphValue [IsSeparated X.hom] (W : (pullback X.hom (testScheme R).hom).affineOpens)
    (h : ⊤ ≤ pointGraph q ⁻¹ᵁ W.1) :
    RingHom.ker (graphValue q h) = (pointGraph q).ker.ideal W := by
  have := isClosedImmersion_graph q
  rw [Scheme.Hom.ker_apply]
  have h₁ : Function.Bijective ((testScheme R).left.presheaf.map (homOfLE h).op).hom := by
    have : IsIso (homOfLE h) := ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have : IsIso ((testScheme R).left.presheaf.map (homOfLE h).op) := inferInstance
    exact ConcreteCategory.bijective_of_isIso ((testScheme R).left.presheaf.map (homOfLE h).op)
  have h₂ : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  exact (RingHom.ker_comp_of_injective _ h₂.1).trans (RingHom.ker_comp_of_injective _ h₁.1)

/-- The points of the graph in an affine open are the common zeros of these functions. -/
theorem mem_range_pointGraph_iff [IsSeparated X.hom]
    (W : (pullback X.hom (testScheme R).hom).affineOpens)
    (h : ⊤ ≤ pointGraph q ⁻¹ᵁ W.1) {y : ↑(pullback X.hom (testScheme R).hom)} (hy : y ∈ W.1) :
    y ∈ Set.range (pointGraph q) ↔ ∀ b ∈ RingHom.ker (graphValue q h),
      y ∉ (pullback X.hom (testScheme R).hom).basicOpen b := by
  have := isClosedImmersion_graph q
  have h₁ : y ∈ Set.range (pointGraph q) ↔ y ∈ (pointGraph q).ker.support := by
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker]
    exact Iff.of_eq
      (congrArg (y ∈ ·) (pointGraph q).isClosedEmbedding.isClosed_range.closure_eq.symm)
  rw [h₁, Scheme.IdealSheafData.mem_support_iff_of_mem hy, Scheme.mem_zeroLocus_iff,
    ker_graphValue]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open ClassicalLanglands.CurveBridge in
/-- A coordinate less its value at a point generates the ideal of the graph modulo its square. -/
theorem ker_graphValue_le_span_sup_sq {V : X.left.Opens} (hVa : IsAffineOpen V)
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t) :
    RingHom.ker (graphValue q (le_preimage_pointGraph q hq)) ≤
      Ideal.span {(pullback.fst X.hom (testScheme R).hom).app V t -
        (pullback.snd X.hom (testScheme R).hom).appLE ⊤ _ le_top
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (curveValue q hq t))} ⊔
        RingHom.ker (graphValue q (le_preimage_pointGraph q hq)) ^ 2 := by
  have key := le_span_sup_sq (κ := constants X.hom V) (κ' := algebraMap k R)
    (α := ((pullback.fst X.hom (testScheme R).hom).app V).hom)
    (β := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (pullback.snd X.hom (testScheme R).hom).appLE ⊤ _ le_top).hom)
    (σ := RingHom.id _) (π := graphValue q (le_preimage_pointGraph q hq)) (t := t) ?_ ?_ ?_ ?_ ?_
  · have e := graphValue_fst q hq t
    rw [RingHom.id_apply, RingHom.id_apply] at key
    exact e ▸ key
  · have h₁ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))
    have h₂ : (X.hom.appTop ≫ X.left.presheaf.map (homOfLE le_top).op) ≫
        (pullback.fst X.hom (testScheme R).hom).app V =
          (testScheme R).hom.appTop ≫
            (pullback.snd X.hom (testScheme R).hom).appLE ⊤ _ le_top := by
      simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_map, pullback.condition]
      exact (Scheme.Hom.appLE_comp_appLE ..).symm
    refine RingHom.ext fun c => ?_
    refine (ConcreteCategory.congr_hom h₂ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)).trans ?_
    exact congrArg ((pullback.snd X.hom (testScheme R).hom).appLE ⊤ _ le_top)
      (ConcreteCategory.congr_hom h₁ c).symm
  · intro Q _ φ ψ h₁ h₂
    refine ringHom_ext_product hVa (RingHom.congr_fun h₁) fun r => ?_
    have := RingHom.congr_fun h₂ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r)
    have hr : (Scheme.ΓSpecIso (CommRingCat.of R)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r) = r :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _
    simp only [RingHom.comp_apply, CommRingCat.hom_comp] at this
    rwa [hr] at this
  · exact fun r => graphValue_snd q _ r
  · exact fun s => ⟨s, by simp⟩
  · exact fun Q _ _ d hd hk h0 => ht.eq_zero hd hk h0

end Graph

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A coordinate less its value at a point is invertible on a disc** that is punctured at this
point, when it takes other values at the points of the disc away from it. -/
theorem isUnit_curveValue_sub (D : PuncturedDiscData X) {V : X.left.Opens} (hVa : IsAffineOpen V)
    (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    {q : testScheme D.algebra ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    (hsep : ∀ p (hp : p ∈ D.points) (m : Ideal D.algebra) [m.IsPrime],
      curveValue p (hV p hp) t - curveValue q hq t ∈ m →
        q ∈ D.punctured ∧ ∀ a, curveValue p (hV p hp) a - curveValue q hq a ∈ m) :
    IsUnit (curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) t -
      D.baseHom (curveValue q hq t)) := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq D
  have hW := hi.top_le_preimage _ (support_graphsIdeal_subset hV)
  have : IsAffineHom (pullback.fst X.hom (testScheme D.algebra).hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  let W : (pullback X.hom (testScheme D.algebra).hom).affineOpens :=
    ⟨pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V, hVa.preimage _⟩
  rw [← productToDisc_fst hi e (le_preimage_discCurvePoint hV) hW t, ← productToDisc_snd hi hW,
    ← map_sub]
  refine isUnit_of_separated (P := {p // p ∈ D.points})
    (v := fun p => graphValue p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2)))
    (w := graphValue q (le_preimage_pointGraph q hq))
    (σ := (i.appLE W.1 ⊤ hW ≫ (Scheme.ΓSpecIso (discRing D.tuple)).hom).hom)
    (ψ := (toPuncturedAt D.tuple D.puncturedLabels).hom) (Q := q ∈ D.punctured)
    (fun p r => ⟨_, graphValue_snd _ _ r⟩) ?_ (ker_graphValue_le_span_sup_sq q hVa hq ht) ?_ ?_ ?_
  · have := isClosedImmersion_graph q
    rw [ker_graphValue q W]
    exact fg_ideal_ker_section (pullback.snd X.hom (testScheme D.algebra).hom) _
      (pullback.lift_snd _ _ _) W
  · -- the closed points of the disc lie on the graphs
    intro m hm
    let s : Spec (discRing D.tuple) := ⟨m, hm.isPrime⟩
    have hs : i s ∈ (graphsIdeal D.tuple).support := by
      by_contra h
      have h' : s ∈ i ⁻¹ᵁ (graphsIdeal D.tuple).support.compl := h
      rw [hi.preimage_compl_support] at h'
      refine h' fun r hr => ?_
      by_contra hrm
      obtain ⟨a, c, hc, hac⟩ := hm.exists_inv hrm
      refine hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ?_)
      rw [show c = 1 + -(a * r) by rw [← hac]; ring]
      exact isUnit_one_add_of_mem_discKer (neg_mem (Ideal.mul_mem_left _ _ hr))
    rw [← SetLike.mem_coe, support_graphsIdeal] at hs
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hs
    refine ⟨p, fun b hb => ?_⟩
    have h := (mem_range_pointGraph_iff p.1 W (le_preimage_pointGraph p.1 (hV p.1 p.2))
      (hW (trivial : s ∈ (⊤ : (Spec (discRing D.tuple)).Opens)))).1 hp b hb
    rw [mem_basicOpen_iff_notMem hW, not_not] at h
    exact h
  · rintro p m hm hpm
    have h₁ := graphValue_fst p.1 (hV p.1 p.2) t
    have h₂ := graphValue_snd p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2)) (curveValue q hq t)
    obtain ⟨hqD, ha⟩ := hsep p.1 p.2 m (by
      rw [map_sub] at hpm
      exact h₁ ▸ h₂ ▸ hpm)
    refine ⟨hqD, fun b => ?_⟩
    have h := ringHom_ext_product (S := testScheme D.algebra) hVa
      (φ := (Ideal.Quotient.mk m).comp (graphValue p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2))))
      (ψ := (Ideal.Quotient.mk m).comp (graphValue q (le_preimage_pointGraph q hq)))
      (fun a => ?_) fun r => ?_
    · exact Ideal.Quotient.eq.1 (RingHom.congr_fun h b)
    · refine Ideal.Quotient.eq.2 ?_
      rw [graphValue_fst, graphValue_fst]
      exact ha a
    · obtain ⟨r, rfl⟩ : ∃ r', (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv r' = r :=
        ⟨_, ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _⟩
      exact congrArg (Ideal.Quotient.mk m)
        ((graphValue_snd p.1 _ r).trans (graphValue_snd q _ r).symm)
  · -- the graph of the punctured point is missing
    intro hqD m hm
    have hU := hi.isAffineOpen_puncturedAt D.puncturedLabels
    let s : Spec (discRing D.tuple) :=
      Spec.map (toPuncturedAt D.tuple D.puncturedLabels) ⟨m, hm.isPrime⟩
    have hs : s ∈ puncturedAt D.tuple D.puncturedLabels := by
      have h : hU.fromSpec = Spec.map (toPuncturedAt D.tuple D.puncturedLabels) := by
        refine ((isAffineOpen_top (Spec (discRing D.tuple))).map_fromSpec hU
          (homOfLE le_top).op).symm.trans ?_
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
        exact (Spec.map_comp _ _).symm
      exact hU.opensRange_fromSpec.le ⟨⟨m, hm.isPrime⟩, congrArg (fun f => f ⟨m, hm.isPrime⟩) h⟩
    have := Fintype.ofFinite D.puncturedLabels
    have hr := hi.preimage_graphsComplementOpens
      (Subtype.val : D.puncturedLabels → {p // p ∈ D.points})
    rw [Subtype.range_val] at hr
    by_contra hb
    refine (mem_graphsComplementOpens _ _).1 (hr.ge hs) ⟨⟨q, D.punctured_subset hqD⟩, hqD⟩
      ((mem_range_pointGraph_iff q W (le_preimage_pointGraph q hq)
        (hW (trivial : s ∈ (⊤ : (Spec (discRing D.tuple)).Opens)))).2 fun b hbw hbs => ?_)
    exact hb ⟨b, hbw, (mem_basicOpen_iff_notMem hW b s).1 hbs⟩

end SatakeTheory
