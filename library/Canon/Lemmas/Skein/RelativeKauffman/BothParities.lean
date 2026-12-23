/-
The theorem on the Birman–Murakami–Wenzl algebra fails when the bands may have half twists of both
parities.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.FramingRelation
import Canon.Lemmas.FurtherNotions.TransverseEnds.Quadruples
import Canon.Lemmas.FurtherNotions.TransverseEnds.Signs
import Canon.Lemmas.Skein.Kink.Mirror
import Canon.Lemmas.Skein.RelKauffman.StackBand
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Main
import Canon.Lemmas.Skein.RelativeKauffman.TrivialComponent

/-!
# Relative Kauffman skein modules with bands of both parities

The theorem of Birman–Wenzl, J. Murakami and Morton–Traczyk gives the rank `(2n - 1)!!` of the
relative Kauffman skein module of the cylinder `D² × I` with `2n` framed points on its lateral
surface.  It is a theorem on the bands which respect the directions of the framed points, that is,
which have half twists of one parity.  For the module of all relative framed links
(`Skein.IsRelLink`), whose bands run through the framed points in either direction, it is false.
Over two framed points this module is the product of the modules for the two choices of directions,
for every manifold, and in the cylinder it has rank two: a band with an even and a band with an odd
number of half twists.

## Main results

* `Skein.BothParities.exists_linearEquiv_kauffman_prod`: over two framed points the module of all
  relative framed links is the product of the modules for the two choices of directions.
* `Skein.BothParities.exists_basis_cylinder`: over two framed points of the cylinder it has a basis
  of two links.
* `Skein.BothParities.not_forall_nonempty_basis_cylinder`: the rank formula fails for the wider module of all relative
  framed links.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A strip which is a lengthwise piece of a rectangle of a family stays one when it is seen in
another picture, run through backwards or upside down. -/
theorem IsArcCrossStrip.of_sign_eq {X : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → X}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → X} {σ τ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) {u v : ℝ} (hu : |u| = 1) (hv : |v| = 1)
    (hτ : ∀ t s, ψ (τ (t, s)) = φ (σ (u * t, v * s))) : IsArcCrossStrip a ψ τ := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  have mem : ∀ {w r x : ℝ}, |w| = 1 → x ∈ Icc (-r) r → w * x ∈ Icc (-r) r := fun hw hx =>
    abs_le.1 (by rw [abs_mul, hw, one_mul]; exact abs_le.2 hx)
  refine ⟨j, t₀, c * u, e * v, mul_ne_zero hc fun h0 => by simp [h0] at hu,
    by rw [abs_mul, he, hv, one_mul], fun t ht s hs => ?_⟩
  rw [hτ, mul_assoc, mul_assoc]
  exact h _ (mem hu ht) _ (mem hv hs)

namespace BothParities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W}

/-! ### Framed points run through backwards

The bands of a relative framed link run through the framed points in either direction, so that the
directions of the framed points do not matter. -/

section Signs

variable {k : ℕ} {ξ : Fin k → ℝ → W} {δ : Fin k → ℝ}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Framed points of which some are run through backwards twice. -/
theorem sign_sign (hδ : ∀ i, |δ i| = 1) : (fun i t => ξ i (δ i * (δ i * t))) = ξ := by
  ext i t
  rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ i), one_mul]

/-- The directions of the framed points do not matter for the bands of a relative framed link. -/
theorem isRelBandSystem_sign_iff (hδ : ∀ i, |δ i| = 1) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} :
    IsRelBandSystem I N (fun i t => ξ i (δ i * t)) b a ↔ IsRelBandSystem I N ξ b a := by
  have key : ∀ {ζ : Fin k → ℝ → W}, IsRelBandSystem I N (fun i t => ζ i (δ i * t)) b a →
      IsRelBandSystem I N ζ b a := fun ⟨⟨δ', hδ', hp⟩, ht⟩ =>
    ⟨⟨fun i => δ i * δ' i, fun i => by rw [abs_mul, hδ, hδ', one_mul],
      by simpa only [mul_assoc] using hp⟩, ht⟩
  exact ⟨key, fun h => key (by rwa [sign_sign hδ])⟩

/-- The directions of the framed points do not matter for relative framed links. -/
theorem isRelLink_sign_iff (hδ : ∀ i, |δ i| = 1) {L : Set W} :
    IsRelLink I N (fun i t => ξ i (δ i * t)) L ↔ IsRelLink I N ξ L := by
  simp only [IsRelLink, isRelBandSystem_sign_iff hδ]

/-- The directions of the framed points do not matter for isotopies. -/
theorem relBandIsotopic_sign_iff (hδ : ∀ i, |δ i| = 1) {L L' : Set W} :
    RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L L' ↔ RelBandIsotopic I N ξ L L' := by
  simp only [RelBandIsotopic, isRelBandSystem_sign_iff hδ]

/-- The directions of the framed points do not matter for Kauffman quadruples. -/
theorem isRelKauffmanQuadruple_sign_iff (hδ : ∀ i, |δ i| = 1) {Lp Lm L0 Li : Set W} :
    IsRelKauffmanQuadruple o N (fun i t => ξ i (δ i * t)) Lp Lm L0 Li ↔
      IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li := by
  simp only [IsRelKauffmanQuadruple, isRelLink_sign_iff hδ, isRelBandSystem_sign_iff hδ]

/-- The directions of the framed points do not matter for twists of the framing. -/
theorem isRelFramingTwist_sign_iff (hδ : ∀ i, |δ i| = 1) {L L' : Set W} :
    IsRelFramingTwist o N (fun i t => ξ i (δ i * t)) L L' ↔ IsRelFramingTwist o N ξ L L' := by
  simp only [IsRelFramingTwist, isRelLink_sign_iff hδ, isRelBandSystem_sign_iff hδ]

end Signs

/-! ### The parity of the links of a relation -/

variable {ξ : Fin 2 → ℝ → W}

/-- Two framed points: if two links respect some common directions, then they have the same parity
of half twists, so that both respect the given directions or none does. -/
theorem isDirectedRelLink_iff_of_sign (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (hL : IsRelLink I N ξ L) (hL' : IsRelLink I N ξ L')
    (h : ∃ δ : Fin 2 → ℝ, (∀ i, |δ i| = 1) ∧ Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L ∧
      Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L') :
    IsDirectedRelLink I N ξ L ↔ IsDirectedRelLink I N ξ L' := by
  obtain ⟨δ, hδ, h⟩ := h
  rcases EitherWay.redirect_cases hδ
    (p := fun ζ => Directed.IsRelLink I N ζ L ∧ Directed.IsRelLink I N ζ L')
    (fun ζ h => ⟨h.1.comp_neg, h.2.comp_neg⟩) h with h | h
  · exact ⟨fun _ => ⟨hL', h.2⟩, fun _ => ⟨hL, h.1⟩⟩
  · exact ⟨fun h' => absurd h.1 (EitherWay.not_isRelLink_turned hξ h'.2),
      fun h' => absurd h.2 (EitherWay.not_isRelLink_turned hξ h'.2)⟩

/-- The two ends of an isotopy have the same parity. -/
theorem isDirectedRelLink_iff_of_relBandIsotopic (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (h : RelBandIsotopic I N ξ L L') : IsDirectedRelLink I N ξ L ↔ IsDirectedRelLink I N ξ L' := by
  obtain ⟨δ, hδ, h'⟩ := h.exists_sign hξ
  exact isDirectedRelLink_iff_of_sign hξ h.isRelLink_fst h.isRelLink_snd
    ⟨δ, hδ, h'.isRelLink_fst, h'.isRelLink_snd⟩

/-- The four links of a Kauffman quadruple have the same parity. -/
theorem isDirectedRelLink_iff_of_quadruple (hξ : IsFramedPoints I N ξ) {Lp Lm L0 Li : Set W}
    (h : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    (IsDirectedRelLink I N ξ Lp ↔ IsDirectedRelLink I N ξ L0) ∧
    (IsDirectedRelLink I N ξ Lm ↔ IsDirectedRelLink I N ξ L0) ∧
    (IsDirectedRelLink I N ξ Li ↔ IsDirectedRelLink I N ξ L0) := by
  obtain ⟨h0, hi, φ, hφ, hN, hp, ⟨n, m, b, a, hb, hLm, hov, hun⟩, ep, em, e0, ei, epm, ep0,
    epi⟩ := h
  have hball := image_comp_quarterTurn_standardBall φ
  have hp' : IsRelLink I N ξ Lp := let ⟨n, m, b, a, hb, hL, _⟩ := hp; ⟨n, m, b, a, hb, hL⟩
  have t1 : IsRelSkeinTriple o N ξ Lp L0 Li := ⟨h0, hi, φ, hφ, hN, hp, ep, e0, ei, ep0, epi⟩
  obtain ⟨δ, hδ, t1⟩ := t1.exists_sign
  refine ⟨isDirectedRelLink_iff_of_sign hξ hp' h0 ⟨δ, hδ, t1.isRelLink_pos, t1.1⟩, ?_,
    isDirectedRelLink_iff_of_sign hξ hi h0 ⟨δ, hδ, t1.2.1, t1.1⟩⟩
  -- after a quarter turn the other crossing is the standard one
  have t2 : IsRelSkeinTriple o N ξ Lm Li L0 := by
    refine ⟨hi, h0, φ ∘ quarterTurn, hφ.comp_quarterTurn, by rwa [hball],
      ⟨n, m, b, a, hb, hLm, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact hov.imp
        (fun h => h.of_eq_flip fun t s => by rw [Function.comp_apply, Kink.quarterTurn_overStrip])
        (fun h => h.of_sign_eq (u := 1) (v := -1) (by simp) (by simp) fun t s => by
          rw [Function.comp_apply, Kink.quarterTurn_overStrip, one_mul, neg_one_mul])
    · exact hun.imp
        (fun h => h.of_eq_reverse fun t s => by
          rw [Function.comp_apply, Kink.quarterTurn_underStrip])
        (fun h => h.of_sign_eq (u := -1) (v := 1) (by simp) (by simp) fun t s => by
          rw [Function.comp_apply, Kink.quarterTurn_underStrip, one_mul, neg_one_mul])
    · rw [hball, em, image_comp_quarterTurn, ← Kink.oppositeCrossingTangle_eq_image_quarterTurn]
    · rw [hball, ei, image_comp_quarterTurn, ← inftySmoothing_eq_image_quarterTurn]
    · rw [hball, e0, image_comp_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]
    · rw [hball, ← epm, epi]
    · rw [hball, ← epm, ep0]
  obtain ⟨δ, hδ, t2⟩ := t2.exists_sign
  exact isDirectedRelLink_iff_of_sign hξ ⟨n, m, b, a, hb, hLm⟩ h0
    ⟨δ, hδ, t2.isRelLink_pos, t2.2.1⟩

/-- A full twist of the framing does not change the parity. -/
theorem isDirectedRelLink_iff_of_twist (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (h : IsRelFramingTwist o N ξ L L') :
    IsDirectedRelLink I N ξ L ↔ IsDirectedRelLink I N ξ L' := by
  obtain ⟨δ, hδ, ht⟩ := FurtherNotions.TransverseEnds.exists_sign_isRelFramingTwist h
  obtain ⟨hL', φ, -, -, ⟨n, m, b, a, hb, hL, -⟩, -⟩ := h
  obtain ⟨h', φ, -, -, ⟨n', m', b', a', hb', hLd, -⟩, -⟩ := ht
  exact isDirectedRelLink_iff_of_sign hξ ⟨n, m, b, a, hb, hL⟩ hL'
    ⟨δ, hδ, ⟨n', m', b', a', hb', hLd⟩, h'⟩

/-- A relative framed link on two framed points respects the given directions or those with the
first framed point turned. -/
theorem isDirectedRelLink_or {L : Set W} (h : IsRelLink I N ξ L) :
    IsDirectedRelLink I N ξ L ∨ IsDirectedRelLink I N (EitherWay.turned ξ) L := by
  obtain ⟨δ, hδ, h'⟩ := h.exists_sign
  exact (EitherWay.redirect_cases hδ (p := fun η => Directed.IsRelLink I N η L)
    (fun _ h => h.comp_neg) h').imp (fun h' => ⟨h, h'⟩)
    fun h' => ⟨(isRelLink_sign_iff fun i => by fin_cases i <;> simp).2 h, h'⟩

/-! ### Linear maps between the modules -/

open RelKauffmanSkeinModule (mk)

variable {R : Type*} [CommRing R] {a x : Rˣ} {directed : Prop}

open Classical in
variable (o N ξ R a x directed) in
/-- The class of a subset of `W` in the relative Kauffman skein module, and `0` if the subset is not
one of the links of the module. -/
def ofSet (L : Set W) : RelKauffmanSkeinModule o N ξ R a x directed :=
  if h : IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L) then mk o N ξ R a x ⟨L, h⟩
  else 0

/-- The class of a link of the module. -/
theorem ofSet_coe (L : RelLinkOf I N ξ directed) :
    ofSet o N ξ R a x directed L.1 = mk o N ξ R a x L :=
  dif_pos L.2

/-- The class of a set which is no link of the module. -/
theorem ofSet_of_not {L : Set W}
    (h : ¬ (IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L))) :
    ofSet o N ξ R a x directed L = 0 :=
  dif_neg h

/-- **The relations hold for all relative framed links.**  Over two framed points the links of an
isotopy, of a Kauffman quadruple or of a twist of the framing are all links of the module or none of
them is. -/
theorem ofSet_relations (hξ : IsFramedPoints I N ξ) :
    (∀ L L', RelBandIsotopic I N ξ L L' →
      ofSet o N ξ R a x directed L = ofSet o N ξ R a x directed L') ∧
    (∀ Lp Lm L0 Li, IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li →
      ofSet o N ξ R a x directed Lp + ofSet o N ξ R a x directed Lm =
        (x : R) • (ofSet o N ξ R a x directed L0 + ofSet o N ξ R a x directed Li)) ∧
    (∀ L L', IsRelFramingTwist o N ξ L L' →
      ofSet o N ξ R a x directed L' = (a : R) • ofSet o N ξ R a x directed L) := by
  have key : ∀ {L L'}, IsRelLink I N ξ L → IsRelLink I N ξ L' →
      (IsDirectedRelLink I N ξ L ↔ IsDirectedRelLink I N ξ L') →
      (IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L) ↔
        IsRelLink I N ξ L' ∧ (directed → IsDirectedRelLink I N ξ L')) := fun hL hL' h => by
    simp only [hL, hL', h, true_and]
  refine ⟨fun L L' h => ?_, fun Lp Lm L0 Li h => ?_, fun L L' h => ?_⟩
  · have e := key h.isRelLink_fst h.isRelLink_snd (isDirectedRelLink_iff_of_relBandIsotopic hξ h)
    by_cases hL : IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L)
    · rw [ofSet_coe ⟨L, hL⟩, ofSet_coe ⟨L', e.1 hL⟩]
      exact congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) (Quot.sound (.rel _ _ h))
    · rw [ofSet_of_not hL, ofSet_of_not (e.not.1 hL)]
  · obtain ⟨dp, dm, di⟩ := isDirectedRelLink_iff_of_quadruple hξ h
    obtain ⟨h0, hi, φ, -, -, ⟨n, m, b, c, hb, hLp, -⟩, ⟨n', m', b', c', hb', hLm, -⟩, -⟩ := id h
    have ep := key ⟨n, m, b, c, hb, hLp⟩ h0 dp
    have em := key ⟨n', m', b', c', hb', hLm⟩ h0 dm
    have ei := key hi h0 di
    by_cases hL : IsRelLink I N ξ L0 ∧ (directed → IsDirectedRelLink I N ξ L0)
    · rw [ofSet_coe ⟨Lp, ep.2 hL⟩, ofSet_coe ⟨Lm, em.2 hL⟩, ofSet_coe ⟨L0, hL⟩,
        ofSet_coe ⟨Li, ei.2 hL⟩]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨_, _, _, _, h, rfl⟩))
    · rw [ofSet_of_not hL, ofSet_of_not (ep.not.2 hL), ofSet_of_not (em.not.2 hL),
        ofSet_of_not (ei.not.2 hL), add_zero, smul_zero]
  · obtain ⟨hL', φ, -, -, ⟨n, m, b, c, hb, hL, -⟩, -⟩ := id h
    have e := key ⟨n, m, b, c, hb, hL⟩ hL' (isDirectedRelLink_iff_of_twist hξ h)
    by_cases hL : IsRelLink I N ξ L ∧ (directed → IsDirectedRelLink I N ξ L)
    · rw [ofSet_coe ⟨L, hL⟩, ofSet_coe ⟨L', e.1 hL⟩]
      exact (Submodule.Quotient.eq _).2
        (Submodule.subset_span (Or.inr (Or.inl ⟨_, _, h, rfl⟩)))
    · rw [ofSet_of_not hL, ofSet_of_not (e.not.1 hL), smul_zero]

/-- A function of relative framed links which satisfies the relations is induced by a linear map.
Over two framed points there is no relation for trivial components, since the empty set is no
relative framed link. -/
theorem exists_linearMap_of_relations {P : Type*} [AddCommGroup P] [Module R P] (f : Set W → P)
    (hi : ∀ L L', RelBandIsotopic I N ξ L L' → f L = f L')
    (hq : ∀ Lp Lm L0 Li, IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (ht : ∀ L L', IsRelFramingTwist o N ξ L L' → f L' = (a : R) • f L) :
    ∃ F : RelKauffmanSkeinModule o N ξ R a x directed →ₗ[R] P,
      ∀ L : RelLinkOf I N ξ directed, F (mk o N ξ R a x L) = f L.1 := by
  have hi' : ∀ L L' : RelLink I N ξ, RelIsotopic I N ξ L L' → f L.1 = f L'.1 := fun L L' h => by
    induction h with
    | rel _ _ h => exact hi _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hempty : ¬ IsRelLink I N ξ ∅ := by
    rintro ⟨n, m, b, c, ⟨⟨δ, -, hp⟩, -⟩, h⟩
    obtain ⟨j, -⟩ := hp.2.2.2.2.2.2.2.2 0
    exact (h.symm.subset (Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩)).elim
  let c : RelLinkClassOf I N ξ directed → P := Quot.lift (fun L => f L.1) fun _ _ => hi' _ _
  refine ⟨(Submodule.span R (relKauffmanRelators o N ξ R a x directed)).liftQ
    (Finsupp.linearCombination R c) ?_, fun L => ?_⟩
  · rw [Submodule.span_le]
    rintro _ (⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | ⟨L, T, h, -⟩)
    · simpa [c, sub_eq_zero] using hq _ _ _ _ h
    · simpa [c, sub_eq_zero] using ht _ _ h
    · exact (hempty (h ▸ L.2.1)).elim
  · exact (Finsupp.linearCombination_single R _ _).trans (one_smul R _)

/-- Linear maps on the relative Kauffman skein module which agree on the classes of links are
equal. -/
theorem linearMap_ext {P : Type*} [AddCommGroup P] [Module R P]
    {F G : RelKauffmanSkeinModule o N ξ R a x directed →ₗ[R] P}
    (h : ∀ L, F (mk o N ξ R a x L) = G (mk o N ξ R a x L)) : F = G :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by
    obtain ⟨L, rfl⟩ := Quot.exists_rep c
    exact h L))

/-- The linear maps between the modules for two choices of directions: a link which belongs to both
modules goes to itself, and a link which belongs only to the first one goes to zero. -/
theorem exists_linearMap_of_sign {ζ : Fin 2 → ℝ → W} (hξ : IsFramedPoints I N ξ) {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| = 1) (hζ : ξ = fun i t => ζ i (δ i * t)) (directed directed' : Prop) :
    ∃ F : RelKauffmanSkeinModule o N ζ R a x directed →ₗ[R]
        RelKauffmanSkeinModule o N ξ R a x directed',
      ∀ L : RelLinkOf I N ζ directed, F (mk o N ζ R a x L) = ofSet o N ξ R a x directed' L.1 := by
  obtain ⟨h1, h2, h3⟩ := ofSet_relations (o := o) (R := R) (a := a) (x := x)
    (directed := directed') hξ
  subst hζ
  exact exists_linearMap_of_relations _ (fun L L' h => h1 _ _ ((relBandIsotopic_sign_iff hδ).2 h))
    (fun Lp Lm L0 Li h => h2 _ _ _ _ ((isRelKauffmanQuadruple_sign_iff hδ).2 h))
    fun L L' h => h3 _ _ ((isRelFramingTwist_sign_iff hδ).2 h)

variable (o R a x) in
/-- **Both parities.**  Over two framed points on the boundary of a region the module of all
relative framed links is the product of the modules of the links which respect the directions of the
framed points, for these directions and for those with the first framed point turned. -/
theorem exists_linearEquiv_kauffman_prod (hξ : IsFramedPoints I N ξ) :
    ∃ e : RelKauffmanSkeinModule o N ξ R a x ≃ₗ[R]
        RelKauffmanSkeinModule o N ξ R a x True ×
          RelKauffmanSkeinModule o N (EitherWay.turned ξ) R a x True,
      (∀ L (h : IsDirectedRelLink I N ξ L) (h' : IsRelLink I N ξ L),
        e (mk o N ξ R a x ⟨L, h', False.elim⟩) = (mk o N ξ R a x ⟨L, h.1, fun _ => h⟩, 0)) ∧
      ∀ L (h : IsDirectedRelLink I N (EitherWay.turned ξ) L) (h' : IsRelLink I N ξ L),
        e (mk o N ξ R a x ⟨L, h', False.elim⟩) = (0, mk o N _ R a x ⟨L, h.1, fun _ => h⟩) := by
  have hone : ∀ i : Fin 2, |(fun _ => 1 : Fin 2 → ℝ) i| = 1 := fun _ => abs_one
  have hturn : ∀ i : Fin 2, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  have hξ' : IsFramedPoints I N (EitherWay.turned ξ) :=
    FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hturn
  have hnot : ∀ {L}, IsDirectedRelLink I N ξ L → ¬ IsDirectedRelLink I N (EitherWay.turned ξ) L :=
    fun h h' => EitherWay.not_isRelLink_turned hξ h.2 h'.2
  obtain ⟨G₁, hG₁⟩ := exists_linearMap_of_sign (o := o) (R := R) (a := a) (x := x) (ζ := ξ) hξ hone
    (by simp) False True
  obtain ⟨G₂, hG₂⟩ := exists_linearMap_of_sign (o := o) (R := R) (a := a) (x := x) (ζ := ξ) hξ'
    hturn rfl False True
  obtain ⟨T₁, hT₁⟩ := exists_linearMap_of_sign (o := o) (R := R) (a := a) (x := x) (ζ := ξ) hξ hone
    (by simp) True False
  obtain ⟨T₂, hT₂⟩ := exists_linearMap_of_sign (o := o) (R := R) (a := a) (x := x)
    (ζ := EitherWay.turned ξ) hξ hturn (sign_sign hturn).symm True False
  have g1 : ∀ L (h : IsDirectedRelLink I N ξ L) (h' : IsRelLink I N ξ L),
      (G₁.prod G₂) (mk o N ξ R a x ⟨L, h', False.elim⟩) =
        (mk o N ξ R a x ⟨L, h.1, fun _ => h⟩, 0) := fun L h h' =>
    Prod.ext ((hG₁ _).trans (dif_pos _)) ((hG₂ _).trans (dif_neg fun h'' =>
      hnot h (h''.2 trivial)))
  have g2 : ∀ L (h : IsDirectedRelLink I N (EitherWay.turned ξ) L) (h' : IsRelLink I N ξ L),
      (G₁.prod G₂) (mk o N ξ R a x ⟨L, h', False.elim⟩) =
        (0, mk o N _ R a x ⟨L, h.1, fun _ => h⟩) := fun L h h' =>
    Prod.ext ((hG₁ _).trans (dif_neg fun h'' => hnot (h''.2 trivial) h))
      ((hG₂ _).trans (dif_pos _))
  have t1 : ∀ L (h : IsDirectedRelLink I N ξ L) (h' : IsRelLink I N ξ L),
      T₁ (mk o N ξ R a x ⟨L, h.1, fun _ => h⟩) = mk o N ξ R a x ⟨L, h', False.elim⟩ :=
    fun L h h' => (hT₁ _).trans (ofSet_coe ⟨L, h', False.elim⟩)
  have t2 : ∀ L (h : IsDirectedRelLink I N (EitherWay.turned ξ) L) (h' : IsRelLink I N ξ L),
      T₂ (mk o N _ R a x ⟨L, h.1, fun _ => h⟩) = mk o N ξ R a x ⟨L, h', False.elim⟩ :=
    fun L h h' => (hT₂ _).trans (ofSet_coe ⟨L, h', False.elim⟩)
  refine ⟨LinearEquiv.ofLinearMap (G₁.prod G₂) (T₁.coprod T₂) ?_ ?_, g1, g2⟩
  · refine LinearMap.prod_ext (linearMap_ext fun L => ?_) (linearMap_ext fun L => ?_)
    · have h := L.2.2 trivial
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply, map_zero,
        add_zero, LinearMap.id_apply]
      exact (congrArg _ (t1 L.1 h L.2.1)).trans (g1 L.1 h L.2.1)
    · have h := L.2.2 trivial
      have h' := (isRelLink_sign_iff hturn).1 L.2.1
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply, map_zero,
        zero_add, LinearMap.id_apply]
      exact (congrArg _ (t2 L.1 h h')).trans (g2 L.1 h h')
  · refine linearMap_ext fun L => ?_
    rcases isDirectedRelLink_or L.2.1 with h | h
    · simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [g1 L.1 h L.2.1, LinearMap.coprod_apply, map_zero, add_zero, t1 L.1 h L.2.1]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [g2 L.1 h L.2.1, LinearMap.coprod_apply, map_zero, zero_add, t2 L.1 h L.2.1]

/-! ### The cylinder -/

section Cylinder

open RelKauffmanCylinder (E3 cyl qmk)

-- Euclidean space is a manifold modelled on itself, as in the theorem on the cylinder; the lemma
-- files imported here bring other ways to the same structure.
attribute [local instance 2000] chartedSpaceSelf

attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 ContMDiffAdd.toIsManifold

/-- An element which spans a free module of rank one is a basis. -/
theorem exists_basis_of_span {M : Type*} [AddCommGroup M] [Module R M]
    (B : Module.Basis (Fin 1) R M) {v : M} (hv : Submodule.span R {v} = ⊤) :
    ∃ B' : Module.Basis (Fin 1) R M, B' 0 = v := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hv.symm ▸ Submodule.mem_top : B 0 ∈ _)
  have hli : LinearIndependent R fun _ : Fin 1 => v :=
    Fintype.linearIndependent_iff.2 fun g hg i => by
      have h0 : g 0 • B 0 = 0 := by
        rw [← hs, smul_comm, show g 0 • v = 0 by simpa using hg, smul_zero]
      rw [Subsingleton.elim i 0]
      simpa using congrArg (fun w => B.repr w 0) h0
  exact ⟨.mk hli (by rw [range_const, hv]), by simp⟩

/-- Over two framed points of the cylinder the module of the links which respect the directions has
a basis of one link. -/
theorem exists_basis_directed (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    {ξ : Fin 2 → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    ∃ (L : Set E3) (h : IsDirectedRelLink 𝓘(ℝ, E3) cyl ξ L)
      (B : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (RelKauffmanSkeinModule o cyl ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x True)),
      B 0 = mk o cyl ξ _ a x ⟨L, h.1, fun _ => h⟩ := by
  have hmade : IsMadeTransverse o cyl ξ :=
    (FurtherNotions.TransverseEnds.isPushable_of_convex RelKauffmanCylinder.convex_cyl
      ⟨_, RelKauffmanCylinder.ctr_mem_interior_cyl⟩).isMadeTransverse hξ
        (fun i t ht => RelKauffmanCylinder.regionBoundary_cyl_subset (hξ.2.2.2 i t ht)) o
  obtain ⟨e₁, he₁⟩ := hmade.exists_linearEquiv (LaurentPolynomial (LaurentPolynomial ℤ)) a x
  let e := e₁.trans (Submodule.quotEquivOfEqBot _
    (Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder o ξ _ a x)).symm
  obtain ⟨B⟩ := RelKauffmanCylinder.nonempty_basis o a x ha hx 1 ξ hξ hside
  obtain ⟨T, -, hT⟩ := RelKauffmanCylinder.exists_span o a x 1 ξ hξ hside
  -- the two framed points are matched in one way
  have hsub : Subsingleton (RelKauffmanCylinder.Matching 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (RelKauffmanCylinder.card_matchings 1).le
  let m : RelKauffmanCylinder.Matching 1 := ⟨Equiv.swap 0 1, by decide, by decide⟩
  obtain ⟨L, hL⟩ := hmade.exists_isotopic (T m)
  have hLe : e (mk o cyl ξ _ a x ⟨L.1, L.2.1, fun _ => L.2⟩) = qmk o ξ a x (T m) := by
    refine congrArg Submodule.Quotient.mk ((he₁ _).trans ?_)
    exact congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) (Quot.sound hL).symm
  refine ⟨L.1, L.2, exists_basis_of_span (B.map e.symm) ?_⟩
  have hrange : (range fun m => qmk o ξ a x (T m)) = {qmk o ξ a x (T m)} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨m, rfl⟩, by rintro _ ⟨m', rfl⟩; rw [Subsingleton.elim m' m]⟩
  rw [hrange, ← hLe] at hT
  have h1 := congrArg (Submodule.map e.symm.toLinearMap) hT
  rw [Submodule.map_span, image_singleton] at h1
  simpa using h1

/-- **Two generators.**  Take two framed points on the lateral surface of the cylinder `D² × I`, the
region `N`.  The relative Kauffman skein module of all relative framed links, whose bands run
through the framed points in either direction, has a basis of two links: one of them respects the
directions of the framed points, the other one does not. -/
theorem exists_basis_cylinder (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1) (N : Set E3)
    (hN : N = {p : E3 | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}) (ξ : Fin 2 → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) N ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    ∃ (L L' : Set E3) (h : IsRelLink 𝓘(ℝ, E3) N ξ L) (h' : IsRelLink 𝓘(ℝ, E3) N ξ L')
      (B : Module.Basis (Fin 2) (LaurentPolynomial (LaurentPolynomial ℤ))
        (RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x)),
      B 0 = mk o N ξ _ a x ⟨L, h, False.elim⟩ ∧ B 1 = mk o N ξ _ a x ⟨L', h', False.elim⟩ ∧
      IsDirectedRelLink 𝓘(ℝ, E3) N ξ L ∧ ¬ IsDirectedRelLink 𝓘(ℝ, E3) N ξ L' := by
  subst hN
  have hturn : ∀ i : Fin 2, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  obtain ⟨L, h, B, hB⟩ := exists_basis_directed o a x ha hx hξ hside
  obtain ⟨L', h', B', hB'⟩ := exists_basis_directed o a x ha hx (ξ := EitherWay.turned ξ)
    (FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hturn) fun i t ht => hside i _
      (abs_le.1 (by rw [abs_mul, hturn, one_mul]; exact abs_le.2 ht))
  obtain ⟨e, he, he'⟩ := exists_linearEquiv_kauffman_prod o
    (LaurentPolynomial (LaurentPolynomial ℤ)) a x hξ
  have hL' := (isRelLink_sign_iff hturn).1 h'.1
  refine ⟨L, L', h.1, hL', ((B.prod B').map e.symm).reindex finSumFinEquiv, ?_, ?_, h,
    fun h'' => EitherWay.not_isRelLink_turned hξ h''.2 h'.2⟩
  · rw [← e.injective.eq_iff, he L h h.1, ← hB, Module.Basis.reindex_apply,
      show finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 from rfl]
    simp
  · rw [← e.injective.eq_iff, he' L' h' hL', ← hB', Module.Basis.reindex_apply,
      show finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 from rfl]
    simp

/-- **The rank of the Birman–Murakami–Wenzl theorem fails for the wider module of all relative framed links.**  In
the cylinder `D² × I`, the region `N`, the module of all relative framed links, whose bands run
through the framed points in either direction, does not have the rank `(2n - 1)!!` for every `n` and
all `2n` framed points on the lateral surface: two framed points give the rank two. -/
theorem not_forall_nonempty_basis_cylinder (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1) (N : Set E3)
    (hN : N = {p : E3 | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}) :
    ¬ ∀ (n : ℕ) (ξ : Fin (2 * n) → ℝ → E3), IsFramedPoints 𝓘(ℝ, E3) N ξ →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) →
      Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
        (LaurentPolynomial (LaurentPolynomial ℤ))
        (RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x)) := by
  intro h
  have hξ := StackBand.isFramedPoints_points (c := 1 / 2) (w := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← hN] at hξ
  have hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, StackBand.points (1 / 2) (1 / 4) i t 0 ^ 2 +
      StackBand.points (1 / 2) (1 / 4) i t 1 ^ 2 = 1 := fun i t _ => by
    rw [StackBand.points_apply_zero, StackBand.points_apply_one]
    split_ifs <;> norm_num
  obtain ⟨B⟩ := h 1 _ hξ hside
  obtain ⟨-, -, -, -, B', -⟩ := exists_basis_cylinder o a x ha hx N hN _ hξ hside
  exact absurd (Fintype.card_congr (B.indexEquiv B')) (by decide)

end Cylinder

end BothParities

end Skein
