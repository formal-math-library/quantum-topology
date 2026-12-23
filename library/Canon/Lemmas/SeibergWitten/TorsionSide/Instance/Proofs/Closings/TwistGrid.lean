/-
The grids of twists of the signed values of closed braids.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxProgression
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidGrid
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.SmoothingFacts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Closings.Crossing
import Canon.Lemmas.SeibergWitten.TorsionSide.TwistLine

/-!
# The grids of twists of closed braids with meridional closings

By Alexander's theorem every link is the closure of a braid, and closures with the same link have
matched exteriors, so the signed value of a closure is a function of the link.  At every box it is
affine along twists and satisfies the skein relation up to a sign, so the values of braids extend
to grids of twists at all crossings.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.exists_isClosure_padStrand`: every link is a closure.
* `SeibergWitten.TorsionSide.BraidClosure.hasTwistGrid_of_closureValue`: grids from values.
* `SeibergWitten.TorsionSide.BraidClosure.hasTwistGrid_meridional`: the grids of twists.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure

attribute [local instance] TorusSystem.addCommGroupH Manifold.fact_finrank_euclideanSpace_succ

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **Every link with a component is a closure of a padded braid.** -/
theorem exists_isClosure_padStrand {m : ℕ} (hm : 0 < m) (L : Link (𝓡 3) R3 m) :
    ∃ x, IsClosure (padStrand x).2 L := by
  obtain ⟨s, w, K, hK, he⟩ := exists_isClosure_toSphere_equivalent L.toSphere
  obtain ⟨σ, hσ⟩ := Knot.Link.equivalent_toSphere_iff.1 he
  obtain ⟨w', K', hw, ⟨f, hf⟩, hiso⟩ := hK
  obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by have := (f ⟨0, hm⟩).isLt; omega⟩
  refine ⟨⟨p + 1, BraidGroup.mk _ (FreeGroup.mk w)⟩, w', K'.reindex σ, hw,
    ⟨f ∘ σ, fun k => ?_, fun c t => hf.2 (σ c) t⟩, (hiso.reindex σ).trans hσ⟩
  obtain ⟨c, hc, huniq⟩ := hf.1 k
  exact ⟨σ.symm c,
    (congrArg (fun c => (strandPerm w').SameCycle (f c) k) (σ.apply_symm_apply c)).mpr hc,
    fun c' h => by rw [← huniq _ h, Equiv.symm_apply_apply]⟩

/-- Along fillings of a plain piece at the slopes of twists, the signed values of three decorated
closures are in arithmetic progression, if the composed closings have one sign. -/
private theorem Decoration.value_progression {K : Comparison} {Γ : ClosingSigns (geometricSystem K)}
    {Θ : Centring (geometricSystem K)} {J : Valuation (geometricSystem K)} (P : Decoration Γ)
    (hK : K.IsComplete) {d d₁ d₂ : Σ x, BraidClosure x}
    {Z : (geometricSystem Comparison.plain).Piece}
    {π : (geometricSystem Comparison.plain).H Z →+ ℤ × (ℤ × ℤ)}
    (hZ : Valuation.SlopeFilling.NearlyAdmissible π) (q : ℤ)
    (S₀ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ))
    (S₁ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ))
    (S₂ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - (2 * q) • AddMonoidHom.fst ℤ ℤ))
    (Sinf : Valuation.SlopeFilling Z π (AddMonoidHom.fst ℤ ℤ))
    (f₀ : (geometricSystem Comparison.plain).Filling S₀.piece (tubedLink d).piece)
    (f₁ : (geometricSystem Comparison.plain).Filling S₁.piece (tubedLink d₁).piece)
    (f₂ : (geometricSystem Comparison.plain).Filling S₂.piece (tubedLink d₂).piece)
    (hc₀ : (TubedLink.meridianClass (tubedLink d)).comp
      ((geometricSystem Comparison.plain).fillIncl f₀) = S₀.meridianHom)
    (hc₁ : (TubedLink.meridianClass (tubedLink d₁)).comp
      ((geometricSystem Comparison.plain).fillIncl f₁) = S₁.meridianHom)
    (hc₂ : (TubedLink.meridianClass (tubedLink d₂)).comp
      ((geometricSystem Comparison.plain).fillIncl f₂) = S₂.meridianHom) {k : ℤ} (hk : k ≠ 0)
    (hk₀ : TubedLink.meridianClass (tubedLink d) f₀.filling.core = k)
    (hk₁ : TubedLink.meridianClass (tubedLink d₁) f₁.filling.core = k)
    (hk₂ : TubedLink.meridianClass (tubedLink d₂) f₂.filling.core = k)
    (hcore₁ : S₁.coreSign = S₀.coreSign) (hcore₂ : S₂.coreSign = S₀.coreSign)
    (hsign₁ : ∀ (F₀ : (geometricSystem K).Filling (hK.decoratedPiece S₀.piece) (P.piece d))
      (F₁ : (geometricSystem K).Filling (hK.decoratedPiece S₁.piece) (P.piece d₁)),
      F₀.filling = f₀.filling → F₁.filling = f₁.filling →
        Γ.sign (Γ.comp (hK.slopeFilling S₀).filling (Γ.comp F₀ (P.closing d))) =
          Γ.sign (Γ.comp (hK.slopeFilling S₁).filling (Γ.comp F₁ (P.closing d₁))))
    (hsign₂ : ∀ (F₀ : (geometricSystem K).Filling (hK.decoratedPiece S₀.piece) (P.piece d))
      (F₂ : (geometricSystem K).Filling (hK.decoratedPiece S₂.piece) (P.piece d₂)),
      F₀.filling = f₀.filling → F₂.filling = f₂.filling →
        Γ.sign (Γ.comp (hK.slopeFilling S₀).filling (Γ.comp F₀ (P.closing d))) =
          Γ.sign (Γ.comp (hK.slopeFilling S₂).filling (Γ.comp F₂ (P.closing d₂)))) :
    HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) * Θ.value J (P.piece d) (meridianClass d) +
        HahnSeries.single 0 (Γ.sign (P.closing d₂) : ℤ) *
          Θ.value J (P.piece d₂) (meridianClass d₂) =
      HahnSeries.single 0 (Γ.sign (P.closing d₁) : ℤ) *
          Θ.value J (P.piece d₁) (meridianClass d₁) +
        HahnSeries.single 0 (Γ.sign (P.closing d₁) : ℤ) *
          Θ.value J (P.piece d₁) (meridianClass d₁) := by
  let F₀ : (geometricSystem K).Filling (hK.decoratedPiece S₀.piece) (P.piece d) :=
    hK.fill (E := S₀.piece) (M := (tubedLink d).piece) (hK.decoratedPiece S₀.piece).base
      (P.base d) f₀
  let F₁ : (geometricSystem K).Filling (hK.decoratedPiece S₁.piece) (P.piece d₁) :=
    hK.fill (E := S₁.piece) (M := (tubedLink d₁).piece) (hK.decoratedPiece S₁.piece).base
      (P.base d₁) f₁
  let F₂ : (geometricSystem K).Filling (hK.decoratedPiece S₂.piece) (P.piece d₂) :=
    hK.fill (E := S₂.piece) (M := (tubedLink d₂).piece) (hK.decoratedPiece S₂.piece).base
      (P.base d₂) f₂
  have h₁ := hsign₁ F₀ F₁ rfl rfl
  have h₂ := hsign₂ F₀ F₂ rfl rfl
  have e₀ := (Γ.sign_comp (hK.slopeFilling S₀).filling (Γ.comp F₀ (P.closing d))).trans
    (congrArg _ (Γ.sign_comp F₀ (P.closing d)))
  have e₁ := (Γ.sign_comp (hK.slopeFilling S₁).filling (Γ.comp F₁ (P.closing d₁))).trans
    (congrArg _ (Γ.sign_comp F₁ (P.closing d₁)))
  have e₂ := (Γ.sign_comp (hK.slopeFilling S₂).filling (Γ.comp F₂ (P.closing d₂))).trans
    (congrArg _ (Γ.sign_comp F₂ (P.closing d₂)))
  have key : ∀ {a o c a' o' s s' : ℤˣ}, a * (o * s) = a' * (o' * s') →
      a' * c * o' * s' = a * c * o * s := fun {a o c a' o' s s'} h => by
    calc a' * c * o' * s' = c * (a' * (o' * s')) := by ac_rfl
      _ = c * (a * (o * s)) := by rw [h]
      _ = a * c * o * s := by ac_rfl
  refine Θ.value_progression J (Z := hK.decoratedPiece Z) (π := π) hZ q (hK.slopeFilling S₀)
    (hK.slopeFilling S₁) (hK.slopeFilling S₂) (hK.slopeFilling Sinf) F₀ F₁ F₂ hc₀ hc₁ hc₂ hk hk₀
    hk₁ hk₂ ?_ ?_
  · unfold Valuation.SlopeFilling.fillingSign
    rw [show (hK.slopeFilling S₁).coreSign = (hK.slopeFilling S₀).coreSign from hcore₁]
    exact key (e₀.symm.trans (h₁.trans e₁))
  · unfold Valuation.SlopeFilling.fillingSign
    rw [show (hK.slopeFilling S₂).coreSign = (hK.slopeFilling S₀).coreSign from hcore₂]
    exact key (e₀.symm.trans (h₂.trans e₂))

/-- **Values of closures give grids of twists**: values which agree along matchings from the
sphere, are affine along twists and satisfy the skein relation up to a sign at every box. -/
theorem hasTwistGrid_of_closureValue {R : Type*} [CommRing R] (z : R)
    (V : (Σ x, BraidClosure x) → R)
    (hnatural : ∀ (d d' : Σ x, BraidClosure x) (F : EndMatching (exterior d) (exterior d')),
      IsSphereMatching F → V d = V d')
    (hprog : ∀ {m : ℕ} {L L₁ L₂ : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}, IsBox L a b Φ →
      (∀ j t, L₁ j t = twistMap Φ (L j t)) → (∀ j t, L₂ j t = twistMap Φ (L₁ j t)) →
      ∀ {x x₁ x₂ : Σ n, BraidGroup n}, IsClosure (padStrand x).2 L →
        IsClosure (padStrand x₁).2 L₁ → IsClosure (padStrand x₂).2 L₂ →
          ∃ (d : BraidClosure x) (d₁ : BraidClosure x₁) (d₂ : BraidClosure x₂),
            V ⟨x, d⟩ + V ⟨x₂, d₂⟩ = V ⟨x₁, d₁⟩ + V ⟨x₁, d₁⟩)
    (hskein : ∀ {m m₀ : ℕ} {L L₁ : Link (𝓡 3) R3 m} {L₀ : Link (𝓡 3) R3 m₀} {a b : Fin m}
      {Φ : ℝ × ℂ → R3}, IsBox L a b Φ →
      (∀ j t, L₁ j t = twistMap Φ (L j t)) → IsSmoothing L Φ L₀ →
      ∀ {x x' x₀ : Σ n, BraidGroup n}, IsClosure (padStrand x).2 L →
        IsClosure (padStrand x').2 L₁ → IsClosure (padStrand x₀).2 L₀ →
          ∃ (d : BraidClosure x) (d' : BraidClosure x') (d₀ : BraidClosure x₀) (ε : ℤˣ),
            V ⟨x, d⟩ - V ⟨x', d'⟩ = (ε : ℤ) • (z * V ⟨x₀, d₀⟩))
    (n : ℕ) (i : Fin (n - 1)) :
    HasTwistGrid z (fun β : BraidGroup n => V ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩) i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  have hV : ∀ (d d' : Σ x, BraidClosure x), d.2.tube.SameExterior d'.2.tube → V d = V d' :=
    fun d d' h =>
      let ⟨F, hF⟩ := exists_endMatching_of_sameExterior h
      hnatural d d' F hF
  have hsame : ∀ {x : Σ n, BraidGroup n} (d d' : BraidClosure x), V ⟨x, d⟩ = V ⟨x, d'⟩ :=
    fun {x} d d' => hV ⟨x, d⟩ ⟨x, d'⟩
      (MarkovEquiv.sameExterior (Relation.EqvGen.refl _) d d')
  let F : ∀ {m : ℕ}, Link (𝓡 3) R3 m → R := fun {m} L =>
    if hm : 0 < m then V ⟨(exists_isClosure_padStrand hm L).choose,
      Unknot.closure (exists_isClosure_padStrand hm L).choose⟩ else 0
  have hF : ∀ {m : ℕ} (L : Link (𝓡 3) R3 m) {x} (_ : IsClosure (padStrand x).2 L)
      (d : BraidClosure x), F L = V ⟨x, d⟩ := by
    intro m L x hL d
    obtain ⟨T, hT, -⟩ :=
      Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toSphere fun _ => 0
    let C : BraidClosure x := ⟨m, L, hL, T, hT⟩
    have hm : 0 < m := numComponents_pos C
    let C' : BraidClosure (exists_isClosure_padStrand hm L).choose :=
      ⟨m, L, (exists_isClosure_padStrand hm L).choose_spec, T, hT⟩
    simp only [F, dif_pos hm]
    exact ((hsame _ C').trans (hV ⟨_, C'⟩ ⟨_, C⟩
      (Tube.sameExterior_of_equivalent T T hT hT (Link.Equivalent.refl _)))).trans (hsame C d)
  refine hasTwistGrid_of_linkValue _ _ F
    (fun β m L hL => hF L (x := ⟨n + 1, β⟩) hL _) (fun {m} L L₁ L₂ {a b Φ} hbox hL₁ hL₂ => ?_)
    (fun {m m₀} L L₁ L₀ {a b Φ} hbox hL₁ hsm => ?_) i
  · obtain ⟨x, hx⟩ := exists_isClosure_padStrand a.pos L
    obtain ⟨x₁, hx₁⟩ := exists_isClosure_padStrand a.pos L₁
    obtain ⟨x₂, hx₂⟩ := exists_isClosure_padStrand a.pos L₂
    obtain ⟨d, d₁, d₂, h⟩ := hprog hbox hL₁ hL₂ hx hx₁ hx₂
    rw [hF L hx d, hF L₁ hx₁ d₁, hF L₂ hx₂ d₂]
    exact h
  · obtain ⟨c, -⟩ := hsm.exists_component_turn hbox (Or.inl rfl)
    obtain ⟨x, hx⟩ := exists_isClosure_padStrand a.pos L
    obtain ⟨x', hx'⟩ := exists_isClosure_padStrand a.pos L₁
    obtain ⟨x₀, hx₀⟩ := exists_isClosure_padStrand c.pos L₀
    obtain ⟨d, d', d₀, ε, h⟩ := hskein hbox hL₁ hsm hx hx' hx₀
    exact ⟨ε, by rw [hF L hx d, hF L₁ hx' d', hF L₀ hx₀ d₀]; exact h⟩

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (hcentre : ∀ E : TorusManifold, ConnectedSpace E.carrier → ∃ m : E.H, E.IsCentre m)
    (hK : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).IsComplete)
    {J : Valuation (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign))}
    (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
      ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
      (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
      ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
      (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
      (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
        mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
      Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')

variable
    (hinv : ∀ E M, IsEndMatchingInvariant J
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign) E M)
    (b₁ : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base
      Pants.piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong ⟨Pants.piece, b₁⟩ Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hbcentre : Pants.fibreClass b₁.1 + 2 * e = -1)
    (hnatural : ∀ (d d' : Σ x, BraidClosure x) (F : EndMatching (exterior d) (exterior d')),
      IsSphereMatching F →
        HahnSeries.single 0 ((Comparison.closingSigns glueSign).sign
              ((meridionalDecoration glueSign hcentre).closing d) : ℤ) *
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value
              J ((meridionalDecoration glueSign hcentre).piece d) (meridianClass d) =
          HahnSeries.single 0 ((Comparison.closingSigns glueSign).sign
              ((meridionalDecoration glueSign hcentre).closing d') : ℤ) *
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value
              J ((meridionalDecoration glueSign hcentre).piece d') (meridianClass d'))
include hK hexc hinv hbase hbcentre hnatural

/-- **The signed values of closed braids with meridional closings extend to grids of twists.** -/
theorem hasTwistGrid_meridional (n : ℕ) (i : Fin (n - 1)) :
    HasTwistGrid (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
      (fun β : BraidGroup n =>
        HahnSeries.single 0 ((Comparison.closingSigns glueSign).sign
            ((meridionalDecoration glueSign hcentre).closing
              ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩) : ℤ) *
          (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value J
            ((meridionalDecoration glueSign hcentre).piece ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)
            (meridianClass ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)) i := by
  have : PathConnectedSpace S3 :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast Nat.one_lt_ofNat) _ zero_le_one)
  obtain ⟨fr⟩ := InstantonFloer.Closed.nonempty_orientedFrame o3
  refine hasTwistGrid_of_closureValue _ (fun d => HahnSeries.single 0
      ((Comparison.closingSigns glueSign).sign
        ((meridionalDecoration glueSign hcentre).closing d) : ℤ) *
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value J
        ((meridionalDecoration glueSign hcentre).piece d) (meridianClass d))
    hnatural (fun {m L L₁ L₂ a b Φ} hbox hL₁ hL₂ x x₁ x₂ hx hx₁ hx₂ => ?_)
    (fun {m m₀ L L₁ L₀ a b Φ} hbox hL₁ hsm x x' x₀ hx hx' hx₀ => ?_) n i
  · obtain ⟨T, T₁, T₂, hT, hT₁, hT₂, hm, Z, π, q, S₀, S₁, S₂, Sinf, f₀, f₁, f₂, k, hZ, hk, hc₀,
      hc₁, hc₂, hk₀, hk₁, hk₂, hcore₁, hcore₂, hsign₁, hsign₂⟩ :=
      TubedLink.exists_progression
        (fun {m L a b Φ} hbox LS T {q ε} _ hε hT hF κ₀ κ₁ hκ₀ hκ₁ hf₀ hf₁ => by
          obtain ⟨hφ, hinj, hd, hφ0⟩ := thinDisc_spec hε q
          exact hF.meridional_sign_eq hbox.toSphere fr.isFrame hφ hinj hd hφ0 hT
            hexc hκ₀ hκ₁ hf₀ hf₁)
        (fun {m L a b Φ} hbox LS T {q ε} _ hε hT hF => by
          obtain ⟨hφ, hinj, hd, hφ0⟩ := thinDisc_spec hε q
          rw [two_mul]
          exact fun _ _ _ hκ₀ hκ₁ hf₀ hf₁ => hF.meridional_sign_eq_twice hbox.toSphere fr.isFrame
            hφ hinj hd hφ0 hT hexc hκ₀ hκ₁ hf₀ hf₁)
        hbox hL₁ hL₂
    refine ⟨⟨m, L, hx, T, hT⟩, ⟨m, L₁, hx₁, T₁, hT₁⟩, ⟨m, L₂, hx₂, T₂, hT₂⟩,
      (meridionalDecoration glueSign hcentre).value_progression hK (d := ⟨x, ⟨m, L, hx, T, hT⟩⟩)
        (d₁ := ⟨x₁, ⟨m, L₁, hx₁, T₁, hT₁⟩⟩) (d₂ := ⟨x₂, ⟨m, L₂, hx₂, T₂, hT₂⟩⟩) hZ q S₀ S₁ S₂
        Sinf f₀ f₁ f₂ hc₀ hc₁ hc₂ hk hk₀ hk₁ hk₂ hcore₁ hcore₂ (fun F₀ F₁ h₀ h₁ => ?_)
        (fun F₀ F₂ h₀ h₂ => ?_)⟩
    · obtain ⟨g₀, a, b, ha⟩ := F₀
      obtain ⟨g₁, a₁, b₁, ha₁⟩ := F₁
      subst h₀ h₁
      exact hsign₁ _ _ _ _
    · obtain ⟨g₀, a, b, ha⟩ := F₀
      obtain ⟨g₂, a₂, b₂, ha₂⟩ := F₂
      subst h₀ h₂
      exact hsign₂ _ _ _ _
  · obtain ⟨d, d', d₀, ⟨C⟩⟩ := exists_closedCrossing_of_box hcentre hK hinv b₁ hbase hbcentre hexc
      hbox hL₁ hsm hx hx' hx₀
    refine ⟨d, d', d₀, C.smoothingSign, ?_⟩
    rw [zsmul_eq_mul, ← HahnSeries.single_zero_intCast, Int.cast_id, ← mul_assoc]
    exact C.value_sub isAdmissible_meridianClass

end SeibergWitten.TorsionSide.BraidClosure

end
