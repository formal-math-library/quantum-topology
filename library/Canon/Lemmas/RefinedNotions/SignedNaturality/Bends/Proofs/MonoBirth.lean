/-
The exchange of a birth is a monomorphism in every theory of necks.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.MonoBirth

/-!
# Births of pairs of handlebodies with signs

A pair of handlebodies with signs gets one more handle on both sides, by a torus sewn to the surface
in the place of a disc.  The upper circle of the torus is then exchanged for a translate of the
lower one.  The morphism of this exchange is a monomorphism.

## Main results

* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass.mono_exchangeHom`: exchanges one of
  whose morphisms is a monomorphism.
* `RefinedNotions.SignedNaturality.SurfaceNecks.mono_rightHom_birth`: births are monomorphisms.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality Bruschlinsky FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom exchangeHom
  IsExchangeClass IsBend IsPairBend mono_exchangeHom mono_rightHom_birth
open BasedSurface
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {C : Type u} [Category.{v} C]

/-- A monomorphism with isomorphisms before and after it. -/
private theorem mono_of_square {A A' B B' V : C} {t : A ⟶ B} {o : A' ⟶ B'} {i : A ⟶ A'} {j : B ⟶ B'}
    {k : V ⟶ A'} {r : V ⟶ B'} (ht : Mono t) (h : t ≫ j = i ≫ o) (hr : r = k ≫ o) (hk : IsIso k)
    (hi : IsIso i) (hj : IsIso j) : Mono r := by
  rw [hr, (IsIso.eq_inv_comp i).2 h.symm]
  infer_instance

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k}

/-- **The morphism of exchanges** is a monomorphism when that of one exchange is one. -/
theorem CircleTheory.IsExchangeClass.mono_exchangeHom {K : CircleTheory f m C}
    {S S' : TupleSystem E} {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) →
      Set (Fin N) → Prop} {a₀ b₀ b₀' : CircleFamily E}
    {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX : K.IsExchangeClass S S' Q Q' a₀ b₀ b₀' R) {a b b' : CircleFamily E}
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
    {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    {r : CirclePath S ha hb hx Z} {q : CirclePath S' ha hb' hx' Z} (h : R ![a, b, b'] ![0, 1, 2])
    (H : Mono (K.turnHom (hX.exchanged h) r q)) (v : CircleVertex m f S Q a₀ b₀)
    (w : CircleVertex m f S' Q' a₀ b₀') : Mono (hX.exchangeHom v w) := by
  let t : TurnVertex S S' R := ⟨a, b, b', ha, hb, hb', hx, hx', h, Z, r, q⟩
  have : Mono (hX.exchangeHom (hX.source t) (hX.target t)) := (hX.exchangeHom_eq_hom t).symm ▸ H
  rw [← hX.vertexIso_comp_exchangeHom v (hX.source t),
    ← hX.exchangeHom_comp_vertexIso _ (hX.target t) w]
  infer_instance

variable {N M : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {F F' : BasedSurface}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'}
  {e : K.Dual} {β : Diffeo F K.base} {T : SurfaceTheory f C} (B : SurfaceNecks T) (hk : E.k = 1)
  (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P : SignedPair F}
include B hd hK he hβ

/-- **Births are monomorphisms**: the exchange of the upper circle of the torus for a translate of
the lower one. -/
theorem SurfaceNecks.mono_rightHom_birth (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
    (h : signedPairs.Exchange (SignedPair.bend K e (P.move β)) (SignedPair.sum K (P.move β)))
    (v : PairVertex (E := N.model hc) d' m f (SignedPair.bend K e (P.move β)).chern)
    (w : PairVertex (E := N.model hc) d' m f (SignedPair.sum K (P.move β)).chern) :
    Mono (T.rightHom (E := N.model hc) hk hd' h v w) := by
  obtain ⟨χ, hχ, a, hg, ha⟩ := exists_isGuardedFamily_misses hk hd hN P.chern
  have hF := hg.areFamilies
  have hs : IsPairSetting d m P.chern .minus a {1} {0, 2} := by
    refine ⟨χ, hχ, hF, by simp, by rintro _ rfl; exact hg.joined 1, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [hg.joined 0, hg.joined 2]
    · convert hg.isGuarded using 1 <;> ext i <;> fin_cases i <;> simp
  obtain ⟨_, H⟩ := (isSidedClass_isPairSetting hk hd).isSided hs
  obtain ⟨κ, i, hκ, -⟩ := P.isSignClass_signClass.exists_isClassOver hc hK hβ
  obtain ⟨T₀, hT, key⟩ := (B.on hc m i).birth hF ha H
  have hR := isExchangeFamily_addCircle hc hk hd hd' hK he hβ hχ hg ha hT
  have hX := isExchangeClass_pair (E := N.model hc) (m := m) hk hd' h.1 (T.on (N.model hc) m κ)
  have hR' := hX.triple hR (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
  have hx : ∀ {P' : BodyPair F'} {j : Fin 3}, 1 ≠ j →
      (P' = .sum K (.move β P.chern) ∨ ∃ e, P' = .bend K e (.move β P.chern)) →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.chern.upper) (a j) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.lower)
        (N.addCircle hc (a 1) (T₀.circle 1)) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.upper)
        (N.addCircle hc (a j) (T₀.circle j)) →
      AreTuplesAbove hF ha T₀.isTorusSystem 1 j (pairTuples d m P.chern)
        (pairTuples (E := N.model hc) d' m P') := by
    obtain ⟨h, R, q, h0, h1, hq, rfl⟩ := hT.exists_eq
    exact fun hj hP hu hl' hu' x p hp => mem_pairTuples_addCircle_iff hc hk hd hd' hK hβ hP hF ha h0
      h1 hj (hg.joined 1) hu hl' hu' x.2 hp
  obtain ⟨χ', hχ', hg'⟩ := id hR
  obtain ⟨X, r, q, hm⟩ := key
    (hx (by decide) (.inr ⟨e, rfl⟩) (hg.joined 2) (hg'.joined 1) (hg'.joined 2))
    (hx (by decide) (.inl rfl) (hg.joined 0) (hg'.joined 1) (hg'.joined 0)) (hX.exchanged hR')
  have hm' : Mono (T.turnOver (D := N.model hc) hk hd' h.1 κ v w) := hX.mono_exchangeHom hR' hm v _
  have hs := SignedPair.isSignClass_signClass (D := N.model hc) (d := d')
    (SignedPair.sum K (P.move β))
  exact mono_of_square hm' (T.turnOver_comp_signHom (D := N.model hc) hk hd' h hκ hs v v w w)
    (T.rightHom_eq_signHom (D := N.model hc) hk hd' h v v w)
    (T.isIso_signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' _ _ _ v v)
    (T.isIso_signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' _ _ _ v v)
    (T.isIso_signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' _ _ _ w w)

end RefinedNotions.SignedNaturality
