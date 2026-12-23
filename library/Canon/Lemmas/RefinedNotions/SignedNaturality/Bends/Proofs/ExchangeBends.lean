/-
Bends of theories of necks and exchanges of the upper circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendCoherence
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ThinGuards

/-!
# Bends and exchanges

Two systems of families of circles with common lower circles are carried to systems on the surface
with a torus in the place of a disc.  The morphisms of exchanges between the systems commute with
the bends of their vertices.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.exchangeHom_comp_of_isBendHom`: bend morphisms.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBend.comp_exchangeHom`: bends.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding IsExchangeClass exchangeHom vertexIso
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {L₀ L M N : NeckPlace E} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {K : CircleTheory f m C} {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'}
  {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ b₂ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' b₂' : CircleFamily (N.model hc)}
  {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
  {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hB₂ : N.Bends hc m S₂ Q₂ a₀ b₂ S₂' Q₂' a₀' b₂'}
  (hX : K.IsExchangeClass S S₂ Q Q₂ a₀ b₀ b₂ R)
  (hY : K'.IsExchangeClass S' S₂' Q' Q₂' a₀' b₀' b₂' R')
  (hS' : DependsOnCircles S')
  (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
  (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
    X.Carries m S₂' Q₂' a₀' b₂' S₂' Q₂' a₀' b₂')

/-- The morphism of exchanges for families of two handlebodies. -/
theorem isBentTurn_exchangeHom {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'} {a : Fin 3 → CircleFamily E}
    (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i)) {δ : Fin 3 → Circle → AngleTorus}
    (hδ : IsTorusSystem δ)
    (h : R' ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)]
      ![0, 1, 2]) :
    IsBentTurn K' hY.isSided_fst hY.references_fst hY.isSided_snd hY.references_snd H ha hδ
      (hY.exchangeHom v v') := by
  refine ⟨hY.isSided_fst.of_minus (hY.isSided_fst.pair (hY.fst h) (i := 0) (j := 1) (by decide) rfl
    rfl), hY.isSided_snd.of_minus (hY.isSided_snd.pair (hY.snd h) (i := 0) (j := 2) (by decide) rfl
      rfl), fun {X} r q {ra rb hs ra' rb' hs'} => ⟨_, .exchange (hY.exchanged h) q, ?_⟩⟩
  let w : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  exact (hY.vertexIso_comp_exchangeHom _ v v').trans
    ((hY.exchangeHom_comp_vertexIso _ w v').symm.trans
      (congrArg (· ≫ (K'.vertexIso hY.isSided_snd hY.references_snd w v').hom)
        (hY.exchangeHom_eq_turnHom h r q)))

variable {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface}

include hM hS' hX' hS₂' hX₂' in
/-- **Bend morphisms and exchanges.** -/
theorem exchangeHom_comp_of_isBendHom (h : R ![a, b, b'] ![0, 1, 2])
    (h' : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} {δ : Fin 3 → Circle → AngleTorus},
      IsTorusMotion σ → IsTorusSystem δ →
      range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] → IsThinSystem δ ![1, 2, 0] →
      R' ![N.addCircle hc a (δ 0), N.addCircle hc b (δ 1), N.addCircle hc b' (δ 2)] ![0, 1, 2])
    (H : AreFamilies E ![a, b, b']) {n : ℕ} (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n) {Δ : MultiAnalyticData H.multi}
    (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb hs ra' rb' hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha hb' hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S₂ a b'} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ :
      CircleVertex m f S₂ Q₂ a₀ b₂).IsGood M)
    (hw : (⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood N)
    {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'} {g g'}
    (hg : B.IsBendHom hB hY.isSided_fst hY.references_fst hu v g)
    (hg' : B.IsBendHom hB₂ hY.isSided_snd hY.references_snd hw v' g') :
    hX.exchangeHom ⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩
      ⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ ≫ g' = g ≫ hY.exchangeHom v v' := by
  have hm : ∀ i, N.Misses (![a, b, b'] i) := Fin.forall_fin_succ.2 ⟨hu.lower, Fin.forall_fin_succ.2
    ⟨hu.upper, Fin.forall_fin_succ.2 ⟨hw.upper, fun i => i.elim0⟩⟩⟩
  exact (congrArg (· ≫ g') (hX.exchangeHom_eq_turnHom h ⟨_, r⟩ ⟨_, q⟩)).trans
    (comp_eq_of_isBentTurn hM B hB _ _ hB₂ _ _ H hm hX.isSided_fst hX.isSided_snd hΔ hn hn' hr hq
      hu' hu hw' hw hg hg' (fun hδ hσ hr ht => isBentTurn_exchangeHom hY H hm hδ (h' hσ hδ hr ht))
        hS' hX' hS₂' hX₂' (.exchange (hX.exchanged h) _))

/-- Bends for lower circles with other names. -/
theorem IsBend.rename {hQ : IsSidedClass m S Q} {hR : HasReferences m Q a₀ b₀}
    {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
    {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {v : CircleVertex m f S Q a₀ b₀}
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g}
    (hg : B.IsBend L hQ hR hB hQ' hR' v v' g) {a₁ : CircleFamily E}
    {a₁' : CircleFamily (N.model hc)} (h : a₀ = a₁) (h' : a₀' = a₁') {hR₁ hB₁ hR₁'} :
    B.IsBend L hQ hR₁ hB₁ hQ' hR₁' (v.rename h) (v'.rename h') g := by
  subst h h'
  exact hg

include hS' hX' hS₂' hX₂' in
/-- **Bends commute with exchanges.** -/
theorem IsBend.comp_exchangeHom (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {a : Fin 3 → CircleFamily E}
    (H : AreFamilies E a) (h : R a ![0, 1, 2]) (hoff : ∀ i j t, a i j t ∉ L₀.closedDisc)
    (h' : (∀ i, N.Misses (a i)) → ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
      {δ : Fin 3 → Circle → AngleTorus}, IsTorusMotion σ → IsTorusSystem δ →
      range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] → AreTorusGuarded δ →
      R' (fun i => N.addCircle hc (a i) (δ i)) ![0, 1, 2])
    {n : ℕ} (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n) {v : CircleVertex m f S Q a₀ b₀} {w : CircleVertex m f S₂ Q₂ a₀ b₂}
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {w' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'} {g g'}
    (hg : B.IsBend L hX.isSided_fst hX.references_fst hB hY.isSided_fst hY.references_fst v v' g)
    (hg' : B.IsBend L hX.isSided_snd hX.references_snd hB₂ hY.isSided_snd hY.references_snd w w'
      g') : g ≫ hY.exchangeHom v' w' = hX.exchangeHom v w ≫ g' := by
  obtain ⟨a, b, b', rfl⟩ : ∃ x y z, a = ![x, y, z] :=
    ⟨a 0, a 1, a 2, funext fun i => by fin_cases i <;> rfl⟩
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 32) (l := 1 / 2)
    (by convert hL using 1; norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L₀ H hoff
  obtain ⟨r, hr⟩ := exists_lowPath_isRegularPath Δ (show (0 : Fin 3) ≠ 1 by decide)
    {x | x.1 ∈ S a b} (.refl E.Surface)
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (show (0 : Fin 3) ≠ 2 by decide)
    {x | x.1 ∈ S₂ a b'} (.refl E.Surface)
  have h₁ := hX.isSided_fst.pair (hX.fst h) (i := 0) (j := 1) (by decide) rfl rfl
  have h₂ := hX.isSided_snd.pair (hX.snd h) (i := 0) (j := 2) (by decide) rfl rfl
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, H.isDiagramFamily 0, H.isDiagramFamily 1,
    H.crosses 0 1 (by decide), hX.related h 0, hX.related h 1, hX.isSided_fst.of_minus h₁,
    .refl E.Surface, ⟨_, r⟩⟩
  let t : CircleVertex m f S₂ Q₂ a₀ b₂ := ⟨a, b', H.isDiagramFamily 0, H.isDiagramFamily 2,
    H.crosses 0 2 (by decide), hX.related h 0, hX.related h 2, hX.isSided_snd.of_minus h₂,
    .refl E.Surface, ⟨_, q⟩⟩
  have hu : u.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 0) (hoff 1) h₁ NeckPlace.isKeptBy_refl hΔ
  have ht : t.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 0) (hoff 2) h₂ NeckPlace.isKeptBy_refl hΔ
  have hu' := hu.shrunk hL
  have ht' := ht.shrunk hL
  have sq := exchangeHom_comp_of_isBendHom hN hX hY hS' hX' hS₂' hX₂' h
    (fun {σ δ} hσ hδ hr hs => by
      convert h' (Fin.forall_fin_succ.2 ⟨hu'.lower, Fin.forall_fin_two.2 ⟨hu'.upper, ht'.upper⟩⟩)
        hσ hδ hr (hs.areTorusGuarded (by decide)) using 1
      exact funext fun i => by fin_cases i <;> rfl) H hn hn' (fun x ⟨a, ha, haM⟩ =>
        hΔ x ⟨a, ha, L₀.source_subset_closedDisc hL₀ ((hM.mem_source _).1 haM).1⟩)
    r q hr hq (hu.shrunk hM) hu' (ht.shrunk hM) ht' (hg u hu hu') (hg' t ht ht')
  have e₁ := hX.vertexIso_comp_exchangeHom u v w
  have e₂ := hX.exchangeHom_comp_vertexIso u t w
  refine (cancel_epi (K.vertexIso hX.isSided_fst hX.references_fst u v).hom).1 ?_
  refine (Category.assoc _ _ _).symm.trans (sq.symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g') (e₂.trans e₁.symm)).trans
    (Category.assoc _ _ _))

end RefinedNotions.SignedNaturality.NeckTheory
