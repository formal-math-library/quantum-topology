/-
Bend morphisms of theories of necks are read near one path.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendHoms

/-!
# Bend morphisms and references for short necks

All short necks over a path are joined to one path over the stabilised diagram.  The identifications
between joined paths carry maps `x ↦ x × {c}` to such maps, so a morphism is the bend morphism as
soon as it is the map `x ↦ x × {c}` near that one path.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.IsBendNear.of_isJoined`: joined paths.
* `RefinedNotions.SignedNaturality.NeckTheory.isBendOver_iff`: bend morphisms, read near one path.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom.eventually_translated`: translations of the
  disc.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom.isIso`: bend morphisms are isomorphisms.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {M N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {hu : u.IsGood N} {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {g g' : K.complex u ⟶ K'.complex v}

/-- There is only one such morphism. -/
theorem IsBendNear.eq {X : MarkedSurface (N.model hc).Surface}
    {A : AnalyticData (hu.place.model hc)}
    {R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d)}
    (hA : (markedData (D := hu.place.model hc) X A).IsPath R)
    (h : B.IsBendNear hB hQ' hR' hu A R v g) (h' : B.IsBendNear hB hQ' hR' hu A R v g') :
    g = g' := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨O', hO', h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA
    (inter_mem hO hO')
  obtain ⟨b, hb, rfl⟩ := h q hq
  obtain ⟨b', hb', rfl⟩ := h' q hq'
  rw [B.eq hb hb']

/-- One step between two paths. -/
theorem IsBendNear.of_isStep {p q : PositiveDatum (D := hu.place.model hc) (hu.gens S')}
    (h : p.IsStep q) (hp : B.IsBendNear hB hQ' hR' hu p.data p.path v g) :
    B.IsBendNear hB hQ' hR' hu q.data q.path v g := by
  have hs := hQ'.isSided (hB.pair hu.lower hu.upper hu.strong)
  have hF := N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper
  have hS := hs.isStrong (i := 0) (j := 1) (by simp) (by simp) (ha := hF.1) (hb := hF.2.1)
    (hx := hF.2.2)
  obtain ⟨O, hO, O', hO', key⟩ := B.comp_transport u.path h (hk := hs.choose_spec.one)
    (hS := hS.1) (hord := hS.2)
  obtain ⟨O₁, hO₁, hp⟩ := hp
  obtain ⟨r, hr, hr'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') p.isPath
    (inter_mem hO hO₁)
  refine ⟨O', hO', fun r' hr₁ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hp r hr'
  exact ⟨_, key r r' hr hr₁ hb, K'.comp_vertexIso_eq hQ' hR' (u' := hu.bend hB ⟨_, r'⟩)
    ((K'.isEdgeRelation_vertexIso hQ' hR').transport (hu.bend hB ⟨_, r⟩) ⟨_, r'⟩
      (hk := hs.choose_spec.one) (hS := hS.1) (hord := hS.2)
      (hB.pair hu.lower hu.upper hu.strong)) v b⟩

/-- **Joined paths** have the same morphisms. -/
theorem IsBendNear.of_isJoined {p q : PositiveDatum (hu.place.generators hc u.gens)}
    (h : p.IsJoined q) (hp : B.IsBendNear hB hQ' hR' hu p.data p.path v g) :
    B.IsBendNear hB hQ' hR' hu q.data q.path v g := by
  have key : ∀ T, T = hu.gens S' → ∀ p q : PositiveDatum T, p.IsJoined q →
      B.IsBendNear hB hQ' hR' hu p.data p.path v g →
        B.IsBendNear hB hQ' hR' hu q.data q.path v g := by
    rintro _ rfl p q h hp
    induction h with
    | refl => exact hp
    | tail _ h ih => exact ih.of_isStep h
  exact key _ (hu.generators_eq hB) p q h hp

variable {Z : MarkedSurface E.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d)}

/-- **Bend morphisms** are read near one path. -/
theorem isBendOver_iff {p : PositiveDatum (hu.place.generators hc u.gens)}
    (hp : IsNeckReference (N := hu.place) hc u.path.1 J p) (hZ : N.IsKeptBy Z)
    (hJ : (markedData (D := withCircles u.isLower u.isUpper u.crosses) Z u.path.1).IsPath J) :
    B.IsBendOver hB hQ' hR' hu Z J v g ↔ B.IsBendNear hB hQ' hR' hu p.data p.path v g := by
  refine ⟨fun h => ?_, fun h U hU κ l hl P hP => ?_⟩
  · have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
    have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    obtain ⟨U, hU, κ, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hu.isQuiet hZ
      hJ hJ hP₀
    obtain ⟨δ, hδ, hp⟩ := hp U hU κ 1 h1 _ hP₀
    obtain ⟨δ', hδ', h⟩ := h U hU κ 1 h1 _ hP₀
    obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ hδ') (by norm_num : (0 : ℝ) < 1 / 64))
    obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
    obtain ⟨hbδ, hbδ'⟩ := lt_min_iff.1 hbm
    obtain ⟨X, R, hN, A, hA⟩ := hne b ⟨hb, hb'.le⟩
    have hN := (hN b ⟨le_rfl, hb'.le⟩).1
    obtain ⟨_, hj⟩ := hp b ⟨hb, hbδ⟩ X R hN A hA
    exact IsBendNear.of_isJoined hj.symm (h b ⟨hb, hbδ'⟩ X R hN A hA)
  · obtain ⟨δ, hδ, hp⟩ := hp U hU κ l hl P hP
    refine ⟨δ, hδ, fun b hb X R hN A hA => ?_⟩
    obtain ⟨_, hj⟩ := hp b hb X R hN A hA
    exact IsBendNear.of_isJoined hj h

/-- **Translations of the disc** do not change the bend morphisms. -/
theorem IsBendHom.eventually_translated (hQ : IsSidedClass m S Q)
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) (hu' : u.IsGood M)
    (hg : B.IsBendHom hB hQ' hR' hu v g) {φ : ℂ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hφ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × E.Surface => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hor : ∀ p, IsOrientationPreservingOn (φ p) univ)
    (hid : ∀ p x, x ∉ (M.coord.coord 0).source ∨ 3 ≤ ‖M.coord.coord 0 x‖ → φ p x = x)
    (hev : ∀ᶠ p in 𝓝 (0 : ℂ), ∀ x ∈ (M.coord.coord 0).source, ‖M.coord.coord 0 x‖ < 2 →
      φ p x ∈ (M.coord.coord 0).source ∧ M.coord.coord 0 (φ p x) = M.coord.coord 0 x + p) :
    ∀ᶠ p in 𝓝 (0 : ℂ), B.IsBendOver hB hQ' hR' hu
      (markedThrough ⟨E.Surface, φ p, hor p⟩ u.surface) u.path.2.1 v g := by
  have hs := hQ.isSided hu.strong
  obtain ⟨n, hn⟩ := hs.exists_hasLowDomainBound (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses)
  obtain ⟨O, hO, hAO, hl, hup, hOM⟩ := hu'.isQuiet.exists_rest
  filter_upwards [hev, eventually_exists_isNeckReference (M := hu'.place) (N := hu.place) hc hN
    hu'.isQuiet hu'.isKeptBy u.path.2 hs.choose_spec.one (hs.isStrong (i := 0) (j := 1)
      (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses) (by simp) (by simp)).1 hn hφ h0 hor hid
      hev] with p hp ⟨P, hP, hP'⟩
  exact (isBendOver_iff hP' (hu'.isKeptBy.translated hN ⟨hor p, hid p, hp⟩)
    (isPath_of_rest (D := withCircles u.isLower u.isUpper u.crosses) hO hAO (hor p)
      (fun x hx => hid p x (hOM x hx)) u.surface u.path.2.2.1)).2
        ((isBendOver_iff hP hu.isKeptBy u.path.2.2.1).1 hg)

/-- **Bend morphisms are isomorphisms.** -/
theorem IsBendHom.isIso (hg : B.IsBendHom hB hQ' hR' hu v g) : IsIso g := by
  have hP := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  obtain ⟨U, hU, κ, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hu.isQuiet
    hu.isKeptBy u.path.2.2.1 u.path.2.2.1 hP
  obtain ⟨δ, hδ, hg⟩ := hg U hU κ 1 ⟨one_pos, le_rfl⟩ _ hP
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbδ, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨X, R, hN, A, hA⟩ := hne b ⟨hb, hb'.le⟩
  obtain ⟨O, hO, hg⟩ := hg b ⟨hb, hbδ⟩ X R (hN b ⟨le_rfl, hb'.le⟩).1 A hA
  obtain ⟨q, hq⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA hO
  obtain ⟨i, hi, rfl⟩ := hg q hq
  have := B.isIso hi
  infer_instance

end RefinedNotions.SignedNaturality.NeckTheory
