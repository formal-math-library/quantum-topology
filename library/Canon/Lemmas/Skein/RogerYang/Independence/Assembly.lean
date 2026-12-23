/-
Independence of the values of reduced links from loop functions and doublings.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.ArcDetermined
import Canon.Lemmas.Skein.RogerYang.Independence.Doubled
import Canon.Lemmas.Skein.RogerYang.Independence.DoublingExists
import Canon.Lemmas.Skein.RogerYang.Independence.Model
import Canon.Lemmas.Skein.RogerYang.Independence.ThreePunctured

/-!
# Independence from loop functions and doublings

Let the loop systems of a punctured surface have additive exponents, with independent functions,
which determine their isotopy classes in a model of the surface.  Every reduced link has a
doubling whose curves give the square of its value, so the exponent of the doubled system
determines the link among those with the same ends, and the values of reduced links are
independent.  On the sphere with three punctures a link is determined by its ends alone, so it
is enough that its squared value times the lengths at its ends is a nonzero constant.

## Main statements

* `Skein.RogerYang.linearIndependent_values_of_loopSystems`: independence of the values.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Teichmuller Submodule

noncomputable section

universe u v

namespace Skein.RogerYang

open ArcDetermined

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The ends of a link are the punctures under it. -/
theorem endSet_eq_image_fst_inter {V : Set Sbar} {L : Link V} {p q : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ} (h : L.IsCrossingless c a) :
    endSet a = Prod.fst '' L.1 ∩ V := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨by simp, by simp⟩
  ext x
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    refine ⟨⟨_, h.2.1.ge (Or.inr (mem_iUnion.2 ⟨j, _, ?_, rfl⟩)), rfl⟩,
      ArcDetermined.endPoint_mem h j b⟩
    cases b <;> simp [Straighten.endFlip, bandRect]
  · rintro ⟨⟨y, hy, rfl⟩, hV⟩
    rcases h.2.1.le hy with hc | hy'
    · exact absurd hV (h.1.2.1 _ hc)
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hy'
      have h01 := (h.1.2.2.2.2.2.1 j r hr).1 hV
      have he := h.1.2.2.2.2.2.2.1 j r.1 (by rcases h01 with e | e <;> simp [e]) r.2 hr.2
      rcases h01 with e | e
      · exact ⟨(j, false), by simp [Straighten.endPoint, Straighten.endFlip, he, ← e]⟩
      · exact ⟨(j, true), by simp [Straighten.endPoint, Straighten.endFlip, he, ← e]⟩

variable {U : Opens Sbar} {S₀ : Type v} [TopologicalSpace S₀] [T2Space S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [BoundarylessManifold (𝓡∂ 2) S₀]

/-- **Independence of the values of reduced links**, from the exponents of the functions of loop
systems. -/
theorem linearIndependent_values_of_loopSystems (o : Manifold.Orientation (𝓡 2) Sbar)
    (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀) {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {u : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hW : ∀ x : DecoratedSpace (Subtype.val : U → Sbar),
      ∃ W : Link (range (Subtype.val : U → Sbar))ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) L L',
        IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ)
        (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 u) = ⊤)
    {Exp : Type*} [AddCommMonoid Exp] [LinearOrder Exp] [IsOrderedCancelAddMonoid Exp]
    {S : Set Exp} (F : S → DecoratedSpace (Subtype.val : U → Sbar) → ℂ)
    (hF : LinearIndependent ℂ F)
    (hmul : ∀ e e' : S, F e * F e' ∈
      span ℂ (F '' {d | (d : Exp) ≤ (e : Exp) + (e' : Exp)}))
    (hsq : ∀ e : S, ∃ d : S, (d : Exp) = (e : Exp) + (e : Exp) ∧ ∃ b : ℂ, b ≠ 0 ∧
      F e * F e - b • F d ∈ span ℂ (F '' {t | (t : Exp) < (d : Exp)}))
    (hforget : ∀ e (x y : DecoratedSpace (Subtype.val : U → Sbar)), x.forget = y.forget →
      F e x = F e y)
    {κ : Set Sbar → Exp}
    (hκ : ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
      (∀ i, 0 < κ (coreSet (c i))) ∧ ∃ e : S, (e : Exp) = ∑ i, κ (coreSet (c i)) ∧
        ∃ b : ℂ, b ≠ 0 ∧ (fun x => classicalValue x c Fin.elim0) = b • F e)
    (hκinj : ∀ (L L' : Link (range (Subtype.val : U → Sbar))ᶜ) (p p' : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (c' : Fin p' → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
      L'.IsCrossingless c' Fin.elim0 → IsEssentialParam L' c' Fin.elim0 →
      ∑ i, κ (coreSet (c i)) = ∑ i, κ (coreSet (c' i)) →
      Surface.SmoothIsotopic (⋃ i, modelMap Φ ⁻¹' coreSet (c i))
        (⋃ i, modelMap Φ ⁻¹' coreSet (c' i)))
    (hthree : g = 0 → n = 3 → ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c a → IsEssentialParam L c a →
      Span.HasSimpleEnds a → ∃ b : ℂ, b ≠ 0 ∧ ∀ x : DecoratedSpace (Subtype.val : U → Sbar),
        classicalValue x c a * classicalValue x c a *
          ∏ e : Fin q × Bool, endLength x (Straighten.endPoint (a e.1) e.2) = b) :
    ∀ (N : ℕ) (L : Fin N → Link (range (Subtype.val : U → Sbar))ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)),
      (∀ i, (L i).IsCrossingless (c i) (a i)) →
      (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) → ∀ z : Fin N → ℂ,
      (∀ x : DecoratedSpace (Subtype.val : U → Sbar),
        ∑ i, z i * ((α i).prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) *
          classicalValue x (c i) (a i) = 0) → z = 0 := by
  classical
  have hcomp : CompactSpace Sbar := hU.1.compactSpace
  have hpre : PreconnectedSpace Sbar := hU.1.connectedSpace.toPreconnectedSpace
  have hne : ((range (Subtype.val : U → Sbar))ᶜ).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [hU.2.2.2]; omega)
  refine linearIndependent_values_of_leading hU hu hW hspan F hF hmul hsq hforget
    (fun L p c h he => mem_span_range_of_exponent hκ L p c h he) ?_
  by_cases h03 : g = 0 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h03
    intro N L p q c a hL he ha hends hinj
    have hall : ∀ i j, i = j := fun i j => hinj (mk_eq_of_three_punctures o hU (hL i) (he i)
      (ha i) (hL j) (he j) (ha j) (hends i j))
    obtain ⟨L₀, k₀, hL₀, -⟩ := exists_isCrossingless_of_curves
      (V := (range (Subtype.val : U → Sbar))ᶜ) (γ := fun i : Fin 0 => Fin.elim0 (α := ℝ → Sbar) i)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0)
    obtain ⟨-, e, -, b, hb, hv⟩ :=
      hκ L₀ 0 k₀ hL₀ (Span.isEssentialParam_of_hasSimpleEnds hL₀ (fun p => p.1.elim0) fun i => i.elim0)
    refine ⟨fun _ => e, fun i j _ => hall i j, fun i => ?_⟩
    obtain ⟨b', hb', hval⟩ := hthree rfl rfl _ _ _ _ _ (hL i) (he i) (ha i)
    refine ⟨b' * b, mul_ne_zero hb' hb, ?_⟩
    have hzero : (fun x : DecoratedSpace (Subtype.val : U → Sbar) =>
        classicalValue x (c i) (a i) * classicalValue x (c i) (a i) *
          ∏ b' : Fin (q i) × Bool, endLength x (Straighten.endPoint (a i b'.1) b'.2)) -
        (b' * b) • F e = 0 := funext fun x => by
      have hv' := congr_fun hv x
      simp only [classicalValue, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Pi.smul_apply,
        smul_eq_mul] at hv'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hval x, mul_assoc, ← hv', mul_one, sub_self]
    rw [hzero]
    exact zero_mem _
  refine exists_leading_of_doubled hκ (fun L m γ => ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
    (a : Fin q → ℝ × ℝ → Sbar × ℝ) (A : Fin p → ℝ × ℝ → Sbar) (e : Fin q → ℂ → Sbar),
    L.IsCrossingless c a ∧ Span.HasSimpleEnds a ∧
    IsDoubling (range (Subtype.val : U → Sbar))ᶜ c a A e ∧
    (⋃ i, range (γ i)) = doubledSet A e ∧
    ∃ (L₂ : Link (range (Subtype.val : U → Sbar))ᶜ) (d : Fin m → ℝ × ℝ → Sbar × ℝ),
      L₂.IsCrossingless d Fin.elim0 ∧
      IsEssentialParam L₂ d Fin.elim0 ∧
      ∀ i, coreSet (d i) = range (γ i)) ?_ ?_
  · intro L p q c a h he ha
    obtain ⟨A, e, γ, t, hdb, -, -, -, -, -, hset, hval, -, hrest⟩ :=
      h.exists_doubling Φ o₀ hU hgn he ha
    obtain ⟨-, hsub⟩ := hrest h03
    obtain ⟨L₂, d, hL₂, he₂, hcore⟩ := hsub _ id Function.injective_id
    exact ⟨p + p + q, γ, t, 1, ⟨p, q, c, a, A, e, h, ha, hdb, hset, L₂, d, hL₂, he₂,
      fun i => congrArg range (funext fun s => hcore i s)⟩, one_ne_zero, hsub,
      fun x => by rw [hval x, one_mul]⟩
  · rintro L L' p q p' q' m m' c a c' a' γ γ' h he ha h' he' ha' hends
      ⟨p₁, q₁, c₁, a₁, A, e, h₁, ha₁, hdb, hset, L₂, d, hd, hde, hds⟩
      ⟨p₂, q₂, c₂, a₂, A', e', h₂, ha₂, hdb', hset', L₂', d', hd', hde', hds'⟩ hsum
    have hiso := hκinj L₂ L₂' m m' d d' hd hde hd' hde' (by simpa only [hds, hds'] using hsum)
    simp only [hds, hds', ← preimage_iUnion, hset, hset'] at hiso
    have hDV : ∀ {m : ℕ} {d : Fin m → ℝ × ℝ → Sbar × ℝ}
        {L₂ : Link (range (Subtype.val : U → Sbar))ᶜ},
        L₂.IsCrossingless d Fin.elim0 →
        Disjoint (⋃ i, coreSet (d i)) (range (Subtype.val : U → Sbar))ᶜ := fun {m d L₂} hd =>
      disjoint_iUnion_left.2 fun i => disjoint_left.2 fun y ⟨s, hs⟩ hy => by
        subst hs
        exact hd.core_notMem i s hy
    have hDV1 := hDV hd
    have hDV2 := hDV hd'
    simp only [hds, hds', hset, hset'] at hDV1 hDV2
    exact mk_eq_of_smoothIsotopic_doubling hne h₁ ha₁ hdb h₂ ha₂ hdb'
      (by rw [endSet_eq_image_fst_inter h₁, ← endSet_eq_image_fst_inter h,
        endSet_eq_image_fst_inter h₂, ← endSet_eq_image_fst_inter h']; exact hends)
      (isOpenEmbedding_modelMap Φ) (contMDiff_modelMap Φ) (injective_mfderiv_modelMap Φ)
      (by rw [range_modelMap]) hDV1 hDV2
      (fun i => hd.isSmoothSimpleClosedCurve_model Φ i) (hd.pairwise_disjoint_model Φ)
      (by simp only [hds, ← preimage_iUnion, hset]) hiso

end Skein.RogerYang
