import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift

/-!
# Derivations on coproducts in the gerbe of square roots

Let `d` be a coproduct of two points of the gerbe of square roots of a line on the stack of bundles.
The derivations of the family of torsors at `d` are the pairs of derivations along the two maps to
`d`.  The same holds for derivations along a map out of `d`.

* `SatakeTheory.CoarseFunctor.Presentation.bijective_precomp_of_coproduct`
* `SatakeTheory.CoarseFunctor.Presentation.bijective_ofTarget_of_coproduct`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TrivSqZeroExt
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- Maps of bundles are equal when the maps of their restrictions agree. -/
theorem Restriction.hom_ext_of_agrees {a b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) (B : Restriction C b) {m m' : a ⟶ b}
    (h : (A.hom B m).Agrees (A.hom B m')) : m = m' := by
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := m'
  obtain rfl : f = f' := CommAlgCat.hom_ext h.1
  exact A.eq_of_hom_eq B (TwoChartTorsor.Hom.ext h.2.1 h.2.2.1 h.2.2.2)

/-- The map of the restrictions of a composite, over the map of algebras of the composite. -/
theorem Restriction.agrees_comp {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) (B : Restriction C b) (D : Restriction C d) (f : a ⟶ b) (g : b ⟶ d) :
    (A.hom D (f ≫ g)).Agrees ((B.hom D g).comp (A.hom B f)) :=
  (congrArg (TwoChartTorsor.Hom.Agrees · _) (A.hom_comp B D f g)).mpr
    (TwoChartTorsor.Hom.agrees_rfl _)

/-- The map of the restrictions of the identity. -/
theorem Restriction.agrees_id {a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) : (A.hom A (𝟙 a)).Agrees (TwoChartTorsor.Hom.id A.family) :=
  (congrArg (TwoChartTorsor.Hom.Agrees · _) A.hom_id).mpr (TwoChartTorsor.Hom.agrees_rfl _)

variable {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {p b d : SquareRootPoint L}

/-- **Derivations along maps out of a coproduct in the gerbe** are pairs of derivations along the
two maps to the coproduct. -/
theorem bijective_precomp_of_coproduct (h2 : IsUnit (2 : k)) (P : Restriction C p.point)
    (B : Restriction C b.point) (D : Restriction C d.point) {i : p ⟶ d} {j : b ⟶ d}
    (hd : ∀ {y : SquareRootPoint L} (f : p ⟶ y) (g : b ⟶ y), ∃! t : d ⟶ y, i ≫ t = f ∧ j ≫ t = g)
    {z : SquareRootPoint L} (Z : Restriction C z.point) (f₀ : d ⟶ z)
    {φ₀ : d.point.algebra →ₐ[k] z.point.algebra} {h₀ : TwoChartTorsor.Hom φ₀ D.family Z.family}
    (hf₀ : (D.hom Z f₀.point).Agrees h₀) : Function.Bijective fun x : FamilyDerivation h₀ ↦
      (x.precomp (P.hom D i.point), x.precomp (B.hom D j.point)) := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily Z.family
  have hrs' : (r.comp s).Agrees (TwoChartTorsor.Hom.id Z.family) :=
    ⟨AlgHom.ext fun _ ↦ rfl, congrArg (·.1) hrs, congrArg (·.2.1) hrs, congrArg (·.2.2) hrs⟩
  -- the point of the gerbe over the dual numbers, with its reduction
  let R := z.point.algebra
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor E
  let e₀ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (TrivSqZeroExt R R), τ⟩
  let E' : Restriction C e₀ := ⟨E, q₀, q₁, hτ⟩
  obtain ⟨tr, htr⟩ := E'.exists_hom_eq Z (f := CommAlgCat.ofHom (fstHom k R R)) r
  obtain ⟨ts, hts⟩ := Z.exists_hom_eq E' (f := CommAlgCat.ofHom (inlAlgHom k R R)) s
  let r₀ : e₀ ⟶ z.point := ⟨CommAlgCat.ofHom (fstHom k R R), tr⟩
  let s₀ : z.point ⟶ e₀ := ⟨CommAlgCat.ofHom (inlAlgHom k R R), ts⟩
  replace htr : E'.hom Z r₀ = r := htr
  replace hts : Z.hom E' s₀ = s := hts
  have hsr₀ : s₀ ≫ r₀ = 𝟙 z.point := by
    rw [← htr, ← hts] at hrs'
    exact Z.hom_ext_of_agrees Z ((Z.agrees_comp E' Z s₀ r₀).trans (hrs'.trans Z.agrees_id.symm))
  obtain ⟨N, hN, sq, hsq, s₁, hs₁⟩ := exists_squareRootPoint_push z (b := e₀) s₀
  let e : SquareRootPoint L := ⟨e₀, N, hN, sq, hsq⟩
  obtain ⟨(r₁ : e ⟶ z), hr₁, (hsr₁ : s₁ ≫ r₁ = 𝟙 z)⟩ := (squareRootGerbe L).exists_factor
    (a := z) (b := e) (c := z) s₁ (𝟙 z) ((bunStack X _).p.map r₀) (by
      change (bunStack X _).p.map (𝟙 z.point) = (bunStack X _).p.map s₁.point ≫ _
      rw [hs₁, ← hsr₀]
      exact (bunStack X _).p.map_comp _ _)
  replace hr₁ : r₁.point = r₀ := (bunStack X _).hom_ext_of_factor s₀ hr₁ (by
    rw [hsr₀, ← hs₁, ← SquareRootPoint.comp_point, hsr₁]
    rfl)
  have hs : Function.Surjective ((bunStack X _).p.map r₁.point).hom := hr₁ ▸ fun x ↦ ⟨inl x, rfl⟩
  have hz : ∀ x y, ((bunStack X _).p.map r₁.point).hom x = 0 →
      ((bunStack X _).p.map r₁.point).hom y = 0 → x * y = 0 := by
    have h₀ : ∀ x y : TrivSqZeroExt R R, x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy ↦
      TrivSqZeroExt.ext (by simp [hx]) (by simp [snd_mul, hx, hy])
    exact hr₁ ▸ h₀
  -- derivations along maps to `z` are maps to this point
  have lift : ∀ {q : SquareRootPoint L} (Q : Restriction C q.point) (f : q ⟶ z)
      {φ : q.point.algebra →ₐ[k] R} {h : TwoChartTorsor.Hom φ Q.family Z.family}
      (_ : (Q.hom Z f.point).Agrees h) (x : FamilyDerivation h),
      ∃ g : q ⟶ e, g ≫ r₁ = f ∧ IsExpansion s x (Q.hom E' g.point) := by
    intro q Q f φ h hh x
    obtain ⟨g₀, F, hF⟩ := x.exists_isExpansion s
    obtain ⟨t, ht⟩ := Q.exists_hom_eq E' (f := CommAlgCat.ofHom g₀) F
    let g' : q.point ⟶ e₀ := ⟨CommAlgCat.ofHom g₀, t⟩
    replace ht : Q.hom E' g' = F := ht
    have hg' : ((E'.hom Z r₀).comp (Q.hom E' g')).Agrees h := by
      have h₁ := hF.maps_comp hrs
      rw [htr, ht]
      exact ⟨AlgHom.ext fun a ↦ (congrArg fst (hF.apply_eq a)).trans (by simp),
        congrArg (·.1) h₁, congrArg (·.2.1) h₁, congrArg (·.2.2) h₁⟩
    obtain ⟨g, ⟨hg, hgf⟩, -⟩ := existsUnique_root_lift h2 r₁ hs hz g' f
      ((congrArg (g' ≫ ·) hr₁).trans
        (Q.hom_ext_of_agrees Z ((Q.agrees_comp E' Z g' r₀).trans (hg'.trans hh.symm))))
    exact ⟨g, hgf, by rw [hg, ht]; exact hF⟩
  have unique : ∀ {q : SquareRootPoint L} (Q : Restriction C q.point) {g g' : q ⟶ e}
      {φ : q.point.algebra →ₐ[k] R} {h : TwoChartTorsor.Hom φ Q.family Z.family}
      {x : FamilyDerivation h} (_ : g ≫ r₁ = g' ≫ r₁) (_ : IsExpansion s x (Q.hom E' g.point))
      (_ : IsExpansion s x (Q.hom E' g'.point)), g = g' := by
    intro q Q g g' φ h x hgg hg hg'
    have h₁ := hg.maps_eq hg'
    have h₂ : g.point = g'.point := Q.hom_ext_of_agrees E' ⟨AlgHom.ext fun a ↦
      (hg.apply_eq a).trans (hg'.apply_eq a).symm, congrArg (·.1) h₁, congrArg (·.2.1) h₁,
      congrArg (·.2.2) h₁⟩
    exact (existsUnique_root_lift h2 r₁ hs hz g'.point (g' ≫ r₁) rfl).unique ⟨h₂, hgg⟩ ⟨rfl, rfl⟩
  have comp : ∀ {q : SquareRootPoint L} (Q : Restriction C q.point) (f : q ⟶ d) {t : d ⟶ e}
      {x : FamilyDerivation h₀} (_ : IsExpansion s x (D.hom E' t.point)),
      IsExpansion s (x.precomp (Q.hom D f.point)) (Q.hom E' (f ≫ t).point) :=
    fun Q f t x hx ↦ (congrArg (IsExpansion s _) (Q.hom_comp D E' f.point t.point)).mpr
      (hx.precomp (Q.hom D f.point))
  refine ⟨fun x x' h ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hx⟩ := lift D f₀ hf₀ x
    obtain ⟨t', ht', hx'⟩ := lift D f₀ hf₀ x'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₃ : ∀ {q : SquareRootPoint L} (f : q ⟶ d), (f ≫ t') ≫ r₁ = (f ≫ t) ≫ r₁ := fun f ↦ by
      rw [Category.assoc, Category.assoc, ht, ht']
    obtain rfl : t = t' := (hd (i ≫ t) (j ≫ t)).unique ⟨rfl, rfl⟩
      ⟨unique P (h₃ i) (comp P i hx') (h₁.subst (motive := (IsExpansion s · _)) (comp P i hx)),
        unique B (h₃ j) (comp B j hx') (h₂.subst (motive := (IsExpansion s · _)) (comp B j hx))⟩
    exact hx.eq_of_maps_eq hx' rfl rfl
  · have hc : ∀ {q : SquareRootPoint L} (Q : Restriction C q.point) (m : q ⟶ d),
        (Q.hom Z (m ≫ f₀).point).Agrees (h₀.comp (Q.hom D m.point)) := fun Q m ↦
      (Q.agrees_comp D Z m.point f₀.point).trans (hf₀.comp_right _)
    obtain ⟨f, hf, hy⟩ := lift P (i ≫ f₀) (hc P i) y
    obtain ⟨g, hg, hz⟩ := lift B (j ≫ f₀) (hc B j) z
    obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hd f g
    have ht : t ≫ r₁ = f₀ := (hd (i ≫ f₀) (j ≫ f₀)).unique
      ⟨by rwa [← Category.assoc], by rwa [← Category.assoc]⟩ ⟨rfl, rfl⟩
    have h₁ : t.point ≫ r₀ = f₀.point :=
      (congrArg (t.point ≫ ·) hr₁.symm).trans (congrArg SquareRootPoint.Hom.point ht)
    have h₂ := (D.agrees_comp E' Z t.point r₀).symm.trans (h₁ ▸ hf₀)
    rw [htr] at h₂
    obtain ⟨x, hx⟩ := exists_isExpansion_of_hom (h := h₀) hrs
      (D.hom E' t.point) h₂.1 (Prod.ext h₂.2.1 (Prod.ext h₂.2.2.1 h₂.2.2.2))
    exact ⟨x, Prod.ext ((comp P i hx).eq_of_maps_eq hy rfl rfl)
      ((comp B j hx).eq_of_maps_eq hz rfl rfl)⟩

/-- **Derivations on a coproduct in the gerbe** are pairs of derivations along the two maps. -/
theorem bijective_ofTarget_of_coproduct (h2 : IsUnit (2 : k)) (P : Restriction C p.point)
    (B : Restriction C b.point) (D : Restriction C d.point) {i : p ⟶ d} {j : b ⟶ d}
    (hd : ∀ {y : SquareRootPoint L} (f : p ⟶ y) (g : b ⟶ y), ∃! t : d ⟶ y, i ≫ t = f ∧ j ≫ t = g) :
    Function.Bijective fun x : Atiyah D.family ↦
      (FamilyDerivation.ofTarget (P.hom D i.point) x,
        FamilyDerivation.ofTarget (B.hom D j.point) x) :=
  bijective_precomp_of_coproduct h2 P B D hd D (𝟙 d) D.agrees_id

end SatakeTheory.CoarseFunctor.Presentation

end
