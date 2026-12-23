import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.FrameChart

/-!
# The chart of framed bundles as a bundle over an algebra

The chart over the scheme of framed families at a twist carries a bundle. The maps from it to a
bundle without first cohomology one twist below are the frames of that bundle with a vector that
pairs with the functions of the parts to a unit.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.IsChartPoint`: the universal property.
* `SatakeTheory.CoarseFunctor.Presentation.chartBundle`: the bundle, with its family on the two charts
  of the curve `SatakeTheory.CoarseFunctor.Presentation.chartRestriction`.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.isChartPoint_chartRestriction`: the maps out of it.
* `SatakeTheory.CoarseFunctor.Presentation.IsChartPoint.hasInfinitesimalLifting`: lifting.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ}
  {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a}

/-- The maps out of the bundle `w` with the frame `v` and the coordinates `y` are the framed
bundles with coordinates that pair with the functions of the parts to a unit. -/
structure IsChartPoint (Q : FrameScheme C.toTwoChartCurve c m a)
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (W : Restriction C w)
    (v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c)
    (y : Fin (Nat.card Q.ι) → w.algebra) : Prop where
  /-- There is no first cohomology one twist below. -/
  surjective_cech : Function.Surjective (W.family.cech c (m - 1))
  /-- The frame is one. -/
  isFrame : W.family.IsFrame c m v
  /-- The coordinates pair with the functions of the parts to a unit. -/
  isUnit {x : Q.A →ₐ[k] w.algebra} (hx : Q.IsPoint x W.family v) :
    IsUnit (∑ i, x (partFunctions Q i) * y i)
  /-- The universal property. -/
  existsUnique_hom {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b)
    (hb : Function.Surjective (B.family.cech c (m - 1)))
    {v₁ : Fin a → B.family.P₀.rows c × B.family.P₁.rows c} (hv : B.family.IsFrame c m v₁)
    {x : Q.A →ₐ[k] b.algebra} (hx : Q.IsPoint x B.family v₁) (y₁ : Fin (Nat.card Q.ι) → b.algebra)
    (hy : IsUnit (∑ i, x (partFunctions Q i) * y₁ i)) :
    ∃! g : w ⟶ b, (W.hom B g).mapPair ∘ v = v₁ ∧ ∀ i, g.map.hom (y i) = y₁ i

/-- The universal property in terms of families on the two charts of the curve. -/
theorem IsChartPoint.of_family {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {W : Restriction C w} {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → w.algebra} (hW : Function.Surjective (W.family.cech c (m - 1)))
    (hv : W.family.IsFrame c m v) {x : Q.A →ₐ[k] w.algebra} (hx : Q.IsPoint x W.family v)
    (hy : IsUnit (∑ i, x (partFunctions Q i) * y i))
    (hex : ∀ {S : CommAlgCat.{u} k} (T : TwoChartTorsor H C.toTwoChartCurve S)
      (v₁ : Fin a → T.P₀.rows c × T.P₁.rows c) (x : Q.A →ₐ[k] S) (y₁ : Fin (Nat.card Q.ι) → S),
      Function.Surjective (T.cech c (m - 1)) → T.IsFrame c m v₁ → Q.IsPoint x T v₁ →
      IsUnit (∑ i, x (partFunctions Q i) * y₁ i) →
      ∃ (ψ : w.algebra ⟶ S) (h : Hom ψ.hom W.family T), h.mapPair ∘ v = v₁ ∧
        ∀ i, ψ.hom (y i) = y₁ i)
    (hext : ∀ {S : CommAlgCat.{u} k} {T : TwoChartTorsor H C.toTwoChartCurve S}
      {ψ ψ' : w.algebra ⟶ S} (h : Hom ψ.hom W.family T) (h' : Hom ψ'.hom W.family T),
      h.mapPair ∘ v = h'.mapPair ∘ v → (∀ i, ψ.hom (y i) = ψ'.hom (y i)) →
        ψ = ψ' ∧ h.maps = h'.maps) : IsChartPoint Q W v y where
  surjective_cech := hW
  isFrame := hv
  isUnit hx' := by rwa [(Q.existsUnique_point hW hv).unique hx' hx]
  existsUnique_hom {b} B hb v₁ hv₁ x hx y₁ hy₁ := by
    have h₁ := hex B.family v₁ x y₁ hb hv₁ hx hy₁
    obtain ⟨ψ, h, hh, hψ⟩ := h₁
    have h₂ := W.exists_hom_eq B h
    obtain ⟨t, rfl⟩ := h₂
    refine ⟨⟨ψ, t⟩, ⟨hh, hψ⟩, ?_⟩
    rintro ⟨ψ', t'⟩ ⟨hg, hgy⟩
    obtain ⟨rfl, e⟩ := hext (W.hom B ⟨ψ', t'⟩) (W.hom B ⟨ψ, t⟩) (hg.trans hh.symm)
      fun i ↦ (hgy i).trans (hψ i).symm
    simp only [Hom.maps, Prod.mk.injEq] at e
    exact W.eq_of_hom_eq B (Hom.ext e.1 e.2.1 e.2.2)

/-- **The chart lifts along square-zero thickenings.** -/
theorem IsChartPoint.hasInfinitesimalLifting (hc : FDComod.IsComatrix (k := k) c)
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {W : Restriction C w}
    {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.algebra}
    (h : IsChartPoint Q W v y) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w := by
  intro (t : BunPoint X _) (t₀ : BunPoint X _) (p : t ⟶ t₀) hs hz (f : w ⟶ t₀)
  replace hs : Function.Surjective p.map.hom := hs
  have hI : RingHom.ker p.map.hom ≤ Ideal.jacobson ⊥ := fun x hx ↦
    Ideal.radical_le_jacobson (mem_nilradical.2 ⟨2, (pow_two x).trans (hz x x hx hx)⟩)
  obtain ⟨T⟩ : Nonempty (Restriction C t) := ⟨restriction C t⟩
  obtain ⟨T₀⟩ : Nonempty (Restriction C t₀) := ⟨restriction C t₀⟩
  let P := T.hom T₀ p
  let F := W.hom T₀ f
  have hT₀ := F.surjective_cech hc h.surjective_cech
  have hv₀ := F.isFrame hc (surjective_cech_mono h.surjective_cech (by omega)) h.isFrame
  have hT := P.surjective_cech_of_ker_le hc hs hI hT₀
  obtain ⟨v₁, hv₁, hP⟩ := P.exists_frame_lift hc hs hI (surjective_cech_mono hT (by omega)) hv₀
  choose y₁ hy₁ using fun i ↦ hs (f.map.hom (y i))
  have hx := Q.existsUnique_point hT hv₁
  obtain ⟨x, hx, -⟩ := hx
  have hx₀ := Q.existsUnique_point h.surjective_cech h.isFrame
  obtain ⟨x₀, hx₀, -⟩ := hx₀
  have e : p.map.hom.comp x = f.map.hom.comp x₀ :=
    (Q.existsUnique_point hT₀ hv₀).unique (hP ▸ Q.map P hx) (Q.map F hx₀)
  have hu₀ := (h.isUnit hx₀).map f.map.hom
  simp only [map_sum, map_mul] at hu₀
  have hu : IsUnit (∑ i, x (partFunctions Q i) * y₁ i) := by
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu₀
    obtain ⟨z, rfl⟩ := hs z
    refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hI ?_))
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, ← hz, map_mul, map_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).trans
      (congrArg₂ (· * ·) (DFunLike.congr_fun e _) (hy₁ i)))
  obtain ⟨g, ⟨hg, hgy⟩, -⟩ := h.existsUnique_hom T hT hv₁ hx y₁ hu
  refine ⟨g, (h.existsUnique_hom T₀ hT₀ hv₀ (Q.map F hx₀) _ hu₀).unique
    ⟨(funext fun j ↦ ?_).trans hP, fun i ↦ (congrArg p.map.hom (hgy i)).trans (hy₁ i)⟩
    ⟨rfl, fun i ↦ rfl⟩⟩
  exact (congrArg (fun E ↦ E.mapPair (v j)) (W.hom_comp T T₀ g p)).trans
    ((Hom.mapPair_comp _ _ _).trans (congrArg P.mapPair (congrFun hg j)))

variable (Q) in
/-- The bundle on the chart. -/
def chartBundle : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
  ⟨.of k (ChartRing Q), (exists_isRealisation_torsor (chartFamily Q)).choose⟩

variable (Q) in
/-- The family on the chart consists of the restrictions of the bundle on the chart. -/
def chartRestriction : Restriction C (chartBundle Q) :=
  let h := (exists_isRealisation_torsor (chartFamily Q)).choose_spec
  ⟨chartFamily Q, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- **The maps out of the bundle on the chart.** -/
theorem isChartPoint_chartRestriction (hc : FDComod.IsComatrix (k := k) c) :
    IsChartPoint Q (chartRestriction Q) (chartFrame Q) (PairingAlgebra.coord _) := by
  refine .of_family (surjective_cech_chartFamily Q) (isFrame_chartFrame Q) (isPoint_chartFrame Q)
    (PairingAlgebra.isUnit_sum (partFunctions Q)) (fun {S} T v₁ x y₁ hT hv hx hy ↦ ?_)
    (fun {S T ψ ψ'} h h' hv hy ↦ ?_)
  · have h₁ := (exists_hom_chartFamily_iff hT hv hx y₁).2 hy
    obtain ⟨ψ, h, hh, hψ⟩ := h₁
    exact ⟨CommAlgCat.ofHom ψ, h, funext hh, hψ⟩
  · obtain ⟨e, e'⟩ := maps_chartFamily_eq hc h h' (congrFun hv) hy
    exact ⟨CommAlgCat.hom_ext e, e'⟩

end SatakeTheory.CoarseFunctor.Presentation

end
