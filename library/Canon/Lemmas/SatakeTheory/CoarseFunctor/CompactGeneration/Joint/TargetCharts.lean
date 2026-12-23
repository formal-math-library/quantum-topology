import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.OpenLocus

/-!
# The charts of framed bundles reach every point of the gerbe

Every bundle has no first cohomology after a large twist, so locally it has a frame there, of a
length that depends on the twist only, and its square root has a generator.  So every point of the
gerbe of square roots receives locally a map from the charts of framed bundles, and from
localisations of these charts that cover them.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.IsFrameLength`: the length of the frames at a twist.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isFrameLength`: it exists.
* `SatakeTheory.CoarseFunctor.Joint.isLocallyReached_of_isGerbeChart`: the charts reach every point.
* `SatakeTheory.CoarseFunctor.Joint.exists_coordinateCharts`: localisations with coordinates that
  reach the same points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FrameScheme)
open LanglandsStatement DerivedGeometry
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor.Joint

section Length

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- The frames at the twist `m` have length `a`: where a family has no first cohomology one twist
below it has locally a frame of this length. -/
def IsFrameLength (C : TwoChartCurve k) (c : Fin n → Fin n → H) (m : ℤ) (a : ℕ) : Prop :=
  ∀ {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R),
    Function.Surjective (T.cech c (m - 1)) → ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ g ∈ s, ∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S}
        {T' : TwoChartTorsor H C S}, Hom f T T' → IsUnit (f g) →
          ∃ v : Fin a → T'.P₀.rows c × T'.P₁.rows c, T'.IsFrame c m v

/-- **The frames at a twist have one length.** -/
theorem exists_isFrameLength [IsAlgClosed k] [Algebra.FinitePresentation k H]
    (C : TwoChartCurve k) {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) :
    ∃ a, IsFrameLength C c m a := by
  obtain ⟨a, ha⟩ := exists_openLocus C hc hdet m
  refine ⟨a, fun {R} _ _ T hT ↦ ?_⟩
  obtain ⟨S₀, T₀, hS₀, ⟨h₀⟩⟩ := T.exists_descend hc hμ htop
  have : Algebra.FiniteType k S₀ := (Subalgebra.fg_iff_finiteType _).1 hS₀
  obtain ⟨s, hs, hfr⟩ := ha T₀
  refine ⟨S₀.val '' s, (hs h₀).1 hT, ?_⟩
  rintro _ ⟨g, hg, rfl⟩ S _ _ f T' h hu
  exact hfr g hg (h.comp h₀) hu

end Length

section Away

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- A point at the localisation of another one at an element outside a prime. -/
theorem exists_away (x : X.obj) {q : PrimeSpectrum (X.p.obj x)} {g : X.p.obj x}
    (hg : g ∉ q.asIdeal) :
    ∃ (b : X.obj) (m : x ⟶ b) (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj b),
      X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        q ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso x
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj x) (Localization.Away g)))
  have he : (X.p.map m).hom.toRingHom =
      (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
        (algebraMap (X.p.obj x) (Localization.Away g)) := by
    rw [hm]
    rfl
  refine ⟨b, m, e, hm, ?_, ?_⟩
  · rw [he]
    exact (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)).comp
      (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  · obtain ⟨q', rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hg
    refine ⟨PrimeSpectrum.comap e.inv.hom.toRingHom q', PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)⟩
    rw [hm]
    change e.inv.hom (e.hom.hom (algebraMap _ _ r)) ∈ q'.asIdeal ↔ algebraMap _ _ r ∈ q'.asIdeal
    rw [← CommAlgCat.comp_apply, e.hom_inv_id]
    rfl

/-- **Localisations of charts that cover them reach the same points.** -/
theorem isLocallyReached_away {Λ : Type w} {a : Λ → X.obj} {x : X.obj}
    (hx : X.IsLocallyReached RingHom.Smooth a x) {Λ' : Type*} {b : Λ' → X.obj}
    (hb : ∀ l (q : PrimeSpectrum (X.p.obj (a l))), ∃ (i : Λ') (m : a l ⟶ b i) (g : X.p.obj (a l))
      (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj (b i)), g ∉ q.asIdeal ∧
        X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom) :
    X.IsLocallyReached RingHom.Smooth b x := fun q ↦ by
  obtain ⟨c, m, hm, ⟨q', rfl⟩, l, ⟨t⟩⟩ := hx q
  obtain ⟨i, j, g, e, hg, hj⟩ := hb l (PrimeSpectrum.comap (X.p.map t).hom.toRingHom q')
  obtain ⟨d, m', e', hm', hs, q'', rfl⟩ := exists_away c (g := (X.p.map t).hom g) hg
  have hu : IsUnit ((X.p.map (t ≫ m')).hom g) := by
    rw [Functor.map_comp, hm']
    exact (IsLocalization.Away.algebraMap_isUnit ((X.p.map t).hom g)).map e'.hom.hom
  let f : CommAlgCat.of k (Localization.Away g) ⟶ X.p.obj d :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers g)
      (f := (X.p.map (t ≫ m')).hom) (fun ⟨_, n, hn⟩ ↦ by subst hn; rw [map_pow]; exact hu.pow n))
  obtain ⟨s, -, -⟩ := X.exists_factor j (t ≫ m') (e.inv ≫ f) (by
    rw [hj, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  refine ⟨d, m ≫ m', ?_, ⟨q'', ?_⟩, i, ⟨s⟩⟩
  · rw [Functor.map_comp]
    exact hm.comp hs
  · rw [Functor.map_comp]
    rfl

/-- **Smooth charts have localisations with coordinates** that reach the same points. -/
theorem exists_coordinateCharts {Λ : Type w} (a : Λ → X.obj)
    (ha : ∀ l, Algebra.Smooth k (X.p.obj (a l))) :
    ∃ (Λ' : Type (max u w)) (b : Λ' → X.obj),
      (∀ x, X.IsLocallyReached RingHom.Smooth a x → X.IsLocallyReached RingHom.Smooth b x) ∧
      ∀ i, (∃ n, Nonempty (CoordinateSystem k (X.p.obj (b i)) (Fin n))) ∧
        ∃ (l : Λ) (m : a l ⟶ b i) (g : X.p.obj (a l))
          (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj (b i)), X.p.map m =
            CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom := by
  choose s hs hcoord using fun l ↦
    have := ha l
    exists_finset_coordinates (k := k) (A := X.p.obj (a l)) (X.p.obj (a l))
  choose b m e hm using fun i : Σ l, s l ↦ X.exists_lift_iso (a i.1)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj (a i.1)) (Localization.Away i.2.1)))
  refine ⟨Σ l, s l, b, fun x hx ↦ isLocallyReached_away hx fun l q ↦ ?_, fun i ↦
    ⟨?_, i.1, m i, i.2, e i, hm i⟩⟩
  · obtain ⟨g, hg, hgq⟩ : ∃ g ∈ s l, g ∉ q.asIdeal := by
      by_contra! hle
      exact q.isPrime.ne_top (top_unique (hs l ▸ Ideal.span_le.2 hle))
    let i : Σ l, s l := ⟨l, g, hg⟩
    exact ⟨i, m i, g, e i, hgq, hm i⟩
  · obtain ⟨⟨n, ⟨c⟩⟩, -⟩ := hcoord i.1 _ i.2.2 (Localization.Away i.2.1)
    exact ⟨n, c.nonempty_of_algEquiv (CommAlgCat.algEquivOfIso (e i))⟩

end Away

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **The charts of framed bundles at large twists reach every point of the gerbe.** -/
theorem isLocallyReached_of_isGerbeChart (hc : FDComod.IsComatrix (k := k) c) {Λ : Type*}
    {m : Λ → ℤ} (hm : ∀ m₀, ∃ l, m₀ ≤ m l) {a : Λ → ℕ}
    (ha : ∀ l, IsFrameLength C.toTwoChartCurve c (m l) (a l))
    {Q : ∀ l, FrameScheme C.toTwoChartCurve c (m l) (a l)} {p : Λ → SquareRootPoint L}
    {P : ∀ l, Restriction C (p l).point}
    {v : ∀ l, Fin (a l) → (P l).family.P₀.rows c × (P l).family.P₁.rows c}
    {y : ∀ l, Fin (Nat.card (Q l).ι) → (p l).point.algebra} {δ : ∀ l, (p l).root}
    (h : ∀ l, IsGerbeChart (Q l) (P l) (v l) (y l) (δ l)) (x : SquareRootPoint L) :
    (squareRootGerbe L).IsLocallyReached RingHom.Smooth p x := by
  intro (q : PrimeSpectrum ((bunStack X _).p.obj x.point))
  let R := restriction C x.point
  obtain ⟨m₀, hm₀⟩ := R.family.exists_surjective_cech hc
  obtain ⟨l, hl⟩ := hm (m₀ + 1)
  have hT : Function.Surjective (R.family.cech c (m l - 1)) := hm₀ _ (by omega)
  obtain ⟨s, hs, hfr⟩ := ha l R.family hT
  obtain ⟨g, hg, hgq⟩ : ∃ g ∈ s, g ∉ q.asIdeal := by
    by_contra! hle
    exact q.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.2 hle))
  obtain ⟨ξ, φ, hφ⟩ := exists_dual_apply_notMem (M := x.root) q
  let r : x.point.algebra := φ ξ
  -- localise where there are a frame and a generator of the root
  have h₀ := exists_away (X := squareRootGerbe L) x (q := q) (g := g * r)
    fun hmem ↦ (q.isPrime.mem_or_mem hmem).elim hgq hφ
  obtain ⟨b, t, e, ht, hsm, hq⟩ := h₀
  change SquareRootPoint L at b
  change x ⟶ b at t
  let B := restriction C b.point
  have hu : IsUnit (t.point.map.hom (g * r)) := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g * r))
      (g * r)).map e.hom.hom
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht) (g * r)).symm ▸ this
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨v₁, hv₁⟩ := hfr g hg (R.hom B t.point) hu.1
  have hB := (R.hom B t.point).surjective_cech hc hT
  obtain ⟨z, hz, -⟩ := (Q l).existsUnique_point hB hv₁
  have h₁ := (Ideal.eq_top_iff_one _).1 ((Q l).span_eq_top hB hv₁ hz)
  rw [← range_comp_partFunctions, Ideal.mem_span_range_iff_exists_fun] at h₁
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨f, -, -⟩ := (h l).existsUnique_hom B hB hv₁ hz y₁
    (isUnit_iff_exists_inv.2 ⟨1, by simpa [mul_comm] using hy₁⟩)
    (span_singleton_eq_top t.root t.root_smul t.span_range_root ξ φ hu.2)
  exact ⟨b, t, hsm, hq, l, ⟨f⟩⟩

end SatakeTheory.CoarseFunctor.Joint

end
