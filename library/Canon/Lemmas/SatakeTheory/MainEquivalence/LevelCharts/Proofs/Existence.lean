import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Exists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Automorphisms
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FibreCoordinates
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.LocalFrames
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.UniversalFrame

/-!
# Level charts reach every point

The charts of framed bundles reach every point of the gerbe of square roots on the stack of bundles.
Near each prime such a chart has a level frame of an order greater than twice its twist.  The
universal level frame over it has no automorphisms that fix the frame, so it has functions, near
each prime, with which it is a level chart.

## Main result

* `SatakeTheory.MainEquivalence.exists_levelCharts`
-/

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry (ClassicalPrestack CoordinateSystem)
open HopfAlgebra (IsSelfPairing)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

section Prestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- A map of algebras with a retraction, with the property `P`, is the map of algebras of a map of
points with the property `P`, and there is a map of points back. -/
private theorem exists_retraction (b : X.obj) {P : ∀ S : CommAlgCat.{u} k, (X.p.obj b ⟶ S) → Prop}
    {S : CommAlgCat.{u} k} {f : X.p.obj b ⟶ S} (hP : P S f) {f' : S ⟶ X.p.obj b}
    (hf : f ≫ f' = 𝟙 _) : ∃ (z : X.obj) (s : b ⟶ z), P _ (X.p.map s) ∧ Nonempty (z ⟶ b) := by
  obtain ⟨z, s, hs⟩ := X.exists_lift b f
  obtain rfl := IsHomLift.codomain_eq X.p f s
  obtain rfl := IsHomLift.eq_of_isHomLift X.p f s
  obtain ⟨r, -, -⟩ := X.exists_factor s (𝟙 b) f' (by rw [hf, CategoryTheory.Functor.map_id])
  exact ⟨z, s, hP, ⟨r⟩⟩

/-- Near the prime `q` the point `a` has a localisation with the property `P`. -/
private def HasAway (P : X.obj → Prop) (a : X.obj) (q : PrimeSpectrum (X.p.obj a)) : Prop :=
  ∃ (b : X.obj) (t : a ⟶ b) (g : X.p.obj a)
    (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj b), g ∉ q.asIdeal ∧
      X.p.map t = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom ∧ P b

/-- Localisations with a property reach the same points. -/
private theorem isLocallyReached_subtype {P : X.obj → Prop} {Λ : Type w} {p : Λ → X.obj}
    (h : ∀ l q, HasAway P (p l) q) {x : X.obj} (hx : X.IsLocallyReached RingHom.Smooth p x) :
    X.IsLocallyReached RingHom.Smooth (Subtype.val : {b // P b} → X.obj) x :=
  isLocallyReached_away hx fun l q ↦
    let ⟨b, t, g, e, hg, ht, hb⟩ := h l q
    ⟨⟨b, hb⟩, t, g, e, hg, ht⟩

/-- The point `z` has the property `P` near each prime. -/
private def IsLocally (P : X.obj → Prop) (z : X.obj) : Prop :=
  X.HasInfinitesimalLifting z ∧ Algebra.Smooth k (X.p.obj z) ∧
    ∀ q : PrimeSpectrum (X.p.obj z), ∃ g ∉ q.asIdeal, ∀ {a : X.obj} (m : z ⟶ a),
      (X.p.map m).hom.toRingHom.FormallyEtale → IsUnit ((X.p.map m).hom g) → P a

/-- If points that have a property near each prime reach localisations of charts, then the points of
these charts are reached by charts with the property. -/
private theorem exists_charts {P : X.obj → Prop} {Λ : Type w} {p : Λ → X.obj}
    (h : ∀ l q, HasAway (fun b ↦ ∃ z, Nonempty (z ⟶ b) ∧ IsLocally P z) (p l) q) :
    ∃ (Λ' : Type (u + 1)) (a : Λ' → X.obj),
      (∀ x, X.IsLocallyReached RingHom.Smooth p x → X.IsLocallyReached RingHom.Smooth a x) ∧
      ∀ l, X.HasInfinitesimalLifting (a l) ∧ Algebra.Smooth k (X.p.obj (a l)) ∧
        (∃ m, Nonempty (CoordinateSystem k (X.p.obj (a l)) (Fin m))) ∧ P (a l) := by
  let P' (w : X.obj) : Prop := X.HasInfinitesimalLifting w ∧ Algebra.Smooth k (X.p.obj w) ∧
    ∀ {a : X.obj} (m : w ⟶ a), (X.p.map m).hom.toRingHom.FormallyEtale → P a
  have h₁ (z : {z // IsLocally P z}) (q : PrimeSpectrum (X.p.obj z.1)) : HasAway P' z.1 q := by
    obtain ⟨z, hz, hzs, hP⟩ := z
    obtain ⟨g, hg, hP⟩ := hP q
    obtain ⟨b, t, e, ht, hts, -⟩ := exists_away z hg
    refine ⟨b, t, g, e, hg, ht, hz.away t g e ht, smooth_of_hom t hts, fun m hm ↦ hP (t ≫ m) ?_ ?_⟩
    · rw [Functor.map_comp]
      exact (formallyEtale_of_away ht).comp hm
    · rw [Functor.map_comp, ht]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map
        e.hom.hom).map (X.p.map m).hom
  obtain ⟨Λ', a, ha, hΛ⟩ := exists_coordinateCharts (Subtype.val : {w // P' w} → X.obj)
    fun w ↦ w.2.2.1
  refine ⟨Λ', a, fun x hx ↦ ha x (isLocallyReached_subtype h₁ fun q ↦ ?_), fun l ↦ ?_⟩
  · obtain ⟨d, f, hf, hq, ⟨b, z, ⟨t⟩, hz⟩, ⟨f'⟩⟩ := isLocallyReached_subtype h hx q
    exact ⟨d, f, hf, hq, ⟨z, hz⟩, ⟨t ≫ f'⟩⟩
  · obtain ⟨hcoord, ⟨w, hw, hws, hP⟩, m, f, e, hm⟩ := hΛ l
    have : Algebra.Smooth k (Localization.Away f) := .comp k (X.p.obj w) _
    exact ⟨hw.away m f e hm, .of_equiv (CommAlgCat.algEquivOfIso e), hcoord,
      hP m (formallyEtale_of_away hm)⟩

end Prestack

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {n : ℕ} {c : Fin n → Fin n → H}

/-- Points of the gerbe with a generator of the root which are level charts. -/
private def IsLevelPoint (C : TwoChartCover X.hom) (c : Fin n → Fin n → H)
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (a : SquareRootPoint L) :
    Prop :=
  (∃ δ : a.root, Submodule.span ((bunStack X _).p.obj a.point) {δ} = ⊤) ∧
    ∃ (A : Restriction C a.point) (N r : ℕ)
      (φ : Fin (n * Module.finrank k (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})) →
        EvalModule A.family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N}))
      (x : Fin r → a.point.algebra), 0 < N ∧ IsLevelChart A.family φ x

variable {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hσ hc htop

/-- Near each prime a chart of framed bundles is reached by a point with a level frame which is
locally a level chart. -/
private theorem hasAway_isLevelPoint {C : TwoChartCover X.hom}
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {m : ℤ} {a : ℕ}
    {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L} {P : Restriction C p.point}
    {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root} (hp : IsGerbeChart Q P v y δ)
    (hlift : (squareRootGerbe L).HasInfinitesimalLifting p) (hsm : Algebra.Smooth k p.point.algebra)
    (q : PrimeSpectrum p.point.algebra) :
    HasAway (X := squareRootGerbe L)
      (fun b ↦ ∃ z, Nonempty (z ⟶ b) ∧ IsLocally (IsLevelPoint C c) z) p q := by
  obtain ⟨N, hN, hN0⟩ : ∃ N : ℕ, 2 * m < N ∧ 0 < N := ⟨(2 * m).toNat + 1, by lia, by lia⟩
  obtain ⟨g, hg, φ₁, hφ₁⟩ := exists_isLevelFrame P.family hc N q
  obtain ⟨b, t, e, ht, hts, -⟩ := exists_away (X := squareRootGerbe L) p hg
  change SquareRootPoint L at b
  change p ⟶ b at t
  have hu : IsUnit (t.point.map.hom g) := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map e.hom.hom
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht) g).symm ▸ this
  let B := restriction C b.point
  have hφ₀ := hφ₁ (P.hom B t.point) hu
  obtain ⟨θ, hθ⟩ := exists_isConstantAlgebra_of_away hc hp B ht
  obtain ⟨R, _, _, f, f', hf, hff, huniv⟩ := exists_universalLevelFrame hc hφ₀
  obtain ⟨z, s, ⟨hss, huniv⟩, hzb⟩ := exists_retraction (X := squareRootGerbe L) b
    (P := fun S f ↦ f.hom.toRingHom.Smooth ∧ ∀ {T' : TwoChartTorsor H C.toTwoChartCurve S}
      (h : TwoChartTorsor.Hom f.hom B.family T'),
      ∃ φ : Fin _ → EvalModule T'.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N}), IsLevelFrame T' φ ∧
        ∀ {S' : Type u} [CommRing S'] [Algebra k S'] {f' : S →ₐ[k] S'} {T'' : TwoChartTorsor H _ S'}
          (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
            (D.precomp h, (fun j ↦ D.eval₀ (φ j) : Fin _ → EvalModule T''.P₀ c _)))
    (f := CommAlgCat.ofHom f) ⟨hf, huniv⟩ (f' := CommAlgCat.ofHom f')
    (CommAlgCat.hom_ext (AlgHom.ext hff))
  have hz := hasInfinitesimalLifting_of_smooth (hasInfinitesimalLifting_of_smooth hlift t hts) s hss
  have hzs : Algebra.Smooth k ((squareRootGerbe L).p.obj z) := by
    have : Algebra.Smooth k ((squareRootGerbe L).p.obj p) := hsm
    have := smooth_of_hom (V := squareRootGerbe L) t hts
    exact smooth_of_hom (V := squareRootGerbe L) s hss
  change SquareRootPoint L at z
  change b ⟶ z at s
  refine ⟨b, t, g, e, hg, ht, z, hzb, hz, hzs, fun q ↦ ?_⟩
  let Z := restriction C z.point
  obtain ⟨φ, hφ, hbij⟩ := huniv (B.hom Z s.point)
  have h1 := (B.hom Z s.point).isGenerating hc ((P.hom B t.point).isGenerating hc
    (TwoChartTorsor.isGenerating_of_isFrame hc hp.surjective_cech hp.isFrame))
  obtain ⟨g', hg', x, hx⟩ := exists_isLevelChart hθ hc (B.hom Z s.point) hφ hbij
    (fun D hD hD' ↦ eq_zero_of_eval₀_eq_zero hσ hc htop (fun i ↦
      (B.hom Z s.point).mapPair_mem_sections ((P.hom B t.point).mapPair_mem_sections
        (hp.isFrame.mem i))) h1 hN hφ D hD hD') q
  refine ⟨g', hg', fun {a} m hm hu ↦ ?_⟩
  change SquareRootPoint L at a
  change z ⟶ a at m
  let A := restriction C a.point
  exact ⟨⟨_, span_root_eq_top m (span_root_eq_top s (span_root_eq_top t hp.span_eq_top))⟩, A, N, _,
    _, _, hN0, hx (Z.hom A m.point) hm hu⟩

variable [Algebra.Smooth k H] (C : TwoChartCover X.hom)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- **Level charts reach every point** of the gerbe of square roots. -/
theorem exists_levelCharts (hdet : (Matrix.of c).det = 1) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (Λ : Type (u + 1)) (a : Λ → SquareRootPoint L),
      (∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth a x) ∧
      ∀ l, (squareRootGerbe L).HasInfinitesimalLifting (a l) ∧
        Algebra.Smooth k (a l).point.algebra ∧
        (∃ m, Nonempty (CoordinateSystem k (a l).point.algebra (Fin m))) ∧
        (∃ δ : (a l).root, Submodule.span ((bunStack X _).p.obj (a l).point) {δ} = ⊤) ∧
        ∃ (A : Restriction C (a l).point) (N r : ℕ)
          (φ : Fin (n * Module.finrank k
              (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})) →
            EvalModule A.family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N}))
          (x : Fin r → (a l).point.algebra), 0 < N ∧ IsLevelChart A.family φ x := by
  -- the charts of framed bundles at all twists
  choose a ha using fun l : ℕ ↦ exists_isFrameLength C.toTwoChartCurve hc hdet hμ htop l
  have Q (l : ℕ) : FrameScheme C.toTwoChartCurve c l (a l) :=
    (exists_frameScheme hσ hc hμ htop l (a l)).some
  choose p P v y δ hp hlift hsm using fun l ↦ exists_isGerbeChart L hc hμ (Q l)
  obtain ⟨Λ, b, hb, hΛ⟩ := exists_charts (X := squareRootGerbe L) (P := IsLevelPoint C c)
    (p := fun l : ULift.{u + 1} ℕ ↦ p l.down) fun l q ↦
      hasAway_isLevelPoint hσ hc htop (hp l.down) (hlift _) (hsm _) q
  exact ⟨Λ, b, fun x ↦ hb x (isLocallyReached_of_isGerbeChart hc
    (m := fun l : ULift.{u + 1} ℕ ↦ (l.down : ℤ)) (fun M ↦ ⟨⟨M.toNat⟩, M.self_le_toNat⟩)
      (fun l ↦ ha l.down) (fun l ↦ hp l.down) x), hΛ⟩

end SatakeTheory.MainEquivalence
