import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalDerivations
import Mathlib.RingTheory.RingHom.Etale

/-!
# The coproducts of the chart of the gerbe with a point

Where the bundle under a point of the gerbe has a frame, the coproduct of the point with the chart
of framed bundles is given by an invertible matrix, a unit and the coordinates. The constant
derivations of the chart act on the matrix and the unit by constants. The localisations are allowed
to be any ones.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_frameEntries`: the matrix and the unit.
* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_section`: a section of the coproduct.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor.Presentation

open Fibres FamilyDerivation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L} {P : Restriction C p.point}
  {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → p.point.algebra}
  {δ : p.root} {b d : SquareRootPoint L} {B₁ : Restriction C b.point} {D₁ : Restriction C d.point}
  {i : p ⟶ d} {j : b ⟶ d}

/-- The localisation of a point of the gerbe where there is a frame. -/
theorem exists_away_frame {g : b.point.algebra}
    (hg : ∀ {S : Type u} [CommRing S] [Algebra k S] {f : b.point.algebra →ₐ[k] S}
      {T : TwoChartTorsor H C.toTwoChartCurve S}, TwoChartTorsor.Hom f B₁.family T → IsUnit (f g) →
        Function.Surjective (T.cech c (m - 1)) ∧
          ∃ v₀ : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v₀)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra b.point.algebra R]
    [IsScalarTower k b.point.algebra R] [IsLocalization.Away g R] :
    ∃ (b' : SquareRootPoint L) (t : b ⟶ b') (e : R ≃ₐ[k] b'.point.algebra)
      (B : Restriction C b'.point) (v₀ : Fin a → B.family.P₀.rows c × B.family.P₁.rows c),
      (∀ s, e (algebraMap b.point.algebra R s) = t.point.map.hom s) ∧
        Function.Surjective (B.family.cech c (m - 1)) ∧ B.family.IsFrame c m v₀ := by
  have h := exists_lift_algEquiv b (IsScalarTower.toAlgHom k b.point.algebra R)
  obtain ⟨b', t, (e : R ≃ₐ[k] b'.point.algebra), ht⟩ := h
  have he : ∀ s, e (algebraMap b.point.algebra R s) = t.point.map.hom s := DFunLike.congr_fun ht
  obtain ⟨B⟩ : Nonempty (Restriction C b'.point) := ⟨restriction C b'.point⟩
  have h := hg (B₁.hom B t.point) (he g ▸ (IsLocalization.Away.algebraMap_isUnit g).map e)
  obtain ⟨hB, v₀, hv₀⟩ := h
  exact ⟨b', t, e, B, v₀, he, hB, hv₀⟩

/-- A coproduct of the chart of the gerbe has a retraction over a point with a frame and a
generator of the root. -/
theorem IsGerbeChart.exists_retraction (h : IsGerbeChart Q P v y δ)
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂)
    {b' : SquareRootPoint L} (t : b ⟶ b') {B : Restriction C b'.point}
    {v₀ : Fin a → B.family.P₀.rows c × B.family.P₁.rows c}
    (hB : Function.Surjective (B.family.cech c (m - 1))) (hv₀ : B.family.IsFrame c m v₀)
    {δ₀ : b'.root} (hδ₀ : Submodule.span ((bunStack X _).p.obj b'.point) {δ₀} = ⊤) :
    ∃ s : d ⟶ b', j ≫ s = t := by
  obtain ⟨x₀, hx₀, -⟩ := Q.existsUnique_point hB hv₀
  have h₁ := (Ideal.eq_top_iff_one _).1 (Q.span_eq_top hB hv₀ hx₀)
  rw [← range_comp_partFunctions, Ideal.mem_span_range_iff_exists_fun] at h₁
  obtain ⟨y₀, hy₀⟩ := h₁
  have hu : IsUnit (∑ l, x₀ (partFunctions Q l) * y₀ l) :=
    isUnit_iff_exists_inv.2 ⟨1, by simpa [mul_comm] using hy₀⟩
  obtain ⟨f, -, -⟩ := h.existsUnique_hom B hB hv₀ hx₀ y₀ hu hδ₀
  obtain ⟨s, hs, -⟩ := hd f t
  exact ⟨s, hs.2⟩

/-- A coproduct of the chart of the gerbe with a point has a section where there is a frame. -/
theorem IsGerbeChart.exists_section (h : IsGerbeChart Q P v y δ) {δ₁ : b.root}
    (hδ₁ : Submodule.span ((bunStack X _).p.obj b.point) {δ₁} = ⊤)
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂) {g : b.point.algebra}
    (hg : ∀ {S : Type u} [CommRing S] [Algebra k S] {f : b.point.algebra →ₐ[k] S}
      {T : TwoChartTorsor H C.toTwoChartCurve S}, TwoChartTorsor.Hom f B₁.family T → IsUnit (f g) →
        Function.Surjective (T.cech c (m - 1)) ∧
          ∃ v₀ : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v₀)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra b.point.algebra R]
    [IsScalarTower k b.point.algebra R] [IsLocalization.Away g R] :
    ∃ σ : d.point.algebra →ₐ[k] R, ∀ s, σ (j.point.map.hom s) = algebraMap b.point.algebra R s := by
  have h₁ := exists_away_frame hg R
  obtain ⟨b', t, e, B', v₀, he, hB', hv₀⟩ := h₁
  obtain ⟨s, hs⟩ := h.exists_retraction hd t hB' hv₀ (span_root_eq_top t hδ₁)
  refine ⟨e.symm.toAlgHom.comp s.point.map.hom, fun r ↦ ?_⟩
  exact (congrArg e.symm ((congrArg (fun t : b ⟶ b' ↦ t.point.map.hom r) hs).trans
    (he r).symm)).trans (e.symm_apply_apply _)

/-- A localisation is formally etale. -/
theorem formallyEtale_of_away {k S R S' : Type*} [CommRing k] [CommRing S] [CommRing R]
    [CommRing S'] [Algebra k S] [Algebra k R] [Algebra k S'] [Algebra S R] (g : S)
    [IsLocalization.Away g R] (e : R ≃ₐ[k] S') {f : S →ₐ[k] S'}
    (he : ∀ s, e (algebraMap S R s) = f s) : f.toRingHom.FormallyEtale := by
  algebraize [f.toRingHom]
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := R) (.powers g)
  exact Algebra.FormallyEtale.of_equiv (A := R) { e with commutes' := he }

/-- **The coproduct of the chart of the gerbe with a point where there is a frame**: up to powers of
the pairing its functions are polynomials in the entries of an invertible matrix, a unit, their
inverses and the coordinates, the functions of the parts are ones in the matrix and the unit, and
the constant derivations of the chart act on the matrix and the unit by their constants. -/
theorem IsGerbeChart.exists_frameEntries [CharZero k] (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGerbeChart Q P v y δ) {δ₁ : b.root}
    (hδ₁ : Submodule.span ((bunStack X _).p.obj b.point) {δ₁} = ⊤)
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂) {g : b.point.algebra}
    (hg : ∀ {S : Type u} [CommRing S] [Algebra k S] {f : b.point.algebra →ₐ[k] S}
      {T : TwoChartTorsor H C.toTwoChartCurve S}, TwoChartTorsor.Hom f B₁.family T → IsUnit (f g) →
        Function.Surjective (T.cech c (m - 1)) ∧
          ∃ v₀ : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v₀)
    {x : Q.A →ₐ[k] p.point.algebra} (hx : Q.IsPoint x P.family v)
    (R B : Type u) [CommRing R] [Algebra k R] [Algebra b.point.algebra R]
    [IsScalarTower k b.point.algebra R] [IsLocalization.Away g R] [CommRing B] [Algebra k B]
    [Algebra d.point.algebra B] [IsScalarTower k d.point.algebra B]
    [IsLocalization.Away (j.point.map.hom g) B] [Algebra R B] [IsScalarTower k R B]
    (hRB : ∀ s, algebraMap R B (algebraMap b.point.algebra R s) =
      algebraMap d.point.algebra B (j.point.map.hom s)) :
    ∃ (M : (Matrix (Fin a) (Fin a) B)ˣ) (r : Bˣ),
      (∀ l, algebraMap d.point.algebra B (i.point.map.hom (x (partFunctions Q l))) ∈
        Algebra.adjoin R (frameEntries M r)) ∧
      (∃ f' : Fin (Nat.card Q.ι) → B, (∀ l, f' l ∈ Algebra.adjoin R (frameEntries M r)) ∧
        ∑ l, f' l * algebraMap d.point.algebra B (i.point.map.hom (x (partFunctions Q l))) = 1) ∧
      (∀ b' : B, ∃ q : ℕ, (∑ l, algebraMap d.point.algebra B
          (i.point.map.hom (x (partFunctions Q l))) *
            algebraMap d.point.algebra B (i.point.map.hom (y l))) ^ q * b' ∈
        Algebra.adjoin R (frameEntries M r ∪
          Set.range fun l ↦ algebraMap d.point.algebra B (i.point.map.hom (y l)))) ∧
      ∀ {w : Atiyah P.family} {A : Matrix (Fin a) (Fin a) k} {t : k},
        w.mapPair ∘ v = P.family.twistFrame c (A.transpose.map (algebraMap k p.point.algebra)) v →
        (rootForm P h.span_eq_top).1 w = algebraMap k p.point.algebra t →
        ∀ {z : Atiyah D₁.family}, ofSource (P.hom D₁ i.point) w = ofTarget (P.hom D₁ i.point) z →
          ofTarget (B₁.hom D₁ j.point) z = 0 → ∃ E : Derivation k B B,
            (∀ e, E (algebraMap d.point.algebra B e) = algebraMap d.point.algebra B (z.base e)) ∧
            (∀ l l', E (M.1 l l') = ∑ q, A q l' • M.1 l q) ∧ E r = t • (r : B) := by
  have h₁ := exists_away_frame hg R
  obtain ⟨b', t, e, B', v₀, he, hB', hv₀⟩ := h₁
  have hδ₀ := span_root_eq_top t hδ₁
  have h₂ := h.exists_isPushout hc hd t hB' hv₀ hδ₀
  obtain ⟨f, hf, d', D', (s : d ⟶ d'), j', e', φ, hjs, hpo, he', hφ, hx', hy', hi⟩ := h₂
  have h₃ := exists_algEquiv_of_isPushout hpo g e he (IsScalarTower.toAlgHom k R B) hRB
  obtain ⟨ε, hε, hε'⟩ := h₃
  let ψ : FrameAlgebra b'.point.algebra a →ₐ[k] B := ε.toAlgHom.comp φ
  have hψ : ∀ s, ∃ r, ψ (algebraMap b'.point.algebra _ s) = algebraMap R B r := fun s ↦
    ⟨e.symm s, (congrArg ε (DFunLike.congr_fun hφ s)).trans
      ((congrArg (fun s ↦ ε (j'.point.map.hom s)) (e.apply_symm_apply s).symm).trans (hε' _))⟩
  have hf₁ : ∀ l, algebraMap d.point.algebra B (i.point.map.hom (x (partFunctions Q l))) =
      ψ (f l) := fun l ↦ (hε _).symm.trans (congrArg ε (hx' hx l))
  have hy₁ : ∀ l, algebraMap d.point.algebra B (i.point.map.hom (y l)) =
      (e'.trans ε) (PairingAlgebra.coord f l) := fun l ↦ (hε _).symm.trans (congrArg ε (hy' l))
  let M : (Matrix (Fin a) (Fin a) B)ˣ := transposeUnit
    (Units.map ψ.mapMatrix.toMonoidHom (FrameAlgebra.matrix b'.point.algebra a))
  let r : Bˣ := Units.map ψ (FrameAlgebra.unit b'.point.algebra a)
  have h₄ := Presentation.exists_frameEntries (R := R) hf (e'.trans ε) (φ := ψ) (AlgHom.ext fun z ↦
    congrArg ε (DFunLike.congr_fun he' z)) hψ (M := M) (r := r) rfl rfl
  refine ⟨M, r, ?_⟩
  simp only [hf₁, hy₁]
  refine ⟨h₄.1, h₄.2.1, h₄.2.2, fun {w A t'} hA ht' {z} hz hz' ↦ ?_⟩
  have h₅ := exists_ofTarget_eq_of_etale B₁ D₁ B' D' hjs (formallyEtale_of_away g e he)
    (formallyEtale_of_away (j.point.map.hom g) ε.symm fun c ↦ ε.injective
      ((ε.apply_symm_apply _).trans (hε c).symm)) hz'
  obtain ⟨z', hzz', hz'₀⟩ := h₅
  have h₆ := hi.base_eq hc (TwoChartTorsor.surjective_cech_mono hB' (by omega)) hv₀
    h.span_eq_top hδ₀ hA ht' (P.ofSource_eq_ofTarget_comp D₁ D' hz hzz') hz'₀
  obtain ⟨hU, hr⟩ := h₆
  obtain ⟨E, hE⟩ := exists_derivation_of_algEquiv ε z'.leibniz
  refine ⟨E, fun c ↦ ?_, fun l l' ↦ ?_, ?_⟩
  · refine (congrArg E (hε c).symm).trans ((hE _).trans ?_)
    exact (congrArg ε (LinearMap.congr_fun (congrArg base hzz') c).symm).trans (hε _)
  · refine (hE _).trans ((congrArg ε (congrFun (congrFun hU l') l)).trans ?_)
    refine (congrArg ε (Matrix.mul_apply (i := l') (k := l))).trans ?_
    refine (map_sum ε _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    refine (map_mul ε _ _).trans ((congrArg (· * _) ?_).trans (Algebra.smul_def _ _).symm)
    exact (congrArg ε ((i ≫ s).point.map.hom.commutes (A q l'))).trans (ε.commutes _)
  · refine (hE _).trans ((congrArg ε hr).trans ?_)
    refine (map_mul ε _ _).trans ((congrArg (· * _) ?_).trans (Algebra.smul_def _ _).symm)
    exact (congrArg ε ((i ≫ s).point.map.hom.commutes t')).trans (ε.commutes _)

end SatakeTheory.CoarseFunctor.Presentation

end
