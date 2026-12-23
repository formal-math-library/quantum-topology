import Canon.Lemmas.MainEquivalence.Separated.FamilyExtension
import Canon.Lemmas.MainEquivalence.Separated.FamilyFrames
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Canon.Lemmas.MainEquivalence.Slice.DualSeries
import Canon.Lemmas.MainEquivalence.Slice.MemberMoves

/-!
# Integral forms of the members of a slice

A local system over power series that becomes a member `(a, b)` of a slice over Laurent series, with
integral `a` and integral `b` without constant term, is a member itself, up to the action of the
cocharacter.

## Main results

* `MainEquivalence.SliceBundle.exists_familyHom_of_isMember`: integral forms of families.
* `MainEquivalence.SliceBundle.Member.exists_map_eq`: integral forms of local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  LanglandsTheory PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open LaurentSeries (mapCoeffAlgHom ofPowerSeriesAlgHom)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open scoped PowerSeries LaurentSeries

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}

section Families

variable {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {S : SliceBundle E ψ D V l} {B B₁ : Type u} [CommRing B] [Algebra k B] [CommRing B₁]
  [Algebra k B₁] {U : TwoChartTorsor H C B} {T : TwoChartTorsor H C B₁} {μ : B₁ →ₐ[k] B}
  {K : FamilyConnection E U} {K₁ : FamilyConnection E T} {m : TwoChartTorsor.Hom μ T U}
  {φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U}

/-- A map is a member if an injective map makes it one. -/
theorem IsMember.of_comp (hμ : Function.Injective μ) (hm : m.IsHorizontal K₁ K)
    {f : TwoChartTorsor.Hom (Algebra.ofId k B₁) S.torsor T}
    (h₀ : ∀ x, m.map₀ (f.map₀ x) = φ.map₀ x) (h₁ : ∀ x, m.map₁ (f.map₁ x) = φ.map₁ x) {a b : B₁}
    (h : S.IsMember φ K (μ a) (μ b)) : S.IsMember f K₁ a b := by
  have hinj : ∀ (A : Type u) [CommRing A] [Algebra k A],
      Function.Injective (Algebra.TensorProduct.map μ (AlgHom.id k A)) := fun A _ _ =>
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) μ.toLinearMap hμ
  constructor
  · intro x
    have e : K.conn₀ (m.map₀ (f.map₀ x)) = m.map₀ (K₁.conn₀ (f.map₀ x)) :=
      (hm.isRestriction₀ _).trans (by rw [map_one, one_mul]; rfl)
    refine m.hom₀.injective (hinj _) (e.symm.trans ?_)
    change _ = m.map₀ _
    rw [h₀, h.apply₀]
    simp only [map_add, map_mul, m.map_algebraMap₀, h₀, Algebra.TensorProduct.map_tmul, map_one]
  · intro x
    have e : K.conn₁ (m.map₁ (f.map₁ x)) = m.map₁ (K₁.conn₁ (f.map₁ x)) :=
      (hm.isRestriction₁ _).trans (by rw [map_one, one_mul]; rfl)
    refine m.hom₁.injective (hinj _) (e.symm.trans ?_)
    change _ = m.map₁ _
    rw [h₁, h.apply₁]
    simp only [map_add, map_mul, m.map_algebraMap₁, h₁, Algebra.TensorProduct.map_tmul, map_one]

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- **Integral forms of members** of a slice are members, up to the action of the cocharacter. -/
theorem exists_familyHom_of_isMember (hH : IsReductive k H) {α : Λ} (hl : P.IsFundamental α l)
    (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W) {e : B₁ ≃ₐ[k] k⟦X⟧}
    {e' : B ≃ₐ[k] k⸨X⸩} (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r))
    (hm : m.IsHorizontal K₁ K) {a b : B} (hφ : S.IsMember φ K a b) {a₀ b₀ : k⟦X⟧}
    (ha : e' a = algebraMap _ _ a₀) (hb : e' b = algebraMap _ _ b₀) (hb₀ : PowerSeries.X ∣ b₀) :
    ∃ (t : Multiplicative (ULift ℤ) →* B) (a₁ b₁ : B₁)
      (f : TwoChartTorsor.Hom (Algebra.ofId k B₁) S.torsor T), S.IsMember f K₁ a₁ b₁ ∧
        μ a₁ = t (ofAdd ⟨1⟩) * a ∧ μ b₁ = t (ofAdd ⟨-1⟩) * b ∧
          (∀ x, m.map₀ (f.map₀ x) = (W.move t φ).map₀ x) ∧
          (∀ x, m.map₁ (f.map₁ x) = (W.move t φ).map₁ x) ∧
          (∀ x, m.map (f.map x) = (W.move t φ).map x) := by
  have := C.finiteType
  let β : C.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  have hβ : Function.Injective β :=
    hψ.comp (Algebra.TensorProduct.includeRight_injective (algebraMap k k).injective)
  have hDβ (x : C.A) : D (β x) = β (E.D x) := hD x
  let χ : B ⊗[k] F →ₐ[k] F⸨X⸩ := loopHom (AlgHom.id k F) (e' : B →ₐ[k] k⸨X⸩)
  have hχ (x) : laurentDerivation D (χ x) = χ (baseDerivation B D x) :=
    loopHom_baseDerivation (fun _ => rfl) _ x
  -- the rational point of the member and the element of its connection
  let z : U.P.A →ₐ[k] F⸨X⸩ := χ.comp (S.frame φ)
  have hz (x : B ⊗[k] C.A) : z (algebraMap _ U.P.A x) = loopHom β (e' : B →ₐ[k] k⸨X⸩) x := by
    have h := loopHom_comp (AlgHom.id k F) (e' : B →ₐ[k] k⸨X⸩) (i := β)
      (r := Algebra.TensorProduct.map (AlgHom.id k B) β)
      (fun s a => Algebra.TensorProduct.map_tmul _ _ s a) x
    rw [AlgHom.id_comp] at h
    rw [← h, ← S.frame_algebraMap]
    rfl
  obtain ⟨y, hy⟩ := exists_series_point hH hβ e T.P
  obtain ⟨c, hc, hc'⟩ := (isMember_iff hψ hD).1 hφ
  have hcT := hc.comp_right (hρ' := T.P.isAlgebraCoaction) m.isEquivariant hm.map_conn
  obtain ⟨g, hg⟩ : ∃ g : LoopGroup k H F, χ.comp ((S.frame φ).comp m.map) =
      T.P.isAlgebraCoaction.act ((ofPowerSeriesAlgHom k F).comp y) g := by
    obtain ⟨g, hg, -⟩ := T.P.isTorsor.existsUnique_act_eq ((ofPowerSeriesAlgHom k F).comp y)
      (z.comp m.map) fun s => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hy, m.map_algebraMap, hz]
        exact (loopHom_map β (e := (e : B₁ →ₐ[k] k⟦X⟧)) (e' := (e' : B →ₐ[k] k⸨X⸩)) hμ s).symm
    exact ⟨Points.ofAlgHom k H g.ofConv, hg.symm⟩
  have hyD : IsHorizontalOver y (baseDerivation B₁ E.D) (powerDerivation D) := fun s => by
    rw [hy, hy, seriesHom_baseDerivation hDβ]
  obtain ⟨c₂, hc₂⟩ := exists_arc_eq_loopGauge K₁.isConnection hyD hcT hχ hg
  obtain ⟨c₁, hc₁', hc₁⟩ := exists_isMember hV (χ := (e' : B →ₐ[k] k⸨X⸩)) (c := c)
    (c₀ := S.elem 0) (A := (V.mat (S.elem 1)).map snd - (V.mat (S.elem 0)).map snd)
    (B := (V.mat (S.elem (-1))).map snd - (V.mat (S.elem 0)).map snd) ha hb fun p q => by
      refine TrivSqZeroExt.ext ((hc.fst_eq U.P.isTorsor (V.c p q)).trans ?_)
        ((hc' (V.c p q)).trans (by simp [WeightRep.mat]))
      rw [V.isComatrix.2, fst_add, fst_inl, fst_inr, add_zero, Matrix.one_apply]
      split_ifs
      exacts [map_one _, map_zero _]
  obtain ⟨r, x, g', hx, hg', har, hbr⟩ := S.isSliceDatum.exists_eq_mul hH hV hl
    (a := a₀.map (algebraMap k F)) (b := b₀.map (algebraMap k F))
    (fun i => by rw [PowerSeries.coeff_map, D.map_algebraMap])
    (fun i => by rw [PowerSeries.coeff_map, D.map_algebraMap])
    (by simpa using map_dvd (PowerSeries.map (algebraMap k F)) hb₀) hc₁' (g := g⁻¹) (c' := c₂)
    (by rw [hc₁]; exact hc₂.symm)
  obtain rfl : x = 0 := eq_zero_of_attractorIdeal_eq_bot hH P
    (le_bot_iff.1 (hx ▸ attractorIdeal_le_fixedIdeal _ x))
  rw [add_zero] at hg'
  have hdvd {f : k⟦X⟧} {i : ℕ} (h : PowerSeries.X ^ i ∣ f.map (algebraMap k F)) :
      PowerSeries.X ^ i ∣ f := PowerSeries.X_pow_dvd_iff.2 fun j hj =>
    (map_eq_zero_iff _ (algebraMap k F).injective).1
      ((PowerSeries.coeff_map _ _ _).symm.trans (PowerSeries.X_pow_dvd_iff.1 h j hj))
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : k⟦X⟧, (a₂ : k⸨X⸩) = HahnSeries.single (-r) 1 * (a₀ : k⸨X⸩) :=
    exists_single_mul_iff.2 (by
      rw [neg_neg]
      rcases le_or_gt 0 r with h | h
      · exact hdvd (har h)
      · rw [Int.toNat_of_nonpos h.le, pow_zero]
        exact one_dvd _)
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : k⟦X⟧, (b₂ : k⸨X⸩) = HahnSeries.single r 1 * (b₀ : k⸨X⸩) :=
    exists_single_mul_iff.2 (by
      rcases le_or_gt r 0 with h | h
      · exact hdvd (hbr h)
      · rw [Int.toNat_of_nonpos (by lia), pow_zero]
        exact one_dvd _)
  obtain ⟨t, ht⟩ :=
    exists_monoidHom_eq_zpow (Units.mapEquiv e'.symm.toMulEquiv (variableUnit k ^ (-r)))
  have ht' (i : ℤ) : e' (t (ofAdd ⟨i⟩)) = HahnSeries.single (-r * i) 1 := by
    rw [ht, ← map_zpow, ← zpow_mul, ← coe_variableUnit_zpow]
    exact e'.apply_symm_apply _
  -- after the translation the rational point is integral
  let z' := U.P.isAlgebraCoaction.act z (loopTranslation P (r • l) F : LoopGroup k H F)
  let y' := T.P.isAlgebraCoaction.act y (g'⁻¹ : ArcGroup k H F)
  let s₀ : S.torsor.P.A →ₐ[k] F := S.point.eval.comp S.reduction.hom.toAlgHom
  have hy' (s) : y' (algebraMap _ T.P.A s) = seriesHom β (e : B₁ →ₐ[k] k⟦X⟧) s :=
    (T.P.isAlgebraCoaction.act_algebraMap T.P.isTorsor.isInvariantOver _ _ _).trans (hy s)
  have hzy' : z'.comp m.map = (ofPowerSeriesAlgHom k F).comp y' := by
    have h₁ : g * loopTranslation P (r • l) F = ArcGroup.toLoopGroup k H F g'⁻¹ := by
      rw [← inv_inv g, hg', map_inv, mul_inv_rev, inv_mul_cancel_right]
    have h₂ := T.P.isAlgebraCoaction.act_comp_of_isEquivariant U.P.isAlgebraCoaction
      m.isEquivariant z (loopTranslation P (r • l) F : LoopGroup k H F)
    have h₃ : z.comp m.map = T.P.isAlgebraCoaction.act ((ofPowerSeriesAlgHom k F).comp y) g := hg
    rw [h₃, T.P.isAlgebraCoaction.act_act, ← Units.val_mul, h₁] at h₂
    exact h₂.trans (T.P.isAlgebraCoaction.comp_act _ _ _).symm
  have hzs : z'.comp (W.move t φ).map = (ofPowerSeriesAlgHom k F).comp
      ((IsScalarTower.toAlgHom k F F⟦X⟧).comp s₀) := by
    let t' : Multiplicative (ULift.{u} ℤ) →* F⸨X⸩ := (z : U.P.A →* F⸨X⸩).comp
      ((algebraMap (B ⊗[k] C.A) U.P.A : _ →* U.P.A).comp
        ((algebraMap B (B ⊗[k] C.A) : B →* B ⊗[k] C.A).comp t))
    have h₁ : cocharacterValue P l t' * loopTranslation P (r • l) F = 1 := by
      rw [cocharacterValue, loopTranslation_eq_torusPoint, ← torusPoint_mul,
        ← torusPoint_one P.torus]
      refine congrArg _ (MonoidHom.ext fun x => ?_)
      have h₂ : t' (ofAdd ⟨l x.toAdd⟩) = HahnSeries.single (-r * l x.toAdd) 1 := by
        refine (hz (t (ofAdd ⟨l x.toAdd⟩) ⊗ₜ 1)).trans ?_
        rw [loopHom, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
        refine (congrArg (mapCoeffAlgHom (Algebra.ofId k F)) (ht' _)).trans ?_
        exact (HahnSeries.map_single (algebraMap k F).toAddMonoidHom.toZeroHom).trans
          (congrArg _ (map_one (algebraMap k F)))
      have h₃ : cocharacterPoint (r • l).toIntLinearMap (variableUnit F) x =
          HahnSeries.single (r * l x.toAdd) (1 : F) := coe_variableUnit_zpow _
      refine (congrArg₂ (· * ·) h₂ h₃).trans ?_
      rw [HahnSeries.single_mul_single, neg_mul, neg_add_cancel, one_mul]
      rfl
    have h₂ := S.torsor.P.isAlgebraCoaction.act_comp_of_isEquivariant U.P.isAlgebraCoaction
      (W.move t φ).isEquivariant z (loopTranslation P (r • l) F : LoopGroup k H F)
    have h₃ : z.comp (W.move t φ).map = W.act.act t' (z.comp φ.map) := W.act.comp_act _ _ _
    let y₁ : S.levi.P.A →ₐ[k] F⸨X⸩ :=
      (ofPowerSeriesAlgHom k F).comp ((IsScalarTower.toAlgHom k F F⟦X⟧).comp S.point.eval)
    have h₄ : z.comp φ.map = y₁.comp S.reduction.hom.toAlgHom := AlgHom.ext fun x => by
      refine (congrArg χ (DFunLike.congr_fun (S.frame_comp φ) x)).trans ?_
      refine (loopHom_tmul_of_eq (AlgHom.id k F) (f := 1) ?_ _).trans ?_
      · rw [map_one, map_one]
      · rw [map_one, one_mul]
        rfl
    have h₅ := hW t' y₁ 1
    have h₆ : S.torsor.P.isAlgebraCoaction.act (y₁.comp S.reduction.hom.toAlgHom)
        (1 : Points k H F⸨X⸩) = y₁.comp S.reduction.hom.toAlgHom :=
      S.torsor.P.isAlgebraCoaction.act_one _
    rw [h₃, h₄] at h₂
    rw [h₆, Units.val_one, mul_one] at h₅
    rw [h₅, S.torsor.P.isAlgebraCoaction.act_act, ← Units.val_mul, h₁, h₆] at h₂
    exact h₂
  have hμ' : Function.Injective μ := fun a b h => e.injective <|
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((hμ a).symm.trans ((congrArg e' h).trans (hμ b)))
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_familyHom_comp_eq (m := m) (n := W.move t φ)
    (χ := Algebra.ofId k B₁) hμ' (fun r => (μ.commutes r).symm)
    (fun b => by
      refine exists_apply_eq_of_frames e e' hμ (hβ.comp C.injective₀) (β := β.comp C.i₀) m.hom₀
        (W.move t φ).hom₀ (x := y'.comp T.ι₀.toAlgHom)
        (y := ((IsScalarTower.toAlgHom k F F⟦X⟧).comp s₀).comp S.torsor.ι₀.toAlgHom)
        (z := z'.comp U.ι₀.toAlgHom) (fun s => ?_) ?_ ?_ b
      · rw [AlgHom.comp_apply, T.ι₀.map_algebraMap, hy']
        exact seriesHom_comp β _ (fun _ _ => rfl) s
      · exact (congrArg z'.comp m.comm₀.symm).trans (congrArg (AlgHom.comp · T.ι₀.toAlgHom) hzy')
      · exact (congrArg z'.comp (W.move t φ).comm₀.symm).trans
          (congrArg (AlgHom.comp · S.torsor.ι₀.toAlgHom) hzs))
    (fun b => by
      refine exists_apply_eq_of_frames e e' hμ (hβ.comp C.injective₁) (β := β.comp C.i₁) m.hom₁
        (W.move t φ).hom₁ (x := y'.comp T.ι₁.toAlgHom)
        (y := ((IsScalarTower.toAlgHom k F F⟦X⟧).comp s₀).comp S.torsor.ι₁.toAlgHom)
        (z := z'.comp U.ι₁.toAlgHom) (fun s => ?_) ?_ ?_ b
      · rw [AlgHom.comp_apply, T.ι₁.map_algebraMap, hy']
        exact seriesHom_comp β _ (fun _ _ => rfl) s
      · exact (congrArg z'.comp m.comm₁.symm).trans (congrArg (AlgHom.comp · T.ι₁.toAlgHom) hzy')
      · exact (congrArg z'.comp (W.move t φ).comm₁.symm).trans
          (congrArg (AlgHom.comp · S.torsor.ι₁.toAlgHom) hzs))
    (fun b => exists_apply_eq_of_frames e e' hμ hβ m.homOverlap (W.move t φ).homOverlap hy' hzy'
      hzs b)
  have h₁ : μ (e.symm a₂) = t (ofAdd ⟨1⟩) * a := e'.injective <| by
    rw [hμ, e.apply_symm_apply, map_mul, ht', mul_one, ha]
    exact ha₂
  have h₂ : μ (e.symm b₂) = t (ofAdd ⟨-1⟩) * b := e'.injective <| by
    rw [hμ, e.apply_symm_apply, map_mul, ht', mul_neg_one, neg_neg, hb]
    exact hb₂
  exact ⟨t, e.symm a₂, e.symm b₂, f, .of_comp hμ' hm hf₀ hf₁
    (h₁ ▸ h₂ ▸ hφ.move hψ hD hV hW t), h₁, h₂, hf₀, hf₁, hf⟩

end Families

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}
  {ρ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **Local systems over power series that become members over Laurent series** come from members,
up to the action of the cocharacter. -/
theorem Member.exists_map_eq (hH : IsReductive k H) {α : Λ} (hl : P.IsFundamental α l)
    (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W)
    (e : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩) (m : τ ⟶ ρ)
    (hm : ∀ x, e' (m.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x)) (x : S.Member ρ)
    {a b : k⟦X⟧} (ha : e' x.pos = algebraMap _ _ a) (hb : e' x.neg = algebraMap _ _ b)
    (hb₀ : PowerSeries.X ∣ b) :
    ∃ (t : Multiplicative (ULift ℤ) →* ρ.toBunPoint.algebra) (y : S.Member τ),
      (y.map m).hom = W.move t x.hom ∧ (y.map m).pos = t (ofAdd ⟨1⟩) * x.pos ∧
        (y.map m).neg = t (ofAdd ⟨-1⟩) * x.neg := by
  obtain ⟨K, hK⟩ := exists_isConnectionOf E (restriction C ρ.toBunPoint) ρ.connection
  obtain ⟨K₁, hK₁⟩ := exists_isConnectionOf E (restriction C τ.toBunPoint) τ.connection
  obtain ⟨t, a₁, b₁, f, -, h₁, h₂, hf₀, hf₁, hf⟩ := exists_familyHom_of_isMember hH hl hψ hD hV hW
    hm (isHorizontal_hom hK₁ hK m) (x.isMember K hK) ha hb hb₀
  have hμ : Function.Injective m.toBunHom.map.hom := fun a b h => e.injective <|
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((hm a).symm.trans ((congrArg e' h).trans (hm b)))
  exact ⟨t, ⟨a₁, b₁, f, fun K' hK' => .of_comp hμ (isHorizontal_hom hK' hK m) hf₀ hf₁
    (h₁ ▸ h₂ ▸ (x.isMember K hK).move hψ hD hV hW t)⟩,
    TwoChartTorsor.Hom.ext (AlgHom.ext hf₀) (AlgHom.ext hf₁) (AlgHom.ext hf), h₁, h₂⟩

end MainEquivalence.SliceBundle
