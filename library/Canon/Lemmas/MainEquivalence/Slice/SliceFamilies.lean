import Canon.Lemmas.MainEquivalence.Separated.ArcIsomorphisms
import Canon.Lemmas.MainEquivalence.Separated.Coproduct
import Canon.Lemmas.MainEquivalence.Slice.IntegralMembers
import Canon.Lemmas.MainEquivalence.Slice.IrreducibleMembers
import Canon.Lemmas.MainEquivalence.Slice.ReducibleMembers
import Canon.MainEquivalence.SliceFamily

/-!
# The slice family of a slice

The members of a slice with `a b` in an open set of the line form a slice family.

## Main results

* `MainEquivalence.SliceBundle.Member.exists_map_eq_of_mul`: integral forms of members.
* `MainEquivalence.SliceBundle.exists_sliceFamily`: the slice family.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
  TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open Multiplicative (ofAdd)
open scoped PowerSeries LaurentSeries

universe u

namespace MainEquivalence

/-- Two Laurent series with an integral product become integral after a scaling. -/
theorem exists_units_mul_eq {k : Type u} [Field k] {x y : k⸨X⸩} {r : k⟦X⟧}
    (h : x * y = algebraMap _ _ r) : ∃ (v : k⸨X⸩ˣ) (a b : k⟦X⟧), v * x = algebraMap _ _ a ∧
      (v⁻¹ : k⸨X⸩ˣ) * y = algebraMap _ _ b ∧ (PowerSeries.X ∣ b ∨ IsUnit r) := by
  have hX : algebraMap k⟦X⟧ k⸨X⸩ PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k⟦X⟧ k⸨X⸩)).2 PowerSeries.X_ne_zero
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨1, 0, 0, by simp, by simp, .inl (dvd_zero _)⟩
    · refine ⟨.mk0 _ (div_ne_zero hy hX), 0, PowerSeries.X, by simp, ?_, .inl dvd_rfl⟩
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_mul_cancel₀ _ hy]
  · refine ⟨(Units.mk0 _ hx)⁻¹, 1, r, (Units.mk0 _ hx).inv_mul.trans (map_one _).symm, ?_, ?_⟩
    · rw [inv_inv, ← h]
      rfl
    · rw [PowerSeries.X_dvd_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact em _

namespace SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}

/-- **Local systems over power series that become members over Laurent series** come from members,
up to the action of the cocharacter, if the members with the same value of `a b ≠ 0` at the closed
point are irreducible. -/
theorem Member.exists_map_eq_of_mul (hH : IsReductive k H) {α : Λ} (hl : P.IsFundamental α l)
    (hE : E.IsDual) (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W)
    {ρ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩) (m : τ ⟶ ρ)
    (hm : ∀ x, e' (m.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x)) (x : S.Member ρ)
    {r : k⟦X⟧} (hr : e' (x.pos * x.neg) = algebraMap _ _ r)
    (hirr : IsUnit r → ∀ {σ₀ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (y : S.Member σ₀), Function.Bijective (algebraMap k σ₀.toBunPoint.algebra) →
        y.pos * y.neg = algebraMap k _ (PowerSeries.constantCoeff r) → σ₀.IsIrreducible) :
    ∃ (t : Multiplicative (ULift ℤ) →* ρ.toBunPoint.algebra) (y : S.Member τ),
      (y.map m).hom = W.move t x.hom ∧ (y.map m).pos = t (ofAdd ⟨1⟩) * x.pos ∧
        (y.map m).neg = t (ofAdd ⟨-1⟩) * x.neg := by
  have hinj : Function.Injective (algebraMap k⟦X⟧ k⸨X⸩) := IsFractionRing.injective k⟦X⟧ k⸨X⸩
  obtain ⟨v, a, b, ha, hb, hab⟩ := exists_units_mul_eq ((map_mul e' _ _).symm.trans hr)
  obtain ⟨t, ht⟩ := exists_monoidHom_eq_zpow (Units.mapEquiv e'.symm.toMulEquiv v)
  obtain ⟨x₁, hx, hx₁, hx₂⟩ := x.exists_move hψ hD hV hW t
  have h₁ : e' x₁.pos = algebraMap k⟦X⟧ k⸨X⸩ a := by
    rw [hx₁, ht, zpow_one, map_mul, ← ha]
    exact congrArg (· * _) (e'.apply_symm_apply _)
  have h₂ : e' x₁.neg = algebraMap k⟦X⟧ k⸨X⸩ b := by
    rw [hx₂, ht, zpow_neg_one, map_mul, ← hb]
    exact congrArg (· * _) (e'.apply_symm_apply _)
  rcases hab with hab | hab
  · obtain ⟨t', y, hy, hy₁, hy₂⟩ := x₁.exists_map_eq hH hl hψ hD hV hW e e' m hm h₁ h₂ hab
    refine ⟨t' * t, y, ?_, ?_, ?_⟩
    · rw [hy, hx, W.mul_move]
    · rw [hy₁, hx₁, MonoidHom.mul_apply, mul_assoc]
    · rw [hy₂, hx₂, MonoidHom.mul_apply, mul_assoc]
  · obtain ⟨τ', e'', y, hy₁, hy₂⟩ := S.exists_member hE a b
    obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := y.existsUnique_hom hE x₁
      (f := e'.symm.toAlgHom.comp ((Algebra.algHom k k⟦X⟧ k⸨X⸩).comp e''.toAlgHom))
      (e'.symm_apply_eq.2 ((congrArg (algebraMap k⟦X⟧ k⸨X⸩) hy₁).trans h₁.symm))
      (e'.symm_apply_eq.2 ((congrArg (algebraMap k⟦X⟧ k⸨X⸩) hy₂).trans h₂.symm))
    have hχ₁ (z) : e' (χ.toBunHom.map.hom z) = algebraMap k⟦X⟧ k⸨X⸩ (e'' z) := by
      rw [hχ]
      exact e'.apply_symm_apply _
    obtain ⟨σ₀, e₀, q, hq⟩ := τ'.exists_lift_equiv (AlgHom.comp { PowerSeries.constantCoeff with
      commutes' := fun _ => PowerSeries.constantCoeff_C _ } e''.toAlgHom)
    have hσ₀ : Function.Bijective (algebraMap k σ₀.toBunPoint.algebra) :=
      funext e₀.symm.commutes ▸ e₀.symm.bijective
    obtain ⟨i, hi⟩ := exists_hom_of_isIrreducible hH e'' e e' χ m hχ₁ hm hσ₀ q
      (hirr hab (y.map q) hσ₀ (e₀.injective (by
        refine (congrArg e₀ (map_mul q.toBunHom.map.hom _ _).symm).trans ((hq _).trans ?_)
        refine (congrArg PowerSeries.constantCoeff (?_ : e'' (y.pos * y.neg) = r)).trans
          (e₀.commutes _).symm
        rw [map_mul, hy₁, hy₂]
        refine hinj ?_
        rw [map_mul, ← ha, ← hb, mul_mul_mul_comm, Units.mul_inv, one_mul, ← map_mul, hr])))
    obtain ⟨j, hj, hij⟩ := LocalSystemPoint.exists_comp_eq i (𝟙 τ) e'' e (AlgHom.id k _) fun z =>
      hinj <| by
        refine (hm z).symm.trans (Eq.trans ?_ (hχ₁ _))
        rw [← hi]
        rfl
    have hjm : j ≫ m = χ := by
      refine (LocalSystemPoint.existsUnique_factor i m χ.toBunHom.map ?_).unique ⟨?_, ?_⟩ ⟨rfl, hi⟩
      · rw [← hi]
        rfl
      · exact CommAlgCat.hom_ext (AlgHom.ext fun z => e'.injective
          ((hm _).trans ((congrArg _ (hj z)).trans (hχ₁ z).symm)))
      · rw [← Category.assoc, hij, Category.id_comp]
    have hy : (y.map j).map m = x₁ := by rw [← Member.map_comp, hjm, hχ']
    exact ⟨t, y.map j, hy ▸ hx, hy ▸ hx₁, hy ▸ hx₂⟩

variable (S) in
/-- **The members of a slice form a slice family.** -/
theorem exists_sliceFamily (hH : IsReductive k H)
    (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l) {α : Λ} (hα : α ∈ P.simpleRoots)
    (hl : P.IsFundamental α l) (hE : E.IsDual) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) :
    ∃ (f : Polynomial k)
      (F : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) Polynomial.X))
      (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : F.family ⟶ ρ)
      (x : S.Member ρ), f.eval 0 ≠ 0 ∧ IsDomain F.family.toBunPoint.algebra ∧
        Function.Bijective (algebraMap k ρ.toBunPoint.algebra) ∧ x.pos = 0 ∧ x.neg = 0 := by
  obtain ⟨f, hf, hfS⟩ := S.exists_isIrreducible hH hP hl hE hψ hD hV
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf Polynomial.eval_zero
  let R := Localization.Away f
  let s : R := algebraMap (Polynomial k) (Localization.Away f) Polynomial.X
  obtain ⟨W, hW⟩ := exists_actsThrough hH S.reduction
  obtain ⟨σ, u, p, hp, hpi, hgen, hdom, huniv⟩ := exists_universal (S := S) hE (R := R) s
  have hmul {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : σ ⟶ ρ) :
      m.toBunHom.map.hom u.pos * m.toBunHom.map.hom u.neg = m.toBunHom.map.hom (p s) :=
    (map_mul _ _ _).symm.trans (congrArg _ hp)
  -- points of the multiplicative group move the maps from the family
  have hmove {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (t : Multiplicative (ULift.{u} ℤ) →* ρ.toBunPoint.algebra) (m : σ ⟶ ρ) : ∃ m' : σ ⟶ ρ,
        (∀ r, m'.toBunHom.map.hom (p r) = m.toBunHom.map.hom (p r)) ∧
          (u.map m').hom = W.move t (u.map m).hom ∧
            m'.toBunHom.map.hom u.pos = t (ofAdd ⟨1⟩) * m.toBunHom.map.hom u.pos ∧
              m'.toBunHom.map.hom u.neg = t (ofAdd ⟨-1⟩) * m.toBunHom.map.hom u.neg := by
    obtain ⟨y, hy, hy₁, hy₂⟩ := (u.map m).exists_move hψ.injective hD hV hW t
    have ht : t (ofAdd ⟨1⟩) * t (ofAdd ⟨-1⟩) = 1 := (map_mul t _ _).symm.trans (map_one t)
    obtain ⟨m', ⟨h₁, h₂⟩, -⟩ := huniv ρ y (m.toBunHom.map.hom.comp p) (by
      rw [hy₁, hy₂, mul_mul_mul_comm, ht, one_mul]
      exact hmul m)
    exact ⟨m', DFunLike.congr_fun h₁, by rw [h₂, hy], (congrArg Member.pos h₂).trans hy₁,
      (congrArg Member.neg h₂).trans hy₂⟩
  choose! mv hmv₁ hmv₂ hmv₃ hmv₄ using @hmove
  have hmv {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      {t : Multiplicative (ULift.{u} ℤ) →* ρ.toBunPoint.algebra} {m m' : σ ⟶ ρ}
      (h₁ : ∀ r, m'.toBunHom.map.hom (p r) = m.toBunHom.map.hom (p r))
      (h₂ : (u.map m').hom = W.move t (u.map m).hom)
      (h₃ : m'.toBunHom.map.hom u.pos = t (ofAdd ⟨1⟩) * m.toBunHom.map.hom u.pos)
      (h₄ : m'.toBunHom.map.hom u.neg = t (ofAdd ⟨-1⟩) * m.toBunHom.map.hom u.neg) : mv t m = m' :=
    (huniv ρ (u.map m') (m'.toBunHom.map.hom.comp p) (hmul m')).unique
      ⟨AlgHom.ext fun r => (hmv₁ t m r).trans (h₁ r).symm, Member.ext ((hmv₃ t m).trans h₃.symm)
        ((hmv₄ t m).trans h₄.symm) ((hmv₂ t m).trans h₂.symm)⟩ ⟨rfl, rfl⟩
  have hirr {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (x : S.Member ρ)
      (hρ : Function.Bijective (algebraMap k ρ.toBunPoint.algebra))
      (r : R →ₐ[k] ρ.toBunPoint.algebra) (hr : r s ≠ 0) (hx : x.pos * x.neg = r s) :
      ρ.IsIrreducible := by
    obtain ⟨t, ht⟩ := hρ.2 (r s)
    have hf' : r (algebraMap _ R f) = algebraMap k _ (f.eval t) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ht]
      exact DFunLike.congr_fun (Polynomial.algHom_ext (by simp [s]; rfl) :
        r.comp (Algebra.algHom k _ R) = Polynomial.aeval _) f
    refine hfS x hρ t ?_ ?_ (hx.trans ht.symm)
    · rintro rfl
      exact hr (ht.symm.trans (map_zero _))
    · intro h'
      rw [h', map_zero] at hf'
      have := hρ.1.nontrivial
      exact ((IsLocalization.Away.algebraMap_isUnit f).map r).ne_zero hf'
  have harc {τ ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (e : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩) (n : τ ⟶ ρ)
      (m : σ ⟶ ρ) (hn : ∀ x, e' (n.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x))
      (hm : ∀ r, e' (m.toBunHom.map.hom (p r)) ∈ Set.range (algebraMap k⟦X⟧ k⸨X⸩)) :
      ∃ t, ∃ i : σ ⟶ τ, i ≫ n = mv t m := by
    have hinj : Function.Injective (Algebra.algHom k k⟦X⟧ k⸨X⸩) :=
      IsFractionRing.injective k⟦X⟧ k⸨X⸩
    let r : R →ₐ[k] k⟦X⟧ := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp
      ((e'.toAlgHom.comp (m.toBunHom.map.hom.comp p)).codRestrict _ hm)
    have hr (x : R) : e' (m.toBunHom.map.hom (p x)) = algebraMap k⟦X⟧ k⸨X⸩ (r x) :=
      (congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply ⟨_, hm x⟩)).symm
    obtain ⟨t, y, hy, hy₁, hy₂⟩ := (u.map m).exists_map_eq_of_mul hH hl hE hψ.injective hD hV hW
      e e' n hn (r := r s) ((congrArg e' (hmul m)).trans (hr s)) fun hu _ y hσ₀ hy => hirr y hσ₀
        ((Algebra.ofId k _).comp (AlgHom.comp { PowerSeries.constantCoeff with
          commutes' := fun _ => PowerSeries.constantCoeff_C _ } r))
        ((map_ne_zero_iff _ hσ₀.1).2 (PowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero) hy
    have hn' : Function.Injective n.toBunHom.map.hom := fun x x' h =>
      e.injective (hinj ((hn x).symm.trans ((congrArg e' h).trans (hn x'))))
    have hr' (x : R) : n.toBunHom.map.hom (e.symm (r x)) = m.toBunHom.map.hom (p x) :=
      e'.injective (by rw [hn, e.apply_symm_apply, hr])
    obtain ⟨i, ⟨hi₁, hi₂⟩, -⟩ := huniv τ y (e.symm.toAlgHom.comp r) (hn' (by
      have ht : t (ofAdd ⟨1⟩) * t (ofAdd ⟨-1⟩) = 1 := (map_mul t _ _).symm.trans (map_one t)
      refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) hy₁ hy₂).trans ?_)
      refine (mul_mul_mul_comm _ _ _ _).trans ?_
      rw [ht, one_mul]
      exact (hmul m).trans (hr' s).symm))
    refine ⟨t, i, (hmv (fun x => ?_) ?_ ?_ ?_).symm⟩
    · exact (congrArg _ (DFunLike.congr_fun hi₁ x)).trans (hr' x)
    · rw [Member.map_comp, hi₂, hy]
    · exact (congrArg n.toBunHom.map.hom (congrArg Member.pos hi₂)).trans hy₁
    · exact (congrArg n.toBunHom.map.hom (congrArg Member.neg hi₂)).trans hy₂
  let F' : SliceFamily H X s :=
    { family := σ
      move := mv
      one_move := fun m => hmv (fun _ => rfl) (W.one_move _).symm (one_mul _).symm (one_mul _).symm
      mul_move := fun t t' m => hmv (fun r => (hmv₁ _ _ r).trans (hmv₁ _ _ r))
        ((hmv₂ _ _).trans ((congrArg (W.move t) (hmv₂ _ _)).trans (W.mul_move t t' _).symm))
        (by rw [hmv₃, hmv₃, MonoidHom.mul_apply, mul_assoc])
        (by rw [hmv₄, hmv₄, MonoidHom.mul_apply, mul_assoc])
      move_comp := fun t m f => by
        refine (hmv (m := m ≫ f) (m' := mv t m ≫ f) (fun r => ?_) ?_ ?_ ?_).symm
        · exact congrArg f.toBunHom.map.hom (hmv₁ t m r)
        · rw [Member.map_comp, Member.map_comp]
          exact Member.map_hom_eq_move (hmv₂ t m) f
        · exact (congrArg f.toBunHom.map.hom (hmv₃ t m)).trans (map_mul _ _ _)
        · exact (congrArg f.toBunHom.map.hom (hmv₄ t m)).trans (map_mul _ _ _)
      param := p
      param_injective := hpi
      pos := u.pos
      neg := u.neg
      pos_mul_neg := hp
      exists_eq := hgen
      move_param := hmv₁
      move_pos := hmv₃
      move_neg := hmv₄
      not_isIrreducible := fun m hρ h => (u.map m).not_isIrreducible hH hα hl hE hψ hD hV hρ
        ((hmul m).trans h)
      isIrreducible := fun m hρ h => hirr (u.map m) hρ (m.toBunHom.map.hom.comp p) h (hmul m)
      exists_comp_eq_move := harc }
  -- the member `a = b = 0`
  have hf₁ (y : Submonoid.powers f) : IsUnit (Polynomial.aeval (0 : k) (y : Polynomial k)) := by
    obtain ⟨_, i, rfl⟩ := y
    rw [map_pow, Polynomial.coe_aeval_eq_eval]
    exact (isUnit_iff_ne_zero.2 hf).pow i
  have hs₀ : IsLocalization.liftAlgHom (S := R) hf₁ s = 0 :=
    (IsLocalization.lift_eq (S := R) (g := (Polynomial.aeval (0 : k)).toRingHom) hf₁
      Polynomial.X).trans (Polynomial.aeval_X _)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  have : IsDomain R := IsLocalization.isDomain_localization hle
  have hs : s ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective R hle)).2 Polynomial.X_ne_zero
  obtain ⟨ρ, e, x, hx₁, hx₂⟩ := S.exists_member hE (0 : k) 0
  replace hx₁ : x.pos = 0 := e.injective (hx₁.trans (map_zero e).symm)
  replace hx₂ : x.neg = 0 := e.injective (hx₂.trans (map_zero e).symm)
  obtain ⟨m, -⟩ := huniv ρ x (e.symm.toAlgHom.comp (IsLocalization.liftAlgHom (S := R) hf₁)) (by
    rw [hx₁, zero_mul]
    exact ((congrArg e.symm hs₀).trans (map_zero _)).symm)
  exact ⟨f, F', ρ, m, x, hf, hdom ‹_› hs, funext e.symm.commutes ▸ e.symm.bijective, hx₁, hx₂⟩

end SliceBundle

end MainEquivalence
