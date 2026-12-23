/-
Stable points of the fibres of the multiplicative moment map in the sense of invariant theory.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.GroupSemiInvariants
import Canon.Lemmas.ShortProofs.QuiverStability.ClosedOrbits
import Canon.Lemmas.ShortProofs.QuiverStability.LocusLimit

/-!
# Stable points and closed orbits

King's criterion for the stable points of a fibre of the multiplicative moment map agrees with the
definition of geometric invariant theory, by semi-invariants, closed orbits and stabilisers.

## Main results

* `QuantumGroup.FramedLocusRing.isStablePoint_iff_closed_orbits`
-/

noncomputable section

universe u v

namespace QuantumGroup.FramedLocusRing

open SourceTargetQuiver QuiverFrobenius Matrix ShortProofs.QuiverStability

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The transposed matrices of a change of basis. -/
def transposed (h : ∀ v, GL (Fin (d v)) ℂ) (v : Q.I₀) : GL (Fin (d v)) ℂ :=
  ⟨(h v).valᵀ, (h v)⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

variable [Fintype Q.I₁]

/-- The matrices of a point after a change of basis. -/
theorem locusCoordinates_comp_changeBasis (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (h : ∀ v, GL (Fin (d v)) ℂ) : locusCoordinates (x.comp (changeBasis h)) =
      ShortProofs.QuiverStability.changeBasis (transposed h) (locusCoordinates x) := by
  have h1 (a : Q.I₁ ⊕ Q.I₁) : ((gen ℂ Q d a).map (changeBasis h)).map x =
      (h (Q.doubledSource a)).valᵀ * (gen ℂ Q d a).map x * (h (Q.doubledTarget a))⁻¹.valᵀ := by
    have h2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
        (constTranspose (Q := Q) (d := d) M).map x = Mᵀ := Matrix.ext fun _ _ => x.commutes _
    rw [map_changeBasis, Matrix.map_mul (f := x), Matrix.map_mul (f := x), h2, h2]
  exact funext fun e => congrFun (congrFun (h1 e.1) e.2.1) e.2.2

/-- Points with the same matrices are equal. -/
theorem eq_of_locusCoordinates {x y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (h : locusCoordinates x = locusCoordinates y) : x = y :=
  algHom_ext fun a => Matrix.ext fun i j => congrFun h ⟨a, (i, j)⟩

/-- A point moved by `h` is `x` when the matrices are changed by the transposes of `h`. -/
theorem comp_changeBasis_eq_iff {x y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ} {h : ∀ v, GL (Fin (d v)) ℂ} :
    x.comp (changeBasis h) = y ↔
      ShortProofs.QuiverStability.changeBasis (transposed h) (locusCoordinates x) =
        locusCoordinates y := by
  rw [← locusCoordinates_comp_changeBasis]
  exact ⟨congrArg _, eq_of_locusCoordinates⟩

/-- A semi-invariant of weight `θ ^ m` at which a point does not vanish makes the scalars act
trivially on it. -/
theorem sum_eq_zero_of_semiInvariant [Fintype Q.I₀] {θ : Q.I₀ → ℤ} {m : ℕ} (hm : 0 < m)
    {f : FramedLocusRing ℂ Q d} {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ} (hf : x f ≠ 0)
    (h : ∀ h, x (changeBasis h f) = (∏ v, (h v).val.det ^ θ v) ^ m * x f) :
    ∑ v, θ v * (d v : ℤ) = 0 := by
  let c : ∀ v, GL (Fin (d v)) ℂ := fun v =>
    Units.map (algebraMap ℂ (Matrix (Fin (d v)) (Fin (d v)) ℂ)).toMonoidHom
      (Units.mk0 2 two_ne_zero)
  have hc (v : Q.I₀) : (c v).val = (2 : ℂ) • 1 := Algebra.algebraMap_eq_smul_one _
  have hc' (v : Q.I₀) : (c v)⁻¹.val = (2 : ℂ)⁻¹ • 1 := Algebra.algebraMap_eq_smul_one _
  have h1 : x.comp (changeBasis c) = x := comp_changeBasis_eq_iff.2 <| funext fun e => by
    change ((c (Q.doubledSource e.1)).valᵀ * arrowMatrix (locusCoordinates x) e.1 *
      (c (Q.doubledTarget e.1))⁻¹.valᵀ) e.2.1 e.2.2 = _
    rw [hc, hc']
    simp [arrowMatrix]
  have h2 := h c
  rw [← AlgHom.comp_apply, h1] at h2
  have h3 := mul_right_cancel₀ hf ((one_mul (x f)).trans h2)
  have h4 (t : Finset Q.I₀) : ∏ v ∈ t, (c v).val.det ^ θ v =
      (2 : ℂ) ^ ∑ v ∈ t, θ v * (d v : ℤ) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert v t hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, zpow_add₀ two_ne_zero, hc, det_smul,
        det_one, mul_one, Fintype.card_fin, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (θ v)]
  have h5 := congrArg norm h3
  rw [h4, norm_one, norm_pow, norm_zpow, Complex.norm_ofNat, eq_comm,
    pow_eq_one_iff_of_nonneg (by positivity) hm.ne'] at h5
  exact (zpow_eq_one_iff_right₀ zero_le_two one_lt_two.ne').1 h5

variable [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]

/-- **Stability in the sense of geometric invariant theory.**  Let `d` be nonzero and let `x` be a
point of the fibre `X` of the multiplicative moment map over the scalars `g`, on which `GL_d` acts
by change of basis.  Then `x` is `θ`-stable (`FramedLocusRing.IsStablePoint`, King's criterion)
exactly when (King 1994, Definition 2.1) some semi-invariant function `f` on `X` of weight `θ ^ m`,
with `m > 0`, does not vanish at `x`, all orbits in the open subset `f ≠ 0` of `X` are closed in it,
and the stabiliser of `x` is finite modulo the scalars, which act trivially.

The function `changeBasis h f` is `x ↦ f (h⁻¹ x)`, so that the points `y.comp (changeBasis h)` form
the orbit of `y`; a point lies in its closure when every function that vanishes on the orbit
vanishes there.

See more: ganev-jordan-safronov p.45 -/
theorem isStablePoint_iff_closed_orbits (hd : ∃ v, d v ≠ 0) (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ)
    (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) (hx : ∀ p ∈ fibreIdeal ℂ Q d g, x p = 0) :
    IsStablePoint θ x ↔ ∃ m > 0, ∃ f : FramedLocusRing ℂ Q d,
      (∀ h, changeBasis h f - (∏ v, (h v).val.det ^ θ v) ^ m • f ∈ fibreIdeal ℂ Q d g) ∧
      x f ≠ 0 ∧
      (∀ y z : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, (∀ p ∈ fibreIdeal ℂ Q d g, y p = 0) →
        y f ≠ 0 → z f ≠ 0 → (∀ p, (∀ h, y (changeBasis h p) = 0) → z p = 0) →
          ∃ h, y.comp (changeBasis h) = z) ∧
      ∃ T : Set (∀ v, GL (Fin (d v)) ℂ), T.Finite ∧ ∀ h, x.comp (changeBasis h) = x →
        ∃ k ∈ T, ∃ c : ℂ, ∀ v, (h v).val = c • (k v).val := by
  constructor
  · intro hs
    obtain ⟨m, hm, f, hf, hxf, hst⟩ := exists_locus_semiInvariant (fibreIdeal ℂ Q d g) θ x hs
    have hdest (y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) (hy : y f ≠ 0) :
        ¬ IsDestabilised θ (locusCoordinates y) :=
      ((isStablePoint_locus_iff θ y).1 (hst y hy)).2.2
    refine ⟨m, hm, f, fun h => ?_, hxf, fun y z _ hy hz hyz => ?_, {1}, Set.finite_singleton _,
      fun h hh => ⟨1, rfl, ?_⟩⟩
    · simpa only [_root_.zpow_mul', zpow_natCast, Finset.prod_pow] using
        (GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup g θ m f).1 hf h
    · obtain ⟨k, hk⟩ := exists_changeBasis_eq hs.1 (hdest y hy) (hdest z hz) fun P hP => by
        have heval (y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
            y (toLocus P) = MvPolynomial.eval (locusCoordinates y) P := by
          rw [← MvPolynomial.coe_aeval_eq_eval]
          exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := y.comp toLocus)
            (g := MvPolynomial.aeval (locusCoordinates y)) fun e => by
              rw [MvPolynomial.aeval_X]; rfl) P
        rw [← heval]
        refine hyz _ fun h => (heval (y.comp (changeBasis h))).trans ?_
        rw [locusCoordinates_comp_changeBasis, hP]
      exact ⟨transposed k, comp_changeBasis_eq_iff.2 hk⟩
    · obtain ⟨c, hc⟩ := eq_smul_one_of_intertwines hs.1 (hdest x hxf)
        (φ := fun v => (transposed h v).val) fun a => by
          have h1 := congrArg (fun y => arrowMatrix y a) (comp_changeBasis_eq_iff.1 hh)
          have h2 : (transposed h (Q.doubledSource a)).val * arrowMatrix (locusCoordinates x) a *
            (transposed h (Q.doubledTarget a))⁻¹.val = arrowMatrix (locusCoordinates x) a := h1
          nth_rw 2 [← h2]
          simp [Matrix.mul_assoc]
      exact ⟨c, fun v => transpose_injective ((hc v).trans (by simp))⟩
  · rintro ⟨m, hm₀, f, hf, hxf, hcl, T, hT, hstab⟩
    have hfg (h : ∀ v, GL (Fin (d v)) ℂ) :
        x (changeBasis h f) = (∏ v, (h v).val.det ^ θ v) ^ m * x f := by
      have := hx _ (hf h)
      rwa [map_sub, map_smul, sub_eq_zero] at this
    refine (isStablePoint_locus_iff θ x).2
      ⟨sum_eq_zero_of_semiInvariant hm₀ hxf hfg, hd, fun hdest => ?_⟩
    have hm (k : ∀ v, GL (Fin (d v)) ℂ) {z : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
        (hz : locusCoordinates z =
          ShortProofs.QuiverStability.changeBasis k (locusCoordinates x)) :
        x.comp (changeBasis (transposed k)) = z := comp_changeBasis_eq_iff.2 hz.symm
    obtain ⟨l, hl, hinj⟩ := exists_stabiliser_of_isDestabilised hm₀ hdest hxf
      (fun k z hz => by
        rw [← hm k hz, AlgHom.comp_apply, hfg]
        simp only [transposed, det_transpose])
      (fun z hz hzf => by
        obtain ⟨h, hh⟩ := hcl x z hx hxf hzf fun p hp => hz p fun k y hy => by
          rw [← hm k hy]
          exact hp _
        exact ⟨_, (comp_changeBasis_eq_iff.1 hh).symm⟩)
    choose k hk c hc using fun t => hstab (transposed (l t)) (hm (l t) (hl t).symm)
    have := hT.to_subtype
    have : Infinite ℂˣ := Infinite.of_injective
      (fun n : ℕ => Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)) fun a b hab => by
        simpa using congrArg Units.val hab
    obtain ⟨s, t, hst, hkst⟩ := Finite.exists_ne_map_eq_of_infinite fun t : ℂˣ => (⟨k t, hk t⟩ : T)
    have hcs : c s ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := hd
      have : NeZero (d v) := ⟨hv⟩
      exact (transposed (l s) v).ne_zero (by rw [hc, h0, zero_smul])
    refine hst (hinj s t (c t / c s) fun v => transpose_injective ?_)
    have h1 := hc s v
    have h2 := hc t v
    rw [← show k s = k t from congrArg Subtype.val hkst] at h2
    rw [transpose_smul]
    exact h2.trans (by rw [← inv_smul_smul₀ hcs (k s v).val, ← h1, smul_smul]; rfl)

end QuantumGroup.FramedLocusRing

end
