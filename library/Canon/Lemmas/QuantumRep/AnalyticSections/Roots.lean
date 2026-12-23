/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.AmpleSections.Twists
import Canon.Lemmas.Supplements.PrequantumIntegrality.FunctionalRoot
import Canon.Lemmas.QuantumRep.AnalyticSections.Ampleness
import Canon.Lemmas.QuantumRep.AnalyticSections.LineDifference

/-!
# The line bundle over the moduli variety is no power

Let the moduli space of flat connections be the space of complex points of a variety `X`, with the
complex structure of a point of Teichmüller space over the irreducible classes, and let `L` be an
ample line bundle on `X` whose analytic line bundle is that of the moduli space. Then `L` is no
power of another line bundle. So `L` generates the Picard group of `X` as soon as this group is
cyclic.

## Main results

* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.eq_one_of_iso`: the line bundle `L` has no roots.
* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.zpowers_eq_top`: **it generates the Picard group**,
  if this is cyclic.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints
open StatementNotions StatementNotions.SchemePoints FlatConnection Supplements
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.AnalyticSections

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules}

/-- The global sections of a module over a complex scheme are a complex vector space. -/
@[reducible] def moduleSections (N : X.left.Modules) : Module ℂ Γ(N, ⊤) :=
  Module.compHom _ (constHom (X := X) ⊤)

attribute [local instance] moduleSections

/-- The values at a point of the quotients of the global sections of a line bundle by one that has
no zero there. -/
theorem exists_functional (hN : N.IsInvertible) {p : analyticPoints X} {e : Γ(N, ⊤)}
    (he : basePoint p ∈ nonvanishingLocus N e) :
    ∃ f : Γ(N, ⊤) →ₗ[ℂ] ℂ, f e = 1 ∧ ∀ s, ∃ r : Γ(X.left, nonvanishingLocus N e),
      r • N.res (le_top : nonvanishingLocus N e ≤ ⊤) e = N.res le_top s ∧ evalOrZero r p = f s := by
  have hp : p ∈ pointsIn (nonvanishingLocus N e) := mem_pointsIn_iff.2 he
  have he' := isGenerator_res_nonvanishingLocus hN e _ le_rfl
  simp only [res_self] at he'
  choose r hr using fun s : Γ(N, ⊤) => he'.2 (N.res le_top s)
  dsimp only at hr
  have hadd (s t : Γ(N, ⊤)) : r (s + t) = r s + r t := he'.1 <| by
    dsimp only
    rw [add_smul, hr, hr, hr]
    exact map_add (N.presheaf.map (homOfLE le_top).op).hom s t
  have hsmul (c : ℂ) (s : Γ(N, ⊤)) :
      r (c • s) = X.left.presheaf.map (homOfLE le_top).op (constHom (X := X) ⊤ c) * r s :=
    he'.1 <| by
      dsimp only
      rw [mul_smul, hr, hr]
      exact res_smul _ _ _
  refine ⟨⟨⟨fun s => evalOrZero (r s) p, fun s t => ?_⟩, fun c s => ?_⟩, ?_, fun s =>
    ⟨r s, hr s, rfl⟩⟩
  · rw [hadd, evalOrZero_of_mem _ hp, evalOrZero_of_mem _ hp, evalOrZero_of_mem _ hp, map_add]
  · dsimp only
    rw [hsmul, evalOrZero_mul _ _ hp, evalOrZero_res _ _ hp,
      evalOrZero_of_mem _ (pointsIn_mono le_top hp)]
    exact congrArg (· * _) (congrArg (· c) (evalHom_comp_constHom _ (pointsIn_mono le_top hp)))
  · have h1 : r e = 1 := he'.1 ((hr e).trans (one_smul _ _).symm)
    change evalOrZero (r e) p = 1
    rw [h1, evalOrZero_of_mem _ hp, map_one]

end QuantumRep.AnalyticSections

open QuantumRep.AnalyticSections

namespace Supplements.ModuliLineBundle

open QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} {L : ModuliLineBundle g n d}

/-- **An ample generator has no roots.** -/
theorem Root.eq_one {a : ℕ+} (R : L.Root a) (hL : L.HasChernForm (2 * ampleMultiple n d))
    (hn : 2 ≤ n) : a = 1 := by
  have := L.toNeZero
  have : NeZero ((a : ℕ) : ℤ) := ⟨by exact_mod_cast a.ne_zero⟩
  have h0 := (two_mul_ampleMultiple_pos d).ne'
  have ha : ((a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
  obtain ⟨k, hk⟩ := ((R.hasChernForm_iff (2 * ampleMultiple n d / (a : ℕ))).1
    (by rwa [Int.cast_natCast, mul_div_cancel₀ _ ha])).exists_int hn
  have h1 : (k * (a : ℕ) : ℝ) = 1 := mul_right_cancel₀ h0 <| by
    rw [one_mul, mul_right_comm, ← hk, div_mul_cancel₀ _ ha]
  have h2 : k * (a : ℕ) = 1 := by exact_mod_cast h1
  exact PNat.eq (by exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg _) h2)

end Supplements.ModuliLineBundle

namespace QuantumRep.SUn.QuantumModuli.IsAnalyticLine

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {N L : X.left.Modules}

attribute [local instance] moduleSections

/-- The values of a section under the rotations of the circle bundle. -/
theorem apply_smul_mul_pow {x : Q.Total → analyticPoints X} {k : ℕ+}
    {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ} (hv : Q.IsAnalyticLine h hh x N k v)
    (hN : N.IsInvertible) (s : Γ(N, ⊤)) (c : Circle) {p : Q.Total} (hx : x (c • p) = x p) :
    v s (c • p) * (c : ℂ) ^ (k : ℕ) = v s p := by
  obtain ⟨W, e, a, he, hp, ha⟩ := hv.exists_eq_mul hN s p
  rw [ha p hp, ha (c • p) (by rwa [hx]), hx, mul_assoc, hv.rotate e he c p hp]

/-- If the analytic line bundle of the `a`-th power of a line bundle that is generated by global
sections is the `c`-th power of that of the moduli space, and `a` and `c` are coprime, then `a` is
one. -/
theorem eq_one_of_coprime (hn : 2 ≤ n) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hN : N.IsInvertible) (hN₀ : ∀ y : X.left, ∃ s : Γ(N, ⊤), y ∈ nonvanishingLocus N s)
    {a c : ℕ+} (hac : (a : ℕ).Coprime c)
    {w : ∀ {W : X.left.Opens}, Γ(tensorPower N a, W) → Q.Total → ℂ}
    (hw : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorPower N a) c w) : a = 1 := by
  have hNa := isInvertible_tensorPower hN a
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  obtain ⟨R⟩ := Q.toModuliLineBundle.nonempty_root (V := Γ(N, ⊤))
    (W := fun s => w (powSection s a)) a.ne_zero hac (fun s => hw.continuous_apply hNa hx _)
    (fun s μ q => hw.apply_smul_mul_pow hNa _ μ
      (congrArg Φ.symm ((Q.proj_eq_iff q _).2 ⟨μ, rfl⟩).symm)) fun q => by
    obtain ⟨e, he⟩ := hN₀ (basePoint (Φ.symm (Q.proj q)))
    obtain ⟨f, hf, hfs⟩ := exists_functional hN he
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (w (powSection e a) q) a.pos
    have hp : Φ.symm (Q.proj q) ∈ pointsIn (nonvanishingLocus N e) := mem_pointsIn_iff.2 he
    have hes := (isGenerator_res_nonvanishingLocus hN e).powSection a
    rw [← res_powSection] at hes
    refine ⟨α • f, fun h0 => ?_, fun s => ?_⟩
    · have h1 : α * f e = 0 := congrArg (fun f : Γ(N, ⊤) →ₗ[ℂ] ℂ => f e) h0
      rw [hf, mul_one] at h1
      refine hw.ne_zero _ hes q hp ?_
      rw [hw.res le_top _ hp, ← hα, h1, zero_pow a.ne_zero]
    · obtain ⟨r, hr, hrs⟩ := hfs s
      refine Eq.trans ?_ (value_eq_mul hw.smul (s := powSection s a) (e := powSection e a)
        (f := r ^ (a : ℕ)) le_top le_top
          (by rw [res_powSection, res_powSection, ← powSection_smul, hr]) hp).symm
      rw [← hα, evalOrZero_of_mem _ hp, map_pow, ← evalOrZero_of_mem _ hp, hrs, ← mul_pow, mul_comm]
      rfl
  exact R.eq_one (Supplements.hasChernForm_of_isAmpleGenerator Q.isAmpleGenerator) hn

/-- **The line bundle over the moduli variety is no power.** -/
theorem eq_one_of_iso [QuasiSeparated X.hom] (hn : 2 ≤ n)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh)) (hL : StatementNotions.IsAmple L)
    {v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) (hN : N.IsInvertible) {a : ℕ+}
    (i : tensorPower N a ≅ L) : a = 1 := by
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  obtain ⟨m, r, t, ht⟩ := Checks.AmpleSections.exists_sections_twist hL hN
  let c : ℕ+ := ⟨1 + m * a, by positivity⟩
  obtain ⟨w, hw⟩ := hv.exists_tensorPower hL.1 Φ hΦ c
  obtain ⟨hm, hm'⟩ := exists_mk_tensorPower_eq hL.1 m
  obtain ⟨hc, hc'⟩ := exists_mk_tensorPower_eq hL.1 c
  obtain ⟨ha, ha'⟩ := exists_mk_tensorPower_eq hN a
  obtain ⟨hN', hN''⟩ := exists_mk_tensorPower_eq (hN.tensorObj hm) a
  obtain ⟨j⟩ : Nonempty (tensorPower L c ≅ tensorPower (tensorObj N (tensorPower L m)) a) := by
    refine (Scheme.LineClass.mk_eq_mk_iff (hL := hc) (hM := hN')).1 ?_
    rw [hc', hN'', ← Scheme.LineClass.mk_mul_mk hN hm, mul_pow, hm', ← ha',
      (Scheme.LineClass.mk_eq_mk_iff (hM := hL.1)).2 ⟨i⟩, ← pow_mul, PNat.mk_coe, pow_add, pow_one]
  obtain ⟨w', hw'⟩ := exists_isAnalyticLine_of_iso hw j
  exact hw'.eq_one_of_coprime hn Φ (hN.tensorObj hm) (fun y => (ht y).imp' t fun _ => id) (by
    rw [PNat.mk_coe]
    simp)

/-- **The line bundle over the moduli variety generates the Picard group**, if this group is
cyclic. -/
theorem zpowers_eq_top [QuasiSeparated X.hom] [IsCyclic (Scheme.LineClass X.left)] (hn : 2 ≤ n)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh)) (hL : StatementNotions.IsAmple L)
    {v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) :
    Subgroup.zpowers (Scheme.LineClass.mk L hL.1) = ⊤ := by
  have key (D : Scheme.LineClass X.left) (a : ℕ+)
      (hD : D ^ (a : ℕ) = Scheme.LineClass.mk L hL.1) : a = 1 := by
    obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective D
    obtain ⟨ha, ha'⟩ := exists_mk_tensorPower_eq hN a
    obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 (ha'.trans hD)
    exact hv.eq_one_of_iso hn Φ hΦ hL hN i
  obtain ⟨D, hD⟩ := IsCyclic.exists_zpow_surjective (G := Scheme.LineClass X.left)
  obtain ⟨b, hb⟩ := hD (Scheme.LineClass.mk L hL.1)
  dsimp only at hb
  have hb0 : b ≠ 0 := fun h0 => absurd (key 1 2 (by rw [one_pow, ← hb, h0, zpow_zero])) (by decide)
  have hD' : Subgroup.zpowers D = ⊤ := (Subgroup.eq_top_iff' _).2 hD
  lift b.natAbs to ℕ+ using Int.natAbs_pos.2 hb0 with a ha
  obtain h1 | h1 := b.natAbs_eq
  · rw [h1, ← ha, zpow_natCast] at hb
    rw [← hb, key D a hb, PNat.one_coe, pow_one, hD']
  · rw [h1, ← ha, zpow_neg, zpow_natCast, ← inv_pow] at hb
    rw [← hb, key D⁻¹ a hb, PNat.one_coe, pow_one, Subgroup.zpowers_inv, hD']

end QuantumRep.SUn.QuantumModuli.IsAnalyticLine
