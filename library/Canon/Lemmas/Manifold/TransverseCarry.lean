/-
Isotopies that fix a closed submanifold and turn the vectors of a transverse field.
-/
import Canon.Lemmas.Manifold.ConvexDerivative
import Canon.Lemmas.Manifold.FieldExtension
import Canon.Lemmas.Manifold.FixedPointFlow
import Canon.Lemmas.Manifold.ProperFlow
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Manifold.TimeField

/-!
# Turning a transverse field along a closed submanifold

A vector field along a closed submanifold that depends on time and is nowhere tangent to the
submanifold is carried along by an isotopy of the manifold that fixes the submanifold.  The field of
the isotopy vanishes on the submanifold with a function that grows along the given field.

## Main results

* `Manifold.exists_contMDiff_growing`: the function.
* `Manifold.exists_isotopy_carrying`: the isotopy.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}
  {U : ℝ × X → E}

/-- Near a point of an embedded submanifold there is a function that vanishes on the submanifold and
grows along a field which is not tangent to it at this point. -/
theorem exists_growing_near (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle 𝓘(ℝ, E) X)) {t : ℝ} {m : M}
    (h : ∀ w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w : E) ≠ U (t, i m)) :
    ∃ g : ℝ × X → ℝ, ∀ᶠ q in 𝓝 (t, i m), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g q ∧
      (q.2 ∈ range i → g q = 0) ∧ 0 < mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g q ((0 : ℝ), U q) := by
  obtain ⟨N, r, hN, hmN, hr, hri⟩ := hi.exists_localRetraction m
  set φ := extChartAt 𝓘(ℝ, E) (i m) with hφ
  have hφo : IsOpen φ.source := isOpen_extChartAt_source _
  have hiN : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => i (r x)) N := hi.contMDiff.comp_contMDiffOn hr
  set N' := N ∩ (fun x => i (r x)) ⁻¹' φ.source ∩ φ.source
  have hN' : IsOpen N' := (hiN.continuousOn.isOpen_inter_preimage hN hφo).inter hφo
  have hmN' : i m ∈ N' := ⟨⟨hmN, by
    rw [mem_preimage, hri m hmN]
    exact mem_extChartAt_source _⟩, mem_extChartAt_source _⟩
  let κ : X → E := fun x => φ x - φ (i (r x))
  have hφs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  have hφir : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => φ (i (r x))) N' :=
    hφs.comp (hiN.mono fun x hx => hx.1.1) fun x hx => hx.1.2
  have hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ N' := (hφs.mono fun x hx => hx.2).sub hφir
  have hw : mvfderiv 𝓘(ℝ, E) κ (i m) (U (t, i m)) ≠ 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i m) :=
      mdifferentiableAt_extChartAt (mem_chart_source E (i m))
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) r (i m) :=
      (hr.contMDiffAt (hN.mem_nhds hmN)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) i m := hi.contMDiff.mdifferentiableAt (by simp)
    have h4 : ∀ v : TangentSpace 𝓘(ℝ, E) (i m), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i m) v : E) = v :=
      fun v => congrArg (fun L : E →L[ℝ] E => L v) mfderiv_extChartAt_self
    have h5 := (hφir.contMDiffAt (hN'.mem_nhds hmN')).mdifferentiableAt (by simp)
    intro h0
    rw [mvfderiv_fun_sub h1 h5] at h0
    refine h _ ((h4 _).symm.trans ((mfderiv_comp_apply m h1 h3 _).symm.trans
      ((mfderiv_comp_apply_of_eq (g := φ ∘ i) (i m) (h1.comp m h3) h2 (hri m hmN) _).symm.trans
        ((sub_eq_zero.1 h0).symm.trans (h4 _)))))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  let g : ℝ × X → ℝ := fun q => ℓ (κ q.2)
  have hO : IsOpen (univ ×ˢ N' : Set (ℝ × X)) := isOpen_univ.prod hN'
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g (univ ×ˢ N') :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn (hκ.comp contMDiffOn_snd fun q hq => hq.2)
  have hgU := contMDiffOn_mfderiv_apply hO hg (contMDiff_timeField_of_snd hU 0).contMDiffOn
  have hm' : (t, i m) ∈ (univ ×ˢ N' : Set (ℝ × X)) := ⟨mem_univ _, hmN'⟩
  have hpos : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, i m) ((0 : ℝ), U (t, i m)) = 1 := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) g (t, i m) _ :=
      HasMFDerivAt.comp (t, i m) (g := ℓ) ℓ.hasMFDerivAt (HasMFDerivAt.comp (t, i m) (g := κ)
        ((hκ.contMDiffAt (hN'.mem_nhds hmN')).mdifferentiableAt (by simp)).hasMFDerivAt
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (t, i m)))
    exact (congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (0, U (t, i m))) h1.mfderiv).trans hℓ
  refine ⟨g, ?_⟩
  filter_upwards [hO.mem_nhds hm', (hgU.continuousOn.continuousAt (hO.mem_nhds hm')).eventually
    (lt_mem_nhds (hpos ▸ one_pos))] with q hq hq'
  refine ⟨hg.contMDiffAt (hO.mem_nhds hq), ?_, hq'⟩
  rintro ⟨a, ha⟩
  change ℓ (φ q.2 - φ (i (r q.2))) = 0
  rw [← ha, hri a (ha ▸ hq.2.1.1), sub_self, map_zero]

variable [T2Space X] [SigmaCompactSpace X]

/-- **A function that grows along a transverse field.**  For a field that depends on time and is
nowhere tangent to a closed submanifold there is a function that vanishes on the submanifold and
grows there along the field. -/
theorem exists_contMDiff_growing (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hc : IsClosed (range i)) (hU : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (h : ∀ t m w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w : E) ≠ U (t, i m)) :
    ∃ g : ℝ × X → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ t m, g (t, i m) = 0 ∧
      0 < mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, i m) ((0 : ℝ), U (t, i m)) := by
  have hd : ∀ q : ℝ × X, Convex ℝ {D : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) q →L[ℝ] ℝ |
      0 < D ((0 : ℝ), U q)} := fun q =>
    convex_halfSpace_gt (f := fun D : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) q →L[ℝ] ℝ =>
      D ((0 : ℝ), U q)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hloc : ∀ q : ℝ × X, ∃ g : ℝ × X → ℝ, ∀ᶠ y in 𝓝 q,
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g y ∧ g y ∈ {c : ℝ | y.2 ∈ range i → c = 0} ∧
        (y ∈ {q : ℝ × X | q.2 ∈ range i} →
          0 < mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g y ((0 : ℝ), U y)) := fun q => by
    by_cases hq : q.2 ∈ range i
    · obtain ⟨m, hm⟩ := hq
      obtain ⟨g, hg⟩ := exists_growing_near hi hU (t := q.1) (h q.1 m)
      rw [hm] at hg
      exact ⟨g, hg.mono fun y hy => ⟨hy.1, hy.2.1, fun _ => hy.2.2⟩⟩
    · refine ⟨0, ?_⟩
      filter_upwards [(hc.isOpen_compl.preimage continuous_snd).mem_nhds hq] with y hy
      exact ⟨contMDiffAt_const, fun h => (hy h).elim, fun h => (hy h).elim⟩
  obtain ⟨g, hg, hgU⟩ := exists_contMDiff_forall_mem_convex_of_local (F := ℝ)
    (t := fun q : ℝ × X => {c | q.2 ∈ range i → c = 0})
    (fun q a ha b hb s t _ _ _ hq => by simp [ha hq, hb hq]) hd (fun q hq c h => h hq) hloc
  exact ⟨g, hg, fun t m => ⟨(hgU (t, i m)).1 ⟨m, rfl⟩, (hgU (t, i m)).2 ⟨m, rfl⟩⟩⟩

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
/-- A smooth function without zeros on a closed set has there a smooth inverse. -/
theorem exists_contMDiff_mul_eq_one {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] {a : Y → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) {Z : Set Y} (hZ : IsClosed Z)
    (h : ∀ y ∈ Z, a y ≠ 0) : ∃ b : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ b ∧ ∀ y ∈ Z, b y * a y = 1 := by
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := (⊤ : ℕ∞)) (F := ℝ)
    (t := fun y => {c | y ∈ Z → c * a y = 1}) (fun y c hc d hd s t _ _ hst hy => by
      simp only [smul_eq_mul]
      rw [add_mul, mul_assoc, mul_assoc, hc hy, hd hy, mul_one, mul_one, hst]) fun y => by
      by_cases hy : y ∈ Z
      · have hO : IsOpen {y | a y ≠ 0} := isOpen_ne_fun ha.continuous continuous_const
        exact ⟨_, hO.mem_nhds (h y hy), fun y => (a y)⁻¹, fun z hz =>
          ((contDiffAt_inv ℝ hz).contMDiffAt.comp z (ha z)).contMDiffWithinAt,
          fun z hz _ => inv_mul_cancel₀ hz⟩
      · exact ⟨Zᶜ, hZ.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
          fun z hz h => (hz h).elim⟩
  exact ⟨b, b.contMDiff, hb⟩

/-- **An isotopy that carries a transverse field.**  A field that depends on time and is nowhere
tangent to a closed submanifold is carried along by an isotopy that fixes the submanifold.  It fixes
the points where the field is constant, and preserves the functions that are constant along it. -/
theorem exists_isotopy_carrying (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hc : IsClosed (range i)) (hU : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (h : ∀ t m w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w : E) ≠ U (t, i m)) (t₀ : ℝ) :
    ∃ ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X, ψ t₀ = Diffeomorph.refl _ _ _ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => ψ q.1 q.2) ∧
      IsProperMap (fun q : ℝ × X => (q.1, ψ q.1 q.2)) ∧ (∀ t m, ψ t (i m) = i m) ∧
      (∀ t m, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) (i m) (U (t₀, i m)) : E) = U (t, i m)) ∧
      (∀ x, (∀ t, U (t, x) = U (t₀, x)) → ∀ t, ψ t x = x) ∧
      ∀ p : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ p → (∀ q, mvfderiv 𝓘(ℝ, E) p q.2 (U q) = 0) →
        ∀ t x, p (ψ t x) = p x := by
  obtain ⟨f, hf, hfU⟩ := exists_contMDiff_growing hi hc hU h
  obtain ⟨Y, hY, hYd⟩ := exists_hasDerivAt_timeField hU
  obtain ⟨ρ, hρ, hρc⟩ := exists_contMDiff_isCompact_preimage_Iic 𝓘(ℝ, E) X
  have hd : ∀ {f : ℝ × X → ℝ} {V : ℝ × X → E}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨q.2, V q⟩ : TangentBundle 𝓘(ℝ, E) X)) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        fun q => mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) f q ((0 : ℝ), V q) := fun hf hV =>
    contMDiffOn_univ.1 (contMDiffOn_mfderiv_apply isOpen_univ hf.contMDiffOn
      (contMDiff_timeField_of_snd hV 0).contMDiffOn)
  obtain ⟨b, hb, hba⟩ := exists_contMDiff_mul_eq_one (hd hf hU) (hc.preimage continuous_snd) (by
    rintro ⟨t, _⟩ ⟨m, rfl⟩
    exact (hfU t m).2.ne')
  -- the field of the isotopy is `g • Z`
  let Z : ℝ × X → E := fun q => b q • Y q
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, Z q⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    fun q => contMDiffAt_smul_along (hb q) (hY q)
  let c : ℝ × X → ℝ := fun q => f q * mvfderiv 𝓘(ℝ, E) ρ q.2 (Z q)
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ c := by
    refine hf.mul ((hd (hρ.comp contMDiff_snd) hZ).congr fun q => ?_)
    exact (congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (0, Z q)) (HasMFDerivAt.comp q
      (hρ.mdifferentiable (by simp) q.2).hasMFDerivAt (hasMFDerivAt_snd q)).mfderiv).symm
  let θ : ℝ × X → ℝ := fun q => (1 + c q ^ 2)⁻¹
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ θ := fun q =>
    (contDiffAt_inv ℝ (by positivity : 1 + c q ^ 2 ≠ 0)).contMDiffAt.comp q
      ((contMDiff_const.add (hcs.pow 2)) q)
  let g : ℝ × X → ℝ := fun q => θ q * f q
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g := hθ.mul hf
  have hg0 : ∀ t m, g (t, i m) = 0 := fun t m => by simp [g, (hfU t m).1]
  have hgU : ∀ t m, mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, i m) ((0 : ℝ), U (t, i m)) =
      mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) f (t, i m) ((0 : ℝ), U (t, i m)) := fun t m => by
    rw [mvfderiv_fun_mul (hθ.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
    simp [θ, c, (hfU t m).1]
  let W : (q : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) q := fun q => ((1 : ℝ), g q • Z q)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      fun q => (⟨q, W q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × X)) :=
    contMDiff_timeField_of_snd (fun q => contMDiffAt_smul_along (hg q) (hZ q)) 1
  have hWC : ∀ q, |mvfderiv 𝓘(ℝ, E) ρ q.2 (W q : ℝ × E).2| ≤ 1 := fun q => by
    have h1 : mvfderiv 𝓘(ℝ, E) ρ q.2 (g q • Z q) = (1 + c q ^ 2)⁻¹ * c q :=
      (map_smul (mvfderiv 𝓘(ℝ, E) ρ q.2) (g q) (Z q)).trans (mul_assoc _ _ _)
    change |mvfderiv 𝓘(ℝ, E) ρ q.2 (g q • Z q)| ≤ 1
    rw [h1, abs_mul, abs_inv, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
    nlinarith [sq_nonneg (|c q| - 1), sq_abs (c q), abs_nonneg (c q)]
  obtain ⟨φ, hφ0, hφ, hφW, hφC, hφf⟩ :=
    exists_isotopy_of_proper_timeField hW (fun _ => rfl) hρ hρc hWC
  have hφi : ∀ t m, φ t (i m) = i m := fun t m => hφf (i m) (fun t => by
    change g (t, i m) • Z (t, i m) = 0
    rw [hg0, zero_smul]) t
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun q : ℝ × X => φ q.1 ((φ t₀).symm q.2) :=
    hφ.comp (contMDiff_fst.prodMk ((φ t₀).symm.contMDiff.comp contMDiff_snd))
  have hfix : ∀ t m, φ t ((φ t₀).symm (i m)) = i m := fun t m => by
    have h1 := (φ t₀).symm_apply_apply (i m)
    rw [hφi] at h1
    rw [h1, hφi]
  have : LocallyCompactSpace X := locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  refine ⟨fun t => (φ t₀).symm.trans (φ t), Diffeomorph.ext fun x => (φ t₀).apply_symm_apply x, hs,
    (isProperMap_of_abs_sub_le hφ.continuous hρ.continuous hρc hφC).comp
      ((Homeomorph.refl ℝ).prodCongr (φ t₀).symm.toHomeomorph).isProperMap, hfix, fun t m => ?_,
    fun x hx t => ?_, fun p hp hpU t x => ?_⟩
  · refine mfderiv_eq_of_hasDerivAt (W := W) (ψ := fun t x => φ t ((φ t₀).symm x)) (t₀ := t₀) hs hg
      hZ (fun _ => rfl) (fun x => hφW _) (fun t => hfix t m) (fun t => hg0 t m)
      (y := fun t => U (t, i m)) (fun t => (hYd t (i m)).congr_deriv ?_) ?_ t
    · rw [hgU]
      change Y (t, i m) = _ • b (t, i m) • Y (t, i m)
      rw [smul_smul, mul_comm, hba _ ⟨m, rfl⟩, one_smul]
    · have h1 : (fun x => φ t₀ ((φ t₀).symm x)) = id := funext (φ t₀).apply_symm_apply
      exact (congrArg (fun f : X → X => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (i m) : E →L[ℝ] E)
        (U (t₀, i m))) h1).trans (congrArg (fun L : E →L[ℝ] E => L (U (t₀, i m))) mfderiv_id)
  · have h1 : ∀ t, φ t x = x := hφf x fun t => by
      change g (t, x) • b (t, x) • Y (t, x) = 0
      rw [(hYd t x).unique ((hasDerivAt_const t (U (t₀, x))).congr_of_eventuallyEq
        (.of_forall hx)), smul_zero, smul_zero]
    have h2 := (φ t₀).symm_apply_apply x
    rw [h1] at h2
    exact (congrArg (φ t) h2).trans (h1 t)
  · have h1 : ∀ (D : E →L[ℝ] ℝ) (q : ℝ × X), (∀ t, D (U (t, q.2)) = 0) → D (g q • b q • Y q) = 0 :=
      fun D q hD => by
        rw [map_smul, map_smul, (D.hasFDerivAt.comp_hasDerivAt q.1 (hYd q.1 q.2)).unique
          ((hasDerivAt_const q.1 (0 : ℝ)).congr_of_eventuallyEq (.of_forall hD)), smul_zero,
          smul_zero]
    have h2 := abs_sub_le_of_isMIntegralCurve (hφW ((φ t₀).symm x)) (hp.mdifferentiable (by simp))
      (C := 0) (fun q => (congrArg abs (h1 _ q fun t => hpU (t, q.2))).trans_le abs_zero.le) t₀ t
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero, (φ t₀).apply_symm_apply] at h2
    exact h2

end Manifold
