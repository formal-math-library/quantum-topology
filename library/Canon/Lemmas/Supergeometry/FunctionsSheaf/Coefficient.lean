import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Supergeometry.FunctionsSheaf.NilpotentTaylor
import Canon.Lemmas.Supergeometry.Points
import Canon.Supergeometry.ModuleSheaf

/-!
# Coefficients of functions in the trivialisations of a supermanifold

The value of a function at a point, read in one trivialisation, is a fixed linear combination of
finitely many derivatives at that point of its coefficients in any other trivialisation.

## Main results

* `Supermanifold.Trivialization.eval`: evaluation in a trivialisation.
* `Supermanifold.Trivialization.tendsto_coefficient`: convergence of all derivatives of all
  coefficients at a point in one trivialisation gives convergence of the coefficients there in
  any other.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

namespace Trivialization

/-- The trivialisation over the chart chosen at a point. -/
def ofChart (S : Supermanifold.{u}) (x : S.space) : Trivialization S where
  domain := S.chartDomain x
  image := S.chartImage x
  chart := S.chartMap x
  triv := S.chartTriv x
  triv_parity := S.chartTriv_parity x
  triv_restrict := S.chartTriv_restrict x

variable (t : Trivialization S)

/-- The coordinates of an open set. -/
def coords (U : Opens S.space) : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
  ⟨Subtype.val '' ((fun z => (t.chart.symm z).1) ⁻¹' U),
    t.image.2.isOpenMap_subtype_val _
      (U.2.preimage (continuous_subtype_val.comp t.chart.symm.continuous))⟩

theorem coords_le (U : Opens S.space) : t.coords U ≤ t.image := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

theorem chartPreimage_coords_le (U : Opens S.space) : chartPreimage t.chart (t.coords U) ≤ U := by
  rintro _ ⟨p, ⟨z, hz, hzp⟩, rfl⟩
  obtain rfl : z = t.chart p := Subtype.ext hzp
  simpa using hz

theorem mem_coords {U : Opens S.space} {p : t.domain} (hp : p.1 ∈ U) :
    (t.chart p).1 ∈ t.coords U :=
  ⟨t.chart p, by simpa using hp, rfl⟩

theorem exists_eq_chart {U : Opens S.space} {z : EuclideanSpace ℝ (Fin S.evenDim)}
    (hz : z ∈ t.coords U) : ∃ p : t.domain, p.1 ∈ U ∧ (t.chart p).1 = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨t.chart.symm w, hw, by simp⟩

theorem mem_chartPreimage {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} {p : t.domain}
    (hp : (t.chart p).1 ∈ V) : p.1 ∈ chartPreimage t.chart V :=
  ⟨p, hp, rfl⟩

theorem le_coords {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U) : V ≤ t.coords U := fun z hz => by
  have h := t.mem_coords (U := U) (p := t.chart.symm ⟨z, hV hz⟩)
    (hU (t.mem_chartPreimage (by simpa using hz)))
  simpa using h

/-- Evaluation in a trivialisation at a point with coordinates `z`. -/
def eval {U : Opens S.space} {z : EuclideanSpace ℝ (Fin S.evenDim)} (hz : z ∈ t.coords U) :
    S.functions U →ₐ[ℝ] ExteriorAlgebra ℝ (Fin S.oddDim → ℝ) :=
  (Pi.evalAlgHom ℝ (fun _ : t.coords U => ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) ⟨z, hz⟩).comp
    ((Subalgebra.val _).comp ((t.triv _ (t.coords_le U)).toAlgHom.comp
      (S.restrict (t.chartPreimage_coords_le U)).toAlgHom))

theorem eval_restrict {U U' : Opens S.space} (h : U ≤ U') {z : EuclideanSpace ℝ (Fin S.evenDim)}
    (hz : z ∈ t.coords U) (hz' : z ∈ t.coords U') (a : S.functions U') :
    t.eval hz (S.restrict h a) = t.eval hz' a := by
  have hc : t.coords U ≤ t.coords U' := Set.image_mono fun _ hw => h hw
  have e : S.restrict (t.chartPreimage_coords_le U) (S.restrict h a) =
      S.restrict (chartPreimage_mono t.chart hc) (S.restrict (t.chartPreimage_coords_le U') a) := by
    rw [S.restrict_restrict, S.restrict_restrict]
  show (t.triv _ (t.coords_le U) (S.restrict (t.chartPreimage_coords_le U) (S.restrict h a))).1
    _ = _
  rw [e]
  exact t.triv_restrict _ _ hc (t.coords_le U') _ _

theorem eval_parity {U : Opens S.space} {z : EuclideanSpace ℝ (Fin S.evenDim)}
    (hz : z ∈ t.coords U) (a : S.functions U) :
    t.eval hz ((S.functions U).parity a) = CliffordAlgebra.involute (t.eval hz a) := by
  show (t.triv _ (t.coords_le U)
    (S.restrict (t.chartPreimage_coords_le U) ((S.functions U).parity a))).1 _ = _
  rw [(S.restrict _).map_parity, t.triv_parity]
  rfl

theorem coefficient_eq {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (a : S.functions U) {z : EuclideanSpace ℝ (Fin S.evenDim)} (hz : z ∈ V) :
    t.coefficient hV hU s a z =
      (grassmannBasis S.oddDim).repr (t.eval (t.le_coords hV hU hz) a) s := by
  rw [coefficient, dif_pos hz]
  have e : S.restrict hU a = S.restrict (chartPreimage_mono t.chart (t.le_coords hV hU))
      (S.restrict (t.chartPreimage_coords_le U) a) := (S.restrict_restrict _ _ _).symm
  rw [e, t.triv_restrict V _ (t.le_coords hV hU) (t.coords_le U) _ ⟨z, hz⟩]
  rfl

theorem contDiffOn_coefficient {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (a : S.functions U) : ContDiffOn ℝ ∞ (t.coefficient hV hU s a) V := by
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)) 𝓘(ℝ) ∞
      fun z : V => t.coefficient hV hU s a z.1 := by
    have e : (fun z : V => t.coefficient hV hU s a z.1) = fun z =>
        (grassmannBasis S.oddDim).repr ((t.triv V hV (S.restrict hU a)).1 z) s :=
      funext fun z => by rw [coefficient, dif_pos z.2]
    rw [e]
    exact (t.triv V hV (S.restrict hU a)).2 s
  intro z hz
  have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)) 𝓘(ℝ) ∞
      (t.coefficient hV hU s a) z :=
    (contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)).1 (h ⟨z, hz⟩)
  exact h2.contDiffAt.contDiffWithinAt

theorem coefficient_add {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (a b : S.functions U) :
    t.coefficient hV hU s (a + b) = t.coefficient hV hU s a + t.coefficient hV hU s b := by
  funext z
  simp only [coefficient, Pi.add_apply]
  split
  · rw [map_add, map_add]
    simp
  · simp

theorem coefficient_smul {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (r : ℝ) (a : S.functions U) :
    t.coefficient hV hU s (r • a) = r • t.coefficient hV hU s a := by
  funext z
  simp only [coefficient, Pi.smul_apply, smul_eq_mul]
  split
  · rw [show S.restrict hU (r • a) = r • S.restrict hU a from
      map_smul (S.restrict hU).toAlgHom r a, map_smul]
    simp
  · simp

/-- A smooth function of the coordinates, as a function on the preimage of an open set. -/
def ofCoords (V : Opens (EuclideanSpace ℝ (Fin S.evenDim))) (hV : V ≤ t.image) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)), EuclideanSpace ℝ (Fin S.evenDim); ℝ⟯ →ₐ[ℝ]
      S.functions (chartPreimage t.chart V) :=
  (t.triv V hV).symm.toAlgHom.comp
    { toFun := fun f => ⟨fun z => algebraMap ℝ _ (f z.1), fun s => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ((f.contMDiff.comp contMDiff_subtype_val).mul contMDiff_const)⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun _ => rfl }

theorem triv_ofCoords (V : Opens (EuclideanSpace ℝ (Fin S.evenDim))) (hV : V ≤ t.image)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)), EuclideanSpace ℝ (Fin S.evenDim); ℝ⟯)
    (z : V) : (t.triv V hV (t.ofCoords V hV f)).1 z = algebraMap ℝ _ (f z.1) := by
  simp [ofCoords]
  rfl

variable (t' : Trivialization S)

/-- **Convergence of the derivatives in one trivialisation gives convergence in any other.** -/
theorem tendsto_coefficient {U : Opens S.space}
    {V V' : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U)
    (hV' : V' ≤ t'.image) (hU' : chartPreimage t'.chart V' ≤ U)
    {p : t.domain} {p' : t'.domain} (hpp : p.1 = p'.1) (hpV : (t.chart p).1 ∈ V)
    (hpV' : (t'.chart p').1 ∈ V') {ι : Type*} {l : Filter ι} {a : ι → S.functions U}
    {b : S.functions U}
    (h : ∀ s (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin S.evenDim)),
      Tendsto (fun j => iteratedFDeriv ℝ m (t.coefficient hV hU s (a j)) (t.chart p).1 v) l
        (𝓝 (iteratedFDeriv ℝ m (t.coefficient hV hU s b) (t.chart p).1 v)))
    (s' : Finset (Fin S.oddDim)) :
    Tendsto (fun j => t'.coefficient hV' hU' s' (a j) (t'.chart p').1) l
      (𝓝 (t'.coefficient hV' hU' s' b (t'.chart p').1)) := by
  classical
  set z := (t.chart p).1
  have hz' : (t'.chart p').1 ∈ t'.coords (chartPreimage t.chart V) :=
    t'.mem_coords (hpp ▸ t.mem_chartPreimage hpV)
  let θ : Finset (Fin S.oddDim) → S.functions (chartPreimage t.chart V) := fun s =>
    (t.triv V hV).symm ⟨fun _ => grassmannBasis S.oddDim s, fun _ => contMDiff_const⟩
  let φ := (t'.eval hz').comp (t.ofCoords V hV)
  have hN := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (K := ℝ) (W := Fin S.oddDim → ℝ)
  have hφ : ∀ f, ExteriorAlgebra.algebraMapInv (φ f) = f z := by
    intro f
    set c := ExteriorAlgebra.algebraMapInv (φ f)
    by_contra hne
    let V₂ : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
      ⟨V.1 ∩ {y | f y ≠ c}, V.2.inter (f.contMDiff.continuous.isOpen_preimage _ isOpen_ne)⟩
    have hle : V₂ ≤ V := fun _ hy => hy.1
    have hz₂ : (t'.chart p').1 ∈ t'.coords (chartPreimage t.chart V₂) :=
      t'.mem_coords (hpp ▸ t.mem_chartPreimage ⟨hpV, Ne.symm hne⟩)
    let u : grassmannFunctions S.evenDim S.oddDim V₂ :=
      ⟨fun y => algebraMap ℝ _ (f y.1 - c), fun s => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ((f.contMDiff.comp contMDiff_subtype_val).sub contMDiff_const).mul contMDiff_const⟩
    let w : grassmannFunctions S.evenDim S.oddDim V₂ :=
      ⟨fun y => algebraMap ℝ _ (f y.1 - c)⁻¹, fun s => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        exact (((f.contMDiff.comp contMDiff_subtype_val).sub contMDiff_const).inv₀
          fun y : V₂ => sub_ne_zero.2 y.2.2).mul contMDiff_const⟩
    have hu : IsUnit u := by
      refine ⟨⟨u, w, ?_, ?_⟩, rfl⟩ <;> refine Subtype.ext (funext fun y => ?_) <;>
        show algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) _ *
          algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) _ = 1 <;>
        rw [← map_mul]
      · rw [mul_inv_cancel₀ (sub_ne_zero.2 y.2.2), map_one]
      · rw [inv_mul_cancel₀ (sub_ne_zero.2 y.2.2), map_one]
    have e : S.restrict (chartPreimage_mono t.chart hle) (t.ofCoords V hV (f - algebraMap ℝ _ c)) =
        (t.triv V₂ (hle.trans hV)).symm u := by
      refine (t.triv V₂ (hle.trans hV)).injective (Subtype.ext (funext fun y => ?_))
      rw [AlgEquiv.apply_symm_apply, t.triv_restrict V₂ V hle hV, triv_ofCoords]
      rfl
    have hne0 := (((hu.map (t.triv V₂ (hle.trans hV)).symm).map (t'.eval hz₂)).map
      ExteriorAlgebra.algebraMapInv).ne_zero
    rw [← e, t'.eval_restrict _ hz₂ hz'] at hne0
    apply hne0
    show ExteriorAlgebra.algebraMapInv (φ (f - algebraMap ℝ _ c)) = 0
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
    exact sub_self c
  have key : ∀ c : S.functions U, ∃ G : Finset (Fin S.oddDim) →
      EuclideanSpace ℝ (Fin S.evenDim) → ℝ, (∀ s, ContDiff ℝ ∞ (G s)) ∧
      (∀ s, G s =ᶠ[𝓝 z] t.coefficient hV hU s c) ∧
      t'.coefficient hV' hU' s' c (t'.chart p').1 = ∑ s,
        ((grassmannBasis S.oddDim).coord s').comp (LinearMap.mulRight ℝ (t'.eval hz' (θ s)))
          (NilpotentTaylor.taylorSum (NilpotentTaylor.increment φ z)
            (Module.finrank ℝ (Fin S.oddDim → ℝ) + 1) (G s) z) := by
    intro c
    choose G hG hGe using fun s => DefiningQuotient.exists_contDiff_eventuallyEq V.2 hpV
      (t.contDiffOn_coefficient hV hU s c)
    refine ⟨G, hG, hGe, ?_⟩
    have hev : ∀ᶠ y in 𝓝 z, ∀ s, G s y = t.coefficient hV hU s c y :=
      eventually_all.2 hGe
    obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 hev
    let V₂ : Opens (EuclideanSpace ℝ (Fin S.evenDim)) := ⟨V.1 ∩ W, V.2.inter hWo⟩
    have hle : V₂ ≤ V := fun _ hy => hy.1
    have hz₂ : (t'.chart p').1 ∈ t'.coords (chartPreimage t.chart V₂) :=
      t'.mem_coords (hpp ▸ t.mem_chartPreimage ⟨hpV, hzW⟩)
    let F : Finset (Fin S.oddDim) →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)), EuclideanSpace ℝ (Fin S.evenDim); ℝ⟯ :=
      fun s => ⟨G s, (hG s).contMDiff⟩
    have e : S.restrict ((chartPreimage_mono t.chart hle).trans hU) c =
        S.restrict (chartPreimage_mono t.chart hle) (∑ s, t.ofCoords V hV (F s) * θ s) := by
      refine (t.triv V₂ (hle.trans hV)).injective (Subtype.ext (funext fun y => ?_))
      rw [← S.restrict_restrict (chartPreimage_mono t.chart hle) hU, t.triv_restrict V₂ V hle hV,
        t.triv_restrict V₂ V hle hV, map_sum]
      refine (((grassmannBasis S.oddDim).sum_repr _).symm.trans ?_).trans
        (map_sum ((Pi.evalAlgHom ℝ (fun _ : V => ExteriorAlgebra ℝ (Fin S.oddDim → ℝ))
          ⟨y.1, hle y.2⟩).comp (Subalgebra.val _)) _ _).symm
      refine Finset.sum_congr rfl fun s _ => ?_
      show _ = (t.triv V hV (t.ofCoords V hV (F s) * θ s)).1 ⟨y.1, hle y.2⟩
      rw [map_mul]
      show _ = (t.triv V hV (t.ofCoords V hV (F s))).1 _ * (t.triv V hV (θ s)).1 _
      rw [triv_ofCoords, AlgEquiv.apply_symm_apply, ← Algebra.smul_def]
      congr 1
      show _ = G s y.1
      rw [hW y.1 y.2.2 s, coefficient, dif_pos (hle y.2)]
    have e2 : t'.eval (t'.le_coords hV' hU' hpV') c =
        ∑ s, φ (F s) * t'.eval hz' (θ s) := by
      rw [← t'.eval_restrict ((chartPreimage_mono t.chart hle).trans hU) hz₂, e,
        t'.eval_restrict _ hz₂ hz', map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul _ _ _
    rw [coefficient_eq t' hV' hU' s' c hpV', e2, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [NilpotentTaylor.eq_taylorSum hN φ hφ (F s)]
    rfl
  choose G hG hGe hGv using fun j => key (a j)
  obtain ⟨g, hg, hge, hgv⟩ := key b
  simp only [hGv, hgv]
  refine tendsto_finsetSum _ fun s _ =>
    NilpotentTaylor.tendsto_taylorSum _ _ (fun j => hG j s) (hg s) fun m v => ?_
  simp only [((hGe _ s).iteratedFDeriv ℝ m).self_of_nhds,
    ((hge s).iteratedFDeriv ℝ m).self_of_nhds]
  exact h s m v

end Trivialization

end Supermanifold

end
