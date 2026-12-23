/-
Sheets of a curve that come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LateMotions
import Canon.Lemmas.SeibergWitten.VortexSurface.LateSheets

/-!
# Sheets that come to rest

The late zeros of a section are covered by sheets, which tend to arcs in the slice. Functions on a
strip are normal fields along the sheets, and these fields have limits, too. We deduce that the
functions have limits in the sense of `LiftEnd`. They depend on the limits of the sheets only, and
they are the same for two curves whose sections differ by unit quaternions.

## Main definitions

* `SeibergWitten.VortexSurface.AreRestingSheets`: sheets that come to rest.
* `SeibergWitten.VortexSurface.LiftEnd.IsOnArcs`: limits of functions that are given by arcs.

## Main results

* `SeibergWitten.VortexSurface.AreRestingSheets.isEnd`: the limits of functions on a strip.
* `SeibergWitten.VortexSurface.AreRestingSheets.exists_liftEnd`: **two curves with one limit.**
-/

open Complex Filter Manifold Module SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The kernel of a derivative whose values fill a plane. -/
private theorem exists_eq_smul_of_apply_eq_zero {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {a b : ℍ[ℝ]} (h0 : D 1 = 0)
    (ha : D (D.adjoint a) = a) (hb : D (D.adjoint b) = b) (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) :
    ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 → D h = 0 → ∃ c : ℝ, h = c • h₀ := by
  let w : Fin 3 → ℍ[ℝ] := ![1, D.adjoint a, D.adjoint b]
  have h1 (x y : ℍ[ℝ]) (hy : D (D.adjoint y) = y) : ⟪D.adjoint x, D.adjoint y⟫ = ⟪x, y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hy]
  have h2 (x h : ℍ[ℝ]) (hh : D h = 0) : ⟪D.adjoint x, h⟫ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hh, inner_zero_right]
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    have h3 (x : ℍ[ℝ]) : ⟪D.adjoint x, 1⟫ = 0 := h2 x 1 h0
    have h4 (x : ℍ[ℝ]) : ⟪1, D.adjoint x⟫ = 0 := by rw [real_inner_comm, h3]
    have h5 : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
    have h6 {x : ℍ[ℝ]} (hx : D (D.adjoint x) = x) : ‖D.adjoint x‖ = ‖x‖ := by
      rw [norm_eq_sqrt_real_inner, h1 x x hx, ← norm_eq_sqrt_real_inner]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w, h1, ha, hb, hab, h3, h4, h5, h6, ha1, hb1]
  have h3 : finrank ℝ (Submodule.span ℝ (range w))ᗮ = 1 := by
    have h4 := (Submodule.span ℝ (range w)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw.linearIndependent, Quaternion.finrank_eq_four,
      Fintype.card_fin] at h4
    omega
  obtain ⟨h₀, -, h4⟩ := finrank_eq_one_iff'.1 h3
  refine ⟨h₀, fun h hre hD => ?_⟩
  have h5 (x : ℍ[ℝ]) (hx : x ∈ range w) : ⟪x, h⟫ = 0 := by
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · simpa [w, Quaternion.inner_def] using hre
    · exact h2 a h hD
    · exact h2 b h hD
  obtain ⟨c, hc⟩ := h4 ⟨h, (Submodule.mem_orthogonal _ _).2 fun x hx =>
    Submodule.span_induction (p := fun x _ => ⟪x, h⟫ = 0) h5 (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {ι : Type*} {n : ℕ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The sheets `F` of the zeros of `σ` come to rest at the end `ς` of the strip, which for `0 < c` is
the end `ς` of the time: over the places in `I` they tend to the arcs `P`, and the fields and the
values of functions on the strip tend to `l` and `l'`. The zeros over late places with fields of
functions that are zero off `W` are on the sheets over `J`. -/
structure AreRestingSheets (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (c ς T : ℝ) (W : Fin n → Set ℝ) (v : ℝ → Y → Fin 3 → ℝ)
    (Ω : Set (ℝ × Y)) (σ : ℝ → Y → ℍ[ℝ]) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (I J : ι → Set ℝ) (P : ι → ℝ → Y)
    (l l' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (F : ι → ℂ → ℝ × Y) : Prop where
  continuousOn (κ : ι) : ContinuousOn (F κ) {z | z.re ∈ I κ ∧ T ≤ ς * z.im}
  mem (κ : ι) (z : ℂ) (hz : z.re ∈ I κ) (hT : T ≤ ς * z.im) : (F κ z).1 = c * z.im ∧
    F κ z ∈ interior Ω ∧ σ (F κ z).1 (F κ z).2 = 0 ∧ π (F κ z) = z
  imQ_mul (κ : ι) (z : ℂ) (hz : z.re ∈ I κ) (hT : T ≤ ς * z.im) (b : EuclideanSpace ℂ (Fin n)) :
    imQ (v (F κ z).1 (F κ z).2) * L (F κ z) b = L (F κ z) b * imQ (direction he u (F κ z).2)
  inner_eq_zero (κ : ι) (z : ℂ) (hz : z.re ∈ I κ) (hT : T ≤ ς * z.im) (b : EuclideanSpace ℂ (Fin n))
    (w w' : ℍ[ℝ]) (hw : imQ (v (F κ z).1 (F κ z).2) * w = w * imQ (direction he u (F κ z).2))
    (hw' : imQ (v (F κ z).1 (F κ z).2) * w' = w' * imQ (direction he u (F κ z).2)) :
    ⟪L' (F κ z) b, star (normalVector e σ (F κ z).1 (F κ z).2 w) * w'⟫ = 0
  tendsto (κ : ι) (x : ℝ) (hx : x ∈ I κ) :
    let l₀ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
    Tendsto (fun z => (F κ z).2) l₀ (𝓝 (P κ x)) ∧ Tendsto (fun z => L (F κ z)) l₀ (𝓝 (l κ x)) ∧
      Tendsto (fun z => L' (F κ z)) l₀ (𝓝 (l' κ x))
  exists_abs_sub_le : ∃ M, ∀ p ∈ stripZeros σ π L L' W, |c * (π p).im - p.1| ≤ M
  exists_eq (p : ℝ × Y) (hp : p ∈ stripZeros σ π L L' W) (hT : T ≤ ς * (π p).im) :
    ∃ κ, (π p).re ∈ J κ ∧ F κ (π p) = p

/-- The limits `Q` of functions on a strip are those over the arcs `P`, at the zeros of `s`, where
the fields and the values of functions tend to `l` and `l'`. -/
structure LiftEnd.IsOnArcs (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (s : Y → ℍ[ℝ])
    (J : ι → Set ℝ) (P : ι → ℝ → Y) (l l' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ])
    (Q : LiftEnd Y n) : Prop where
  eq_iUnion : Q.Z = ⋃ κ, P κ '' J κ
  factor (y : Y) : Q.h y = 1
  exists_eq (y : Y) (hy : y ∈ Q.Z) : ∃ κ, ∃ x ∈ J κ, P κ x = y ∧ Q.s y = x ∧
    Q.E y = (derivMap e (fun _ => s) (0, y)).adjoint ∘L l κ x ∧
    Q.E' y = (derivMap e (fun _ => s) (0, y)).adjoint ∘L l' κ x

/-- Late points over the place `x`. -/
private def lateStrip (ς x : ℝ) : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop

private theorem hasBasis_lateStrip (ς x : ℝ) : (lateStrip ς x).HasBasis
    (fun p : Set ℝ × ℝ => p.1 ∈ 𝓝 x ∧ True)
    fun p => re ⁻¹' p.1 ∩ (fun z : ℂ => ς * z.im) ⁻¹' Ici p.2 :=
  ((𝓝 x).basis_sets.comap re).inf (atTop_basis.comap fun z : ℂ => ς * z.im)

private theorem tendsto_lateStrip {α : Type*} {f : α → ℂ} {l : Filter α} {ς x : ℝ} :
    Tendsto f l (lateStrip ς x) ↔
      Tendsto (fun a => (f a).re) l (𝓝 x) ∧ Tendsto (fun a => ς * (f a).im) l atTop := by
  rw [lateStrip, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff]
  rfl

private theorem neBot_lateStrip {ς : ℝ} (hς : |ς| = 1) (x : ℝ) : (lateStrip ς x).NeBot :=
  (hasBasis_lateStrip ς x).neBot_iff.2 fun {p} hp =>
    ⟨⟨x, ς * p.2⟩, show x ∈ p.1 from mem_of_mem_nhds hp.1, by
      change p.2 ≤ ς * (ς * p.2)
      rw [← mul_assoc, ← abs_mul_abs_self, hς, one_mul, one_mul]⟩

section

variable {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ A B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {ς : ℝ} {s : Y → ℍ[ℝ]} {l : Filter (ℝ × Y)}
  {y : Y} (hS : IsCurveSetting he u v Ω σ A B d foot R) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
  (hς : |ς| = 1) (hσs : HasEnd e s fun t => σ (ς * t)) (hl : l ≤ lateZeros σ ς y)
  (hΩ : ∀ᶠ p in l, p ∈ Ω)
include hS hs hς hσs hl hΩ

/-- The derivative of the limit takes normal vectors to their spinors. -/
private theorem derivMap_adjoint_apply [l.NeBot] {w : ℝ × Y → ℍ[ℝ]} {w₀ : ℍ[ℝ]}
    (hw : Tendsto w l (𝓝 w₀))
    (hvw : ∀ᶠ p in l, imQ (v p.1 p.2) * w p = w p * imQ (direction he u p.2)) :
    let D := derivMap e (fun _ => s) (0, y)
    D (D.adjoint w₀) = w₀ := by
  obtain ⟨h1, h2, h3⟩ := tendsto_lateZeros.1 (tendsto_id'.2 hl)
  have hσ := hS.isNormalSection.contMDiff
  have h4 : Tendsto (fun p : ℝ × Y => normalVector e σ p.1 p.2 (w p)) l
      (𝓝 (normalVector e (fun _ => s) 0 y w₀)) :=
    tendsto_finsetSum _ fun k _ => ((hσs.tendsto_pathDeriv_late (he := he) hς h1 h2 hσ hs
      tendsto_const_nhds).inner hw).smul_const _
  have h5 := hσs.tendsto_pathDeriv_late (he := he) hς h1 h2 hσ hs h4
  dsimp only
  rw [derivMap_apply, ← normalVector_eq_adjoint (0, y)]
  refine tendsto_nhds_unique h5 (hw.congr' ?_)
  filter_upwards [h3, hΩ, hvw] with p k1 k2 k3
  rw [normalVector_eq_adjoint, ← derivMap_apply]
  exact ((hS.apply_adjoint_derivMap k2 k1).1 _ k3).symm

/-- The zeros of the limit are transverse. -/
private theorem exists_kernel [l.NeBot] : ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ],
    h.re = 0 → pathDeriv e (fun _ => s) 0 y h = 0 → ∃ a : ℝ, h = a • h₀ := by
  have h1 (p : ℝ × Y) : ∃ a : ℍ[ℝ], imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) ∧
      ‖a‖ = 1 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    refine ⟨‖alphaPart (v p.1 p.2) (direction he u p.2) q‖⁻¹ •
      alphaPart (v p.1 p.2) (direction he u p.2) q, ?_, norm_smul_inv_norm hq⟩
    rw [mul_smul_comm, imQ_mul_alphaPart (hS.dotProduct_self _ _)
      (dotProduct_direction_self he u (hS.field_ne_zero _)), smul_mul_assoc]
  choose a ha ha1 using h1
  have hb (p : ℝ × Y) : imQ (v p.1 p.2) * (imQ (v p.1 p.2) * a p) =
      imQ (v p.1 p.2) * a p * imQ (direction he u p.2) := by rw [ha, ← mul_assoc, ha]
  have hb1 (p : ℝ × Y) : ‖imQ (v p.1 p.2) * a p‖ = 1 := by
    rw [norm_mul, norm_imQ (hS.dotProduct_self _ _), one_mul, ha1]
  have hab (p : ℝ × Y) : ⟪a p, imQ (v p.1 p.2) * a p⟫ = 0 := by
    have h1 := inner_imQ_mul (v p.1 p.2) (a p) (a p)
    rw [real_inner_comm] at h1
    linarith
  obtain ⟨g, hg⟩ := exists_ultrafilter_le l
  have h2 {a : ℝ × Y → ℍ[ℝ]} (ha : ∀ p, ‖a p‖ = 1) : ∃ a₀, ‖a₀‖ = 1 ∧ Tendsto a g (𝓝 a₀) := by
    obtain ⟨a₀, h3, h4⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).ultrafilter_le_nhds (g.map a)
      (show Tendsto a g _ from tendsto_principal.2 (.of_forall fun p => by simp [ha p]))
    exact ⟨a₀, by simpa using h3, h4⟩
  obtain ⟨a₀, ha₀, h3⟩ := h2 ha1
  obtain ⟨b₀, hb₀, h4⟩ := h2 hb1
  have hgΩ := hΩ.filter_mono hg
  have h5 := derivMap_adjoint_apply hS hs hς hσs (hg.trans hl) hgΩ h3 (.of_forall ha)
  have h6 := derivMap_adjoint_apply hS hs hς hσs (hg.trans hl) hgΩ h4 (.of_forall hb)
  obtain ⟨h₀, h7⟩ := exists_eq_smul_of_apply_eq_zero (by simp [derivMap_apply, pathDeriv]) h5 h6 ha₀
    hb₀ (tendsto_nhds_unique (h3.inner h4) (tendsto_const_nhds.congr fun p => (hab p).symm))
  exact ⟨h₀, fun h hre h0 => h7 h hre (by rw [derivMap_apply, h0])⟩

end

namespace AreRestingSheets

variable {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ A B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {ς c T x : ℝ} {s : Y → ℍ[ℝ]}
  {W : Fin n → Set ℝ} {π : ℝ × Y → ℂ} {L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {I J : ι → Set ℝ} {P : ι → ℝ → Y} {l l' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {F : ι → ℂ → ℝ × Y} {κ : ι}

/-- Late points are in the domain of the sheets. -/
private theorem eventually_mem (hI : IsOpen (I κ)) (hx : x ∈ I κ) :
    ∀ᶠ z in lateStrip ς x, z.re ∈ I κ ∧ T ≤ ς * z.im := by
  obtain ⟨h3, h4⟩ := (tendsto_lateStrip (f := fun z : ℂ => z)).1 tendsto_id
  exact (h3.eventually_mem (hI.mem_nhds hx)).and (h4.eventually_ge_atTop T)

/-- The points of the sheets are late zeros. -/
private theorem tendsto_lateZeros (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P l l' F)
    (hc : 0 < c) (hI : IsOpen (I κ)) (hx : x ∈ I κ) :
    Tendsto (F κ) (lateStrip ς x) (lateZeros σ ς (P κ x)) := by
  obtain ⟨h4, h5⟩ := (tendsto_lateStrip (f := fun z : ℂ => z)).1 tendsto_id
  refine VortexSurface.tendsto_lateZeros.2 ⟨(h5.const_mul_atTop hc).congr' ?_,
    (h.tendsto κ x hx).1, ?_⟩
  · filter_upwards [eventually_mem hI hx] with z hz
    rw [(h.mem κ z hz.1 hz.2).1]
    ring
  · filter_upwards [eventually_mem hI hx] with z hz using (h.mem κ z hz.1 hz.2).2.2.1

/-- The arcs are continuous. -/
theorem continuousOn_arc [RegularSpace Y]
    (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P l l' F) (hς : |ς| = 1) :
    ContinuousOn (P κ) (I κ) := fun x hx => by
  refine ((closed_nhds_basis (P κ x)).tendsto_right_iff).2 fun N hN => ?_
  obtain ⟨⟨U, T'⟩, ⟨hU, -⟩, hUN⟩ := (hasBasis_lateStrip ς x).mem_iff.1 ((h.tendsto κ x hx).1 hN.1)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_mem_nhds_iff.2 hU)]
    with x' hx' hU'
  have : (comap re (𝓝 x') ⊓ comap (fun z => ς * z.im) atTop).NeBot := neBot_lateStrip hς x'
  refine hN.2.mem_of_tendsto (h.tendsto κ x' hx').1 ?_
  obtain ⟨h4, h5⟩ := (tendsto_lateStrip (f := fun z : ℂ => z)).1 (tendsto_id (x := lateStrip ς x'))
  filter_upwards [h4.eventually_mem hU', h5.eventually_ge_atTop T'] with z h6 h7
  exact hUN ⟨h6, h7⟩

section

variable [T2Space Y] [CompactSpace Y] (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P l l' F)
  (hS : IsCurveSetting he u v Ω σ A B d foot R) (hς : |ς| = 1) (hc : 0 < c)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hσs : HasEnd e s fun t => σ (ς * t))
include h hS hς hc hs hσs

omit [T2Space Y] [CompactSpace Y] in
/-- The points of the arcs are transverse zeros of the limit. -/
theorem apply_arc (hI : IsOpen (I κ)) (hx : x ∈ I κ) : s (P κ x) = 0 ∧ ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ],
    h.re = 0 → pathDeriv e (fun _ => s) 0 (P κ x) h = 0 → ∃ a : ℝ, h = a • h₀ := by
  have := neBot_lateStrip hς x
  have h1 := h.tendsto_lateZeros hc hI hx
  obtain ⟨h2, h3, h4⟩ := VortexSurface.tendsto_lateZeros.1 (tendsto_id'.2 h1)
  exact ⟨tendsto_nhds_unique (hσs.tendsto_late hς h2 h3 hs.continuous)
    (tendsto_const_nhds.congr' (h4.mono fun z hz => hz.symm)), exists_kernel hS hs hς hσs h1
      (eventually_map.2 ((eventually_mem hI hx).mono fun z hz =>
        interior_subset (h.mem κ z hz.1 hz.2).2.1))⟩

/-- **Late zeros near a sheet** are on it. -/
private theorem lateZeros_le_map (hI : IsOpen (I κ)) (hx : x ∈ I κ) (hP : InjOn (P κ) (I κ)) :
    lateZeros σ ς (P κ x) ≤ map (F κ) (lateStrip ς x) := by
  have h0 := (h.apply_arc hS hς hc hs hσs hI hx).2
  intro S hS'
  obtain ⟨⟨U, T'⟩, ⟨hU, -⟩, hUS⟩ := (hasBasis_lateStrip ς x).mem_iff.1 hS'
  have h1 : ∀ᶠ p in lateZeros σ ς (P κ x), _ := inf_le_left (a := comap (fun p : ℝ × Y => ς * p.1)
    atTop ⊓ comap Prod.snd (𝓝 (P κ x))) (hσs.eventually_exists_eq_sheet he hς hc
      hS.isNormalSection.contMDiff hs hI hx hP h0 (h.continuousOn κ)
      (fun z hz hT => ⟨(h.mem κ z hz hT).1, (h.mem κ z hz hT).2.2.1⟩)
      (fun x hx => (h.tendsto κ x hx).1) (inter_mem hU (hI.mem_nhds hx)))
  obtain ⟨h2, -, h3⟩ := (VortexSurface.tendsto_lateZeros (f := fun p : ℝ × Y => p)).1
    (tendsto_id (x := lateZeros σ ς (P κ x)))
  filter_upwards [h1, h2.eventually_ge_atTop (c * T'), h3] with p h1 h2 h3
  obtain ⟨z, hz, hzT, rfl⟩ := h1 h3
  refine hUS ⟨hz.1, ?_⟩
  rw [(h.mem κ z hz.2 hzT).1, mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 hc

/-- **The limits of functions on a strip** whose sheets come to rest. -/
theorem isEnd [Finite ι] (hI : ∀ κ, IsOpen (I κ)) (hJ : ∀ κ, IsCompact (J κ)) (hJI : ∀ κ, J κ ⊆ I κ)
    (hP : ∀ κ, InjOn (P κ) (I κ)) {Q : LiftEnd Y n} (hQ : Q.IsOnArcs e s J P l l') :
    Q.IsEnd e c ς W σ π L L' := by
  have hq (y : Y) (hy : y ∈ Q.Z) : ∃ (q q' : EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (κ : ι),
      Q.s y ∈ J κ ∧ P κ (Q.s y) = y ∧ q = l κ (Q.s y) ∧ q' = l' κ (Q.s y) ∧
        Q.E y = (derivMap e (fun _ => s) (0, y)).adjoint ∘L q ∧
        Q.E' y = (derivMap e (fun _ => s) (0, y)).adjoint ∘L q' := by
    obtain ⟨κ, x, hx, h1, rfl, h2, h3⟩ := hQ.exists_eq y hy
    exact ⟨_, _, κ, hx, h1, rfl, rfl, h2, h3⟩
  choose! q q' hq using hq
  have h7 (y : Y) (hy : y ∈ Q.Z) : Tendsto L (lateZeros σ ς y) (𝓝 (q y)) ∧
      Tendsto L' (lateZeros σ ς y) (𝓝 (q' y)) ∧ ∀ᶠ p in lateZeros σ ς y, p ∈ Ω ∧ ∀ b,
        imQ (v p.1 p.2) * L p b = L p b * imQ (direction he u p.2) ∧ ∀ w w' : ℍ[ℝ],
          imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
            imQ (v p.1 p.2) * w' = w' * imQ (direction he u p.2) →
              ⟪L' p b, star (normalVector e σ p.1 p.2 w) * w'⟫ = 0 := by
    obtain ⟨κ, hx, hy, hE, hE', -⟩ := hq y hy
    replace hx := hJI κ hx
    have h6 := h.lateZeros_le_map hS hς hc hs hσs (hI κ) hx (hP κ)
    rw [hy] at h6
    rw [hE, hE']
    refine ⟨(tendsto_map'_iff.2 (h.tendsto κ _ hx).2.1).mono_left h6,
      (tendsto_map'_iff.2 (h.tendsto κ _ hx).2.2).mono_left h6,
      (eventually_map.2 ?_).filter_mono h6⟩
    filter_upwards [eventually_mem (hI κ) hx] with z hz
    exact ⟨interior_subset (h.mem κ z hz.1 hz.2).2.1, fun b =>
      ⟨h.imQ_mul κ z hz.1 hz.2 b, h.inner_eq_zero κ z hz.1 hz.2 b⟩⟩
  obtain ⟨X, X', H, h8⟩ := hS.exists_lateMotion hs hς hσs h7
  refine ⟨h.exists_abs_sub_le, fun {y} hy => ?_, X, X', H, fun y hy => ?_⟩
  · have : (lateZeros σ ς y ⊓ 𝓟 (stripZeros σ π L L' W)).NeBot := frequently_mem_iff_neBot.1 hy
    obtain ⟨g, hg⟩ := exists_ultrafilter_le (lateZeros σ ς y ⊓ 𝓟 (stripZeros σ π L L' W))
    obtain ⟨k1, k2, -⟩ := VortexSurface.tendsto_lateZeros.1 (tendsto_id'.2 (hg.trans inf_le_left))
    have hgW := le_principal_iff.1 (hg.trans inf_le_right)
    obtain ⟨M, hM⟩ := h.exists_abs_sub_le
    have k3 : Tendsto (fun p => ς * (π p).im) g atTop := by
      refine (tendsto_atTop_mono' _ (mem_of_superset hgW fun p hp => ?_)
        (tendsto_atTop_add_const_right _ (-M) k1)).atTop_of_const_mul₀ hc
      have h9 := abs_le.1 (hM p hp)
      change ς * p.1 + -M ≤ c * (ς * (π p).im)
      rcases eq_or_eq_neg_of_abs_eq hς with h | h <;> rw [h] <;> linarith
    obtain ⟨κ, hz⟩ := Ultrafilter.eventually_exists_iff.1 ((k3.eventually_ge_atTop T).mp
      (mem_of_superset hgW fun p hpW hp => h.exists_eq p hpW hp))
    obtain ⟨x, hx, hgx⟩ := (hJ κ).ultrafilter_le_nhds (g.map fun p => (π p).re)
      (le_principal_iff.2 (hz.mono fun p hp => hp.1))
    rw [hQ.eq_iUnion]
    refine mem_iUnion.2 ⟨κ, x, hx, tendsto_nhds_unique (((h.tendsto κ x (hJI κ hx)).1.comp
      (tendsto_lateStrip.2 ⟨hgx, k3⟩)).congr' ?_) k2⟩
    filter_upwards [hz] with p hp using congrArg Prod.snd hp.2
  · obtain ⟨h9, h10, h11, h12⟩ := h8 y hy
    obtain ⟨κ, hx, hy, -, -, hE, hE'⟩ := hq y hy
    replace hx := hJI κ hx
    have h6 := h.lateZeros_le_map hS hς hc hs hσs (hI κ) hx (hP κ)
    rw [hy] at h6
    refine ⟨?_, hE ▸ h9, hE' ▸ h10, hQ.factor y ▸ h11, h12⟩
    refine (tendsto_map'_iff.2 (((continuous_ofReal.tendsto _).comp ((tendsto_lateStrip
      (f := fun z : ℂ => z)).1 tendsto_id).1).congr' ?_)).mono_left h6
    filter_upwards [eventually_mem (hI κ) hx] with z hz
    change _ = π (F κ z) - _
    rw [(h.mem κ z hz.1 hz.2).2.2.2, (h.mem κ z hz.1 hz.2).1, mul_div_cancel_left₀ _ hc.ne',
      eq_sub_iff_add_eq]
    exact re_add_im z

end

/-- **Two curves whose sheets come to rest in the same way** have common limits of functions on
their strips. At the zeros the limits `s` and `s₁` of their sections differ by the factors `w`. -/
theorem exists_liftEnd [T2Space Y] [CompactSpace Y] [Finite ι] {v₁ : ℝ → Y → Fin 3 → ℝ}
    {Ω₁ : Set (ℝ × Y)} {σ₁ A₁ B₁ : ℝ → Y → ℍ[ℝ]} {d₁ : ℝ} {foot₁ : ℝ × Y → ℝ × Y}
    {R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {T₁ : ℝ} {s₁ : Y → ℍ[ℝ]} {π₁ : ℝ × Y → ℂ}
    {L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
    {l₁ l₁' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} {F₁ : ι → ℂ → ℝ × Y}
    (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P l l' F)
    (h₁ : AreRestingSheets he u c ς T₁ W v₁ Ω₁ σ₁ π₁ L₁ L₁' I J P l₁ l₁' F₁)
    (hS : IsCurveSetting he u v Ω σ A B d foot R)
    (hS₁ : IsCurveSetting he u v₁ Ω₁ σ₁ A₁ B₁ d₁ foot₁ R₁) (hς : |ς| = 1) (hc : 0 < c)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁)
    (hσs : HasEnd e s fun t => σ (ς * t)) (hσs₁ : HasEnd e s₁ fun t => σ₁ (ς * t))
    (hI : ∀ κ, IsOpen (I κ)) (hJ : ∀ κ, IsCompact (J κ)) (hJI : ∀ κ, J κ ⊆ I κ)
    (hP : ∀ κ, InjOn (P κ) (I κ)) {w : Y → ℍ[ℝ]} (hw : ∀ κ, ∀ x ∈ I κ, ‖w (P κ x)‖ = 1 ∧
      (∀ b, pathDeriv e (fun _ => s₁) 0 (P κ x) b =
        pathDeriv e (fun _ => s) 0 (P κ x) b * w (P κ x)) ∧
      ∀ b, l₁ κ x b = l κ x b * w (P κ x) ∧ l₁' κ x b = l' κ x b * w (P κ x))
    {V : Fin n → Set ℝ}
    (hl : ∀ κ, ∀ x ∈ J κ, ∃ j b, x ∈ V j ∧ l κ x (EuclideanSpace.single j b) ≠ 0) :
    ∃ Q : LiftEnd Y n, Q.Z = ⋃ κ, P κ '' J κ ∧ IsClosed Q.Z ∧ (∀ y ∈ Q.Z, ∃ j b, Q.s y ∈ V j ∧
        pathDeriv e (fun _ => s) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0) ∧
      Q.IsEnd e c ς W σ π L L' ∧ Q.IsEnd e c ς W σ₁ π₁ L₁ L₁' := by
  let Z : Set Y := ⋃ κ, P κ '' J κ
  let D₀ (y : Y) := derivMap e (fun _ => s) (0, y)
  have hZ (y : Y) (hy : y ∈ Z) : ∃ (x : ℝ) (q q' : EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (κ : ι),
      x ∈ J κ ∧ P κ x = y ∧ q = l κ x ∧ q' = l' κ x := by
    obtain ⟨κ, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact ⟨x, _, _, κ, hx, rfl, rfl, rfl⟩
  choose! x q q' hq using hZ
  let Q : LiftEnd Y n :=
    ⟨Z, x, fun y => (D₀ y).adjoint ∘L q y, fun y => (D₀ y).adjoint ∘L q' y, fun _ => 1⟩
  have h2 : Q.IsOnArcs e s J P l l' := ⟨rfl, fun _ => rfl, fun y hy => by
    obtain ⟨κ, hx, hxy, h2, h3⟩ := hq y hy
    refine ⟨κ, x y, hx, hxy, rfl, ?_, ?_⟩
    · rw [← h2]
    · rw [← h3]⟩
  have h3 : Q.IsOnArcs e s₁ J P l₁ l₁' := ⟨rfl, fun _ => rfl, fun y hy => by
    obtain ⟨κ, x, hx, hxy, h2, h3, h4⟩ := h2.exists_eq y hy
    obtain ⟨k1, k2, k3⟩ := hw κ x (hJI κ hx)
    rw [hxy] at k1 k2 k3
    have k4 (a b : ℍ[ℝ]) : ⟪a * w y, b * w y⟫ = ⟪a, b⟫ := by
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← add_mul, norm_mul, k1, mul_one]
    have k5 (a : ℍ[ℝ]) : (derivMap e (fun _ => s₁) (0, y)).adjoint (a * w y) =
        (derivMap e (fun _ => s) (0, y)).adjoint a := ext_inner_right ℝ fun b => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        derivMap_apply, derivMap_apply, k2, k4]
    refine ⟨κ, x, hx, hxy, h2, h3.trans ?_, h4.trans ?_⟩ <;> ext1 b
    · exact (k5 _).symm.trans (congrArg _ (k3 b).1.symm)
    · exact (k5 _).symm.trans (congrArg _ (k3 b).2.symm)⟩
  refine ⟨Q, rfl, (isCompact_iUnion fun κ => (hJ κ).image_of_continuousOn
    ((h.continuousOn_arc hς).mono (hJI κ))).isClosed, fun y hy => ?_,
    h.isEnd hS hς hc hs hσs hI hJ hJI hP h2, h₁.isEnd hS₁ hς hc hs₁ hσs₁ hI hJ hJI hP h3⟩
  obtain ⟨κ, x, hx, hxy, hQx, hE, -⟩ := h2.exists_eq y hy
  obtain ⟨j, b, hj, hb⟩ := hl κ x hx
  refine ⟨j, b, hQx ▸ hj, fun h4 => hb ?_⟩
  replace hx := hJI κ hx
  have := neBot_lateStrip hς x
  have h5 := derivMap_adjoint_apply hS hs hς hσs (h.tendsto_lateZeros hc (hI κ) hx)
    (eventually_map.2 ((eventually_mem (hI κ) hx).mono fun z hz =>
      interior_subset (h.mem κ z hz.1 hz.2).2.1))
    (w := fun p => L p (EuclideanSpace.single j b)) (tendsto_map'_iff.2
      (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single j b)).continuous.tendsto _).comp
        (h.tendsto κ x hx).2.1))
    (eventually_map.2 ((eventually_mem (hI κ) hx).mono fun z hz => h.imQ_mul κ z hz.1 hz.2 _))
  rw [hxy] at h5
  rw [hE] at h4
  exact h5.symm.trans ((derivMap_apply (fun _ => s) (0, y) _).trans h4)

end AreRestingSheets

end SeibergWitten.VortexSurface
