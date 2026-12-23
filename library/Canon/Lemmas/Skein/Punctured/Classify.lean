/-
Simple closed curves of the once-punctured torus up to isotopy: a curve which is not contractible
is carried by an isotopy of the surface onto the straight line of its slope, or onto the loop
round the puncture.
-/
import Canon.Lemmas.Skein.Fibred.ThickenedClass
import Canon.Lemmas.Skein.Punctured.Span
import Canon.Lemmas.Skein.Punctured.NotIsotopic
import Canon.Lemmas.Skein.Punctured.CircleEssential
import Canon.Lemmas.Skein.Punctured.Rechart
import Canon.Lemmas.Skein.CurveLink
import Canon.Surface.Multicurve

/-!
# Simple closed curves of the once-punctured torus up to isotopy

The class in the skein algebra of a simple closed curve of the once-punctured torus is a multiple
of the unit, of the class of the loop round the puncture, or of the class of the straight line of
its slope (`Skein.Punctured.isStdLoop_pClass`).  Over the integers the diagram map tells these
three cases apart and turns proportional classes into an isotopy of the surface
(`Skein.Fibred.exists_isotopy_of_thickened_smul_eq`).  Hence a simple closed curve whose lift to
the plane advances by `w ≠ 0` is carried by an isotopy onto the straight line of slope `w`, and
`w` is primitive; a curve which is not contractible and whose lift closes up is carried onto the
loop round the puncture.  An isotopy does not change the class of the vertical band over a curve,
so the classes of these curves are the classes of the line and of the loop, over every ring.

## Main results

* `Skein.Punctured.homotopic_id_of_smooth_family`,
  `Skein.Punctured.curveClass_image_of_smooth_family`: the time-one map of a smooth family of
  diffeomorphisms starting at the identity is homotopic to the identity and keeps the class of
  every link.
* `Skein.Punctured.IsPLoop.exists_family_slopeLoop`: a curve advancing by `w ≠ 0` is carried onto
  the line of slope `w`, and `w` is primitive.
* `Skein.Punctured.IsPLoop.exists_family_punctureLoop`: a curve which is not contractible and
  does not advance is carried onto the loop round the puncture.
* `Skein.Punctured.IsPLoop.pClass_eq_slopeClass`,
  `Skein.Punctured.IsPLoop.pClass_eq_punctureClass`: the classes of these curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-! ### Smooth families of diffeomorphisms of the punctured torus -/

section Family

variable {G : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
  Surface.puncturedTorus}

/-- The time-one map of a smooth family of diffeomorphisms of the punctured torus which starts at
the identity is homotopic to the identity. -/
theorem homotopic_id_of_smooth_family
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × Surface.puncturedTorus => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x) :
    (((G 1).toHomeomorph : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus) :
      C(Surface.puncturedTorus, Surface.puncturedTorus)).Homotopic
        (ContinuousMap.id Surface.puncturedTorus) := by
  refine ContinuousMap.Homotopic.symm ⟨?_⟩
  exact
    { toFun := fun z => G (z.1 : ℝ) z.2
      continuous_toFun := hG.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by
        change G ((0 : unitInterval) : ℝ) z = z
        rw [Set.Icc.coe_zero]
        exact h0 z
      map_one_left := fun z => by
        change G ((1 : unitInterval) : ℝ) z = (G 1) z
        rw [Set.Icc.coe_one] }


variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A smooth family of diffeomorphisms of the punctured torus which starts at the identity does
not change the class of a link: the vertical band over the image of the link under the time-one
map has the class of the vertical band over the link. -/
theorem curveClass_image_of_smooth_family
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × Surface.puncturedTorus => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x) {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus n) :
    curveClass o' R A (G 1 '' K.carrier) = curveClass o' R A K.carrier := by
  have hsmooth : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × ℝ => (K.mapDiffeo (G p.1)) i p.2 := fun i =>
    hG.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))
  have hfam := SkeinModule.mk_ofSet_eq_of_link_family (thickenedOrientation o') R A
    (Φ := fun u => K.mapDiffeo (G u)) hsmooth
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  have hc0 : (K.mapDiffeo (G 0)).carrier = K.carrier := by
    rw [Knot.Link.carrier_mapDiffeo]
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [h0]
    · intro hy
      exact ⟨y, hy, h0 y⟩
  rw [hc0, Knot.Link.carrier_mapDiffeo] at hfam
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  exact hfam.symm

end Family

/-! ### From an isotopy of the half-plane copy to a family of diffeomorphisms -/

/-- An isotopy of the copy of the punctured torus charted over the half-plane, read on the
punctured torus: a smooth family of diffeomorphisms which starts at the identity. -/
theorem exists_family_of_isotopy
    (Ψ : (ℝ × halfPlanePuncturedTorus) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × halfPlanePuncturedTorus))
    (h1 : ∀ q, (Ψ q).1 = q.1) (h0 : ∀ p, Ψ (0, p) = (0, p)) :
    ∃ G : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
        Surface.puncturedTorus,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        (fun q : ℝ × Surface.puncturedTorus => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ ∀ t x, rechart (G t x) = (Ψ (t, rechart x)).2 := by
  refine ⟨fun t => rechart.trans ((SurfaceDiagram.timeDiffeo Ψ h1 t).trans rechart.symm), ?_,
    fun x => ?_, fun t x => ?_⟩
  · have h : (fun q : ℝ × Surface.puncturedTorus =>
        (rechart.trans ((SurfaceDiagram.timeDiffeo Ψ h1 q.1).trans rechart.symm)) q.2) =
        fun q : ℝ × Surface.puncturedTorus => rechart.symm (Ψ (q.1, rechart q.2)).2 := rfl
    rw [h]
    exact rechart.symm.contMDiff.comp (contMDiff_snd.comp (Ψ.contMDiff.comp
      (contMDiff_fst.prodMk (rechart.contMDiff.comp contMDiff_snd))))
  · change rechart.symm (Ψ (0, rechart x)).2 = x
    rw [h0]
    exact rechart.symm_apply_apply x
  · change rechart (rechart.symm (Ψ (t, rechart x)).2) = (Ψ (t, rechart x)).2
    exact rechart.apply_symm_apply _

/-! ### Curves with proportional classes over the integers -/

/-- Two lifted simple closed curves of the punctured torus, neither of them covering a
contractible curve, whose classes over the integers at `A = 1` are proportional, are carried to
each other by a smooth family of diffeomorphisms which starts at the identity. -/
theorem exists_family_of_pClass_eq_smul
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (hc : IsPLoop c w) (hc' : IsPLoop c' w')
    (hess : ¬ Surface.IsContractibleCurve (range fun s => proj (c s)))
    (hess' : ¬ Surface.IsContractibleCurve (range fun s => proj (c' s))) {r : ℤ}
    (hr : pClass o' ℤ 1 ![c] = r • pClass o' ℤ 1 ![c']) :
    ∃ G : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
        Surface.puncturedTorus,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        (fun q : ℝ × Surface.puncturedTorus => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ G 1 '' pSet ![c] = pSet ![c'] := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hm := isPMulti_single hc
  have hm' := isPMulti_single hc'
  obtain ⟨Ψ, h1, h0, himg⟩ := Fibred.exists_isotopy_of_thickened_smul_eq hE o' rechart ℤ 1
    (c := fun i s => proj ((![c] : Fin 1 → ℝ → ℝ × ℝ) i s))
    (c' := fun i s => proj ((![c'] : Fin 1 → ℝ → ℝ × ℝ) i s))
    (isCoreSystem_liftCore hm (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (isCoreSystem_liftCore hm' (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (coreSpan_liftCore o' ℤ 1 hm (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (coreSpan_liftCore o' ℤ 1 hm' (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (fun i => by simpa only [Matrix.cons_val_fin_one] using hess)
    (fun i => by simpa only [Matrix.cons_val_fin_one] using hess') hr
  obtain ⟨G, hG, hG0, hGΨ⟩ := exists_family_of_isotopy Ψ h1 h0
  refine ⟨G, hG, hG0, ?_⟩
  have h2 : rechart '' (G 1 '' pSet ![c]) = rechart '' pSet ![c'] := by
    have h3 : pSet ![c] = ⋃ i, range fun s => proj ((![c] : Fin 1 → ℝ → ℝ × ℝ) i s) := rfl
    have h4 : pSet ![c'] = ⋃ i, range fun s => proj ((![c'] : Fin 1 → ℝ → ℝ × ℝ) i s) := rfl
    rw [h3, h4, ← himg, ← image_comp, ← image_comp]
    exact image_congr fun x _ => hGΨ 1 x
  exact (image_eq_image rechart.injective).1 h2

/-! ### Curves which advance -/

/-- Over the integers, the class of a simple closed curve of the punctured torus which is not
contractible is not a multiple of the unit. -/
theorem IsPLoop.pClass_ne_smul_one
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hess : ¬ Surface.IsContractibleCurve (range fun s => proj (c s))) (r : ℤ) :
    pClass o' ℤ 1 ![c] ≠ r • (1 : SkeinAlgebra o' ℤ 1) := by
  intro h
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hm := isPMulti_single hc
  have hm0 : IsPMulti (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ → ℝ × ℝ) :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hr : pClass o' ℤ 1 ![c] =
      r • pClass o' ℤ 1 (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
    rw [pClass_of_isEmpty]
    exact h
  obtain ⟨Ψ, -, -, himg⟩ := Fibred.exists_isotopy_of_thickened_smul_eq hE o' rechart ℤ 1
    (c := fun i s => proj ((![c] : Fin 1 → ℝ → ℝ × ℝ) i s))
    (c' := fun (i : Fin 0) s => proj ((fun i : Fin 0 => i.elim0 : Fin 0 → ℝ → ℝ × ℝ) i s))
    (isCoreSystem_liftCore hm (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (isCoreSystem_liftCore hm0 (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (coreSpan_liftCore o' ℤ 1 hm (z := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl)
    (coreSpan_liftCore o' ℤ 1 hm0 (z := fun _ _ => 0) (fun _ => contDiff_const)
      fun _ _ => rfl)
    (fun i => by simpa only [Matrix.cons_val_fin_one] using hess) (fun i => i.elim0) hr
  have hempty : (⋃ i : Fin 0, range fun s =>
      proj ((fun i : Fin 0 => i.elim0 : Fin 0 → ℝ → ℝ × ℝ) i s)) = ∅ := iUnion_of_empty _
  rw [hempty, image_empty, image_eq_empty, image_eq_empty] at himg
  have hmem : proj (c 0) ∈ ⋃ i, range fun s => proj ((![c] : Fin 1 → ℝ → ℝ × ℝ) i s) :=
    mem_iUnion.2 ⟨0, 0, rfl⟩
  rw [himg] at hmem
  exact hmem

/-- **Simple closed curves of the punctured torus which advance.**  If the lift of a simple
closed curve of the once-punctured torus advances by `w ≠ 0` in one turn, then `w₁` and `w₂` are
coprime, and a smooth family of diffeomorphisms of the punctured torus which starts at the
identity carries the curve onto the straight line of slope `w`. -/
theorem IsPLoop.exists_family_slopeLoop {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hw : w ≠ 0) :
    IsCoprime w.1 w.2 ∧
      ∃ G : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
          Surface.puncturedTorus,
        ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
          (fun q : ℝ × Surface.puncturedTorus => G q.1 q.2) ∧
        (∀ x, G 0 x = x) ∧ G 1 '' pSet ![c] = pSet ![slopeLoop w] := by
  let o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus :=
    Surface.torusOrientation.restrictOpens Surface.puncturedTorus
  have hess := not_isContractibleCurve_of_period_ne_zero hc hw
  obtain ⟨r, h | h | ⟨hcop, h⟩⟩ := isStdLoop_pClass o' ℤ 1 hc
  · exact absurd h (hc.pClass_ne_smul_one o' hess r)
  · -- a multiple of the class of the loop round the puncture: the periods differ
    exfalso
    have hρ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hρ1 : 1 / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have hess' : ¬ Surface.IsContractibleCurve (range fun s => proj (punctureLoop s)) :=
      not_isContractibleCurve_circleLoop hρ0 hρ1
    obtain ⟨G, hG, hG0, himg⟩ := exists_family_of_pClass_eq_smul o' hc isPLoop_punctureLoop
      hess hess' (r := r) h
    obtain ⟨σ, hσ⟩ := exists_equiv_of_homotopic_id (isPMulti_single hc)
      (isPMulti_single isPLoop_punctureLoop) (w := fun _ => w) (w' := fun _ => 0)
      (fun i => by rwa [Matrix.cons_val_fin_one])
      (fun i => by rw [Matrix.cons_val_fin_one]; exact isPLoop_punctureLoop)
      (G 1).toHomeomorph (homotopic_id_of_smooth_family hG hG0) himg
    have h2 := (hσ 0 w).2 (by simp)
    obtain ⟨h3, h4⟩ := mul_self_add_mul_self_eq_zero.1 h2
    exact hw (Prod.ext h3 h4)
  · refine ⟨hcop, ?_⟩
    have hw' : ¬ Surface.IsContractibleCurve (range fun s => proj (slopeLoop w s)) :=
      not_isContractibleCurve_of_period_ne_zero (isPLoop_slopeLoop hcop) hw
    exact exists_family_of_pClass_eq_smul o' hc (isPLoop_slopeLoop hcop) hess hw' (r := r) h

/-- The lift of a simple closed curve of the punctured torus advances by a primitive vector or
not at all. -/
theorem IsPLoop.isCoprime_of_ne_zero {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hw : w ≠ 0) : IsCoprime w.1 w.2 :=
  (hc.exists_family_slopeLoop hw).1

/-! ### Curves which do not advance -/

/-- **Simple closed curves of the punctured torus which do not advance.**  If the lift of a
simple closed curve of the once-punctured torus closes up in the plane and the curve is not
contractible, a smooth family of diffeomorphisms of the punctured torus which starts at the
identity carries the curve onto the loop round the puncture. -/
theorem IsPLoop.exists_family_punctureLoop {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    (hess : ¬ Surface.IsContractibleCurve (range fun s => proj (c s))) :
    ∃ G : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
        Surface.puncturedTorus,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        (fun q : ℝ × Surface.puncturedTorus => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ G 1 '' pSet ![c] = pSet ![punctureLoop] := by
  let o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus :=
    Surface.torusOrientation.restrictOpens Surface.puncturedTorus
  obtain ⟨r, h | h | ⟨hcop, -⟩⟩ := isStdLoop_pClass o' ℤ 1 hc
  · exact absurd h (hc.pClass_ne_smul_one o' hess r)
  · have hρ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hρ1 : 1 / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have hess' : ¬ Surface.IsContractibleCurve (range fun s => proj (punctureLoop s)) :=
      not_isContractibleCurve_circleLoop hρ0 hρ1
    exact exists_family_of_pClass_eq_smul o' hc isPLoop_punctureLoop hess hess' (r := r) h
  · exact absurd hcop not_isCoprime_zero_zero

/-! ### The classes -/

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a simple closed curve which advances** by `w ≠ 0` is the class of the straight
line of slope `w`, over every ring and at every parameter. -/
theorem IsPLoop.pClass_eq_slopeClass {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hw : w ≠ 0) : pClass o' R A ![c] = slopeClass o' R A w := by
  obtain ⟨-, G, hG, hG0, himg⟩ := hc.exists_family_slopeLoop hw
  obtain ⟨K, -, hK⟩ := hc.exists_link
  have h := curveClass_image_of_smooth_family o' R A hG hG0 K
  rw [hK, himg] at h
  exact h.symm

/-- **The class of a simple closed curve which is not contractible and does not advance** is the
class of the loop round the puncture, over every ring and at every parameter. -/
theorem IsPLoop.pClass_eq_punctureClass {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    (hess : ¬ Surface.IsContractibleCurve (range fun s => proj (c s))) :
    pClass o' R A ![c] = punctureClass o' R A := by
  obtain ⟨G, hG, hG0, himg⟩ := hc.exists_family_punctureLoop hess
  obtain ⟨K, -, hK⟩ := hc.exists_link
  have h := curveClass_image_of_smooth_family o' R A hG hG0 K
  rw [hK, himg] at h
  exact h.symm

end Skein.Punctured
