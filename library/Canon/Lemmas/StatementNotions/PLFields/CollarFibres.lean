import Canon.Lemmas.StatementNotions.PLCollar.Products
import Canon.Lemmas.StatementNotions.PLFields.CollarHomotopy

/-!
# The fibres of a bicollar

A collaring homeomorphism carries every fibre of the bicollar onto its inner half, and keeps the
order of its points.  So it never exchanges two points.

## Main results

* `FurtherNotions.CollarFibres.exists_chart`: the ends of the fibres of a product are boundary points.
* `FurtherNotions.CollarFibres.image_fibre`: the image of a fibre of the bicollar.
* `FurtherNotions.CollarFibres.apply_eq_of_apply_apply_eq`: no two points are exchanged.
-/

open Set Filter Topology PLTopology PLBlob FurtherNotions.PinchedProducts
open scoped Manifold

noncomputable section

namespace FurtherNotions.CollarFibres

variable {k : ℕ}

/-- The lower end of a fibre that is not a point is a boundary point. -/
theorem mem_rim_of_snd_eq_zero {Y : Manifold k} {E : Manifold (k + 1)} {φ : Y → ℝ}
    (hφ : Continuous φ) (e : PLHomeo E.carrier (regionBelow φ)) {x : E} {y : Y}
    (hy : (e x).1.1 = y) (h0 : (e x).1.2 = 0) (hpos : 0 < φ y) : x ∈ E.rim := by
  obtain ⟨s, hs0, hs⟩ := exists_between hpos
  have hxy : (e x).1 = (y.1, 0) := Prod.ext hy h0
  have h1 : SameGerm E.carrier x.1 (regionBelow φ) (y.1, 0) :=
    sameGerm_iff.2 ⟨_, subset_rfl, _, subset_rfl, self_mem_nhdsWithin, self_mem_nhdsWithin, e, x.2,
      hxy⟩
  have h2 : SameGerm (regionBelow φ) (y.1, 0) (Y.carrier ×ˢ Icc 0 s) (y.1, 0) := by
    refine sameGerm_of_eventually ⟨y.2, le_rfl, hpos.le⟩ ?_
    obtain ⟨O, hO, hOs⟩ := (mem_nhds_subtype _ _ _).1 (hφ.continuousAt.eventually (lt_mem_nhds hs))
    filter_upwards [prod_mem_nhds hO (gt_mem_nhds hs0)] with z hz
    exact ⟨fun h => ⟨h.1, h.2.1, hz.2.le.trans (hOs (a := ⟨z.1, h.1⟩) hz.1).le⟩,
      fun ⟨h, h'⟩ => ⟨h, h'.1, hz.2.le⟩⟩
  have h3 := (h1.trans h2).trans (sameGerm_prod_prodSet ⟨le_rfl, hs0.le⟩ y.2)
  refine ⟨⟨x.1, (mem_boundarySet_iff_of_sameGerm h3).2 ?_⟩, rfl⟩
  exact (mem_boundarySet_prodSet_iff (p := Fin.cons 0 y.1) hs0 ⟨⟨le_rfl, hs0.le⟩, y.2⟩
    (Y.isLocallyCube _ y.2)).2 (.inl rfl)

/-- The fibres of a region can be turned around. -/
theorem exists_turn {Y : Manifold k} {φ : Y → ℝ} (hφ : PL.IsPLMap 𝓘(ℝ, ℝ) φ) :
    ∃ r : PLHomeo (regionBelow φ) (regionBelow φ), ∀ p, (r p).1.1 = p.1.1 ∧
      (r p).1.2 = φ ⟨p.1.1, p.2.1⟩ - p.1.2 := by
  obtain ⟨f, hf⟩ := exists_extension fun y : Y => (⟨φ y, trivial⟩ : (univ : Set ℝ))
  have hfY := isPLOn_of_isCompact Y.isCompact ((isPL_iff_isPLOn hf).1 hφ)
  let s (p : regionBelow φ) : regionBelow φ := ⟨(p.1.1, φ ⟨p.1.1, p.2.1⟩ - p.1.2), p.2.1,
    sub_nonneg.2 p.2.2.2, sub_le_self _ p.2.2.1⟩
  have h1 : IsPLOn (fun p : (Fin Y.ambientDim → ℝ) × ℝ => p.1) (regionBelow φ) :=
    isPLOn_of_isLinearMap ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  have h2 : IsPLOn (fun p : (Fin Y.ambientDim → ℝ) × ℝ => p.2) (regionBelow φ) :=
    isPLOn_of_isLinearMap ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  have hs : IsPL s :=
    (isPL_iff_isPLOn (f' := fun p => (p.1, f p.1 - p.2)) fun p => Prod.ext rfl
      (congrArg (· - p.1.2) (hf ⟨p.1.1, p.2.1⟩))).2 fun _ _ => ⟨regionBelow φ, self_mem_nhdsWithin,
        h1.prodMk ((hfY.comp h1 fun p hp => hp.1).sub h2)⟩
  have hss (p) : s (s p) = p := Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))
  exact ⟨{ toFun := s, invFun := s, left_inv := hss, right_inv := hss,
           continuous_toFun := hs.continuous, continuous_invFun := hs.continuous,
           isPL_toFun := hs, isPL_invFun := hs }, fun p => ⟨rfl, rfl⟩⟩

/-- **The ends of the fibres of a product are boundary points**, where it is not pinched. -/
theorem exists_chart {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y} {π : E → Y}
    (h : IsIntervalProduct P π) : ∃ φ : Y → ℝ, (∀ y ∈ P, φ y = 0) ∧ (∀ y ∉ P, 0 < φ y) ∧
      ∃ e : PLHomeo E.carrier (regionBelow φ), (∀ x, (e x).1.1 = π x) ∧
        ∀ x, π x ∉ P → (e x).1.2 = 0 ∨ (e x).1.2 = φ (π x) → x ∈ E.rim := by
  obtain ⟨φ, hφ, hP, hP', e, he⟩ := h
  have hc : Continuous φ := continuous_subtype_val.comp (IsPL.continuous (Q := (univ : Set ℝ))
    (f := fun y => ⟨φ y, trivial⟩) hφ)
  refine ⟨φ, hP, hP', e, he, fun x hx => ?_⟩
  rintro (h0 | h1)
  · exact mem_rim_of_snd_eq_zero hc e (he x) h0 (hP' _ hx)
  · obtain ⟨r, hr⟩ := exists_turn hφ
    have hy : φ ⟨(e x).1.1, (e x).2.1⟩ = (e x).1.2 :=
      (congrArg φ (Subtype.ext (he x))).trans h1.symm
    exact mem_rim_of_snd_eq_zero hc (e.trans r) ((hr _).1.trans (he x))
      ((hr _).2.trans (sub_eq_zero.2 hy)) (hP' _ hx)

variable {M : Manifold (k + 1)} (C : CollaringHomeo M)

/-- **The image of a fibre of the bicollar**: its inner half and its outer half together are carried
onto the inner half. -/
theorem image_fibre (y : C.glue.seam) :
    (fun c => C.glue.proj (C.inl (C.innerIncl c))) '' {c | C.innerProj c = y} ∪
      (fun e => C.glue.proj (C.inr e)) '' {e | C.proj e = y} =
        C.innerIncl '' {c | C.innerProj c = y} := by
  refine subset_antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨c, rfl, rfl⟩
    obtain ⟨c', h, h'⟩ := C.glue_inner c
    exact ⟨c', h', h.symm⟩
  · rintro _ ⟨e, rfl, rfl⟩
    obtain ⟨c', h, h'⟩ := C.glue_collar e
    exact ⟨c', h', h.symm⟩
  · rintro _ ⟨c, rfl, rfl⟩
    rcases C.proj_cases (C.innerIncl c) with ⟨m, hm⟩ | ⟨e, he⟩
    · by_cases hmr : m ∈ range C.innerIncl
      · obtain ⟨c₁, rfl⟩ := hmr
        obtain ⟨c₂, h₂, h⟩ := C.glue_inner c₁
        exact .inl ⟨c₁, h.symm.trans
          (congrArg C.innerProj (C.innerIncl_injective (h₂.symm.trans hm))), hm⟩
      · exact (hmr ⟨c, hm.symm.trans (C.glue_outside m hmr)⟩).elim
    · obtain ⟨c₂, h₂, h⟩ := C.glue_collar e
      exact .inr ⟨e, h.symm.trans
        (congrArg C.innerProj (C.innerIncl_injective (h₂.symm.trans he))), he⟩

/-- The end of a fibre that does not lie in `Y` stays where it is. -/
theorem proj_inl_of_mem_rim {x : C.inner} (hx : x ∈ C.inner.rim)
    (hb : C.innerIncl x ≠ M.incl (C.base (C.innerProj x))) :
    C.glue.proj (C.inl (C.innerIncl x)) = C.innerIncl x := by
  by_cases h : range C.innerIncl ∈ 𝓝 (C.innerIncl x)
  · obtain ⟨b, hbx⟩ :=
      (Manifold.mem_rim_iff C.isPL_innerIncl.continuous C.innerIncl_injective h).2 hx
    rw [← hbx]
    refine C.glue_boundary b ?_
    rintro ⟨y, rfl⟩
    obtain ⟨c, hc, rfl⟩ := C.exists_innerIncl_eq y
    exact hb (C.innerIncl_injective (hc.trans hbx) ▸ hbx.symm)
  · have hc : Continuous fun m => C.glue.proj (C.inl m) :=
      C.glue.isPL_proj.continuous.comp C.isSum.isPL_left.continuous
    refine closure_minimal (s := (range C.innerIncl)ᶜ) (fun m hm => C.glue_outside m hm)
      (isClosed_eq hc continuous_id) ?_
    rw [closure_compl]
    exact fun h' => h (mem_interior_iff_mem_nhds.1 h')

/-- **No two points are exchanged**: a collaring homeomorphism keeps the order of the points of
every fibre. -/
theorem apply_eq_of_apply_apply_eq {m : M}
    (hm : C.glue.proj (C.inl (C.glue.proj (C.inl m))) = m) : C.glue.proj (C.inl m) = m := by
  by_cases hmr : m ∈ range C.innerIncl
  swap
  · exact C.glue_outside m hmr
  obtain ⟨c, rfl⟩ := hmr
  choose r hr hrπ using C.glue_inner
  have hI : IsClosedEmbedding C.innerIncl :=
    C.isPL_innerIncl.continuous.isClosedEmbedding C.innerIncl_injective
  have hψ : Continuous fun m => C.glue.proj (C.inl m) :=
    C.glue.isPL_proj.continuous.comp C.isSum.isPL_left.continuous
  have hrc : Continuous r := by
    refine hI.continuous_iff.2 ?_
    rw [show C.innerIncl ∘ r = fun c => C.glue.proj (C.inl (C.innerIncl c)) from
      funext fun c => (hr c).symm]
    exact hψ.comp hI.continuous
  obtain ⟨ρ, hρ, -⟩ := C.exists_collapse
  have hri : Function.Injective r := fun c c' h => C.innerIncl_injective <|
    Function.LeftInverse.injective hρ ((hr c).trans ((congrArg C.innerIncl h).trans (hr c').symm))
  refine (hr c).trans (congrArg C.innerIncl ?_)
  have hrr : r (r c) = c := C.innerIncl_injective ((hr _).symm.trans (hr c ▸ hm))
  obtain ⟨φ, hP, hP', e, he, hend⟩ := exists_chart C.isIntervalProduct_innerProj
  have hmem (x : C.inner) : (e x).1.2 ∈ Icc 0 (φ (C.innerProj x)) := by
    obtain ⟨h, h'⟩ := (e x).2
    rwa [show (⟨_, h⟩ : C.glue.seam) = C.innerProj x from Subtype.ext (he x)] at h'
  have hext {x x' : C.inner} (h : C.innerProj x = C.innerProj x') (h' : (e x).1.2 = (e x').1.2) :
      x = x' :=
    EquivLike.injective e (Subtype.ext
      (Prod.ext ((he x).trans ((congrArg _ h).trans (he x').symm)) h'))
  obtain ⟨y, hy⟩ : ∃ y, C.innerProj c = y := ⟨_, rfl⟩
  by_cases hyP : y ∈ C.glue.seam.rim
  · refine hext (hrπ c) ?_
    have h1 := hmem (r c)
    have h2 := hmem c
    rw [hrπ] at h1
    rw [hy, hP y hyP, Icc_self] at h1 h2
    exact h1.trans h2.symm
  have ha := hP' y hyP
  let pt (t : ℝ) : C.inner := e.symm ⟨(y.1, projIcc 0 (φ y) ha.le t), y.2, (projIcc 0 _ ha.le t).2⟩
  have hept (t : ℝ) : (e (pt t)).1 = (y.1, (projIcc 0 (φ y) ha.le t : ℝ)) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hπ (t : ℝ) : C.innerProj (pt t) = y :=
    Subtype.ext ((he _).symm.trans (congrArg Prod.fst (hept t)))
  have hlev {t : ℝ} (ht : t ∈ Icc 0 (φ y)) : (e (pt t)).1.2 = t :=
    (congrArg Prod.snd (hept t)).trans (congrArg Subtype.val (projIcc_of_mem ha.le ht))
  let F (t : ℝ) : ℝ := (e (r (pt t))).1.2
  have hFm (t : ℝ) : F t ∈ Icc 0 (φ y) := by
    have h := hmem (r (pt t))
    rwa [hrπ, hπ] at h
  have hF {t : ℝ} {x : C.inner} (hx : C.innerProj x = y) (hxt : (e x).1.2 = t) :
      F t = (e (r x)).1.2 := by
    have ht : t ∈ Icc 0 (φ y) := hxt ▸ hx ▸ hmem x
    show (e (r (pt t))).1.2 = (e (r x)).1.2
    rw [hext ((hπ t).trans hx.symm) ((hlev ht).trans hxt.symm)]
  have h1 : F (e c).1.2 = (e (r c)).1.2 := hF hy rfl
  have h2 : F (F (e c).1.2) = (e c).1.2 :=
    (hF ((hrπ c).trans hy) h1.symm).trans (congrArg (fun x => (e x).1.2) hrr)
  have hc : (e c).1.2 ∈ Icc 0 (φ y) := hy ▸ hmem c
  have hptc : Continuous pt := (map_continuous e.symm).comp
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _)
  have hFc : Continuous F := continuous_snd.comp
    (continuous_subtype_val.comp ((map_continuous e).comp (hrc.comp hptc)))
  have hFi : InjOn F (Icc 0 (φ y)) := fun t ht s hs h => by
    rw [← hlev ht, hri (hext ((hrπ _).trans ((hπ t).trans ((hrπ _).trans (hπ s)).symm)) h), hlev hs]
  obtain ⟨t, ht, hFt⟩ : ∃ t, (t = 0 ∨ t = φ y) ∧ F t = t := by
    by_contra! h
    have hb (t : ℝ) (ht : t = 0 ∨ t = φ y) : C.innerIncl (pt t) = M.incl (C.base y) := by
      by_contra hb
      have htI : t ∈ Icc 0 (φ y) := by
        rcases ht with rfl | rfl
        exacts [left_mem_Icc.2 ha.le, right_mem_Icc.2 ha.le]
      have h3 := proj_inl_of_mem_rim C (hend (pt t) (by rwa [hπ]) (by rwa [hlev htI, hπ]))
        (by rwa [hπ])
      exact h t ht ((congrArg (fun x => (e x).1.2) (C.innerIncl_injective
        ((hr _).symm.trans h3))).trans (hlev htI))
    have h4 := congrArg (fun x => (e x).1.2)
      (C.innerIncl_injective ((hb 0 (.inl rfl)).trans (hb (φ y) (.inr rfl)).symm))
    exact ha.ne ((hlev (left_mem_Icc.2 ha.le)).symm.trans (h4.trans (hlev (right_mem_Icc.2 ha.le))))
  rcases hFc.continuousOn.strictMonoOn_of_injOn_Icc' ha.le hFi with h | h
  · refine hext (hrπ c) (h1.symm.trans ?_)
    rcases lt_trichotomy (F (e c).1.2) (e c).1.2 with h' | h' | h'
    · exact absurd (h2.symm.trans_lt (h (hFm _) hc h')) h'.asymm
    · exact h'
    · exact absurd ((h hc (hFm _) h').trans_eq h2) h'.asymm
  · have h' := h (left_mem_Icc.2 ha.le) (right_mem_Icc.2 ha.le) ha
    rcases ht with rfl | rfl
    · exact absurd (hFm (φ y)).1 (hFt ▸ h').not_ge
    · exact absurd (hFm 0).2 (hFt ▸ h').not_ge

end FurtherNotions.CollarFibres

end
