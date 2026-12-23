import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventlessMotion

/-!
# Motions of two shifts with common slices

Let two surfaces got from one by shifts have common slices at two times and no events between.
If the shifts agree wherever the first brings a point to one of the two times, and the second
keeps what the first brings between them there, then their motions carry each component of the
first slice to one component. Where they also carry a crossing to one crossing, they carry the
two points over it alike, since a motion keeps the order of heights over a point of the plane.

## Main results

* `LinkCobordism.ColumnMotion.spaceMap_lt`: a motion keeps the order of heights;
* `LinkCobordism.ColumnMotion.spaceMap_eq_of_planeMap_eq`;
* `LinkCobordism.ColumnMotion.image_range_eq_of_shift`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.ColumnMotion

variable {L₀ L₁ K K' : Link} {T S S' : LinkCobordism L₀ L₁} {c c₁ c₂ : ℝ × ℝ}
  {r ρ₁ ρ₂ a b ε : ℝ} {w w' : SpaceTime → SpaceTime}
  (N : S.ColumnMotion c r c₁ ρ₁ a b) (N' : S'.ColumnMotion c r c₂ ρ₂ a b)

/-- A motion keeps the order of the heights of two points over one point of the plane. -/
theorem spaceMap_lt {x y : EuclideanSpace ℝ (Fin 3)}
    (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1)) (hlt : x 2 < y 2) :
    N.spaceMap x 2 < N.spaceMap y 2 := by
  set f : ℝ → ℝ := fun σ => (N.flow σ (y, a)).1 2 - (N.flow σ (x, a)).1 2
  have hf : Continuous f := by
    have h : ∀ z : EuclideanSpace ℝ (Fin 3), Continuous fun σ => (N.flow σ (z, a)).1 2 := fun z =>
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (N.contDiff_flow.continuous.comp (continuous_id.prodMk continuous_const)).fst
    exact (h y).sub (h x)
  have hne : ∀ σ, f σ ≠ 0 := fun σ h => by
    have hpl := (N.shadowPoint_flow σ (x, a)).trans
      ((congrArg (fun P => (N.planeFlow σ (P, a)).1) hsh).trans (N.shadowPoint_flow σ (y, a)).symm)
    simp only [shadowPoint, Prod.mk.injEq] at hpl
    have he : N.flow σ (x, a) = N.flow σ (y, a) := by
      refine Prod.ext (PiLp.ext fun i => ?_)
        ((N.flow_time σ (x, a)).trans (N.flow_time σ (y, a)).symm)
      fin_cases i
      exacts [hpl.1, hpl.2, (sub_eq_zero.1 h).symm]
    have h' := congrArg (N.flow (-σ)) he
    simp only [← N.flow_add, neg_add_cancel, N.flow_zero, Prod.mk.injEq, and_true] at h'
    exact hlt.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h')
  by_contra hle
  obtain ⟨σ, hσ⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0)
    ⟨b - a, show f (b - a) ≤ 0 by simpa [f, N.flow_eq_spaceMap] using hle⟩
    ⟨0, show 0 ≤ f 0 by simpa [f, N.flow_zero] using hlt.le⟩
  exact hne σ hσ

/-- Two motions of surfaces with common slices that carry a crossing to one crossing carry the two
points over it alike. -/
theorem spaceMap_eq_of_planeMap_eq (hab : a < b) (hgS : ∀ τ ∈ Icc a b, S.IsGenericOver τ univ)
    (hgS' : ∀ τ ∈ Icc a b, S'.IsGenericOver τ univ) (hSa : S.IsSliceAt a K)
    (hSa' : S'.IsSliceAt a K) (hSb : S.IsSliceAt b K') (hSb' : S'.IsSliceAt b K')
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ K.image) (hv : v ∈ K.image)
    (hsh : ((u 0, u 1) : ℝ × ℝ) = (v 0, v 1)) (hlt : u 2 < v 2)
    (hplane : N'.planeMap (u 0, u 1) = N.planeMap (u 0, u 1)) :
    N'.spaceMap u = N.spaceMap u ∧ N'.spaceMap v = N.spaceMap v := by
  set X : Set SpaceTime := {p ∈ S.carrier | p.2 = b ∧ shadowPoint p ∈ univ}
  have hmem : ∀ z ∈ K'.image, ((z, b) : SpaceTime) ∈ X := fun z hz =>
    ⟨hSb.1.symm.subset hz, rfl, mem_univ _⟩
  have h1 := N.spaceMap_lt hsh hlt
  have h2 := N'.spaceMap_lt hsh hlt
  have hNu := hmem _ ((N.spaceMap_mem_image_iff hab hSa hSb (.inr hgS)).2 hu)
  have hNv := hmem _ ((N.spaceMap_mem_image_iff hab hSa hSb (.inr hgS)).2 hv)
  have hN'u := hmem _ ((N'.spaceMap_mem_image_iff hab hSa' hSb' (.inr hgS')).2 hu)
  have hN'v := hmem _ ((N'.spaceMap_mem_image_iff hab hSa' hSb' (.inr hgS')).2 hv)
  have hN : ∀ z, shadowPoint ((N.spaceMap z, b) : SpaceTime) = N.planeMap (z 0, z 1) := fun z =>
    (congrArg shadowPoint (N.flow_eq_spaceMap z).symm).trans (N.shadowPoint_flow _ _)
  have hN' : ∀ z, shadowPoint ((N'.spaceMap z, b) : SpaceTime) = N'.planeMap (z 0, z 1) := fun z =>
    (congrArg shadowPoint (N'.flow_eq_spaceMap z).symm).trans (N'.shadowPoint_flow _ _)
  have huv : shadowPoint ((N.spaceMap u, b) : SpaceTime) = shadowPoint (N.spaceMap v, b) := by
    rw [hN, hN, hsh]
  have h3 := (hgS b (right_mem_Icc.2 hab.le)).2.2 _ hNu _ hNv _ hN'u huv
    (by rw [hN, hN', hplane])
  have h4 := (hgS b (right_mem_Icc.2 hab.le)).2.2 _ hNu _ hNv _ hN'v huv
    (by rw [hN, hN', ← hsh, hplane])
  simp only [Prod.mk.injEq, and_true] at h3 h4
  generalize N.spaceMap u = p, N.spaceMap v = q, N'.spaceMap u = p', N'.spaceMap v = q' at *
  have hpq : p ≠ q := fun e => h1.ne (by rw [e])
  rcases h3.resolve_left hpq with rfl | rfl <;> rcases h4.resolve_left hpq with rfl | rfl
  exacts [absurd h2 (lt_irrefl _), ⟨rfl, rfl⟩, absurd (h1.trans h2) (lt_irrefl _),
    absurd h2 (lt_irrefl _)]

/-- If two shifts agree wherever the first brings a point to one of two times, and the second
keeps between them what the first brings there, then the motions of the two surfaces carry each
component of the common first slice to one component. -/
theorem image_range_eq_of_shift (hab : a < b) (hw : IsSmallShift ε w) (hw' : IsSmallShift ε w')
    (hε : ε ≤ 1 / 2) (hS : S.carrier = (fun q => q + w q) '' T.carrier)
    (hS' : S'.carrier = (fun q => q + w' q) '' T.carrier)
    (hgS : ∀ τ ∈ Icc a b, S.IsGenericOver τ univ)
    (hgS' : ∀ τ ∈ Icc a b, S'.IsGenericOver τ univ) (hSa : S.IsSliceAt a K)
    (hSa' : S'.IsSliceAt a K) (hSb : S.IsSliceAt b K') (hSb' : S'.IsSliceAt b K')
    (hends : ∀ q ∈ T.carrier, (q + w q).2 = a ∨ (q + w q).2 = b → w' q = w q)
    (hslab : ∀ q ∈ T.carrier, (q + w q).2 ∈ Icc a b → (q + w' q).2 ∈ Icc a b)
    (i : Fin K.numComponents) :
    N'.spaceMap '' range (K.curve i) = N.spaceMap '' range (K.curve i) := by
  obtain ⟨f, hf, -, hfs⟩ := hw.exists_equiv hε
  have himg : ∀ x, N.spaceMap x ∈ K'.image ↔ x ∈ K.image := fun x =>
    N.spaceMap_mem_image_iff hab hSa hSb (.inr hgS)
  have himg' : ∀ x, N'.spaceMap x ∈ K'.image ↔ x ∈ K.image := fun x =>
    N'.spaceMap_mem_image_iff hab hSa' hSb' (.inr hgS')
  have hsub : N.spaceMap '' range (K.curve i) ⊆ N'.spaceMap '' range (K.curve i) := by
    rintro _ ⟨x, hx, rfl⟩
    set y : ℝ → SpaceTime := fun σ => N.flow (σ - a) (x, a)
    set q : ℝ → SpaceTime := fun σ => f.symm (y σ) + w' (f.symm (y σ))
    have hy : Continuous y := N.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hq : Continuous q := (hfs.continuous.comp hy).add
      (hw'.contDiff.continuous.comp (hfs.continuous.comp hy))
    have hback : ∀ σ, f.symm (y σ) + w (f.symm (y σ)) = y σ := fun σ =>
      (congrFun hf (f.symm (y σ))).symm.trans (f.apply_symm_apply _)
    have hmem : ∀ σ ∈ Icc a b, f.symm (y σ) ∈ T.carrier ∧ (y σ).2 = σ ∧ q σ ∈ S'.carrier ∧
        (q σ).2 ∈ Icc a b := fun σ hσ => by
      obtain ⟨h, t, -⟩ := N.orbit_mem (p := (x, a)) (hSa.1.symm.subset (mem_iUnion.2 ⟨i, hx⟩))
        (left_mem_Icc.2 hab.le) (.inr hgS) hσ
      obtain ⟨p, hp, e⟩ := hS.subset h
      obtain rfl : f.symm (y σ) = p := f.symm_apply_eq.2 (e.symm.trans (congrFun hf p).symm)
      exact ⟨hp, t, hS'.symm.subset ⟨_, hp, rfl⟩, hslab _ hp (by rw [hback, t]; exact hσ)⟩
    set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ => (N'.flow (a - (q σ).2) (q σ)).1
    have hg : ContinuousOn g (Icc a b) := (continuous_fst.comp (N'.contDiff_flow.continuous.comp
      ((continuous_const.sub hq.snd).prodMk hq))).continuousOn
    have hgmem : ∀ σ ∈ Icc a b, g σ ∈ K.image := fun σ hσ =>
      N'.flow_back_mem_image hSa' hab.le (x := (q σ).1) (σ := (q σ).2) (hmem σ hσ).2.2.2
        (hmem σ hσ).2.2.1 (.inr hgS')
    have hend : ∀ σ ∈ Icc a b, σ = a ∨ σ = b → q σ = y σ := fun σ hσ h => by
      obtain ⟨hp, t, -⟩ := hmem σ hσ
      simp only [q]
      rw [hends _ hp (by rw [hback, t]; exact h), hback]
    have ha := hend a (left_mem_Icc.2 hab.le) (.inl rfl)
    have hb := hend b (right_mem_Icc.2 hab.le) (.inr rfl)
    have h := K.mem_range_of_path hab.le hg hgmem (i := i)
      (by simpa [g, ha, y, N.flow_zero, N'.flow_zero] using hx)
    refine ⟨_, h, N'.spaceMap.eq_symm_apply.1 ?_⟩
    simp only [g, hb, y, N.flow_eq_spaceMap]
    exact (N'.spaceMap_symm_apply _).symm
  obtain ⟨j, hj⟩ := Link.exists_image_range_eq (i := i) N.spaceMap isOpen_univ
    (fun x _ => himg x) (subset_univ _)
  obtain ⟨j', hj'⟩ := Link.exists_image_range_eq (i := i) N'.spaceMap isOpen_univ
    (fun x _ => himg' x) (subset_univ _)
  rw [hj, hj'] at hsub ⊢
  obtain ⟨t, ht⟩ := hsub ⟨0, rfl⟩
  rw [(K'.eq_imp j j' 0 t ht.symm).1]

end Canon.LinkCobordism.ColumnMotion

end
