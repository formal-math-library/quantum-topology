import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.StatementNotions.PLProducts.Intervals
import Mathlib.Topology.Homotopy.Basic

/-!
# Collaring homeomorphisms and homotopies

A collaring homeomorphism `M ∪ (Y × I) → M` has an inverse up to homotopy that shrinks the collar to
`Y`.

## Main results

* `PLBlob.CollaringHomeo.exists_retraction`: the collapse of the collar is homotopic to the
  identity relative to the boundary.
-/

open Set Topology FurtherNotions.PinchedProducts

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- Two continuous maps to the total space of a product with the same projection are homotopic along
the fibres. -/
theorem IsIntervalProduct.exists_homotopy {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y}
    {π : E → Y} (h : IsIntervalProduct P π) {A : Type*} [TopologicalSpace A] (f g : C(A, E))
    (hfg : ∀ a, π (f a) = π (g a)) :
    ∃ H : f.Homotopy g, ∀ a, f a = g a → ∀ t, H (t, a) = f a := by
  obtain ⟨φ, -, -, -, e, he⟩ := h
  have hval {a : A} : (e (f a)).1.1 = (e (g a)).1.1 := by rw [he, he, hfg]
  have hmem (p : unitInterval × A) : ((e (f p.2)).1.1,
      AffineMap.lineMap (e (f p.2)).1.2 (e (g p.2)).1.2 (p.1 : ℝ)) ∈ regionBelow φ := by
    obtain ⟨h1, h2⟩ := (e (f p.2)).2
    obtain ⟨h3, h4⟩ := (e (g p.2)).2
    refine ⟨h1, (convex_Icc _ _).lineMap_mem h2 ?_ p.1.2⟩
    rwa [show (⟨(e (f p.2)).1.1, h1⟩ : Y) = ⟨(e (g p.2)).1.1, h3⟩ from Subtype.ext hval]
  have hf : Continuous fun p : unitInterval × A => (e (f p.2)).1 :=
    continuous_subtype_val.comp ((map_continuous e).comp (f.continuous.comp continuous_snd))
  have hg : Continuous fun p : unitInterval × A => (e (g p.2)).1 :=
    continuous_subtype_val.comp ((map_continuous e).comp (g.continuous.comp continuous_snd))
  have hH : Continuous fun p : unitInterval × A => e.symm ⟨_, hmem p⟩ := by
    refine (map_continuous e.symm).comp (Continuous.subtype_mk (hf.fst.prodMk ?_) _)
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
    exact ((continuous_subtype_val.comp continuous_fst).mul (hg.snd.sub hf.snd)).add hf.snd
  have key (p : unitInterval × A) (z : E) (h1 : (e (f p.2)).1.1 = (e z).1.1)
      (h2 : AffineMap.lineMap (e (f p.2)).1.2 (e (g p.2)).1.2 (p.1 : ℝ) = (e z).1.2) :
      e.symm ⟨_, hmem p⟩ = z := by
    conv_rhs => rw [← e.symm_apply_apply z]
    exact congrArg e.symm (Subtype.ext (Prod.ext_iff.2 ⟨h1, h2⟩))
  exact ⟨⟨⟨fun p => e.symm ⟨_, hmem p⟩, hH⟩,
    fun a => key (0, a) _ rfl (AffineMap.lineMap_apply_zero _ _),
    fun a => key (1, a) _ hval (AffineMap.lineMap_apply_one _ _)⟩,
    fun a ha t => key (t, a) _ rfl (by rw [ha, AffineMap.lineMap_same_apply])⟩

namespace CollaringHomeo

variable {M : Manifold (k + 1)} (C : CollaringHomeo M)

theorem continuous_base : Continuous C.base := by
  have h : IsClosedEmbedding (C.inl ∘ M.incl) :=
    (C.isSum.isPL_left.continuous.comp M.isPL_incl.continuous).isClosedEmbedding
      (C.isSum.injective_left.comp M.incl_injective)
  refine h.continuous_iff.2 ?_
  rw [show (C.inl ∘ M.incl) ∘ C.base = C.sum.incl ∘ C.glue.fst from funext C.inl_base]
  exact C.sum.isPL_incl.continuous.comp C.glue.isPL_fst.continuous

/-- The collapse of the collar: the inverse of the collaring homeomorphism, followed by the
projection of the collar to `Y`. -/
theorem exists_collapse : ∃ ρ : C(M, M), (∀ m, ρ (C.glue.proj (C.inl m)) = m) ∧
    ∀ e, ρ (C.glue.proj (C.inr e)) = M.incl (C.base (C.proj e)) := by
  obtain ⟨ρ, hl, hr⟩ := C.isSum.exists_continuousMap (.id M) ⟨M.incl ∘ C.base ∘ C.proj,
    M.isPL_incl.continuous.comp (C.continuous_base.comp C.isProduct_proj.continuous)⟩
  obtain ⟨ρ', h⟩ := C.glue.exists_continuousMap ρ fun p => by
    obtain ⟨e, he, hp⟩ := C.exists_inr_eq p
    rw [← C.inl_base, hl, ← he, hr]
    exact congrArg (M.incl ∘ C.base) hp.symm
  exact ⟨ρ', fun m => (h _).trans (hl m), fun e => (h _).trans (hr e)⟩

theorem proj_cases (m : M) : (∃ m', C.glue.proj (C.inl m') = m) ∨
    ∃ e, C.glue.proj (C.inr e) = m := by
  obtain ⟨z, rfl⟩ := C.glue.proj_surjective m
  exact ((codisjoint_iff.1 C.isSum.isCompl_range.codisjoint).ge (mem_univ z)).imp
    (fun ⟨a, ha⟩ => ⟨a, congrArg _ ha⟩) fun ⟨b, hb⟩ => ⟨b, congrArg _ hb⟩

section Collapse

variable {C} {ρ : C(M, M)} (hl : ∀ m, ρ (C.glue.proj (C.inl m)) = m)
  (hr : ∀ e, ρ (C.glue.proj (C.inr e)) = M.incl (C.base (C.proj e)))

include hl in
/-- The collapse is the identity outside the inner half of the bicollar. -/
theorem collapse_of_notMem {m : M} (hm : m ∉ range C.innerIncl) : ρ m = m := by
  conv_lhs => rw [← C.glue_outside m hm]
  exact hl m

include hl hr in
/-- The collapse preserves the fibres of the inner half of the bicollar. -/
theorem exists_collapse_innerIncl (c : C.inner) :
    ∃ c', ρ (C.innerIncl c) = C.innerIncl c' ∧ C.innerProj c' = C.innerProj c := by
  rcases C.proj_cases (C.innerIncl c) with ⟨m, hm⟩ | ⟨e, he⟩
  · rw [← hm, hl]
    by_cases hmr : m ∈ range C.innerIncl
    · obtain ⟨c₁, rfl⟩ := hmr
      obtain ⟨c₂, h₂, h⟩ := C.glue_inner c₁
      exact ⟨c₁, rfl, h ▸ congrArg C.innerProj (C.innerIncl_injective (h₂.symm.trans hm))⟩
    · exact (hmr ⟨c, (hm.symm.trans (C.glue_outside m hmr))⟩).elim
  · rw [← he, hr]
    obtain ⟨c₂, h₂, h⟩ := C.glue_collar e
    obtain ⟨c₃, h₃, h'⟩ := C.exists_innerIncl_eq (C.proj e)
    exact ⟨c₃, h₃.symm,
      h'.trans (h ▸ congrArg C.innerProj (C.innerIncl_injective (h₂.symm.trans he)))⟩

include hl hr in
/-- The collapse fixes the boundary. -/
theorem collapse_incl (b : M.boundary) : ρ (M.incl b) = M.incl b := by
  by_cases hb : b ∈ range C.base
  · obtain ⟨y, rfl⟩ := hb
    obtain ⟨c, hc, hcy⟩ := C.exists_innerIncl_eq y
    rcases C.proj_cases (M.incl (C.base y)) with ⟨m, hm⟩ | ⟨e, he⟩
    · have hm' : m ∈ range M.incl := by
        refine Manifold.mem_range_incl_iff.2 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
          C.isSum.isOpenEmbedding_left m).1 (Manifold.mem_range_incl_iff.1
            (C.glue.mem_range_incl_of_proj (hm ▸ mem_range_self _))))
      obtain ⟨b', rfl⟩ := hm'
      by_cases hb' : b' ∈ range C.base
      · obtain ⟨y', rfl⟩ := hb'
        obtain ⟨c', hc', hcy'⟩ := C.exists_innerIncl_eq y'
        obtain ⟨c'', hc'', hcy''⟩ := C.glue_inner c'
        rw [hc', hm, ← hc] at hc''
        rw [← C.innerIncl_injective hc'', hcy, hcy'] at hcy''
        subst hcy''
        conv_lhs => rw [← hm]
        exact hl _
      · rw [C.glue_boundary b' hb'] at hm
        rw [← hm]
        conv_lhs => rw [← C.glue_boundary b' hb']
        exact hl _
    · obtain ⟨c', hc', hcy'⟩ := C.glue_collar e
      rw [he, ← hc] at hc'
      conv_lhs => rw [← he, hr, ← hcy', ← C.innerIncl_injective hc', hcy]
  · conv_lhs => rw [← C.glue_boundary b hb]
    exact hl _

end Collapse

/-- **The collapse of the collar is homotopic to the identity** relative to the boundary. -/
theorem exists_retraction : ∃ ρ : C(M, M), (∀ m, ρ (C.glue.proj (C.inl m)) = m) ∧
    (∀ e, ρ (C.glue.proj (C.inr e)) = M.incl (C.base (C.proj e))) ∧
      ρ.HomotopicRel (.id M) (range M.incl) := by
  obtain ⟨ρ, hl, hr⟩ := C.exists_collapse
  refine ⟨ρ, hl, hr, ?_⟩
  have hI : IsClosedEmbedding C.innerIncl :=
    C.isPL_innerIncl.continuous.isClosedEmbedding C.innerIncl_injective
  choose r hrρ hrπ using exists_collapse_innerIncl hl hr
  have hrc : Continuous r := by
    refine hI.continuous_iff.2 ?_
    rw [show C.innerIncl ∘ r = ρ ∘ C.innerIncl from funext fun c => (hrρ c).symm]
    exact ρ.continuous.comp hI.continuous
  obtain ⟨H, hH⟩ := C.isIntervalProduct_innerProj.exists_homotopy ⟨r, hrc⟩ (.id C.inner) hrπ
  let B : Set M := closure (range C.innerIncl)ᶜ
  have hB {m : M} (hm : m ∈ B) : ρ m = m :=
    closure_minimal (fun m hm => collapse_of_notMem hl hm) (isClosed_eq ρ.continuous continuous_id)
      hm
  have hfix {c : C.inner} (h : ρ (C.innerIncl c) = C.innerIncl c) (t : unitInterval) :
      H (t, c) = c := by
    have hc : r c = c := C.innerIncl_injective ((hrρ c).symm.trans h)
    exact (hH c hc t).trans hc
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let Q : C((unitInterval × C.inner) ⊕ (unitInterval × B), unitInterval × M) :=
    ⟨Sum.elim (Prod.map id C.innerIncl) (Prod.map id Subtype.val),
      (continuous_id.prodMap hI.continuous).sumElim (continuous_id.prodMap continuous_subtype_val)⟩
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous fun p => by
    by_cases hp : p.2 ∈ range C.innerIncl
    · obtain ⟨c, hc⟩ := hp
      exact ⟨.inl (p.1, c), Prod.ext rfl hc⟩
    · exact ⟨.inr (p.1, ⟨p.2, subset_closure hp⟩), rfl⟩
  let G' : C((unitInterval × C.inner) ⊕ (unitInterval × B), M) :=
    ⟨Sum.elim (C.innerIncl ∘ H) fun p => p.2.1, (hI.continuous.comp H.continuous).sumElim
      (continuous_subtype_val.comp continuous_snd)⟩
  have hG' : Function.FactorsThrough G' Q := by
    have key {t t' : unitInterval} {c : C.inner} {b : B}
        (h : Q (.inl (t, c)) = Q (.inr (t', b))) : G' (.inl (t, c)) = G' (.inr (t', b)) := by
      have h2 : C.innerIncl c = b := congrArg Prod.snd h
      show C.innerIncl (H (t, c)) = b
      rw [hfix (by rw [h2, hB b.2]), h2]
    rintro (⟨t, c⟩ | ⟨t, b⟩) (⟨t', c'⟩ | ⟨t', b'⟩) h
    · have h1 : t = t' := congrArg Prod.fst h
      have h2 : C.innerIncl c = C.innerIncl c' := congrArg Prod.snd h
      rw [h1, C.innerIncl_injective h2]
    · exact key h
    · exact (key h.symm).symm
    · exact congrArg Prod.snd h
  have hG (a) : hQ.lift G' hG' (Q a) = G' a := DFunLike.congr_fun (hQ.lift_comp G' hG') a
  have hGI (t : unitInterval) (c : C.inner) :
      hQ.lift G' hG' (t, C.innerIncl c) = C.innerIncl (H (t, c)) := hG (.inl (t, c))
  have hGB (t : unitInterval) {m : M} (hm : m ∉ range C.innerIncl) :
      hQ.lift G' hG' (t, m) = m := hG (.inr (t, ⟨m, subset_closure hm⟩))
  refine ⟨⟨⟨hQ.lift G' hG', fun m => ?_, fun m => ?_⟩, fun t m hm => ?_⟩⟩
  · by_cases hm : m ∈ range C.innerIncl
    · obtain ⟨c, rfl⟩ := hm
      exact (hGI 0 c).trans ((congrArg C.innerIncl (H.apply_zero c)).trans (hrρ c).symm)
    · exact (hGB 0 hm).trans (collapse_of_notMem hl hm).symm
  · by_cases hm : m ∈ range C.innerIncl
    · obtain ⟨c, rfl⟩ := hm
      exact (hGI 1 c).trans (congrArg C.innerIncl (H.apply_one c))
    · exact hGB 1 hm
  · obtain ⟨b, rfl⟩ := hm
    have hb := collapse_incl hl hr b
    refine Eq.trans ?_ hb.symm
    by_cases hm : M.incl b ∈ range C.innerIncl
    · obtain ⟨c, hc⟩ := hm
      rw [← hc] at hb ⊢
      exact (hGI t c).trans (congrArg C.innerIncl (hfix hb t))
    · exact hGB t hm

end CollaringHomeo

end PLBlob

end
