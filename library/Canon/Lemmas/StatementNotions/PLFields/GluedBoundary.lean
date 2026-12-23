import Canon.Lemmas.StatementNotions.PLFields.GluedSubsets

/-!
# The boundary of a manifold glued to itself

Let `W` be the manifold `X`, glued to itself along two disjoint copies of a manifold `Y` in its
boundary, and let `R` be the rest of the boundary of `X`.  Interior points of `Y` become interior
points of `W`, and the boundary of `W` is obtained from `R` by gluing two copies of the boundary
of `Y`.

## Main results

* `PLBlob.Gluing.proj_fst_notMem_rim`: interior points of the seam become interior points.
* `PLBlob.Gluing.exists_gluing_boundary`: the boundary of the glued manifold.
* `PLBlob.Gluing.exists_isCover_rest`: the boundary of `X` consists of `R` and the copies of `Y`.
-/

open Set Function Filter Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

namespace Gluing

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- **Interior points of the seam become interior points** of the glued manifold. -/
theorem proj_fst_notMem_rim {p : g.seam} (hp : p ∉ g.seam.rim) :
    g.proj (X.incl (g.fst p)) ∉ W.rim := by
  have hX (x : X) : x.1 ∈ boundarySet (k + 1) (Subtype.val '' (univ : Set X)) ↔ x ∈ X.rim := by
    rw [image_univ, Subtype.range_coe]
    exact Manifold.mem_range_incl.symm
  have hc (x : X) : IsLocallyCube (k + 1) (Subtype.val '' (univ : Set X)) x.1 := by
    rw [image_univ, Subtype.range_coe]
    exact X.isLocallyCube x x.2
  have h := (g.isLocallyCube_image_proj isClosed_univ (fun _ => Iff.rfl) (mem_univ _) (hc _) (hc _)
    (g.eventually_mem_boundarySet_iff_range hp fun x _ => hX x)
    (g.symm.eventually_mem_boundarySet_iff_range hp fun x _ => hX x)).2
  rw [image_univ_of_surjective g.proj_surjective, image_univ, Subtype.range_coe] at h
  exact fun hw => h (Manifold.mem_range_incl.1 hw)

/-- The boundary of the seam lies in the closure of the rest of the boundary. -/
theorem fst_mem_closure {p : g.seam} (hp : p ∈ g.seam.rim) :
    g.fst p ∈ closure (range g.fst ∪ range g.snd)ᶜ := by
  rw [mem_closure_iff_nhds]
  intro N hN
  have h1 : (range g.snd)ᶜ ∈ 𝓝 (g.fst p) := (isCompact_range g.isPL_snd.continuous).isClosed
    |>.isOpen_compl.mem_nhds fun ⟨q, hq⟩ => disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, hq⟩
  by_contra hne
  refine (Manifold.range_mem_nhds_iff g.isPL_fst g.fst_injective).1 ?_ hp
  filter_upwards [hN, h1] with b hb hb'
  by_contra hbf
  exact hne ⟨b, hb, fun h => h.elim hbf hb'⟩

/-- The boundary outside the copies of the seam becomes a part of the boundary. -/
theorem proj_mem_rim_of_mem_closure {b : X.boundary}
    (hb : b ∈ closure (range g.fst ∪ range g.snd)ᶜ) : g.proj (X.incl b) ∈ W.rim := by
  have hc : IsClosed {b | g.proj (X.incl b) ∈ W.rim} :=
    (isCompact_range W.isPL_incl.continuous).isClosed.preimage
      (g.isPL_proj.comp X.isPL_incl).continuous
  refine closure_minimal (fun b hb => ?_) hc hb
  refine (g.mem_range_incl_iff fun y hy => ?_).2 (mem_range_self b)
  rcases (g.proj_eq_iff _ _).1 hy with h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩
  exacts [h, (hb (.inl ⟨p, (X.incl_injective h).symm⟩)).elim,
    (hb (.inr ⟨p, (X.incl_injective h).symm⟩)).elim]

section Rest

variable {R : Manifold k} {r : R → X.boundary} (h : range r = closure (range g.fst ∪ range g.snd)ᶜ)
include h

/-- The rest of the boundary meets the seam in its boundary. -/
theorem mem_rim_of_eq_fst {q : R} {p : g.seam} (hqp : r q = g.fst p) : p ∈ g.seam.rim := by
  by_contra hp
  have h1 := (Manifold.range_mem_nhds_iff g.isPL_fst g.fst_injective).2 hp
  have h2 := h.subset (mem_range_self q)
  rw [hqp, mem_closure_iff_nhds] at h2
  obtain ⟨b, hb, hb'⟩ := h2 _ h1
  exact hb' (.inl hb)

/-- The boundary of the seam lies in the rest of the boundary. -/
theorem fst_mem_range {p : g.seam} (hp : p ∈ g.seam.rim) : g.fst p ∈ range r :=
  h ▸ g.fst_mem_closure hp

/-- The rest of the boundary becomes the boundary of the glued manifold. -/
theorem proj_rest_mem_rim (q : R) : g.proj (X.incl (r q)) ∈ W.rim :=
  g.proj_mem_rim_of_mem_closure (h ▸ mem_range_self q)

theorem exists_rest_eq {w : W} (hw : w ∈ W.rim) : ∃ q, g.proj (X.incl (r q)) = w := by
  obtain ⟨x, rfl⟩ := g.proj_surjective w
  obtain ⟨b, rfl⟩ := g.mem_range_incl_of_proj hw
  by_cases hb : b ∈ range g.fst ∪ range g.snd
  · rcases hb with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨q, hq⟩ := g.fst_mem_range h (not_not.1 fun hp => g.proj_fst_notMem_rim hp hw)
      exact ⟨q, by rw [hq]⟩
    · rw [← g.proj_fst] at hw ⊢
      obtain ⟨q, hq⟩ := g.fst_mem_range h (not_not.1 fun hp => g.proj_fst_notMem_rim hp hw)
      exact ⟨q, by rw [hq]⟩
  · obtain ⟨q, hq⟩ := h.superset (subset_closure hb)
    exact ⟨q, by rw [hq]⟩

/-- The points of the rest of the boundary that lie in the seam are boundary points. -/
theorem mem_rim_rest (hr : IsPL r) (hr' : Injective r) {q : R} {p : g.seam} (hqp : r q = g.fst p) :
    q ∈ R.rim := by
  by_contra hq
  have h1 := (Manifold.range_mem_nhds_iff hr hr').2 hq
  rw [hqp] at h1
  obtain ⟨p', hp', q', hq'⟩ := g.seam.dense_compl_rim.inter_nhds_nonempty
    (g.isPL_fst.continuous.continuousAt h1)
  exact hp' (g.mem_rim_of_eq_fst h hq')

end Rest

/-- **The boundary of `X` is glued, without corners**, from the rest `R` and from the disjoint union
`T` of two copies of the seam. -/
theorem exists_isCover_rest {X W : Manifold (k + 2)} (g : Gluing X W) {R T : Manifold (k + 1)}
    {r : R → X.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) {i j : g.seam → T}
    (hij : Manifold.IsSum i j) : ∃ (u : T → X.boundary) (e : T.boundary → R.boundary)
      (e' : T.boundary → T.boundary), u ∘ i = g.fst ∧ u ∘ j = g.snd ∧ IsCover r u e e' := by
  obtain ⟨u, hu, hui, huj⟩ := IsSum.exists_desc hij g.isPL_fst g.isPL_snd
  have h' : range r = closure (range g.symm.fst ∪ range g.symm.snd)ᶜ := by
    rw [h, union_comm]
    rfl
  have hne (p q) : g.fst p ≠ g.snd q := fun hpq => g.incl_fst_ne p q (congrArg X.incl hpq)
  have huinj : Injective u := fun x y hxy => by
    rcases IsSum.exists_left_or_right hij x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right hij y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hui, huj] at hxy
    exacts [congrArg i (g.fst_injective hxy), (hne _ _ hxy).elim, (hne _ _ hxy.symm).elim,
      congrArg j (g.snd_injective hxy)]
  have key {q : R} {t : T} (hqt : r q = u t) : t ∈ T.rim ∧ q ∈ R.rim := by
    rcases IsSum.exists_left_or_right hij t with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hui] at hqt
      exact ⟨hij.mem_rim_left.2 (g.mem_rim_of_eq_fst h hqt), g.mem_rim_rest h hr hr' hqt⟩
    · rw [huj] at hqt
      exact ⟨(IsSum.symm hij).mem_rim_left.2 (g.symm.mem_rim_of_eq_fst h' hqt),
        g.symm.mem_rim_rest h' hr hr' hqt⟩
  have hT (t : T.boundary) : u (T.incl t) ∈ range r := by
    rcases IsSum.exists_left_or_right hij (T.incl t) with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [← hp, hui]
      exact g.fst_mem_range h (hij.mem_rim_left.1 (hp ▸ mem_range_self t))
    · rw [← hp, huj]
      exact g.symm.fst_mem_range h' ((IsSum.symm hij).mem_rim_left.1 (hp ▸ mem_range_self t))
  obtain ⟨c, hc, hcr⟩ := exists_lift hr hr' (hu.comp T.isPL_incl) hT
  have hcov (b : X.boundary) : b ∈ range r ∨ b ∈ range u := by
    by_cases hb : b ∈ range g.fst ∪ range g.snd
    · rcases hb with ⟨p, rfl⟩ | ⟨p, rfl⟩
      exacts [.inr ⟨i p, hui p⟩, .inr ⟨j p, huj p⟩]
    · exact .inl (h.superset (subset_closure hb))
  have hiff (q : R) (t : T) : r q = u t ↔ ∃ p, q = c p ∧ t = T.incl p := by
    refine ⟨fun hqt => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := (key hqt).1
      exact ⟨p, hr' (hqt.trans (hcr p).symm), rfl⟩
    · rintro ⟨p, rfl, rfl⟩
      exact hcr p
  obtain ⟨e, e', -, -, he⟩ := exists_isCover hr hu hr' huinj hcov hc T.isPL_incl
    (fun x y hxy => T.incl_injective (huinj ((hcr x).symm.trans ((congrArg r hxy).trans (hcr y)))))
    T.incl_injective (fun t => (key (hcr t)).2) mem_range_self hiff
  exact ⟨u, e, e', funext hui, funext huj, he⟩

/-- **The boundary of a manifold glued to itself** is obtained from the rest of the boundary by
gluing two copies of the boundary of the seam, without corners. -/
theorem exists_gluing_boundary {X W : Manifold (k + 2)} (g : Gluing X W) {R : Manifold (k + 1)}
    {r : R → X.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) :
    ∃ (g' : Gluing R W.boundary) (e : g'.seam.Homeo g.seam.boundary),
      (∀ q, W.incl (g'.proj q) = g.proj (X.incl (r q))) ∧
        (∀ p, r (R.incl (g'.fst p)) = g.fst (g.seam.incl (e p))) ∧
          ∀ p, r (R.incl (g'.snd p)) = g.snd (g.seam.incl (e p)) := by
  have key (g : Gluing X W) (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) :
      ∃ a : g.seam.boundary → R.boundary, IsPL a ∧
        ∀ p, r (R.incl (a p)) = g.fst (g.seam.incl p) :=
    exists_lift (hr.comp R.isPL_incl) (hr'.comp R.incl_injective)
      (g.isPL_fst.comp g.seam.isPL_incl) fun p => by
        obtain ⟨q, hq⟩ := g.fst_mem_range h (mem_range_self p)
        obtain ⟨b, rfl⟩ := g.mem_rim_rest h hr hr' hq
        exact ⟨b, hq⟩
  have h' : range r = closure (range g.symm.fst ∪ range g.symm.snd)ᶜ := by
    rw [h, union_comm]
    rfl
  obtain ⟨a, ha, hap⟩ := key g h
  obtain ⟨b, hb, hbp⟩ := key g.symm h'
  obtain ⟨s, hs, hsp⟩ := exists_lift W.isPL_incl W.incl_injective
    (g.isPL_proj.comp (X.isPL_incl.comp hr)) (g.proj_rest_mem_rim h)
  have hne (p q) : a p ≠ b q := fun hpq => g.incl_fst_ne (g.seam.incl p) (g.seam.incl q)
    (congrArg X.incl ((hap p).symm.trans ((congrArg (r ∘ R.incl) hpq).trans (hbp q))))
  refine ⟨{ seam := g.seam.boundary, fst := a, snd := b, isPL_fst := ha, isPL_snd := hb,
            fst_injective := fun p q hpq => g.seam.incl_injective (g.fst_injective
              ((hap p).symm.trans ((congrArg (r ∘ R.incl) hpq).trans (hap q)))),
            snd_injective := fun p q hpq => g.seam.incl_injective (g.snd_injective
              ((hbp p).symm.trans ((congrArg (r ∘ R.incl) hpq).trans (hbp q)))),
            disjoint_range := disjoint_left.2 (by rintro _ ⟨p, rfl⟩ ⟨q, hq⟩; exact hne p q hq.symm),
            proj := s, isPL_proj := hs, proj_surjective := fun w => ?_,
            proj_eq_iff := fun x y => ?_ }, .refl _, hsp, hap, hbp⟩
  · obtain ⟨q, hq⟩ := g.exists_rest_eq h (mem_range_self w)
    exact ⟨q, W.incl_injective ((hsp q).trans hq)⟩
  · rw [← W.incl_injective.eq_iff, hsp, hsp]
    refine (g.proj_eq_iff _ _).trans (or_congr (X.incl_injective.comp hr').eq_iff ⟨?_, ?_⟩)
    · rintro ⟨p, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · obtain ⟨p, rfl⟩ := g.mem_rim_of_eq_fst h (X.incl_injective hx)
        exact ⟨p, .inl ⟨hr' ((X.incl_injective hx).trans (hap p).symm),
          hr' ((X.incl_injective hy).trans (hbp p).symm)⟩⟩
      · obtain ⟨p, rfl⟩ := g.mem_rim_of_eq_fst h (X.incl_injective hy)
        exact ⟨p, .inr ⟨hr' ((X.incl_injective hx).trans (hbp p).symm),
          hr' ((X.incl_injective hy).trans (hap p).symm)⟩⟩
    · rintro ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨_, .inl ⟨congrArg X.incl (hap p), congrArg X.incl (hbp p)⟩⟩
      · exact ⟨_, .inr ⟨congrArg X.incl (hbp p), congrArg X.incl (hap p)⟩⟩

end Gluing

end PLBlob
