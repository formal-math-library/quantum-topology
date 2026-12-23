/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Defs
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Transverse
import Canon.Lemmas.Surface.NormalCurvePieces

/-!
# A curve system drawn by strands in the fans

Let a curve system of the closure of a glued space be the union of the image of a closed subset
`D` of the surface and of strands drawn without crossings in the fans, crossing the edges
transversally at its times in the fans.  Then it has no returning piece in the fans, each of its
curves meets the surface, and its part in the surface is the image of `D`.

## Main statements

* `Surface.ClosurePattern.IsFanDrawing.hasNoReturnOutside`: no piece in a fan returns.
* `Surface.ClosurePattern.IsFanDrawing.exists_mem_range_incl`: every curve meets the surface.
* `Surface.ClosurePattern.IsFanDrawing.inter_oldFaces_eq`: the part in the surface.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- A continuous function on a closed interval with equal values at the two ends is not injective
before the right end. -/
theorem false_of_injOn_Ico_of_eq_ends {θ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn θ (Icc a b)) (he : θ a = θ b) (hi : InjOn θ (Ico a b)) : False := by
  set m := (a + b) / 2 with hm
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have hne : θ m ≠ θ a := fun h => ham.ne' (hi ⟨ham.le, hmb⟩ ⟨le_rfl, hab⟩ h)
  set v := (θ a + θ m) / 2 with hv
  have hva : v ≠ θ a := fun h => hne (by linarith)
  have hvm : v ≠ θ m := fun h => hne (by linarith)
  have hvI : v ∈ uIcc (θ a) (θ m) := by
    rw [mem_uIcc]
    rcases le_total (θ a) (θ m) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have h₁ : uIcc a m ⊆ Icc a b := by
    rw [uIcc_of_le ham.le]
    exact Icc_subset_Icc_right hmb.le
  have h₂ : uIcc b m ⊆ Icc a b := by
    rw [uIcc_of_ge hmb.le]
    exact Icc_subset_Icc_left ham.le
  obtain ⟨p, hp, hpv⟩ := intermediate_value_uIcc (hc.mono h₁) hvI
  obtain ⟨q, hq, hqv⟩ := intermediate_value_uIcc (hc.mono h₂) (he ▸ hvI)
  rw [uIcc_of_le ham.le] at hp
  rw [uIcc_of_ge hmb.le] at hq
  have hpm : p < m := hp.2.lt_of_ne fun h => hvm (by rw [← hpv, h])
  have hqb : q < b := hq.2.lt_of_ne fun h => hva (by rw [← hqv, h, he])
  exact absurd (hi ⟨hp.1, hp.2.trans_lt hmb⟩ ⟨ham.le.trans hq.1, hqb⟩ (hpv.trans hqv.symm))
    (hpm.trans_le hq.1).ne

/-- A connected set covered by finitely many disjoint closed sets lies in each one that it
meets. -/
theorem subset_of_isPreconnected_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i))
    (hdisj : ∀ i j x, x ∈ C i → x ∈ C j → i = j) {s : Set X} (hs : IsPreconnected s)
    (hcov : s ⊆ ⋃ i, C i) {i : ι} (hi : (s ∩ C i).Nonempty) : s ⊆ C i := by
  intro y hy
  by_contra hyi
  set R := ⋃ j : {j // j ≠ i}, C j.1
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun j => hC j.1
  have hcov' : s ⊆ C i ∪ R := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    rcases eq_or_ne j i with rfl | hne
    · exact Or.inl hj
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)
  obtain ⟨x, -, hxi, hxR⟩ := isPreconnected_closed_iff.1 hs (C i) R (hC i) hRc hcov' hi
    ⟨y, hy, (hcov' hy).resolve_left hyi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hxR
  exact j.2 (hdisj _ _ x hj hxi)

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {n : ℕ} {U : Fin n → ℝ → IdealRealization P.side} {D : Set (IdealRealization side₀)}
  {Y : P.StrandArc → ℝ → Fin 3 → ℝ}

omit [Finite F] in
/-- An open point of a triangle of a fan is not a point of the surface. -/
theorem mk_inr_ne_incl {y : P.Ear} {X : idealTriangle} (hX : ∀ i, 0 < (X : Fin 3 → ℝ) i)
    (w : IdealRealization side₀) : IdealRealization.mk P.side (Sum.inr y) X ≠ P.incl w := by
  obtain ⟨f, x, rfl⟩ := exists_rep w
  intro h
  rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 h with ⟨e, -⟩ | ⟨k, -, -, -, h0, -⟩
  · simp at e
  · exact (hX (k + 2)).ne' h0

/-- The points of the strands are in the fans. -/
theorem fanArcSet_subset_fanFaces : P.fanArcSet Y ⊆ P.fanFaces hsurj := by
  rintro _ ⟨s, x, -, hm, rfl⟩
  exact mem_iUnion₂.2 ⟨Sum.inr s.1, by simp, ⟨Y s x, hm⟩, rfl⟩

omit [Finite F] in
/-- An open point of the triangle `y` of a fan which is on the strands is on a strand of `y`. -/
theorem exists_strand_of_mem_fanArcSet {y : P.Ear} {X : idealTriangle}
    (hX : ∀ i, 0 < (X : Fin 3 → ℝ) i)
    (h : IdealRealization.mk P.side (Sum.inr y) X ∈ P.fanArcSet Y) :
    ∃ s : P.StrandArc, s.1 = y ∧ (X : Fin 3 → ℝ) ∈ Y s '' Icc 0 1 := by
  obtain ⟨s, x, hx, hm, hs⟩ := h
  rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 hs.symm with
    ⟨h1, h2⟩ | ⟨k, -, -, -, h0, -⟩
  · exact ⟨s, (Sum.inr_injective h1).symm, x, hx, (congrArg Subtype.val h2).symm⟩
  · exact absurd h0 (hX (k + 2)).ne'

/-- A point of an edge which lies in the fans lies on the wall. -/
theorem mem_wall_of_mem_fanFaces {z : IdealRealization P.side} {l : P.Label}
    (hz : z ∈ P.fanFaces hsurj) (he : z ∈ (P.triangulation hsurj).edgeSet l) : z ∈ P.wall := by
  obtain ⟨g, hg, X, rfl⟩ := mem_iUnion₂.1 hz
  rcases g with g | y
  · exact absurd ⟨g, rfl⟩ hg
  by_cases hX : ∀ i, 0 < (X : Fin 3 → ℝ) i
  · exact absurd he ((P.triangulation hsurj).faceMap_notMem_edgeSet_of_pos hX l)
  obtain ⟨i, hi⟩ := not_forall.1 hX
  exact ⟨y, X, i, le_antisymm (not_lt.1 hi) (idealTriangle_nonneg X.2 i), rfl⟩

namespace IsFanDrawing

variable (hY : P.IsFanDrawing Y) (hU : IsCurveSystem U)
  (hrange : ⋃ i, range (U i) = P.incl '' D ∪ P.fanArcSet Y)

include hY hrange in
/-- A strand in one of the curves: a curve which passes through a point of a strand contains the
strand. -/
theorem exists_time {s : P.StrandArc} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : Fin n} {τ : ℝ}
    (hU : IsCurveSystem U)
    (hτ : U i τ = IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, hY.mem s x hx⟩) :
    ∃ τ₀, U i τ₀ =
      IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s 0, hY.mem s 0 ⟨le_rfl, zero_le_one⟩⟩ := by
  have : T2Space (IdealRealization P.side) := IdealRealization.t2Space (P.sideLeTwo_side hs₀.out)
  let f : Icc (0 : ℝ) 1 → IdealRealization P.side := fun x =>
    IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, hY.mem s x x.2⟩
  have hf : Continuous f := (continuous_mk _ _).comp
    (((hY.contDiffOn s).continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _)
  have hsub : range f ⊆ ⋃ i, range (U i) := by
    rintro _ ⟨x, rfl⟩
    rw [hrange]
    exact Or.inr ⟨s, x, x.2, hY.mem s x x.2, rfl⟩
  have h := subset_of_isPreconnected_iUnion (C := fun i => range (U i))
    (fun i => ((hU.periodic i).compact_of_continuous one_ne_zero
      (hU.contMDiff i).continuous).isClosed)
    (fun i j z ⟨a, ha⟩ ⟨b, hb⟩ => (hU.eq_imp i j a b (ha.trans hb.symm)).1)
    (isPreconnected_range hf) hsub (i := i) ⟨f ⟨x, hx⟩, mem_range_self _, τ, hτ⟩
  exact h ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩

include hY hU hrange in
/-- **No piece in a fan returns.**  The strands join different sides of their triangles, so a
curve system drawn by them has no returning piece outside the surface. -/
theorem hasNoReturnOutside (i : Fin n) :
    (P.triangulation hsurj).HasNoReturnOutside (range Sum.inl) (U i) := by
  intro g hg k y t₁ t₂ h12 hy hlift hpos hy₁ hy₂
  rcases g with g | e
  · exact hg ⟨g, rfl⟩
  -- the open piece lies on the strands of the triangle, so on one of them
  have hmem : ∀ t ∈ Ioo t₁ t₂, ∃ s : P.StrandArc, s.1 = e ∧ y t ∈ Y s '' Icc 0 1 := by
    intro t ht
    obtain ⟨hm, hz⟩ := hlift t (Ioo_subset_Icc_self ht)
    have h : U i t ∈ P.incl '' D ∪ P.fanArcSet Y :=
      hrange ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
    rw [← hz] at h
    rcases h with ⟨w, -, hw⟩ | h
    · exact absurd hw.symm (mk_inr_ne_incl (X := ⟨y t, hm⟩) (hpos t ht) w)
    · exact exists_strand_of_mem_fanArcSet (X := ⟨y t, hm⟩) (hpos t ht) h
  obtain ⟨m, hm⟩ : (Ioo t₁ t₂).Nonempty := nonempty_Ioo.2 h12
  obtain ⟨s, hse, hs⟩ := hmem m hm
  have hcl : ∀ s : P.StrandArc, IsClosed (Y s '' Icc 0 1) := fun s =>
    (isCompact_Icc.image_of_continuousOn (hY.contDiffOn s).continuousOn).isClosed
  have hpc : IsPreconnected (y '' Ioo t₁ t₂) :=
    isPreconnected_Ioo.image y (hy.mono Ioo_subset_Icc_self)
  have hsub₀ : y '' Ioo t₁ t₂ ⊆ Y s '' Icc 0 1 := by
    refine subset_of_isPreconnected_iUnion (ι := {s : P.StrandArc // s.1 = e})
      (C := fun s => Y s.1 '' Icc 0 1) (fun s => hcl s.1) (fun a b z ha hb => ?_) hpc ?_
      (i := ⟨s, hse⟩) ⟨y m, ⟨m, hm, rfl⟩, hs⟩
    · by_contra hab
      exact Set.disjoint_left.1
        (hY.disjoint a.1 b.1 (a.2.trans b.2.symm) fun h => hab (Subtype.ext h)) ha hb
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s', hs', h'⟩ := hmem t ht
      exact mem_iUnion.2 ⟨⟨s', hs'⟩, h'⟩
  have hsub : ∀ t ∈ Icc t₁ t₂, y t ∈ Y s '' Icc 0 1 := fun t ht => by
    refine closure_minimal hsub₀ (hcl s) ?_
    rw [← closure_Ioo h12.ne] at hy ht
    exact hy.image_closure ⟨t, ht, rfl⟩
  obtain ⟨x₁, hx₁, ex₁⟩ := hsub t₁ ⟨le_rfl, h12.le⟩
  obtain ⟨x₂, hx₂, ex₂⟩ := hsub t₂ ⟨h12.le, le_rfl⟩
  -- both ends of the piece are the end of the strand on the side `k`
  have hj : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → Y s x (k + 2) = 0 →
      x = 0 ∧ k + 2 = 1 ∨ x = 1 ∧ k + 2 ≠ 1 := by
    intro x hx h
    rcases hY.eq_zero_or_one _ hx h with rfl | rfl
    · refine Or.inl ⟨rfl, ?_⟩
      by_contra hne
      have h1 := hY.start s
      have h2 := side_unique (j := k) (k := 2) (hY.mem s 0 hx) h (by simpa using h1)
      exact hne (by rw [h2]; decide)
    · refine Or.inr ⟨rfl, fun hk => ?_⟩
      have h1 := hY.finish s
      split_ifs at h1 with hlt
      · have h2 := side_unique (j := k) (k := 0) (hY.mem s 1 hx) h (by simpa using h1)
        rw [h2] at hk
        simp at hk
      · have h2 := side_unique (j := k) (k := 1) (hY.mem s 1 hx) h (by simpa using h1)
        rw [h2] at hk
        simp at hk
  have hxx : x₁ = x₂ := by
    rcases hj hx₁ (ex₁ ▸ hy₁) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases hj hx₂ (ex₂ ▸ hy₂) with ⟨c, d⟩ | ⟨c, d⟩
    · exact a.trans c.symm
    · exact absurd b d
    · exact absurd d b
    · exact a.trans c.symm
  have hyy : y t₁ = y t₂ := by rw [← ex₁, ← ex₂, hxx]
  -- so the piece is a whole period
  obtain ⟨hm₁, hz₁⟩ := hlift t₁ ⟨le_rfl, h12.le⟩
  obtain ⟨hm₂, hz₂⟩ := hlift t₂ ⟨h12.le, le_rfl⟩
  obtain ⟨-, N, hN⟩ := hU.eq_imp i i t₁ t₂ (by
    rw [← hz₁, ← hz₂]
    exact congrArg _ (Subtype.ext hyy))
  have hN1 : (0 : ℝ) < N := by linarith
  have ht2 : t₂ = t₁ + 1 := by
    rcases eq_or_ne N 1 with rfl | hne
    · simpa using hN
    have h2 : (2 : ℝ) ≤ N := by
      have h0 : (0 : ℤ) < N := by exact_mod_cast hN1
      exact_mod_cast (show (2 : ℤ) ≤ N by omega)
    have hmid : t₁ + 1 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
    obtain ⟨hm₃, hz₃⟩ := hlift _ (Ioo_subset_Icc_self hmid)
    have he : (P.triangulation hsurj).faceMap (Sum.inr e) ⟨y (t₁ + 1), hm₃⟩ ∈
        (P.triangulation hsurj).edgeSet (P.side (Sum.inr e) k) := by
      rw [hz₃, hU.periodic i t₁, ← hz₁]
      exact (P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inr e) hy₁
    exact absurd he ((P.triangulation hsurj).faceMap_notMem_edgeSet_of_pos
      (x := ⟨y (t₁ + 1), hm₃⟩) (hpos _ hmid) _)
  subst ht2
  -- and the parameter on the strand is injective before the end of the period
  have hinv : ContinuousOn (Function.invFunOn (Y s) (Icc 0 1)) (Y s '' Icc 0 1) := by
    have hc : Continuous ((Icc (0 : ℝ) 1).domRestrict (Y s)) :=
      continuousOn_iff_continuous_domRestrict.1 (hY.contDiffOn s).continuousOn
    have hemb := hc.isClosedEmbedding
      (fun a b h => Subtype.ext (hY.injOn s a.2 b.2 h))
    rw [continuousOn_iff_continuous_domRestrict]
    let z : Y s '' Icc 0 1 → Icc (0 : ℝ) 1 := fun w =>
      ⟨Function.invFunOn (Y s) (Icc 0 1) w, Function.invFunOn_mem w.2⟩
    have hz : Continuous z := hemb.isEmbedding.continuous_iff.2
      (continuous_subtype_val.congr fun w => (Function.invFunOn_eq w.2).symm)
    exact continuous_subtype_val.comp hz
  refine false_of_injOn_Ico_of_eq_ends (θ := fun t => Function.invFunOn (Y s) (Icc 0 1) (y t))
    (by linarith) (hinv.comp hy hsub) (congrArg _ hyy) fun a ha b hb hab => ?_
  have e : y a = y b := by
    rw [← Function.invFunOn_eq (hsub a (Ico_subset_Icc_self ha)),
      ← Function.invFunOn_eq (hsub b (Ico_subset_Icc_self hb))]
    exact congrArg (Y s) hab
  obtain ⟨hma, hza⟩ := hlift a (Ico_subset_Icc_self ha)
  obtain ⟨hmb, hzb⟩ := hlift b (Ico_subset_Icc_self hb)
  obtain ⟨-, M, hM⟩ := hU.eq_imp i i a b (by
    rw [← hza, ← hzb]
    exact congrArg _ (Subtype.ext e))
  have h1 : (M : ℝ) < 1 := by linarith [ha.1, hb.2]
  have h2 : (-1 : ℝ) < M := by linarith [ha.2, hb.1]
  have h1' : M < 1 := by exact_mod_cast h1
  have h2' : (-1 : ℤ) < M := by exact_mod_cast h2
  rw [hM, show M = 0 by omega, Int.cast_zero, add_zero]

end IsFanDrawing

/-- At a point of an edge, a transverse curve runs into both faces on the two sides of the edge. -/
theorem exists_Ioo_of_side (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {γ : Fin n → ℝ → IdealRealization P.side}
    (hγ : IsCurveSystem γ) (ht : ∀ i, (P.triangulation hsurj).IsEdgeTransverse (γ i)) {i : Fin n}
    {τ : ℝ} {g : P.Face} {k : Fin 3}
    (hτ : γ i τ ∈ (P.triangulation hsurj).edgeSet (P.side g k)) :
    ∃ a b, a < b ∧ τ ∈ Icc a b ∧ ∀ s ∈ Ioo a b, ∃ x : idealTriangle,
      (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧ (P.triangulation hsurj).faceMap g x = γ i s := by
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  obtain ⟨m, t, f, a, b, y, hc⟩ :=
    (ht i).exists_isCutStructure hsm (hγ.contMDiff i) (hγ.periodic i) ⟨τ, _, hτ⟩
  obtain ⟨j, hj⟩ := (hc.mem_edgeSet_iff τ).1 ⟨_, hτ⟩
  subst hj
  set lam := P.triangulation hsurj
  have hlab : lam.side (f (j - 1)) (b (j - 1)) = P.side g k := by
    by_contra hne
    obtain ⟨hm, e⟩ := hc.lift (j - 1) (t j)
      ⟨(hc.strictMono (sub_one_lt j)).le, by rw [sub_add_cancel]⟩
    have h1 := lam.faceMap_mem_edgeSet (f := f (j - 1)) (k := b (j - 1))
      (x := ⟨y (j - 1) (t j), hm⟩) (by simpa [sub_add_cancel] using hc.stop (j - 1))
    rw [e] at h1
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) h1 hτ
  have e₁ : lam.side (f (j - 1)) (b (j - 1)) = lam.side (f j) (a j) := by
    have := hc.side_eq (j - 1)
    rwa [sub_add_cancel] at this
  have e₂ : (f (j - 1), b (j - 1)) ≠ (f j, a j) := by
    have := hc.side_ne (j - 1)
    rwa [sub_add_cancel] at this
  have hg : f (j - 1) = g ∨ f j = g := by
    rcases lam.side_le_two (f (j - 1), b (j - 1)) (f j, a j) (g, k) e₁
      (e₁.symm.trans hlab) with h | h | h
    · exact absurd h e₂
    · exact Or.inr (Prod.mk.inj h).1
    · exact Or.inl (Prod.mk.inj h).1
  rcases hg with hg | hg
  · refine ⟨t (j - 1), t j, hc.strictMono (sub_one_lt j),
      ⟨(hc.strictMono (sub_one_lt j)).le, le_rfl⟩, fun s hs => ?_⟩
    have hl := hc.lift (j - 1)
    have hp := hc.pos_of_mem_Ioo (j - 1)
    rw [sub_add_cancel] at hl hp
    obtain ⟨hm, e⟩ := hl s (Ioo_subset_Icc_self hs)
    exact ⟨⟨_, hm⟩, hp s hs, hg ▸ e⟩
  · refine ⟨t j, t (j + 1), hc.strictMono (lt_add_one j),
      ⟨le_rfl, (hc.strictMono (lt_add_one j)).le⟩, fun s hs => ?_⟩
    obtain ⟨hm, e⟩ := hc.lift j s (Ioo_subset_Icc_self hs)
    exact ⟨⟨_, hm⟩, hc.pos_of_mem_Ioo j s hs, hg ▸ e⟩

namespace IsFanDrawing

variable (hY : P.IsFanDrawing Y) (hU : IsCurveSystem U)
  (hrange : ⋃ i, range (U i) = P.incl '' D ∪ P.fanArcSet Y)
  (ht : ∀ i s e, U i s ∈ P.fanFaces hsurj → U i s ∈ (P.triangulation hsurj).edgeSet e →
    Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e) (U i) s)

include hY hU hrange ht in
/-- **Every curve meets the surface**: the strands lead back along the fan to the base. -/
theorem exists_mem_range_incl (i : Fin n) : ∃ τ, U i τ ∈ range P.incl := by
  set lam := P.triangulation hsurj
  obtain ⟨γ₁, hγ₁, ht₁, hH⟩ := P.exists_isEdgeTransverse_within hsurj hU ht
  suffices H : ∀ (j : ℕ) (s : P.StrandArc) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (τ : ℝ),
      (s.1.2 : ℕ) = j →
      U i τ = IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, hY.mem s x hx⟩ →
      ∃ τ', U i τ' ∈ range P.incl by
    rcases (hrange ▸ mem_iUnion.2 ⟨i, mem_range_self 0⟩ :
        U i 0 ∈ P.incl '' D ∪ P.fanArcSet Y) with ⟨w, -, hw⟩ | ⟨s, x, hx, hm, hs⟩
    · exact ⟨0, w, hw⟩
    · exact H _ s x hx 0 rfl hs.symm
  intro j
  induction j with
  | zero =>
    intro s x hx τ hj hτ
    obtain ⟨τ₀, hτ₀⟩ := hY.exists_time hrange hx hU hτ
    have hy : s.1 = ⟨s.1.1, 0⟩ := ear_ext rfl (by simpa using hj)
    have h1 : U i τ₀ ∈ lam.edgeSet (P.side (Sum.inl s.1.1.1.1) s.1.1.1.2) := by
      have h2 : lam.faceMap (Sum.inr s.1) ⟨Y s 0, hY.mem s 0 ⟨le_rfl, zero_le_one⟩⟩ ∈
          lam.edgeSet (P.side (Sum.inr s.1) 2) :=
        lam.faceMap_mem_edgeSet (f := Sum.inr s.1) (k := 2)
          (x := ⟨Y s 0, hY.mem s 0 ⟨le_rfl, zero_le_one⟩⟩) (by simpa using hY.start s)
      have e : P.side (Sum.inr s.1) 2 = P.side (Sum.inl s.1.1.1.1) s.1.1.1.2 := by
        rw [hy]
        simp
      rw [e] at h2
      rw [hτ₀]
      exact h2
    have h3 : U i τ₀ ∈ lam.faceMap (Sum.inl s.1.1.1.1) ''
        {X : idealTriangle | (X : Fin 3 → ℝ) (s.1.1.1.2 + 2) = 0} :=
      IdealTriangulation.edgeSet_side lam _ _ ▸ h1
    obtain ⟨X, -, hX⟩ := h3
    exact ⟨τ₀, IdealRealization.mk side₀ _ X, hX⟩
  | succ j ih =>
    intro s x hx τ hj hτ
    obtain ⟨τ₀, hτ₀⟩ := hY.exists_time hrange hx hU hτ
    obtain ⟨x', hy⟩ : ∃ x' : P.End, s.1 = P.earNext x' :=
      (P.ear_cases' s.1).resolve_left fun h => by
        rw [h] at hj
        simp at hj
    have hfan : U i τ₀ ∈ P.fanFaces hsurj := by
      rw [hτ₀]
      exact mem_iUnion₂.2 ⟨Sum.inr s.1, by simp, _, rfl⟩
    have h1 : γ₁ i τ₀ ∈ lam.edgeSet (P.side (Sum.inr (P.earOf x')) 0) := by
      have h2 : lam.faceMap (Sum.inr s.1) ⟨Y s 0, hY.mem s 0 ⟨le_rfl, zero_le_one⟩⟩ ∈
          lam.edgeSet (P.side (Sum.inr s.1) 2) :=
        lam.faceMap_mem_edgeSet (f := Sum.inr s.1) (k := 2)
          (x := ⟨Y s 0, hY.mem s 0 ⟨le_rfl, zero_le_one⟩⟩) (by simpa using hY.start s)
      have e : P.side (Sum.inr s.1) 2 = P.side (Sum.inr (P.earOf x')) 0 := by
        rw [hy]
        simp
      rw [e] at h2
      rw [(hH i).eq_of_mem hfan, hτ₀]
      exact h2
    obtain ⟨a, b, hab, -, hin⟩ := exists_Ioo_of_side hsurj hγ₁ ht₁ h1
    obtain ⟨τ₁, hτ₁⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
    obtain ⟨X, hX, hXe⟩ := hin τ₁ hτ₁
    have hfan₁ : γ₁ i τ₁ ∈ P.fanFaces hsurj := mem_iUnion₂.2 ⟨_, by simp, X, hXe⟩
    have e₁ : U i τ₁ = IdealRealization.mk P.side (Sum.inr (P.earOf x')) X := by
      rw [← (hH i).eq_of_mem ((hH i).mem_iff.1 hfan₁), ← hXe]
      rfl
    rcases (hrange ▸ mem_iUnion.2 ⟨i, mem_range_self τ₁⟩ :
        U i τ₁ ∈ P.incl '' D ∪ P.fanArcSet Y) with ⟨w, -, hw⟩ | h
    · exact absurd (e₁.symm.trans hw.symm) (mk_inr_ne_incl hX w)
    rw [e₁] at h
    obtain ⟨s', hs', x₂, hx₂, hX'⟩ := exists_strand_of_mem_fanArcSet hX h
    refine ih s' x₂ hx₂ τ₁ ?_ ?_
    · have hv : (s.1.2 : ℕ) = x'.2 + 1 := by rw [hy]; simp
      have hv' : (s'.1.2 : ℕ) = x'.2 := by rw [hs']; simp
      omega
    · rw [e₁, hs']
      exact congrArg _ (Subtype.ext hX'.symm)

include hU hrange ht in
/-- **The part in the surface** of a curve system drawn by strands in the fans is the image of
`D`. -/
theorem inter_oldFaces_eq (hD : IsClosed D) :
    (⋃ i, range (U i)) ∩ P.oldFaces hsurj = P.incl '' D := by
  set lam := P.triangulation hsurj
  refine Subset.antisymm ?_ (fun z hz => ⟨by rw [hrange]; exact Or.inl hz, ?_⟩)
  swap
  · obtain ⟨w, -, rfl⟩ := hz
    rw [P.oldFaces_eq hsurj]
    exact mem_range_self w
  obtain ⟨γ₁, hγ₁, ht₁, hH⟩ := P.exists_isEdgeTransverse_within hsurj hU ht
  have hcl : IsClosed (P.incl '' D) :=
    (P.isClosedEmbedding_incl hsurj).isClosedMap D hD
  have hoff : ∀ s i, U i s ∉ P.fanFaces hsurj → U i s ∈ P.incl '' D := fun s i h => by
    rcases (hrange ▸ mem_iUnion.2 ⟨i, mem_range_self s⟩ :
        U i s ∈ P.incl '' D ∪ P.fanArcSet Y) with h' | h'
    · exact h'
    · exact absurd (fanArcSet_subset_fanFaces h') h
  rintro z ⟨hz, hzK⟩
  obtain ⟨i, τ, rfl⟩ := mem_iUnion.1 hz
  by_cases hfan : U i τ ∈ P.fanFaces hsurj
  swap
  · exact hoff τ i hfan
  rw [P.oldFaces_eq hsurj] at hzK
  obtain ⟨w, hw⟩ := hzK
  have hwb := (P.incl_mem_fanFaces_iff hsurj w).1 (hw ▸ hfan)
  obtain ⟨f, X, rfl⟩ := exists_rep w
  obtain ⟨l, hl, -⟩ := (mk_mem_boundary_iff f X).1 hwb
  have h1 : γ₁ i τ ∈ lam.edgeSet (P.side (Sum.inl f) l) := by
    rw [(hH i).eq_of_mem hfan, ← hw]
    exact lam.faceMap_mem_edgeSet (f := Sum.inl f) hl
  obtain ⟨a, b, hab, hτ, hin⟩ := exists_Ioo_of_side hsurj hγ₁ ht₁ h1
  have hsub : U i '' Ioo a b ⊆ P.incl '' D := by
    rintro _ ⟨s, hs, rfl⟩
    refine hoff s i fun h => ?_
    obtain ⟨x, hx, hxe⟩ := hin s hs
    have h' := (hH i).mem_iff.2 h
    rw [← hxe] at h'
    exact IdealTriangulation.faceMap_notMem_iUnion_of_pos (A := range Sum.inl) ⟨f, rfl⟩ hx h'
  refine closure_minimal hsub hcl
    (image_closure_subset_closure_image (hU.contMDiff i).continuous ⟨τ, ?_, rfl⟩)
  rw [closure_Ioo hab.ne]
  exact hτ

end IsFanDrawing

end ClosurePattern

end Surface
