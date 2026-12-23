/-
Marked points at the vertices of triangulated surfaces.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.Punctured
import Canon.Lemmas.Supplements.RTDefect.Realisable

/-!
# Surfaces with punctures

Every edge of a `C¹` triangulated surface has a velocity at its first vertex, which is not zero.  So
every complex that triangulates a closed oriented surface gives surfaces with marked points at any
of its vertices, with tangent vectors along any of its edges.

## Main results

* `Supplements.exists_pointsAlong`: the marked points along an edge.
* `Supplements.IsRealisable.exists_isPunctured`: the surfaces with punctures.
* `Supplements.IsPunctured.exists_equiv`: the marked points are the punctures.
-/

open AbstractSimplicialComplex BordismB DGGPR Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

universe u

namespace Supplements

variable {A : Type u} {F : ClosedOrientedManifold 2} {T : TriangulationB F.carrier}
  {m m' : MarkedPoint A F} {a b a' b' : Fin T.numVertices}

/-- The marked point is the vertex at which the edge begins. -/
theorem PointsAlong.exists_vertex (h : PointsAlong T m a b) :
    ∃ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) = Pi.single a 1 ∧
      T.toHomeomorph y = m.pt := by
  obtain ⟨c, h₀, h, -⟩ := h
  obtain ⟨y, hy, hc⟩ := h 0 (by simp)
  exact ⟨y, by simpa using hy, hc.trans h₀⟩

/-- Marked points have the same position if they are at the same vertex. -/
theorem PointsAlong.pt_eq_iff (h : PointsAlong T m a b) (h' : PointsAlong T m' a' b') :
    m.pt = m'.pt ↔ a = a' := by
  obtain ⟨y, hy, hm₁⟩ := h.exists_vertex
  obtain ⟨y', hy', hm₂⟩ := h'.exists_vertex
  rw [← hm₁, ← hm₂, T.toHomeomorph.injective.eq_iff, Subtype.ext_iff, hy, hy']
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  simpa [Pi.single_eq_of_ne hne] using congrFun h a

/-- There is one marked point along an edge with given colour and sign. -/
theorem PointsAlong.eq (h : PointsAlong T m a b) (h' : PointsAlong T m' a b)
    (hc : m.colour = m'.colour) (hp : m.positive = m'.positive) : m = m' := by
  obtain ⟨y, hy, hm₁⟩ := h.exists_vertex
  obtain ⟨y', hy', hm₂⟩ := h'.exists_vertex
  obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
  obtain ⟨c, h₀, h₁, h₂⟩ := h
  obtain ⟨c', h₀', h₁', h₂'⟩ := h'
  have hcc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : c t = c' t := by
    obtain ⟨z, hz, hz'⟩ := h₁ t ht
    obtain ⟨w, hw, hw'⟩ := h₁' t ht
    obtain rfl : z = w := Subtype.ext (hz.trans hw.symm)
    exact hz'.symm.trans hw'
  obtain ⟨p, s, v, hv, x⟩ := m
  obtain ⟨p', s', v', hv', x'⟩ := m'
  obtain rfl : p = p' := hm₁.symm.trans hm₂
  obtain rfl : s = s' := hp
  obtain rfl : x = x' := hc
  have h := (uniqueDiffOn_Icc zero_lt_one 0 (by simp)).uniqueMDiffWithinAt.eq h₂
    (h₂'.congr_mono hcc (hcc 0 (by simp)) subset_rfl)
  obtain rfl : v = v' :=
    (one_smul ℝ v).symm.trans ((DFunLike.congr_fun h (1 : ℝ)).trans (one_smul ℝ v'))
  rfl

/-- Along every edge there is a marked point with given colour and sign. -/
theorem exists_pointsAlong (hT : TriangulationB.IsOfClass (𝓡 2) 1 T) (hab : a ≠ b)
    (he : {a, b} ∈ T.faces) (X : A) (s : Bool) :
    ∃ m : MarkedPoint A F, m.colour = X ∧ m.positive = s ∧ PointsAlong T m a b := by
  obtain ⟨g, hg, hs, hd⟩ := hT.2 _ he
  let d : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
  let f (t : ℝ) : Fin T.numVertices → ℝ := Pi.single a (1 - t) + Pi.single b t
  have hf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t ∈ closedFace {a, b} := by
    have h₁ : 0 ≤ f t := add_nonneg (Pi.single_nonneg.2 (sub_nonneg.2 ht.2))
      (Pi.single_nonneg.2 ht.1)
    refine ⟨⟨h₁, ?_⟩, fun i hi => ?_⟩
    · simp [f, sum_add_distrib]
    · simp only [mem_insert, mem_singleton, not_or] at hi
      simp [f, hi.1, hi.2]
  have hf' : HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℝ d) (Set.Icc 0 1) 0 := by
    have e : f = fun t => Pi.single a 1 + t • d := by
      ext t i
      simp only [f, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [e]
    exact ((ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivWithinAt).const_add _
  have h0 := hf (Set.left_mem_Icc.2 zero_le_one)
  have hg' := ((hs _ h0).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hc := hg'.comp 0 hf'.hasMFDerivWithinAt fun t ht => hf ht
  refine ⟨⟨g (f 0), s, mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 2) g (closedFace {a, b})
    (f 0) d, fun h => ?_, X⟩, rfl, rfl, g ∘ f, rfl, fun t ht => ?_, ?_⟩
  · have := congrFun (hd _ h0 _ hg' d (fun i hi => ?_) (by simp [d]) h) b
    · simp [d, hab.symm] at this
    · simp only [mem_insert, mem_singleton, not_or] at hi
      simp [d, hi.1, hi.2]
  · exact ⟨⟨f t, Set.mem_biUnion he (hf ht)⟩, rfl, (hg _ (hf ht)).symm⟩
  · exact hc.congr_mfderiv (ContinuousLinearMap.comp_toSpanSingleton (R₁ := ℝ) _ d)

variable {L : Fin 4 → Type u} {K : StratifiedComplex L 1} {κ : Type*}
  {d : κ → ℕ × A × ℕ × Bool}

/-- A complex that triangulates a closed oriented surface gives surfaces with punctures at any of
its vertices and with tangent vectors along any of its edges. -/
theorem IsRealisable.exists_isPunctured [Finite κ] (hK : IsRealisable K)
    (hd : Function.Injective fun i => (d i).1) :
    ∃ R : DecoratedSurface A, IsPunctured R K (Set.range d) := by
  obtain ⟨F, T, v, h⟩ := hK
  let marks : Set (MarkedPoint A F.surface) :=
    {m | ∃ a b, (v a, m.colour, v b, m.positive) ∈ Set.range d ∧ PointsAlong T m a b}
  have hm (m : marks) := m.2
  choose a b hi hab using hm
  choose i hi using hi
  have key {m m' : marks} (e : a m = a m') : i m = i m' ∧ m = m' := by
    have hii : i m = i m' := hd (by simp only [hi, e])
    have := (hi m).symm.trans (hii ▸ hi m')
    simp only [Prod.mk.injEq] at this
    refine ⟨hii, Subtype.ext ((hab m).eq ?_ this.2.1 this.2.2.2)⟩
    rw [e, h.2.1 this.2.2.1]
    exact hab m'
  have := Finite.of_injective i fun m m' e => (key (h.2.1 (by
    simpa [hi] using congrArg (fun j => (d j).1) e))).2
  exact ⟨{ toExtendedSurface := F
           marks := marks
           finite_marks := marks.toFinite
           injOn_pt := fun m hm m' hm' e => congrArg Subtype.val
            (key (((hab ⟨m, hm⟩).pt_eq_iff (hab ⟨m', hm'⟩)).1 e)).2 }, T, v, h, fun _ => Iff.rfl⟩

/-- The marked points are the punctures: they have their colours and signs and lie at their
vertices, and their tangent vectors have the directions of the edges. -/
theorem IsPunctured.exists_equiv {R : DecoratedSurface A} (h : IsPunctured R K (Set.range d))
    (hd : Function.Injective fun i => (d i).1)
    (he : ∀ i, (d i).1 ≠ (d i).2.2.1 ∧ {(d i).1, (d i).2.2.1} ∈ K.faces) :
    ∃ (T : TriangulationB R.surface.carrier) (v : Fin T.numVertices → ℕ),
      IsRealisation K T v R.surface.orientation 2 ∧ ∃ e : κ ≃ R.marks, ∀ i,
        (e i).1.colour = (d i).2.1 ∧ (e i).1.positive = (d i).2.2.2 ∧
          ∃ a b, v a = (d i).1 ∧ v b = (d i).2.2.1 ∧ PointsAlong T (e i).1 a b := by
  obtain ⟨T, v, h, hm⟩ := h
  have key (i : κ) : ∃ m ∈ R.marks, m.colour = (d i).2.1 ∧ m.positive = (d i).2.2.2 ∧
      ∃ a b, v a = (d i).1 ∧ v b = (d i).2.2.1 ∧ PointsAlong T m a b := by
    obtain ⟨hpw, he⟩ := he i
    obtain ⟨a, ha⟩ := h.2.2.2.1 _ he (mem_coe.2 (mem_insert_self _ _))
    obtain ⟨b, hb⟩ := h.2.2.2.1 _ he (mem_coe.2 (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨m, h₁, h₂, hmab⟩ := exists_pointsAlong h.1
      (fun e => hpw (ha.symm.trans ((congrArg v e).trans hb)))
      ((h.2.2.1 {a, b}).2 (by simpa [ha, hb] using he)) (d i).2.1 (d i).2.2.2
    exact ⟨m, (hm m).2 ⟨a, b, ⟨i, by rw [ha, hb, h₁, h₂]⟩, hmab⟩, h₁, h₂, a, b, ha, hb, hmab⟩
  choose m hm' hc hp a b ha hb hab using key
  refine ⟨T, v, h, Equiv.ofBijective (fun i => ⟨m i, hm' i⟩)
    ⟨fun i j e => hd ?_, fun ⟨n, hn⟩ => ?_⟩, fun i => ⟨hc i, hp i, a i, b i, ha i, hb i, hab i⟩⟩
  · simp only [← ha, ((hab i).pt_eq_iff (hab j)).1 (congrArg (·.1.pt) e)]
  · obtain ⟨a', b', ⟨i, hi⟩, hn'⟩ := (hm n).1 hn
    refine ⟨i, Subtype.ext (R.injOn_pt (hm' _) hn (((hab _).pt_eq_iff hn').2 (h.2.1 ?_)))⟩
    rw [ha, hi]

/-- Two lists without repetitions and common members are a family of different members. -/
theorem injective_getElem {marks : Bool → List ℕ} (h : (marks false ++ marks true).Nodup) :
    Function.Injective fun q : Σ b, Fin (marks b).length => (marks q.1)[q.2] := by
  obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.1 h
  rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ e
  · exact congrArg _ (Fin.ext (h₁.getElem_inj_iff.1 e))
  · exact (h₃ _ (List.getElem_mem _) _ (List.getElem_mem _) e).elim
  · exact (h₃ _ (List.getElem_mem _) _ (List.getElem_mem _) e.symm).elim
  · exact congrArg _ (Fin.ext (h₂.getElem_inj_iff.1 e))

section Marks

variable (hK : IsRealisable K) {marks : Bool → List ℕ} (hn : (marks false ++ marks true).Nodup)
  (obj : ∀ b, Fin (marks b).length → A) (tangent : ∀ b, Fin (marks b).length → ℕ)

/-- A surface with punctures at given vertices, which are listed by their signs. -/
noncomputable def IsRealisable.punctured : DecoratedSurface A :=
  (hK.exists_isPunctured (d := fun q : Σ b, Fin (marks b).length =>
    ((marks q.1)[q.2], obj q.1 q.2, tangent q.1 q.2, q.1)) (injective_getElem hn)).choose

theorem IsRealisable.isPunctured_punctured : IsPunctured (hK.punctured hn obj tangent) K
    (Set.range fun q : Σ b, Fin (marks b).length =>
      ((marks q.1)[q.2], obj q.1 q.2, tangent q.1 q.2, q.1)) :=
  (hK.exists_isPunctured (injective_getElem hn)).choose_spec

end Marks

end Supplements
