/-
A triangulation subdivided at the barycentre of a simplex.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.Triangulation.PositiveOrdering

/-!
# A triangulation subdivided at the barycentre of a simplex

The barycentre of an edge or of a larger simplex becomes the last vertex and every simplex on it
is cut along the sides of that simplex.  The pieces of a positively ordered triangle are
positively ordered when the new vertex takes the place of the vertex that they lose.

## Main results

* `ShortProofs.TuraevViroExtended.centreComplex`: the subdivided complex.
* `ShortProofs.TuraevViroExtended.exists_centreHomeomorph`: it has the same realisation.
* `ShortProofs.TuraevViroExtended.isPositiveOrdering_centre_old`,
  `ShortProofs.TuraevViroExtended.isPositiveOrdering_centre_new`: the positive orderings.
-/

open scoped Manifold
open Finset AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (σ : Finset (Fin n)) (h2 : 1 < σ.card)
  (hσ : σ ∈ K.faces)

/-- The trace of a set of new vertices on the old ones. -/
abbrev oldTrace (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => i.castSucc ∈ s

/-- The complex subdivided at the barycentre of `σ`, the new vertex being the last one. -/
def centreComplex : AbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s : Finset (Fin (n + 1)) | s.Nonempty ∧ ¬ σ ⊆ oldTrace s ∧
    (if Fin.last n ∈ s then oldTrace s ∪ σ else oldTrace s) ∈ K.faces}
  isRelLowerSet_faces := fun {s} ⟨hne, hns, hf⟩ => ⟨hne, fun t hts ht => by
    have htr : oldTrace t ⊆ oldTrace s := fun i hi => by
      simp only [oldTrace, mem_filter] at hi ⊢
      exact ⟨hi.1, hts hi.2⟩
    refine ⟨ht, fun h => hns (h.trans htr), ?_⟩
    by_cases hl : Fin.last n ∈ t
    · rw [if_pos (hts hl)] at hf
      rw [if_pos hl]
      exact (K.isRelLowerSet_faces hf).2 (union_subset_union_left htr)
        ((card_pos.1 (by omega)).mono subset_union_right)
    · rw [if_neg hl]
      obtain ⟨j, hj⟩ := ht
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun e : j = Fin.last n => hl (e ▸ hj)
      refine (K.isRelLowerSet_faces hf).2 ?_ ⟨i, by simp [hj]⟩
      split_ifs
      exacts [htr.trans subset_union_left, htr]⟩
  singleton_mem j := by
    refine ⟨singleton_nonempty j, fun h => ?_, ?_⟩
    · have h1 : (oldTrace ({j} : Finset (Fin (n + 1)))).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        simp only [oldTrace, mem_filter, mem_singleton] at hx hy
        exact Fin.castSucc_injective _ (hx.2.trans hy.2.symm)
      exact absurd ((card_le_card h).trans h1) (by omega)
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · have : oldTrace ({Fin.last n} : Finset (Fin (n + 1))) = ∅ := by simp
        rw [if_pos (mem_singleton_self _), this, empty_union]
        exact hσ
      · have : oldTrace ({i.castSucc} : Finset (Fin (n + 1))) = {i} := by
          ext x
          simp
        rw [if_neg (by simp [(Fin.castSucc_ne_last i).symm]), this]
        exact K.singleton_mem i

/-- The faces of the subdivided complex. -/
theorem mem_centreComplex {s : Finset (Fin (n + 1))} :
    s ∈ (centreComplex K σ h2 hσ).faces ↔ s.Nonempty ∧ ¬ σ ⊆ oldTrace s ∧
      (if Fin.last n ∈ s then oldTrace s ∪ σ else oldTrace s) ∈ K.faces :=
  Iff.rfl

/-- **The subdivided complex has the same realisation**, the weight of the new vertex being
shared equally by the vertices of `σ`. -/
theorem exists_centreHomeomorph :
    ∃ g : (centreComplex K σ h2 hσ).stdRealization ≃ₜ K.stdRealization,
      ∀ f, (g f : Fin n → ℝ) = stellarMap σ (f : Fin (n + 1) → ℝ) := by
  classical
  have hne : σ.Nonempty := card_pos.1 (by omega)
  have hc : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  have hto : ∀ x ∈ (centreComplex K σ h2 hσ).stdRealization,
      stellarMap σ x ∈ K.stdRealization ∧ σ.inf' hne (fun i => x i.castSucc) = 0 := by
    intro x hx
    obtain ⟨s, ⟨-, hns, hf⟩, ⟨hx0, hx1⟩, hxs⟩ := Set.mem_iUnion₂.1 hx
    rw [Fin.sum_univ_castSucc] at hx1
    obtain ⟨i₀, hi₀, hi₀s⟩ := not_subset.1 hns
    refine ⟨closedFace_subset_realization K hf ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩,
      le_antisymm ((inf'_le (fun i => x i.castSucc) hi₀).trans_eq
        (hxs _ fun h => hi₀s (by simp [h]))) ((le_inf'_iff hne _).2 fun j _ => hx0 _)⟩
    · unfold stellarMap
      split_ifs
      · exact add_nonneg (hx0 _) (div_nonneg (hx0 _) (Nat.cast_nonneg _))
      · rw [add_zero]; exact hx0 _
    · simp only [stellarMap, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hc]
      exact hx1
    · have h0 : x i.castSucc = 0 := hxs _ fun h => hi (by split_ifs <;> simp [h])
      simp only [stellarMap, h0, zero_add]
      split_ifs with hiσ
      · rw [hxs (Fin.last n) fun h => hi (by simp [h, hiσ]), zero_div]
      · rfl
  have hinv : ∀ y ∈ K.stdRealization,
      stellarInv σ hne y ∈ (centreComplex K σ h2 hσ).stdRealization := by
    intro y hy
    obtain ⟨t, ht, ⟨hy0, hy1⟩, hyt⟩ := Set.mem_iUnion₂.1 hy
    have hm0 : 0 ≤ σ.inf' hne y := (le_inf'_iff hne _).2 fun i _ => hy0 i
    have hmle : ∀ i ∈ σ, σ.inf' hne y ≤ y i := fun i hi => inf'_le y hi
    have hsimplex : stellarInv σ hne y ∈ stdSimplex ℝ (Fin (n + 1)) := by
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [stellarInv, Fin.snoc_last]
          exact mul_nonneg (Nat.cast_nonneg _) hm0
        · simp only [stellarInv, Fin.snoc_castSucc]
          split_ifs with hi
          · exact sub_nonneg.2 (hmle i hi)
          · rw [sub_zero]; exact hy0 i
      · rw [Fin.sum_univ_castSucc]
        simp only [stellarInv, Fin.snoc_last, Fin.snoc_castSucc, sum_sub_distrib, sum_ite_mem,
          univ_inter, sum_const, nsmul_eq_mul]
        rw [hy1]
        ring
    by_cases hσt : σ ⊆ t
    · -- a vertex of least weight leaves
      obtain ⟨i₀, hi₀, him⟩ := exists_mem_eq_inf' hne y
      have htr : oldTrace (insert (Fin.last n) ((t.erase i₀).map Fin.castSuccEmb)) = t.erase i₀ := by
        ext i
        simp [Fin.castSucc_ne_last]
      have hface : insert (Fin.last n) ((t.erase i₀).map Fin.castSuccEmb) ∈
          (centreComplex K σ h2 hσ).faces := by
        refine ⟨insert_nonempty _ _, fun h => ?_, ?_⟩
        · rw [htr] at h
          simpa using h hi₀
        · rw [if_pos (mem_insert_self _ _), htr]
          refine (K.isRelLowerSet_faces ht).2 (union_subset (erase_subset _ _) hσt)
            (hne.mono subset_union_right)
      refine closedFace_subset_realization _ hface ⟨hsimplex, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro h
        exact absurd (mem_insert_self _ _) h
      · intro hi
        simp only [stellarInv, Fin.snoc_castSucc]
        by_cases hii : i = i₀
        · rw [hii, if_pos hi₀, him, sub_self]
        · have hit : i ∉ t := fun h => hi (by simp [hii, h])
          rw [if_neg fun h => hit (hσt h), hyt i hit, sub_zero]
    · obtain ⟨i₀, hi₀, hi₀t⟩ := not_subset.1 hσt
      have hm : σ.inf' hne y = 0 :=
        le_antisymm ((inf'_le y hi₀).trans_eq (hyt _ hi₀t)) hm0
      have htr : oldTrace (t.map Fin.castSuccEmb) = t := by
        ext i
        simp
      have hlast : Fin.last n ∉ t.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hface : t.map Fin.castSuccEmb ∈ (centreComplex K σ h2 hσ).faces :=
        ⟨(K.isRelLowerSet_faces ht).1.map, by rwa [htr], by rw [if_neg hlast, htr]; exact ht⟩
      refine closedFace_subset_realization _ hface ⟨hsimplex, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _
        simp [stellarInv, hm]
      · intro hi
        simp [stellarInv, hm, hyt i fun h => hi (by simp [h])]
  refine ⟨{ toFun := fun x => ⟨stellarMap σ x, (hto x x.2).1⟩
            invFun := fun y => ⟨stellarInv σ hne y, hinv y y.2⟩
            left_inv := fun x => Subtype.ext (stellarInv_stellarMap σ hne _ (hto x x.2).2)
            right_inv := fun y => Subtype.ext (stellarMap_stellarInv σ hne _)
            continuous_toFun :=
              ((continuous_stellarMap σ).comp continuous_subtype_val).subtype_mk _
            continuous_invFun :=
              ((continuous_stellarInv σ hne).comp continuous_subtype_val).subtype_mk _ },
    fun _ => rfl⟩

/-- An affine map with positive determinant preserves the standard orientation. -/
theorem euclidean_preservesAt_affine {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hL : 0 < LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _))
    (c x : EuclideanSpace ℝ (Fin d)) :
    (Manifold.Orientation.euclidean d).PreservesAt (Manifold.Orientation.euclidean d)
      (fun y => L y + c) x := by
  have h := (Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff L).2 hL x
  have hd : mfderiv (𝓡 d) (𝓡 d) (fun y => L y + c) x = mfderiv (𝓡 d) (𝓡 d) L x := by
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact fderiv_add_const c
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation] at h ⊢
  rw [hd]
  exact h

/-- The barycentric coordinates of a point of the plane in the standard triangle. -/
def planeBary (y : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![1 - y 0 - y 1, y 0, y 1]

/-- The weight of the vertex `i` moved along a shift of total zero, which leaves a positive part of it
there, is an affine map of the plane with positive determinant. -/
theorem exists_shift_affine (i : Fin 3) (h : Fin 3 → ℝ) (hsum : h 0 + h 1 + h 2 = 0)
    (hi : 0 < 1 + h i) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)),
      0 < LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ∧
      ∀ y l, planeBary (L y + c) l = planeBary y l + planeBary y i * h l := by
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y => WithLp.toLp 2 fun l => y l +
        (planeBary y i - planeBary 0 i) * h l.succ
      map_add' := fun y z => by
        ext l
        fin_cases i <;> simp [planeBary] <;> ring
      map_smul' := fun r y => by
        ext l
        fin_cases i <;> simp [planeBary] <;> ring }
  have hdet : LinearMap.det lin = 1 + h i := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    fin_cases i
    all_goals simp [lin, planeBary]
    linarith
  let L := (lin.equivOfDetNeZero (by rw [hdet]; exact hi.ne')).toContinuousLinearEquiv
  have hL : ∀ y, L y = lin y := fun _ => rfl
  refine ⟨L, WithLp.toLp 2 fun l => planeBary 0 i * h l.succ, ?_, fun y l => ?_⟩
  · exact lt_of_lt_of_eq hi hdet.symm
  · have h0 : h 0 = -h 1 - h 2 := by linarith
    fin_cases i <;> fin_cases l <;> simp [hL, lin, planeBary, h0] <;> ring

variable {K σ h2 hσ}
variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X}

section Orderings

variable {T : TriangulationB X} {σ : Finset (Fin T.numVertices)} {h2 : 1 < σ.card}
  {hσ : σ ∈ T.faces}
  {g : (centreComplex T.complex σ h2 hσ).stdRealization ≃ₜ T.complex.stdRealization}
  (hg : ∀ f, (g f : Fin T.numVertices → ℝ) = stellarMap σ (f : Fin (T.numVertices + 1) → ℝ))

/-- The triangulation subdivided at the barycentre of `σ`. -/
abbrev subdivideAt : TriangulationB X :=
  TriangulationB.ofHomeomorph (centreComplex T.complex σ h2 hσ) (g.trans T.toHomeomorph)

/-- The coordinates of a point pushed along an injective map. -/
theorem map_apply_of_injective {m k : ℕ} {f : Fin m → Fin k} (hf : Function.Injective f)
    (x : stdSimplex ℝ (Fin m)) (l : Fin m) :
    (stdSimplex.map f x : Fin k → ℝ) (f l) = (x : Fin m → ℝ) l := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
  · exact fun w hw hne => absurd (hf (Finset.mem_filter.1 hw).2) hne
  · exact fun hl => absurd (by simp) hl

/-- A coordinate outside the image of the map vanishes. -/
theorem map_apply_of_notMem {m k : ℕ} {f : Fin m → Fin k} (x : stdSimplex ℝ (Fin m)) {z : Fin k}
    (hz : ∀ l, f l ≠ z) : (stdSimplex.map f x : Fin k → ℝ) z = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun w hw => absurd (Finset.mem_filter.1 hw).2 (hz w)

include hg in
/-- A positively ordered triangle without `σ` stays one. -/
theorem isPositiveOrdering_centre_old {s : Fin 3 → Fin T.numVertices}
    (h : T.IsPositiveOrdering o s) (hs : ¬ σ ⊆ Finset.univ.image s) :
    (subdivideAt (g := g)).IsPositiveOrdering o fun l => (s l).castSucc := by
  obtain ⟨hinj, hsf, F, hF, hpres⟩ := h
  have hlast : Fin.last T.numVertices ∉ Finset.univ.image fun l => (s l).castSucc := by
    simp [Fin.castSucc_ne_last]
  have htr : oldTrace (Finset.univ.image fun l => (s l).castSucc) = Finset.univ.image s := by
    ext i
    simp
  have hmem : Finset.univ.image (fun l => (s l).castSucc) ∈
      (centreComplex T.complex σ h2 hσ).faces :=
    ⟨univ_nonempty.image _, by rwa [htr], by rw [if_neg hlast, htr]; exact hsf⟩
  have hinj' : Function.Injective fun l => (s l).castSucc := fun x y e =>
    hinj (Fin.castSucc_injective _ e)
  refine ⟨hinj', hmem, F, fun t => (hF t).trans ?_, hpres⟩
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
  refine Eq.trans ?_ (congrFun (hg _) i).symm
  show (stdSimplex.map s _ : Fin _ → ℝ) i = (stdSimplex.map _ _ : Fin _ → ℝ) _ +
    ite _ ((stdSimplex.map _ _ : Fin _ → ℝ) _ / _) _
  rw [map_apply_of_notMem (z := Fin.last T.numVertices) _ fun l => Fin.castSucc_ne_last _,
    zero_div, ite_self, add_zero]
  by_cases hi : ∃ l, s l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [map_apply_of_injective hinj, map_apply_of_injective hinj']
  · push Not at hi
    rw [map_apply_of_notMem _ hi,
      map_apply_of_notMem _ fun l e => hi l (Fin.castSucc_injective _ e)]

include hg in
/-- A piece of a positively ordered triangle on `σ`: the centre in the place of the vertex of `σ`
that it loses. -/
theorem isPositiveOrdering_centre_new {s : Fin 3 → Fin T.numVertices}
    (h : T.IsPositiveOrdering o s) {i : Fin 3} (hi : s i ∈ σ)
    (hsub : σ ⊆ Finset.univ.image s) :
    (subdivideAt (g := g)).IsPositiveOrdering o
      (Function.update (fun l => (s l).castSucc) i (Fin.last _)) := by
  obtain ⟨hinj, hsf, F, hF, hpres⟩ := h
  have hc : (0 : ℝ) < σ.card := Nat.cast_pos.2 (by omega)
  set w := Function.update (fun l => (s l).castSucc) i (Fin.last T.numVertices) with hwdef
  have hwi : w i = Fin.last _ := Function.update_self ..
  have hw : ∀ l, l ≠ i → w l = (s l).castSucc := fun l hl => Function.update_of_ne hl ..
  have hwinj : Function.Injective w := fun x y e => by
    by_cases hx : x = i <;> by_cases hy : y = i
    · rw [hx, hy]
    · rw [hx, hwi, hw y hy] at e
      exact absurd e.symm (Fin.castSucc_ne_last _)
    · rw [hy, hwi, hw x hx] at e
      exact absurd e (Fin.castSucc_ne_last _)
    · rw [hw x hx, hw y hy] at e
      exact hinj (Fin.castSucc_injective _ e)
  have htr : ∀ z, z ∈ oldTrace (Finset.univ.image w) ↔ ∃ l, l ≠ i ∧ s l = z := fun z => by
    simp only [oldTrace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨l, by rw [hw l hl, e]⟩⟩
    rintro ⟨l, e⟩
    by_cases hl : l = i
    · rw [hl, hwi] at e
      exact absurd e.symm (Fin.castSucc_ne_last _)
    · rw [hw l hl] at e
      exact ⟨l, hl, Fin.castSucc_injective _ e⟩
  have hmem : Finset.univ.image w ∈ (centreComplex T.complex σ h2 hσ).faces := by
    refine ⟨univ_nonempty.image _, fun hs' => ?_, ?_⟩
    · obtain ⟨l, hl, e⟩ := (htr _).1 (hs' hi)
      exact hl (hinj e)
    · rw [if_pos (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hwi⟩)]
      refine T.down_closed _ hsf _ (fun z hz => ?_) ⟨s i, Finset.mem_union_right _ hi⟩
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨l, -, rfl⟩ := (htr z).1 hz
        simp
      · exact hsub hz
  let sh : Fin 3 → ℝ := fun l =>
    (if s l ∈ σ then 1 / (σ.card : ℝ) else 0) - if l = i then 1 else 0
  have hsum : sh 0 + sh 1 + sh 2 = 0 := by
    have hkey : (Finset.univ.filter fun l => s l ∈ σ).card = σ.card := by
      rw [← Finset.card_image_of_injective _ hinj]
      congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨l, hl, e⟩ => e ▸ hl, fun hz => ?_⟩
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hsub hz)
      exact ⟨l, hz, rfl⟩
    rw [← Fin.sum_univ_three]
    simp only [sh, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, hkey, nsmul_eq_mul, mul_one_div_cancel hc.ne',
      sub_self]
  obtain ⟨L, c, hdet, hLc⟩ := exists_shift_affine i sh hsum (by simp [sh, hi, hc])
  have hbary : ∀ (t : TriangulationB.openSimplex 2) l,
      planeBary t.1 l = (TriangulationB.barycentric t : Fin 3 → ℝ) l := fun t l => by
    show planeBary t.1 l = (Fin.cons (1 - ∑ i, t.1 i) fun i => t.1 i : Fin 3 → ℝ) l
    rw [Fin.sum_univ_two, sub_add_eq_sub_sub]
    fin_cases l <;> rfl
  have hpos : ∀ (t : TriangulationB.openSimplex 2) l, 0 < planeBary t.1 l := fun t l => by
    have h1 := t.2.1 0
    have h2 := t.2.1 1
    have h3 := t.2.2
    rw [Fin.sum_univ_two] at h3
    fin_cases l <;> simp [planeBary] <;> linarith
  have hmaps : ∀ t : TriangulationB.openSimplex 2, L t.1 + c ∈ TriangulationB.openSimplex 2 := by
    intro t
    have hp : ∀ l, 0 < planeBary (L t.1 + c) l := fun l => by
      have h1 := hpos t l
      have h2 := hpos t i
      have h3 : 0 < 1 / (σ.card : ℝ) := by positivity
      rw [hLc]
      simp only [sh]
      split_ifs <;> subst_vars <;> first
        | exact absurd hi (by assumption)
        | nlinarith [mul_pos h2 h3]
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    simp [planeBary] at h0 h1 h2
    refine ⟨fun l => ?_, ?_⟩
    · fin_cases l <;> simpa
    · rw [Fin.sum_univ_two]
      simp
      linarith
  let A : TriangulationB.openSimplex 2 → TriangulationB.openSimplex 2 :=
    fun t => ⟨L t.1 + c, hmaps t⟩
  have hAff : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => L y + c) x := fun x =>
    (L.differentiableAt.add_const c).mdifferentiableAt
  have hAd : ∀ t, MDifferentiableAt (𝓡 2) (𝓡 2) A t := fun t => by
    have hc : ContinuousAt A t :=
      (((L.continuous.add continuous_const).comp continuous_subtype_val).subtype_mk _).continuousAt
    have hv := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 2)
      (TriangulationB.openSimplex 2) (A t)
    have he : A =ᶠ[nhds t] fun u => hv.localInverse (L u.1 + c) :=
      (hc.eventually hv.localInverse_eventuallyEq_left).mono fun u hu => hu.symm
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (hv.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero).comp t
      ((hAff _).comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero))
  have hAo : ∀ t, ((Manifold.Orientation.euclidean 2).restrictOpens _).PreservesAt
      ((Manifold.Orientation.euclidean 2).restrictOpens _) A t :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := fun y => L y + c) (fun _ => rfl)
      hAd (fun x _ => hAff x) (fun x _ => euclidean_preservesAt_affine L hdet c x)
  refine ⟨hwinj, hmem, F ∘ A, fun t => (hF (A t)).trans ?_, fun t => ?_⟩
  · refine congrArg T.toHomeomorph (Subtype.ext (funext fun z => ?_))
    refine Eq.trans ?_ (congrFun (hg _) z).symm
    show (stdSimplex.map s _ : Fin _ → ℝ) z = (stdSimplex.map w _ : Fin _ → ℝ) _ +
      ite _ ((stdSimplex.map w _ : Fin _ → ℝ) _ / _) _
    have hm : (stdSimplex.map w (TriangulationB.barycentric t) : Fin _ → ℝ) (Fin.last _) =
        planeBary t.1 i := by
      rw [← hwi, map_apply_of_injective hwinj, hbary]
    rw [hm]
    by_cases hz : ∃ l, s l = z
    · obtain ⟨l, rfl⟩ := hz
      rw [map_apply_of_injective hinj, ← hbary]
      show planeBary (L t.1 + c) l = _
      rw [hLc]
      simp only [sh]
      by_cases hl : l = i
      · subst hl
        rw [map_apply_of_notMem _ fun l' e => ?_, if_pos hi, if_pos hi, if_pos rfl]
        · ring
        · by_cases hl' : l' = l
          · rw [hl', hwi] at e
            exact Fin.castSucc_ne_last _ e.symm
          · rw [hw l' hl'] at e
            exact hl' (hinj (Fin.castSucc_injective _ e))
      · rw [← hw l hl, map_apply_of_injective hwinj, ← hbary, if_neg hl]
        split_ifs <;> ring
    · push Not at hz
      have hzσ : z ∉ σ := fun h => by
        obtain ⟨l, -, e⟩ := Finset.mem_image.1 (hsub h)
        exact hz l e
      rw [map_apply_of_notMem _ hz, map_apply_of_notMem _ fun l' e => ?_, if_neg hzσ, add_zero]
      by_cases hl' : l' = i
      · rw [hl', hwi] at e
        exact Fin.castSucc_ne_last _ e.symm
      · rw [hw l' hl'] at e
        exact hz l' (Fin.castSucc_injective _ e)
  · refine Manifold.Orientation.PreservesAt.comp (hpres (A t)) (hAo t) ?_ (hAd t)
    by_contra hd
    obtain ⟨B, hB, -⟩ := hpres (A t)
    have h0 : B (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
      (hB _).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
    have : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := B.map_eq_zero_iff.1 h0
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) this

end Orderings

end ShortProofs.TuraevViroExtended
