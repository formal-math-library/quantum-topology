import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeChange
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero
import Canon.Other.Proofs.Lemmas.TQFT.Extended.RoundSphere
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldEmbedding
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Objects of the bordisms in one direction are paths away from thickenings

The slice of an object at the midpoint of its interval is a closed manifold. Pulling the object
back along the times contracted towards the midpoint gives a path from it to the thickening of
that manifold.

## Main definitions

* `Canon.Bordism.BordismFamilyOfDim.contraction`: the path.

## Main results

* `Canon.Bordism.exists_edge_isThickening`.
-/

open CategoryTheory Simplicial Opposite Set
open scoped Manifold ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace Canon.Bordism

namespace BordismFamilyOfDim

variable {d : ℕ} {k₁ : Fin 1 → ℕ} (v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0)

/-- The midpoint of the interval of an object. -/
noncomputable def midTime : ℝ :=
  ((v.intervals 0).lo 0 default + (v.intervals 0).hi (Fin.last (k₁ 0)) default) / 2

/-- The midpoint lies inside the interval. -/
theorem midTime_mem :
    midTime v ∈
      Ioo ((v.intervals 0).lo 0 default) ((v.intervals 0).hi (Fin.last (k₁ 0)) default) := by
  have := ((v.intervals 0).lo_lt_hi 0 default).trans_le
    ((v.intervals 0).monotone_hi default (Fin.zero_le (Fin.last (k₁ 0))))
  unfold midTime
  constructor <;> linarith

/-- Times drawn towards the midpoint by the factor `c`. -/
noncomputable def drawnTime (c t : ℝ) : ℝ := midTime v + c * (t - midTime v)

/-- Times drawn towards the midpoint stay inside the interval. -/
theorem drawnTime_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo ((v.intervals 0).lo 0 default) ((v.intervals 0).hi (Fin.last (k₁ 0)) default)) :
    drawnTime v c t ∈
      Ioo ((v.intervals 0).lo 0 default) ((v.intervals 0).hi (Fin.last (k₁ 0)) default) := by
  have h := (convex_Ioo _ _) (midTime_mem v) ht (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)
  simp only [smul_eq_mul] at h
  convert h using 1
  unfold drawnTime
  ring

/-- The box of an object consists of the times inside its interval. -/
theorem mem_box_iff {p : Point 1 0} {s : TopologicalSimplex 0} : timeParam p ∈ v.intervals.box ↔
    p.1.2 0 ∈ Ioo ((v.intervals 0).lo 0 s) ((v.intervals 0).hi (Fin.last (k₁ 0)) s) := by
  obtain ⟨e, t⟩ := p
  obtain rfl : t = s := Subsingleton.elim _ _
  exact ⟨fun h ↦ h 0, fun h i ↦ by rwa [Subsingleton.elim i 0]⟩

/-- The grid of the path: constant. -/
noncomputable def contractionGrid : IntervalGrid k₁ 1 :=
  v.intervals.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌)

/-- The box of the constant path consists of the times inside the interval. -/
theorem mem_contractionGrid_box {p : Point 1 1} : timeParam p ∈ (contractionGrid v).box ↔
    p.1.2 0 ∈
      Ioo ((v.intervals 0).lo 0 default) ((v.intervals 0).hi (Fin.last (k₁ 0)) default) := by
  have h : timeParam p ∈ (contractionGrid v).box ↔
      timeParam ((p.1, default) : Point 1 0) ∈ v.intervals.box := by
    refine forall_congr' fun i ↦ ?_
    show p.1.2 i ∈ Ioo ((v.intervals i).lo 0 (TopologicalSimplex.map _ p.2))
      ((v.intervals i).hi (Fin.last (k₁ i)) (TopologicalSimplex.map _ p.2)) ↔ _
    rw [Subsingleton.elim (TopologicalSimplex.map _ p.2) (default : TopologicalSimplex 0)]
    rfl
  exact h.trans (mem_box_iff v)

/-- The point of the object lying under a point of the path. -/
noncomputable def drawnPoint (p : Point 1 1) : Point 1 0 :=
  ((p.1.1, fun _ ↦ drawnTime v (p.2.1 0) (p.1.2 0)), default)

/-- The point under a point of the path depends continuously on it. -/
theorem continuous_drawnPoint : Continuous (drawnPoint v) := by
  have : Continuous fun p : Point 1 1 ↦ (p.2.1 0 : ℝ) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  unfold drawnPoint drawnTime
  fun_prop

/-- The point under a point of the path lies in the box of the object. -/
theorem timeParam_drawnPoint_mem {p : Point 1 1}
    (hp : timeParam p ∈ (contractionGrid v).box) : timeParam (drawnPoint v p) ∈ v.intervals.box :=
  (mem_box_iff v).2 (drawnTime_mem v ⟨p.2.2.1 0, stdSimplex.le_one p.2 0⟩
    ((mem_contractionGrid_box v).1 hp))

/-- The set of the path. -/
def contractionSet : Set (Point 1 1) :=
  {p | timeParam p ∈ (contractionGrid v).box ∧ drawnPoint v p ∈ v.part 0}

/-- The time moves along an object everywhere. -/
theorem exists_tangent_time (hk : k₁ 0 = 0) {N : ℕ} (hN : ∀ p ∈ v.part 0, ∀ j, N ≤ j → p.1.1 j = 0)
    (q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex 0)
    (hq : inclPoint N q ∈ v.part 0) :
    ∃ e ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' v.part 0} q.1),
      e.2 0 ≠ 0 := by
  have ht := (mem_box_iff v (s := default)).1 ((v.isBordismFamily 0).mem_box _ hq)
  obtain ⟨e, he, he'⟩ := (v.isBordismFamily 0).submersive _ hq 0 0
    (by rw [Subsingleton.elim (inclPoint N q).2 (default : TopologicalSimplex 0)]
        rw [show Fin.last (k₁ 0) = 0 from Fin.ext hk] at ht
        exact Ioo_subset_Icc_self ht) fun _ ↦ 1
  rw [verticalTangent_inclPoint hN] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact ⟨e₀, he₀, fun h ↦ zero_ne_one (h.symm.trans (he' 0 le_rfl))⟩

/-- The path is a family of bordisms. -/
theorem isBordismFamilyOfDim_contraction (hk : k₁ 0 = 0) :
    IsBordismFamilyOfDim (d + 1) (contractionGrid v) (contractionSet v) := by
  have hclosed : ∀ p ∈ closure (contractionSet v),
      timeParam p ∈ (contractionGrid v).box → p ∈ contractionSet v := fun p hp hb ↦
    ⟨hb, (v.isBordismFamily 0).isClosed _
      (map_mem_closure (continuous_drawnPoint v) hp fun q hq ↦ hq.2)
      (timeParam_drawnPoint_mem v hb)⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 1 1 ↦ p.1.1) '' contractionSet v) :=
    (v.isBordismFamily 0).bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
  obtain ⟨N, hN, hfam⟩ := (v.isBordismFamily 0).exists_chart
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let f : ℝ × TopologicalSimplex 1 → ℝ := fun x ↦ drawnTime v (x.2.1 0) x.1
  have hf : IsSmoothAlongFibres f univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ drawnTime v x.2 x.1)
      (by unfold drawnTime; fun_prop) (φ := fun s : TopologicalSimplex 1 ↦ s.1 0)
      ((continuous_apply 0).comp continuous_subtype_val) univ
  obtain ⟨hfib, htan⟩ := hfam.timeChange τ (u := (0, fun _ ↦ 1)) rfl
    (fun q hq ↦ exists_tangent_time v hk hN q hq) hf
    (g := fun _ ↦ (default : TopologicalSimplex 0)) continuous_const
    (V := (fun q ↦ timeParam (inclPoint N q)) ⁻¹' (contractionGrid v).box)
    ((contractionGrid v).isOpen_box.preimage
      (continuous_timeParam.comp (continuous_inclPoint N)))
  have heq : (fun q ↦ timeParam (inclPoint N q)) ⁻¹' (contractionGrid v).box ∩
      (fun q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex 1 ↦
        (q.1 + (f (τ q.1, q.2) - τ q.1) • ((0, fun _ ↦ 1) : (Fin N → ℝ) × (Fin 1 → ℝ)),
          (default : TopologicalSimplex 0))) ⁻¹' (inclPoint N ⁻¹' v.part 0) =
      inclPoint N ⁻¹' contractionSet v := by
    ext q
    refine and_congr_right fun _ ↦ Eq.to_iff (congrArg (fun p ↦ p ∈ v.part 0) ?_)
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)) rfl
    · simp [inclPoint, drawnPoint]
    · rw [Subsingleton.elim i 0]
      simp [inclPoint, drawnPoint, τ, f]
  rw [heq] at hfib htan
  have hsN : ∀ p ∈ contractionSet v, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ hN _ hp.2
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ⟨N, hsN, hfib⟩)
      (isClosed := hclosed)
      (proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb)
      (bounded := hbdd)
      (submersive := fun p hp i j _ w ↦ ?_)
  obtain ⟨q, rfl⟩ := exists_inclPoint (hsN p hp)
  obtain ⟨e, he, he0⟩ := htan q hp
  rw [verticalTangent_inclPoint hsN]
  refine ⟨inclLinear 1 N ((w 0 / e.2 0) • e),
    Submodule.mem_map_of_mem (Submodule.smul_mem _ _ he), fun k _ ↦ ?_⟩
  rw [Subsingleton.elim k 0]
  show w 0 / e.2 0 * e.2 0 = w 0
  exact div_mul_cancel₀ _ he0

/-- The path from an object to the product of its slice at the midpoint with the interval. -/
noncomputable def contraction (hk : k₁ 0 = 0) : BordismFamilyOfDim (d + 1) 1 1 k₁ 1 where
  intervals := contractionGrid v
  part _ := contractionSet v
  isBordismFamily _ := isBordismFamilyOfDim_contraction v hk
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- An end of the path. -/
theorem mem_part_reindex_contraction (hk : k₁ 0 = 0) (i : Fin 2) {β : Fin 1} {p : Point 1 0} :
    p ∈ ((contraction v hk).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).part β ↔
      p.1.2 0 ∈ Ioo ((v.intervals 0).lo 0 default) ((v.intervals 0).hi (Fin.last (k₁ 0)) default) ∧
        ((p.1.1, fun _ ↦ drawnTime v (if i = 1 then 1 else 0) (p.1.2 0)),
          (default : TopologicalSimplex 0)) ∈ v.part 0 := by
  refine ((contraction v hk).mem_reindex_part_iff _).trans ?_
  refine and_congr (mem_contractionGrid_box v) (Eq.to_iff (congrArg (fun x ↦ x ∈ v.part 0) ?_))
  show ((p.1.1, fun _ ↦ drawnTime v ((TopologicalSimplex.map (SimplexCategory.δ i) p.2).1 0)
    (p.1.2 0)), (default : TopologicalSimplex 0)) = _
  rw [TopologicalSimplex.map_δ_apply]
  have h₀ : p.2.1 0 = 1 := by simpa using p.2.2.2
  fin_cases i <;> simp [h₀, Fin.insertNth, Fin.succAboveCases]

/-- Both ends of the path have the grid of the object. -/
theorem intervals_reindex_contraction (hk : k₁ 0 = 0) (i : Fin 2) :
    ((contraction v hk).reindex some (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).intervals = v.intervals := by
  show (contractionGrid v).reindex _ _ = _
  rw [contractionGrid, IntervalGrid.reindex_reindex,
    show (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
      SimplexCategory.hom_zero_zero _]
  exact v.intervals.reindex_id

/-- The path begins at the object. -/
theorem reindex_contraction_one (hk : k₁ 0 = 0) :
    (contraction v hk).reindex some (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) = v := by
  refine BordismFamilyOfDim.ext (intervals_reindex_contraction v hk 1) (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  ext p
  rw [mem_part_reindex_contraction v hk]
  have hp : ((p.1.1, fun _ : Fin 1 ↦ drawnTime v (if (1 : Fin 2) = 1 then 1 else 0) (p.1.2 0)),
      (default : TopologicalSimplex 0)) = p := by
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) (Subsingleton.elim _ _)
    rw [Subsingleton.elim i 0]
    simp [drawnTime]
  rw [hp]
  exact and_iff_right_of_imp fun h ↦ (mem_box_iff v).1 ((v.isBordismFamily 0).mem_box _ h)

/-- The path ends at the thickening of a closed manifold. -/
theorem exists_isThickening_contraction (hk : k₁ 0 = 0) :
    ∃ (M : ClosedManifold d) (e : M.carrier → ℕ → ℝ),
      IsThickening ((contraction v hk).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) M e := by
  obtain ⟨N, hN, hfam⟩ := (v.isBordismFamily 0).exists_chart
  let m : Fin 1 → ℝ := fun _ ↦ midTime v
  let K : Set (Fin N → ℝ) :=
    {x | ((x, m), (default : TopologicalSimplex 0)) ∈ inclPoint N ⁻¹' v.part 0}
  have hK : IsSubmanifold d K := hfam.isSubmanifold_slice m default fun x hx ↦
    exists_tangent_time v hk hN ((x, m), default) hx
  have hbox : ((m, default) : (Fin 1 → ℝ) × TopologicalSimplex 0) ∈ v.intervals.box :=
    (mem_box_iff v (p := ((fun _ ↦ 0, m), default))).2 (midTime_mem v)
  have hKc : IsCompact K := by
    have h := ((v.isBordismFamily 0).proper _ isCompact_singleton
      (singleton_subset_iff.2 hbox)).image (f := fun p : Point 1 0 ↦ fun j : Fin N ↦ p.1.1 j)
        (by fun_prop)
    convert h using 1
    ext x
    constructor
    · exact fun hx ↦ ⟨inclPoint N ((x, m), default), ⟨hx, rfl⟩,
        funext fun j ↦ by simp [inclPoint]⟩
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
      have ht : timeParam (inclPoint N q) = (m, default) := hp'
      have hq : q = (((fun j : Fin N ↦ (inclPoint N q).1.1 j), m), default) :=
        Prod.ext (Prod.ext (funext fun j ↦ by simp [inclPoint]) (congrArg Prod.fst ht :))
          (congrArg Prod.snd ht :)
      exact show inclPoint N _ ∈ v.part 0 from hq ▸ hp
  let X : SignedSubmanifold Unit d (Fin N → ℝ) := .ofUnique hK
  have : CompactSpace X.Space := isCompact_iff_compactSpace.1 hKc
  refine ⟨{ carrier := X.Space }, fun x ↦ extendByZero (X.incl x),
    ⟨N, fun x j hj ↦ dif_neg (by omega), ?_⟩, ?_⟩
  · show _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
      fun (x : X.Space) (j : Fin N) ↦ extendByZero (X.incl x) j
    rw [show (fun (x : X.Space) (j : Fin N) ↦ extendByZero (X.incl x) j) = X.incl from
      funext fun x ↦ funext fun j ↦ by simp [extendByZero]]
    exact X.isSmoothEmbedding_incl
  · refine Set.ext fun p ↦ (mem_part_reindex_contraction v hk 0).trans ?_
    rw [intervals_reindex_contraction v hk, mem_ofPred_eq, mem_box_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [drawnTime, if_neg (by decide : ¬ (0 : Fin 2) = 1), zero_mul, add_zero]
    constructor
    · intro hp
      refine ⟨X.point (fun j ↦ p.1.1 j) ?_, ?_⟩
      · show inclPoint N _ ∈ v.part 0
        convert hp using 1
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
        by_cases hj : j < N
        · simp [inclPoint, hj]
        · simpa [inclPoint, hj] using (hN _ hp j (not_lt.1 hj)).symm
      · funext j
        by_cases hj : j < N
        · simp [extendByZero, hj]
        · simpa [extendByZero, hj] using (hN _ hp j (not_lt.1 hj)).symm
    · rintro ⟨x, hx⟩
      have h : inclPoint N ((X.incl x, m), (default : TopologicalSimplex 0)) ∈ v.part 0 :=
        X.incl_mem x
      convert h using 1
      rw [← hx]
      rfl

end BordismFamilyOfDim

/-- Every object of the bordisms in one direction is joined by a path to the thickening of a
closed manifold. -/
theorem exists_edge_isThickening {d : ℕ}
    (v : ((((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)) :
    ∃ (w : ((((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌))
      (M : ClosedManifold d) (e : M.carrier → ℕ → ℝ),
      IsThickening w M e ∧ Nonempty (SSet.Edge v w) := by
  obtain ⟨M, e, h⟩ := BordismFamilyOfDim.exists_isThickening_contraction (d := d) v rfl
  exact ⟨_, M, e, h, ⟨SSet.Edge.mk (BordismFamilyOfDim.contraction (d := d) v rfl)
    (BordismFamilyOfDim.reindex_contraction_one v rfl) rfl⟩⟩

end Canon.Bordism
