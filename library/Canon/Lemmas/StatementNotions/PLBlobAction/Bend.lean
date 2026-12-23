/-
A bent homeomorphism of the interval.
-/
import Canon.Lemmas.StatementNotions.PLBlobComplex.OwnLabels
import Canon.Lemmas.StatementNotions.PLBlobs.Functions
import Canon.Lemmas.StatementNotions.PLPolytope.Cone
import Canon.StatementNotions.PLBlobMaps
import Canon.StatementNotions.PLHomeoGroup

/-!
# Bending the interval

The interval has a homeomorphism that fixes the ends and differs from its inverse.  It moves blobs.

## Main definitions

* `PLBlob.interval.bend`: the homeomorphism `t ↦ max (t / 2) (2 t - 1)`.

## Main results

* `PLBlob.interval.exists_isImage_bend`: the homeomorphism takes a blob diagram to a different one,
  even when there is only one field.
-/

open Function Set

noncomputable section

namespace PLBlob.interval

open DefectTQFT (IsPiecewiseAffine)

/-- The homeomorphism `t ↦ max (t / 2) (2 t - 1)` of the interval. -/
def bend : interval.Homeo interval :=
  have h : IsPiecewiseAffine fun x : Fin 1 → ℝ => x 0 := IsPiecewiseAffine.id.apply 0
  have hx {x : Fin 1 → ℝ} (hx : x ∈ cube 1) : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨hx.1 0, hx.2 0⟩
  have mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (fun _ => t) ∈ cube 1 := ⟨fun _ => h0, fun _ => h1⟩
  PLHomeo.ofPiecewiseAffine (P := cube 1) (Q := cube 1)
    (f := fun x _ => max (2⁻¹ * x 0) (2 * x 0 - 1))
    (g := fun x _ => min (2 * x 0) (2⁻¹ * x 0 + 2⁻¹))
    (.pi fun _ => (h.const_mul 2⁻¹).max ((h.const_mul 2).sub (.const 1)))
    (.pi fun _ => (h.const_mul 2).min ((h.const_mul 2⁻¹).add (.const 2⁻¹)))
    (fun x h => mem (le_max_of_le_left (by linarith [hx h]))
      (max_le (by linarith [hx h]) (by linarith [hx h])))
    (fun x h => mem (le_min (by linarith [hx h]) (by linarith [hx h]))
      (min_le_of_right_le (by linarith [hx h])))
    (fun x _ => funext <| Fin.forall_fin_one.2 <| by
      rcases le_total (2⁻¹ * x 0) (2 * x 0 - 1) with h | h
      · simp only [max_eq_right h]
        rw [min_eq_right (by linarith)]
        ring
      · simp only [max_eq_left h]
        rw [min_eq_left (by linarith)]
        ring)
    (fun x _ => funext <| Fin.forall_fin_one.2 <| by
      rcases le_total (2 * x 0) (2⁻¹ * x 0 + 2⁻¹) with h | h
      · simp only [min_eq_left h]
        rw [max_eq_left (by linarith)]
        ring
      · simp only [min_eq_right h]
        rw [max_eq_right (by linarith)]
        ring)

theorem coord_bend (x : interval) : coord (bend x) = max (2⁻¹ * coord x) (2 * coord x - 1) := rfl

/-- The ends are fixed. -/
theorem bend_mem : bend ∈ fixingSubgroup (PLHomeo interval.carrier interval.carrier)
    (Subtype.val ⁻¹' interval.boundary.carrier : Set interval.carrier) := fun x => ext <| by
  have h : coord x = 0 ∨ coord x = 1 := (mem_range_incl_iff _).1 ⟨⟨_, x.2⟩, rfl⟩
  refine (coord_bend x).trans ?_
  rcases h with h | h <;>
  · rw [h]
    norm_num

/-- The lower half is a blob that is moved. -/
theorem exists_ne_of_bend : ∃ (b b' : Blob interval) (e : b.ball.Homeo b'.ball),
    b'.map ∘ e = bend ∘ b.map ∧ b ≠ b' := by
  obtain ⟨_, _, -, -, h⟩ := exists_isCover_halves
  obtain ⟨b, k, hb⟩ := Blob.exists_of_isPart (p := lowerHalf) ⟨.refl _⟩
    (h.isDecomposition.isPart true)
  obtain ⟨b', hb'⟩ : ∃ b', Blob.push (isPart_homeo bend) b = b' := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (Blob.push_eq_iff _).1 hb'
  refine ⟨b, b', e, he, ?_⟩
  rintro rfl
  obtain ⟨t, ht⟩ := EquivLike.surjective e (k.symm (mk 1 (by norm_num)))
  have h1 := congrArg coord (congrFun he t)
  rw [comp_apply, ht, ← hb, comp_apply, k.apply_symm_apply, coord_lowerHalf, coord_mk, comp_apply,
    coord_bend, comp_apply, coord_lowerHalf] at h1
  have h2 := (coord_mem (k t)).2
  exact (max_lt (by linarith) (by linarith)).ne' h1

open LocalRelations SignedTuples in
/-- When there is only one field, a blob diagram is still taken to a different one. -/
theorem exists_isImage_bend : ∃ (B B' : Fin 1 ↪ Blob interval)
    (x : (functions 1 Unit).Field interval)
    (v : ∀ b : Blob interval, (functions 1 Unit).Field b.ball →₀ ℚ),
    (all (functions 1 Unit) ℚ).IsDiagram univ (entries B) x v ∧
      (functions 1 Unit).IsImage bend B v B' v ∧
        (all (functions 1 Unit) ℚ).chain univ B x v ≠
          (all (functions 1 Unit) ℚ).chain univ B' ((functions 1 Unit).map bend x) v := by
  obtain ⟨b, b', e, he, hb⟩ := exists_ne_of_bend
  let one (b : Blob interval) : Fin 1 ↪ Blob interval := ⟨fun _ => b, injective_of_subsingleton _⟩
  let x : (functions 1 Unit).Field interval := ⟨default, le_rfl⟩
  have hS {X : Manifold 1} (x y : (functions 1 Unit).Field X) : x = y :=
    Subsingleton.elim (α := {_f : X → Unit // 1 ≤ 1}) x y
  have hx : (functions 1 Unit).IsCut (entries (one b)) x :=
    isCut_functions (b := b) (by simp [one, entries]) x
  exact ⟨one b, one b', x, ownLabels ℚ x, isDiagram_all hx (mem_univ _), fun _ => ⟨e, he,
    (Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) (hS _ _))).symm⟩,
    fun h => ownChain_ne_zero hx (gen_eq_zero_of_entries_ne
      (fun h => hb (by simpa [one, entries] using h)) h)⟩

end PLBlob.interval

end
