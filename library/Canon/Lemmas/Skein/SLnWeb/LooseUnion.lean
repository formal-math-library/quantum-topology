/-
Unions of loose webs without common points.
-/
import Canon.Lemmas.Skein.SLnWeb.LooseWebs
import Mathlib.Data.Set.Card

/-!
# Unions of loose webs

Two loose webs without common points, with different heights of end points on each wall, together
form a loose web.

## Main results

* `Skein.IsLooseWebParam.append_of_disjoint`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [IsManifold I ∞ S] in
/-- The points of a circle are points of the web. -/
theorem circle_proj_mem (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (i : Fin nC) (t : ℝ) :
    (c i t).proj ∈ Sigma.fst '' webFrames c e :=
  ⟨_, .inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

omit [IsManifold I ∞ S] in
/-- The points of an edge are points of the web. -/
theorem edge_proj_mem (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (j : Fin nE) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (e j t).proj ∈ Sigma.fst '' webFrames c e :=
  ⟨_, .inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

omit [IsManifold I ∞ S] in
/-- The ends of edges are points of the web. -/
theorem endFrame_proj_mem (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : Fin nE × Bool) :
    (endFrame e x).proj ∈ Sigma.fst '' webFrames c e :=
  edge_proj_mem c e x.1 (by cases x.2 <;> simp [endTime])

omit [IsManifold I ∞ S] in
/-- An end of the first of two appended families of edges. -/
theorem endFrame_append_left (i : Fin nE) (b : Bool) :
    endFrame (Fin.append e e') (Fin.castAdd nE' i, b) = endFrame e (i, b) := by
  simp [endFrame]

omit [IsManifold I ∞ S] in
/-- An end of the second of two appended families of edges. -/
theorem endFrame_append_right (i : Fin nE') (b : Bool) :
    endFrame (Fin.append e e') (Fin.natAdd nE i, b) = endFrame e' (i, b) := by
  simp [endFrame]

/-- **Two loose webs without common points**, with different heights at their end points on one
wall, together form a loose web. -/
theorem IsLooseWebParam.append_of_disjoint (h : IsLooseWebParam n c e)
    (h' : IsLooseWebParam n c' e')
    (hdis : Disjoint (Sigma.fst '' webFrames c e) (Sigma.fst '' webFrames c' e'))
    (hwall : ∀ x y, (endFrame e x).proj.1 ∈ I.boundary S →
      (endFrame e' y).proj.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame e' y).proj.1 →
      (endFrame e x).proj.2 ≠ (endFrame e' y).proj.2) :
    IsLooseWebParam n (Fin.append c c') (Fin.append e e') := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := h
  obtain ⟨hc', he', hcc', hce', hee', hbd', hht', hv'⟩ := h'
  have mc := circle_proj_mem c e
  have me := fun j {t} => edge_proj_mem c e j (t := t)
  have mc' := circle_proj_mem c' e'
  have me' := fun j {t} => edge_proj_mem c' e' j (t := t)
  have sep : ∀ {p q : S × ℝ}, p ∈ Sigma.fst '' webFrames c e →
      q ∈ Sigma.fst '' webFrames c' e' → p ≠ q :=
    fun hp hq hpq => disjoint_left.1 hdis hp (hpq ▸ hq)
  have hlf : ∀ i b, endFraming (Fin.append e e') (Fin.castAdd nE' i, b) = endFraming e (i, b) :=
    fun i b => congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      (endFrame_append_left i b)
  have hrf : ∀ i b, endFraming (Fin.append e e') (Fin.natAdd nE i, b) = endFraming e' (i, b) :=
    fun i b => congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      (endFrame_append_right i b)
  refine ⟨fun i => ?_, fun j => ?_, fun i i' t t' hii => ?_, fun i j t t' ht' => ?_,
    fun j j' t ht t' ht' hjj => ?_, fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hc i
    · simpa using hc' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using he i
    · simpa using he' i
  · revert hii
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i' <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro hii
    · obtain ⟨rfl, hk⟩ := hcc i i' t t' hii
      exact ⟨rfl, hk⟩
    · exact absurd hii (sep (mc _ _) (mc' _ _))
    · exact absurd hii ((sep (mc _ _) (mc' _ _)).symm)
    · obtain ⟨rfl, hk⟩ := hcc' i i' t t' hii
      exact ⟨rfl, hk⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hce i j t t' ht'
    · exact sep (mc _ _) (me' _ ht')
    · exact (sep (me _ ht') (mc' _ _)).symm
    · exact hce' i j t t' ht'
  · revert hjj
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j' <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro hjj
    · exact (hee j j' t ht t' ht' hjj).imp_left fun h => ⟨congrArg _ h.1, h.2⟩
    · exact absurd hjj (sep (me _ ht) (me' _ ht'))
    · exact absurd hjj (sep (me _ ht') (me' _ ht)).symm
    · exact (hee' j j' t ht t' ht' hjj).imp_left fun h => ⟨congrArg _ h.1, h.2⟩
  · obtain ⟨j, b⟩ := x
    revert hx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hx
    · simpa only [hlf] using hbd (j, b) (by rwa [endFrame_append_left] at hx)
    · simpa only [hrf] using hbd' (j, b) (by rwa [endFrame_append_right] at hx)
  · obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    revert hx hy h1 h2
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j' <;>
      simp only [endFrame_append_left, endFrame_append_right] <;> intro hx hy h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hht (j, b) (j', b') hx hy h1 h2)
      rfl
    · exact absurd h2 (hwall (j, b) (j', b') hx hy h1)
    · exact absurd h2 (hwall (j', b') (j, b) hy hx h1.symm).symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hht' (j, b) (j', b') hx hy h1 h2)
      rfl
  · obtain ⟨j, b⟩ := x
    revert hx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hx
    · rw [endFrame_append_left] at hx ⊢
      obtain ⟨hcard, hall⟩ := hv (j, b) hx
      have hset : {y | (endFrame (Fin.append e e') y).proj = (endFrame e (j, b)).proj} =
          Prod.map (Fin.castAdd nE') id ''
            {y | (endFrame e y).proj = (endFrame e (j, b)).proj} := by
        ext ⟨i, b'⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [endFrame_append_left, Fin.castAdd_inj]
        · simp only [mem_ofPred_eq, endFrame_append_right, mem_image, Prod.map, Prod.exists, id,
            Prod.mk.injEq]
          refine ⟨fun h => absurd h.symm (sep (endFrame_proj_mem c e _)
            (endFrame_proj_mem c' e' _)), ?_⟩
          rintro ⟨a, c, -, h, -⟩
          exact absurd (congrArg Fin.val h) (by simp; omega)
      refine ⟨by rw [hset, ncard_image_of_injective _
        ((Fin.castAdd_injective _ _).prodMap Function.injective_id), hcard], ?_⟩
      rintro ⟨i, b'⟩ hy
      revert hy
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro hy
      · rw [endFrame_append_left] at hy ⊢
        exact hall (i, b') hy
      · rw [endFrame_append_right] at hy
        exact absurd hy.symm (sep (endFrame_proj_mem c e _) (endFrame_proj_mem c' e' _))
    · rw [endFrame_append_right] at hx ⊢
      obtain ⟨hcard, hall⟩ := hv' (j, b) hx
      have hset : {y | (endFrame (Fin.append e e') y).proj = (endFrame e' (j, b)).proj} =
          Prod.map (Fin.natAdd nE) id ''
            {y | (endFrame e' y).proj = (endFrame e' (j, b)).proj} := by
        ext ⟨i, b'⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [mem_ofPred_eq, endFrame_append_left, mem_image, Prod.map, Prod.exists, id,
            Prod.mk.injEq]
          refine ⟨fun h => absurd h (sep (endFrame_proj_mem c e _) (endFrame_proj_mem c' e' _)), ?_⟩
          rintro ⟨a, c, -, h, -⟩
          exact absurd (congrArg Fin.val h) (by simp; omega)
        · simp [endFrame_append_right]
      refine ⟨by rw [hset, ncard_image_of_injective _
        ((Fin.natAdd_injective _ _).prodMap Function.injective_id), hcard], ?_⟩
      rintro ⟨i, b'⟩ hy
      revert hy
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro hy
      · rw [endFrame_append_left] at hy
        exact absurd hy (sep (endFrame_proj_mem c e _) (endFrame_proj_mem c' e' _))
      · rw [endFrame_append_right] at hy ⊢
        exact hall (i, b') hy

end Skein

end
