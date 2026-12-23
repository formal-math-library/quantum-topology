/-
The relations at a wall determine the expansions of a vertex, a crossing and an arc next to it.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.SLnSkein.RelatorExamples
import Canon.Lemmas.SLnSkein.SunkWebs

/-!
# Uniqueness of expansions at a wall

For `n = 2` the relations at the wall of the thickened half-plane write a vertex next to the wall,
and a crossing next to it with two different states, in pairs of strands that end on the wall, and
give a trivial arc at the wall a value.  The coefficients are determined: no other combination of
the same webs is a relator.

## Main results

* `Skein.FramedWeb.vertex_expansion`: the coefficients of a vertex.
* `Skein.FramedWeb.crossing_expansion`: the coefficients of a crossing.
* `Skein.FramedWeb.cap_expansion`: the value of an arc.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedWeb

open WebPicture

section Move

variable {ι κ : Type} {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
  {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
  {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin 2 → Set (EuclideanHalfSpace 2 × ℝ)}
  {i j : ι} {s t t' : Fin 2 → Fin 2}

/-- In a move at the wall the ends of the webs determine those of the pictures. -/
theorem IsWallMove.inter_eq (h : IsWallMove halfPlaneOrientation W A V T)
    (hij : (W i).states = (W j).states) (k : Fin 2) :
    T i k ∩ standardHalfBall = T j k ∩ standardHalfBall := by
  obtain ⟨ψ, f, hψ, hf, hP, -, -⟩ := h
  have h1 := (hP i).2.2 k
  rw [hij, (hP j).2.2 k] at h1
  exact ((hψ.2.2.1.prodMap (strictMono_of_deriv_pos hf.2).injective.injOn).image_eq_image_iff
    inter_subset_right inter_subset_right).1 h1.symm

/-- Webs in a move at the wall with the same ends have the same states in their pictures. -/
theorem IsWallMove.eq_of_states (h : IsWallMove halfPlaneOrientation W A V T)
    (hij : (W i).states = (W j).states) (hs : T i = wallStates s) (ht : T j = wallStates t) :
    s = t :=
  wallStates_injective <| funext fun k => by
    rw [← wallStates_inter, ← wallStates_inter t, ← hs, ← ht, h.inter_eq hij]

/-- If the ends of one web in a move at the wall are two strands with the states `t`, these are the
states in its picture, and all other pictures with two ends have them at the same places. -/
theorem IsWallMove.states_eq (h : IsWallMove halfPlaneOrientation W A V T)
    (hi : (W i).states = wallStates t) (hs : T i = wallStates s) :
    t = s ∧ ∀ j (t' : Fin 2 → Fin 2), T j = wallStates t' → (W j).states = wallStates t' := by
  obtain ⟨ψ, f, -, hf, hP, hO, -⟩ := h
  have hmem : ∀ l, ∃ l', t l' = s l ∧
      Prod.map ψ f (wallPoint (strandPos 2 l)) = wallPoint (strandPos 2 l') := fun l => by
    have h1 := ((hP i).2.2 (s l)).symm.subset (mem_image_of_mem _
      ⟨hs ▸ ⟨l, rfl, rfl⟩, wallPoint_mem_halfBall l⟩)
    rw [hi] at h1
    exact h1.1
  obtain ⟨p, hp, ep⟩ := hmem 0
  obtain ⟨q, hq, eq⟩ := hmem 1
  have hlt : f (strandPos 2 0) < f (strandPos 2 1) :=
    strictMono_of_deriv_pos (fun x => hf.2 x) (by norm_num [strandPos])
  rw [show f (strandPos 2 0) = strandPos 2 p from congrArg Prod.snd ep,
    show f (strandPos 2 1) = strandPos 2 q from congrArg Prod.snd eq] at hlt
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by
    fin_cases p <;> fin_cases q <;> simp [strandPos] at hlt ⊢
    all_goals linarith
  have hfix : ∀ t' : Fin 2 → Fin 2, ∀ k, EqOn (Prod.map ψ f) id (wallStates t' k) := by
    rintro t' k p ⟨l, -, rfl⟩
    fin_cases l
    · exact ep
    · exact eq
  refine ⟨funext fun l => by fin_cases l; exacts [hp, hq], fun j t' ht => funext fun k => ?_⟩
  have hout : (W i).states k ⊆ Prod.map ψ f '' standardHalfBall := fun p hp => by
    rw [hi] at hp
    exact ⟨p, inter_eq_left.1 (wallStates_inter t k) hp, hfix t k hp⟩
  rw [← inter_union_sdiff ((W j).states k) (Prod.map ψ f '' standardHalfBall), (hP j).2.2, ht,
    (hO j i).2.2, sdiff_eq_empty.2 hout, union_empty, wallStates_inter,
    (hfix t' k).image_eq, image_id]

/-- Webs whose ends are two strands at the wall differ in no move by these ends. -/
theorem IsWallMove.not_states (h : IsWallMove halfPlaneOrientation W A V T)
    (hi : (W i).states = wallStates t) (hj : (W j).states = wallStates t') (hs : T i = wallStates s)
    (ht : T j = fun _ => ∅) : False := by
  obtain ⟨ψ, f, -, -, hP, -, -⟩ := h
  have hB := mem_image_of_mem (Prod.map ψ f) (wallPoint_mem_halfBall 0)
  have h0 := ((hP i).2.2 (s 0)).symm.subset (mem_image_of_mem _
    ⟨hs ▸ ⟨0, rfl, rfl⟩, wallPoint_mem_halfBall 0⟩)
  rw [hi] at h0
  obtain ⟨⟨l, -, hl⟩, -⟩ := h0
  have h1 := ((hP j).2.2 (t' l)).subset ⟨hj ▸ ⟨l, rfl, hl⟩, hB⟩
  rw [ht, empty_inter, image_empty] at h1
  exact h1

/-- A web with ends in its picture has ends. -/
theorem IsWallMove.states_ne (h : IsWallMove halfPlaneOrientation W A V T)
    (hs : T i = wallStates s) : (W i).states ≠ fun _ => ∅ := fun hi => by
  obtain ⟨ψ, f, -, -, hP, -, -⟩ := h
  have h0 := ((hP i).2.2 (s 0)).symm.subset (mem_image_of_mem _
    ⟨hs ▸ ⟨0, rfl, rfl⟩, wallPoint_mem_halfBall 0⟩)
  rw [hi] at h0
  exact h0.1

/-- Webs with the same vertices in their pictures have the same vertices. -/
theorem IsWallMove.vertices_eq (h : IsWallMove halfPlaneOrientation W A V T) (hV : V i = V j) :
    (W i).vertices = (W j).vertices := by
  obtain ⟨ψ, f, -, -, hP, hO, -⟩ := h
  rw [← inter_union_sdiff (W i).vertices (Prod.map ψ f '' standardHalfBall), (hP i).2.1, hV,
    (hO i j).2.1, ← (hP j).2.1, inter_union_sdiff]

/-- The coefficients in the relations that resolve a picture without ends. -/
theorem IsWallMove.apply_eq [Fintype κ] {R : Type} [CommRing R]
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
    {W : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
    {A : Option κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : Option κ → Set (EuclideanHalfSpace 2 × ℝ)} {s : κ → Fin 2 → Fin 2}
    (h : IsWallMove halfPlaneOrientation (fun i : Option κ => i.elim W₀ W) A V
      fun i => i.elim (fun _ => ∅) fun k => wallStates (s k)) (hs : Function.Injective s)
    {x : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 →₀ R} {r : κ → R}
    (hx : x = Finsupp.single W₀ 1 - ∑ k, Finsupp.single (W k) (r k)) :
    x W₀ = 1 ∧ ∀ k, x (W k) = -r k := by
  classical
  subst hx
  have hne : ∀ k, W k ≠ W₀ := fun k e => by
    have h1 := h.inter_eq (i := some k) (j := none) (congrArg states e) (s k 0)
    exact (h1.subset ⟨⟨0, rfl, rfl⟩, wallPoint_mem_halfBall 0⟩).1
  have hinj : Function.Injective W := fun k l e =>
    hs (h.eq_of_states (i := some k) (j := some l) (congrArg states e) rfl rfl)
  exact ⟨by simp [hne],
    fun k => by simp [Finsupp.single_apply, (hne k).symm, hinj.eq_iff]⟩

/-- The sum of the coefficients of the webs whose ends are two strands with the states `t`. -/
def stateSum {R : Type} [CommRing R] (t : Fin 2 → Fin 2) :
    (FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 →₀ R) →ₗ[R] R :=
  open Classical in Finsupp.linearCombination R fun W => if W.states = wallStates t then 1 else 0

/-- The coefficients in the relation of a crossing by the states of the webs, if one of these has
two strands as its ends. -/
theorem IsWallMove.stateSum_eq {R : Type} [CommRing R]
    {W : Fin 3 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
    {A : Fin 3 → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : Fin 3 → Set (EuclideanHalfSpace 2 × ℝ)} {k l : Fin 2}
    (h : IsWallMove halfPlaneOrientation W A V
      ![wallStates ![k, l], wallStates ![k, l], wallStates ![l, k]]) {m : Fin 3}
    (hm : (W m).states = wallStates s) (a b : R) (t : Fin 2 → Fin 2) :
    s = ![![k, l], ![k, l], ![l, k]] m ∧
      stateSum t (Finsupp.single (W 0) 1 - Finsupp.single (W 1) a - Finsupp.single (W 2) b) =
        (if t = ![k, l] then 1 - a else 0) - if t = ![l, k] then b else 0 := by
  have hT : ∀ m : Fin 3, (![wallStates ![k, l], wallStates ![k, l], wallStates ![l, k]] :
      Fin 3 → Fin 2 → Set (EuclideanHalfSpace 2 × ℝ)) m =
      wallStates (![![k, l], ![k, l], ![l, k]] m) := fun m => by fin_cases m <;> rfl
  obtain ⟨hs, h'⟩ := h.states_eq hm (hT m)
  refine ⟨hs, ?_⟩
  have h0 := h' 0 _ (hT 0)
  have h1 := h' 1 _ (hT 1)
  have h2 := h' 2 _ (hT 2)
  simp [stateSum, h0, h1, h2, wallStates_injective.eq_iff, eq_comm (b := t)]
  split_ifs <;> ring

end Move

/-- An expansion of the web `U` in pairs of strands into the sink involves only these webs. -/
theorem expansion_apply {R : Type} [CommRing R] {U : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
    (hU : ∀ s, sunkParallel s ≠ U) {a : (Fin 2 → Fin 2) → R}
    {y : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 →₀ R}
    (h : Finsupp.single U 1 - ∑ s, Finsupp.single (sunkParallel s) (a s) = y) :
    y U = 1 ∧ (∀ s, a s = -y (sunkParallel s)) ∧
      ∀ W, y W ≠ 0 → W = U ∨ ∃ s, W = sunkParallel s := by
  classical
  subst h
  refine ⟨by simp [hU], fun s => ?_, fun W hW => ?_⟩
  · simp [Finsupp.single_apply, (hU s).symm, sunkParallel_injective.eq_iff]
  · by_contra hne
    rw [not_or, not_exists] at hne
    exact hW (by simp [Ne.symm hne.1, fun s => Ne.symm (hne.2 s)])

/-- The expansion of a vertex is unique. -/
theorem vertex_expansion {R : Type} [CommRing R] [Nontrivial R] (v : Rˣ)
    {a : (Fin 2 → Fin 2) → R}
    (h : Finsupp.single sunkVertex 1 - ∑ s, Finsupp.single (sunkParallel s) (a s) ∈
      wallRelators 2 halfPlaneOrientation v) (t : Fin 2 → Fin 2) :
    a t = (if t = ![1, 0] then (((v ^ 5)⁻¹ : Rˣ) : R) else 0) -
      if t = ![0, 1] then ((v⁻¹ : Rˣ) : R) else 0 := by
  classical
  obtain ⟨x, hx, e⟩ : ∃ x ∈ wallRelators 2 halfPlaneOrientation v,
    Finsupp.single sunkVertex 1 - ∑ s, Finsupp.single (sunkParallel s) (a s) = x := ⟨_, h, rfl⟩
  obtain ⟨h1, ha, hs⟩ := expansion_apply (fun s => (sunkParallel_ne s).1) e
  have hst := fun s => (sunk_vertices_states s).2.2.2.1
  have hend : ∀ {W}, x W ≠ 0 → W.states ≠ (fun _ => ∅) → ∃ s, W = sunkParallel s := fun hW h0 =>
    (hs _ hW).resolve_left fun h => h0 (h ▸ (sunk_vertices_states t).2.2.2.2.2)
  have hver : ∀ s, (sunkParallel s).vertices ≠ sunkVertex.vertices := fun s hv => by
    rw [(sunk_vertices_states s).1, (sunk_vertices_states s).2.2.1] at hv
    have h6 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) = (halfPoint 6 0, 0) :=
      hv.symm.subset (mem_insert _ _)
    have h6 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 0) h6
    simp only [coe_halfPoint zero_le_one, coe_halfPoint (show (0 : ℝ) ≤ 6 by norm_num)] at h6
    norm_num at h6
  rcases hx with ((⟨b, W₀, W, hW, hx⟩ | ⟨b, i, j, W, hW, hx⟩) | ⟨b, W₀, W, hW, hx⟩) |
    ⟨b, i, j, W, hW, hx⟩
  · obtain ⟨e0, e1⟩ := hW.apply_eq (fun σ τ h => Equiv.ext fun k => by
      simpa using congrFun h (Fin.rev k)) hx
    have hσ : ∀ σ, W σ = sunkParallel fun k => σ (Fin.rev k) := fun σ => by
      obtain ⟨s, h⟩ := hend (W := W σ) (by
        rw [e1 σ, neg_ne_zero]
        exact ((v ^ (Nat.choose 2 2 * (2 * 2 + 1)))⁻¹ * (-v ^ (2 * 2)) ^
          Garside.Perm.invCount σ).ne_zero) (hW.states_ne (i := some σ) rfl)
      rw [h, (hW.states_eq (i := some σ) ((congrArg states h).trans (hst s)) rfl).1]
    have h0 : W₀ = sunkVertex := (hs _ (e0 ▸ one_ne_zero)).resolve_right fun ⟨s, h⟩ =>
      hW.not_states (i := some 1) (j := none) (hσ 1 ▸ hst _) (h ▸ hst s) rfl rfl
    have e₀ : (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)) (Fin.rev k)) = ![1, 0] := by decide
    have e₁ : (fun k : Fin 2 => Equiv.swap (0 : Fin 2) 1 (Fin.rev k)) = ![0, 1] := by decide
    have h₀ : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    have h₁ : Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
    rw [ha, hx, h0, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by
      decide, Finset.sum_pair (by decide), hσ, hσ, e₀, e₁, h₀, h₁]
    have hv : ((v⁻¹ : Rˣ) : R) ^ 5 * (v : R) ^ 4 = ((v⁻¹ : Rˣ) : R) := by
      rw [pow_succ', mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    simp [Finsupp.single_apply, (sunkParallel_ne t).1.symm, sunkParallel_injective.eq_iff, hv,
      eq_comm (a := t), sub_eq_add_neg]
  · have h0 := hW.states_ne (i := 0) (s := ![i, j]) rfl
    have h2 : W 0 ≠ sunkVertex := fun h => h0 (h ▸ (sunk_vertices_states t).2.2.2.2.2)
    have h3 : W 1 = sunkVertex := by
      by_contra h3
      simp [hx, h2, h3] at h1
    obtain ⟨s, h⟩ := hend (W := W 0) (by simp [hx, h3, h2.symm]) h0
    exact absurd (hW.vertices_eq (i := 0) (j := 1) rfl) (by rw [h, h3]; exact hver s)
  · obtain ⟨e0, e1⟩ := hW.apply_eq (fun k l h => congrFun h 0) hx
    obtain ⟨s, h⟩ := hend (W := W 0) (by simp [e1 0])
      (hW.states_ne (i := some 0) rfl)
    have h0 : W₀ = sunkVertex := (hs _ (e0 ▸ one_ne_zero)).resolve_right fun ⟨s', h'⟩ =>
      hW.not_states (i := some 0) (j := none) (h ▸ hst _) (h' ▸ hst _) rfl rfl
    exact absurd (hW.vertices_eq (i := some 0) (j := none) rfl)
      (by simpa [h, h0] using hver s)
  · have h0 : ∀ m : Fin 3, W m ≠ sunkVertex := fun m hm => by
      have h2 : (W m).states = fun _ => ∅ := hm ▸ (sunk_vertices_states t).2.2.2.2.2
      fin_cases m
      · exact hW.states_ne (i := 0) (s := ![i, j]) rfl h2
      · exact hW.states_ne (i := 1) (s := ![i, j]) rfl h2
      · exact hW.states_ne (i := 2) (s := ![j, i]) rfl h2
    simp [hx, h0] at h1

/-- The expansion of a crossing with different states is unique. -/
theorem crossing_expansion {R : Type} [CommRing R] [Nontrivial R] (v : Rˣ) {i j : Fin 2}
    (hij : i ≠ j) {c : (Fin 2 → Fin 2) → R}
    (h : Finsupp.single (sunkCrossing ![i, j]) 1 - ∑ s, Finsupp.single (sunkParallel s) (c s) ∈
      wallRelators 2 halfPlaneOrientation v) (t : Fin 2 → Fin 2) :
    c t = (if t = ![i, j] then if j < i then ((v ^ 2)⁻¹ : Rˣ) *
        (((v ^ 4 : Rˣ) : R) - (((v ^ 4)⁻¹ : Rˣ) : R)) else 0 else 0) +
      if t = ![j, i] then (((v ^ 2)⁻¹ : Rˣ) : R) else 0 := by
  classical
  obtain ⟨x, hx, e⟩ : ∃ x ∈ wallRelators 2 halfPlaneOrientation v, Finsupp.single
    (sunkCrossing ![i, j]) 1 - ∑ s, Finsupp.single (sunkParallel s) (c s) = x := ⟨_, h, rfl⟩
  obtain ⟨h1, -, hs⟩ := expansion_apply (fun s => (sunkParallel_ne s).2 _) e
  have hst := fun s => (sunk_vertices_states s).2.2.2.1
  have hst' := (sunk_vertices_states ![i, j]).2.2.2.2.1
  have hend : ∀ {W}, x W ≠ 0 → ∃ s, W.states = wallStates s := fun hW =>
    (hs _ hW).elim (fun h => ⟨_, h ▸ hst'⟩) fun ⟨s, h⟩ => ⟨s, h ▸ hst s⟩
  rcases hx with ((⟨b, W₀, W, hW, hx⟩ | ⟨b, k, l, W, hW, hx⟩) | ⟨b, W₀, W, hW, hx⟩) |
    ⟨b, k, l, W, hW, hx⟩
  · obtain ⟨e0, e1⟩ := hW.apply_eq (fun σ τ h => Equiv.ext fun k => by
      simpa using congrFun h (Fin.rev k)) hx
    obtain ⟨s, h⟩ := hend (W := W₀) (e0 ▸ one_ne_zero)
    obtain ⟨s', h'⟩ := hend (W := W 1) (by
      rw [e1, neg_ne_zero]
      exact ((v ^ (Nat.choose 2 2 * (2 * 2 + 1)))⁻¹ * (-v ^ (2 * 2)) ^
        Garside.Perm.invCount 1).ne_zero)
    exact (hW.not_states (i := some 1) (j := none) h' h rfl rfl).elim
  · have hne : W 0 ≠ W 1 := fun h => ((hW.inter_eq (congrArg states h) k).subset
      ⟨⟨0, rfl, rfl⟩, wallPoint_mem_halfBall 0⟩).1
    obtain ⟨s, h⟩ := hend (W := W 0) (by simp [hx, hne.symm])
    by_cases hkl : k = Fin.rev l
    · obtain ⟨s', h'⟩ := hend (W := W 1) (by simp [hx, hne, hkl])
      exact (hW.not_states (i := 0) (j := 1) h h' rfl rfl).elim
    · have hU : W 0 = sunkCrossing ![i, j] := by
        by_contra hU
        simp [hx, hkl, hU] at h1
      have h2 := (hW.states_eq (i := 0) (hU ▸ hst') rfl).1
      have h3 : i = k := congrFun h2 0
      have h4 : j = l := congrFun h2 1
      subst h3 h4
      exact (hkl (by fin_cases i <;> fin_cases j <;> simp at hij ⊢)).elim
  · obtain ⟨e0, e1⟩ := hW.apply_eq (fun k l h => congrFun h 0) hx
    obtain ⟨s, h⟩ := hend (W := W₀) (e0 ▸ one_ne_zero)
    obtain ⟨s', h'⟩ := hend (W := W 0) (by simp [e1 0])
    exact (hW.not_states (i := some 0) (j := none) h' h rfl rfl).elim
  · obtain ⟨m, hm⟩ : ∃ m, W m = sunkCrossing ![i, j] := by
      by_contra hm
      rw [not_exists] at hm
      simp [hx, hm] at h1
    have hs := (hW.stateSum_eq (hm ▸ hst') (0 : R) 0 0).1
    have key := (congrArg (stateSum t) (e.trans hx)).trans (hW.stateSum_eq (hm ▸ hst') _ _ t).2
    simp [stateSum, hst, hst', wallStates_injective.eq_iff, eq_comm (b := t)] at key
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : (k = i ∧ l = j) ∨ (m = 2 ∧ l = i ∧ k = j) := by
      fin_cases m
      · exact Or.inl ⟨congrFun hs.symm 0, congrFun hs.symm 1⟩
      · exact Or.inl ⟨congrFun hs.symm 0, congrFun hs.symm 1⟩
      · exact Or.inr ⟨rfl, congrFun hs.symm 0, congrFun hs.symm 1⟩
    · rw [if_neg hij] at key
      simp
      split_ifs at key ⊢ <;> linear_combination -key
    · have h2 : ∀ m : Fin 3, (![wallStates ![k, l], wallStates ![k, l], wallStates ![l, k]] :
          Fin 3 → Fin 2 → Set _) m = wallStates ![k, l] → W m ≠ sunkCrossing ![l, k] :=
        fun m h h' => hij <| congrFun (hW.eq_of_states (congrArg states (h'.trans hm.symm)) h rfl) 1
      simp [hx, hm, h2 0 rfl, h2 1 rfl, hij.symm] at h1
      have h3 : ((v⁻¹ : Rˣ) : R) ^ 2 = -1 := by linear_combination -h1
      have h4 : ((v⁻¹ : Rˣ) : R) ^ 4 = 1 := by
        linear_combination (((v⁻¹ : Rˣ) : R) ^ 2 - 1) * h3
      have h5 : (v : R) ^ 4 * ((v⁻¹ : Rˣ) : R) ^ 4 = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [h4, mul_one] at h5
      simp [h3, h4, h5, hij.symm] at key ⊢
      split_ifs at key ⊢ <;> linear_combination -key

/-- The value of a trivial arc at the wall is unique. -/
theorem cap_expansion {R : Type} [CommRing R] [Nontrivial R] (v : Rˣ) {i j : Fin 2} {d : R}
    (h : Finsupp.single (capWeb i j) 1 - Finsupp.single ∅ d ∈
      wallRelators 2 halfPlaneOrientation v) :
    d = if i = Fin.rev j then (arcConstant 2 v i : R) else 0 := by
  classical
  obtain ⟨x, hx, e⟩ : ∃ x ∈ wallRelators 2 halfPlaneOrientation v,
    Finsupp.single (capWeb i j) 1 - Finsupp.single ∅ d = x := ⟨_, h, rfl⟩
  have hst := states_capWeb i j
  have hne : capWeb i j ≠ ∅ := fun h => by
    have h1 : wallPoint (strandPos 2 0) ∈ (capWeb i j).states i := hst ▸ ⟨0, rfl, rfl⟩
    rw [h] at h1
    exact h1
  have h1 : x (capWeb i j) = 1 := by simp [← e, hne.symm]
  have hd : d = -x ∅ := by simp [← e, hne]
  have hend : ∀ {W}, x W ≠ 0 → W.states ≠ (fun _ => ∅) → W = capWeb i j := fun {W} hW h0 => by
    by_contra hne'
    have h2 : W ≠ ∅ := fun h => h0 (h ▸ rfl)
    exact hW (by simp [← e, Ne.symm hne', h2.symm])
  rcases hx with ((⟨b, W₀, W, hW, hx⟩ | ⟨b, k, l, W, hW, hx⟩) | ⟨b, W₀, W, hW, hx⟩) |
    ⟨b, k, l, W, hW, hx⟩
  · obtain ⟨-, e1⟩ := hW.apply_eq (fun σ τ h => Equiv.ext fun k => by
      simpa using congrFun h (Fin.rev k)) hx
    have key : ∀ σ : Equiv.Perm (Fin 2), ![i, j] = fun k => σ (Fin.rev k) := fun σ => by
      have hσ := hend (W := W σ) (by
        rw [e1 σ, neg_ne_zero]
        exact ((v ^ (Nat.choose 2 2 * (2 * 2 + 1)))⁻¹ * (-v ^ (2 * 2)) ^
          Garside.Perm.invCount σ).ne_zero) (hW.states_ne (i := some σ) rfl)
      exact (hW.states_eq (i := some σ) ((congrArg states hσ).trans hst) rfl).1
    exact absurd (congrFun ((key 1).symm.trans (key (Equiv.swap 0 1))) 0) (by decide)
  · have h3 : W 0 ≠ W 1 := fun h => ((hW.inter_eq (congrArg states h) k).subset
      ⟨⟨0, rfl, rfl⟩, wallPoint_mem_halfBall 0⟩).1
    have h4 : W 0 = capWeb i j := hend (by simp [hx, h3.symm]) (hW.states_ne (i := 0) rfl)
    have h5 := (hW.states_eq (i := 0) ((congrArg states h4).trans hst) rfl).1
    obtain rfl : i = k := congrFun h5 0
    obtain rfl : j = l := congrFun h5 1
    by_cases hij : i = Fin.rev j
    · have h6 : W 1 = ∅ := by
        by_contra h6
        have h7 : x (W 1) = 0 := by simp [← e, Ne.symm h6, h4 ▸ h3]
        simp [hx, h3, hij] at h7
      rw [hd, hx, h4, h6]
      simp [hne]
    · rw [hd, hx, h4, if_neg hij]
      simp [hne]
  · obtain ⟨-, e1⟩ := hW.apply_eq (fun k l h => congrFun h 0) hx
    have key : ∀ k : Fin 2, ![i, j] = ![k, Fin.rev k] := fun k => by
      have hk := hend (W := W k) (by simp [e1 k]) (hW.states_ne (i := some k) rfl)
      exact (hW.states_eq (i := some k) ((congrArg states hk).trans hst) rfl).1
    exact absurd (congrFun ((key 0).symm.trans (key 1)) 0) (by decide)
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, W m = capWeb i j := by
      by_contra hm
      rw [not_exists] at hm
      simp [hx, hm] at h1
    have h0 : ∀ t : Fin 2 → Fin 2, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2).states ≠
        wallStates t := fun t h => by
      have h2 : wallPoint (strandPos 2 0) ∈ wallStates t (t 0) := ⟨0, rfl, rfl⟩
      rw [← h] at h2
      exact h2
    have hs := (hW.stateSum_eq (hm ▸ hst) (0 : R) 0 0).1
    have key := fun t => (congrArg (stateSum t) (e.trans hx)).trans
      (hW.stateSum_eq (hm ▸ hst) _ _ t).2
    simp [stateSum, hst, h0, wallStates_injective.eq_iff] at key
    have hv : (v : R) ^ 4 * ((v⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    by_cases hkl : k = l
    · subst hkl
      have h2 : ![i, j] = ![k, k] := by fin_cases m <;> exact hs
      have h3 := key ![k, k]
      rw [if_pos h2] at h3
      simp at h3
      exact (v⁻¹ ^ 2 * v ^ 4).ne_zero (by push_cast; linear_combination h3)
    · have h2 : ![k, l] ≠ ![l, k] := fun h => hkl (congrFun h 0)
      have h3 := key ![l, k]
      have h4 := key ![k, l]
      simp only [if_neg h2, if_neg h2.symm, if_neg hkl, if_true] at h3 h4
      by_cases h5 : ![i, j] = ![l, k]
      · rw [if_pos h5] at h3
        rw [if_neg (h5 ▸ h2.symm)] at h4
        have h6 : ((v⁻¹ : Rˣ) : R) ^ 2 = -1 := by linear_combination h3
        have h7 : ((v⁻¹ : Rˣ) : R) ^ 4 = 1 := by
          linear_combination (((v⁻¹ : Rˣ) : R) ^ 2 - 1) * h6
        rw [h7, mul_one] at hv
        simp [h7, hv] at h4
      · rw [if_neg h5] at h3
        exact (v⁻¹ ^ 2).ne_zero (by simpa using h3.symm)

end Skein.FramedWeb

end
