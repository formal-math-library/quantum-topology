/-
The cocycles of the lakes of the first stage are face cocycles up to changes at the vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.LakeShort

/-!
# Lake cocycles of the first stage

A cocycle on the lakes of the first stage that is zero across the strips and on the short edges
has one value for each edge in the boundary, and these add up round each face without partner.

## Main definitions

* `IsStageData.boundaryDart`: the lake dart at a long dart of an edge in the boundary.

## Main results

* `IsStageData.exists_isFaceCocycle_of_isLakeCocycle`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function TruncatedTetrahedron PatternedComplex Stage

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

section BoundaryEdges

/-- The lake dart at a long dart of an edge in the boundary: the dart, or across it. -/
def boundaryDart (d : Fin (n * 36)) : Fin h.start.size :=
  if kindOf v (dartEquiv n d) = .lake then h.oldDart d else h.start.flip (h.oldDart d)

variable {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
  (hback : ∀ b, z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0)
include hz

include hback in
/-- A cocycle that vanishes at the backs of the strips vanishes across them. -/
theorem value_across (b : {e : Fin (stage v h).size // boundaryBridge v e = true}) :
    z (truncEquiv (C := stage v h) (boundaryBridge v) (.across b)) = 0 := by
  rw [← (h.boundaryMate_back b).2, hz.mate _ (h.boundaryMate_back b).1, hback]

include hback in
/-- A lake cocycle has one value at the two ends of an edge in the boundary. -/
theorem value_boundaryDart_reverse {d : Fin (n * 36)} (hd : IsLong n d)
    (hb : OnBoundaryEdge v (dartEquiv n d)) :
    z (h.boundaryDart (reverse n d)) = z (h.boundaryDart d) := by
  have hacross := h.value_across hz hback
  have hd' := isLong_reverse hd
  by_cases hk : kindOf v (dartEquiv n d) = .lake <;>
    by_cases hk' : kindOf v (dartEquiv n (reverse n d)) = .lake
  · simp only [boundaryDart, if_pos hk, if_pos hk']
    have hl : h.start.kind (h.oldDart d) = .lake := (h.kind_oldDart d).trans hk
    have hf : h.start.flip (h.oldDart d) = h.oldDart (reverse n d) :=
      h.flip_oldDart (by simp [boundaryBridge, hk])
    rw [← hz.mate _ hl, boundaryMate_eq_flip (by rw [hl]; simp)
      (by rw [hf, kind_oldDart, hk']; simp), hf]
  · simp only [boundaryDart, if_pos hk, if_neg hk']
    rw [h.flip_oldDart (by simp [boundaryBridge, reverse_reverse, hk]), reverse_reverse]
  · simp only [boundaryDart, if_neg hk, if_pos hk']
    rw [h.flip_oldDart (by simp [boundaryBridge, hk'])]
  · simp only [boundaryDart, if_neg hk, if_neg hk']
    have hg := (kindOf_long (v := v) hd).resolve_right fun e => hk e.1
    have hg' := (kindOf_long (v := v) hd').resolve_right fun e => hk' e.1
    have hbd : boundaryBridge v d = true := by
      simp only [boundaryBridge, hg, hg', hb, and_self, decide_true]
    have hbd' : boundaryBridge v (reverse n d) = true :=
      ((isTruncatable_boundaryBridge h).flip d).trans hbd
    rw [h.flip_oldDart_bridge hbd, h.flip_oldDart_bridge hbd']
    set s₁ : Fin h.start.size :=
      truncEquiv (C := stage v h) (boundaryBridge v) (.side ⟨d, hbd⟩) with hs₁
    set s₂ : Fin h.start.size :=
      truncEquiv (C := stage v h) (boundaryBridge v) (.side ⟨reverse n d, hbd'⟩)
      with hs₂
    have hne : s₁ ≠ s₂ := fun e => (stage v h).flip_ne d (congrArg Subtype.val
      (TruncDart.side.inj ((truncEquiv _).injective e))).symm
    have e : ∀ u, h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) u) =
        (truncEquiv (C := stage v h) (boundaryBridge v)
          (truncNext (isTruncatable_boundaryBridge h) u) : Fin h.start.size) :=
      truncate_next _
    have hrim := hz.rim s₁ (truncate_kind _ _)
    suffices hsum : ∑ u ∈ ({s₁, s₂} : Finset (Fin h.start.size)), z u =
        ∑ u ∈ h.start.regionDarts s₁, z u by
      refine (CharTwo.add_eq_zero.1 ?_).symm
      exact (Finset.sum_pair (f := z) hne).symm.trans (hsum.trans hrim)
    refine Finset.sum_subset (fun u hu => ?_) fun u hu hnu => ?_
    · rw [mem_regionDarts]
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact Perm.SameCycle.refl _ _
      · rw [Finset.mem_singleton.1 hu]
        refine ⟨2, ?_⟩
        show h.start.next (h.start.next s₁) = s₂
        rw [hs₁, e, e]
        rfl
    · obtain ⟨j, rfl⟩ := (mem_regionDarts.1 hu).exists_nat_pow_eq
      suffices key : ∀ j, (h.start.next ^ j) s₁ = s₁ ∨ (h.start.next ^ j) s₁ = s₂ ∨
          ∃ b : {e : Fin (stage v h).size // boundaryBridge v e = true},
            (b.1 = d ∨ b.1 = reverse n d) ∧ (h.start.next ^ j) s₁ =
              truncEquiv (C := stage v h) (boundaryBridge v) (.across b) by
        rcases key j with e' | e' | ⟨b, -, e'⟩
        · exact absurd (by simp [e']) hnu
        · exact absurd (by simp [e']) hnu
        · rw [e', hacross]
      intro j
      induction j with
      | zero => exact Or.inl rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with e' | e' | ⟨⟨b, hb⟩, hb', e'⟩ <;> rw [e']
        · exact Or.inr (Or.inr ⟨⟨d, hbd⟩, Or.inl rfl, e _⟩)
        · exact Or.inr (Or.inr ⟨⟨reverse n d, hbd'⟩, Or.inr rfl, e _⟩)
        · rcases hb' with rfl | rfl
          · exact Or.inr (Or.inl (e _))
          · refine Or.inl ((e _).trans (congrArg _ (congrArg TruncDart.side (Subtype.ext ?_))))
            exact (stage v h).flip_flip d

/-- A lake cocycle has one value at a glued long dart of an edge in the boundary and its
partner. -/
theorem value_boundaryDart_gluePerm {d : Fin (n * 36)} (hd : IsLong n d)
    (hb : OnBoundaryEdge v (dartEquiv n d)) (hk : kindOf v (dartEquiv n d) = .glued) :
    z (h.boundaryDart (gluePerm h d)) = z (h.boundaryDart d) := by
  have hg : kindOf v (dartEquiv n (gluePerm h d)) = .glued :=
    ((stage v h).kind_glue d).trans hk
  simp only [boundaryDart, hk, hg, reduceCtorEq, if_false]
  rw [← h.boundaryMate_flip_oldDart hd hb hk, hz.mate _ (h.kind_flip_oldDart hd hb hk)]

include hback in
/-- **A lake cocycle has one value for each edge in the boundary**, seen from all tetrahedra at
it. -/
theorem value_boundaryDart_eq_of_edgeSet (hX : IsExteriorData v) {d d' : Fin (n * 36)}
    (hd : IsLong n d) (hb : OnBoundaryEdge v (dartEquiv n d)) (hd' : IsLong n d')
    (he : edgeSet v d' = edgeSet v d) : z (h.boundaryDart d') = z (h.boundaryDart d) := by
  have hedge : ∀ {d}, OnBoundaryEdge v (dartEquiv n d) ↔
      ∃ p, partner v p = none ∧ edgeSet v d ⊆ faceSet v p := by
    intro d
    simp only [OnBoundaryEdge, edgeSet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rfl
  have hcell : ∀ d₁ d₂, IsLong n d₁ → OnBoundaryEdge v (dartEquiv n d₁) → IsLong n d₂ →
      (dartEquiv n d₂).1 = (dartEquiv n d₁).1 → edgeSet v d₂ = edgeSet v d₁ →
      z (h.boundaryDart d₂) = z (h.boundaryDart d₁) := fun d₁ d₂ h₁ hb₁ h₂ hc he => by
    rcases (h.eq_or_eq_reverse h₁ h₂ hc he).1 with rfl | rfl
    exacts [rfl, h.value_boundaryDart_reverse hz hback h₁ hb₁]
  let r : Fin n → Prop := fun i => ∀ e, IsLong n e → (dartEquiv n e).1 = i →
    edgeSet v e = edgeSet v d → z (h.boundaryDart e) = z (h.boundaryDart d)
  have hri : r (dartEquiv n d).1 := fun e he hc hs => hcell d e hd hb he hc hs
  have hne : tailVertex v d ≠ farVertex v d := fun e =>
    Fin.succAbove_ne _ _ ((h.injective _ e).symm)
  have hx : ∀ x ∈ edgeSet v d, ∃ c, v (dartEquiv n d').1 c = x := by
    intro x hx
    rw [← he] at hx
    simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ := hx (tailVertex v d) (by simp [edgeSet])
  obtain ⟨c₂, hc₂⟩ := hx (farVertex v d) (by simp [edgeSet])
  refine (hX.edge_star r _ _ hne (fun p q hpq hp₁ hp₂ => ?_) (dartEquiv n d).1
    (dartEquiv n d).2.1 (farEnd (dartEquiv n d).2) _ c₁ c₂ rfl rfl hc₁ hc₂).1 hri d' hd' rfl he
  obtain ⟨d₁, hl₁, hp, hs₁⟩ := exists_long_of_subset (v := v) (p := p) (e := edgeSet v d)
    (by simp [edgeSet, Finset.insert_subset_iff, hp₁, hp₂]) (h.card_edgeSet d)
  have hb₁ : OnBoundaryEdge v (dartEquiv n d₁) := by
    rw [hedge, hs₁, ← hedge]; exact hb
  have hk₁ : kindOf v (dartEquiv n d₁) = .glued := by
    rw [kindOf_eq_of_long hl₁, hp, (partner_eq_some_iff h).2 hpq]
    rfl
  have hl₂ := h.isLong_gluePerm hk₁ hl₁
  have hb₂ := ((h.onBoundaryEdge_reverse hl₁).2 hk₁).2 hb₁
  have hq : facePlace (gluePerm h d₁) = q := by
    have hm := h.facePlace_gluePerm hk₁ hl₁
    rw [hp] at hm
    exact h.matched_unique _ _ _ hm hpq
  have hs₂ : edgeSet v (gluePerm h d₁) = edgeSet v d := (h.edgeSet_gluePerm hk₁ hl₁).trans hs₁
  have hc : ∀ e : Fin (n * 36), (dartEquiv n e).1 = (facePlace e).1 := fun _ => rfl
  constructor
  · intro hr e he hce hse
    rw [hcell _ e hl₂ hb₂ he (by rw [hce, hc, hq]) (hse.trans hs₂.symm),
      h.value_boundaryDart_gluePerm hz hl₁ hb₁ hk₁]
    exact hr d₁ hl₁ (by rw [hc, hp]) hs₁
  · intro hr e he hce hse
    rw [hcell _ e hl₁ hb₁ he (by rw [hce, hc, hp]) (hse.trans hs₁.symm),
      ← h.value_boundaryDart_gluePerm hz hl₁ hb₁ hk₁]
    exact hr _ hl₂ (by rw [hc, hq]) hs₂

end BoundaryEdges

/-- Symmetric values of a cocycle at the edges in the boundary add up round each face without
partner when the cocycle vanishes on the short edges. -/
theorem isFaceCocycle_of_values {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
    (hback : ∀ b, z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0)
    (hshort : ∀ d, ¬ IsLong n d → kindOf v (dartEquiv n d) = .lake → z (h.oldDart d) = 0)
    {W : V → V → ZMod 2} (hW0 : ∀ a, W a a = 0) (hWs : ∀ a b, W a b = W b a)
    (hW : ∀ d, IsLong n d → OnBoundaryEdge v (dartEquiv n d) →
      W (tailVertex v d) (farVertex v d) = z (h.boundaryDart d) ∧
        W (farVertex v d) (tailVertex v d) = z (h.boundaryDart d)) :
    IsFaceCocycle v W := by
  classical
  intro p hp a ha b hb c hc
  rcases eq_or_ne a b with rfl | hab
  · rw [hW0, zero_add]
  rcases eq_or_ne b c with rfl | hbc
  · rw [hW0, add_zero]
  rcases eq_or_ne a c with rfl | hac
  · rw [hWs b a, CharTwo.add_self_eq_zero, hW0]
  obtain ⟨d, hd, hdp, hds⟩ := exists_long_of_subset (v := v) (p := p) (e := {a, b})
    (by simp [Finset.insert_subset_iff, ha, hb]) (Finset.card_pair hab)
  subst hdp
  set i := (dartEquiv n d).1
  set X := (dartEquiv n d).2 with hX
  obtain ⟨hper, hinj⟩ := hexagon_cycle X _ (region_of_long X hd)
  obtain ⟨hl₂, hl₄, hs₁, hs₃, hs₅⟩ := hexagon_long X _ (region_of_long X hd) hd
  obtain ⟨hf₀, hf₂, hf₄, hall⟩ := hexagon_ends X _ (region_of_long X hd) hd
  set N := fun e => turn n (reverse n e) with hN
  have hNd : ∀ k, dartEquiv n (N^[k] d) = (i, (fun y => TruncatedTetrahedron.rot
      (TruncatedTetrahedron.flip y))^[k] X) := fun k => dartEquiv_rim_iterate k d
  have hkN : ∀ k, kindOf v (dartEquiv n (N^[k] d)) = .lake := by
    intro k
    induction k with
    | zero => rw [iterate_zero, id_eq, kindOf_eq_of_long hd, hp]; rfl
    | succ k ih => rw [iterate_succ_apply']; exact ((stage v h).kind_next _).trans ih
  have hlong : ∀ k, IsLong n (N^[k] d) → z (h.oldDart (N^[k] d)) =
      W (tailVertex v (N^[k] d)) (farVertex v (N^[k] d)) := fun k hk => by
    rw [(hW _ hk ((kindOf_long hk).resolve_left (by rw [hkN k]; simp)).2).1]
    simp only [boundaryDart, if_pos (hkN k)]
  have hrim := hz.rim _ ((h.kind_oldDart d).trans (hkN 0))
  rw [h.sum_regionDarts_oldDart z hback d 6 (by norm_num) hper hinj] at hrim
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrim
  rw [hshort (N^[1] d) (by simp only [IsLong, hNd]; exact hs₁) (hkN 1),
    hshort (N^[3] d) (by simp only [IsLong, hNd]; exact hs₃) (hkN 3),
    hshort (N^[5] d) (by simp only [IsLong, hNd]; exact hs₅) (hkN 5),
    hlong 0 hd, hlong 2 (by simp only [IsLong, hNd]; exact hl₂),
    hlong 4 (by simp only [IsLong, hNd]; exact hl₄)] at hrim
  simp only [tailVertex, oldVertex, farVertex, hNd, add_zero] at hrim
  rw [hf₂, hf₄, ← hf₀] at hrim
  simp only [iterate_zero, id_eq] at hrim
  -- the third vertex
  have hend : ({v i X.1, v i (farEnd X)} : Finset V) = {a, b} := hds
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
  have hcj : j = ((fun y => TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y))^[4] X).1 := by
    rcases hall j (Finset.mem_erase.1 hj).1 with e | e | e
    · have : v i j ∈ ({a, b} : Finset V) := hend ▸ by simp [e]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e' | e'
      exacts [absurd e'.symm hac, absurd e'.symm hbc]
    · have : v i j ∈ ({a, b} : Finset V) := hend ▸ by simp [e]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e' | e'
      exacts [absurd e'.symm hac, absurd e'.symm hbc]
    · exact e
  rw [← hcj] at hrim
  show W a b + W b (v i j) = W a (v i j)
  have hm₁ : a ∈ ({v i X.1, v i (farEnd X)} : Finset V) := hend ▸ Finset.mem_insert_self _ _
  have hm₂ : b ∈ ({v i X.1, v i (farEnd X)} : Finset V) :=
    hend ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
  rcases hm₁ with e₁ | e₁ <;> rcases hm₂ with e₂ | e₂
  · exact absurd (e₁.trans e₂.symm) hab
  · rw [← e₁, ← e₂, hWs (v i j) a] at hrim
    exact CharTwo.add_eq_zero.1 hrim
  · rw [← e₁, ← e₂, hWs b a, hWs (v i j) b] at hrim
    generalize W a b = s, W b (v i j) = s', W a (v i j) = s'' at hrim ⊢
    revert s s' s''
    decide
  · exact absurd (e₁.trans e₂.symm) hab

/-- **A cocycle that vanishes on the short edges is a face cocycle.** -/
theorem exists_isFaceCocycle_of_zero_short (hX : IsExteriorData v)
    {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
    (hback : ∀ b, z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0)
    (hshort : ∀ d, ¬ IsLong n d → kindOf v (dartEquiv n d) = .lake → z (h.oldDart d) = 0) :
    ∃ w, IsFaceCocycle v w ∧ ∀ u, h.start.kind u = .lake →
      z u = w (h.cornerVertex u) (h.cornerVertex (h.start.next u)) := by
  classical
  have hacross := h.value_across hz hback
  have hone := fun d d' => h.value_boundaryDart_eq_of_edgeSet (d := d) (d' := d') hz hback hX
  let W : V → V → ZMod 2 := fun a b =>
    if he : ∃ d, IsLong n d ∧ OnBoundaryEdge v (dartEquiv n d) ∧ edgeSet v d = {a, b} then
      z (h.boundaryDart he.choose) else 0
  have hW : ∀ d, IsLong n d → OnBoundaryEdge v (dartEquiv n d) →
      W (tailVertex v d) (farVertex v d) = z (h.boundaryDart d) ∧
        W (farVertex v d) (tailVertex v d) = z (h.boundaryDart d) := by
    intro d hd hb
    have he : ∃ e, IsLong n e ∧ OnBoundaryEdge v (dartEquiv n e) ∧
        edgeSet v e = {tailVertex v d, farVertex v d} := ⟨d, hd, hb, rfl⟩
    have h1 : W (tailVertex v d) (farVertex v d) = z (h.boundaryDart d) := by
      simp only [W, dif_pos he]
      exact hone d _ hd hb he.choose_spec.1 he.choose_spec.2.2
    refine ⟨h1, ?_⟩
    rw [← h1]
    simp only [W, Finset.pair_comm (farVertex v d) (tailVertex v d)]
  have hW0 : ∀ a, W a a = 0 := fun a => dif_neg fun ⟨d, _, _, e⟩ => by
    have := h.card_edgeSet d
    rw [e] at this
    simp at this
  have hWs : ∀ a b, W a b = W b a := fun a b => by simp only [W, Finset.pair_comm a b]
  refine ⟨W, h.isFaceCocycle_of_values hz hback hshort hW0 hWs hW, fun u hu => ?_⟩
  obtain ⟨u, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ u) = _ from truncate_kind _ u] at hu
  have hsame : ∀ {x : Fin h.start.size},
      h.cornerVertex (h.start.next x) = h.cornerVertex (h.start.flip x) := fun {x} => by
    rw [next_apply, h.cornerVertex_rot]
  refine Eq.trans ?_ (congrArg (W _) hsame.symm)
  rcases u with d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · revert d
    show ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) = .lake → z (h.oldDart d) =
      W (h.cornerVertex (h.oldDart d)) (h.cornerVertex (h.start.flip (h.oldDart d)))
    intro d hk
    by_cases hd : IsLong n d
    · obtain ⟨e₁, e₂⟩ := h.cornerVertex_oldDart hd
      rw [e₁, e₂, (hW d hd ((kindOf_long hd).resolve_left (by rw [hk]; simp)).2).1]
      simp only [boundaryDart, if_pos hk]
    · rw [hshort d hd hk, h.flip_oldDart
        (Bool.eq_false_iff.2 fun hb => hd (h.isLong_of_boundaryBridge hb))]
      simp only [cornerVertex, oldDart, symm_apply_apply]
      show 0 = W (tailVertex v d) (tailVertex v (reverse n d))
      rw [show tailVertex v (reverse n d) = tailVertex v d by
        simp only [tailVertex, oldVertex, dartEquiv_lift, ends_flip]
        rw [if_neg (show ¬ (dartEquiv n d).2.2.1 = (dartEquiv n d).2.2.2 from hd)], hW0]
  · revert e
    show ∀ (e : Fin (n * 36)) (he : boundaryBridge v e = true), _
    intro e he _
    have hl := h.isLong_of_boundaryBridge he
    obtain ⟨e₁, e₂⟩ := h.cornerVertex_oldDart hl
    have hflip := h.flip_oldDart_bridge he
    have hb : OnBoundaryEdge v (dartEquiv n e) ∧ kindOf v (dartEquiv n e) = .glued := by
      simp only [boundaryBridge, decide_eq_true_eq] at he
      exact ⟨he.2.2, he.1⟩
    rw [← hflip, h.start.flip_flip, e₁, e₂, (hW e hl hb.1).2]
    simp only [boundaryDart, hb.2, reduceCtorEq, if_false]
  · rw [hacross, show h.start.flip (truncEquiv (C := stage v h) (boundaryBridge v)
      (.across ⟨e, he⟩)) = truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩) from
      truncate_flip _ _]
    simp only [cornerVertex, symm_apply_apply]
    exact (hW0 _).symm
  · rw [hback, show h.start.flip (truncEquiv (C := stage v h) (boundaryBridge v)
      (.back ⟨e, he⟩)) = truncEquiv (C := stage v h) (boundaryBridge v) (.across ⟨e, he⟩) from
      truncate_flip _ _]
    simp only [cornerVertex, symm_apply_apply]
    exact (hW0 _).symm

/-- **The cocycles of the lakes of the first stage are face cocycles** up to changes at its
vertices. -/
theorem exists_isFaceCocycle_of_isLakeCocycle (hopen : h.HasOpenEdges) (hX : IsExteriorData v)
    (hlink : HasLinkPotentials v) {z : Fin h.start.size → ZMod 2}
    (hz : h.start.IsLakeCocycle z) :
    ∃ (w : V → V → ZMod 2) (g : Fin h.start.size → ZMod 2), IsFaceCocycle v w ∧
      (∀ d e, h.start.vertexSetoid d e → g e = g d) ∧
      ∀ u, h.start.kind u = .lake →
        z u = w (h.cornerVertex u) (h.cornerVertex (h.start.next u)) +
          (g u + g (h.start.next u)) := by
  obtain ⟨g₁, hg₁, hb₁⟩ := h.exists_zero_back hopen z
  have hz₁ := hz.add_vertexValues hg₁
  obtain ⟨g₂, hg₂, hb₂, hs₂⟩ := h.exists_zero_short hlink hz₁ hb₁
  obtain ⟨w, hw, hzw⟩ :=
    h.exists_isFaceCocycle_of_zero_short hX (hz₁.add_vertexValues hg₂) hb₂ hs₂
  refine ⟨w, fun u => g₁ u + g₂ u, hw, fun d e hde => by simp only [hg₁ d e hde, hg₂ d e hde],
    fun u hu => ?_⟩
  rw [← hzw u hu]
  exact (by decide : ∀ a b b' c c' : ZMod 2,
    a = a + (b + b') + (c + c') + (b + c + (b' + c'))) _ _ _ _ _

end IsStageData

end NormalSurfaces.Knottedness
