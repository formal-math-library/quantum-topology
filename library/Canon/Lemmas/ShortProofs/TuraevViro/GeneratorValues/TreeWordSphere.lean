/-
Tree spheres recognised by the word of their ordinary 2-cell.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSpine

/-!
# A word of a plane tree makes a tree sphere

A decomposition with one ordinary 2-cell whose word is that of a plane tree, with the edges of the
tree paired in the word and a monogon across every leaf, is a tree sphere: the darts at the root
and at the far end of every edge are closed under the rotation, so the far ends are distinct
vertices.

## Main definitions

* `TreeShape.corners`: the darts at the vertex where a word starts.

## Main results

* `isTreeSphere_of_word`: the criterion.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet

namespace TreeShape

variable {ι : Type t} (s fl : ι → ι)

/-- The darts that start at the vertex where the word starts: the first darts of its edges and
leaves and the partners of its leaves, outside the branches. -/
def corners : TreeShape → ι → List ι
  | nil, _ => []
  | leaf r, i => i :: fl i :: r.corners (s i)
  | spike a r, i => i :: r.corners (s (a.last s (s i)))

/-- A corner is a leaf, a partner of a leaf or the first dart of an edge. -/
theorem mem_corners : ∀ (T : TreeShape) (i : ι) {x : ι}, x ∈ T.corners s fl i →
    x ∈ T.leaves s i ∨ x ∈ (T.leaves s i).map fl ∨ x ∈ T.spikes s i
  | nil, _, _, h => absurd h List.not_mem_nil
  | leaf r, i, x, h => by
    simp only [corners, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl List.mem_cons_self
    · exact Or.inr (Or.inl List.mem_cons_self)
    · exact (mem_corners r _ h).imp (List.mem_cons_of_mem _) fun h' =>
        h'.imp (List.mem_cons_of_mem _) id
  | spike a r, i, x, h => by
    simp only [corners, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inr List.mem_cons_self)
    · refine (mem_corners r _ h).imp (List.mem_append_right _) fun h' => h'.imp (fun h'' => ?_)
        fun h'' => List.mem_cons_of_mem _ (List.mem_append_right _ h'')
      simp only [leaves, List.map_append]
      exact List.mem_append_right _ h''

variable {s fl} {R : ι → ι} (hR : ∀ y, R (s y) = fl y) (hfl : ∀ x, fl (fl x) = x)
include hR hfl

/-- The step back around a vertex keeps its corners. -/
theorem corners_closed : ∀ (T : TreeShape) (i : ι), T.Paired s fl i →
    (∀ x ∈ T.leaves s i, R (fl x) = x) →
    (∀ x ∈ T.corners s fl i, x ≠ i → R x ∈ T.corners s fl i) ∧
      (T.last s i = i ∧ T.corners s fl i = [] ∨ R (T.last s i) ∈ T.corners s fl i)
  | nil, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, Or.inl ⟨rfl, rfl⟩⟩
  | leaf r, i, hp, hl => by
    obtain ⟨h₁, h₂⟩ := corners_closed r (s i) hp fun x hx => hl x (List.mem_cons_of_mem _ hx)
    refine ⟨fun x hx hne => ?_, Or.inr ?_⟩
    · simp only [corners, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx
      · exact absurd rfl hne
      · exact Or.inl (hl i List.mem_cons_self)
      · by_cases e : x = s i
        · exact Or.inr (Or.inl (e ▸ hR i))
        · exact Or.inr (Or.inr (h₁ x hx e))
    · show R (r.last s (s i)) ∈ i :: fl i :: r.corners s fl (s i)
      rcases h₂ with ⟨e, -⟩ | h₂
      · rw [e, hR]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)
  | spike a r, i, ⟨_, hpr, hj⟩, hl => by
    obtain ⟨h₁, h₂⟩ := corners_closed r (s (a.last s (s i))) hpr
      fun x hx => hl x (List.mem_append_right _ hx)
    have hi : R (s (a.last s (s i))) = i := by rw [hR, hj, hfl]
    refine ⟨fun x hx hne => ?_, Or.inr ?_⟩
    · simp only [corners, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact absurd rfl hne
      · by_cases e : x = s (a.last s (s i))
        · exact Or.inl (e ▸ hi)
        · exact Or.inr (h₁ x hx e)
    · show R (r.last s (s (a.last s (s i)))) ∈ i :: r.corners s fl (s (a.last s (s i)))
      rcases h₂ with ⟨e, -⟩ | h₂
      · rw [e, hi]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h₂

/-- The far end of every edge has a set of corners closed under the step back around it, made of
its own dart, leaves, their partners and first darts of edges. -/
theorem exists_far_closed : ∀ (T : TreeShape) (i : ι), T.Paired s fl i →
    (∀ x ∈ T.leaves s i, R (fl x) = x) → ∀ j ∈ T.spikes s i, ∃ Q : List ι, fl j ∈ Q ∧
      (∀ x ∈ Q, R x ∈ Q) ∧ ∀ x ∈ Q, x = fl j ∨ x ∈ T.leaves s i ∨ x ∈ (T.leaves s i).map fl ∨
        x ∈ T.spikes s i
  | nil, _, _, _, _, hj => absurd hj List.not_mem_nil
  | leaf r, i, hp, hl, j, hj => by
    obtain ⟨Q, h₁, h₂, h₃⟩ := exists_far_closed r (s i) hp
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) j hj
    exact ⟨Q, h₁, h₂, fun x hx => (h₃ x hx).imp_right fun h =>
      h.imp (List.mem_cons_of_mem _) fun h' => h'.imp (List.mem_cons_of_mem _) id⟩
  | spike a r, i, ⟨hpa, hpr, he⟩, hl, j, hj => by
    have hla : ∀ x ∈ a.leaves s (s i), R (fl x) = x := fun x hx => hl x (List.mem_append_left _ hx)
    have left : ∀ {x}, x ∈ a.leaves s (s i) ∨ x ∈ (a.leaves s (s i)).map fl ∨
        x ∈ a.spikes s (s i) → x ∈ (spike a r).leaves s i ∨ x ∈ ((spike a r).leaves s i).map fl ∨
          x ∈ (spike a r).spikes s i := fun {x} h => by
      simp only [leaves, spikes, List.mem_append, List.map_append, List.mem_cons]
      tauto
    rcases List.mem_cons.1 hj with rfl | hj
    · obtain ⟨hc, hlast⟩ := corners_closed hR hfl a (s j) hpa hla
      have hfirst : R (s j) = fl j := hR j
      refine ⟨fl j :: a.corners s fl (s j), List.mem_cons_self, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · rcases hlast with ⟨e, -⟩ | hlast
          · rw [← he, e, hfirst, ← he, e]
            exact List.mem_cons_self
          · rw [← he]
            exact List.mem_cons_of_mem _ hlast
        · by_cases e : x = s j
          · rw [e, hfirst]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hc x hx e)
      · exact (List.mem_cons.1 hx).imp_right fun h => left (mem_corners s fl a _ h)
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨Q, h₁, h₂, h₃⟩ := exists_far_closed a (s i) hpa hla j hj
        exact ⟨Q, h₁, h₂, fun x hx => (h₃ x hx).imp_right left⟩
      · obtain ⟨Q, h₁, h₂, h₃⟩ := exists_far_closed r _ hpr
          (fun x hx => hl x (List.mem_append_right _ hx)) j hj
        refine ⟨Q, h₁, h₂, fun x hx => (h₃ x hx).imp_right fun h => ?_⟩
        simp only [leaves, spikes, List.mem_append, List.map_append, List.mem_cons]
        tauto

omit hR hfl in
/-- The darts of the word are its leaves and both darts of its edges. -/
theorem word_perm : ∀ (T : TreeShape) (n : ℕ) (i : ι), T.Paired s fl i →
    (List.iterate s i (T.len n)).Perm (T.leaves s i ++ (T.spikes s i ++ ((T.spikes s i).map fl ++
      List.iterate s (T.last s i) n)))
  | nil, _, _, _ => List.Perm.refl _
  | leaf r, n, i, hp => (word_perm r n (s i) hp).cons i
  | spike a r, n, i, ⟨hpa, hpr, he⟩ => by
    classical
    have h₁ := word_perm a (r.len n + 1) (s i) hpa
    have h₂ := word_perm r n (s (a.last s (s i))) hpr
    refine List.perm_iff_count.2 fun x => ?_
    have e₁ := h₁.count_eq x
    have e₂ := h₂.count_eq x
    change _ = (a.leaves s (s i) ++ (a.spikes s (s i) ++ ((a.spikes s (s i)).map fl ++
      a.last s (s i) :: List.iterate s (s (a.last s (s i))) (r.len n)))).count x at e₁
    show (i :: List.iterate s (s i) (a.len (r.len n + 1))).count x = _
    simp only [leaves, spikes, last, List.map_cons, List.map_append, List.count_append,
      List.count_cons, ← he] at e₁ e₂ ⊢
    omega

omit hR in
/-- Every leaf and first dart of an edge starts at the first vertex or at a far end, when the
leaves are loops. -/
theorem vert_mem {α : Type*} (vert : ι → α) (hnext : ∀ y, vert (s y) = vert (fl y)) :
    ∀ (T : TreeShape) (i : ι), T.Paired s fl i →
    (∀ x ∈ T.leaves s i, vert (fl x) = vert x) → ∀ x, x ∈ T.leaves s i ∨ x ∈ T.spikes s i →
      vert x = vert i ∨ vert x ∈ (T.spikes s i).map fun j => vert (fl j)
  | nil, _, _, _, x, h => by simp [leaves, spikes] at h
  | leaf r, i, hp, hl, x, h => by
    have hv : vert (s i) = vert i := (hnext i).trans (hl i List.mem_cons_self)
    simp only [leaves, spikes, List.mem_cons] at h ⊢
    rcases h with (rfl | h) | h
    · exact Or.inl rfl
    all_goals
      rw [← hv]
      exact vert_mem vert hnext r _ hp (fun x hx => hl x (List.mem_cons_of_mem _ hx)) x (by tauto)
  | spike a r, i, ⟨hpa, hpr, he⟩, hl, x, h => by
    have hv : vert (s (a.last s (s i))) = vert i := by rw [hnext, he, hfl]
    have ha : x ∈ a.leaves s (s i) ∨ x ∈ a.spikes s (s i) →
        vert x ∈ ((spike a r).spikes s i).map fun j => vert (fl j) := fun hx => by
      simp only [spikes, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
      rcases vert_mem vert hnext a _ hpa (fun x hx => hl x (List.mem_append_left _ hx)) x hx
        with e | e
      · exact Or.inl (e.trans (hnext i))
      · exact Or.inr (Or.inl e)
    have hr : x ∈ r.leaves s (s (a.last s (s i))) ∨ x ∈ r.spikes s (s (a.last s (s i))) →
        vert x = vert i ∨ vert x ∈ ((spike a r).spikes s i).map fun j => vert (fl j) := fun hx => by
      simp only [spikes, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
      rcases vert_mem vert hnext r _ hpr (fun x hx => hl x (List.mem_append_right _ hx)) x hx
        with e | e
      · exact Or.inl (e.trans hv)
      · exact Or.inr (Or.inr (Or.inr e))
    simp only [leaves, spikes, List.mem_cons, List.mem_append] at h
    rcases h with (h | h) | (rfl | h | h)
    · exact Or.inr (ha (Or.inl h))
    · exact hr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (ha (Or.inr h))
    · exact hr (Or.inr h)

end TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : F → D} {Y : F → Option (Center C)} {f₀ : F}
  {T : TreeShape}

/-- **The criterion for a tree sphere**: the ordinary 2-cell reads the word of the tree, with
paired edges and monogons across the leaves, and these monogons are all the other 2-cells. -/
theorem isTreeSphere_of_word (hb : ∀ f, M.face (base f) = f) (hY : Y f₀ = none)
    (hper : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f₀) = T.len 0)
    (hp : T.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip (base f₀))
    (hdisc : ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), walk M (M.flip i) = [M.flip i])
    (hout : ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.face (M.flip i) ≠ f₀)
    (hcov : ∀ f, f ≠ f₀ → ∃ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
      M.face (M.flip i) = f) : IsTreeSphere M base Y f₀ T := by
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  set i₀ := base f₀ with hi₀
  have hR : ∀ y, M.rot (s y) = M.flip y := fun y => M.rot.apply_symm_apply _
  have hloop : ∀ i ∈ T.leaves s i₀, M.rot (M.flip i) = i := fun i hi => by
    have hw := hdisc i hi
    have h1 : Function.minimalPeriod s (M.flip i) = 1 :=
      (List.length_iterate _ _ _).symm.trans (congrArg List.length hw)
    have hfix : s (M.flip i) = M.flip i :=
      (Function.minimalPeriod_eq_one_iff_isFixedPt).1 h1
    have := hR (M.flip i)
    rwa [hfix, M.flip_flip] at this
  have hvert : ∀ x, M.vert (s x) = M.vert (M.flip x) :=
    fun x => (vert_flip_eq_vert_next M x).symm
  have hvloop : ∀ i ∈ T.leaves s i₀, M.vert (M.flip i) = M.vert i := fun i hi =>
    (M.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one, hloop i hi]⟩
  have hlast : T.last s i₀ = i₀ := by
    refine (T.iterate_len s 0 i₀).symm.trans ?_
    rw [← hper]
    exact Function.iterate_minimalPeriod
  have hword : walk M i₀ = List.iterate s i₀ (T.len 0) := by
    rw [walk, ← hper]
  have hperm := T.word_perm 0 i₀ hp
  rw [← hword] at hperm
  have hnd := (hperm.nodup_iff).1 (nodup_walk M i₀)
  simp only [List.iterate, List.append_nil] at hperm hnd
  obtain ⟨-, hnd', hLS⟩ := List.nodup_append.1 hnd
  obtain ⟨hSnd, -, hSS⟩ := List.nodup_append.1 hnd'
  have hface : ∀ x ∈ walk M i₀, M.face x = f₀ := fun x hx =>
    ((mem_walk_iff M _ _).1 hx).trans (hb f₀)
  -- the far dart of an edge is no other dart of the tree
  have hne : ∀ j ∈ T.spikes s i₀, ∀ x, x ∈ T.leaves s i₀ ∨ x ∈ (T.leaves s i₀).map M.flip ∨
      x ∈ T.spikes s i₀ → x ≠ M.flip j := by
    intro j hj x hx e
    have hj' : M.flip j ∈ (T.spikes s i₀).map M.flip := List.mem_map_of_mem hj
    rcases hx with hx | hx | hx
    · exact hLS x hx _ (List.mem_append_right _ hj') e
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hout i hi (e ▸ hface _ (hperm.mem_iff.2 (List.mem_append_right _
        (List.mem_append_right _ hj'))))
    · exact hSS x hx _ hj' e
  have horbit : ∀ {Q : List D} {x y : D}, (∀ z ∈ Q, M.rot z ∈ Q) → x ∈ Q →
      M.vert x = M.vert y → y ∈ Q := fun {Q x y} hQ hx e => by
    obtain ⟨n, rfl⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hQ _ (ih ((M.vert_eq_iff _ _).2 ⟨(n : ℤ), rfl⟩))
  refine ⟨hb, hY, hper, hp, fun i hi => ?_, hcov, ?_, fun p => ⟨?_, fun hne' => ?_⟩⟩
  · have hm := (mem_walk_iff M (M.flip i) (base (M.face (M.flip i)))).2 (hb _)
    rw [hdisc i hi, List.mem_singleton] at hm
    rw [hm, hdisc i hi]
  · refine List.Nodup.map_on (fun j hj j' hj' e => ?_) hSnd
    by_contra hjj
    obtain ⟨Q, hQj, hQ, hQsub⟩ := TreeShape.exists_far_closed hR M.flip_flip T i₀ hp hloop j hj
    rcases hQsub _ (horbit hQ hQj e) with h | h
    · exact hjj (M.flip.injective h).symm
    · exact hne j' hj' _ h rfl
  · rintro hm rfl
    obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
    obtain ⟨hc, hc'⟩ := TreeShape.corners_closed hR M.flip_flip T i₀ hp hloop
    rcases hc' with ⟨-, hnil⟩ | hfirst
    · cases T <;> simp [TreeShape.corners, TreeShape.spikes] at hnil hj
    rw [hlast] at hfirst
    have hi₀mem : i₀ ∈ T.corners s M.flip i₀ := by
      cases T <;> simp [TreeShape.corners, TreeShape.spikes] at hfirst hj ⊢
    have hclosed : ∀ x ∈ T.corners s M.flip i₀, M.rot x ∈ T.corners s M.flip i₀ := fun x hx => by
      by_cases e' : x = i₀
      · rw [e']; exact hfirst
      · exact hc x hx e'
    exact hne j hj _ (T.mem_corners s M.flip i₀ (horbit hclosed hi₀mem e.symm)) rfl
  · obtain ⟨x, rfl⟩ := M.vert_surjective p
    have key : ∀ y, y ∈ T.leaves s i₀ ∨ y ∈ T.spikes s i₀ → M.vert y ≠ M.vert i₀ →
        M.vert y ∈ (T.spikes s i₀).map fun j => M.vert (M.flip j) := fun y hy h =>
      ((TreeShape.vert_mem M.flip_flip M.vert hvert T i₀ hp hvloop) y hy).resolve_left h
    by_cases hx : M.face x = f₀
    · have hm := hperm.mem_iff.1 ((mem_walk_iff M i₀ x).2 (hx.trans (hb f₀).symm))
      simp only [List.mem_append, List.mem_map] at hm
      rcases hm with hm | hm | ⟨j, hj, rfl⟩
      · exact key x (Or.inl hm) hne'
      · exact key x (Or.inr hm) hne'
      · exact List.mem_map.2 ⟨j, hj, rfl⟩
    · obtain ⟨i, hi, e⟩ := hcov _ hx
      have hm := (mem_walk_iff M (M.flip i) x).2 e.symm
      rw [hdisc i hi, List.mem_singleton] at hm
      subst hm
      rw [hvloop i hi] at hne' ⊢
      exact key i (Or.inl hi) hne'

end ShortProofs.TuraevViroExtended
