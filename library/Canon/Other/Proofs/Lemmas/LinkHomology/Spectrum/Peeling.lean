import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.EdgeIsomorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FullEmbedding
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence

/-!
# Cancelling matched generators of a cube functor

Let the generators of a cube functor be sorted by a key. A pair of keys matched bijectively along
one coordinate has a contractible realisation. If all spans into or out of the pair stay in it,
it can be taken away without changing the stable homotopy type.
-/

noncomputable section

namespace Canon.LinkHomology

open Set

namespace BurnsideCubeFunctor

variable {n : ℕ} {F : BurnsideCubeFunctor n} {K : Type*}

/-- Along the coordinate `a` the generators with key `p`, where it is `0`, correspond bijectively
to those with key `q`, where it is `1`, by span elements. -/
structure IsMatched (key : ∀ v, F.obj v → K) (a : Fin n) (p q : K) : Prop where
  lower : ∀ v (x : F.obj v), key v x = p → v a = false
  upper : ∀ v (x : F.obj v), key v x = q → v a = true
  below : ∀ {u v : CubeVertex n} (h : v < u), v a = false → u = Function.update v a true →
    ∀ y, key v y = p → ∃! b : F.hom u v h, F.tgt b = y ∧ key u (F.src b) = q
  above : ∀ {u v : CubeVertex n} (h : v < u), v a = false → u = Function.update v a true →
    ∀ x, key u x = q → ∃! b : F.hom u v h, F.src b = x ∧ key v (F.tgt b) = p

theorem IsMatched.bijective {key : ∀ v, F.obj v → K} {a : Fin n} {p q : K}
    (hm : F.IsMatched key a p q) {G : BurnsideCubeFunctor n} (e : FullEmbedding G F)
    (hG : ∀ v, range (e.obj v) = {x | key v x = p ∨ key v x = q}) {u v : CubeVertex n}
    (h : v < u) (hv : v a = false) (hu : u = Function.update v a true) :
    Function.Bijective (G.src : G.hom u v h → G.obj u) ∧
      Function.Bijective (G.tgt : G.hom u v h → G.obj v) := by
  have hua : u a = true := by rw [hu, Function.update_self]
  have hp : ∀ y, key v (e.obj v y) = p := fun y => by
    rcases (hG v).subset ⟨y, rfl⟩ with h' | h'
    · exact h'
    · have := hm.upper v _ h'
      rw [hv] at this
      cases this
  have hq : ∀ x, key u (e.obj u x) = q := fun x => by
    rcases (hG u).subset ⟨x, rfl⟩ with h' | h'
    · have := hm.lower u _ h'
      rw [hua] at this
      cases this
    · exact h'
  refine ⟨⟨fun b b' hb => ?_, fun x => ?_⟩, ⟨fun b b' hb => ?_, fun y => ?_⟩⟩
  · refine e.hom_injective h ((hm.above h hv hu _ (hq (G.src b))).unique ⟨e.src_hom h b, ?_⟩
      ⟨(e.src_hom h b').trans (congrArg (e.obj u) hb.symm), ?_⟩)
    · rw [e.tgt_hom]; exact hp _
    · rw [e.tgt_hom]; exact hp _
  · obtain ⟨b, ⟨hbx, hby⟩, -⟩ := hm.above h hv hu _ (hq x)
    obtain ⟨y, hy⟩ := (hG v).symm.subset (Or.inl hby)
    obtain ⟨c, rfl⟩ := e.exists_hom h b x y hbx.symm hy
    exact ⟨c, e.obj_injective u ((e.src_hom h c).symm.trans hbx)⟩
  · refine e.hom_injective h ((hm.below h hv hu _ (hp (G.tgt b))).unique ⟨e.tgt_hom h b, ?_⟩
      ⟨(e.tgt_hom h b').trans (congrArg (e.obj v) hb.symm), ?_⟩)
    · rw [e.src_hom]; exact hq _
    · rw [e.src_hom]; exact hq _
  · obtain ⟨b, ⟨hby, hbx⟩, -⟩ := hm.below h hv hu _ (hp y)
    obtain ⟨x, hx⟩ := (hG u).symm.subset (Or.inr hbx)
    obtain ⟨c, rfl⟩ := e.exists_hom h b x y hx hby.symm
    exact ⟨c, e.obj_injective v ((e.tgt_hom h c).symm.trans hby)⟩

variable [DecidableEq K]

/-- The pairs of the list can be taken away from `T` one after the other, leaving `goal`: at each
step no key that stays may follow the pair if `up`, and none may precede it otherwise. -/
def IsPeeling (follows : K → K → Bool) : Finset K → List (K × K × Bool) → Finset K → Prop
  | T, [], goal => T = goal
  | T, (p, q, up) :: L, goal => (p ∈ T ∧ q ∈ T ∧ ∀ k ∈ (T.erase p).erase q,
      cond up (follows p k || follows q k) (follows k p || follows k q) = false) ∧
      IsPeeling follows ((T.erase p).erase q) L goal

instance decidableIsPeeling (follows : K → K → Bool) :
    ∀ T L goal, Decidable (IsPeeling follows T L goal)
  | T, [], goal => inferInstanceAs (Decidable (T = goal))
  | T, (p, q, _) :: L, goal =>
    have := decidableIsPeeling follows ((T.erase p).erase q) L goal
    inferInstanceAs (Decidable (_ ∧ _))

/-- Taking away matched pairs of keys in a peeling order keeps the stable homotopy type of the
realisation. -/
theorem exists_peeled {key : ∀ v, F.obj v → K} {follows : K → K → Bool}
    (hfollows : ∀ {u v : CubeVertex n} {h : v < u} (a : F.hom u v h),
      follows (key v (F.tgt a)) (key u (F.src a)) = true)
    {k : ℕ} (hk : n < k) :
    ∀ (L : List (K × K × Bool)) (T goal : Finset K), IsPeeling follows T L goal →
      (∀ s ∈ L, ∃ a, F.IsMatched key a s.1 s.2.1) →
      ∀ {G : BurnsideCubeFunctor n} (e : FullEmbedding G F),
        (∀ v, range (e.obj v) = {x | key v x ∈ T}) → ∀ r : SpatialRefinement G k,
        ∃ (G' : BurnsideCubeFunctor n) (e' : FullEmbedding G' F) (r' : SpatialRefinement G' k),
          (∀ v, range (e'.obj v) = {x | key v x ∈ goal}) ∧
            AreStablyEquivalent r.realization r'.realization := by
  intro L
  induction L with
  | nil =>
    intro T goal hL _ G e hG r
    obtain rfl : T = goal := hL
    exact ⟨G, e, r, hG, AreStablyEquivalent.of_based rfl
      (.of_homeomorph (Homeomorph.refl _) rfl)⟩
  | cons s L ih =>
    obtain ⟨p, q, up⟩ := s
    rintro T goal ⟨⟨hpT, hqT, hdir⟩, hL⟩ hm G e hG r
    obtain ⟨a, ha⟩ := hm (p, q, up) (List.mem_cons_self ..)
    have hm' : ∀ s ∈ L, ∃ a, F.IsMatched key a s.1 s.2.1 := fun s hs =>
      hm s (List.mem_cons_of_mem _ hs)
    set T' := (T.erase p).erase q with hT'
    have hmem : ∀ {v} (x : G.obj v),
        key v (e.obj v x) = p ∨ key v (e.obj v x) = q ∨ key v (e.obj v x) ∈ T' := fun {v} x => by
      have := (hG v).subset ⟨x, rfl⟩
      simp only [hT', Finset.mem_erase]
      tauto
    have hnot : ∀ {c : K}, c ∈ T' → ¬(c = p ∨ c = q) := fun {c} hc => by
      simp only [hT', Finset.mem_erase] at hc
      tauto
    have hTsub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hpair : ∀ {c : K}, c = p ∨ c = q → c ∈ T := fun h => by
      rcases h with rfl | rfl <;> assumption
    cases up with
    | false =>
      let S : ∀ v, Set (G.obj v) := fun v => {x | key v (e.obj v x) = p ∨ key v (e.obj v x) = q}
      have hS : G.IsStable S := fun {u v h} b hb => by
        rcases hmem (G.tgt b) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · have := hfollows (e.hom h b)
          rw [e.tgt_hom, e.src_hom] at this
          have hno := hdir _ h'
          simp only [Bool.cond_false, Bool.or_eq_false_iff] at hno
          rcases hb with hb | hb <;> rw [hb] at this <;> simp [hno] at this
      have hpiece : IsBasedContractible (SpatialRefinement.Realization.basePoint (r.sub hS)) :=
        SpatialRefinement.isBasedContractible_realization_of_bijective_edge hk (r.sub hS) a
          (fun _ hv h => ha.bijective ((FullEmbedding.sub hS).trans e) (fun v => by
            ext x
            exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => by
              obtain ⟨y, rfl⟩ := (hG v).symm.subset (hpair hx)
              exact ⟨⟨y, hx⟩, rfl⟩⟩) h hv rfl)
      obtain ⟨G', e', r', hG', heq⟩ := ih T' goal hL hm'
        ((FullEmbedding.quot hS).trans e) (fun v => by
        ext x
        refine ⟨fun ⟨y, hy⟩ => hy ▸ ?_, fun hx => ?_⟩
        · exact ((hmem y.1).resolve_left fun h' => y.2 (Or.inl h')).resolve_left
            fun h' => y.2 (Or.inr h')
        · obtain ⟨y, rfl⟩ := (hG v).symm.subset (hTsub hx)
          exact ⟨⟨y, hnot hx⟩, rfl⟩) (r.quot hS)
      exact ⟨G', e', r', hG', (AreStablyEquivalent.of_suspension (P := r.realization)
        (Q := (r.quot hS).realization) rfl 1
        (((r.isCofibreSequence hS).areBasedHomotopyEquivalent_proj hpiece).suspension 1)).trans heq⟩
    | true =>
      let S : ∀ v, Set (G.obj v) := fun v => {x | key v (e.obj v x) ∈ T'}
      have hS : G.IsStable S := fun {u v h} b hb => by
        rcases hmem (G.tgt b) with h' | h' | h'
        rotate_left 2
        · exact h'
        all_goals
          have := hfollows (e.hom h b)
          rw [e.tgt_hom, e.src_hom, h'] at this
          have hno := hdir _ hb
          simp only [Bool.cond_true, Bool.or_eq_false_iff] at hno
          simp [hno] at this
      have hpiece : IsBasedContractible (SpatialRefinement.Realization.basePoint (r.quot hS)) :=
        SpatialRefinement.isBasedContractible_realization_of_bijective_edge hk (r.quot hS) a
          (fun _ hv h => ha.bijective ((FullEmbedding.quot hS).trans e) (fun v => by
            ext x
            refine ⟨fun ⟨y, hy⟩ => hy ▸ ?_, fun hx => ?_⟩
            · exact (hmem y.1).imp_right fun h' => h'.resolve_right y.2
            · obtain ⟨y, rfl⟩ := (hG v).symm.subset (hpair hx)
              exact ⟨⟨y, fun h' => hnot h' hx⟩, rfl⟩) h hv rfl)
      obtain ⟨G', e', r', hG', heq⟩ := ih T' goal hL hm'
        ((FullEmbedding.sub hS).trans e) (fun v => by
        ext x
        refine ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ?_⟩
        obtain ⟨y, rfl⟩ := (hG v).symm.subset (hTsub hx)
        exact ⟨⟨y, hx⟩, rfl⟩) (r.sub hS)
      exact ⟨G', e', r', hG', (AreStablyEquivalent.of_suspension (P := r.realization)
        (Q := (r.sub hS).realization) rfl 1
        ((r.isCofibreSequence hS).areBasedHomotopyEquivalent_suspension hpiece).symm).trans heq⟩

end BurnsideCubeFunctor

end Canon.LinkHomology

end
