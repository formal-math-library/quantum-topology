import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledTargetReaching
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints

/-!
# Filled surfaces known from shared points and degree

A surface without ends whose components join linked circles, and whose degree is at most one less
than the number of circles that are linked to none, is the surface that the links span. An arc
diagram filled with surfaces joins the circles through a point that the surfaces keep, so a filled
birth, death or saddle is known from the links of the points alone.

## Main results

* `Canon.BarNatan.Cobordism.spanned_components_eq_of_degree`;
* `Canon.ArcCode.sameComponent_fillCircle`;
* `Canon.ArcCode.nonempty_of_mem_fillCobordism`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum ComponentData
open scoped Classical

variable {S T : Smoothing 0}

/-- Without ends a component of an undotted surface has degree two less twice its genus less the
number of its circles. -/
theorem exists_genus {f : Cobordism S T} {p : ComponentData (Atom S T)} (hp : p ∈ f.components) :
    ∃ g : ℕ, p.degree = 2 - 2 * (g : ℤ) - p.boundary.card := by
  obtain ⟨-, g, hg⟩ := f.isSurface p hp
  have hw : walls p = ∅ := Finset.eq_empty_of_isEmpty _
  have hb : boundaryCircles p = p.boundary.card := by
    rw [boundaryCircles, hw, Finset.image_empty, Finset.card_empty, add_zero]
    conv_rhs => rw [← Finset.card_toLeft_add_card_toRight,
      ← Finset.card_toLeft_add_card_toRight (u := p.boundary.toRight)]
    have : p.boundary.toRight.toRight = ∅ := hw
    rw [this, Finset.card_empty, add_zero]
  rw [hb, hw, Finset.card_empty] at hg
  exact ⟨g, by push_cast at hg; linarith⟩

/-- An undotted surface without closed components whose components join linked circles is spanned
by the links if all circles but a set `U` are linked and the degree is at least `|U| - 1`. -/
theorem spanned_components_eq_of_degree (f : Cobordism S T) (hf : f.IsUndotted)
    (hne : ∀ p ∈ f.components, p.boundary.Nonempty) (L : S.Circle → T.Circle → Prop)
    (handles : Atom S T → ℕ) (hh : ∀ a, handles a = 0)
    (hL : ∀ C X, L C X → SameComponent f.components (inl C) (inr (inl X)))
    (U : Finset (Atom S T))
    (hU : ∀ a, a ∉ U → ∃ C X, L C X ∧ (a = inl C ∨ a = inr (inl X)))
    (hdeg : (U.card : ℤ) ≤ f.degree + 1) :
    (spanned L handles).components = f.components := by
  -- the classes of links lie in components, and a circle outside `U` is not alone in its class
  have hclosed : ∀ p ∈ f.components, ∀ C X, L C X →
      (inl C ∈ p.boundary ↔ inr (inl X) ∈ p.boundary) := fun p hp C X h => by
    obtain ⟨q, hq, hC, hX⟩ := hL C X h
    exact ⟨fun h' => f.isSeparated.eq_of_mem hp hq h' hC ▸ hX,
      fun h' => f.isSeparated.eq_of_mem hp hq h' hX ▸ hC⟩
  have hsub : ∀ p ∈ f.components, ∀ a ∈ p.boundary, linkClass L a ⊆ p.boundary :=
    fun p hp a ha b hb => (label_eq_of_mem_linkClass L (G := fun x => x ∈ p.boundary)
      (fun C X h => propext (hclosed p hp C X h)) hb).mp ha
  have hpair : ∀ a, a ∉ U → ∃ b ∈ linkClass L a, b ≠ a := by
    intro a ha
    obtain ⟨C, X, h, e⟩ := hU a ha
    have h' := linkClass_eq_of_link L h
    rcases e with rfl | rfl
    · exact ⟨_, (linkClass_eq_iff L).1 h', inr_ne_inl⟩
    · exact ⟨_, (linkClass_eq_iff L).1 h'.symm, inl_ne_inr⟩
  let u : ComponentData (Atom S T) → ℕ := fun p => (p.boundary.filter (· ∈ U)).card
  have hu : ∀ p, u p ≤ p.boundary.card := fun p => Finset.card_filter_le _ _
  have hout : ∀ p, u p < p.boundary.card → ∃ a ∈ p.boundary, a ∉ U := fun p h => by
    by_contra hc
    push Not at hc
    exact h.ne (congrArg Finset.card (Finset.filter_eq_self.2 hc))
  have htwo : ∀ p ∈ f.components, u p < p.boundary.card → 2 ≤ p.boundary.card := by
    intro p hp h
    obtain ⟨a, ha, haU⟩ := hout p h
    obtain ⟨b, hb, hab⟩ := hpair a haU
    exact Finset.one_lt_card.2 ⟨b, hsub p hp a ha hb, a, ha, hab⟩
  let δ : ComponentData (Atom S T) → ℤ := fun p => (u p : ℤ) - p.degree
  have hnonneg : ∀ p ∈ f.components, 0 ≤ δ p := by
    intro p hp
    obtain ⟨g, hg⟩ := exists_genus hp
    have := (hne p hp).card_pos
    simp only [δ]
    rcases eq_or_lt_of_le (hu p) with h | h
    · omega
    · have := htwo p hp h
      omega
  have hsum : (f.components.map δ).sum ≤ 1 := by
    have h₁ : (f.components.map δ).sum =
        (f.components.map fun p => (u p : ℤ)).sum - (f.components.map ComponentData.degree).sum :=
      Multiset.sum_map_sub
    have h₂ : (f.components.map fun p => (u p : ℤ)).sum = U.card := by
      have hone : ∀ a : Atom S T,
          (f.components.map fun p => if a ∈ p.boundary then (1 : ℤ) else 0).sum = 1 := fun a => by
        have h := f.countP_eq_one a
        suffices ∀ M : Multiset (ComponentData (Atom S T)),
            (M.map fun p => if a ∈ p.boundary then (1 : ℤ) else 0).sum =
              M.countP fun p => a ∈ p.boundary by rw [this, h, Nat.cast_one]
        intro M
        induction M using Multiset.induction with
        | empty => simp
        | cons q M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
          split_ifs <;> simp [add_comm]
      calc (f.components.map fun p => (u p : ℤ)).sum
          = (f.components.map fun p => ∑ a ∈ U, if a ∈ p.boundary then (1 : ℤ) else 0).sum := by
            refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
            rw [Finset.sum_boole]
            exact congrArg _ (congrArg Finset.card (Finset.ext fun a => by simp [and_comm]))
        _ = ∑ a ∈ U, (f.components.map fun p => if a ∈ p.boundary then (1 : ℤ) else 0).sum :=
            Multiset.sum_map_sum
        _ = U.card := by simp [hone]
    have h₃ : (f.components.map ComponentData.dots).sum = 0 :=
      Multiset.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
        exact hf p hp
    rw [Cobordism.degree, h₃, Nat.cast_zero, mul_zero, sub_zero] at hdeg
    omega
  -- so each component is one class and has no genus
  have hone : ∀ p ∈ f.components, δ p ≤ 1 := fun p hp => by
    refine le_trans (Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem δ hp)) hsum
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    exact hnonneg q hq
  have hkey : ∀ p ∈ f.components, p.degree = 2 - (p.boundary.card : ℤ) ∧
      ∀ a ∈ p.boundary, linkClass L a = p.boundary := by
    intro p hp
    obtain ⟨g, hg⟩ := exists_genus hp
    have h1 : (u p : ℤ) - p.degree ≤ 1 := hone p hp
    have h0 := (hne p hp).card_pos
    rcases eq_or_lt_of_le (hu p) with h | h
    · refine ⟨by omega, fun a ha => (hsub p hp a ha).antisymm fun b hb => ?_⟩
      rw [Finset.card_le_one.1 (by omega : p.boundary.card ≤ 1) b hb a ha]
      exact (mem_linkClass L).2 (.refl a)
    have h2 := htwo p hp h
    refine ⟨by omega, fun a ha => ?_⟩
    obtain ⟨c, hc, hcU⟩ := hout p h
    obtain ⟨c', hc', hne'⟩ := hpair c hcU
    suffices hK : linkClass L c = p.boundary from
      ((linkClass_eq_iff L).2 (hK ▸ ha : a ∈ linkClass L c)).symm.trans hK
    refine (hsub p hp c hc).antisymm fun b hb => ?_
    by_contra hbc
    have hcc : c ∈ linkClass L c := (mem_linkClass L).2 (.refl c)
    have h3 : ({c, c', b} : Finset (Atom S T)).card = 3 :=
      Finset.card_eq_three.2 ⟨c, c', b, hne'.symm, fun e => hbc (e ▸ hcc),
        fun e => hbc (e ▸ hc'), rfl⟩
    have h3' : ({c, c', b} : Finset (Atom S T)) ⊆ p.boundary :=
      Finset.insert_subset hc (Finset.insert_subset (hsub p hp c hc hc')
        (Finset.singleton_subset_iff.2 hb))
    by_cases hbU : b ∈ U
    · have : 0 < u p := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbU⟩⟩
      have := Finset.card_le_card h3'
      omega
    · obtain ⟨b', hb', hbb'⟩ := hpair b hbU
      have hb'c : b' ∉ linkClass L c := fun hh' => hbc ((linkClass_eq_iff L).1
        (((linkClass_eq_iff L).2 hh').trans ((linkClass_eq_iff L).2 hb').symm))
      have hnot : b' ∉ ({c, c', b} : Finset (Atom S T)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hb'c (e ▸ hcc), fun e => hb'c (e ▸ hc'), hbb'⟩
      have := Finset.card_le_card (Finset.insert_subset (hsub p hp b hb hb') h3')
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
  refine eq_of_forall_mem (spanned L handles).countP_eq_one f.countP_eq_one (fun p hp => ?_) hne
    fun p hp => ?_
  all_goals
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  · exact ⟨a, (mem_linkClass L).2 (.refl a)⟩
  obtain ⟨p, hp, ha⟩ := f.exists_mem_component a
  refine Eq.subst (motive := (· ∈ f.components)) (?_ : p = _) hp
  symm
  rw [(hkey p hp).2 a ha]
  refine ComponentData.ext rfl ?_ (hf p hp).symm
  rw [(hkey p hp).1]
  simp [hh]

end Canon.BarNatan.Cobordism

namespace Canon.ArcCode

open BarNatan BarNatan.Smoothing BarNatan.ComponentData Sum

variable {d : ℕ} {k : Fin d → ℕ} (A : ArcCode k 0) {S T : ∀ i, Smoothing (k i)}
  (f : ∀ i, Cobordism (S i) (T i))
  {Q : ComponentData (A.FillLabel S T)}
  (hQ : Q ∈ amalgamate
    (A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T))

include hQ in
/-- A glued component over a marked point holds the circles through it at both ends. -/
theorem circles_mem_of_pointLabel_mem (x : Point k 0) (hx : A.pointLabel S T x ∈ Q.boundary) :
    inl (inl (Component.toCircle (A.pointComponent S x))) ∈ Q.boundary ∧
      inl (inr (inl (Component.toCircle (A.pointComponent T x)))) ∈ Q.boundary := by
  have loop : ∀ R : ∀ i, Smoothing (k i), ∃ C : A.HoleLoop R, x ∈ A.loopPoints R C ∧
      Component.toCircle (A.pointComponent R x) = inr (inl C) := fun R => by
    obtain ⟨C, hC⟩ := exists_eqvGen_loopPoint (D := A) (S := R) (x := x) fun o => o.elim0
    exact ⟨C, loopPoints_eq_orbitSet (loopPoint_mem C) ▸ mem_orbitSet.2 hC,
      congrArg Component.toCircle (A.pointComponent_of_loop R hC)⟩
  obtain ⟨C, hC, eC⟩ := loop S
  obtain ⟨X, hX, eX⟩ := loop T
  rw [eC, eX]
  have piece : ∀ {z : A.FillLabel S T} {P : Finset (Point k 0)}, x ∈ P →
      (⟨insert z (P.image (A.pointLabel S T)), 0, 0⟩ : ComponentData (A.FillLabel S T)) ∈
        A.joiningPieces S T → z ∈ Q.boundary := fun hP hp =>
    mem_boundary_of_share hQ (Multiset.mem_add.2 (.inr hp))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)) (Finset.mem_insert_self _ _) hx
  exact ⟨piece hC (A.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))),
    piece hX (A.mem_joiningPieces.2 (.inr (.inr (.inr ⟨X, rfl⟩))))⟩

include hQ in
/-- A glued component over a circle or an end of the source in a hole holds its filled circle. -/
theorem sourceCircle_mem {i : Fin d} (u : (S i).Circle ⊕ Fin (k i))
    (hu : A.holeLabel S T i (Sum.map id inr u) ∈ Q.boundary) :
    inl (inl (Component.toCircle (A.holeComponent S i (Quot.mk _ u)))) ∈ Q.boundary := by
  rcases u with c | o
  exacts [hu, (A.circles_mem_of_pointLabel_mem f hQ (inl ⟨i, o⟩) hu).1]

include hQ in
/-- A glued component over a circle or an end of the target in a hole holds its filled circle. -/
theorem targetCircle_mem {i : Fin d} (v : (T i).Circle ⊕ Fin (k i))
    (hv : A.holeLabel S T i (inr v) ∈ Q.boundary) :
    inl (inr (inl (Component.toCircle (A.holeComponent T i (Quot.mk _ v))))) ∈ Q.boundary := by
  rcases v with c | o
  exacts [hv, (A.circles_mem_of_pointLabel_mem f hQ (inl ⟨i, o⟩) hv).2]

/-- The circles through a point at the two ends of a filled surface lie on one component, if the
surfaces in the holes join the components through that point at their ends. -/
theorem sameComponent_fillCircle {P : Fin d → Type} (τ : ∀ i, P i → (S i).Component)
    (τ' : ∀ i, P i → (T i).Component)
    (hkeep : ∀ i q, ∃ p ∈ (f i).components, ∃ u v, Quot.mk _ u = τ i q ∧ Quot.mk _ v = τ' i q ∧
      Sum.map id inr u ∈ p.boundary ∧ inr v ∈ p.boundary)
    (s : A.FillSpot P) :
    SameComponent (A.fillCobordism f).components
      (inl (Component.toCircle (A.fillComponent S τ s)))
      (inr (inl (Component.toCircle (A.fillComponent T τ' s)))) := by
  suffices ∃ Q ∈ amalgamate (A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T),
      inl (inl (Component.toCircle (A.fillComponent S τ s))) ∈ Q.boundary ∧
        inl (inr (inl (Component.toCircle (A.fillComponent T τ' s)))) ∈ Q.boundary from
    let ⟨Q, hQ, h, h'⟩ := this
    ⟨Q.comap inl, Multiset.mem_map_of_mem _ hQ, (mem_comap_boundary _).2 h,
      (mem_comap_boundary _).2 h'⟩
  have cover : ∀ p ∈ A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T,
      ∀ a ∈ p.boundary, ∃ Q ∈ amalgamate (A.holePieces S T (fun i => (f i).components) +
        A.joiningPieces S T), a ∈ Q.boundary := fun p hp a ha =>
    exists_mem_amalgamate_iff.2 ⟨p, hp, ha⟩
  rcases s with (⟨i, q⟩ | x) | c
  · obtain ⟨p, hp, u, v, hu, hv, hup, hvp⟩ := hkeep i q
    have hmem : p.map (A.holeLabel S T i) ∈
        A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T :=
      Multiset.mem_add.2 (.inl (Multiset.mem_bind.2 ⟨i, Finset.mem_univ i,
        Multiset.mem_map_of_mem _ hp⟩))
    obtain ⟨Q, hQ, huQ⟩ := cover _ hmem _ (Finset.mem_image_of_mem _ hup)
    refine ⟨Q, hQ, ?_, ?_⟩
    · show inl (inl (Component.toCircle (A.holeComponent S i (τ i q)))) ∈ Q.boundary
      rw [← hu]
      exact A.sourceCircle_mem f hQ u huQ
    · show inl (inr (inl (Component.toCircle (A.holeComponent T i (τ' i q))))) ∈ Q.boundary
      rw [← hv]
      exact A.targetCircle_mem f hQ v (mem_boundary_of_share hQ hmem
        (Finset.mem_image_of_mem _ hup) (Finset.mem_image_of_mem _ hvp) huQ)
  · obtain ⟨Q, hQ, hxQ⟩ := cover
      ⟨({x, A.arc x} : Finset (Point k 0)).image (A.pointLabel S T), 0, 0⟩
      (Multiset.mem_add.2 (.inr (A.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))))
      (A.pointLabel S T x) (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    exact ⟨Q, hQ, A.circles_mem_of_pointLabel_mem f hQ x hxQ⟩
  · have hmem : (⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩ :
        ComponentData (A.FillLabel S T)) ∈
          A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T :=
      Multiset.mem_add.2 (.inr (A.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))
    obtain ⟨Q, hQ, hcQ⟩ := cover _ hmem _ (Finset.mem_insert_self _ _)
    exact ⟨Q, hQ, hcQ, mem_boundary_of_share hQ hmem (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcQ⟩

/-- Surfaces without closed components fill to one without. -/
theorem nonempty_of_mem_fillCobordism (hf : ∀ i, ∀ p ∈ (f i).components, p.boundary.Nonempty)
    {q : ComponentData (Atom (A.fillSmoothing S) (A.fillSmoothing T))}
    (hq : q ∈ (A.fillCobordism f).components) : q.boundary.Nonempty := by
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  have hpieces : ∀ p ∈ A.holePieces S T (fun i => (f i).components) + A.joiningPieces S T,
      p.boundary.Nonempty := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain ⟨i, -, hp⟩ := Multiset.mem_bind.1 hp
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
      exact (hf i r hr).image _
    · rcases A.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
      all_goals exact Finset.insert_nonempty _ _
  obtain ⟨z, hz⟩ := nonempty_of_mem_amalgamate hpieces hQ
  rcases z with z | ⟨i, o⟩
  · exact ⟨z, (mem_comap_boundary _).2 hz⟩
  · exact ⟨_, (mem_comap_boundary _).2
      (A.circles_mem_of_pointLabel_mem f hQ (inl ⟨i, o⟩) hz).1⟩

end Canon.ArcCode

end
