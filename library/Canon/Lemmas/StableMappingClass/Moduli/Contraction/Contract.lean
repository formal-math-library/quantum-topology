/-
Contraction of nodal limits to stable ones.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.RestrictedData
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.TailStep

/-!
# Contraction of the unstable spheres

Along a filter let curves get nearly within connected nodal data by maps that are holomorphic on
the collars at the special points.  Then they do so within the data without an unstable sphere,
which have one node fewer and the same genus and are connected; so after finitely many steps
they are nearly within stable data.

## Main results

* `StableMappingClass.Moduli.exists_stable_of_nearlyWithin`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- Along `l` curves are at every accuracy nearly within the data `w`, by maps holomorphic on the
collars. -/
private abbrev IsCollaredLimit {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}
    (w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ)
    (l : Filter (StableNodalCurve g n)) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
    ∃ h : X → D.carrier, IsNearlyWithinBy w r ε D h ∧
      ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((w s).symm '' ring r (1 / 2))

/-- A collared limit passes to a part on which nearly within holds by the same map. -/
private theorem IsCollaredLimit.restrict {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : TopologicalSpace.Opens X} [CompactSpace U] {ι ι' : Type*} [Finite ι']
    {w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
    {p : (ι' × Bool) ⊕ Fin n → U} {z : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
    {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n} (hz : IsCoordinateSystem p z)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z s).symm v : X) = (w (e s)).symm v)
    {l : Filter (StableNodalCurve g n)} (hlim : IsCollaredLimit w l)
    (hsame : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (ε : ℝ) (D : StableNodalCurve g n) (h : X → D.carrier),
      IsNearlyWithinBy w r ε D h → IsNearlyWithinBy z r ε D (h ∘ Subtype.val)) :
    IsCollaredLimit z l := by
  intro r hr ε hε
  obtain ⟨r₀, h₀, hr₀, hr₀r⟩ := (hsame.and (Ioo_mem_nhdsGT hr.1)).exists
  filter_upwards [hlim r₀ ⟨hr₀, hr₀r.le.trans hr.2⟩ ε hε] with D ⟨h, hh, hd⟩
  exact ⟨h ∘ Subtype.val, (h₀ ε D h hh).of_le hz hr₀ hr₀r.le hr.2,
    fun s => mdifferentiableOn_collar_restrict hsymm hr₀r.le s (hd (e s)) (eqOn_refl _ _)⟩

namespace NodalCurve

/-- The genus equation. -/
private abbrev HasGenus (g : ℕ) (C : NodalCurve n) : Prop :=
  (∑ᶠ K : ConnectedComponents C.carrier, Surface.genus {x // ConnectedComponents.mk x = K}) +
    C.nodes + 1 = g + Nat.card (ConnectedComponents C.carrier)

/-- Connected data with one node fewer, of the same genus, that are a collared limit. -/
private abbrev Contracts (g : ℕ) (C : NodalCurve n) (l : Filter (StableNodalCurve g n)) : Prop :=
  ∃ (C' : NodalCurve n) (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ),
    C'.nodes + 1 = C.nodes ∧ ConnectedSpace C'.Glued ∧ HasGenus g C' ∧
      IsCoordinateSystem (Sum.elim C'.branch C'.mark) z' ∧ IsCollaredLimit z' l

variable {C : NodalCurve n}

/-- The indices of the nodes other than one of them. -/
private theorem exists_others (k : Fin C.nodes) :
    ∃ φ : Fin (C.nodes - 1) → Fin C.nodes, Injective φ ∧ range φ = {k}ᶜ := by
  classical
  have h : Fintype.card {j // j ≠ k} = C.nodes - 1 := by simp
  refine ⟨Subtype.val ∘ (Fintype.equivFinOfCardEq h).symm,
    Subtype.val_injective.comp (Equiv.injective _), ?_⟩
  rw [range_comp, (Fintype.equivFinOfCardEq h).symm.range_eq_univ, image_univ]
  exact Subtype.range_coe.trans rfl

/-- The complement of a component, and the special points in it. -/
private theorem exists_rest {x : C.carrier} {y : C.carrier} (hy : y ∉ connectedComponent x)
    {S : Set ((Fin C.nodes × Bool) ⊕ Fin n)}
    (hS : C.specialSet ∩ connectedComponent x = Sum.elim C.branch C.mark '' S) :
    ∃ U : TopologicalSpace.Opens C.carrier, Nonempty U ∧ IsClopen (U : Set C.carrier) ∧
      (U : Set C.carrier)ᶜ = connectedComponent x ∧
      ∀ s, Sum.elim C.branch C.mark s ∈ U ↔ s ∉ S := by
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hc : IsClopen (connectedComponent x) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine ⟨⟨(connectedComponent x)ᶜ, hc.compl.2⟩, ⟨⟨y, hy⟩⟩, hc.compl, compl_compl _, fun s => ?_⟩
  refine not_congr ⟨fun h => ?_, fun h => (hS.symm.subset (mem_image_of_mem _ h)).2⟩
  have hs : Sum.elim C.branch C.mark s ∈ C.specialSet := by
    rcases s with p | i
    exacts [.inl (mem_range_self p), .inr (mem_range_self i)]
  obtain ⟨t, ht, hts⟩ := hS.subset ⟨hs, h⟩
  exact C.injective_special hts ▸ ht

/-- A function on the data without a sphere with one node extends by its value at the partner. -/
private theorem exists_extendBy {U : TopologicalSpace.Opens C.carrier} {k : Fin C.nodes}
    {b : Bool} {φ : Fin (C.nodes - 1) → Fin C.nodes} (hU : C.branch (k, !b) ∈ U ∧
      C.branch (k, b) ∉ U) (hφ : ∀ j β, C.branch (φ j, β) ∈ U) (hrange : range φ = {k}ᶜ)
    (F : U → Bool) (hF : ∀ j, F ⟨_, hφ j false⟩ = F ⟨_, hφ j true⟩) :
    ∃ c, ∀ p, extendBy U F c (C.branch p) = extendBy U F c (C.branch (p.1, !p.2)) := by
  refine ⟨F ⟨_, hU.1⟩, ?_⟩
  rintro ⟨m, β⟩
  by_cases h : m = k
  · subst h
    rcases Bool.eq_or_eq_not β b with rfl | rfl <;> simp [extendBy, hU.1, hU.2]
  obtain ⟨j, rfl⟩ : m ∈ range φ := hrange.symm.subset h
  simp only [extendBy, dif_pos (hφ j _)]
  cases β
  exacts [hF j, (hF j).symm]

variable [ConnectedSpace C.Glued] (hgenus : HasGenus g C)
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
  (hz : IsCoordinateSystem (Sum.elim C.branch C.mark) z) {l : Filter (StableNodalCurve g n)}
  (hlim : IsCollaredLimit z l) {x : C.carrier} (hgen : Surface.genus (connectedComponent x) = 0)
  {k : Fin C.nodes} {b : Bool} (hk : C.branch (k, !b) ∉ connectedComponent x)

include hgenus hz hgen in
/-- The data without the component of `x`, given the indices and the extension of functions. -/
private theorem contracts (k : Fin C.nodes) {U : TopologicalSpace.Opens C.carrier}
    (hne : Nonempty U)
    (hUc : IsClopen (U : Set C.carrier)) (hUK : (U : Set C.carrier)ᶜ = connectedComponent x)
    (e : (Fin (C.nodes - 1) × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n) (he : Injective e)
    (hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U)
    (hext : ∀ F : U → Bool,
      (∀ j, F ⟨_, hin (.inl (j, false))⟩ = F ⟨_, hin (.inl (j, true))⟩) →
      ∃ c, ∀ p, extendBy U F c (C.branch p) = extendBy U F c (C.branch (p.1, !p.2)))
    (hsame : ∀ z' : (Fin (C.nodes - 1) × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ,
      IsCoordinateSystem (fun s => (⟨_, hin s⟩ : U)) z' →
      (∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : C.carrier) = (z (e s)).symm v) →
      IsCollaredLimit z' l) :
    Contracts g C l := by
  obtain ⟨z', hz', hsymm⟩ := exists_restrict hz hUc he hin
  have hm : C.nodes - 1 + 1 = C.nodes := by have := k.pos; omega
  refine ⟨C.restrict U hUc.1 e he hin, z', hm, connected_restrict hUc fun F hF => ?_,
    (genus_restrict hUc (hUK ▸ isConnected_connectedComponent) (by rw [hUK]; exact hgen) hm
      hgenus).1, ?_, hsame z' hz' hsymm⟩
  · obtain ⟨c, hc⟩ := hext F hF
    exact ⟨c, fun j => hc (j, false)⟩
  · exact (funext restrict_special : Sum.elim (C.restrict U hUc.1 e he hin).branch
      (C.restrict U hUc.1 e he hin).mark = fun s => (⟨_, hin s⟩ : U)).symm ▸ hz'

include hgenus hz hlim hgen hk in
/-- **A sphere between two nodes is contracted.** -/
private theorem contract_bridge {k' : Fin C.nodes} {b' : Bool} (hne : k ≠ k')
    (hk' : C.branch (k', !b') ∉ connectedComponent x)
    (hS : C.specialSet ∩ connectedComponent x = {C.branch (k, b), C.branch (k', b')}) :
    Contracts g C l := by
  classical
  obtain ⟨U, hU0, hUc, hUK, hU⟩ :=
    exists_rest hk (S := {.inl (k, b), .inl (k', b')}) (by rw [hS, image_pair]; rfl)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hU
  obtain ⟨φ, hφ, hrange⟩ := exists_others k'
  have hφne : ∀ j, φ j ≠ k' := fun j => hrange.subset (mem_range_self j)
  let e : (Fin (C.nodes - 1) × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n :=
    Sum.elim (fun p => if φ p.1 = k ∧ p.2 = b then .inl (k', !b') else .inl (φ p.1, p.2)) .inr
  have hek : ∀ j, φ j = k → e (.inl (j, b)) = .inl (k', !b') := fun j h => by simp [e, h]
  have hei : ∀ j β, ¬(φ j = k ∧ β = b) → e (.inl (j, β)) = .inl (φ j, β) := fun j β h => by
    simp [e, h]
  have her : ∀ i, e (.inr i) = .inr i := fun _ => rfl
  have he : Injective e := by
    rintro (⟨j, β⟩ | i) (⟨j', β'⟩ | i') h
    · by_cases h1 : φ j = k ∧ β = b <;> by_cases h2 : φ j' = k ∧ β' = b
      · rw [hφ (h1.1.trans h2.1.symm), h1.2, h2.2]
      · rw [h1.2, hek j h1.1, hei j' β' h2] at h
        exact absurd (congrArg Prod.fst (Sum.inl.inj h)).symm (hφne j')
      · rw [h2.2, hek j' h2.1, hei j β h1] at h
        exact absurd (congrArg Prod.fst (Sum.inl.inj h)) (hφne j)
      · rw [hei j β h1, hei j' β' h2] at h
        obtain ⟨h3, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        rw [hφ h3]
    · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
    · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U := by
    rintro (⟨j, β⟩ | i)
    · by_cases h : φ j = k ∧ β = b
      · rw [h.2, hek j h.1, hU]
        exact ⟨by simp [hne.symm], by simp⟩
      · rw [hei j β h, hU]
        exact ⟨by simpa using h, by simp [hφne j]⟩
    · rw [her, hU]
      exact ⟨by simp, by simp⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.1.isCompact
  refine contracts hgenus hz hgen k hU0 hUc hUK e he hin (fun F hF => ?_) fun z' hz' hsymm =>
    hlim.restrict hz' hsymm (eventually_restrict_bridge C.injective_special hz hUc
      (hUK ▸ isConnected_connectedComponent) (by rw [hUK]; exact hgen) hne hU hφ hrange hsymm
      hek hei her)
  -- the extension
  obtain ⟨j₀, hj₀⟩ : k ∈ range φ := hrange.symm.subset hne
  have hkU : C.branch (k, !b) ∈ U := (hU (.inl (k, !b))).2 ⟨by simp, by simp [hne]⟩
  have hlU : C.branch (k', !b') ∈ U := (hU (.inl (k', !b'))).2 ⟨by simp [hne.symm], by simp⟩
  refine ⟨F ⟨_, hkU⟩, ?_⟩
  set c := F ⟨_, hkU⟩ with hc
  set G := fun p => extendBy U F c (C.branch p)
  have hG : ∀ s (hs : Sum.elim C.branch C.mark s ∈ U), ∀ p, s = .inl p → G p = F ⟨_, hs⟩ := by
    rintro _ hs p rfl
    exact dif_pos hs
  have hnode : ∀ j, F ⟨_, hin (.inl (j, b))⟩ = F ⟨_, hin (.inl (j, !b))⟩ := fun j => by
    cases b
    exacts [hF j, (hF j).symm]
  have hk0 : G (k, b) = c := dif_neg fun h => ((hU (.inl (k, b))).1 h).1 rfl
  have hk1 : G (k, !b) = c := dif_pos hkU
  have hl0 : G (k', b') = c := dif_neg fun h => ((hU (.inl (k', b'))).1 h).2 rfl
  have hl1 : G (k', !b') = c := by
    rw [hG _ (hin (.inl (j₀, b))) _ (hek j₀ hj₀), hnode, ← hk1]
    exact (hG _ (hin (.inl (j₀, !b))) _
      (by rw [hei j₀ (!b) (by simp), hj₀])).symm
  change ∀ p : Fin C.nodes × Bool, G p = G (p.1, !p.2)
  rintro ⟨m, β⟩
  by_cases h1 : m = k
  · subst h1
    rcases Bool.eq_or_eq_not β b with rfl | rfl <;> simp [hk0, hk1]
  by_cases h2 : m = k'
  · subst h2
    rcases Bool.eq_or_eq_not β b' with rfl | rfl <;> simp [hl0, hl1]
  obtain ⟨j, rfl⟩ : m ∈ range φ := hrange.symm.subset h2
  rw [hG _ (hin (.inl (j, β))) _ (hei j β fun h => h1 h.1),
    hG _ (hin (.inl (j, !β))) _ (hei j (!β) fun h => h1 h.1)]
  cases β
  exacts [hF j, (hF j).symm]

include hgenus hz hlim hgen hk in
/-- **A sphere with a node and a mark is contracted.** -/
private theorem contract_markedSphere {i₀ : Fin n}
    (hS : C.specialSet ∩ connectedComponent x = {C.branch (k, b), C.mark i₀}) :
    Contracts g C l := by
  classical
  obtain ⟨U, hU0, hUc, hUK, hU⟩ :=
    exists_rest hk (S := {.inl (k, b), .inr i₀}) (by rw [hS, image_pair]; rfl)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hU
  obtain ⟨φ, hφ, hrange⟩ := exists_others k
  have hφne : ∀ j, φ j ≠ k := fun j => hrange.subset (mem_range_self j)
  let e : (Fin (C.nodes - 1) × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n :=
    Sum.elim (fun p => .inl (φ p.1, p.2)) fun i => if i = i₀ then .inl (k, !b) else .inr i
  have hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β) := fun _ _ => rfl
  have he₀ : e (.inr i₀) = .inl (k, !b) := if_pos rfl
  have her : ∀ i, i ≠ i₀ → e (.inr i) = .inr i := fun i h => if_neg h
  have he : Injective e := by
    rintro (⟨j, β⟩ | i) (⟨j', β'⟩ | i') h
    · have h' := Prod.mk.inj (Sum.inl.inj h)
      exact congrArg Sum.inl (Prod.ext (hφ h'.1) h'.2)
    · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      exact absurd (congrArg Prod.fst (Sum.inl.inj h)) (hφne j)
    · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      exact absurd (congrArg Prod.fst (Sum.inl.inj h)).symm (hφne j')
    · simp only [e, Sum.elim_inr] at h
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · rw [Sum.inr.inj h]
  have hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U := by
    rintro (⟨j, β⟩ | i)
    · rw [hei, hU]
      exact ⟨by simp [hφne j], by simp⟩
    · by_cases h : i = i₀
      · rw [h, he₀, hU]
        exact ⟨by simp, by simp⟩
      · rw [her i h, hU]
        exact ⟨by simp, by simp [h]⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.1.isCompact
  refine contracts hgenus hz hgen k hU0 hUc hUK e he hin (fun F hF => ?_) fun z' hz' hsymm =>
    hlim.restrict hz' hsymm (eventually_restrict_markedSphere C.injective_special hz hUc
      (hUK ▸ isConnected_connectedComponent) (by rw [hUK]; exact hgen) hU hφ hrange hsymm
      hei he₀ her)
  exact exists_extendBy ⟨(hU (.inl (k, !b))).2 (by simp), fun h => ((hU (.inl (k, b))).1 h).1 rfl⟩
    (fun j β => hin (.inl (j, β))) hrange F hF

include hgenus hz hlim hgen hk in
/-- **An unmarked tail is contracted.** -/
private theorem contract_tail
    (hS : C.specialSet ∩ connectedComponent x = {C.branch (k, b)}) : Contracts g C l := by
  obtain ⟨U, hU0, hUc, hUK, hU⟩ :=
    exists_rest hk (S := {.inl (k, b)}) (by rw [hS, image_singleton]; rfl)
  simp only [mem_singleton_iff] at hU
  obtain ⟨φ, hφ, hrange⟩ := exists_others k
  have hφne : ∀ j, φ j ≠ k := fun j => hrange.subset (mem_range_self j)
  have hin : ∀ s, Sum.elim C.branch C.mark (Sum.map (Prod.map φ id) id s) ∈ U := by
    rintro (⟨j, β⟩ | i) <;> refine (hU _).2 ?_ <;> simp [hφne]
  refine contracts hgenus hz hgen k hU0 hUc hUK _ ((hφ.prodMap injective_id).sumMap injective_id)
    hin (fun F hF => ?_) fun z' hz' hsymm => forall_restrict_tail hz hz' hUc
      (hUK ▸ isConnected_connectedComponent) (by rw [hUK]; exact hgen) hU hφ hrange hsymm
      (fun _ _ => rfl) (fun _ => rfl) hlim
  exact exists_extendBy ⟨(hU (.inl (k, !b))).2 (by simp), fun h => (hU (.inl (k, b))).1 h rfl⟩
    (fun j β => hin (.inl (j, β))) hrange F hF

end NodalCurve

/-- **Nodal limits are made stable**: curves that along a filter get nearly within connected
nodal data of genus `g` by maps holomorphic on the collars get nearly within stable data. -/
theorem exists_stable_of_nearlyWithin (h2 : 2 < 2 * g + n) {l : Filter (StableNodalCurve g n)}
    (C : NodalCurve n) [ConnectedSpace C.Glued]
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier))
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim C.branch C.mark) z)
    (hlim : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
      ∃ h : C.carrier → D.carrier, IsNearlyWithinBy z r ε D h ∧
        ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2))) :
    ∃ (C' : StableNodalCurve g n)
      (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z' ∧
        ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z' r ε D := by
  induction hN : C.nodes using Nat.strong_induction_on generalizing C with
  | _ N ih => ?_
  have step : NodalCurve.Contracts g C l → _ := fun ⟨C', z', hm, hc, hg', hz', hl'⟩ =>
    have := hc
    ih C'.nodes (by omega) C' hg' hz' hl' rfl
  rcases stable_or_unstable_sphere C h2 hgenus with
    hs | ⟨x, hx, k, b, hk, hS | ⟨k', b', hne, hk', hS⟩ | ⟨i, hS⟩⟩
  · obtain ⟨C', z', hz', hC⟩ := exists_stableNodalCurve_of_stable C hgenus hs hz
    refine ⟨C', z', hz', fun r hr ε hε => ?_⟩
    filter_upwards [hlim r hr ε hε] with D ⟨h, hh, _⟩
    exact hC r ε D ⟨h, hh⟩
  · exact step (NodalCurve.contract_tail hgenus hz hlim hx hk hS)
  · exact step (NodalCurve.contract_bridge hgenus hz hlim hx hk hne hk' hS)
  · exact step (NodalCurve.contract_markedSphere hgenus hz hlim hx hk hS)

end StableMappingClass.Moduli
