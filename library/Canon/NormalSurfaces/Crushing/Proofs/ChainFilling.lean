/-
Fillings of a closed chain of prisms.
-/
import Canon.NormalSurfaces.Crushing.Proofs.ChainOrbit
import Canon.NormalSurfaces.Crushing.Proofs.StepParts

/-!
# Fillings of a closed chain of prisms

The core of the filling is a hexagon times a line, read modulo a translation that renames the
sides of the hexagon by an even permutation; the strips lie over the three sides on which a
coordinate vanishes, the horizontal part over the three others.  Such a filling is the boundary of
the hexagon times a disc, a 3-sphere, unless the permutation is a rotation; then it is a free
quotient of this sphere of order three and has no potentials for this group.

## Main results

* `NormalSurfaces.Filling.nonempty_homeomorph_sphere_of_chain`.
-/

open Set Metric Topology Function

namespace NormalSurfaces

/-- A side of the hexagon times the disc. -/
private def sidePrism (c : ℝ) (i : Fin 3) : Set ((Fin 3 → ℝ) × ℂ) :=
  {w | w ∈ chainHexagon ∧ w i = c} ×ˢ closedBall (0 : ℂ) 1

/-- The sides of one kind times the disc. -/
private def sidePrisms (c : ℝ) : Set ((Fin 3 → ℝ) × ℂ) :=
  {w | w ∈ chainHexagon ∧ ∃ i, w i = c} ×ˢ closedBall (0 : ℂ) 1

/-- A side is among those of its kind. -/
private theorem sidePrism_subset (c : ℝ) (i : Fin 3) : sidePrism c i ⊆ sidePrisms c :=
  fun _ hp => ⟨⟨hp.1.1, i, hp.1.2⟩, hp.2⟩

/-- The sides of a special value lie on the boundary of the hexagon times the disc. -/
private theorem sidePrisms_subset {c : ℝ} (hc : c = 0 ∨ c = 3 / 4) :
    sidePrisms c ⊆ chainModel := by
  rintro p ⟨⟨hw, i, hi⟩, hz⟩
  refine ⟨hw, mem_closedBall_zero_iff.1 hz, .inr ⟨i, ?_⟩⟩
  rcases hc with rfl | rfl
  exacts [.inl hi, .inr hi]

/-- The hexagon times the circle lies on the boundary of the hexagon times the disc. -/
private theorem prod_sphere_subset_chainModel :
    chainHexagon ×ˢ sphere (0 : ℂ) 1 ⊆ chainModel := fun _ hp =>
  ⟨hp.1, (mem_sphere_zero_iff_norm.1 hp.2).le, .inl (mem_sphere_zero_iff_norm.1 hp.2)⟩

/-- A side of a special value times the disc is a compact part of the boundary. -/
private theorem isCompact_sidePrism {c : ℝ} (hc : c = 0 ∨ c = 3 / 4) (i : Fin 3) :
    IsCompact (sidePrism c i) ∧ sidePrism c i ⊆ chainModel :=
  ⟨(isCompact_chainHexagon.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)).prod (isCompact_closedBall _ _),
    (sidePrism_subset c i).trans (sidePrisms_subset hc)⟩

/-- An end of a side through zero. -/
private noncomputable def endPoint (i : Fin 3) (b : Bool) : Fin 3 → ℝ :=
  hexagonPoint 0 (1 / 4) (3 / 4) i (cond b 1 0)

/-- The disc over an end of a side through zero. -/
private noncomputable def endPrism (i : Fin 3) (b : Bool) : Set ((Fin 3 → ℝ) × ℂ) :=
  {endPoint i b} ×ˢ closedBall (0 : ℂ) 1

/-- An end of a side through zero is on a side at a corner. -/
private theorem endPoint_mem (i : Fin 3) (b : Bool) :
    endPoint i b ∈ chainHexagon ∧ endPoint i b i = 0 ∧ ∃ a, endPoint i b a = 3 / 4 :=
  have hv : IsHexagonSide 0 (1 / 4) (3 / 4) (3 / 4) := .inl ⟨rfl, rfl, rfl, rfl⟩
  ⟨hexagonPoint_mem hv i (by cases b <;> simp), (hexagonPoint_apply _ _ _ i _).1,
    (hexagonPoint_eq_other_iff hv i).2 (by cases b <;> simp)⟩

/-- The disc over an end lies in its side. -/
private theorem endPrism_subset (i : Fin 3) (b : Bool) : endPrism i b ⊆ sidePrism 0 i :=
  fun p hp => by
  obtain ⟨h1, h2⟩ := hp
  rw [mem_singleton_iff] at h1
  exact ⟨by rw [mem_ofPred_eq, h1]; exact ⟨(endPoint_mem i b).1, (endPoint_mem i b).2.1⟩, h2⟩

/-- A side through zero meets those at the corners over its ends. -/
private theorem sidePrism_inter_sidePrisms (i : Fin 3) :
    sidePrism 0 i ∩ sidePrisms (3 / 4) = endPrism i false ∪ endPrism i true := by
  have hv : IsHexagonSide 0 (1 / 4) (3 / 4) (3 / 4) := .inl ⟨rfl, rfl, rfl, rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro ⟨w, z⟩ ⟨⟨⟨hw, hi⟩, hz⟩, ⟨-, ha⟩, -⟩
    obtain ⟨s, -, rfl⟩ := exists_hexagonPoint_eq hv hw hi
    rcases (hexagonPoint_eq_other_iff hv i).1 ha with rfl | rfl
    exacts [.inl ⟨rfl, hz⟩, .inr ⟨rfl, hz⟩]
  · intro p hp
    obtain ⟨b, hb⟩ : ∃ b, p ∈ endPrism i b := hp.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    refine ⟨endPrism_subset i b hb, ?_, hb.2⟩
    rw [mem_singleton_iff.1 hb.1]
    exact ⟨(endPoint_mem i b).1, (endPoint_mem i b).2.2⟩

section Quotient

variable {M : Type} [TopologicalSpace M] {π : Equiv.Perm (Fin 3)} {n : ℕ}
  {Q : (Fin 3 → ℝ) × ℂ → M}
  (hQeq : ∀ a ∈ chainModel, ∀ b ∈ chainModel,
    (Q a = Q b ↔ ∃ k, (hexagonTurn π n)^[k] a = b))

omit [TopologicalSpace M] in
include hQeq in
/-- Images meet as the parts do, when one is invariant under the turn. -/
private theorem image_inter_of_invariant {A B : Set ((Fin 3 → ℝ) × ℂ)} (hA : A ⊆ chainModel)
    (hB : B ⊆ chainModel) (hI : ∀ (k : ℕ) p, p ∈ B → (hexagonTurn π n)^[k] p ∈ B) :
    Q '' A ∩ Q '' B = Q '' (A ∩ B) := by
  refine Subset.antisymm ?_ (image_inter_subset _ _ _)
  rintro _ ⟨⟨a, ha, rfl⟩, b, hb, h⟩
  obtain ⟨k, hk⟩ := (hQeq b (hB hb) a (hA ha)).1 h
  exact ⟨a, ⟨ha, hk ▸ hI k b hb⟩, rfl⟩

/-- The turns keep the sides of one kind. -/
private theorem hexagonTurn_iterate_mem_sidePrisms (π : Equiv.Perm (Fin 3)) (n : ℕ) (c : ℝ)
    (k : ℕ) (p : (Fin 3 → ℝ) × ℂ) (hp : p ∈ sidePrisms c) :
    (hexagonTurn π n)^[k] p ∈ sidePrisms c := by
  obtain ⟨⟨hw, i, hi⟩, hz⟩ := hp
  rw [hexagonTurn_iterate]
  exact ⟨⟨comp_mem_chainHexagon hw _, (π ^ k).symm i, by simpa using hi⟩,
    by simpa [norm_circlePoint] using hz⟩

/-- The turns keep the hexagon times the circle. -/
private theorem hexagonTurn_iterate_mem_prod_sphere (π : Equiv.Perm (Fin 3)) (n k : ℕ)
    (p : (Fin 3 → ℝ) × ℂ) (hp : p ∈ chainHexagon ×ˢ sphere (0 : ℂ) 1) :
    (hexagonTurn π n)^[k] p ∈ chainHexagon ×ˢ sphere (0 : ℂ) 1 := by
  rw [hexagonTurn_iterate]
  exact ⟨comp_mem_chainHexagon hp.1 _, by simpa [norm_circlePoint] using hp.2⟩

variable (hn : 0 < n) (hper : π ^ n = 1) (hfree : ∀ k, 0 < k → k < n → ∀ i, (π ^ k) i ≠ i)
  {J : Set (Fin 3)} (huniq : ∀ i ∈ J, ∀ j ∈ J, ∀ k : ℕ, (π ^ k) i = j → i = j)
  (hcov : ∀ i, ∃ j ∈ J, ∃ k : ℕ, (π ^ k) j = i)

omit [TopologicalSpace M] in
include hQeq hn hper hfree huniq in
/-- Two equivalent points on sides at representatives are equal. -/
private theorem eq_of_mem_sidePrism {c : ℝ} (hc : c = 0 ∨ c = 3 / 4) {i i' : Fin 3} (hi : i ∈ J)
    (hi' : i' ∈ J) {a b : (Fin 3 → ℝ) × ℂ} (ha : a ∈ sidePrism c i) (hb : b ∈ sidePrism c i')
    (h : Q a = Q b) : i = i' ∧ a = b := by
  obtain ⟨k, hk⟩ :=
    (hQeq a ((isCompact_sidePrism hc i).2 ha) b ((isCompact_sidePrism hc i').2 hb)).1 h
  have hk' := hk
  rw [hexagonTurn_iterate] at hk'
  have hb1 : a.1 ∘ ⇑(π ^ k) = b.1 := congrArg Prod.fst hk'
  have e : (π ^ k) i' = i :=
    eq_of_mem_chainHexagon ha.1.1 hc ((congrFun hb1 i').trans hb.1.2) ha.1.2
  have hii := huniq i' hi' i hi k e
  subst hii
  refine ⟨rfl, ?_⟩
  have hk0 : k % n = 0 := by
    by_contra hne
    refine hfree (k % n) (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hn) i' ?_
    rwa [← pow_eq_pow_mod k hper]
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk0
  rw [← hk, hexagonTurn_iterate, pow_mul π, hper,
    (circlePoint_one_pow_eq_one_iff hn _).2 ⟨m, rfl⟩]
  simp

omit [TopologicalSpace M] in
include hQeq hcov in
/-- The sides at representatives cover the image of all sides of their kind. -/
private theorem image_sidePrisms {c : ℝ} (hc : c = 0 ∨ c = 3 / 4) :
    Q '' sidePrisms c = ⋃ j : J, Q '' sidePrism c j := by
  refine Subset.antisymm ?_ (iUnion_subset fun j => image_mono (sidePrism_subset c j))
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := hp.1.2
  obtain ⟨j, hj, k, hk⟩ := hcov i
  have h := hexagonTurn_iterate_mem_sidePrisms π n c k p hp
  refine mem_iUnion.2 ⟨⟨j, hj⟩, (hexagonTurn π n)^[k] p, ?_,
    ((hQeq p (sidePrisms_subset hc hp) _ (sidePrisms_subset hc h)).2 ⟨k, rfl⟩).symm⟩
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  rw [hexagonTurn_iterate]
  simp [hk, hi]

variable [T2Space M] (hQc : ContinuousOn Q chainModel)

include hQeq hn hper hfree huniq hQc in
/-- The image of a side times the disc is a ball. -/
private theorem isBallPair_image_sidePrism {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d)
    (hc : c = 0 ∨ c = 3 / 4) (j : J) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (Q '' sidePrism c j)
      (Q '' {p | p.1 ∈ chainHexagon ∧ p.1 j = c ∧ ‖p.2‖ ≤ 1 ∧
        (‖p.2‖ = 1 ∨ ∃ a, p.1 a = d)}) := by
  have h := isBallPair_image_of_injOn (isBallPair_side hv j)
    (hQc.mono (isCompact_sidePrism hc (j : Fin 3)).2)
    fun a ha b hb h => (eq_of_mem_sidePrism hQeq hn hper hfree huniq hc j.2 j.2 ha hb h).2
  have hsub : {p : (Fin 3 → ℝ) × ℂ |
      p.1 ∈ chainHexagon ∧ p.1 j = c ∧ ‖p.2‖ ≤ 1 ∧ (‖p.2‖ = 1 ∨ ∃ a, p.1 a = d)} ⊆
        {w | w ∈ chainHexagon ∧ w j = c} ×ˢ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨⟨hp.1, hp.2.1⟩, mem_closedBall_zero_iff.2 hp.2.2.1⟩
  rwa [inter_eq_right.2 hsub] at h

omit [T2Space M] [TopologicalSpace M] in
include hQeq hcov in
/-- A side at the corners meets the core and the sides through zero along its rim. -/
private theorem image_sidePrism_inter (j : J) :
    Q '' sidePrism (3 / 4) j ∩
        (Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1) ∪ ⋃ i : J, Q '' sidePrism 0 i) =
      Q '' {p | p.1 ∈ chainHexagon ∧ p.1 j = 3 / 4 ∧ ‖p.2‖ ≤ 1 ∧
        (‖p.2‖ = 1 ∨ ∃ a, p.1 a = 0)} := by
  rw [← image_sidePrisms hQeq hcov (.inl rfl), ← image_union, image_inter_of_invariant hQeq
    (isCompact_sidePrism (.inr rfl) _).2
    (union_subset prod_sphere_subset_chainModel (sidePrisms_subset (.inl rfl)))
    fun k p hp => hp.imp (hexagonTurn_iterate_mem_prod_sphere π n k p)
      (hexagonTurn_iterate_mem_sidePrisms π n 0 k p)]
  congr 1
  ext p
  simp only [sidePrism, sidePrisms, mem_inter_iff, mem_union, mem_prod, mem_ofPred_eq,
    mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨⟨hw, hj⟩, hz⟩, ⟨-, h⟩ | ⟨⟨-, h⟩, -⟩⟩
    exacts [⟨hw, hj, hz, .inl h⟩, ⟨hw, hj, hz, .inr h⟩]
  · rintro ⟨hw, hj, hz, h | h⟩
    exacts [⟨⟨⟨hw, hj⟩, hz⟩, .inl ⟨hw, h⟩⟩, ⟨⟨⟨hw, hj⟩, hz⟩, .inr ⟨⟨hw, h⟩, hz⟩⟩]

omit [T2Space M] [TopologicalSpace M] in
include hQeq in
/-- A set of the model meets the core as it meets the hexagon times the circle. -/
private theorem image_inter_core {A : Set ((Fin 3 → ℝ) × ℂ)} (hA : A ⊆ chainModel) :
    Q '' A ∩ Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1) = Q '' (A ∩ chainHexagon ×ˢ sphere 0 1) :=
  image_inter_of_invariant hQeq hA prod_sphere_subset_chainModel
    (hexagonTurn_iterate_mem_prod_sphere π n)

omit [T2Space M] [TopologicalSpace M] in
include hQeq in
/-- The sides of one kind meet the core over their sides times the circle. -/
private theorem image_sidePrisms_inter_core {c : ℝ} (hc : c = 0 ∨ c = 3 / 4) :
    Q '' sidePrisms c ∩ Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1) =
      Q '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = c} ×ˢ sphere 0 1) := by
  rw [image_inter_core hQeq (sidePrisms_subset hc)]
  congr 1
  ext p
  exact ⟨fun hp => ⟨hp.1.1, hp.2.2⟩,
    fun hp => ⟨⟨hp.1, sphere_subset_closedBall hp.2⟩, hp.1.1, hp.2⟩⟩

omit [T2Space M] [TopologicalSpace M] in
/-- The hexagon times the circle and the sides cover the model. -/
private theorem image_core_union_sidePrisms (hQs : ∀ y, ∃ a ∈ chainModel, Q a = y) :
    Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1) ∪ Q '' sidePrisms 0 ∪ Q '' sidePrisms (3 / 4) =
      univ := by
  rw [← image_union, ← image_union]
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨a, ha, rfl⟩ := hQs y
  refine ⟨a, ?_, rfl⟩
  obtain ⟨hw, hz, h | ⟨i, hi | hi⟩⟩ := ha
  exacts [.inl (.inl ⟨hw, mem_sphere_zero_iff_norm.2 h⟩),
    .inl (.inr ⟨⟨hw, i, hi⟩, mem_closedBall_zero_iff.2 hz⟩),
    .inr ⟨⟨hw, i, hi⟩, mem_closedBall_zero_iff.2 hz⟩]

/-- The rim of a side through zero is its part on the circle and its ends. -/
private theorem sidePrism_rim (j : Fin 3) :
    sidePrism 0 j ∩ chainHexagon ×ˢ sphere (0 : ℂ) 1 ∪ (endPrism j false ∪ endPrism j true) =
      {p | p.1 ∈ chainHexagon ∧ p.1 j = 0 ∧ ‖p.2‖ ≤ 1 ∧ (‖p.2‖ = 1 ∨ ∃ a, p.1 a = 3 / 4)} := by
  rw [← sidePrism_inter_sidePrisms]
  ext p
  simp only [sidePrism, sidePrisms, mem_inter_iff, mem_union, mem_prod, mem_ofPred_eq,
    mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
  constructor
  · rintro (⟨⟨⟨hw, hj⟩, hz⟩, -, h⟩ | ⟨⟨⟨hw, hj⟩, hz⟩, ⟨-, h⟩, -⟩)
    exacts [⟨hw, hj, hz, .inl h⟩, ⟨hw, hj, hz, .inr h⟩]
  · rintro ⟨hw, hj, hz, h | h⟩
    exacts [.inl ⟨⟨⟨hw, hj⟩, hz⟩, hw, h⟩, .inr ⟨⟨⟨hw, hj⟩, hz⟩, ⟨hw, h⟩, hz⟩]

include hQeq hn hper hfree huniq hQc in
/-- The image of the disc over an end is a disc with rim on the core. -/
private theorem isBallPair_image_endPrism (j : J) (b : Bool) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (Q '' endPrism j b)
      (Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1)) := by
  have hsub := (endPrism_subset j b).trans (isCompact_sidePrism (.inl rfl) (j : Fin 3)).2
  have hC : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2))
      ((fun z => (endPoint j b, z)) '' closedBall (0 : ℂ) 1)
      ((fun z => (endPoint j b, z)) '' (closedBall (0 : ℂ) 1 ∩ sphere 0 1)) :=
    isBallPair_image_of_injOn isBallPair_closedBall_complex
      (continuous_const.prodMk continuous_id).continuousOn fun z _ z' _ h => congrArg Prod.snd h
  rw [← singleton_prod, ← singleton_prod] at hC
  obtain ⟨a, ha⟩ := isBallPair_image_of_injOn hC (hQc.mono hsub) fun p hp q hq h =>
    (eq_of_mem_sidePrism hQeq hn hper hfree huniq (.inl rfl) j.2 j.2 (endPrism_subset j b hp)
      (endPrism_subset j b hq) h).2
  have hset : endPrism j b ∩ ({endPoint j b} ×ˢ (closedBall (0 : ℂ) 1 ∩ sphere 0 1)) =
      endPrism j b ∩ chainHexagon ×ˢ sphere 0 1 :=
    Set.ext fun p => ⟨fun h => ⟨h.1, (endPrism_subset j b h.1).1.1, h.2.2.2⟩,
      fun h => ⟨h.1, h.1.1, h.1.2, h.2.2⟩⟩
  refine ⟨a, fun x => Iff.trans ?_ (ha x)⟩
  show (x : M) ∈ _ ↔ (x : M) ∈ Q '' (endPrism j b ∩ _)
  rw [hset, ← image_inter_core hQeq hsub]
  exact ⟨fun h => ⟨x.2, h⟩, And.right⟩

include hQeq hn hper hfree huniq hcov hQc in
/-- **The model filling**: in an orbit space of the boundary of the hexagon times the disc the
sides at representatives are the handles and the regions. -/
private theorem exists_modelFilling (hQs : ∀ y, ∃ a ∈ chainModel, Q a = y) :
    ∃ F₀ : Filling M J J, F₀.core = Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1) ∧
      (⋃ j, F₀.strip j) =
        Q '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 0} ×ˢ sphere (0 : ℂ) 1) ∧
      F₀.horizontal =
        Q '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 3 / 4} ×ˢ sphere (0 : ℂ) 1) ∧
      ∀ j, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F₀.region j) (F₀.rim j) := by
  let core : Set ((Fin 3 → ℝ) × ℂ) := chainHexagon ×ˢ sphere 0 1
  have hinj : ∀ {c : ℝ}, c = 0 ∨ c = 3 / 4 → ∀ {i i' : Fin 3}, i ∈ J → i' ∈ J →
      ∀ {a b}, a ∈ sidePrism c i → b ∈ sidePrism c i' → Q a = Q b → i = i' ∧ a = b :=
    eq_of_mem_sidePrism hQeq hn hper hfree huniq
  have himg : ∀ {A B : Set ((Fin 3 → ℝ) × ℂ)}, A ⊆ chainModel → B ⊆ chainModel →
      (∀ (k : ℕ) p, p ∈ B → (hexagonTurn π n)^[k] p ∈ B) → Q '' A ∩ Q '' B = Q '' (A ∩ B) :=
    image_inter_of_invariant hQeq
  have himgCore : ∀ {A : Set ((Fin 3 → ℝ) × ℂ)}, A ⊆ chainModel →
      Q '' A ∩ Q '' core = Q '' (A ∩ core) := fun hA =>
    himg hA prod_sphere_subset_chainModel (hexagonTurn_iterate_mem_prod_sphere π n)
  have hcover : ∀ {c}, c = 0 ∨ c = 3 / 4 → Q '' sidePrisms c = ⋃ j : J, Q '' sidePrism c j :=
    image_sidePrisms hQeq hcov
  have hv0 : IsHexagonSide 0 (1 / 4) (3 / 4) (3 / 4) := .inl ⟨rfl, rfl, rfl, rfl⟩
  have hv1 : IsHexagonSide (3 / 4) 0 (1 / 4) 0 := .inr ⟨rfl, rfl, rfl, rfl⟩
  have hend := sidePrism_inter_sidePrisms
  have hball : ∀ {c lo hi d}, IsHexagonSide c lo hi d → c = 0 ∨ c = 3 / 4 → ∀ j : J,
      BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (Q '' sidePrism c j)
        (Q '' {p | p.1 ∈ chainHexagon ∧ p.1 j = c ∧ ‖p.2‖ ≤ 1 ∧
          (‖p.2‖ = 1 ∨ ∃ a, p.1 a = d)}) :=
    isBallPair_image_sidePrism hQeq hn hper hfree huniq hQc
  have hrimball : ∀ j : J, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (Q '' sidePrism (3 / 4) j)
      (Q '' sidePrism (3 / 4) j ∩ (Q '' core ∪ ⋃ i : J, Q '' sidePrism 0 i)) := fun j => by
    rw [show _ = _ from image_sidePrism_inter hQeq hcov j]
    exact hball hv1 (.inr rfl) j
  let F₀ : Filling M J J :=
    { core := Q '' core
      strip := fun j => Q '' sidePrism 0 j ∩ Q '' core
      handle := fun j => Q '' sidePrism 0 j
      endDisc := fun j b => Q '' endPrism j b
      region := fun j => Q '' sidePrism (3 / 4) j
      isCompact_core := (isCompact_chainHexagon.prod (isCompact_sphere _ _)).image_of_continuousOn
        (hQc.mono prod_sphere_subset_chainModel)
      handle_ball := fun j => by
        have h := hball hv0 (.inl rfl) j
        convert h using 1
        rw [himgCore (isCompact_sidePrism (.inl rfl) _).2, ← image_union, ← image_union,
          union_assoc, sidePrism_rim]
      handle_inter_core := fun j => rfl
      disjoint_handle := fun i j hij => disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ =>
        hij (Subtype.ext (hinj (.inl rfl) i.2 j.2 ha hb (hay.trans hby.symm)).1)
      endDisc_subset := fun j b => image_mono (endPrism_subset j b)
      endDisc_disc := fun j b => by
        obtain ⟨a, ha⟩ := isBallPair_image_endPrism hQeq hn hper hfree huniq hQc j b
        refine ⟨a, fun x => Iff.trans ⟨fun h => h.2, fun h => ?_⟩ (ha x)⟩
        exact ⟨image_mono (endPrism_subset j b) x.2, h⟩
      disjoint_endDisc := fun j => disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ => by
        have h := (hinj (.inl rfl) j.2 j.2 (endPrism_subset j false ha) (endPrism_subset j true hb)
          (hay.trans hby.symm)).2
        have h' : endPoint j false = endPoint j true :=
          (mem_singleton_iff.1 ha.1).symm.trans ((congrArg Prod.fst h).trans
            (mem_singleton_iff.1 hb.1))
        exact zero_ne_one (hexagonPoint_injective hv0 j h')
      handle_inter_region := fun i k x hx => by
        have h : x ∈ Q '' sidePrism 0 i ∩ Q '' sidePrisms (3 / 4) :=
          ⟨hx.1, image_mono (sidePrism_subset _ _) hx.2⟩
        rw [himg (isCompact_sidePrism (.inl rfl) _).2 (sidePrisms_subset (.inr rfl))
          (hexagonTurn_iterate_mem_sidePrisms π n _), hend, image_union] at h
        exact h
      endDisc_subset_region := fun i b => by
        rw [← hcover (.inr rfl)]
        refine image_mono fun p hp => ?_
        exact ((hend i).superset (by cases b <;> simp [hp])).2
      isClosed_region := fun j => ((isCompact_sidePrism (.inr rfl) _).1.image_of_continuousOn
        (hQc.mono (isCompact_sidePrism (.inr rfl) _).2)).isClosed
      disjoint_region := fun i j hij => disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ =>
        hij (Subtype.ext (hinj (.inr rfl) i.2 j.2 ha hb (hay.trans hby.symm)).1)
      isConnected_rim := fun j => by
        obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (hrimball j)
        rw [← inter_assoc, inter_self] at e
        rw [isConnected_iff_connectedSpace]
        have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          isConnected_iff_connectedSpace.1
            (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
        exact e.symm.surjective.connectedSpace e.symm.continuous
      cover := by
        rw [← hcover (.inl rfl), ← hcover (.inr rfl)]
        exact image_core_union_sidePrisms hQs }
  have hcut := fun c hc => image_sidePrisms_inter_core hQeq (c := c) hc
  refine ⟨F₀, rfl, ?_, ?_, hrimball⟩
  · show (⋃ j : J, Q '' sidePrism 0 j ∩ Q '' core) = _
    rw [← iUnion_inter, ← hcover (.inl rfl), hcut 0 (.inl rfl)]
  · show Q '' core ∩ ⋃ j : J, Q '' sidePrism (3 / 4) j = _
    rw [← hcover (.inr rfl), inter_comm, hcut _ (.inr rfl)]

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

include hQeq hn hper hQc in
/-- **The map of the cores**: the turns of the hexagon times the circle are the translations of
the hexagon times the line. -/
private theorem exists_modelCoreMap {Φ : (Fin 3 → ℝ) × ℝ → X}
    (hΦ : ContinuousOn Φ (chainHexagon ×ˢ univ))
    (hΦeq : ∀ p ∈ chainHexagon ×ˢ (univ : Set ℝ), ∀ p' ∈ chainHexagon ×ˢ (univ : Set ℝ),
      Φ p = Φ p' ↔ ∃ m : ℤ, p'.2 = p.2 + m ∧ p'.1 = p.1 ∘ ⇑(π ^ m)) :
    ∃ h : M → X, ContinuousOn h (Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1)) ∧
      InjOn h (Q '' (chainHexagon ×ˢ sphere (0 : ℂ) 1)) ∧
      ∀ S : Set (Fin 3 → ℝ), S ⊆ chainHexagon → (∀ w ∈ S, ∀ σ : Equiv.Perm (Fin 3), w ∘ σ ∈ S) →
        h '' (Q '' (S ×ˢ sphere 0 1)) = Φ '' (S ×ˢ univ) := by
  let K : Set ((Fin 3 → ℝ) × ℝ) := chainHexagon ×ˢ Icc (0 : ℝ) n
  let A : (Fin 3 → ℝ) × ℝ → M := fun p => Q (p.1, circlePoint n p.2)
  have hKΦ : K ⊆ chainHexagon ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hAK : ∀ p ∈ K, (p.1, circlePoint n p.2) ∈ chainHexagon ×ˢ sphere (0 : ℂ) 1 := fun p hp =>
    ⟨hp.1, mem_sphere_zero_iff_norm.2 (norm_circlePoint n p.2)⟩
  have hAc : ContinuousOn A K := hQc.comp
    (continuous_fst.prodMk ((continuous_circlePoint n).comp continuous_snd)).continuousOn
    fun p hp => prod_sphere_subset_chainModel (hAK p hp)
  have hAB : ∀ p ∈ K, ∀ p' ∈ K, A p = A p' ↔ Φ p = Φ p' := by
    intro p hp p' hp'
    rw [hQeq _ (prod_sphere_subset_chainModel (hAK p hp)) _
      (prod_sphere_subset_chainModel (hAK p' hp')), hΦeq p (hKΦ hp) p' (hKΦ hp')]
    simp only [hexagonTurn_iterate, Prod.mk.injEq, ← circlePoint_nat, ← circlePoint_add]
    constructor
    · rintro ⟨k, h1, h2⟩
      obtain ⟨l, hl⟩ := (circlePoint_eq_iff hn).1 h2
      refine ⟨k + n * l, by push_cast; linarith, ?_⟩
      rw [← h1, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hper, one_zpow, mul_one]
    · rintro ⟨m, h1, h2⟩
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hn0.ne')
      have hm : m = k + n * (m / n) := by rw [← hk]; exact (Int.emod_add_mul_ediv m n).symm
      refine ⟨k, ?_, (circlePoint_eq_iff hn).2 ⟨m / n, ?_⟩⟩
      · rw [h2, hm, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hper, one_zpow, mul_one]
      · rw [h1]
        conv_lhs => rw [hm]
        push_cast
        ring
  obtain ⟨h, hhc, hhb, hhe⟩ := exists_factor
    (isCompact_chainHexagon.prod isCompact_Icc) hAc (hΦ.mono hKΦ) hAB
  -- the parts of the cores read on the compact piece
  have hread : ∀ S : Set (Fin 3 → ℝ), S ⊆ chainHexagon →
      (∀ w ∈ S, ∀ σ : Equiv.Perm (Fin 3), w ∘ σ ∈ S) →
      A '' (S ×ˢ Icc (0 : ℝ) n) = Q '' (S ×ˢ sphere 0 1) ∧
      h '' (Q '' (S ×ˢ sphere 0 1)) = Φ '' (S ×ˢ univ) := by
    intro S hS hSσ
    have e1 : A '' (S ×ˢ Icc (0 : ℝ) n) = Q '' (S ×ˢ sphere 0 1) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩
        exact ⟨_, ⟨hw, mem_sphere_zero_iff_norm.2 (norm_circlePoint n s)⟩, rfl⟩
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        obtain ⟨s, hs, rfl⟩ := exists_circlePoint_eq hn (mem_sphere_zero_iff_norm.1 hz)
        exact ⟨(w, s), ⟨hw, hs⟩, rfl⟩
    refine ⟨e1, ?_⟩
    rw [← e1, image_image, image_congr fun p hp => hhe p ⟨hS hp.1, hp.2⟩]
    refine Subset.antisymm (image_mono (prod_mono Subset.rfl (subset_univ _))) ?_
    rintro _ ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩
    refine ⟨(w ∘ ⇑(π ^ (-⌊s⌋)), s - ⌊s⌋), ⟨hSσ w hw _, sub_nonneg.2 (Int.floor_le s), ?_⟩, ?_⟩
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      linarith [Int.lt_floor_add_one s]
    · exact ((hΦeq (w, s) ⟨hS hw, trivial⟩ _ ⟨hS (hSσ w hw _), trivial⟩).2
        ⟨-⌊s⌋, by push_cast; ring, rfl⟩).symm
  have hcore :=
    (hread chainHexagon Subset.rfl fun w hw σ => comp_mem_chainHexagon hw σ).1
  exact ⟨h, hcore ▸ hhc, hcore ▸ hhb.injOn, fun S hS hSσ => (hread S hS hSσ).2⟩

end Quotient

namespace Filling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type*} [Finite ι] [Finite κ]
  (F : Filling X ι κ)

/-- A filling of a closed chain is an orbit space of the boundary of hexagon times disc. -/
private theorem exists_chain_model
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {π : Equiv.Perm (Fin 3)} {n : ℕ} (hn : 0 < n) (hper : π ^ n = 1)
    (hfree : ∀ k, 0 < k → k < n → ∀ i, (π ^ k) i ≠ i) {J : Set (Fin 3)}
    (hcov : ∀ i, ∃ j ∈ J, ∃ k : ℕ, (π ^ k) j = i)
    (huniq : ∀ i ∈ J, ∀ j ∈ J, ∀ k : ℕ, (π ^ k) i = j → i = j)
    {Φ : (Fin 3 → ℝ) × ℝ → X} (hΦ : ContinuousOn Φ (chainHexagon ×ˢ univ))
    (hrange : Φ '' (chainHexagon ×ˢ univ) = F.core)
    (hΦeq : ∀ p ∈ chainHexagon ×ˢ (univ : Set ℝ), ∀ p' ∈ chainHexagon ×ˢ (univ : Set ℝ),
      Φ p = Φ p' ↔ ∃ m : ℤ, p'.2 = p.2 + m ∧ p'.1 = p.1 ∘ ⇑(π ^ m))
    (hhor : F.horizontal = Φ '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 3 / 4} ×ˢ univ))
    (hstrip : ⋃ i, F.strip i = Φ '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 0} ×ˢ univ)) :
    ∃ (T : chainModel → chainModel) (q : chainModel → X), Continuous T ∧ T^[n] = id ∧
      (∀ k, 0 < k → k < n → ∀ e, T^[k] e ≠ e) ∧ Continuous q ∧ Surjective q ∧
      ∀ a b, q a = q b ↔ ∃ k, T^[k] a = b := by
  classical
  let T : chainModel → chainModel := (mapsTo_hexagonTurn π n).restrict _ _ _
  have hTval : ∀ (k : ℕ) (a : chainModel), (T^[k] a).1 = (hexagonTurn π n)^[k] a := fun k a => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  have hT₀c : Continuous (hexagonTurn π n) :=
    (continuous_pi fun i => (continuous_apply (π i)).comp continuous_fst).prodMk
      (continuous_const.mul continuous_snd)
  have hTc : Continuous T := hT₀c.restrict (mapsTo_hexagonTurn π n)
  have hTn : T^[n] = id := funext fun a => Subtype.ext <| by
    rw [hTval, hexagonTurn_iterate, hper, (circlePoint_one_pow_eq_one_iff hn n).2 dvd_rfl]
    simp
  have : CompactSpace chainModel := isCompact_iff_compactSpace.1 isCompact_chainModel
  obtain ⟨M, _, _, _, q, hqc, hqs, hqeq⟩ := exists_orbitSpace hTc hn hTn
  -- the quotient map on the model as a subset of hexagon times plane
  have hpt : ((fun _ => 1 / 3 : Fin 3 → ℝ), (1 : ℂ)) ∈ chainModel :=
    ⟨⟨⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩, by simp, .inl (by simp)⟩
  let Q : (Fin 3 → ℝ) × ℂ → M := fun p =>
    if hp : p ∈ chainModel then q ⟨p, hp⟩ else q ⟨_, hpt⟩
  have hQ : ∀ a : chainModel, Q a = q a := fun a => by simp [Q]
  have hQc : ContinuousOn Q chainModel := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hqc.congr fun a => (hQ a).symm
  have hQeq : ∀ a ∈ chainModel, ∀ b ∈ chainModel,
      (Q a = Q b ↔ ∃ k, (hexagonTurn π n)^[k] a = b) := fun a ha b hb => by
    rw [hQ ⟨a, ha⟩, hQ ⟨b, hb⟩, hqeq]
    simp only [Subtype.ext_iff, hTval]
  obtain ⟨F₀, hF₀, hs, hh, hball⟩ := exists_modelFilling hQeq hn hper hfree huniq hcov hQc
    fun y => let ⟨a, ha⟩ := hqs y; ⟨a, a.2, (hQ a).trans ha⟩
  have : Nonempty X := ⟨Φ ((fun _ => 1 / 3), 0)⟩
  obtain ⟨h, hhc, hhi, hread⟩ := exists_modelCoreMap hQeq hn hper hQc hΦ hΦeq
  have hperm : ∀ c : ℝ, ∀ w ∈ {w | w ∈ chainHexagon ∧ ∃ i, w i = c}, ∀ σ : Equiv.Perm (Fin 3),
      w ∘ σ ∈ {w | w ∈ chainHexagon ∧ ∃ i, w i = c} := fun c w ⟨hw, i, hi⟩ σ =>
    ⟨comp_mem_chainHexagon hw σ, σ.symm i, by simp [hi]⟩
  have hcore : h '' F₀.core = F.core := by
    rw [hF₀, hread _ Subset.rfl fun w hw σ => comp_mem_chainHexagon hw σ, hrange]
  have hs0 : h '' (⋃ j, F₀.strip j) = ⋃ i, F.strip i := by
    rw [hs, hread _ (fun w hw => hw.1) (hperm 0), hstrip]
  have hh0 : h '' F₀.horizontal = F.horizontal := by
    rw [hh, hread _ (fun w hw => hw.1) (hperm _), hhor]
  have hcone : ∀ k, IsConeOn (F.region k) (F.rim k) := fun k => by
    have h := isConeOn_of_isBallPair (hreg k)
    rwa [show F.region k ∩ F.rim k = F.rim k from inter_eq_right.2 inter_subset_left] at h
  obtain ⟨e⟩ := F₀.nonempty_homeomorph_of_cores F hball hcone (hF₀ ▸ hhc)
    (hcore ▸ (hF₀ ▸ hhi).bijOn_image) hs0 hh0
  refine ⟨T, e ∘ q, hTc, hTn, fun k hk hkn a ha => ?_, e.continuous.comp hqc,
    e.surjective.comp hqs, fun a b => by rw [comp_apply, comp_apply, e.injective.eq_iff, hqeq]⟩
  exact hexagonTurn_iterate_ne hn hfree hk hkn a.2
    ((hTval k a).symm.trans (congrArg Subtype.val ha))

/-- An even permutation of three letters is trivial or a free rotation. -/
private theorem eq_one_or_rotation : ∀ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = 1 →
    π = 1 ∨ π ^ 3 = 1 ∧ (∀ k : Fin 3, (k : ℕ) ≠ 0 → ∀ i, (π ^ (k : ℕ)) i ≠ i) ∧
      ∀ i, ∃ k : Fin 3, (π ^ (k : ℕ)) 0 = i := by
  decide

/-- **A filling of a closed chain of prisms with potentials of order three is a sphere.**  The
core is the image of the hexagon times the line, read modulo the unit translation combined with
an even renaming of the three coordinates; the strips lie over the sides where a coordinate
vanishes, the horizontal part over the others. -/
theorem nonempty_homeomorph_sphere_of_chain
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {π : Equiv.Perm (Fin 3)} (hπ : Equiv.Perm.sign π = 1)
    {Φ : (Fin 3 → ℝ) × ℝ → X} (hΦ : ContinuousOn Φ (chainHexagon ×ˢ univ))
    (hrange : Φ '' (chainHexagon ×ˢ univ) = F.core)
    (hΦeq : ∀ p ∈ chainHexagon ×ˢ (univ : Set ℝ), ∀ p' ∈ chainHexagon ×ˢ (univ : Set ℝ),
      Φ p = Φ p' ↔ ∃ m : ℤ, p'.2 = p.2 + m ∧ p'.1 = p.1 ∘ ⇑(π ^ m))
    (hhor : F.horizontal = Φ '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 3 / 4} ×ˢ univ))
    (hstrip : ⋃ i, F.strip i = Φ '' ({w | w ∈ chainHexagon ∧ ∃ i, w i = 0} ×ˢ univ))
    (hpot : HasPotentials (Multiplicative (ZMod 3)) X) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_chainModel
  have : CompactSpace chainModel := isCompact_iff_compactSpace.1 isCompact_chainModel
  rcases eq_one_or_rotation π hπ with rfl | ⟨hper, hfree, htrans⟩
  · obtain ⟨T, q, -, hT, -, hqc, hqs, hqeq⟩ := F.exists_chain_model hreg one_pos (pow_one 1)
      (fun k h h' => absurd h' (by omega)) (J := univ) (fun i => ⟨i, trivial, 0, rfl⟩)
      (fun i _ j _ k h => by simpa using h) hΦ hrange hΦeq hhor hstrip
    have hinj : Injective q := fun a b h => by
      obtain ⟨k, hk⟩ := (hqeq a b).1 h
      rw [← hk, show T^[k] = id by rw [← one_mul k, iterate_mul, hT, iterate_id], id_eq]
    exact ⟨(hqc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hinj, hqs⟩)).symm.trans e⟩
  · exfalso
    obtain ⟨T, q, hTc, hT, hTf, hqc, hqs, hqeq⟩ := F.exists_chain_model hreg (n := 3) three_pos
      hper (fun k h h' => hfree ⟨k, h'⟩ h.ne') (J := {0})
      (fun i => let ⟨k, hk⟩ := htrans i; ⟨0, rfl, (k : ℕ), hk⟩)
      (fun i hi j hj k _ => (mem_singleton_iff.1 hi).trans (mem_singleton_iff.1 hj).symm)
      hΦ hrange hΦeq hhor hstrip
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1
        (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have : ConnectedSpace chainModel := e.symm.surjective.connectedSpace e.symm.continuous
    exact not_hasPotentials_of_periodic (by norm_num) hTc hT hTf hqc hqs hqeq hpot

end Filling

end NormalSurfaces
