/-
The necks and the discs over a cluster tree of branch values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.GenusSum
import Canon.Lemmas.StableMappingClass.Moduli.Compact.TreeEnds

/-!
# The pieces of a cluster tree

At a member where the tree separates, every end other than a lower one starts a piece of the
curve over one cell: the neck or disc below a child, or the outside of the largest zone.  The
cells are disjoint and with the bodies they cover, every lower end reads the piece of one upper
end, and every mark is the centre of a disc below a child with one point.  The pairing, the roots
of unity and the ends of the marks range over finite sets, so along an ultrafilter they are
constant.

## Main results

* `ClusterBodies.exists_isTreePieces`: the pieces at one member.
* `IsBranchedFamily.exists_treePieces`: the pieces with constant pairing, roots and marks.
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

open Cluster

variable {α : Type*} {g n m : ℕ} {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ} {l : Ultrafilter α} {δ : ℝ}

variable (f P δ) in
/-- The part of the curve over the cell that belongs to a label of the ends of a body: the neck
below a child, or the poles with the outside of the zone. -/
def cellOver (a : α) (S : Body l z) : Option (children l z S.1) → Set (D a).carrier
  | none => {y | y ∈ P a ∨ f a y ∉ zone z δ S.1 a}
  | some T => {y | y ∉ P a ∧ f a y ∈ neck z δ S.1 T.1 a}

namespace ClusterBodies

variable (B : ClusterBodies D f P z d l δ)

/-- A label at which pieces start: not at infinity of a body below the largest. -/
def IsPieceLabel (S : Body l z) (c : Option (children l z S.1)) : Prop :=
  c = none → S.1 = Finset.univ

/-- At the member `a` the parametrised pieces at the ends with label `c` of `S` fill the cell of
that label, are read by the map of the body and have the end's parameter below a child. -/
structure IsCellPieces (a : α) (S : Body l z) (c : Option (children l z S.1))
    (Γ : {b // B.label S b = c} → ℂ → (D a).carrier) : Prop where
  /-- The pieces are parametrised by local diffeomorphisms. -/
  regular : ∀ b, ∀ u ∈ B.endDomain ⟨S, b.1⟩ a, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ b) u
  /-- The parametrisations are injective. -/
  injOn : ∀ b, InjOn (Γ b) (B.endDomain ⟨S, b.1⟩ a)
  /-- The pieces are disjoint. -/
  disjoint : Pairwise (Disjoint on fun b => Γ b '' B.endDomain ⟨S, b.1⟩ a)
  /-- They fill the cell. -/
  union : ⋃ b, Γ b '' B.endDomain ⟨S, b.1⟩ a = cellOver f P δ a S c
  /-- The map of the body reads them near its ends. -/
  map_eq : ∀ b, ∀ u ∈ ring (1 / 4) 1,
    (B.map S a ((B.chart S b.1).symm u) : (D a).carrier) = Γ b u
  /-- Below a child they read the parameter of the end as a power. -/
  coord_eq : ∀ T, c = some T → ∀ b, ∀ u ∈ B.endDomain ⟨S, b.1⟩ a,
    endCoord (childCenter l z S.1 a) δ (1 / δ) (some T) (coord z S.1 a (f a (Γ b u))) =
      u ^ B.deg S b.1

/-- At an upper end the domain is a round annulus. -/
theorem endDomain_eq_ring {s : B.End} (hs : B.IsUpperEnd s) (a : α) :
    B.endDomain s a = ring (B.endModulus s a) 1 := by
  ext u
  simp [endDomain, ring, hs, and_comm]

/-- A neck starts on the annulus of its modulus. -/
theorem endDomain_upper {S : Body l z} {T : children l z S.1} (hT : 1 < T.1.card)
    (b : {b // B.label S b = some T}) (a : α) :
    B.endDomain ⟨S, b.1⟩ a =
      ring (neckModulus z δ S.1 T.1 a ^ ((B.deg S b.1 : ℝ)⁻¹)) 1 := by
  have hs : B.IsUpperEnd ⟨S, b.1⟩ := ⟨T, b.2, hT⟩
  have he : B.endModulus ⟨S, b.1⟩ a = neckModulus z δ S.1 T.1 a ^ ((B.deg S b.1 : ℝ)⁻¹) := by
    simp only [endModulus, b.2, Option.elim_some]
  rw [B.endDomain_eq_ring hs a, he]

/-- Every other piece starts on the disc. -/
theorem endDomain_cap {s : B.End} (hs : ¬B.IsUpperEnd s) (a : α) :
    B.endDomain s a = ball 0 1 := by
  ext u
  exact ⟨And.left, fun h => ⟨h, fun h' => absurd h' hs⟩⟩

variable [NeZero m]

/-- The pieces over one cell. -/
theorem exists_isCellPieces (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ) {a : α}
    (hD : IsSeparated l z δ d a) (S : Body l z)
    (hmap : IsBodyMap (X := B.carrier S) (E := offFinset (P a))
      (childCenter l z S.1 a) δ (1 / δ) (bodyRadius d) d (B.label S) (B.deg S) (B.chart S)
      (fun x => coord z S.1 a (f a x)) (B.map S a))
    (c : Option (children l z S.1)) :
    ∃ Γ, IsPieceLabel S c → B.IsCellPieces a S c Γ := by
  have := (hf.nonempty a).elim fun p _ => (⟨p⟩ : Nonempty (D a).carrier)
  rcases c with _ | T
  · by_cases hS : S.1 = Finset.univ
    · obtain ⟨Γ, -, h2, h3, h4, h5, h6⟩ := hf.exists_root_pieces hm hδ hD hS hmap (B.deg_mem S)
        (fun b => (B.chart_mem S b).2) (B.chart_disjoint S) (B.sum_deg S)
      have hdom : ∀ b : {b // B.label S b = none}, B.endDomain ⟨S, b.1⟩ a = ball 0 1 := fun b =>
        B.endDomain_cap (fun ⟨T, hT, _⟩ => Option.some_ne_none T (hT.symm.trans b.2)) a
      exact ⟨Γ, fun _ => ⟨fun b => by rw [hdom]; exact h2 b, fun b => by rw [hdom]; exact h3 b,
        by simp only [hdom]; exact h4, by simp only [hdom]; exact h5, h6,
        fun T h => absurd h (by simp)⟩⟩
    · exact ⟨fun _ _ => Classical.arbitrary _, fun h => absurd (h rfl) hS⟩
  by_cases hT : 1 < T.1.card
  · obtain ⟨Γ, h1, h2, h3, h4, h5, h6⟩ := hf.exists_neck_pieces hz hm hδ hD S.2.1 S.2.2
      hmap (B.deg_mem S) (fun b => (B.chart_mem S b).2) (B.chart_disjoint S) (B.sum_deg S) T hT
    have hdom := fun b => B.endDomain_upper (S := S) hT b a
    refine ⟨Γ, fun _ => ⟨fun b => by rw [hdom]; exact h2 b, fun b => by rw [hdom]; exact h3 b,
      by simp only [hdom]; exact h4, by simp only [hdom]; exact h5, h6, fun T' hT' b => ?_⟩⟩
    obtain rfl := Option.some.inj hT'
    rw [hdom]
    exact h1 b
  · obtain ⟨Γ, h1, h2, h3, h4, h5, h6⟩ := hf.exists_leaf_pieces hz hm hδ hD S.2.1 S.2.2
      hmap (B.deg_mem S) (fun b => (B.chart_mem S b).2) (B.chart_disjoint S) (B.sum_deg S) T
      (not_lt.1 hT)
    have hdom : ∀ b : {b // B.label S b = some T}, B.endDomain ⟨S, b.1⟩ a = ball 0 1 := fun b =>
      B.endDomain_cap (fun ⟨T', hT', hcard⟩ =>
        hT (Option.some.inj (hT'.symm.trans b.2) ▸ hcard)) a
    refine ⟨Γ, fun _ => ⟨fun b => by rw [hdom]; exact h2 b, fun b => by rw [hdom]; exact h3 b,
      by simp only [hdom]; exact h4, by simp only [hdom]; exact h5, h6, fun T' hT' b => ?_⟩⟩
    obtain rfl := Option.some.inj hT'
    rw [hdom]
    exact h1 b

/-- A body other than the largest is matched with the pieces of the neck above it. -/
theorem exists_parent_match (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hδ : 0 < δ) {a : α}
    (hD : IsSeparated l z δ d a) {Γ : B.End → ℂ → (D a).carrier}
    (hΓ : ∀ S c, IsPieceLabel S c → B.IsCellPieces a S c fun b => Γ ⟨S, b.1⟩)
    (U : Body l z) (hne : U.1 ≠ Finset.univ)
    (hmap : IsBodyMap (X := B.carrier U) (E := offFinset (P a))
      (childCenter l z U.1 a) δ (1 / δ) (bodyRadius d) d (B.label U) (B.deg U) (B.chart U)
      (fun x => coord z U.1 a (f a x)) (B.map U a)) :
    ∃ (S : Body l z) (T : children l z S.1), T.1 = U.1 ∧
      ∃ π : {b // B.label U b = none} → {b // B.label S b = some T},
        Bijective π ∧ (∀ b, B.deg S (π b).1 = B.deg U b.1) ∧
        ∃ ξ : {b // B.label U b = none} → ℂ, (∀ b, ξ b ^ B.deg U b.1 = 1) ∧
          ∀ b, ∀ w ∈ ring (1 / 4) 1, (B.map U a ((B.chart U b.1).symm w) : (D a).carrier) =
            Γ ⟨S, (π b).1⟩ ((B.endModulus ⟨S, (π b).1⟩ a : ℂ) / (ξ b * w)) := by
  obtain ⟨U, hU, hcard⟩ := U
  obtain ⟨S₀, hS₀, hc₀, hmem⟩ := exists_mem_children hz hU hne
  set S : Body l z := ⟨S₀, hS₀, hc₀⟩
  set T : children l z S₀ := ⟨U, hmem⟩
  obtain ⟨hd, hi, hdisj, hunion, -, hval⟩ := hΓ S (some T) fun h => absurd h (by simp)
  have hdom : ∀ b : {b // B.label S b = some T}, B.endDomain ⟨S, b.1⟩ a =
      ring (neckModulus z δ S₀ U a ^ ((B.deg S b.1 : ℝ)⁻¹)) 1 := fun b =>
    B.endDomain_upper (S := S) (T := T) hcard b a
  simp only [hdom] at hd hi hdisj hunion hval
  obtain ⟨π, hπ, hdeg, ξ, hξ, hmatch⟩ := hf.exists_child_match hδ hD hS₀ hc₀ T hcard hU
    (κ := fun b : {b // B.label S b = some T} => B.deg S b.1) (fun b => (B.deg_mem S b.1).1)
    (hval T rfl) hd hi hdisj hunion hmap (B.deg_mem ⟨U, hU, hcard⟩)
    (fun b => (B.chart_mem ⟨U, hU, hcard⟩ b).2) (B.chart_disjoint ⟨U, hU, hcard⟩)
    (B.sum_deg ⟨U, hU, hcard⟩)
  refine ⟨S, T, rfl, π, hπ, hdeg, ξ, hξ, fun b w hw => (hmatch b w hw).trans ?_⟩
  simp only [endModulus, (π b).2, Option.elim_some]
  rfl

/-- Every mark is the centre of a piece below a child with one point. -/
theorem exists_mark_end
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) {a : α}
    (hD : IsSeparated l z δ d a) {Γ : B.End → ℂ → (D a).carrier}
    (hΓ : ∀ S c, IsPieceLabel S c → B.IsCellPieces a S c fun b => Γ ⟨S, b.1⟩)
    {y : (D a).carrier} (hy : y ∉ P a) {j : Fin m} (hfy : f a y = z j a) :
    ∃ s : B.End, ¬B.IsUpperEnd s ∧ ¬B.IsLowerEnd s ∧ Γ s 0 = y := by
  have hne : ({j} : Finset (Fin m)) ≠ Finset.univ := fun he => by
    have := congrArg Finset.card he
    simp at this
    omega
  obtain ⟨S₀, hS₀, hc₀, hmem⟩ :=
    exists_mem_children hz (isCluster_singleton (z := z) (l := l) j) hne
  obtain ⟨-, hTS, hchildT⟩ := isCluster_of_mem_children hz hS₀ hc₀ hmem
  set S : Body l z := ⟨S₀, hS₀, hc₀⟩
  set T : children l z S₀ := ⟨{j}, hmem⟩
  have hcell : y ∈ cellOver f P δ a S (some T) := by
    refine ⟨hy, ?_, fun h => by simp [T] at h⟩
    rw [hfy]
    have h := (hD.points S₀ hS₀ hc₀ j).2 (hTS.subset (Finset.mem_singleton_self _))
    rwa [hchildT _ (Finset.mem_singleton_self _)] at h
  obtain ⟨-, -, -, hunion, -, hval⟩ := hΓ S (some T) fun h => absurd h (by simp)
  obtain ⟨b, u, hu, hbu⟩ := mem_iUnion.1 (hunion.symm.subset hcell)
  refine ⟨⟨S, b.1⟩, ?_, fun h => Option.some_ne_none T (b.2.symm.trans h.1), ?_⟩
  · rintro ⟨T', hT', hcard⟩
    obtain rfl := Option.some.inj (b.2.symm.trans hT')
    simp [T] at hcard
  · have h0 := hval T rfl b u hu
    simp only [hbu, hfy, endCoord, childCenter, T, center_singleton, sub_self, zero_div] at h0
    obtain rfl : u = 0 := pow_eq_zero_iff (B.deg_mem S b.1).1.ne' |>.1 h0.symm
    exact hbu

omit [NeZero m] in
/-- Two cells meet only if they are equal. -/
theorem eq_of_mem_cellOver {a : α} (hD : IsSeparated l z δ d a) {S S' : Body l z}
    {c : Option (children l z S.1)} {c' : Option (children l z S'.1)} (hc : IsPieceLabel S c)
    (hc' : IsPieceLabel S' c') {y : (D a).carrier} (hy : y ∈ cellOver f P δ a S c)
    (hy' : y ∈ cellOver f P δ a S' c') :
    (⟨S, c⟩ : Σ S : Body l z, Option (children l z S.1)) = ⟨S', c'⟩ := by
  rcases c with _ | T <;> rcases c' with _ | T' <;>
    simp only [cellOver, mem_ofPred_eq] at hy hy'
  · obtain rfl : S = S' := Subtype.ext ((hc rfl).trans (hc' rfl).symm)
    rfl
  · exact absurd (hc rfl ▸ (hD.owner S'.1 S'.2.1 S'.2.2 _ (.inr ⟨_, T'.2, hy'.2⟩)).1)
      (hy.resolve_left hy'.1)
  · exact absurd (hc' rfl ▸ (hD.owner S.1 S.2.1 S.2.2 _ (.inr ⟨_, T.2, hy.2⟩)).1)
      (hy'.resolve_left hy.1)
  · obtain ⟨-, huniq, hdisc⟩ := hD.owner S.1 S.2.1 S.2.2 _ (.inr ⟨_, T.2, hy.2⟩)
    obtain rfl : S' = S := Subtype.ext (huniq S'.1 S'.2.1 S'.2.2 (.inr ⟨_, T'.2, hy'.2⟩))
    obtain rfl : T' = T := Subtype.ext ((hdisc T.1 T.2 hy.2.1).2 T'.1 T'.2 hy'.2.1)
    rfl

/-- **The pieces at one member.** -/
theorem exists_isTreePieces (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ) {a : α}
    (hD : IsSeparated l z δ d a)
    (hmap : ∀ S : Body l z, IsBodyMap (X := B.carrier S) (E := offFinset (P a))
      (childCenter l z S.1 a) δ (1 / δ) (bodyRadius d) d (B.label S) (B.deg S) (B.chart S)
      (fun x => coord z S.1 a (f a x)) (B.map S a))
    {lab : Fin n → Fin m} (hlab : ∀ i, f a ((D a).mark i) = z (lab i) a) :
    ∃ π η ends Γ, B.IsTreePieces π η ends a Γ := by
  choose Γc hΓc using fun S c => B.exists_isCellPieces hf hz hm hδ hD S (hmap S) c
  let Γ : B.End → ℂ → (D a).carrier := fun s => Γc s.1 (B.label s.1 s.2) ⟨s.2, rfl⟩
  have hΓ : ∀ S c, IsPieceLabel S c → B.IsCellPieces a S c fun b => Γ ⟨S, b.1⟩ := by
    intro S c hc
    have he : (fun b : {b // B.label S b = c} => Γ ⟨S, b.1⟩) = Γc S c := by
      funext ⟨b, hb⟩
      subst hb
      rfl
    exact he ▸ hΓc S c hc
  have hvalid : ∀ s : B.End, ¬B.IsLowerEnd s → IsPieceLabel s.1 (B.label s.1 s.2) :=
    fun s hs hnone => by
      by_contra hne
      exact hs ⟨hnone, hne⟩
  have hcell : ∀ s : B.End, ¬B.IsLowerEnd s →
      Γ s '' B.endDomain s a ⊆ cellOver f P δ a s.1 (B.label s.1 s.2) := fun s hs y hy =>
    (hΓ _ _ (hvalid s hs)).union.subset (mem_iUnion.2 ⟨⟨s.2, rfl⟩, hy⟩)
  choose par child hchild π₀ hπ₀ hdeg ξ hξ hmatch using
    fun U hne => B.exists_parent_match hf hz hδ hD hΓ U hne (hmap U)
  let π₁ : {s // B.IsLowerEnd s} → {s // B.IsUpperEnd s} := fun c =>
    ⟨⟨par c.1.1 c.2.2, (π₀ c.1.1 c.2.2 ⟨c.1.2, c.2.1⟩).1⟩, child c.1.1 c.2.2,
      (π₀ c.1.1 c.2.2 ⟨c.1.2, c.2.1⟩).2, by rw [hchild]; exact c.1.1.2.2⟩
  have hsurj : ∀ (U : Body l z) (hne : U.1 ≠ Finset.univ) (S : Body l z) (T : children l z S.1),
      T.1 = U.1 → ∀ b (hT : B.label S b = some T) (hcard : 1 < T.1.card),
        ∃ c, π₁ c = ⟨⟨S, b⟩, T, hT, hcard⟩ := by
    intro U hne S T hTU
    obtain rfl : par U hne = S := by
      obtain ⟨i, hi, hiT⟩ := mem_children.1 (child U hne).2
      obtain ⟨j, hj, hjT⟩ := mem_children.1 T.2
      exact Subtype.ext (eq_of_child_eq_child hz (par U hne).2.1 S.2.1 (par U hne).2.2 S.2.2
        hi hj ((hiT.trans ((hchild U hne).trans hTU.symm)).trans hjT.symm))
    obtain rfl : child U hne = T := Subtype.ext ((hchild U hne).trans hTU.symm)
    intro b hT hcard
    obtain ⟨⟨b₀, hb₀⟩, he⟩ := (hπ₀ U hne).2 ⟨b, hT⟩
    exact ⟨⟨⟨U, b₀⟩, hb₀, hne⟩, Subtype.ext (by simp only [π₁, he])⟩
  have hπ : Bijective π₁ := by
    constructor
    · rintro ⟨⟨U, b⟩, hb⟩ ⟨⟨U', b'⟩, hb'⟩ he
      have he' := congrArg (fun s : {s // B.IsUpperEnd s} =>
        (B.label s.1.1 s.1.2).elim (∅ : Finset (Fin m)) Subtype.val) he
      simp only [π₁, (π₀ U hb.2 ⟨b, hb.1⟩).2, (π₀ U' hb'.2 ⟨b', hb'.1⟩).2, Option.elim_some,
        hchild] at he'
      obtain rfl : U = U' := Subtype.ext he'
      have h := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
      have hbb := congrArg Subtype.val ((hπ₀ U hb.2).1 (Subtype.ext h))
      simp only at hbb
      subst hbb
      rfl
    · rintro ⟨⟨S, b⟩, T, hT, hcard⟩
      obtain ⟨hTc, hTS, -⟩ := isCluster_of_mem_children hz S.2.1 S.2.2 T.2
      exact hsurj ⟨T.1, hTc, hcard⟩ (fun h => (hTS.trans_le (Finset.subset_univ _)).ne h)
        S T rfl b hT hcard
  choose ends hends using fun i => B.exists_mark_end hz hm hD hΓ (hf.mark_notMem a i) (hlab i)
  refine ⟨Equiv.ofBijective π₁ hπ, fun c => ξ c.1.1 c.2.2 ⟨c.1.2, c.2.1⟩, ends, Γ,
    fun c => ⟨hdeg _ c.2.2 ⟨c.1.2, c.2.1⟩, hξ _ c.2.2 ⟨c.1.2, c.2.1⟩⟩,
    fun s hs => (hΓ _ _ (hvalid s hs)).regular ⟨s.2, rfl⟩,
    fun s hs => (hΓ _ _ (hvalid s hs)).injOn ⟨s.2, rfl⟩, fun s s' hs hs' hne => ?_,
    fun s hs u hu S => ?_, fun y => ?_,
    fun s hs => (hΓ _ _ (hvalid s hs)).map_eq ⟨s.2, rfl⟩,
    fun c => hmatch c.1.1 c.2.2 ⟨c.1.2, c.2.1⟩, hends⟩
  · -- the cells are disjoint
    obtain ⟨S, b⟩ := s
    obtain ⟨S', b'⟩ := s'
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have he := eq_of_mem_cellOver (hD := hD) (hvalid _ hs) (hvalid _ hs') (hcell _ hs hy)
      (hcell _ hs' hy')
    obtain ⟨rfl, hll⟩ := Sigma.mk.inj he
    have hd : Disjoint (Γ ⟨S, b⟩ '' B.endDomain ⟨S, b⟩ a) (Γ ⟨S, b'⟩ '' B.endDomain ⟨S, b'⟩ a) :=
      (hΓ S (B.label S b) (hvalid _ hs)).disjoint (i := ⟨b, rfl⟩)
        (j := ⟨b', (eq_of_heq hll).symm⟩)
        fun h => hne (congrArg (Sigma.mk S) (congrArg Subtype.val h))
    exact Set.disjoint_left.1 hd hy hy'
  · -- they avoid the bodies
    obtain ⟨S', b⟩ := s
    have hc := hcell _ hs (mem_image_of_mem _ hu)
    rcases hl : B.label S' b with _ | T <;> simp only [hl, cellOver, mem_ofPred_eq] at hc
    · exact hc.imp_right fun h hb => h (hvalid _ hs hl ▸
        (hD.owner S.1 S.2.1 S.2.2 _ (.inl hb)).1)
    · refine .inr fun hb => ?_
      obtain ⟨-, huniq, hdisc⟩ := hD.owner S'.1 S'.2.1 S'.2.2 _ (.inr ⟨_, T.2, hc.2⟩)
      obtain rfl : S = S' := Subtype.ext (huniq S.1 S.2.1 S.2.2 (.inl hb))
      exact (hdisc T.1 T.2 hc.2.1).1 hb
  · -- they fill what the bodies leave
    have huniv : IsCluster l z (Finset.univ : Finset (Fin m)) ∧
        1 < (Finset.univ : Finset (Fin m)).card := ⟨isCluster_univ, by simpa using hm⟩
    have hin : ∀ (S : Body l z) (c : Option (children l z S.1)), IsPieceLabel S c →
        y ∈ cellOver f P δ a S c → ∃ s, ¬B.IsLowerEnd s ∧ y ∈ Γ s '' B.endDomain s a := by
      intro S c hc hy
      obtain ⟨b, hb⟩ := mem_iUnion.1 ((hΓ S c hc).union.symm.subset hy)
      exact ⟨⟨S, b.1⟩, fun h => h.2 (hc (b.2.symm.trans h.1)), hb⟩
    by_cases hroot : y ∈ P a ∨ f a y ∉ zone z δ Finset.univ a
    · exact .inr (hin ⟨_, huniv⟩ none (fun _ => rfl) hroot)
    rw [not_or, not_not] at hroot
    obtain ⟨S, hS, hcard, h | ⟨T, hT, h⟩⟩ := hD.cover _ hroot.2
    · exact .inl ⟨⟨S, hS, hcard⟩, hroot.1, h⟩
    · exact .inr (hin ⟨S, hS, hcard⟩ (some ⟨T, hT⟩) (fun h => absurd h (by simp)) ⟨hroot.1, h⟩)

end ClusterBodies

/-- **The pieces of a cluster tree.**  Along the ultrafilter one pairing of the lower with the
upper ends, one root of unity at each and one end for each mark serve eventually. -/
theorem IsBranchedFamily.exists_treePieces (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    (B : ClusterBodies D f P z d l δ) (lab : Fin n → Fin m)
    (hlab : ∀ᶠ a in l, ∀ i, f a ((D a).mark i) = z (lab i) a) :
    ∃ π η ends, ∀ᶠ a in l, ∃ Γ, B.IsTreePieces π η ends a Γ := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hev : ∀ᶠ a in l, ∃ π η ends Γ, B.IsTreePieces π η ends a Γ := by
    filter_upwards [eventually_isSeparated hz hm hδ hδ' hsep d,
      eventually_all.2 fun S => (B.eventually_map S 1 one_pos).mono fun a ha => ha.1, hlab]
      with a ha hmap hl
    exact B.exists_isTreePieces hf hz hm hδ ha hmap hl
  let K : Set (({s // B.IsLowerEnd s} ≃ {s // B.IsUpperEnd s}) ×
      ({s // B.IsLowerEnd s} → ℂ) × (Fin n → B.End)) :=
    univ ×ˢ ((Set.pi univ fun c => {x : ℂ | x ^ B.deg c.1.1 c.1.2 = 1}) ×ˢ univ)
  have hK : K.Finite := finite_univ.prod ((Set.Finite.pi fun c =>
    (Polynomial.nthRoots (B.deg c.1.1 c.1.2) (1 : ℂ)).toFinset.finite_toSet.subset fun x hx => by
      simpa [Polynomial.mem_nthRoots (B.deg_mem c.1.1 c.1.2).1] using hx).prod finite_univ)
  have h : ∀ᶠ a in l, ∃ k ∈ K, ∃ Γ, B.IsTreePieces k.1 k.2.1 k.2.2 a Γ :=
    hev.mono fun a ⟨π, η, ends, Γ, hΓ⟩ =>
      ⟨(π, η, ends), ⟨trivial, fun c _ => (hΓ.deg_eq c).2, trivial⟩, Γ, hΓ⟩
  obtain ⟨k, -, hk⟩ := (Ultrafilter.eventually_exists_mem_iff hK).1 h
  exact ⟨k.1, k.2.1, k.2.2, hk⟩

end StableMappingClass.Moduli
