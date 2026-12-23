/-
Finite families of discs cutting a ball, carried onto one another.
-/
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Discs cutting a ball

Let `S` be the boundary sphere of a ball `X`.  A *cut* of `X` is a disc `D` which divides `X`
into two balls, both with connected boundary off `D`; it is *squeezable* if `X` can be squeezed
onto either side fixing a given compact subset of it off `D`.  Both properties hold for the
hyperplane sections of a convex body.  Two finite families of disjoint cuts, all but at most one
of each squeezable, are carried onto one another by a homeomorphism of `X` with any boundary
values that carry the one family of boundary circles onto the other.

## Main results

* `BallCut.exists_extend`: a bijection of boundary spheres extends over balls.
* `BallCut.exists_outermost`: a family of cuts has an outermost squeezable member.
* `BallCut.exists_homeomorph_image_eq`: the homeomorphism.
-/

open Set Metric Topology

namespace BallCut

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

/-- `A` is a ball with the part in `T` as its sphere. -/
def IsBallPair (A T : Set X) : Prop :=
  ∃ a : A ≃ₜ closedBall (0 : E) 1, ∀ x : A, (x : X) ∈ T ↔ ‖(a x : E)‖ = 1

/-- The disc `D` cuts `X`, whose sphere is `S`, into the balls `A` and `B`. -/
structure IsCut (S D A B : Set X) : Prop where
  /-- The two sides cover. -/
  cover : A ∪ B = univ
  /-- The two sides meet in the disc. -/
  inter : A ∩ B = D
  /-- The first side is a ball. -/
  left : IsBallPair E A (S ∪ D)
  /-- The second side is a ball. -/
  right : IsBallPair E B (S ∪ D)
  /-- The cut is a disc, properly embedded. -/
  disc : IsBallPair F D S
  /-- The first side meets the sphere in a connected set off the disc. -/
  conn_left : IsConnected ((A \ D) ∩ S)
  /-- The second side meets the sphere in a connected set off the disc. -/
  conn_right : IsConnected ((B \ D) ∩ S)

/-- `X` can be squeezed onto `A` fixing any compact subset of `A` off `D`. -/
def IsSqueezable (S D A : Set X) : Prop :=
  ∀ K, IsCompact K → K ⊆ A \ D →
    ∃ s : X ≃ₜ A, (∀ x ∈ K, (s x : X) = x) ∧ ∀ x, (s x : X) ∈ S ∪ D ↔ x ∈ S

/-- A cut both of whose sides can be squeezed onto. -/
def IsGoodCut (S D : Set X) : Prop :=
  ∃ A B, IsCut E F S D A B ∧ IsSqueezable S D A ∧ IsSqueezable S D B

variable {E F} {S D A B T : Set X}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem IsCut.symm (h : IsCut E F S D A B) : IsCut E F S D B A :=
  ⟨union_comm B A ▸ h.cover, inter_comm B A ▸ h.inter, h.right, h.left, h.disc, h.conn_right,
    h.conn_left⟩

theorem IsBallPair.isCompact (h : IsBallPair E A T) : IsCompact A := by
  obtain ⟨a, -⟩ := h
  have : CompactSpace (closedBall (0 : E) 1) :=
    have : ProperSpace E := FiniteDimensional.proper_real E
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact isCompact_iff_compactSpace.2 a.symm.compactSpace

theorem IsBallPair.isClosed [T2Space X] (h : IsBallPair E A T) : IsClosed A :=
  h.isCompact.isClosed

omit [FiniteDimensional ℝ E] in
theorem IsBallPair.isConnected (h : IsBallPair E A T) : IsConnected A := by
  obtain ⟨a, -⟩ := h
  rw [isConnected_iff_connectedSpace]
  have : ConnectedSpace (closedBall (0 : E) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : E) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  exact a.symm.surjective.connectedSpace a.symm.continuous

omit [FiniteDimensional ℝ E] in
theorem IsBallPair.inter_nonempty [Nontrivial E] (h : IsBallPair E A T) : (A ∩ T).Nonempty := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  refine ⟨_, (a.symm ⟨v, sphere_subset_closedBall hv⟩).2, (ha _).2 ?_⟩
  rw [a.apply_symm_apply]
  exact mem_sphere_zero_iff_norm.1 hv

/-- A boundary bijection extends over balls. -/
theorem exists_extend [T2Space X] {A' T' : Set X} (h : IsBallPair E A T)
    (h' : IsBallPair E A' T') {f : X → X} (hf : ContinuousOn f (A ∩ T))
    (hb : BijOn f (A ∩ T) (A' ∩ T')) :
    ∃ k : X → X, ContinuousOn k A ∧ BijOn k A A' ∧ EqOn k f (A ∩ T) := by
  classical
  have hA := h.isCompact
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  let v : sphere (0 : E) 1 → X := fun y => a.symm ⟨y, sphere_subset_closedBall y.2⟩
  have hv : ∀ y, v y ∈ A ∩ T := fun y => ⟨(a.symm _).2, (ha _).2 <| by
    rw [a.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 y.2⟩
  let φ : sphere (0 : E) 1 → sphere (0 : E) 1 := fun y =>
    ⟨a' ⟨f (v y), (hb.mapsTo (hv y)).1⟩,
      mem_sphere_zero_iff_norm.2 ((ha' ⟨f (v y), _⟩).1 (hb.mapsTo (hv y)).2)⟩
  have hvc : Continuous v :=
    continuous_subtype_val.comp (a.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hφc : Continuous φ :=
    (continuous_subtype_val.comp (a'.continuous.comp
      ((hf.comp_continuous hvc hv).subtype_mk _))).subtype_mk _
  have hφb : Function.Bijective φ := by
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · have h0 : a' ⟨f (v y), (hb.mapsTo (hv y)).1⟩ = a' ⟨f (v z), (hb.mapsTo (hv z)).1⟩ :=
        Subtype.ext (congrArg Subtype.val hyz :)
      have h1 := hb.injOn (hv y) (hv z) (congrArg Subtype.val (a'.injective h0))
      exact Subtype.ext (congrArg Subtype.val (a.symm.injective (Subtype.ext h1)) :)
    · obtain ⟨x, hx, hxy⟩ := hb.surjOn (show (a'.symm ⟨y, sphere_subset_closedBall y.2⟩ : X) ∈
        A' ∩ T' from ⟨(a'.symm _).2, (ha' _).2 <| by
          rw [a'.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 y.2⟩)
      refine ⟨⟨a ⟨x, hx.1⟩, mem_sphere_zero_iff_norm.2 ((ha ⟨x, hx.1⟩).1 hx.2)⟩, Subtype.ext ?_⟩
      simp [φ, v, hxy]
  have : ProperSpace E := FiniteDimensional.proper_real E
  let φh : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)
  let Φ : A ≃ₜ A' := a.trans ((Homeomorph.radialExtensionClosedBall φh).trans a'.symm)
  refine ⟨fun x => if hx : x ∈ A then Φ ⟨x, hx⟩ else x, ?_, ⟨fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.continuous).congr fun x => by simp
  · simp [hx]
  · intro x hx y hy hxy
    simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (Φ.injective (Subtype.ext hxy))
  · intro y hy
    exact ⟨_, (Φ.symm ⟨y, hy⟩).2, by simp⟩
  · intro x hx
    have hn : ‖(a ⟨x, hx.1⟩ : E)‖ = 1 := (ha ⟨x, hx.1⟩).1 hx.2
    have hk : Homeomorph.radialExtensionClosedBall φh (a ⟨x, hx.1⟩) =
        a' ⟨f x, (hb.mapsTo hx).1⟩ := by
      refine Subtype.ext ?_
      rw [Homeomorph.coe_radialExtensionClosedBall]
      rw [Homeomorph.radialExtension_of_mem_sphere φh ⟨a ⟨x, hx.1⟩, mem_sphere_zero_iff_norm.2 hn⟩]
      show (φ _ : E) = _
      simp [φ, v]
    simp [hx.1, Φ, hk]

variable {Y : Type*} [TopologicalSpace Y] {S' : Set Y}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A ball pair is carried along a homeomorphism. -/
theorem IsBallPair.image (h : IsBallPair E A T) (e : X ≃ₜ Y) : IsBallPair E (e '' A) (e '' T) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(e.image A).symm.trans a, fun y => ?_⟩
  obtain ⟨_, x, hx, rfl⟩ := y
  rw [e.injective.mem_set_image, Homeomorph.trans_apply,
    show (e.image A).symm ⟨e x, x, hx, rfl⟩ = ⟨x, hx⟩ from (e.image A).symm_apply_eq.2 rfl]
  exact ha ⟨x, hx⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A cut is carried along a homeomorphism which carries sphere to sphere. -/
theorem IsCut.image (h : IsCut E F S D A B) (e : X ≃ₜ Y) (he : e '' S = S') :
    IsCut E F S' (e '' D) (e '' A) (e '' B) := by
  subst he
  refine ⟨by rw [← image_union, h.cover, image_univ, e.range_coe],
    by rw [← image_inter e.injective, h.inter], ?_, ?_, h.disc.image e, ?_, ?_⟩
  · rw [← image_union]
    exact h.left.image e
  · rw [← image_union]
    exact h.right.image e
  all_goals rw [← image_sdiff e.injective, ← image_inter e.injective]
  exacts [h.conn_left.image _ e.continuous.continuousOn,
    h.conn_right.image _ e.continuous.continuousOn]

/-- A squeeze is carried along a homeomorphism which carries sphere to sphere. -/
theorem IsSqueezable.image (h : IsSqueezable S D A) (e : X ≃ₜ Y) (he : e '' S = S') :
    IsSqueezable S' (e '' D) (e '' A) := by
  subst he
  intro K hK hKA
  obtain ⟨s, hs, hsS⟩ := h (e.symm '' K) (hK.image e.symm.continuous) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    have h' := hKA hy
    rw [← image_sdiff e.injective] at h'
    obtain ⟨x, hx, rfl⟩ := h'
    rwa [e.symm_apply_apply]
  refine ⟨e.symm.trans (s.trans (e.image A)), fun y hy => ?_, fun y => ?_⟩
  · show e (s (e.symm y) : X) = y
    rw [hs _ (mem_image_of_mem _ hy), e.apply_symm_apply]
  · obtain ⟨x, rfl⟩ := e.surjective y
    show e (s (e.symm (e x)) : X) ∈ _ ↔ _
    rw [e.symm_apply_apply, ← image_union, e.injective.mem_set_image,
      e.injective.mem_set_image, hsS]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A squeezable cut is carried along a homeomorphism which carries sphere to sphere. -/
theorem IsGoodCut.image (h : IsGoodCut E F S D) (e : X ≃ₜ Y) (he : e '' S = S') :
    IsGoodCut E F S' (e '' D) := by
  obtain ⟨A, B, hc, hA, hB⟩ := h
  exact ⟨_, _, hc.image e he, hA.image e he, hB.image e he⟩

variable {ι : Type*} {Ds : ι → Set X}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The disc is in both sides. -/
theorem IsCut.subset_left (h : IsCut E F S D A B) : D ⊆ A := h.inter ▸ inter_subset_left

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A connected set off the disc lies on one side. -/
theorem IsCut.subset_or [T2Space X] (h : IsCut E F S D A B) {C : Set X} (hC : IsPreconnected C)
    (hCD : Disjoint C D) : C ⊆ A \ D ∨ C ⊆ B \ D := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC A B h.left.isClosed h.right.isClosed
    (h.cover ▸ subset_univ C) ?_).imp ?_ ?_
  · rw [h.inter]
    exact hCD.inter_eq
  all_goals exact fun hs x hx => ⟨hs hx, Set.disjoint_left.1 hCD hx⟩

omit [FiniteDimensional ℝ F] in
/-- A disc outermost in a family: the others are on one side of it.  The sides are taken among
given ones. -/
theorem exists_outermost [T2Space X] [Finite ι] (hd : Pairwise fun i j => Disjoint (Ds i) (Ds j))
    {P : ι → Set X → Set X → Prop} (hP : ∀ i A B, P i A B → IsCut E F S (Ds i) A B)
    (hsymm : ∀ i A B, P i A B → P i B A) (hex : ∀ i, ∃ A B, P i A B) {i : ι} {A B : Set X}
    (h : IsCut E F S (Ds i) A B) {j : ι} (hji : j ≠ i) (hj : Ds j ⊆ A) :
    ∃ (k : ι) (A' B' : Set X), k ≠ i ∧ Ds k ⊆ A \ Ds i ∧ P k A' B' ∧
      ∀ l ≠ k, Ds l ⊆ B' \ Ds k := by
  have := Fintype.ofFinite ι
  classical
  induction hn : (Finset.univ.filter fun l => l ≠ i ∧ Ds l ⊆ A).card using Nat.strong_induction_on
    generalizing i j A B with
  | _ n ih =>
    have hconn : ∀ l, IsConnected (Ds l) := fun l => by
      obtain ⟨A₀, B₀, h₀⟩ := hex l
      exact (hP _ _ _ h₀).disc.isConnected
    obtain ⟨C₁, C₂, hC⟩ := hex j
    have hjA : Ds j ⊆ A \ Ds i := fun x hx => ⟨hj hx, Set.disjoint_left.1 (hd hji) hx⟩
    -- the side of `j` away from `i`
    obtain ⟨Y, Z, hPY, hiZ⟩ : ∃ Y Z, P j Y Z ∧ Ds i ⊆ Z \ Ds j := by
      rcases (hP _ _ _ hC).subset_or (hconn i).isPreconnected (hd hji.symm) with h1 | h1
      exacts [⟨C₂, C₁, hsymm _ _ _ hC, h1⟩, ⟨C₁, C₂, hC, h1⟩]
    have hY := hP _ _ _ hPY
    have hYi : Disjoint Y (Ds i) := Set.disjoint_left.2 fun x hxY hxi =>
      (hiZ hxi).2 (hY.inter ▸ ⟨hxY, (hiZ hxi).1⟩)
    obtain ⟨x, hx⟩ := (hconn j).nonempty
    have hYA : Y ⊆ A \ Ds i := (h.subset_or hY.left.isConnected.isPreconnected hYi).resolve_right
      fun hYB => (hjA hx).2 (h.inter ▸ ⟨(hjA hx).1, (hYB (hY.subset_left hx)).1⟩)
    by_cases hinner : ∃ l, l ≠ j ∧ Ds l ⊆ Y
    · obtain ⟨l, hlj, hl⟩ := hinner
      obtain ⟨k, A', B', -, hkY, hk, hkall⟩ := ih
        (Finset.univ.filter fun m => m ≠ j ∧ Ds m ⊆ Y).card (hn ▸ Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset fun m hm => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            refine ⟨?_, hm.2.trans (hYA.trans sdiff_subset)⟩
            rintro rfl
            obtain ⟨y, hy⟩ := (hconn m).nonempty
            exact Set.disjoint_left.1 hYi (hm.2 hy) hy).2 ⟨j, by simp [hji, hj], by simp⟩))
        hY hlj hl rfl
      obtain ⟨y, hy⟩ := (hconn k).nonempty
      exact ⟨k, A', B', fun hki => (hYA (hkY hy).1).2 (hki ▸ hy),
        fun z hz => hYA (hkY hz).1, hk, hkall⟩
    · refine ⟨j, Y, Z, hji, hjA, hPY, fun l hl => ?_⟩
      refine (hY.subset_or (hconn l).isPreconnected (hd hl)).resolve_left fun h1 => ?_
      exact hinner ⟨l, hl, h1.trans sdiff_subset⟩

omit [FiniteDimensional ℝ F] in
/-- Among at least two cuts, all but at most one of which have a property, an outermost one has
it. -/
theorem exists_outermost_of_pairwise [T2Space X] [Finite ι] [Nontrivial ι]
    (hd : Pairwise fun i j => Disjoint (Ds i) (Ds j))
    {P : ι → Set X → Set X → Prop} (hP : ∀ i A B, P i A B → IsCut E F S (Ds i) A B)
    (hsymm : ∀ i A B, P i A B → P i B A) (hex : ∀ i, ∃ A B, P i A B) {p : ι → Prop}
    (hp : Pairwise fun i j => p i ∨ p j) :
    ∃ (k : ι) (A B : Set X), p k ∧ P k A B ∧ ∀ l ≠ k, Ds l ⊆ B \ Ds k := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, p j := by
    by_cases hall : ∀ j, p j
    · exact ⟨Classical.arbitrary ι, fun j _ => hall j⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, fun j hj => (hp hj).resolve_right hi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨A, B, h⟩ := hex i
  obtain ⟨A', B', h'⟩ := hex j
  rcases (hP _ _ _ h).subset_or (hP _ _ _ h').disc.isConnected.isPreconnected (hd hji) with hj | hj
  · obtain ⟨k, A₁, B₁, hk, -, hk', hall⟩ :=
      exists_outermost hd hP hsymm hex (hP _ _ _ h) hji (hj.trans sdiff_subset)
    exact ⟨k, A₁, B₁, hi k hk, hk', hall⟩
  · obtain ⟨k, A₁, B₁, hk, -, hk', hall⟩ :=
      exists_outermost hd hP hsymm hex (hP _ _ _ h).symm hji (hj.trans sdiff_subset)
    exact ⟨k, A₁, B₁, hi k hk, hk', hall⟩

/-- A continuous bijection of a ball onto itself, as a homeomorphism. -/
theorem exists_homeomorph_of_bijOn [T2Space X] [CompactSpace X] {f : X → X}
    (hc : ContinuousOn f univ) (hb : BijOn f univ univ) : ∃ h : X ≃ₜ X, ⇑h = f :=
  ⟨(continuousOn_univ.1 hc).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f (bijOn_univ.1 hb)), rfl⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A boundary bijection which carries one cut circle to another carries the sides to sides. -/
theorem IsCut.image_eq_or [T2Space X] {D' A' B' : Set X} (h : IsCut E F S D A B)
    (h' : IsCut E F S D' A' B') {g : X → X} (hg : ContinuousOn g S) (hb : BijOn g S S)
    (hD : g '' (D ∩ S) = D' ∩ S) :
    (g '' (A ∩ S) = A' ∩ S ∧ g '' (B ∩ S) = B' ∩ S) ∨
      (g '' (A ∩ S) = B' ∩ S ∧ g '' (B ∩ S) = A' ∩ S) := by
  have hoff : ∀ {C : Set X}, IsConnected ((C \ D) ∩ S) →
      g '' ((C \ D) ∩ S) ⊆ A' \ D' ∨ g '' ((C \ D) ∩ S) ⊆ B' \ D' := fun {C} hC => by
    refine h'.subset_or (hC.isPreconnected.image g (hg.mono inter_subset_right))
      (Set.disjoint_left.2 ?_)
    rintro _ ⟨x, ⟨⟨-, hxD⟩, hxS⟩, rfl⟩ hgx
    obtain ⟨y, ⟨hyD, hyS⟩, hy⟩ := hD.symm.subset ⟨hgx, hb.mapsTo hxS⟩
    exact hxD (hb.injOn hyS hxS hy ▸ hyD)
  -- once both connected parts are placed, surjectivity gives equalities
  have key : ∀ {P Q : Set X}, g '' ((A \ D) ∩ S) ⊆ P \ D' → g '' ((B \ D) ∩ S) ⊆ Q \ D' →
      D' ⊆ P → D' ⊆ Q → P ∩ Q = D' → g '' (A ∩ S) = P ∩ S ∧ g '' (B ∩ S) = Q ∩ S := by
    intro P Q hP hQ hDP hDQ hPQ
    have hsplit : ∀ {C P : Set X}, D ⊆ C → g '' ((C \ D) ∩ S) ⊆ P \ D' → D' ⊆ P →
        g '' (C ∩ S) ⊆ P ∩ S := fun {C P} _ hC hDP => by
      rintro _ ⟨x, ⟨hxC, hxS⟩, rfl⟩
      refine ⟨?_, hb.mapsTo hxS⟩
      by_cases hxD : x ∈ D
      · exact hDP (hD.subset (mem_image_of_mem g ⟨hxD, hxS⟩)).1
      · exact (hC (mem_image_of_mem g ⟨⟨hxC, hxD⟩, hxS⟩)).1
    refine ⟨(hsplit h.subset_left hP hDP).antisymm ?_,
      (hsplit h.symm.subset_left hQ hDQ).antisymm ?_⟩ <;>
    · rintro y ⟨hy, hyS⟩
      obtain ⟨x, hxS, rfl⟩ := hb.surjOn hyS
      by_cases hxD : x ∈ D
      · exact ⟨x, ⟨by first | exact h.subset_left hxD | exact h.symm.subset_left hxD, hxS⟩, rfl⟩
      refine ⟨x, ⟨?_, hxS⟩, rfl⟩
      have hxAB := h.cover.symm.subset (mem_univ x)
      first
      | refine hxAB.resolve_right fun hxB => ?_
        have h1 := hQ (mem_image_of_mem g ⟨⟨hxB, hxD⟩, hxS⟩)
        exact h1.2 (hPQ ▸ ⟨hy, h1.1⟩)
      | refine hxAB.resolve_left fun hxA => ?_
        have h1 := hP (mem_image_of_mem g ⟨⟨hxA, hxD⟩, hxS⟩)
        exact h1.2 (hPQ ▸ ⟨h1.1, hy⟩)
  have hnot : ∀ {P Q : Set X}, IsConnected ((Q \ D') ∩ S) → P ∩ Q = D' →
      g '' ((A \ D) ∩ S) ⊆ P \ D' → g '' ((B \ D) ∩ S) ⊆ P \ D' → False := by
    intro P Q hQ hPQ hP hP'
    obtain ⟨y, ⟨hyQ, hyD⟩, hyS⟩ := hQ.nonempty
    obtain ⟨x, hxS, rfl⟩ := hb.surjOn hyS
    have hxD : x ∉ D := fun hx => hyD (hD.subset (mem_image_of_mem g ⟨hx, hxS⟩)).1
    rcases h.cover.symm.subset (mem_univ x) with hx | hx
    · exact hyD (hPQ ▸ ⟨(hP (mem_image_of_mem g ⟨⟨hx, hxD⟩, hxS⟩)).1, hyQ⟩)
    · exact hyD (hPQ ▸ ⟨(hP' (mem_image_of_mem g ⟨⟨hx, hxD⟩, hxS⟩)).1, hyQ⟩)
  rcases hoff h.conn_left with hA | hA <;> rcases hoff h.conn_right with hB | hB
  · exact (hnot h'.conn_right h'.inter hA hB).elim
  · exact Or.inl (key hA hB h'.subset_left h'.symm.subset_left h'.inter)
  · exact Or.inr (key hA hB h'.symm.subset_left h'.subset_left h'.symm.inter)
  · exact (hnot h'.conn_left h'.symm.inter hA hB).elim

open Classical in
/-- **Families of cuts are carried onto one another.**  Two families of disjoint cuts of a ball,
all but at most one index being squeezable in both, are carried onto one another by a
homeomorphism with any boundary values which carry the boundary circles onto one another. -/
theorem exists_homeomorph_image_eq [T2Space X] [Nontrivial F] (hX : IsBallPair E (univ : Set X) S)
    {n : ℕ} {D D' : Fin n → Set X} (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (hcut : ∀ i, ∃ A B, IsCut E F S (D i) A B) (hcut' : ∀ i, ∃ A B, IsCut E F S (D' i) A B)
    (hgood : Pairwise fun i j => (IsGoodCut E F S (D i) ∧ IsGoodCut E F S (D' i)) ∨
      (IsGoodCut E F S (D j) ∧ IsGoodCut E F S (D' j)))
    {g : X → X} (hg : ContinuousOn g S) (hb : BijOn g S S)
    (hgD : ∀ i, g '' (D i ∩ S) = D' i ∩ S) :
    ∃ h : X ≃ₜ X, EqOn h g S ∧ ∀ i, h '' D i = D' i := by
  have : CompactSpace X := ⟨hX.isCompact⟩
  induction n generalizing g with
  | zero =>
    obtain ⟨k, hk, hkb, hkg⟩ := exists_extend hX hX (f := g) (by simpa using hg) (by simpa using hb)
    obtain ⟨h, rfl⟩ := exists_homeomorph_of_bijOn hk hkb
    exact ⟨h, by simpa using hkg, fun i => i.elim0⟩
  | succ n ih =>
    let G : Fin (n + 1) → Prop := fun i => IsGoodCut E F S (D i) ∧ IsGoodCut E F S (D' i)
    -- an outermost cut of the first family
    let P : Fin (n + 1) → Set X → Set X → Prop := fun i A B =>
      IsCut E F S (D i) A B ∧ (G i → IsSqueezable S (D i) A ∧ IsSqueezable S (D i) B)
    have hPex : ∀ i, ∃ A B, P i A B := fun i => by
      by_cases hi : G i
      · obtain ⟨A, B, h, hs⟩ := hi.1
        exact ⟨A, B, h, fun _ => hs⟩
      · obtain ⟨A, B, h⟩ := hcut i
        exact ⟨A, B, h, fun h' => absurd h' hi⟩
    obtain ⟨k, A, B, hk, hsq, hall⟩ : ∃ k A B, IsCut E F S (D k) A B ∧
        (n ≠ 0 → IsSqueezable S (D k) B ∧ G k) ∧ ∀ l ≠ k, D l ⊆ B \ D k := by
      rcases eq_or_ne n 0 with rfl | hn
      · obtain ⟨A, B, h⟩ := hcut 0
        exact ⟨0, A, B, h, fun h0 => absurd rfl h0,
          fun l hl => absurd (Subsingleton.elim (α := Fin 1) l 0) hl⟩
      · have : NeZero n := ⟨hn⟩
        obtain ⟨k, A, B, hG, hP, hall⟩ := exists_outermost_of_pairwise (P := P) hd
          (fun _ _ _ h => h.1) (fun _ _ _ h => ⟨h.1.symm, fun hG => (h.2 hG).symm⟩) hPex hgood
        exact ⟨k, A, B, hP.1, fun _ => ⟨(hP.2 hG).2, hG⟩, hall⟩
    -- the matching sides in the second family
    obtain ⟨A', B', hk', hsq', hgA, hgB⟩ : ∃ A' B', IsCut E F S (D' k) A' B' ∧
        (n ≠ 0 → IsSqueezable S (D' k) B') ∧
        g '' (A ∩ S) = A' ∩ S ∧ g '' (B ∩ S) = B' ∩ S := by
      obtain ⟨A', B', h', hs⟩ : ∃ A' B', IsCut E F S (D' k) A' B' ∧
          (n ≠ 0 → IsSqueezable S (D' k) A' ∧ IsSqueezable S (D' k) B') := by
        by_cases hn : n = 0
        · obtain ⟨A', B', h'⟩ := hcut' k
          exact ⟨A', B', h', fun h0 => absurd hn h0⟩
        · obtain ⟨A', B', h', hs⟩ := (hsq hn).2.2
          exact ⟨A', B', h', fun _ => hs⟩
      rcases hk.image_eq_or h' hg hb (hgD k) with h1 | h1
      exacts [⟨A', B', h', fun hn => (hs hn).2, h1⟩, ⟨B', A', h'.symm, fun hn => (hs hn).1, h1⟩]
    -- the map on the disc, then the boundary values of both sides
    obtain ⟨d, hdc, hdb, hdg⟩ := exists_extend hk.disc hk'.disc (hg.mono inter_subset_right)
      (hgD k ▸ (hb.injOn.mono inter_subset_right).bijOn_image)
    let f : X → X := (D k).piecewise d g
    have hSc : IsClosed S := by
      obtain ⟨a, ha⟩ := hX
      have : S = (fun x => ‖(a ⟨x, trivial⟩ : E)‖) ⁻¹' {1} := by
        ext x
        exact ha ⟨x, trivial⟩
      rw [this]
      exact isClosed_singleton.preimage (continuous_norm.comp (continuous_subtype_val.comp
        (a.continuous.comp (continuous_id.subtype_mk _))))
    have hfS : EqOn f g S := fun x hx => by
      by_cases hxD : x ∈ D k
      · simp [f, hxD, hdg ⟨hxD, hx⟩]
      · simp [f, hxD]
    have hfD : EqOn f d (D k) := fun x hx => by simp [f, hx]
    have hside : ∀ {C C' : Set X}, D k ⊆ C → D' k ⊆ C' → IsClosed C →
        g '' (C ∩ S) = C' ∩ S →
        ContinuousOn f (C ∩ (S ∪ D k)) ∧ BijOn f (C ∩ (S ∪ D k)) (C' ∩ (S ∪ D' k)) := by
      intro C C' hDC hDC' hC hgC
      have hT : C ∩ (S ∪ D k) = C ∩ S ∪ D k := by
        rw [inter_union_distrib_left, inter_eq_right.2 hDC]
      have hT' : C' ∩ (S ∪ D' k) = C' ∩ S ∪ D' k := by
        rw [inter_union_distrib_left, inter_eq_right.2 hDC']
      rw [hT, hT']
      have hfg : EqOn f g (C ∩ S) := hfS.mono inter_subset_right
      refine ⟨((hg.mono inter_subset_right).congr hfg).union_of_isClosed (hdc.congr hfD)
        (hC.inter hSc) hk.disc.isClosed, ?_⟩
      have h1 : BijOn f (C ∩ S) (C' ∩ S) :=
        (hgC ▸ (hb.injOn.mono inter_subset_right).bijOn_image).congr hfg.symm
      refine h1.union (hdb.congr hfD.symm) ?_
      rintro x hx y hy hxy
      -- a common value lies on the circle
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h1.injOn hx hy hxy
      · rw [hfg hx, hfD hy] at hxy
        obtain ⟨z, hz, hzx⟩ := (hgD k).symm.subset
          (show g x ∈ D' k ∩ S from ⟨hxy ▸ hdb.mapsTo hy, hb.mapsTo hx.2⟩)
        obtain rfl := hb.injOn hz.2 hx.2 hzx
        exact hdb.injOn hz.1 hy ((hdg hz).trans hxy)
      · rw [hfg hy, hfD hx] at hxy
        obtain ⟨z, hz, hzx⟩ := (hgD k).symm.subset
          (show g y ∈ D' k ∩ S from ⟨hxy ▸ hdb.mapsTo hx, hb.mapsTo hy.2⟩)
        obtain rfl := hb.injOn hz.2 hy.2 hzx
        exact hdb.injOn hx hz.1 (hxy.trans (hdg hz).symm)
      · exact (hdb.congr hfD.symm).injOn hx hy hxy
    obtain ⟨hfA, hfAb⟩ := hside hk.subset_left hk'.subset_left hk.left.isClosed hgA
    obtain ⟨hfB, hfBb⟩ := hside hk.symm.subset_left hk'.symm.subset_left hk.right.isClosed hgB
    obtain ⟨a, hac, hab, haf⟩ := exists_extend hk.left hk'.left hfA hfAb
    -- the other cuts, through the squeezed ball
    obtain ⟨b, hbc, hbb, hbf, hbD⟩ : ∃ b : X → X, ContinuousOn b B ∧ BijOn b B B' ∧
        EqOn b f (B ∩ (S ∪ D k)) ∧ ∀ l ≠ k, b '' D l = D' l := by
      rcases eq_or_ne n 0 with rfl | hn
      · obtain ⟨b, hbc, hbb, hbf⟩ := exists_extend hk.right hk'.right hfB hfBb
        exact ⟨b, hbc, hbb, hbf, fun l hl => absurd (Subsingleton.elim (α := Fin 1) l k) hl⟩
      have hall' : ∀ l ≠ k, D' l ⊆ B' \ D' k := fun l hl => by
        obtain ⟨A₀, B₀, h₀⟩ := hcut l
        obtain ⟨A₀', B₀', h₀'⟩ := hcut' l
        obtain ⟨x, hx⟩ := h₀.disc.inter_nonempty
        have hgx : g x ∈ D' l ∩ S := hgD l ▸ mem_image_of_mem g hx
        have hgxB : g x ∈ B' := (hgB.subset (mem_image_of_mem g
          (show x ∈ B ∩ S from ⟨(hall l hl hx.1).1, hx.2⟩))).1
        refine (hk'.subset_or h₀'.disc.isConnected.isPreconnected (hd' hl)).resolve_left
          fun h1 => ?_
        exact Set.disjoint_left.1 (hd' hl) hgx.1 (hk'.inter ▸ ⟨(h1 hgx.1).1, hgxB⟩)
      have hK : ∀ {Ds : Fin (n + 1) → Set X}, (∀ i, ∃ A B, IsCut E F S (Ds i) A B) →
          IsCompact (⋃ l ∈ ({k}ᶜ : Set (Fin (n + 1))), Ds l) := fun hc =>
        (toFinite _).isCompact_biUnion fun l _ => by
          obtain ⟨_, _, h⟩ := hc l
          exact h.disc.isCompact
      obtain ⟨s, hsK, hsS⟩ := (hsq hn).1 _ (hK hcut) (iUnion₂_subset fun l hl => hall l hl)
      obtain ⟨s', hs'K, hs'S⟩ := hsq' hn _ (hK hcut') (iUnion₂_subset fun l hl => hall' l hl)
      let t' : X → X := fun y => if hy : y ∈ B' then s'.symm ⟨y, hy⟩ else y
      have ht'c : ContinuousOn t' B' := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact s'.symm.continuous.congr fun y => by simp [t']
      have ht' : ∀ x, t' (s' x) = x := fun x => by simp [t']
      have hmaps : MapsTo (fun x => (s x : X)) S (B ∩ (S ∪ D k)) := fun x hx =>
        ⟨(s x).2, (hsS x).2 hx⟩
      have hsb : BijOn (fun x => (s x : X)) S (B ∩ (S ∪ D k)) := by
        refine ⟨hmaps, fun x _ y _ h => s.injective (Subtype.ext h), fun y hy => ?_⟩
        exact ⟨s.symm ⟨y, hy.1⟩, (hsS _).1 (by simpa using hy.2), by simp⟩
      have ht'b : BijOn t' (B' ∩ (S ∪ D' k)) S := by
        refine ⟨fun y hy => ?_, fun x hx y hy h => ?_, fun x hx => ?_⟩
        · exact (hs'S _).1 (by simpa [t', hy.1] using hy.2)
        · simp only [t', dif_pos hx.1, dif_pos hy.1] at h
          exact congrArg Subtype.val (s'.symm.injective h)
        · exact ⟨s' x, ⟨(s' x).2, (hs'S x).2 hx⟩, ht' x⟩
      let g₂ : X → X := t' ∘ f ∘ fun x => (s x : X)
      have hg₂ : ContinuousOn g₂ S := (ht'c.mono inter_subset_left).comp
        (hfB.comp (continuous_subtype_val.comp s.continuous).continuousOn hmaps)
        (hfBb.mapsTo.comp hmaps)
      obtain ⟨h₂, hh₂, hh₂D⟩ := ih (D := fun i => D (k.succAbove i))
        (D' := fun i => D' (k.succAbove i))
        (fun i j hij => hd (Fin.succAbove_right_injective.ne hij))
        (fun i j hij => hd' (Fin.succAbove_right_injective.ne hij))
        (fun i => hcut _) (fun i => hcut' _)
        (fun i j hij => hgood (Fin.succAbove_right_injective.ne hij)) hg₂
        (ht'b.comp (hfBb.comp hsb)) (fun i => by
          have hmem : ∀ {Ds : Fin (n + 1) → Set X}, ∀ x ∈ Ds (k.succAbove i),
              x ∈ ⋃ l ∈ ({k}ᶜ : Set (Fin (n + 1))), Ds l := fun x hx =>
            mem_iUnion₂.2 ⟨_, Fin.succAbove_ne k i, hx⟩
          rw [image_congr (g := g) fun x hx => ?_, hgD]
          have hgx : g x ∈ D' (k.succAbove i) := (hgD _).subset (mem_image_of_mem g hx) |>.1
          show t' (f (s x)) = g x
          rw [hsK x (hmem x hx.1), hfS hx.2]
          conv_lhs => rw [← hs'K _ (hmem _ hgx)]
          exact ht' _)
      let b : X → X := fun x => if hx : x ∈ B then s' (h₂ (s.symm ⟨x, hx⟩)) else x
      refine ⟨b, ?_, ⟨fun x hx => ?_, ?_, ?_⟩, fun x hx => ?_, fun l hl => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp (s'.continuous.comp (h₂.continuous.comp
          s.symm.continuous))).congr fun x => by simp [b]
      · simp [b, hx]
      · intro x hx y hy h
        simp only [b, dif_pos hx, dif_pos hy] at h
        exact congrArg Subtype.val
          (s.symm.injective (h₂.injective (s'.injective (Subtype.ext h))))
      · intro y hy
        exact ⟨s (h₂.symm (s'.symm ⟨y, hy⟩)), (s _).2, by simp [b]⟩
      · have hz : s.symm ⟨x, hx.1⟩ ∈ S := (hsS _).1 (by simpa using hx.2)
        show b x = f x
        simp only [b, dif_pos hx.1, hh₂ hz, g₂, Function.comp_apply, s.apply_symm_apply, t',
          dif_pos (hfBb.mapsTo hx).1, s'.apply_symm_apply]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
        rw [← hh₂D i]
        refine image_congr fun x hx => ?_
        have hxK : x ∈ ⋃ l ∈ ({k}ᶜ : Set (Fin (n + 1))), D l := mem_iUnion₂.2 ⟨_, hl, hx⟩
        have hsx : s.symm ⟨x, (hall _ hl hx).1⟩ = x := by
          rw [Homeomorph.symm_apply_eq]
          exact Subtype.ext (hsK x hxK).symm
        simp only [b, dif_pos (hall _ hl hx).1, hsx]
        exact hs'K _ (mem_iUnion₂.2 ⟨_, hl, (hh₂D i).subset (mem_image_of_mem h₂ hx)⟩)
    -- glue the two sides
    have haD : EqOn a f (D k) := fun x hx => haf ⟨hk.subset_left hx, Or.inr hx⟩
    have hbD' : EqOn b f (D k) := fun x hx => hbf ⟨hk.symm.subset_left hx, Or.inr hx⟩
    let m : X → X := A.piecewise a b
    have hmB : EqOn m b B := fun x hx => by
      by_cases hxA : x ∈ A
      · have hxD : x ∈ D k := hk.inter ▸ ⟨hxA, hx⟩
        simp [m, hxA, haD hxD, hbD' hxD]
      · simp [m, hxA]
    have hmA : EqOn m a A := fun x hx => by simp [m, hx]
    obtain ⟨h, hm⟩ : ∃ h : X ≃ₜ X, ⇑h = m := by
      refine exists_homeomorph_of_bijOn ?_ ?_
      · rw [← hk.cover]
        exact (hac.congr hmA).union_of_isClosed (hbc.congr hmB) hk.left.isClosed hk.right.isClosed
      · have hu := (hab.congr hmA.symm).union (hbb.congr hmB.symm) ?_
        · rwa [hk.cover, hk'.cover] at hu
        rintro x hx y hy hxy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hab.congr hmA.symm).injOn hx hy hxy
        · rw [hmA hx, hmB hy] at hxy
          have h' : a x ∈ D' k := hk'.inter ▸ ⟨hab.mapsTo hx, hxy ▸ hbb.mapsTo hy⟩
          obtain ⟨z, hz, hzx⟩ := hdb.surjOn h'
          obtain rfl := hab.injOn (hk.subset_left hz) hx (((haD hz).trans (hfD hz)).trans hzx)
          exact hbb.injOn (hk.symm.subset_left hz) hy
            (((hbD' hz).trans (haD hz).symm).trans hxy)
        · rw [hmB hx, hmA hy] at hxy
          have h' : a y ∈ D' k := hk'.inter ▸ ⟨hab.mapsTo hy, hxy ▸ hbb.mapsTo hx⟩
          obtain ⟨z, hz, hzx⟩ := hdb.surjOn h'
          obtain rfl := hab.injOn (hk.subset_left hz) hy (((haD hz).trans (hfD hz)).trans hzx)
          exact hbb.injOn hx (hk.symm.subset_left hz)
            (hxy.trans ((haD hz).trans (hbD' hz).symm))
        · exact (hbb.congr hmB.symm).injOn hx hy hxy
    refine ⟨h, fun x hx => ?_, fun l => ?_⟩ <;> rw [hm]
    · rcases hk.cover.symm.subset (mem_univ x) with hxA | hxB
      · rw [hmA hxA, haf ⟨hxA, Or.inl hx⟩, hfS hx]
      · rw [hmB hxB, hbf ⟨hxB, Or.inl hx⟩, hfS hx]
    · rcases eq_or_ne l k with rfl | hl
      · rw [image_congr fun x hx => (hmA (hk.subset_left hx)).trans ((haD hx).trans (hfD hx))]
        exact hdb.image_eq
      · rw [image_congr fun x hx => hmB (hall l hl hx).1]
        exact hbD l hl

end BallCut
