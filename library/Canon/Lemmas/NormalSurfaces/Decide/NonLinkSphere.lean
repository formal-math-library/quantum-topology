/-
Normal spheres that are no vertex links, in coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.Signing

/-!
# Normal spheres that are no vertex links

Connected coordinates without an octagon give a normal sphere when their Euler characteristic is
two.  If one of these spheres is no vertex link, then some indecomposable solution of the matching
equations is such a sphere or has Euler characteristic one: in a decomposition of a smallest
solution of these two sorts every connected part has Euler characteristic at most zero, since it
is no vertex link and is not of the two sorts.  Conversely, when the tetrahedra are oriented, a
solution with Euler characteristic one is one-sided, and its double is a normal sphere that is no
vertex link.

## Main definitions and results

* `NormalSurfaces.IsNonLinkCandidate`: the two sorts of solutions.
* `NormalSurfaces.exists_indecomposable_nonLinkCandidate`: some are indecomposable.
* `NormalSurfaces.forall_normalSphere_isVertexLink`: without an indecomposable candidate every
  normal sphere is a vertex link.
* `NormalSurfaces.exists_nonLink_sphere_of_indecomposable`: on oriented tetrahedra an
  indecomposable candidate, or its double, gives a sphere that is none.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface Metric

namespace NormalSurfaces

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The tetrahedra can be given signs that go over across every face as orientations do. -/
def HasSigns : Prop :=
  ∃ μ : Fin n → ZMod 2, IsSigning g μ

/-- Compatible solutions without octagon of Euler characteristic one, or of Euler characteristic
two and different from all vertex links. -/
def IsNonLinkCandidate (x : Fin n × Fin 10 → ℕ) : Prop :=
  SolvesAll g.matchingEquations x ∧ IsCompatible x ∧ octagonCount x = 0 ∧
    (g.HasEulerCharacteristic x 1 ∨
      g.HasEulerCharacteristic x 2 ∧ ∀ v, x ≠ g.linkCoordinates v)

variable {g} {x : Fin n × Fin 10 → ℕ}

/-- Connected coordinates are not zero. -/
theorem ne_zero_of_isConnectedCoordinates (h : g.IsConnectedCoordinates x) : x ≠ 0 := fun e => by
  obtain ⟨⟨p, hp⟩, -⟩ := h
  simp [e] at hp

/-- There is no octagon in a part of coordinates without octagon. -/
theorem octagonCount_eq_zero_of_le {y : Fin n × Fin 10 → ℕ} (h : y ≤ x)
    (hx : octagonCount x = 0) : octagonCount y = 0 :=
  Nat.le_zero.1 (hx ▸ Finset.sum_le_sum fun _ _ =>
    Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _))

/-- A type with no octagon in all has none in each tetrahedron. -/
theorem apply_eq_zero_of_octagonCount (hx : octagonCount x = 0) (t : Fin n) (k : Fin 10)
    (hk : 7 ≤ k.val) : x (t, k) = 0 := by
  have h := Finset.sum_eq_zero_iff.1 hx t (Finset.mem_univ t)
  obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by omega
  all_goals omega

/-- An indecomposable compatible solution without octagon is connected. -/
theorem isConnectedCoordinates_of_indecomposable
    (hi : IsIndecomposableSolution g.matchingEquations x) (hc : IsCompatible x) :
    g.IsConnectedCoordinates x := by
  by_contra hcon
  obtain ⟨y, z, hy0, hz0, hy, -, hsum⟩ :=
    g.exists_solution_add_of_not_connected hi.2.1 hc hi.1 hcon
  rcases hi.2.2 y hy (hsum ▸ le_self_add) with e | e
  · exact hy0 e
  · exact hz0 (by simpa [e] using hsum)

/-- Connected parts that are strictly below a smallest connected candidate have Euler
characteristics that add up to at most zero. -/
theorem euler_nonpos_of_parts (hrev : g.HasNoReversedEdge) {d : Fin n × Fin 10 → ℕ}
    (hd : IsNonLinkCandidate g d) (hdc : g.IsConnectedCoordinates d)
    (hmin : ∀ c, IsNonLinkCandidate g c → g.IsConnectedCoordinates c → ∑ i, d i ≤ ∑ i, c i)
    (L : Multiset (Fin n × Fin 10 → ℕ)) :
    (∀ c ∈ L, SolvesAll g.matchingEquations c ∧ g.IsConnectedCoordinates c) →
      L.sum ≤ d → L.sum ≠ d → ∀ χ, g.HasEulerCharacteristic L.sum χ → χ ≤ 0 := by
  induction L using Multiset.induction with
  | empty =>
    intro _ _ _ χ hχ
    unfold HasEulerCharacteristic eulerTwice coordinateWeight at hχ
    simp [edgeCount, arcSum] at hχ
    omega
  | cons c L ih =>
    intro hL hLd hne χ hχ
    rw [Multiset.sum_cons] at hLd hne hχ
    obtain ⟨hc, hcc⟩ := hL c (Multiset.mem_cons_self c L)
    have hc' := (g.solvesAll_matchingEquations_iff c).1 hc
    have hLsolves : SolvesAll g.matchingEquations L.sum := by
      have h := fun e (he : e ∈ L) => (hL e (Multiset.mem_cons_of_mem he)).1
      clear ih hL hLd hne hχ
      induction L using Multiset.induction with
      | empty => intro r _; simp
      | cons e L ihL =>
        rw [Multiset.sum_cons]
        exact (g.solvesAll_matchingEquations_iff _).2 (g.arcSum_add_eq_partner
          ((g.solvesAll_matchingEquations_iff e).1 (h e (Multiset.mem_cons_self e L)))
          ((g.solvesAll_matchingEquations_iff _).1
            (ihL fun a ha => h a (Multiset.mem_cons_of_mem ha))))
    obtain ⟨χc, hχc⟩ := g.exists_hasEulerCharacteristic hc'
    obtain ⟨χL, hχL⟩ := g.exists_hasEulerCharacteristic
      ((g.solvesAll_matchingEquations_iff _).1 hLsolves)
    obtain rfl := hχ.unique g (HasEulerCharacteristic.add g hrev hc' hχc hχL)
    have hcd : c ≤ d := le_self_add.trans hLd
    have hcne : c ≠ d := fun e => hne (le_antisymm hLd (e ▸ le_self_add))
    have hLne : L.sum ≠ d := fun e => hne (le_antisymm hLd (e ▸ le_add_self))
    have hcomp : IsCompatible c := hd.2.1.mono hcd
    have hoct := octagonCount_eq_zero_of_le hcd hd.2.2.1
    have hχc0 : χc ≤ 0 := by
      have h2 := HasEulerCharacteristic.le_two g hc' hcomp
        (fun t k hk => by rw [apply_eq_zero_of_octagonCount hoct t k hk]; omega) hrev hcc hχc
      by_contra hpos
      refine absurd (hmin c ⟨hc, hcomp, hoct, ?_⟩ hcc)
        (not_le.2 (TetrahedralGluing.sum_lt_sum_of_le_of_ne hcd hcne))
      rcases (show χc = 1 ∨ χc = 2 by omega) with rfl | rfl
      · exact Or.inl hχc
      · refine Or.inr ⟨hχc, fun v e => hcne ?_⟩
        subst e
        exact g.linkCoordinates_eq_of_le hdc (ne_zero_of_isConnectedCoordinates hcc) hcd
    have hLd' : L.sum ≤ d := le_add_self.trans hLd
    have := ih (fun e he => hL e (Multiset.mem_cons_of_mem he)) hLd' hLne χL hχL
    omega

/-- **If some connected candidate exists, some indecomposable one does.** -/
theorem exists_indecomposable_nonLinkCandidate (hrev : g.HasNoReversedEdge)
    (h : ∃ x, IsNonLinkCandidate g x ∧ g.IsConnectedCoordinates x) :
    ∃ x, IsNonLinkCandidate g x ∧ IsIndecomposableSolution g.matchingEquations x := by
  classical
  let P (m : ℕ) : Prop :=
    ∃ x, IsNonLinkCandidate g x ∧ g.IsConnectedCoordinates x ∧ ∑ i, x i = m
  have hP : ∃ m, P m := let ⟨x, h1, h2⟩ := h; ⟨_, x, h1, h2, rfl⟩
  obtain ⟨d, hd, hdc, hdm⟩ := Nat.find_spec hP
  have hmin : ∀ c, IsNonLinkCandidate g c → g.IsConnectedCoordinates c →
      ∑ i, d i ≤ ∑ i, c i := fun c h1 h2 => hdm.trans_le (Nat.find_min' hP ⟨c, h1, h2, rfl⟩)
  refine ⟨d, hd, ne_zero_of_isConnectedCoordinates hdc, hd.1, fun y hy hyd => ?_⟩
  by_contra hne
  push Not at hne
  have key : ∀ a, SolvesAll g.matchingEquations a → a ≤ d → a ≠ d → ∀ χ,
      g.HasEulerCharacteristic a χ → χ ≤ 0 := by
    intro a ha had hane χ hχ
    obtain ⟨L, rfl, hL⟩ := g.exists_eq_sum_connected
      (fun z hz hzc _ hz0 hzn => g.exists_solution_add_of_not_connected hz hzc hz0 hzn)
      a ha (hd.2.1.mono had) (by rw [octagonCount_eq_zero_of_le had hd.2.2.1]; omega)
    exact euler_nonpos_of_parts hrev hd hdc hmin L hL had hane χ hχ
  have hy' := (g.solvesAll_matchingEquations_iff y).1 hy
  have hzs : SolvesAll g.matchingEquations (d - y) := hd.1.sub hy hyd
  have hyz : y + (d - y) = d := funext fun i => Nat.add_sub_of_le (hyd i)
  have hzne : d - y ≠ d := fun e => hne.1 (funext fun i => by
    have h1 : d i - y i = d i := congrFun e i
    have h2 : y i ≤ d i := hyd i
    show y i = 0
    omega)
  obtain ⟨χy, hχy⟩ := g.exists_hasEulerCharacteristic hy'
  obtain ⟨χz, hχz⟩ :=
    g.exists_hasEulerCharacteristic ((g.solvesAll_matchingEquations_iff _).1 hzs)
  have hsum := HasEulerCharacteristic.add g hrev hy' hχy hχz
  rw [hyz] at hsum
  have h1 := key y hy hyd hne.2 χy hχy
  have h2 := key (d - y) hzs (fun i => Nat.sub_le (d i) (y i)) hzne χz hχz
  rcases hd.2.2.2 with h3 | ⟨h3, -⟩ <;> have := h3.unique g hsum <;> omega

/-- A normal surface has coordinates without octagon. -/
theorem exists_hasPieceCoordinates_of_isNormalSurface {S : Set g.space}
    (hS : g.IsNormalSurface S) :
    ∃ x, g.HasPieceCoordinates S x ∧ octagonCount x = 0 := by
  classical
  choose F hfin hdisj hnd hU using hS
  let ty (D : Set (stdSimplex ℝ (Fin 4))) : Fin 10 :=
    if hD : IsNormalDisc D then hD.exists_isPieceOfType.choose.castLE (by norm_num) else 0
  have hty : ∀ D, IsNormalDisc D → IsPieceOfType (ty D) D ∧ (ty D).val < 7 := fun D hD => by
    rw [show ty D = hD.exists_isPieceOfType.choose.castLE (by norm_num) from dif_pos hD]
    exact ⟨hD.exists_isPieceOfType.choose_spec, hD.exists_isPieceOfType.choose.isLt⟩
  refine ⟨_, g.exists_hasPieceCoordinates_of_pieces (S := S) (fun t => (hfin t).toFinset)
    (fun _ => ty) (fun t D hD => (hty D (hnd t D ((hfin t).mem_toFinset.1 hD))).1)
    (fun t => by simpa using hdisj t)
    (fun t => by rw [← hU t, Set.sUnion_eq_biUnion]; simp), ?_⟩
  refine Finset.sum_eq_zero fun t _ => ?_
  have h0 : ∀ k : Fin 10, 7 ≤ k.val →
      ((hfin t).toFinset.filter fun D => ty D = k).card = 0 := fun k hk => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hD e
    have := (hty D (hnd t D ((hfin t).mem_toFinset.1 hD))).2
    omega
  simp [h0 7 (by decide), h0 8 (by decide), h0 9 (by decide)]

/-- A surface with the nonzero coordinates of a vertex link is that link. -/
theorem isVertexLink_of_hasPieceCoordinates {v : g.space} {S : Set g.space}
    (h : g.HasPieceCoordinates S (g.linkCoordinates v)) (h0 : g.linkCoordinates v ≠ 0) :
    g.IsVertexLink v S := by
  classical
  obtain ⟨⟨t₀, k₀⟩, hk₀⟩ := Function.ne_iff.1 h0
  refine ⟨?_, fun t => ?_⟩
  · simp only [linkCoordinates, Pi.zero_apply] at hk₀
    split_ifs at hk₀ with h4 hv
    exacts [⟨t₀, _, hv⟩, (hk₀ rfl).elim, (hk₀ rfl).elim]
  obtain ⟨D, hD, hdisj, hpart⟩ := h t
  have hcoord : ∀ a : Fin 4, g.linkCoordinates v (t, a.castLE (by norm_num)) =
      if g.vertex t a = v then 1 else 0 := fun a => by simp [linkCoordinates]
  refine ⟨fun a => ⋃ i : Fin (g.linkCoordinates v (t, a.castLE (by norm_num))), D ⟨_, i⟩,
    fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · have h1 := hcoord a
    rw [if_pos ha] at h1
    have hi : ∀ i : Fin (g.linkCoordinates v (t, a.castLE (by norm_num))),
        i = ⟨0, by omega⟩ := fun i => Fin.ext (by omega)
    have hu : (⋃ i : Fin (g.linkCoordinates v (t, a.castLE (by norm_num))),
        D ⟨a.castLE (by norm_num), i⟩) = D ⟨a.castLE (by norm_num), ⟨0, by omega⟩⟩ := by
      refine (Set.iUnion_subset fun i => by rw [hi i]).antisymm ?_
      exact Set.subset_iUnion
        (fun i : Fin (g.linkCoordinates v (t, a.castLE (by norm_num))) => D ⟨_, i⟩) ⟨0, by omega⟩
    dsimp only
    rw [hu, ← isPieceOfType_corner a]
    exact hD ⟨a.castLE (by norm_num), ⟨0, by omega⟩⟩
  · have h1 := hcoord a
    rw [if_neg ha] at h1
    dsimp only
    rw [Set.iUnion_eq_empty]
    intro i
    exact absurd i.isLt (by omega)
  · intro a b hab
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    exact fun i j => hdisj fun e => hab (Fin.ext (congrArg (fun p => p.1.val) e :))
  · rw [hpart]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨k, i⟩, hy⟩
      have hk : k.val < 4 := by
        by_contra hk
        have : g.linkCoordinates v (t, k) = 0 := by simp [linkCoordinates, hk]
        exact absurd i.isLt (by omega)
      exact ⟨⟨k.val, hk⟩, i, hy⟩
    · rintro ⟨a, i, hy⟩
      exact ⟨_, hy⟩

/-- **Every normal sphere is a vertex link exactly when all connected coordinates without octagon
of Euler characteristic two are those of vertex links.** -/
theorem forall_normalSphere_isVertexLink_iff_coordinates (hrev : g.HasNoReversedEdge) :
    (∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) ↔
    ∀ x, SolvesAll g.matchingEquations x → IsCompatible x → octagonCount x = 0 →
      g.IsConnectedCoordinates x → g.HasEulerCharacteristic x 2 →
        ∃ v, x = g.linkCoordinates v := by
  refine ⟨fun hN x h1 h2 h3 h4 h5 =>
    (g.isCellDictionary hrev).exists_eq_linkCoordinates hN h1 h2 h3 h4 h5, fun H S hS hsph => ?_⟩
  obtain ⟨x, hx, ho⟩ := exists_hasPieceCoordinates_of_isNormalSurface hS
  have hne : x ≠ 0 := by
    rintro rfl
    have hempty : ∀ z, z ∉ S := fun z hz => by
      obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
      obtain ⟨D, -, -, hpart⟩ := hx t
      have hy : y ∈ g.tetrahedronPart t S := hz
      rw [hpart, Set.mem_iUnion] at hy
      obtain ⟨p, -⟩ := hy
      exact absurd p.2.isLt (Nat.not_lt_zero _)
    obtain ⟨e⟩ := hsph
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2
      zero_le_one
    exact hempty _ (e.symm ⟨z, hz⟩).2
  obtain ⟨hcon, hχ⟩ := ((g.isCellDictionary hrev).sphere_iff x S (by omega) hne hx).1 hsph
  obtain ⟨v, rfl⟩ := H x (g.solvesAll_of_hasPieceCoordinates hx)
    (hx.isCompatible g fun t => octagons_le_one (by omega) t) ho hcon hχ
  exact ⟨v, isVertexLink_of_hasPieceCoordinates hx hne⟩

/-- Without an indecomposable candidate every normal sphere is a vertex link. -/
theorem forall_normalSphere_isVertexLink (hrev : g.HasNoReversedEdge)
    (h : ¬ ∃ x, IsNonLinkCandidate g x ∧ IsIndecomposableSolution g.matchingEquations x) :
    ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S := by
  refine (forall_normalSphere_isVertexLink_iff_coordinates hrev).2 fun x h1 h2 h3 h4 h5 => ?_
  by_contra! hv
  exact h (exists_indecomposable_nonLinkCandidate hrev ⟨x, ⟨h1, h2, h3, Or.inr ⟨h5, hv⟩⟩, h4⟩)

/-- With signs on the tetrahedra a connected candidate of Euler characteristic one is one-sided,
so its double is a connected solution of Euler characteristic two. -/
theorem isConnectedCoordinates_two_nsmul (hrev : g.HasNoReversedEdge) (hs : HasSigns g)
    (hx : SolvesAll g.matchingEquations x) (hc : IsCompatible x) (ho : octagonCount x = 0)
    (hcon : g.IsConnectedCoordinates x) (hχ : g.HasEulerCharacteristic x 1) :
    g.IsConnectedCoordinates (2 • x) := by
  refine (g.isConnectedCoordinates_two_nsmul_or hcon
    (apply_eq_zero_of_octagonCount ho)).resolve_right fun hco => ?_
  obtain ⟨μ, hμ⟩ := hs
  have := HasEulerCharacteristic.even g ((g.solvesAll_matchingEquations_iff x).1 hx) hc hrev hχ
    hcon (apply_eq_zero_of_octagonCount ho) hco (μ := fun p => μ p.1)
    fun p q a b i _ _ hq _ => by rw [hq]; exact hμ (p.1, a)
  exact absurd this (by decide)

/-- The sphere that a candidate gives: itself, or its double. -/
theorem exists_nonLink_sphere_of_indecomposable (hrev : g.HasNoReversedEdge) (hs : HasSigns g)
    (hx : IsNonLinkCandidate g x) (hi : IsIndecomposableSolution g.matchingEquations x) :
    ∃ y, (y = x ∧ g.HasEulerCharacteristic x 2 ∨ y = 2 • x ∧ g.HasEulerCharacteristic x 1) ∧
      SolvesAll g.matchingEquations y ∧ IsCompatible y ∧ octagonCount y = 0 ∧
      g.IsConnectedCoordinates y ∧ g.HasEulerCharacteristic y 2 ∧
        ∀ v, y ≠ g.linkCoordinates v := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hcon := isConnectedCoordinates_of_indecomposable hi h2
  rcases h4 with hχ | ⟨hχ, hv⟩
  · have hx' := (g.solvesAll_matchingEquations_iff x).1 h1
    refine ⟨2 • x, Or.inr ⟨rfl, hχ⟩, (g.solvesAll_matchingEquations_iff _).2
      fun f b => by rw [two_nsmul]; exact g.arcSum_add_eq_partner hx' hx' f b,
      fun t k l hk hl hne => (h2 t k l hk hl hne).imp (fun e => by simp [e]) fun e => by simp [e],
      by rw [two_nsmul, octagonCount_add, h3],
      isConnectedCoordinates_two_nsmul hrev hs h1 h2 h3 hcon hχ,
      by rw [two_nsmul]; exact HasEulerCharacteristic.add g hrev hx' hχ hχ, fun v e => ?_⟩
    obtain ⟨⟨p, hp⟩, -⟩ := hcon
    have := congrFun e p
    simp only [linkCoordinates, Pi.smul_apply, smul_eq_mul] at this
    split_ifs at this <;> omega
  · exact ⟨x, Or.inl ⟨rfl, hχ⟩, h1, h2, h3, hcon, hχ, hv⟩

end NormalSurfaces
