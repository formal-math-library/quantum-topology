/-
Paths that can be pushed into a part of a space.
-/
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Subpath

/-!
# Pushing paths into a part of a space

A subset `B` of a space `X` *catches the paths* of `X` when every point of `X` is joined to a
point of `B` and every path of `X` with both ends in `B` is homotopic, with fixed ends, to a path
inside `B`.  To show this it is enough to choose a path from `B` to every point, its *descent*,
and to show for the paths of small size that, closed up by the descents of their ends, they can
be pushed into `B`: the general path is a composite of small ones.

## Main definitions and results

* `TopologicalFour.CatchesPaths`: the part catches the paths of the space.
* `TopologicalFour.IsPushed`: a path closed up by descents is homotopic to a path in the part.
* `TopologicalFour.catchesPaths_of_isPushed`: small paths suffice.
* `TopologicalFour.CatchesPaths.trans`: catching is transitive.
-/

open Set unitInterval Topology

namespace TopologicalFour

variable {X : Type*} [TopologicalSpace X]

/-- Inside the set `Ω`, the set `B` catches the paths: every point of `Ω` is joined in `Ω` to a
point of `B`, and every path in `Ω` with both ends in `B` is homotopic in `Ω`, with fixed ends,
to a path all of whose points lie in `B`. -/
def CatchesPaths (Ω B : Set X) : Prop :=
  (∀ x ∈ Ω, ∃ y ∈ B, JoinedIn Ω y x) ∧
    ∀ ⦃x y : X⦄ (γ : Path x y), x ∈ B → y ∈ B → (∀ s, γ s ∈ Ω) →
      ∃ q : Path x y, (∀ s, q s ∈ B) ∧ γ.HomotopicIn Ω q

/-- If `C` catches the paths of `Ω` and `B` those of `Ω ∩ C`, then `B` catches those of `Ω`,
provided that the points of `B` in `Ω` lie in `C`. -/
theorem CatchesPaths.trans {Ω C B : Set X} (h : CatchesPaths Ω C) (h' : CatchesPaths (Ω ∩ C) B)
    (hBC : ∀ x ∈ B, x ∈ Ω → x ∈ C) : CatchesPaths Ω B := by
  refine ⟨fun x hx => ?_, fun x y γ hx hy hγ => ?_⟩
  · obtain ⟨y, hy, hj⟩ := h.1 x hx
    obtain ⟨z, hz, hj'⟩ := h'.1 y ⟨hj.source_mem, hy⟩
    exact ⟨z, hz, (hj'.mono inter_subset_left).trans hj⟩
  · have hx' : x ∈ Ω := γ.source ▸ hγ 0
    have hy' : y ∈ Ω := γ.target ▸ hγ 1
    obtain ⟨q, hq, hh⟩ := h.2 γ (hBC x hx hx') (hBC y hy hy') hγ
    obtain ⟨q', hq', hh'⟩ := h'.2 q hx hy fun s => ⟨hh.mem_right s, hq s⟩
    exact ⟨q', hq', hh.trans (hh'.mono inter_subset_left)⟩

/-- A path closed up by the descents `d` of its end points is homotopic to a path in `B`. -/
def IsPushed (B : Set X) {b : X → X} (d : ∀ x, Path (b x) x) {x y : X} (γ : Path x y) : Prop :=
  ∃ q : Path (b x) (b y), (∀ s, q s ∈ B) ∧ ((d x).trans (γ.trans (d y).symm)).Homotopic q

namespace IsPushed

variable {B : Set X} {b : X → X} {d : ∀ x, Path (b x) x} {x y z : X}

/-- Being pushed depends only on the homotopy class. -/
theorem congr {γ γ' : Path x y} (h : IsPushed B d γ) (hh : γ.Homotopic γ') : IsPushed B d γ' := by
  obtain ⟨q, hq, hγ⟩ := h
  exact ⟨q, hq, ((Path.Homotopic.refl _).hcomp (hh.symm.hcomp (Path.Homotopic.refl _))).trans hγ⟩

/-- The reverse of a pushed path is pushed. -/
theorem symm {γ : Path x y} (h : IsPushed B d γ) : IsPushed B d γ.symm := by
  obtain ⟨q, hq, hγ⟩ := h
  refine ⟨q.symm, fun s => hq _, ?_⟩
  have h' := hγ.symm₂
  refine Path.Homotopic.trans ?_ h'
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

/-- A composite of pushed paths is pushed. -/
theorem trans {γ : Path x y} {γ' : Path y z} (h : IsPushed B d γ) (h' : IsPushed B d γ') :
    IsPushed B d (γ.trans γ') := by
  obtain ⟨q, hq, hγ⟩ := h
  obtain ⟨q', hq', hγ'⟩ := h'
  refine ⟨q.trans q', Path.trans_mem hq hq', ?_⟩
  refine Path.Homotopic.trans ?_ (hγ.hcomp hγ')
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A path inside `B` is pushed, if the descents of points of `B` stay in `B`. -/
theorem of_mem (hd : ∀ x ∈ B, ∀ s, d x s ∈ B) {γ : Path x y} (hγ : ∀ s, γ s ∈ B) :
    IsPushed B d γ :=
  ⟨_, Path.trans_mem (hd x (γ.source ▸ hγ 0))
    (Path.trans_mem hγ (Path.symm_mem (hd y (γ.target ▸ hγ 1)))), Path.Homotopic.refl _⟩

/-- The descents are pushed, if they start in `B` and descents of points of `B` stay in `B`. -/
theorem descent (hb : ∀ x, b x ∈ B) (hd : ∀ x ∈ B, ∀ s, d x s ∈ B) (x : X) :
    IsPushed B d (d x) := by
  refine ⟨d (b x), hd _ (hb x), ?_⟩
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- A path homotopic to the composite of three pushed paths through a detour is pushed. -/
theorem of_detour {w : X} {l : Path w x} {γ : Path x y} {l' : Path w y}
    (h : IsPushed B d l) (h' : IsPushed B d l') (hh : (l.trans γ).Homotopic l') :
    IsPushed B d γ := by
  refine (h.symm.trans h').congr ?_
  rw [← Path.Homotopic.Quotient.eq] at hh ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hh ⊢
  rw [← hh, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end IsPushed

/-- A property of paths that is closed under composition and homotopy and holds for the paths
inside one of a family of neighbourhoods holds for every path. -/
theorem path_induction {P : ∀ ⦃x y : X⦄, Path x y → Prop}
    (hcongr : ∀ ⦃x y⦄ (γ γ' : Path x y), P γ → γ.Homotopic γ' → P γ')
    (htrans : ∀ ⦃x y z⦄ (γ : Path x y) (γ' : Path y z), P γ → P γ' → P (γ.trans γ'))
    {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x)
    (hsmall : ∀ ⦃x y⦄ (γ : Path x y) (z : X), (∀ s, γ s ∈ N z) → P γ)
    {x y : X} (γ : Path x y) : P γ := by
  have hc₁ : ∀ z, IsOpen (γ ⁻¹' interior (N z)) := fun z => isOpen_interior.preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ z, γ ⁻¹' interior (N z) := fun t _ =>
    mem_iUnion.2 ⟨γ t, mem_interior_iff_mem_nhds.2 (hN (γ t))⟩
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have hpiece : ∀ m : ℕ, P (γ.subpath (t m) (t (m + 1))) := by
    intro m
    obtain ⟨z, hz⟩ := ht m
    refine hsmall _ z fun s => ?_
    have : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := mem_range_self s
    rw [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ m))] at this
    obtain ⟨u, hu, hu'⟩ := this
    rw [← hu']
    exact interior_subset (hz hu)
  have key : ∀ m : ℕ, P (γ.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact hsmall _ (γ 0) fun s => mem_of_mem_nhds (hN (γ 0))
    | succ m ih =>
      exact hcongr _ _ (htrans _ _ ih (hpiece m))
        ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h1
  have gen : ∀ {a' b' : X} (ha : a' = x) (hb : b' = y), P (γ.cast ha hb) → P γ := by
    intro a' b' ha hb
    subst ha hb
    exact id
  exact gen γ.source γ.target h1

/-- If there are descents from `B` to all points, staying in `B` over the points of `B`, for
which small paths are pushed, then every path with both ends in `B` is homotopic to a path in
`B`. -/
theorem exists_homotopic_mem_of_isPushed {B : Set X} {b : X → X} {d : ∀ x, Path (b x) x}
    (hd : ∀ x ∈ B, ∀ s, d x s ∈ B) {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x)
    (hsmall : ∀ ⦃x y⦄ (γ : Path x y) (z : X), (∀ s, γ s ∈ N z) → IsPushed B d γ)
    {x y : X} (γ : Path x y) (hx : x ∈ B) (hy : y ∈ B) :
    ∃ q : Path x y, (∀ s, q s ∈ B) ∧ γ.Homotopic q := by
  obtain ⟨q, hq, hγ⟩ := path_induction (P := fun x y γ => IsPushed B d γ)
    (fun _ _ _ _ h hh => h.congr hh) (fun _ _ _ _ _ h h' => h.trans h') hN hsmall γ
  refine ⟨(d x).symm.trans (q.trans (d y)),
    Path.trans_mem (Path.symm_mem (hd x hx)) (Path.trans_mem hq (hd y hy)), ?_⟩
  rw [← Path.Homotopic.Quotient.eq] at hγ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hγ ⊢
  rw [← hγ]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Inside `Ω`, the set `B` catches the paths as soon as the subspace `Ω` has descents from `B`,
staying in `B` over the points of `B`, for which small paths are pushed. -/
theorem catchesPaths_of_isPushed {Ω B : Set X} {b : Ω → Ω} {d : ∀ x, Path (b x) x}
    (hb : ∀ x, (b x : X) ∈ B) (hd : ∀ x : Ω, (x : X) ∈ B → ∀ s, (d x s : X) ∈ B)
    {N : Ω → Set Ω} (hN : ∀ x, N x ∈ 𝓝 x)
    (hsmall : ∀ ⦃x y⦄ (γ : Path x y) (z : Ω), (∀ s, γ s ∈ N z) →
      IsPushed (Subtype.val ⁻¹' B) d γ) :
    CatchesPaths Ω B := by
  refine ⟨fun x hx => ?_, fun x y γ hx hy hγ => ?_⟩
  · let p := (d ⟨x, hx⟩).map continuous_subtype_val
    exact ⟨_, hb ⟨x, hx⟩, p, fun s => (d ⟨x, hx⟩ s).2⟩
  · obtain ⟨q, hq, hh⟩ :=
      exists_homotopic_mem_of_isPushed hd hN hsmall (γ.subtypeMk hγ) hx hy
    refine ⟨q.map continuous_subtype_val, hq, hγ, fun s => (q s).2, ?_⟩
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hh

/-- Three sides of a continuous square give a path homotopic to the fourth. -/
theorem homotopic_trans_of_square (F : C(I × I, X)) {a b c d : X} (l : Path a b) (t : Path b c)
    (u : Path a d) (r : Path d c) (hl : ∀ s, l s = F (0, s)) (ht : ∀ s, t s = F (s, 1))
    (hu : ∀ s, u s = F (s, 0)) (hr : ∀ s, r s = F (1, s)) :
    (l.trans t).Homotopic (u.trans r) := by
  let L : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  let T : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let U : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let R : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  refine Path.Homotopic.of_forall_eq (fun s => ?_) (fun s => ?_)
    ((SimplyConnectedSpace.paths_homotopic (L.trans T) (U.trans R)).map F)
  · show _ = F ((L.trans T) s)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hl _
    · exact ht _
  · show _ = F ((U.trans R) s)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hu _
    · exact hr _

end TopologicalFour
