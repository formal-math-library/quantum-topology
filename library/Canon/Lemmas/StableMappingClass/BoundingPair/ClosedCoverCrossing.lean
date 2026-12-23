/-
Generation of the fundamental group of a union of two closed sets by a given crossing loop.
-/
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.UnitInterval

/-!
# Generation by a given crossing loop

A sharper form of `FundamentalGroup.exists_closure_eq_top_of_closed_cover`: when a space is the
union of two closed path-connected sets meeting in the path components of `b` and `r`, the loop
out along a given path of the first from `b` to `r` and back along a given path of the second
generates with the two groups.

## Main results

* `StableMappingClass.closure_crossing_eq_top_of_closed_cover`
-/

noncomputable section

open Set Topology unitInterval

namespace StableMappingClass

open FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- If a space is covered by two closed path-connected sets, every common point is joined inside
both to `b` or inside both to `r`, and near each common point paths are homotopic and join to it
inside either set, then the images of the two groups and the loop out along a path from `b` to `r`
in one set and back along one in the other generate the group at `b`. -/
theorem closure_crossing_eq_top_of_closed_cover {A₁ A₂ : Set X} (h₁ : IsClosed A₁)
    (h₂ : IsClosed A₂) (hu : A₁ ∪ A₂ = univ) (hp₁ : IsPathConnected A₁)
    (hp₂ : IsPathConnected A₂) {b r : X} (hb₁ : b ∈ A₁) (hb₂ : b ∈ A₂) (hr₁ : r ∈ A₁)
    (hr₂ : r ∈ A₂)
    (hC : ∀ x ∈ A₁ ∩ A₂, JoinedIn (A₁ ∩ A₂) b x ∨ JoinedIn (A₁ ∩ A₂) r x)
    (hloc : ∀ x ∈ A₁ ∩ A₂, ∃ V W : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      (∀ (u v : X) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ A₁, JoinedIn (W ∩ A₁) y x) ∧ ∀ y ∈ V ∩ A₂, JoinedIn (W ∩ A₂) y x)
    (q₁ : Path b r) (hq₁ : ∀ t, q₁ t ∈ A₁) (q₂ : Path b r) (hq₂ : ∀ t, q₂ t ∈ A₂) :
    Subgroup.closure (insert (fromPath (Path.Homotopic.Quotient.mk (q₁.trans q₂.symm)))
      (range (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A₁, X)) ⟨b, hb₁⟩) ∪
        range (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A₂, X)) ⟨b, hb₂⟩))) = ⊤ := by
  classical
  -- connecting paths from the base point
  have hsel : ∀ x : X, ∃ p : Path b x,
      (x ∈ A₁ → ∀ t, p t ∈ A₁) ∧ (x ∉ A₁ → ∀ t, p t ∈ A₂) := fun x => by
    by_cases hx : x ∈ A₁
    · obtain ⟨p, hp⟩ := hp₁.joinedIn b hb₁ x hx
      exact ⟨p, fun _ => hp, fun h => absurd hx h⟩
    · have hx₂ : x ∈ A₂ := (hu.symm.subset (mem_univ x)).resolve_left hx
      obtain ⟨p, hp⟩ := hp₂.joinedIn b hb₂ x hx₂
      exact ⟨p, fun h => absurd h hx, fun _ => hp⟩
  choose c hc₁ hc₂ using hsel
  have hsel₂ : ∀ x : A₂, ∃ p : Path b (x : X), ∀ t, p t ∈ A₂ := fun x =>
    ⟨_, (hp₂.joinedIn b hb₂ x x.2).somePath_mem⟩
  choose e he using hsel₂
  set S : Subgroup (FundamentalGroup X b) := Subgroup.closure
    (insert (fromPath (Path.Homotopic.Quotient.mk (q₁.trans q₂.symm)))
      (range (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A₁, X)) ⟨b, hb₁⟩) ∪
        range (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A₂, X)) ⟨b, hb₂⟩))) with hS
  -- loops in one of the two sets
  have hin₁ : ∀ ℓ : Path b b, (∀ t, ℓ t ∈ A₁) → fromPath (Path.Homotopic.Quotient.mk ℓ) ∈ S :=
    fun ℓ hℓ => Subgroup.subset_closure (Or.inr (Or.inl
      ⟨fromPath (Path.Homotopic.Quotient.mk ((ℓ.subtypeMk hℓ).cast (by simp) (by simp))), rfl⟩))
  have hin₂ : ∀ ℓ : Path b b, (∀ t, ℓ t ∈ A₂) → fromPath (Path.Homotopic.Quotient.mk ℓ) ∈ S :=
    fun ℓ hℓ => Subgroup.subset_closure (Or.inr (Or.inr
      ⟨fromPath (Path.Homotopic.Quotient.mk ((ℓ.subtypeMk hℓ).cast (by simp) (by simp))), rfl⟩))
  have hmul : ∀ P Q : Path.Homotopic.Quotient b b, fromPath P ∈ S → fromPath Q ∈ S →
      fromPath (P.trans Q) ∈ S := fun P Q hP hQ => by
    rw [show fromPath (P.trans Q) = fromPath Q * fromPath P from rfl]
    exact S.mul_mem hQ hP
  have hinv : ∀ P : Path.Homotopic.Quotient b b, fromPath P ∈ S → fromPath P.symm ∈ S :=
    fun _ hP => S.inv_mem hP
  -- the crossing at a common point
  have hcross : ∀ x : A₂,
      fromPath ((Path.Homotopic.Quotient.mk (c x)).trans
        (Path.Homotopic.Quotient.mk (e x)).symm) ∈ S := by
    rintro ⟨x, hx₂⟩
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    by_cases hx₁ : x ∈ A₁
    swap
    · exact hin₂ _ (Path.trans_mem (hc₂ x hx₁) fun t => he _ _)
    have key : ∀ (s : X) (hs₁ : s ∈ A₁) (hs₂ : s ∈ A₂), JoinedIn (A₁ ∩ A₂) s x →
        fromPath (Path.Homotopic.Quotient.mk ((c s).trans (e ⟨s, hs₂⟩).symm)) ∈ S →
        fromPath (Path.Homotopic.Quotient.mk ((c x).trans (e ⟨x, hx₂⟩).symm)) ∈ S := by
      intro s hs₁ hs₂ hj hs
      obtain ⟨γ, hγ⟩ := hj
      have h₁' := hin₁ (((c x).trans γ.symm).trans (c s).symm) (Path.trans_mem
        (Path.trans_mem (hc₁ x hx₁) fun t => (hγ _).1) fun t => hc₁ s hs₁ _)
      have h₂' := hin₂ (((e ⟨s, hs₂⟩).trans γ).trans (e ⟨x, hx₂⟩).symm) (Path.trans_mem
        (Path.trans_mem (he _) fun t => (hγ _).2) fun t => he _ _)
      convert hmul _ _ (hmul _ _ h₁' hs) h₂' using 2
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c s)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (e ⟨s, hs₂⟩)).symm,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ).symm]
    rcases hC x ⟨hx₁, hx₂⟩ with h | h
    · refine key b hb₁ hb₂ h ?_
      rw [Path.Homotopic.Quotient.mk_trans]
      refine hmul _ _ (hin₁ _ (hc₁ b hb₁)) ?_
      rw [Path.Homotopic.Quotient.mk_symm]
      exact hinv _ (hin₂ _ (he ⟨b, hb₂⟩))
    · refine key r hr₁ hr₂ h ?_
      have h₁' := hin₁ ((c r).trans q₁.symm) (Path.trans_mem (hc₁ r hr₁) fun t => hq₁ _)
      have h₂' := hin₂ (q₂.trans (e ⟨r, hr₂⟩).symm) (Path.trans_mem hq₂ fun t => he _ _)
      convert hmul _ _ (hmul _ _ h₁' (Subgroup.subset_closure (mem_insert _ _))) h₂' using 2
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q₁).symm,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q₂).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  -- paths between arbitrary points, closed up by the connecting paths
  let Good : ∀ {u v : X}, Path.Homotopic.Quotient u v → Prop := fun {u v} P =>
    fromPath (((Path.Homotopic.Quotient.mk (c u)).trans P).trans
      (Path.Homotopic.Quotient.mk (c v)).symm) ∈ S
  have hgtrans : ∀ {u v w : X} (P : Path.Homotopic.Quotient u v)
      (Q : Path.Homotopic.Quotient v w), Good P → Good Q → Good (P.trans Q) := by
    intro u v w P Q hP hQ
    show fromPath _ ∈ S
    convert hmul _ _ hP hQ using 2
    simp only [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c v)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hgood₁ : ∀ {u v : X} (p : Path u v), (∀ t, p t ∈ A₁) →
      Good (Path.Homotopic.Quotient.mk p) := by
    intro u v p hp
    show fromPath _ ∈ S
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    exact hin₁ _ (Path.trans_mem (Path.trans_mem (hc₁ u (p.source ▸ hp 0)) hp)
      fun t => hc₁ v (p.target ▸ hp 1) _)
  have hgood₂ : ∀ {u v : X} (p : Path u v), (∀ t, p t ∈ A₂) →
      Good (Path.Homotopic.Quotient.mk p) := by
    intro u v p hp
    let u' : A₂ := ⟨u, p.source ▸ hp 0⟩
    let v' : A₂ := ⟨v, p.target ▸ hp 1⟩
    show fromPath _ ∈ S
    have hmid := hin₂ (((e u').trans p).trans (e v').symm)
      (Path.trans_mem (Path.trans_mem (he _) hp) fun t => he _ _)
    convert hmul _ _ (hmul _ _ (hcross u') hmid) (hinv _ (hcross v')) using 2
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq, Path.Homotopic.Quotient.trans_assoc]
    simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (e u')).symm,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (e v')).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨γ, rfl⟩ : ∃ γ : Path b b, fromPath (Path.Homotopic.Quotient.mk γ) = g := by
    induction g using Path.Homotopic.Quotient.ind with | _ γ => exact ⟨γ, rfl⟩
  choose V W hV hxV hVW hWhom hj₁ hj₂ using hloc
  let cov : (↥(A₁ ∩ A₂)) ⊕ Bool → Set I := fun i =>
    γ ⁻¹' Sum.elim (fun x => V x.1 x.2) (fun s => if s then A₁ᶜ else A₂ᶜ) i
  have hcov₁ : ∀ i, IsOpen (cov i) := by
    rintro (x | s)
    · exact (hV x.1 x.2).preimage γ.continuous
    · cases s
      exacts [h₂.isOpen_compl.preimage γ.continuous, h₁.isOpen_compl.preimage γ.continuous]
  have hcov₂ : (univ : Set I) ⊆ ⋃ i, cov i := fun t _ => by
    by_cases ht₁ : γ t ∈ A₁
    · by_cases ht₂ : γ t ∈ A₂
      · exact mem_iUnion.2 ⟨Sum.inl ⟨γ t, ht₁, ht₂⟩, hxV _ _⟩
      · exact mem_iUnion.2 ⟨Sum.inr false, ht₂⟩
    · exact mem_iUnion.2 ⟨Sum.inr true, ht₁⟩
  obtain ⟨s, hs0, hsm, ⟨n, hn⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov₁ hcov₂
  have key : ∀ m, Good (Path.Homotopic.Quotient.mk (γ.subpath 0 (s m))) := fun m => by
    induction m with
    | zero =>
      show fromPath _ ∈ S
      rw [hs0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      exact S.one_mem
    | succ m ih =>
      have hstep : Good (Path.Homotopic.Quotient.mk (γ.subpath (s m) (s (m + 1)))) := by
        obtain ⟨i, hi⟩ := hs m
        set p := γ.subpath (s m) (s (m + 1)) with hpdef
        have hr' : ∀ t, p t ∈ Sum.elim (fun x : ↥(A₁ ∩ A₂) => V x.1 x.2)
            (fun s => if s then A₁ᶜ else A₂ᶜ) i := fun t => by
          have hm : p t ∈ range p := mem_range_self t
          rw [hpdef, Path.range_subpath_of_le _ _ _ (hsm (Nat.le_succ m))] at hm
          obtain ⟨u, hu', hu''⟩ := hm
          exact hu'' ▸ hi hu'
        have hor : ∀ y : X, y ∈ A₁ ∨ y ∈ A₂ := fun y => hu.symm.subset (mem_univ y)
        rcases i with x | _ | _
        · have hside : ∀ y ∈ V x.1 x.2, ∃ q : Path y x.1, (∀ t, q t ∈ W x.1 x.2) ∧
              ((∀ t, q t ∈ A₁) ∨ ∀ t, q t ∈ A₂) := fun y hy => by
            rcases hor y with h | h
            · obtain ⟨q, hq⟩ := hj₁ x.1 x.2 y ⟨hy, h⟩
              exact ⟨q, fun t => (hq t).1, Or.inl fun t => (hq t).2⟩
            · obtain ⟨q, hq⟩ := hj₂ x.1 x.2 y ⟨hy, h⟩
              exact ⟨q, fun t => (hq t).1, Or.inr fun t => (hq t).2⟩
          obtain ⟨q₁, hq₁, hq₁'⟩ := hside (γ (s m)) (by simpa [hpdef] using hr' 0)
          obtain ⟨q₂, hq₂, hq₂'⟩ := hside (γ (s (m + 1))) (by simpa [hpdef] using hr' 1)
          have hhom : p.Homotopic (q₁.trans q₂.symm) := hWhom x.1 x.2 _ _ p _
            (fun t => hVW _ _ (hr' t)) (Path.trans_mem hq₁ fun t => hq₂ _)
          rw [Path.Homotopic.Quotient.eq.2 hhom, Path.Homotopic.Quotient.mk_trans]
          refine hgtrans _ _ ?_ ?_
          · exact hq₁'.elim (hgood₁ q₁) (hgood₂ q₁)
          · exact hq₂'.elim (fun h => hgood₁ q₂.symm fun t => h _)
              fun h => hgood₂ q₂.symm fun t => h _
        · exact hgood₁ p fun t => (hor _).resolve_right (hr' t)
        · exact hgood₂ p fun t => (hor _).resolve_left (hr' t)
      have e1 : Path.Homotopic.Quotient.mk (γ.subpath 0 (s (m + 1))) =
          (Path.Homotopic.Quotient.mk (γ.subpath 0 (s m))).trans
            (Path.Homotopic.Quotient.mk (γ.subpath (s m) (s (m + 1)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact (Path.Homotopic.Quotient.eq.2
          ⟨Path.Homotopy.subpathTransSubpath γ 0 (s m) (s (m + 1))⟩).symm
      rw [e1]
      exact hgtrans _ _ ih hstep
  have hfull := key n
  have hext : ∀ {u v u' v' : X} (p : Path u v) (q : Path u' v'), (∀ t, p t = q t) →
      Good (Path.Homotopic.Quotient.mk p) → Good (Path.Homotopic.Quotient.mk q) := by
    intro u v u' v' p q hpq hp
    obtain rfl : u = u' := by rw [← p.source, ← q.source, hpq]
    obtain rfl : v = v' := by rw [← p.target, ← q.target, hpq]
    rwa [← Path.ext (funext hpq)]
  have hgood : Good (Path.Homotopic.Quotient.mk γ) :=
    hext _ γ (fun t => by rw [hn n le_rfl]; simp [Path.subpath]) hfull
  have hcb := hin₁ (c b) (hc₁ b hb₁)
  have := hmul _ _ (hmul _ _ (hinv _ hcb) hgood) hcb
  have heq : (((Path.Homotopic.Quotient.mk (c b)).symm).trans
      (((Path.Homotopic.Quotient.mk (c b)).trans (Path.Homotopic.Quotient.mk γ)).trans
        (Path.Homotopic.Quotient.mk (c b)).symm)).trans (Path.Homotopic.Quotient.mk (c b)) =
      Path.Homotopic.Quotient.mk γ := by
    simp only [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c b)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [heq] at this
  exact this

end StableMappingClass
