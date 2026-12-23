/-
Simply connected spaces from simply connected dense subsets.
-/
import Canon.Lemmas.Topology.GoodCoverLoops
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Simple connectedness from a dense subset

If every point of a locally path connected space has a simply connected open neighbourhood that
meets a simply connected dense set in a path connected set, then the space is simply connected:
loops are pushed into the dense set.

## Main results

* `Topology.simplyConnectedSpace_of_dense`.
-/

open Set Topology unitInterval

namespace Topology

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- In a locally path connected space every point of an open set is joined in it to a point of a
dense set. -/
theorem exists_joinedIn_mem_dense [LocallyPathConnectedSpace X] (hd : Dense S) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) : ∃ e ∈ S, JoinedIn U x e := by
  obtain ⟨e, he, heS⟩ := hd.inter_open_nonempty _ (hU.pathComponentIn x)
    ⟨x, mem_pathComponentIn_self hx⟩
  exact ⟨e, heS, he⟩

/-- **Simple connectedness from a dense subset.** -/
theorem simplyConnectedSpace_of_dense [LocallyPathConnectedSpace X] (hd : Dense S)
    (hS : IsSimplyConnected S)
    (hloc : ∀ x, ∃ B, IsOpen B ∧ x ∈ B ∧ IsSimplyConnected B ∧ IsPathConnected (B ∩ S)) :
    SimplyConnectedSpace X := by
  choose B hBo hxB hBs hBS using hloc
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  have hjoin : ∀ x, Joined x₀ x := fun x => by
    obtain ⟨e, he, hj⟩ := exists_joinedIn_mem_dense hd isOpen_univ (mem_univ x)
    exact ((hS.isPathConnected.joinedIn _ hx₀ _ he).joined).trans hj.joined.symm
  have : PathConnectedSpace X :=
    ⟨⟨x₀⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨this, fun x γ₀ => ?_⟩
  -- move the base point into `S`
  suffices key : ∀ γ : Path x₀ x₀, γ.Homotopic (Path.refl x₀) by
    have p := (hjoin x).somePath
    have h := key ((p.trans γ₀).trans p.symm)
    rw [← Path.Homotopic.Quotient.eq] at h ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
    calc Path.Homotopic.Quotient.mk γ₀
        = ((Path.Homotopic.Quotient.mk p).symm.trans
            (((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk γ₀)).trans
              (Path.Homotopic.Quotient.mk p).symm)).trans (Path.Homotopic.Quotient.mk p) := by
          simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc _
            (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk γ₀)]
      _ = _ := by rw [h]; simp
  intro γ
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => γ ⁻¹' B x) (fun x => (hBo x).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, hxB (γ s)⟩
  choose b hb using hsub
  have hmem : ∀ n, γ (t n) ∈ B (b n) ∧ γ (t (n + 1)) ∈ B (b n) := fun n =>
    ⟨hb n (left_mem_Icc.2 (hmono n.le_succ)), hb n (right_mem_Icc.2 (hmono n.le_succ))⟩
  -- the statement carried along the subdivision
  have step : ∀ n, ∃ e ∈ S, ∃ lk : Path (γ (t n)) e, (∀ s, lk s ∈ B (b n)) ∧
      ∃ τ : Path (γ 0) e, (∀ s, τ s ∈ S) ∧
        (((γ.subpath 0 (t n)).trans lk)).Homotopic τ := by
    intro n
    induction n with
    | zero =>
      have e0 : γ (t 0) = x₀ := by rw [ht0, γ.source]
      refine ⟨x₀, hx₀, (Path.refl x₀).cast e0 rfl, fun s => ?_,
        (Path.refl x₀).cast γ.source rfl, fun s => hx₀, ?_⟩
      · simpa [e0] using (hmem 0).1
      · have : (γ.subpath 0 (t 0)) = (Path.refl x₀).cast γ.source e0 := by
          ext s
          simp [Path.subpath, ht0]
        rw [this]
        have hc : ((Path.refl x₀).cast γ.source e0).trans ((Path.refl x₀).cast e0 rfl) =
            ((Path.refl x₀).trans (Path.refl x₀)).cast γ.source rfl := by
          ext s
          simp [Path.trans_apply]
        rw [hc, Path.refl_trans_refl]
    | succ n ih =>
      obtain ⟨e, he, lk, hlk, τ, hτ, hlkτ⟩ := ih
      obtain ⟨e', he', hj⟩ := exists_joinedIn_mem_dense hd
        ((hBo (b n)).inter (hBo (b (n + 1)))) ⟨(hmem n).2, (hmem (n + 1)).1⟩
      set lk' := hj.somePath
      have hρ := (hBS (b n)).joinedIn e ⟨by simpa using hlk 1, he⟩ e'
        ⟨by simpa [lk'] using (hj.somePath_mem 1).1, he'⟩
      refine ⟨e', he', lk', fun s => (hj.somePath_mem s).2, τ.trans hρ.somePath, fun s => ?_, ?_⟩
      · have : ∀ y ∈ range (τ.trans hρ.somePath), y ∈ S := by
          rw [Path.trans_range]
          rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
          · exact hτ u
          · exact (hρ.somePath_mem u).2
        exact this _ (mem_range_self s)
      · have hin : ((lk.symm.trans (γ.subpath (t n) (t (n + 1)))).trans lk').Homotopic
            hρ.somePath := by
          refine homotopic_of_isSimplyConnected (hBs (b n)) _ _ (fun u => ?_)
            fun u => (hρ.somePath_mem u).1
          have : ∀ y ∈ range ((lk.symm.trans (γ.subpath (t n) (t (n + 1)))).trans lk'),
              y ∈ B (b n) := by
            rw [Path.trans_range, Path.trans_range, Path.symm_range,
              Path.range_subpath_of_le _ _ _ (hmono n.le_succ)]
            rintro _ ((⟨u, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, rfl⟩)
            · exact hlk u
            · exact hb n hu
            · exact (hj.somePath_mem u).1
          exact this _ (mem_range_self u)
        have hcat := Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n + 1))
        rw [← Path.Homotopic.Quotient.eq] at hlkτ hin ⊢
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hlkτ hin ⊢
        rw [← hin, ← hlkτ, ← show Path.Homotopic.Quotient.mk ((γ.subpath 0 (t n)).trans
            (γ.subpath (t n) (t (n + 1)))) = Path.Homotopic.Quotient.mk (γ.subpath 0 (t (n + 1)))
          from Path.Homotopic.Quotient.eq.2 ⟨hcat⟩]
        simp [Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk lk)]
  obtain ⟨e, he, lk, hlk, τ, hτ, hlkτ⟩ := step N
  have e1 : γ (t N) = x₀ := by rw [hN N le_rfl, γ.target]
  have hlk0 : x₀ ∈ B (b N) := e1 ▸ (hmem N).1
  have hρ := (hBS (b N)).joinedIn x₀ ⟨hlk0, hx₀⟩ e ⟨by simpa using hlk 1, he⟩
  have h1 : γ.Homotopic ((τ.trans hρ.somePath.symm).cast γ.source.symm rfl) := by
    have hlkρ : lk.Homotopic (hρ.somePath.cast e1 rfl) :=
      homotopic_of_isSimplyConnected (hBs (b N)) _ _ hlk fun u => (hρ.somePath_mem u).1
    have h2 : (γ.subpath 0 (t N)) = γ.cast γ.source e1 := by
      ext s
      simp [Path.subpath, hN N le_rfl]
    rw [h2] at hlkτ
    rw [← Path.Homotopic.Quotient.eq] at hlkτ hlkρ ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_cast] at hlkτ hlkρ ⊢
    rw [hlkρ] at hlkτ
    rw [← hlkτ, Path.Homotopic.Quotient.mk_symm]
    have hcast : ∀ {u u' z z' w : X} (P : Path.Homotopic.Quotient u z)
        (Q : Path.Homotopic.Quotient z w) (hu : u' = u) (hz : z' = z),
        P = (((P.cast hu hz).trans (Q.cast hz rfl)).trans Q.symm).cast hu.symm rfl := by
      rintro u u' z z' w P Q rfl rfl
      simp [Path.Homotopic.Quotient.trans_assoc]
    exact hcast _ _ γ.source e1
  refine h1.trans (homotopic_of_isSimplyConnected hS _ _ (fun u => ?_) fun _ => hx₀)
  have : ∀ y ∈ range (τ.trans hρ.somePath.symm), y ∈ S := by
    rw [Path.trans_range, Path.symm_range]
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact hτ v
    · exact (hρ.somePath_mem v).2
  exact this _ (mem_range_self u)

end Topology
