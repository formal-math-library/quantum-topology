/-
Spaces with a closed set of isolated points removed.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Removing isolated points that do not disconnect

Let `D` be a closed subset of a space and let each of its points have an open simply connected
neighbourhood, disjoint from those of the other points. If these neighbourhoods stay
path-connected without the point, every path with ends off `D` is homotopic to one off `D`.
For example `D` is a finite subset of the interior of a manifold of dimension at least three.

## Main results

* `Path.exists_homotopic_avoid`: paths can be moved off `D`.
-/

open Set Topology unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {D : Set X} {V : D → Set X}

omit [TopologicalSpace X] in
/-- A point of `D` lies in the neighbourhood of no other point of `D`. -/
lemma Set.subtype_eq_of_mem_pairwiseDisjoint (hmem : ∀ d : D, ↑d ∈ V d)
    (hdisj : Pairwise fun d d' => Disjoint (V d) (V d')) {d : D} {x : X} (hx : x ∈ V d)
    (hxD : x ∈ D) : x = d := by
  by_contra h
  exact Set.disjoint_left.1 (hdisj fun e : (⟨x, hxD⟩ : D) = d => h (congrArg Subtype.val e))
    (hmem ⟨x, hxD⟩) hx

namespace Path

/-- A path with ends off a closed set of isolated points, whose neighbourhoods are simply
connected and path-connected without the point, is homotopic to a path off the set. -/
theorem exists_homotopic_avoid (hD : IsClosed D) (hV : ∀ d, IsOpen (V d))
    (hmem : ∀ d : D, ↑d ∈ V d) (hdisj : Pairwise fun d d' => Disjoint (V d) (V d'))
    (hsc : ∀ d, IsSimplyConnected (V d)) (hpc : ∀ d : D, IsPathConnected (V d \ {↑d}))
    {a b : X} (γ : Path a b) (ha : a ∉ D) (hb : b ∉ D) :
    ∃ γ' : Path a b, γ'.Homotopic γ ∧ ∀ s, γ' s ∉ D := by
  let C : Option D → Set X := fun i => i.elim Dᶜ V
  have hC : ∀ x, ∃ i, x ∈ C i := fun x =>
    (em (x ∈ D)).elim (fun h => ⟨some ⟨x, h⟩, hmem ⟨x, h⟩⟩) fun h => ⟨none, h⟩
  -- every point is joined to a point off `D` inside every member of the cover that contains it
  have hout : ∀ x, ∃ y, y ∉ D ∧ ∃ δ : Path y x, ∀ i, x ∈ C i → ∀ s, δ s ∈ C i := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨y, hy, hy'⟩ := (hpc ⟨x, hx⟩).nonempty
      refine ⟨y, fun hyD => hy' (Set.subtype_eq_of_mem_pairwiseDisjoint hmem hdisj hy hyD),
        ((hsc ⟨x, hx⟩).isPathConnected.joinedIn y hy x (hmem _)).somePath, ?_⟩
      rintro (_ | d) hi s
      · exact absurd hx hi
      · obtain rfl : ⟨x, hx⟩ = d := Subtype.ext (Set.subtype_eq_of_mem_pairwiseDisjoint hmem hdisj hi hx)
        exact ((hsc _).isPathConnected.joinedIn y hy x (hmem _)).somePath_mem s
    · exact ⟨x, hx, Path.refl x, fun i hi _ => hi⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => γ ⁻¹' C i)
      (fun i => (by cases i; exacts [hD.isOpen_compl, hV _] : IsOpen (C i)).preimage γ.continuous)
      fun s _ => mem_iUnion.2 (hC (γ s))
  have key : ∀ m, ∃ y, ∃ η : Path (γ 0) y, (∀ s, η s ∉ D) ∧ ∃ δ : Path y (γ (t m)),
      (∀ i, γ (t m) ∈ C i → ∀ s, δ s ∈ C i) ∧ (η.trans δ).Homotopic (γ.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0]
      refine ⟨γ 0, Path.refl _, fun _ => ?_, Path.refl _, fun i hi _ => hi, ?_⟩
      · simpa using ha
      · rw [Path.subpath_self, Path.refl_trans_refl]
    | succ m ih =>
      obtain ⟨y, η, hη, δ, hδ, hh⟩ := ih
      obtain ⟨y', hy', δ', hδ'⟩ := hout (γ (t (m + 1)))
      obtain ⟨i, hi⟩ := ht m
      have hle := htmono (Nat.le_succ m)
      have hseg : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ C i := fun s => by
        have hs : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ hle] at hs
        obtain ⟨r, hr, hrs⟩ := hs
        exact hrs ▸ hi hr
      let c := δ.trans ((γ.subpath (t m) (t (m + 1))).trans δ'.symm)
      have hc : ∀ s, c s ∈ C i := Path.trans_mem (hδ i (hi ⟨le_rfl, hle⟩))
        (Path.trans_mem hseg (Path.symm_mem (hδ' i (hi ⟨hle, le_rfl⟩))))
      obtain ⟨e, heD, he⟩ : ∃ e : Path y y', (∀ s, e s ∉ D) ∧ e.Homotopic c := by
        cases i with
        | none => exact ⟨c, hc, Path.Homotopic.refl c⟩
        | some d =>
          have hy : y ∈ V d \ {↑d} := ⟨by simpa [C] using hc 0, fun e => by
            have := hη 1
            rw [η.target, e] at this
            exact this d.2⟩
          have hy₁ : y' ∈ V d \ {↑d} := ⟨by simpa [C] using hc 1, fun e => hy' (e ▸ d.2)⟩
          have hj := (hpc d).joinedIn y hy y' hy₁
          exact ⟨hj.somePath,
            fun s hs =>
              (hj.somePath_mem s).2 (Set.subtype_eq_of_mem_pairwiseDisjoint hmem hdisj (hj.somePath_mem s).1 hs),
            Path.Homotopic.of_forall_mem_of_isSimplyConnected (hsc d) _ _
              (fun s => (hj.somePath_mem s).1) hc⟩
      refine ⟨y', η.trans e, Path.trans_mem (s := Dᶜ) hη heD, δ', hδ', ?_⟩
      have hs : ((γ.subpath 0 (t m)).trans (γ.subpath (t m) (t (m + 1)))).Homotopic
          (γ.subpath 0 (t (m + 1))) := ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩
      refine Path.Homotopic.trans ?_ ((hh.hcomp (Path.Homotopic.refl _)).trans hs)
      refine Path.Homotopic.trans
        (((Path.Homotopic.refl η).hcomp he).hcomp (Path.Homotopic.refl _)) ?_
      rw [← Path.Homotopic.Quotient.eq]
      simp only [c, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  obtain ⟨y, η, hη, δ, hδ, hh⟩ := key N
  have hend : γ (t N) = b := by rw [hN N le_rfl, γ.target]
  refine ⟨(η.trans δ).cast γ.source.symm hend.symm, ?_, ?_⟩
  · have h2 : ((γ.subpath 0 (t N)).cast γ.source.symm hend.symm) = γ := by
      ext s
      simp [Path.subpath, hN N le_rfl]
    exact (hh.pathCast γ.source.symm hend.symm).trans (h2.symm ▸ Path.Homotopic.refl _)
  · intro s
    refine Path.trans_mem (s := Dᶜ) hη (hδ none ?_) s
    show γ (t N) ∉ D
    rwa [hend]

end Path
