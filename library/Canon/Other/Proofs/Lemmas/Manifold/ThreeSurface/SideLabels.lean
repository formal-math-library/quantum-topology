import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedSides
import Canon.Other.Proofs.Lemmas.Topology.LiftedRegions

/-!
# Classes on the sides of a labelled surface

When the two halves at every point of a two-sided surface carry the ends of its edge, and a loop
that fixes the edge comes from the surface, vertex labels separate the lifted regions. So a class
of paths between two points off the surface comes from its complement exactly when it keeps the
vertex label, and one between points of the surface comes from it exactly when it keeps the edge.

## Main results

* `Canon.IsSmoothTwoSidedSurface.hasSides_of_halvesMatch`
* `Canon.Labelling.exists_path_of_edge_eq`
* `Canon.Labelling.exists_compl_class_iff`
* `Canon.Labelling.exists_surface_class_iff`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Path

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  [MulAction (FundamentalGroup M x₀) V] {S : Set M}
  {Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ}
  {Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S}

/-- Halves that carry the two ends of the edge, up to their order, give sides in that order. -/
theorem IsSmoothTwoSidedSurface.hasSides_of_halvesMatch [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [PathConnectedSpace M] (hS : IsSmoothTwoSidedSurface S)
    (hm : ∀ x (hx : x ∈ S) (O A B : Set M), IsSurfaceHalves S O A B → x ∈ O →
      HalvesMatch Lc Ls O A B x hx) : Lc.HasSides Ls := by
  intro x hx
  obtain ⟨O, A, B, hxO, -, h⟩ := hS.exists_isSurfaceHalves hx isOpen_univ (mem_univ x)
  have hAS : A ⊆ O \ S := h.diff_eq ▸ subset_union_left
  have hBS : B ⊆ O \ S := h.diff_eq ▸ subset_union_right
  obtain ⟨a, ha⟩ := h.isPathConnected_left.nonempty
  obtain ⟨b, hb⟩ := h.isPathConnected_right.nonempty
  obtain ⟨ηa, hηa⟩ := h.isPathConnected.joinedIn x hxO a (hAS ha).1
  obtain ⟨ηb, hηb⟩ := h.isPathConnected.joinedIn x hxO b (hBS hb).1
  let p₀ : Homotopic.Quotient x₀ x := .mk (PathConnectedSpace.somePath x₀ x)
  -- on a half the label does not depend on the point
  have hconst : ∀ {H : Set M}, IsPathConnected H → H ⊆ O \ S → ∀ {c : M} (hc : c ∈ H)
      (ηc : Path x c), (∀ t, ηc t ∈ O) → ∀ y ∈ H, ∀ (hy : y ∈ Sᶜ) (η : Path x y),
        (∀ t, η t ∈ O) → ∀ (hc' : c ∈ Sᶜ) (q : Homotopic.Quotient x₀ x),
          Lc.toFun y hy (q.trans (.mk η)) = Lc.toFun c hc' (q.trans (.mk ηc)) := by
    intro H hH hHO c hc ηc hηc y hy hy' η hη hc' q
    obtain ⟨ζ, hζ⟩ := hH.joinedIn c hc y hy
    rw [← Lc.map_path c y hc' hy' (q.trans (.mk ηc)) ζ fun t => (hHO (hζ t)).2,
      Homotopic.Quotient.trans_assoc, ← Homotopic.Quotient.mk_trans]
    congr 2
    refine Homotopic.Quotient.eq.2 (h.homotopic _ _ _ _ hη fun t => ?_)
    have ht : (ηc.trans ζ) t ∈ range (ηc.trans ζ) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hηc r, (hHO (hζ r)).1]
  -- all classes are moved by loops
  have hloop : ∀ q : Homotopic.Quotient x₀ x, ∃ g : FundamentalGroup M x₀,
      g.toPath.trans p₀ = q := exists_loop_trans_eq p₀
  refine ⟨O, h.isOpen, hxO, h.isPathConnected, h.homotopic, fun y hy => ?_, ?_⟩
  · exact (h.isPathConnected_inter.joinedIn x ⟨hx, hxO⟩ y ⟨hy.2, hy.1⟩).mono fun z hz =>
      ⟨hz.2, hz.1⟩
  have hcover : ∀ {A' B' : Set M}, A' ∪ B' = A ∪ B → O ⊆ S ∪ A' ∪ B' := fun {A' B'} he z hz => by
    by_cases hzS : z ∈ S
    · exact .inl (.inl hzS)
    · have : z ∈ A' ∪ B' := by rw [he, ← h.diff_eq]; exact ⟨hz, hzS⟩
      exact this.imp_left .inr
  rcases hm x hx O A B h hxO p₀ a b (hAS ha).2 (hBS hb).2 ha hb ηa ηb hηa hηb with he | he
  · refine ⟨A, B, hcover rfl,
      ⟨h.isPathConnected_left, hAS, (h.subset_closure ⟨hx, hxO⟩).1, fun y hy hy' η hη q => ?_⟩,
      ⟨h.isPathConnected_right, hBS, (h.subset_closure ⟨hx, hxO⟩).2, fun y hy hy' η hη q => ?_⟩⟩
    all_goals obtain ⟨g, rfl⟩ := hloop q
    · rw [hconst h.isPathConnected_left hAS ha ηa hηa y hy hy' η hη (hAS ha).2,
        Homotopic.Quotient.trans_assoc, Lc.map_loop, Ls.map_loop, he]
      rfl
    · rw [hconst h.isPathConnected_right hBS hb ηb hηb y hy hy' η hη (hBS hb).2,
        Homotopic.Quotient.trans_assoc, Lc.map_loop, Ls.map_loop, he]
      rfl
  · refine ⟨B, A, hcover (union_comm B A),
      ⟨h.isPathConnected_right, hBS, (h.subset_closure ⟨hx, hxO⟩).2, fun y hy hy' η hη q => ?_⟩,
      ⟨h.isPathConnected_left, hAS, (h.subset_closure ⟨hx, hxO⟩).1, fun y hy hy' η hη q => ?_⟩⟩
    all_goals obtain ⟨g, rfl⟩ := hloop q
    · rw [hconst h.isPathConnected_right hBS hb ηb hηb y hy hy' η hη (hBS hb).2,
        Homotopic.Quotient.trans_assoc, Lc.map_loop, Ls.map_loop, he]
      rfl
    · rw [hconst h.isPathConnected_left hAS ha ηa hηa y hy hy' η hη (hAS ha).2,
        Homotopic.Quotient.trans_assoc, Lc.map_loop, Ls.map_loop, he]
      rfl

/-- On a path connected surface whose loops are all that fix its edges, classes with one edge differ
by a path in it. -/
theorem Labelling.exists_path_of_edge_eq {T : SimpleGraph V}
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T) (hS : IsPathConnected S)
    (hadj : ∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2)
    (hstab : ∀ x (hx : x ∈ S) q (ℓ : Homotopic.Quotient x x),
      Ls.toFun x hx (q.trans ℓ) = Ls.toFun x hx q →
        ∃ η : Path x x, (∀ t, η t ∈ S) ∧ ℓ = .mk η)
    (x : M) (hx : x ∈ S) (q : Homotopic.Quotient x₀ x) (y : M) (hy : y ∈ S)
    (q' : Homotopic.Quotient x₀ y)
    (he : s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
      s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2)) :
    ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η) := by
  obtain ⟨κ, hκ⟩ := hS.joinedIn x hx y hy
  set q'' := q'.trans (.mk κ.symm) with hq''
  have h1 : Ls.toFun x hx q'' = Ls.toFun y hy q' :=
    Ls.map_path y x hy hx q' κ.symm fun t => hκ _
  have h2 : Ls.toFun x hx q'' = Ls.toFun x hx q := by
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1.trans (Prod.ext e1 e2)
    · exfalso
      obtain ⟨g, hg⟩ := exists_loop_trans_eq q q''
      have h3 : g⁻¹ • Ls.toFun x hx q = Ls.toFun y hy q' :=
        ((Ls.map_loop x hx g q).symm.trans (congrArg (Ls.toFun x hx) hg)).trans h1
      exact hinv g⁻¹ (hadj x hx q) ((congrArg Prod.fst h3).trans e1)
        ((congrArg Prod.snd h3).trans e2)
  obtain ⟨η, hη, hℓ⟩ := hstab x hx q (q.symm.trans q'') (by
    rw [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.trans_symm,
      Homotopic.Quotient.refl_trans, h2])
  refine ⟨η.trans κ, fun t => ?_, ?_⟩
  · have ht : (η.trans κ) t ∈ range (η.trans κ) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hη r, hκ r]
  · rw [Homotopic.Quotient.mk_trans, ← hℓ, hq'', Homotopic.Quotient.mk_symm]
    simp only [Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.trans_refl]
    rw [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.trans_symm,
      Homotopic.Quotient.refl_trans]

/-- A class between points of a set comes from it when it is that of a path inside it. -/
theorem exists_map_subtype_eq_iff {P : Set M} {x y : P} (γ : Homotopic.Quotient (x : M) y) :
    (∃ δ : Homotopic.Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
      ∃ η : Path (x : M) y, (∀ t, η t ∈ P) ∧ γ = .mk η := by
  constructor
  · rintro ⟨δ, rfl⟩
    induction δ using Homotopic.Quotient.ind with | mk ζ => ?_
    exact ⟨ζ.map continuous_subtype_val, fun t => (ζ t).2, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact ⟨.mk ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩,
      congrArg Homotopic.Quotient.mk (Path.ext rfl)⟩

/-- A class between points off the surface comes from the complement exactly when it keeps the
vertex label. -/
theorem Labelling.exists_compl_class_iff [LocallyPathConnectedSpace M] {W : Type*}
    [TopologicalSpace W] {p : W → M} (hp : IsUniversalCover p) {T : SimpleGraph V}
    (hT : T.IsTree) (hS : IsClosed S)
    (hadj : ∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2)
    (hsides : Lc.HasSides Ls)
    (hfibre : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η))
    (x y : ↥Sᶜ) (q : Homotopic.Quotient x₀ (x : M)) (γ : Homotopic.Quotient (x : M) y) :
    (∃ δ : Homotopic.Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
      Lc.toFun y y.2 (q.trans γ) = Lc.toFun x x.2 q := by
  rw [exists_map_subtype_eq_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨η, hη, rfl⟩
    exact Lc.map_path x y x.2 y.2 q η hη
  · obtain ⟨η, hη, he⟩ := Labelling.exists_path_of_eq hp hT hS hadj hsides hfibre x.2 q y.2
      (q.trans γ) h.symm
    refine ⟨η, hη, ?_⟩
    have := congrArg (fun r => q.symm.trans r) he
    simpa [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans] using this

/-- A class between points of the surface comes from it exactly when it keeps the edge. -/
theorem Labelling.exists_surface_class_iff
    (hfibre : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η))
    (x y : S) (q : Homotopic.Quotient x₀ (x : M)) (γ : Homotopic.Quotient (x : M) y) :
    (∃ δ : Homotopic.Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
      Ls.toFun y y.2 (q.trans γ) = Ls.toFun x x.2 q := by
  rw [exists_map_subtype_eq_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨η, hη, rfl⟩
    exact Ls.map_path x y x.2 y.2 q η hη
  · obtain ⟨η, hη, he⟩ := hfibre x x.2 q y y.2 (q.trans γ) (by rw [h])
    refine ⟨η, hη, ?_⟩
    have := congrArg (fun r => q.symm.trans r) he
    simpa [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans] using this

end Canon
