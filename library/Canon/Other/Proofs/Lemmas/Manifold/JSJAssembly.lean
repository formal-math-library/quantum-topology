import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# A decomposition with one central piece

Tori that cut a space into one central piece, Seifert fibred, and one outer piece across each
torus form a minimal geometric decomposition as soon as no union of the centre with some of the
outer pieces is Seifert fibred or hyperbolic. The total volume is then that of the outer pieces.

## Main results

* `Canon.isMinimalGeometricDecomposition_of_central_piece`
* `Canon.hasJSJVolume_of_central_piece`
-/

noncomputable section

open Set

namespace Canon

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- A connected open set whose relative complement is open is a component. -/
theorem connectedComponentIn_eq_of_isOpen {U V F : Set M} (hU : IsConnected U) (hUo : IsOpen U)
    (hVo : IsOpen V) (hUV : Disjoint U V) (hF : U ∪ V = F) {x : M} (hx : x ∈ U) :
    connectedComponentIn F x = U := by
  have hxF : x ∈ F := hF ▸ Or.inl hx
  refine Subset.antisymm ?_
    (hU.isPreconnected.subset_connectedComponentIn hx (hF ▸ subset_union_left))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hVo hUV
    (hF.symm ▸ connectedComponentIn_subset F x) ⟨x, mem_connectedComponentIn hxF, hx⟩

/-- Tori cutting off finitely many hyperbolic pieces from a central Seifert fibred piece, none of
which may be omitted, form a minimal geometric decomposition with these pieces. -/
theorem isMinimalGeometricDecomposition_of_central_piece [Finite ι] (T P : ι → Set M) (C : Set M)
    (hT : ∀ i, IsIncompressibleTorus (T i))
    (hTd : Pairwise fun i j => Disjoint (T i) (T j))
    (hPo : ∀ i, IsOpen (P i)) (hPc : ∀ i, IsConnected (P i))
    (hPd : Pairwise fun i j => Disjoint (P i) (P j))
    (hCo : IsOpen C) (hCc : IsConnected C) (hCP : ∀ i, Disjoint C (P i))
    (hcover : C ∪ ⋃ i, P i = (⋃ i, T i)ᶜ)
    (hTC : ∀ i, T i ⊆ closure C ∩ closure (P i)) (hTo : ∀ i, IsOpen (C ∪ T i ∪ P i))
    (hC : IsSeifertFibred C) (hPh : ∀ i, IsHyperbolicThreeManifold (manifoldInterior 3 (P i)))
    (hmin : ∀ J : Set ι, J.Nonempty →
      ¬IsSeifertFibred ↥(C ∪ ⋃ i ∈ J, (T i ∪ P i)) ∧
        ¬IsHyperbolicThreeManifold (manifoldInterior 3 ↥(C ∪ ⋃ i ∈ J, (T i ∪ P i)))) :
    IsMinimalGeometricDecomposition (range T) ∧
      decompositionPieces (range T) = insert C (range P) := by
  classical
  have hne : ∀ i, (T i).Nonempty := fun i => by
    obtain ⟨φ⟩ := (hT i).nonempty_homeomorph
    exact ⟨_, (φ.symm (1, 1)).2⟩
  have hTP : ∀ i j, Disjoint (T i) (P j) := fun i j => disjoint_left.2 fun x hx hxP => by
    have h : x ∈ (⋃ k, T k)ᶜ := hcover ▸ Or.inr (mem_iUnion.2 ⟨j, hxP⟩)
    exact h (mem_iUnion.2 ⟨i, hx⟩)
  have hTinj : Function.Injective T := fun i j h => by
    by_contra hij
    exact (hne i).ne_empty ((hTd hij).eq_bot_of_le h.le)
  -- the pieces left when the tori indexed by `J` are omitted
  let Q : Set ι → Set M := fun J => C ∪ ⋃ i ∈ J, (T i ∪ P i)
  have hQo : ∀ J, IsOpen (Q J) := fun J => by
    have : Q J = C ∪ ⋃ i ∈ J, (C ∪ T i ∪ P i) := by
      ext x; simp [Q]; grind
    rw [this]
    exact hCo.union (isOpen_biUnion fun i _ => hTo i)
  have hQc : ∀ J, IsConnected (Q J) := fun J => by
    have h1 : ∀ i, IsPreconnected (C ∪ (T i ∪ P i)) := fun i => by
      obtain ⟨x, hx⟩ := hne i
      have ha : IsPreconnected (C ∪ T i) := hCc.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure fun y hy => (hTC i hy).1)
      have hb : IsPreconnected (P i ∪ T i) := (hPc i).isPreconnected.subset_closure
        subset_union_left (union_subset subset_closure fun y hy => (hTC i hy).2)
      rw [show C ∪ (T i ∪ P i) = (C ∪ T i) ∪ (P i ∪ T i) by ext; simp; tauto]
      exact ha.union x (Or.inr hx) (Or.inr hx) hb
    obtain ⟨c, hc⟩ := hCc.nonempty
    refine ⟨⟨c, Or.inl hc⟩, ?_⟩
    have : Q J = ⋃₀ (insert C ((fun i => C ∪ (T i ∪ P i)) '' J)) := by
      ext x; simp [Q]; grind
    rw [this]
    refine isPreconnected_sUnion c _ ?_ ?_
    · rintro s (rfl | ⟨i, -, rfl⟩)
      exacts [hc, Or.inl hc]
    · rintro s (rfl | ⟨i, -, rfl⟩)
      exacts [hCc.isPreconnected, h1 i]
  have hQdisj : ∀ J i, i ∉ J → Disjoint (Q J) (P i) := fun J i hi => by
    refine (hCP i).union_left (disjoint_iUnion₂_left.2 fun j hj => (hTP j i).union_left (hPd ?_))
    rintro rfl
    exact hi hj
  have hcompl : ∀ J, Q J ∪ ⋃ i ∈ Jᶜ, P i = (⋃ i ∈ Jᶜ, T i)ᶜ := fun J => by
    ext x
    by_cases hx : x ∈ ⋃ i, T i
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have hC' : x ∉ C := fun h => (hcover ▸ Or.inl h : x ∈ (⋃ i, T i)ᶜ) hx
      have hP' : ∀ j, x ∉ P j := fun j => disjoint_left.1 (hTP k j) hk
      have hu : ∀ j, x ∈ T j → j = k := fun j hj => by
        by_contra h
        exact disjoint_left.1 (hTd h) hj hk
      simp [Q, hC', hP']
      exact ⟨fun ⟨j, hjJ, hj⟩ i hi hxi => hi ((hu i hxi).trans (hu j hj).symm ▸ hjJ),
        fun h => ⟨k, not_not.1 fun hk' => h k hk' hk, hk⟩⟩
    · have hmem : x ∈ C ∪ ⋃ i, P i := hcover.symm ▸ hx
      simp only [mem_union, mem_iUnion] at hmem hx
      simp [Q, not_exists.1 hx]
      rcases hmem with h | ⟨j, hj⟩
      · exact Or.inl (Or.inl h)
      · by_cases hjJ : j ∈ J
        exacts [Or.inl (Or.inr ⟨j, hjJ, hj⟩), Or.inr ⟨j, hjJ, hj⟩]
  have hQcomp : ∀ J, ∀ x ∈ Q J, connectedComponentIn (⋃₀ (T '' Jᶜ))ᶜ x = Q J := fun J x hx => by
    rw [sUnion_image]
    exact connectedComponentIn_eq_of_isOpen (hQc J) (hQo J) (isOpen_biUnion fun i _ => hPo i)
      (disjoint_iUnion₂_right.2 fun i hi => hQdisj J i hi) (hcompl J) hx
  have hQ0 : Q ∅ = C := by simp [Q]
  have hPcomp : ∀ i, ∀ x ∈ P i, connectedComponentIn (⋃₀ range T)ᶜ x = P i := fun i x hx => by
    refine connectedComponentIn_eq_of_isOpen (hPc i) (hPo i)
      (hCo.union (isOpen_biUnion (s := {i}ᶜ) fun j _ => hPo j))
      ((hCP i).symm.union_right (disjoint_iUnion₂_right.2 fun j hj => hPd (Ne.symm hj))) ?_ hx
    rw [sUnion_range, ← hcover]
    ext y
    simp only [mem_union, mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
    grind
  have hpieces : decompositionPieces (range T) = insert C (range P) := by
    have hrange : range T = T '' (∅ : Set ι)ᶜ := by simp
    ext S
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : x ∈ C ∪ ⋃ i, P i := hcover.symm ▸ (sUnion_range T ▸ hx)
      rcases hmem with h | h
      · exact Or.inl (by rw [hrange, hQcomp ∅ x (hQ0.symm ▸ h), hQ0])
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact Or.inr ⟨i, (hPcomp i x hi).symm⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · obtain ⟨x, hx⟩ := hCc.nonempty
        refine ⟨x, ?_, by rw [hrange, hQcomp ∅ x (hQ0.symm ▸ hx), hQ0]⟩
        rw [sUnion_range, ← hcover]
        exact Or.inl hx
      · obtain ⟨x, hx⟩ := (hPc i).nonempty
        refine ⟨x, ?_, hPcomp i x hx⟩
        rw [sUnion_range, ← hcover]
        exact Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  have hgeo : IsGeometricDecomposition (range T) := by
    refine ⟨finite_range T, ?_, forall_mem_range.2 hT, fun S hS => ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hTd fun h => hij (congrArg T h)
    · rw [hpieces] at hS
      rcases hS with rfl | ⟨i, rfl⟩
      exacts [Or.inl hC, Or.inr (hPh i)]
  have hminimal : IsMinimalGeometricDecomposition (range T) := by
    refine ⟨hgeo, fun T' hT' hle => ?_⟩
    rintro _ ⟨i, rfl⟩
    by_contra hi
    let J : Set ι := {j | T j ∉ T'}
    have hT'eq : T' = T '' Jᶜ := by
      ext S
      constructor
      · intro hS
        obtain ⟨j, rfl⟩ := hle hS
        exact ⟨j, fun h => h hS, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact not_not.1 hj
    obtain ⟨c, hc⟩ := hCc.nonempty
    have hmem : Q J ∈ decompositionPieces T' := by
      refine ⟨c, ?_, by rw [hT'eq]; exact hQcomp J c (Or.inl hc)⟩
      rw [hT'eq, sUnion_image, ← hcompl J]
      exact Or.inl (Or.inl hc)
    obtain ⟨hs, hh⟩ := hmin J ⟨i, hi⟩
    exact (hT'.isSeifertFibred_or_isHyperbolic _ hmem).elim hs hh
  exact ⟨hminimal, hpieces⟩

/-- Tori cutting off finitely many hyperbolic pieces from a central Seifert fibred piece, none of
which may be omitted, give the sum of the volumes of the hyperbolic pieces. -/
theorem hasJSJVolume_of_central_piece [Fintype ι] (T P : ι → Set M) (C : Set M)
    (hT : ∀ i, IsIncompressibleTorus (T i))
    (hTd : Pairwise fun i j => Disjoint (T i) (T j))
    (hPo : ∀ i, IsOpen (P i)) (hPc : ∀ i, IsConnected (P i))
    (hPd : Pairwise fun i j => Disjoint (P i) (P j))
    (hCo : IsOpen C) (hCc : IsConnected C) (hCP : ∀ i, Disjoint C (P i))
    (hcover : C ∪ ⋃ i, P i = (⋃ i, T i)ᶜ)
    (hTC : ∀ i, T i ⊆ closure C ∩ closure (P i)) (hTo : ∀ i, IsOpen (C ∪ T i ∪ P i))
    (hC : IsSeifertFibred C) (hPh : ∀ i, IsHyperbolicThreeManifold (manifoldInterior 3 (P i)))
    (hPs : ∀ i, ¬IsSeifertFibred (P i)) {v : ι → ℝ}
    (hv : ∀ i, HasHyperbolicVolume (manifoldInterior 3 (P i)) (v i))
    (hmin : ∀ J : Set ι, J.Nonempty →
      ¬IsSeifertFibred ↥(C ∪ ⋃ i ∈ J, (T i ∪ P i)) ∧
        ¬IsHyperbolicThreeManifold (manifoldInterior 3 ↥(C ∪ ⋃ i ∈ J, (T i ∪ P i)))) :
    HasJSJVolume M (∑ i, v i) := by
  classical
  obtain ⟨hminimal, hpieces⟩ := isMinimalGeometricDecomposition_of_central_piece T P C hT hTd hPo
    hPc hPd hCo hCc hCP hcover hTC hTo hC hPh hmin
  have hPinj : Function.Injective P := fun i j h => by
    by_contra hij
    exact (hPc i).nonempty.ne_empty ((hPd hij).eq_bot_of_le h.le)
  have hCne : ∀ i, C ≠ P i := fun i h =>
    hCc.nonempty.ne_empty ((hCP i).eq_bot_of_le h.le)
  refine ⟨range T, hminimal, insert C (Finset.univ.image P),
    fun S => ∑ i, if P i = S then v i else 0, by simp [hpieces], fun S hS hs => ?_,
    fun S hS hs => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro rfl
    exact hPs i hs
  · obtain rfl | ⟨i, -, rfl⟩ : S = C ∨ ∃ i ∈ Finset.univ, P i = S := by simpa using hS
    · exact absurd hC hs
    · simp only [hPinj.eq_iff]
      simpa using hv i
  · rw [Finset.sum_insert (by simpa using fun i => (hCne i).symm),
      Finset.sum_image fun i _ j _ h => hPinj h,
      Finset.sum_eq_zero (s := Finset.univ) fun i _ => if_neg (hCne i).symm, zero_add]
    simp [hPinj.eq_iff]

end Canon

end
