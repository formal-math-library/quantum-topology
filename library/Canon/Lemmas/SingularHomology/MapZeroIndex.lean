/-
The index of the zeros of a map to three-space on an open set of an oriented three-manifold.
-/
import Canon.Lemmas.SingularHomology.ZeroSetIndex
import Canon.Lemmas.Topology.LocalDegree

/-!
# The index of the zeros of a map

Let `g` be continuous on an open set `W` of an oriented three-manifold, with values in `ℝ³`, and
let its zeros in `W` form a compact set of interior points.  The *index* of `g` on `W` is the
index of this zero set.  It is unchanged by homotopies with compact zero set and by changes of
coordinates of positive determinant, changes sign with `g`, and adds over disjoint pieces.

## Main definitions

* `AlgebraicTopology.zeroIndexOn`: the index of `g` on `W`.

## Main results

* `AlgebraicTopology.zeroIndexOn_eq_of_homotopy`: homotopy invariance.
* `AlgebraicTopology.zeroIndexOn_eq_of_linear`: linear changes of coordinates.
* `AlgebraicTopology.zeroIndexOn_eq_sum`: additivity.
-/

open Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

/-- The map `g` is continuous on the open set `W` and its zeros there form a compact set of
interior points. -/
def HasCompactZeros (I : ModelWithCorners ℝ E H) (W : Set M) (g : M → Fin 3 → ℝ) : Prop :=
  IsOpen W ∧ ContinuousOn g W ∧ IsCompact (W ∩ g ⁻¹' {0}) ∧
    ∀ x ∈ W ∩ g ⁻¹' {0}, I.IsInteriorPoint x

/-- The zeros of a restricted map. -/
theorem zeroSet_restrict {X : Type} [TopologicalSpace X] {W : Set X} (g : X → Fin 3 → ℝ) :
    Subtype.val '' (W.domRestrict g ⁻¹' {0}) = W ∩ g ⁻¹' {0} := by
  ext x
  simp [Set.domRestrict, and_comm]

/-- The chart of a map with compact zeros. -/
def zeroChart {W : Set M} {g : M → Fin 3 → ℝ} (h : HasCompactZeros I W g) :
    ZeroSetChart M (Fin 3 → ℝ) :=
  ⟨W, h.1, ⟨W.domRestrict g, h.2.1.domRestrict⟩,
    (zeroSet_restrict g).symm ▸ h.2.2.1.isClosed⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The zero set of the chart is the set of zeros in the open set. -/
theorem zeroSet_zeroChart {W : Set M} {g : M → Fin 3 → ℝ} (h : HasCompactZeros I W g) :
    (zeroChart h).zeroSet = W ∩ g ⁻¹' {0} :=
  zeroSet_restrict g

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The zero set of the chart is a compact set of interior points. -/
theorem hasCompactZeroSet_zeroChart {W : Set M} {g : M → Fin 3 → ℝ}
    (h : HasCompactZeros I W g) : ZeroSetChart.HasCompactZeroSet I (zeroChart h) := by
  rw [ZeroSetChart.HasCompactZeroSet, zeroSet_zeroChart]
  exact h.2.2

variable (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)

open Classical in
/-- The index of the zeros of `g` in the open set `W`; zero if they are not a compact set of
interior points. -/
def zeroIndexOn (W : Set M) (g : M → Fin 3 → ℝ) : ℤ :=
  if h : HasCompactZeros I W g then (zeroChart h).orientedIndex hE o else 0

variable {W W' : Set M} {g g' : M → Fin 3 → ℝ}

/-- The index is that of the chart of the map. -/
theorem zeroIndexOn_eq (h : HasCompactZeros I W g) :
    zeroIndexOn hE o W g = (zeroChart h).orientedIndex hE o :=
  dif_pos h

/-- A map without zeros has index zero. -/
theorem zeroIndexOn_eq_zero (h : W ∩ g ⁻¹' {0} = ∅) : zeroIndexOn hE o W g = 0 := by
  rw [zeroIndexOn]
  split_ifs with h'
  · exact ZeroSetChart.orientedIndex_eq_zero hE o ((zeroSet_zeroChart h').trans h)
  · rfl

/-- **Excision.**  A map equal to `g` on a smaller open set which contains the zeros of `g` has
the same index there. -/
theorem zeroIndexOn_eq_of_subset (h : HasCompactZeros I W g) (hW' : IsOpen W') (hsub : W' ⊆ W)
    (hg : EqOn g' g W') (hZ : W ∩ g ⁻¹' {0} ⊆ W') :
    HasCompactZeros I W' g' ∧ zeroIndexOn hE o W' g' = zeroIndexOn hE o W g := by
  have hz : W' ∩ g' ⁻¹' {0} = W ∩ g ⁻¹' {0} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun hx => ⟨hsub hx.1, hg hx.1 ▸ hx.2⟩,
      fun hx => ⟨hZ hx, (hg (hZ hx)).trans hx.2⟩⟩
  have h' : HasCompactZeros I W' g' :=
    ⟨hW', (h.2.1.mono hsub).congr hg, hz ▸ h.2.2.1, hz ▸ h.2.2.2⟩
  refine ⟨h', ?_⟩
  rw [zeroIndexOn_eq hE o h, zeroIndexOn_eq hE o h']
  exact ZeroSetChart.orientedIndex_eq_of_subset hE o (hasCompactZeroSet_zeroChart h) _ hsub
    (fun y => hg y.2) (by rw [zeroSet_zeroChart]; exact hZ)

/-- Maps equal on `W` have the same index. -/
theorem zeroIndexOn_congr (hg : EqOn g' g W) :
    zeroIndexOn hE o W g' = zeroIndexOn hE o W g := by
  by_cases h : HasCompactZeros I W g
  · exact (zeroIndexOn_eq_of_subset hE o h h.1 subset_rfl hg inter_subset_left).2
  · have hz : W ∩ g' ⁻¹' {0} = W ∩ g ⁻¹' {0} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right fun hx => by rw [hg hx]
    rw [zeroIndexOn, zeroIndexOn, dif_neg h, dif_neg]
    exact fun h' => h ⟨h'.1, h'.2.1.congr hg.symm, hz ▸ h'.2.2⟩

/-- **Homotopy invariance.**  The ends of a family on an open set of `ℝ × M`, with compact set of
zeros at the times in `[0, 1]` over interior points, have the same index. -/
theorem zeroIndexOn_eq_of_homotopy {Ω : Set (ℝ × M)} (hΩ : IsOpen Ω)
    {G : ℝ × M → Fin 3 → ℝ} (hG : ContinuousOn G Ω)
    (hc : IsCompact ((Ω ∩ G ⁻¹' {0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hi : ∀ p ∈ Ω ∩ G ⁻¹' {0}, p.1 ∈ Icc (0 : ℝ) 1 → I.IsInteriorPoint p.2) :
    zeroIndexOn hE o {x | ((0 : ℝ), x) ∈ Ω} (fun x => G (0, x)) =
      zeroIndexOn hE o {x | ((1 : ℝ), x) ∈ Ω} fun x => G (1, x) := by
  set Z : Set (ℝ × M) := (Ω ∩ G ⁻¹' {0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ with hZdef
  let r : C(ℝ × M, ℝ × M) := ⟨fun p => (max 0 (min 1 p.1), p.2), by fun_prop⟩
  have hr : ∀ (t : ℝ) (x : M), t ∈ Icc (0 : ℝ) 1 → r (t, x) = (t, x) := fun t x ht =>
    Prod.ext (by show max 0 (min 1 t) = t; rw [min_eq_right ht.2, max_eq_right ht.1]) rfl
  have hrI : ∀ p, (r p).1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hΩ' : IsOpen (r ⁻¹' Ω) := hΩ.preimage r.continuous
  have hG' : ContinuousOn (G ∘ r) (r ⁻¹' Ω) := hG.comp r.continuous.continuousOn fun _ h => h
  have hzero : r ⁻¹' Ω ∩ (G ∘ r) ⁻¹' {0} = r ⁻¹' Z := by
    ext p
    simp [hZdef, hrI p]
  let C : ZeroSetChart (ℝ × M) (Fin 3 → ℝ) :=
    ⟨r ⁻¹' Ω, hΩ', ⟨(r ⁻¹' Ω).domRestrict (G ∘ r), hG'.domRestrict⟩,
      (zeroSet_restrict (G ∘ r)).symm ▸ hzero.symm ▸ hc.isClosed.preimage r.continuous⟩
  have hCz : ∀ p, p ∈ C.zeroSet ↔ r p ∈ Z := fun p => by
    rw [← mem_preimage (f := r), ← hzero]
    exact Iff.of_eq (congrArg (p ∈ ·) (zeroSet_restrict (G ∘ r)))
  set K : Set M := Prod.snd '' Z with hKdef
  have hK : IsCompact K := hc.image continuous_snd
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1,
      HasCompactZeros I {x | (t, x) ∈ Ω} fun x => G (t, x) := by
    intro t ht
    have e : {x | (t, x) ∈ Ω} ∩ (fun x => G (t, x)) ⁻¹' {0} = (fun x => (t, x)) ⁻¹' Z := by
      ext x
      simp [hZdef, ht.1, ht.2]
    refine ⟨hΩ.preimage (by fun_prop), hG.comp (by fun_prop) fun _ h => h, ?_, ?_⟩
    · rw [e]
      refine hK.of_isClosed_subset (hc.isClosed.preimage (by fun_prop)) fun x hx => ?_
      exact ⟨(t, x), hx, rfl⟩
    · intro x hx
      exact hi (t, x) hx ht
  rw [zeroIndexOn_eq hE o (hslice 0 (by simp)), zeroIndexOn_eq hE o (hslice 1 (by simp))]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ C.zeroSet → (t, x) ∈ Z := fun t ht x hx => by
    have := (hCz _).1 hx
    rwa [hr t x ht] at this
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hnhd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ Ω → (t, x) ∈ C.nhd := fun t ht x hx => by
    show r (t, x) ∈ Ω
    rwa [hr t x ht]
  have hval : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (hx : (t, x) ∈ Ω),
      C.toMap ⟨(t, x), hnhd t ht x hx⟩ = G (t, x) := fun t ht x hx => by
    show G (r (t, x)) = _
    rw [hr t x ht]
  refine ZeroSetChart.orientedIndex_eq_of_family hE o _ _ C hK ?_ ?_ (hnhd 0 h0) (hnhd 1 h1)
    (fun y => (hval 0 h0 y y.2).symm) (fun y => (hval 1 h1 y y.2).symm) ?_ ?_
  · rintro x ⟨p, hp, rfl⟩
    exact hi p hp.1 hp.2.1
  · exact fun t ht x hx => ⟨(t, x), hmem t ht x hx, rfl⟩
  · exact fun x hx => (hmem 0 h0 x hx).1.1
  · exact fun x hx => (hmem 1 h1 x hx).1.1

/-- Reversing a map reverses its index. -/
theorem zeroIndexOn_neg (h : HasCompactZeros I W g) :
    zeroIndexOn hE o W (fun x => -g x) = -zeroIndexOn hE o W g := by
  have hz : W ∩ (fun x => -g x) ⁻¹' {0} = W ∩ g ⁻¹' {0} := by
    ext x
    simp
  have h' : HasCompactZeros I W fun x => -g x :=
    ⟨h.1, h.2.1.neg, hz ▸ h.2.2.1, hz ▸ h.2.2.2⟩
  obtain ⟨z, hb, hl⟩ := Manifold.exists_forall_isLocalCycleAt o hE h.2.2.1 h.2.2.2
  rw [zeroIndexOn_eq hE o h, zeroIndexOn_eq hE o h',
    (zeroChart h').orientedIndex_eq_chainIndex hE o (hasCompactZeroSet_zeroChart h') (z := z)
      (by rw [zeroSet_zeroChart, hz]; exact hb) (by rw [zeroSet_zeroChart, hz]; exact hl),
    (zeroChart h).orientedIndex_eq_chainIndex hE o (hasCompactZeroSet_zeroChart h) (z := z)
      (by rw [zeroSet_zeroChart]; exact hb) (by rw [zeroSet_zeroChart]; exact hl)]
  exact (zeroChart h).chainIndex_neg (zeroChart h') rfl (fun _ => rfl) z

/-- **Change of coordinates.**  If near the zeros a linear change of coordinates stays in a
segment from a fixed one of positive determinant on which the determinant does not vanish, the
index is unchanged. -/
theorem zeroIndexOn_eq_of_linear (h : HasCompactZeros I W g)
    (A : M → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hA : ContinuousOn A W) (hA' : ∀ x ∈ W, (A x).det ≠ 0)
    (A₀ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hA₀ : 0 < A₀.det)
    (hseg : ∀ x ∈ W, g x = 0 → ∀ s ∈ Icc (0 : ℝ) 1, ((1 - s) • A x + s • A₀).det ≠ 0)
    (hg : ∀ x ∈ W, g' x = A x (g x)) : zeroIndexOn hE o W g' = zeroIndexOn hE o W g := by
  -- the linear homotopy to the fixed change
  have hdet : Continuous fun B : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ => B.det :=
    ContinuousLinearMap.continuous_det
  let B : ℝ × M → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := fun p => (1 - p.1) • A p.2 + p.1 • A₀
  have hB : ContinuousOn B (univ ×ˢ W) :=
    ((continuousOn_const.sub continuousOn_fst).smul
      (hA.comp continuousOn_snd fun p hp => hp.2)).add (continuousOn_fst.smul continuousOn_const)
  have hWu : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod h.1
  let Ω₁ : Set (ℝ × M) := univ ×ˢ W ∩ (fun p => (B p).det) ⁻¹' {0}ᶜ
  have hΩ₁ : IsOpen Ω₁ :=
    (hdet.comp_continuousOn hB).isOpen_inter_preimage hWu isOpen_compl_singleton
  let G₁ : ℝ × M → Fin 3 → ℝ := fun p => B p (g p.2)
  have hG₁ : ContinuousOn G₁ Ω₁ :=
    ((hB.mono inter_subset_left).clm_apply
      (h.2.1.comp continuousOn_snd fun p hp => hp.1.2))
  have hker : ∀ {T : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} {v : Fin 3 → ℝ}, T.det ≠ 0 → T v = 0 → v = 0 :=
    fun {T v} hT hv => by
      rw [← T.toContinuousLinearEquivOfDetNeZero hT |>.map_eq_zero_iff]
      exact hv
  have hZ₁ : (Ω₁ ∩ G₁ ⁻¹' {0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ =
      Icc (0 : ℝ) 1 ×ˢ (W ∩ g ⁻¹' {0}) := by
    ext ⟨s, x⟩
    constructor
    · rintro ⟨⟨⟨⟨-, hx⟩, hd⟩, h0⟩, hs, -⟩
      exact ⟨hs, hx, hker hd h0⟩
    · rintro ⟨hs, hx, h0⟩
      refine ⟨⟨⟨⟨mem_univ _, hx⟩, hseg x hx h0 s hs⟩, ?_⟩, hs, mem_univ _⟩
      show B (s, x) (g x) = 0
      rw [show g x = 0 from h0, map_zero]
  have h1 := zeroIndexOn_eq_of_homotopy hE o hΩ₁ hG₁
    (hZ₁ ▸ isCompact_Icc.prod h.2.2.1) fun p hp hs =>
      h.2.2.2 p.2 (show p ∈ Icc (0 : ℝ) 1 ×ˢ (W ∩ g ⁻¹' {0}) from
        hZ₁ ▸ ⟨hp, hs, mem_univ _⟩).2
  have h0Ω : {x | ((0 : ℝ), x) ∈ Ω₁} = W := Set.ext fun x =>
    ⟨fun hx => hx.1.2, fun hx => ⟨⟨mem_univ _, hx⟩, by simpa [B] using hA' x hx⟩⟩
  have h1Ω : {x | ((1 : ℝ), x) ∈ Ω₁} = W := Set.ext fun x =>
    ⟨fun hx => hx.1.2, fun hx => ⟨⟨mem_univ _, hx⟩, by simpa [B] using hA₀.ne'⟩⟩
  rw [h0Ω, h1Ω] at h1
  have hstart : zeroIndexOn hE o W g' = zeroIndexOn hE o W fun x => G₁ (0, x) := by
    exact zeroIndexOn_congr hE o fun x hx => by simpa [G₁, B] using hg x hx
  -- the path from the fixed change to the identity
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := A₀.exists_path_of_det_pos hA₀
  let G₂ : ℝ × M → Fin 3 → ℝ := fun p => γ p.1 (g p.2)
  have hG₂ : ContinuousOn G₂ ((univ : Set ℝ) ×ˢ W) :=
    (hγ.comp_continuousOn continuousOn_fst).clm_apply
      (h.2.1.comp continuousOn_snd fun p hp => hp.2)
  have hZ₂ : ((univ : Set ℝ) ×ˢ W ∩ G₂ ⁻¹' {0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ =
      Icc (0 : ℝ) 1 ×ˢ (W ∩ g ⁻¹' {0}) := by
    ext ⟨s, x⟩
    constructor
    · rintro ⟨⟨⟨-, hx⟩, h0⟩, hs, -⟩
      exact ⟨hs, hx, hker (hγd s) h0⟩
    · rintro ⟨hs, hx, h0⟩
      refine ⟨⟨⟨mem_univ _, hx⟩, ?_⟩, hs, mem_univ _⟩
      show γ s (g x) = 0
      rw [show g x = 0 from h0, map_zero]
  have h2 := zeroIndexOn_eq_of_homotopy hE o hWu hG₂
    (hZ₂ ▸ isCompact_Icc.prod h.2.2.1) fun p hp hs =>
      h.2.2.2 p.2 (show p ∈ Icc (0 : ℝ) 1 ×ˢ (W ∩ g ⁻¹' {0}) from
        hZ₂ ▸ ⟨hp, hs, mem_univ _⟩).2
  have hu : ∀ t : ℝ, {x | (t, x) ∈ (univ : Set ℝ) ×ˢ W} = W := fun t => by ext x; simp
  rw [hu, hu] at h2
  rw [hstart, h1, show (fun x => G₁ (1, x)) = fun x => G₂ (0, x) from
    funext fun x => by simp [G₁, G₂, B, hγ0], h2,
    show (fun x => G₂ (1, x)) = g from funext fun x => by simp [G₂, hγ1]]

/-- **Additivity.**  If finitely many disjoint open subsets of `W` contain the zeros, the index
is the sum of the indices on them. -/
theorem zeroIndexOn_eq_sum {ι : Type*} (s : Finset ι) (U : ι → Set M)
    (h : HasCompactZeros I W g) (hU : ∀ i ∈ s, IsOpen (U i) ∧ U i ⊆ W)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (U i) (U j))
    (hZ : W ∩ g ⁻¹' {0} ⊆ ⋃ i ∈ s, U i) :
    zeroIndexOn hE o W g = ∑ i ∈ s, zeroIndexOn hE o (U i) g := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.sum_empty]
    exact zeroIndexOn_eq_zero hE o (subset_empty_iff.1 (by simpa using hZ))
  | insert j s hj ih =>
    rw [Finset.coe_insert] at hd
    set V : Set M := ⋃ i ∈ s, U i
    have hV : IsOpen V := isOpen_biUnion fun i hi => (hU i (Finset.mem_insert_of_mem hi)).1
    have hVW : V ⊆ W := iUnion₂_subset fun i hi => (hU i (Finset.mem_insert_of_mem hi)).2
    have hj' := hU j (Finset.mem_insert_self j s)
    have hjV : Disjoint (U j) V := disjoint_iUnion₂_right.2 fun i hi =>
      hd (mem_insert j _) (mem_insert_of_mem j hi) (fun e => hj (e ▸ hi))
    rw [Finset.set_biUnion_insert] at hZ
    -- the zeros in either piece are compact
    have hpiece : ∀ A B : Set M, IsOpen A → IsOpen B → A ⊆ W → Disjoint A B →
        W ∩ g ⁻¹' {0} ⊆ A ∪ B → HasCompactZeros I A g := by
      intro A B hA hB hAW hAB hcov
      have e : A ∩ g ⁻¹' {0} = (W ∩ g ⁻¹' {0}) \ B := by
        ext x
        exact ⟨fun hx => ⟨⟨hAW hx.1, hx.2⟩, disjoint_left.1 hAB hx.1⟩,
          fun hx => ⟨(hcov hx.1).resolve_right hx.2, hx.1.2⟩⟩
      refine ⟨hA, h.2.1.mono hAW, e ▸ h.2.2.1.diff hB, ?_⟩
      rw [e]
      exact fun x hx => h.2.2.2 x hx.1
    have hU' := hpiece (U j) V hj'.1 hV hj'.2 hjV hZ
    have hV' := hpiece V (U j) hV hj'.1 hVW hjV.symm (union_comm (U j) V ▸ hZ)
    rw [Finset.sum_insert hj, ← ih hV'
      (fun i hi => ⟨(hU i (Finset.mem_insert_of_mem hi)).1, subset_biUnion_of_mem (u := U) hi⟩)
      (hd.mono (subset_insert j _)) inter_subset_left,
      zeroIndexOn_eq hE o h, zeroIndexOn_eq hE o hU', zeroIndexOn_eq hE o hV']
    exact (zeroChart h).orientedIndex_eq_add hE o (hasCompactZeroSet_zeroChart h) hj'.1 hV hjV
      hj'.2 hVW (by rw [zeroSet_zeroChart]; exact hZ) _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)

end AlgebraicTopology
