/-
Isomorphisms between converging smooth curves converge, marks included.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem
import Canon.Lemmas.StableMappingClass.Recon.Framed.NearlyConformal

/-!
# Limits of isomorphisms of smooth curves

Isomorphisms between smooth curves approximated by nearly conformal maps tend, along a
subsequence, to an isomorphism at every point.  At the marks this follows from the convergence
elsewhere, for the isomorphisms and their inverses: a small connected neighbourhood of a mark is
sent to a connected set which misses a compact set away from the marks.  So isomorphisms between
converging fibres of ball families tend to an isomorphism in the total spaces.

## Main results

* `StableMappingClass.Recon.exists_subseq_tendsto_homeomorph`.
* `StableMappingClass.Recon.BallFamilyData.exists_subseq_tendsToMap`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' : ℕ}

/-- **Isomorphisms between curves approximated by two smooth curves** tend, along a subsequence,
to an isomorphism of these at every point. -/
theorem exists_subseq_tendsto_homeomorph {C C' : StableNodalCurve g n} (hC : C.nodes = 0)
    (hC' : C'.nodes = 0) {D D' : ℕ → StableNodalCurve g n} (hD : ∀ m, (D m).nodes = 0)
    (hD' : ∀ m, (D' m).nodes = 0) {h : ∀ m, C.carrier → (D m).carrier}
    {h' : ∀ m, C'.carrier → (D' m).carrier}
    (hh : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, IsMarkedNearlyConformal ε (h m))
    (hh' : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, IsMarkedNearlyConformal ε (h' m))
    (e : ∀ m, RiemannSurface.Biholomorph (D m).carrier (D' m).carrier)
    (he : ∀ m, IsNodalIso (D m) (D' m) (e m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : RiemannSurface.Biholomorph C.carrier C'.carrier,
      IsNodalIso C C' γ ∧ ∀ x, ∀ V ∈ 𝓝 (γ.toEquiv x), ∃ N ∈ 𝓝 x,
        ∀ᶠ m in atTop, MapsTo (fun y => (e (φ m)).toEquiv (h (φ m) y)) N (h' (φ m) '' V) := by
  classical
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  obtain ⟨z', hz'⟩ := exists_isCoordinateSystem (specialPoint_injective C')
  have hw : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∀ᶠ m in atTop, IsNearlyWithinBy z r ε (D m) (h m) :=
    fun r hr ε hε => (hh ε hε).mono fun m hm => hm.isNearlyWithinBy hC (hD m) hz hr.1 hr.2
  have hw' : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∀ᶠ m in atTop, IsNearlyWithinBy z' r ε (D' m) (h' m) :=
    fun r hr ε hε => (hh' ε hε).mono fun m hm => hm.isNearlyWithinBy hC' (hD' m) hz' hr.1 hr.2
  obtain ⟨φ₁, hφ₁, γ, hγ, hl⟩ := exists_subseq_tendsto_nodalIso hz hz' hw hw' e he
  obtain ⟨φ₂, hφ₂, γ', hγ', hl'⟩ := exists_subseq_tendsto_nodalIso hz' hz
    (D := fun m => D' (φ₁ m)) (D' := fun m => D (φ₁ m))
    (fun r hr ε hε => hφ₁.tendsto_atTop.eventually (hw' r hr ε hε))
    (fun r hr ε hε => hφ₁.tendsto_atTop.eventually (hw r hr ε hε))
    (fun m => biholSymm (e (φ₁ m))) fun m => (he (φ₁ m)).symm
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, γ, hγ, fun x V hV => ?_⟩
  by_cases hx : x ∈ C.branchSet ∪ range C.mark
  swap
  · obtain ⟨N, hN, hev⟩ := hl x hx V hV
    exact ⟨N, hN, hφ₂.tendsto_atTop.eventually hev⟩
  rw [branchSet_eq_empty hC, empty_union] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [← hγ.2 i] at hV
  have := C'.compactSpace
  have := C.compactSpace
  -- disjoint neighbourhoods of the marks and what they leave
  obtain ⟨U, hU, hUd⟩ := (finite_range C'.mark).t2_separation
  set O : Fin n → Set C'.carrier := fun j =>
    U (C'.mark j) ∩ if j = i then interior V else univ
  have hO : ∀ j, IsOpen (O j) := fun j => (hU _).2.inter (by split_ifs <;> simp)
  have hOmem : ∀ j, C'.mark j ∈ O j := fun j =>
    ⟨(hU _).1, by
      split_ifs with hj
      · rw [hj]; exact mem_interior_iff_mem_nhds.2 hV
      · exact mem_univ _⟩
  set K : Set C'.carrier := (⋃ j, O j)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hO).isClosed_compl.isCompact
  have hKs : ∀ y ∈ K, y ∉ C'.branchSet ∪ range C'.mark := fun y hy h => by
    rw [branchSet_eq_empty hC', empty_union] at h
    obtain ⟨j, rfl⟩ := h
    exact hy (mem_iUnion.2 ⟨j, hOmem j⟩)
  -- a connected neighbourhood of the mark away from what corresponds to this
  have hi : C.mark i ∈ (γ'.toEquiv '' K)ᶜ := by
    rintro ⟨y, hy, hye⟩
    rw [hγ'.2 i] at hye
    exact hy (γ'.toEquiv.injective hye ▸ mem_iUnion.2 ⟨i, hOmem i⟩)
  obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds
    ((hK.image γ'.mdifferentiable_toFun.continuous).isClosed.isOpen_compl.mem_nhds hi)
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  set Δ : Set C.carrier := connectedComponentIn (interior L) (C.mark i)
  have hiL : C.mark i ∈ interior L := mem_interior_iff_mem_nhds.2 hL
  -- the inverses send what is left away from it
  have hy : ∀ y ∈ K, ∃ N ∈ 𝓝 y, ∀ᶠ m in atTop,
      MapsTo (fun v => (e (φ₁ (φ₂ m))).toEquiv.symm (h' (φ₁ (φ₂ m)) v)) N
        (h (φ₁ (φ₂ m)) '' Lᶜ) := fun y hy =>
    hl' y (hKs y hy) Lᶜ (hLc.isClosed.isOpen_compl.mem_nhds fun h' => hLs h' ⟨y, hy, rfl⟩)
  choose! N hN hev using hy
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover N hN
  refine ⟨Δ, isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn hiL), ?_⟩
  filter_upwards [(t.finite_toSet.eventually_all).2 fun y hy => hev y (htK y hy),
    (hφ₁.comp hφ₂).tendsto_atTop.eventually (hh 1 one_pos),
    (hφ₁.comp hφ₂).tendsto_atTop.eventually (hh' 1 one_pos)] with m hm hk hk'
  obtain ⟨⟨hom, -, -, hmark⟩, ⟨hom', -, -, hmark'⟩⟩ := And.intro hk hk'
  simp only [comp_apply] at hom hom' hmark hmark' ⊢
  set k := φ₁ (φ₂ m)
  set f : C.carrier → C'.carrier := fun y => hom'.homeomorph.symm ((e k).toEquiv (h k y))
  have hf : ∀ y, h' k (f y) = (e k).toEquiv (h k y) := fun y =>
    hom'.homeomorph.apply_symm_apply _
  have hfc : Continuous f :=
    hom'.homeomorph.symm.continuous.comp
      ((e k).mdifferentiable_toFun.continuous.comp hom.continuous)
  have hfi : f (C.mark i) = C'.mark i := hom'.bijective.injective (by
    rw [hf, hmark, ← (he k).2 i, hmark'])
  set R : Set C'.carrier := ⋃ j ∈ {j | j ≠ i}, O j
  have hsub : f '' Δ ⊆ O i ∪ R := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hne
    have hfK : f y ∈ K := fun hu => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      rcases eq_or_ne j i with rfl | hji
      exacts [hne (Or.inl hj), hne (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))]
    obtain ⟨y₀, hy₀, hy₀N⟩ := mem_iUnion₂.1 (ht hfK)
    obtain ⟨v, hv, hve⟩ := hm y₀ hy₀ hy₀N
    simp only at hve
    rw [hf, Equiv.symm_apply_apply] at hve
    obtain rfl := hom.bijective.injective hve
    exact hv (interior_subset (connectedComponentIn_subset _ _ hy))
  have hdis : Disjoint (O i) R := by
    simp only [R, disjoint_iUnion_right]
    exact fun j hj => (hUd (mem_range_self i) (mem_range_self j)
      (C'.injective_mark.ne (Ne.symm hj))).mono inter_subset_left inter_subset_left
  have hfO := (isPreconnected_connectedComponentIn.image f hfc.continuousOn)
    |>.subset_left_of_subset_union (hO i)
    (isOpen_biUnion fun j _ => hO j) hdis hsub
    ⟨_, ⟨C.mark i, mem_connectedComponentIn hiL, hfi⟩, hOmem i⟩
  intro y hy
  refine ⟨f y, interior_subset ?_, hf y⟩
  have := (hfO ⟨y, hy, rfl⟩).2
  simpa using this

/-- **Isomorphisms between converging fibres** of two ball families tend, along a subsequence, to
an isomorphism of the limiting fibres. -/
theorem BallFamilyData.exists_subseq_tendsToMap (B : BallFamilyData g n d)
    (B' : BallFamilyData g n d') {b : ℕ → BallBase d} {b' : ℕ → BallBase d'} {b₀ : BallBase d}
    {b₀' : BallBase d'} (hb : Tendsto b atTop (𝓝 b₀)) (hb' : Tendsto b' atTop (𝓝 b₀'))
    (e : ∀ k, RiemannSurface.Biholomorph (B.curve (b k)).carrier (B'.curve (b' k)).carrier)
    (he : ∀ k, IsNodalIso (B.curve (b k)) (B'.curve (b' k)) (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ γ : RiemannSurface.Biholomorph (B.curve b₀).carrier (B'.curve b₀').carrier,
        IsNodalIso (B.curve b₀) (B'.curve b₀') γ ∧
        TendsToMap B B' atTop (b := b ∘ φ) (b' := b' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv)
          ⇑γ.toEquiv := by
  obtain ⟨ψ, hψ, -, hψN⟩ := B.exists_trivialising b₀
  obtain ⟨ψ', hψ', hψV, -⟩ := B'.exists_trivialising b₀'
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := exists_subseq_tendsto_homeomorph (B.nodes_eq b₀) (B'.nodes_eq b₀')
    (fun k => B.nodes_eq (b k)) (fun k => B'.nodes_eq (b' k)) (h := fun k => ψ (b k))
    (h' := fun k => ψ' (b' k)) (fun ε hε => hb.eventually (hψ ε hε))
    (fun ε hε => hb'.eventually (hψ' ε hε)) e he
  refine ⟨φ, hφ, γ, hγ, fun x V hV => ?_⟩
  obtain ⟨S, hS, W, hW, hSW⟩ := mem_nhds_prod_iff.1 (hψV (γ.toEquiv x) hV)
  obtain ⟨N₀, hN₀, hev⟩ := hl x W hW
  obtain ⟨N, hN, hevN⟩ := hψN x N₀ hN₀
  refine ⟨N, hN, ?_⟩
  filter_upwards [hev, (hb.comp hφ.tendsto_atTop).eventually hevN,
    (hb'.comp hφ.tendsto_atTop).eventually hS] with k hk hkN hkS y hy
  obtain ⟨u, hu, hue⟩ := hkN y hy
  obtain ⟨v, hv, hve⟩ := hk hu
  have : (e (φ k)).toEquiv y = ψ' (b' (φ k)) v := by rw [hve]; exact congrArg _ hue.symm
  change B'.incl (b' (φ k)) ((e (φ k)).toEquiv y) ∈ V
  rw [this]
  exact hSW (mk_mem_prod hkS hv)

end StableMappingClass.Recon
