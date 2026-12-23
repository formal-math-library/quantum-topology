/-
The spectrification of an inclusion prespectrum.
-/
import Canon.Lemmas.Spectrum.InducedTopologies

/-!
# Inclusion prespectra

Let `D` be a prespectrum whose spaces are `T₁` and whose adjoint structure maps
`D V → Ω^{W − V} (D W)` are closed embeddings.  The underlying sets of its spectrification are the
unions of the loop spaces `Ω^{W − V} (D W)`, which are closed subspaces, and every map from a
compact space to it factors through one of them.

## Main definitions and results

* `CoordinateFree.Prespectrum.IsInclusion`: the condition on `D`.
-/

universe u

open CategoryTheory OnePoint Topology Set

noncomputable section

namespace CoordinateFree.Prespectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The spaces of the prespectrum are `T₁` and its adjoint structure maps are closed embeddings. -/
structure IsInclusion (D : Prespectrum.{u, u} A) : Prop where
  t1Space (V : A) : T1Space (D.space V)
  isClosedEmbedding (V W : A) (h : V.1 ≤ W.1) : IsClosedEmbedding (D.adjoint V W h)

variable {D : Prespectrum.{u, u} A} {V V' : Submodule ℝ U}

namespace IsInclusion

variable (hD : D.IsInclusion)

include hD

theorem t1Space_loop (W : A) : T1Space (D.Loop V W) :=
  have := hD.t1Space W
  inferInstance

theorem isClosedEmbedding_push (W W' : Above A V) (h : W ≤ W') :
    IsClosedEmbedding (D.push W W' h) :=
  (loopJoinHomeomorph (complementAdd W.2 h) (D.base W'.1)).symm.isClosedEmbedding.comp
    (ContinuousMap.BasedMap.isClosedEmbedding_postcomp _ (hD.isClosedEmbedding W.1 W'.1 h))

theorem injective_ofLoop (W : Above A V) : Function.Injective (D.ofLoop W) :=
  DirectLimit.mk_injective (F := fun W : Above A V => D.Loop V W.1) (D.push · · ·)
    (fun W W' h => (hD.isClosedEmbedding_push W W' h).injective) W

/-- The classes of a closed set of loops are closed in the colimit. -/
theorem isClosed_image (W : Above A V) {C : Set (D.Loop V W.1)} (hC : IsClosed C) :
    IsClosed (D.ofLoop W '' C) := by
  refine D.isClosed_loopColimit_iff.2 fun W' => ?_
  obtain ⟨Y, hY, hY'⟩ := exists_ge_ge W W'
  have e : D.ofLoop W' ⁻¹' (D.ofLoop W '' C) = D.push W' Y hY' ⁻¹' (D.push W Y hY '' C) := by
    ext φ
    refine exists_congr fun ψ => and_congr_right fun _ => ?_
    rw [← D.ofLoop_push W Y hY, ← D.ofLoop_push W' Y hY']
    exact (hD.injective_ofLoop Y).eq_iff
  rw [e]
  exact ((hD.isClosedEmbedding_push W Y hY).isClosedMap C hC).preimage (D.push W' Y hY').continuous

/-- A set which meets the loop spaces in finite sets is closed in the colimit. -/
theorem isClosed_of_finite {S : Set (D.LoopColimit V)}
    (hS : ∀ W, (S ∩ range (D.ofLoop W)).Finite) : IsClosed S := by
  refine D.isClosed_loopColimit_iff.2 fun W => ?_
  have := hD.t1Space_loop (V := V) W.1
  have h := (hS W).preimage (hD.injective_ofLoop W).injOn
  rw [preimage_inter_range] at h
  exact h.isClosed

variable {W : A}

/-- A point of the colimit is determined by the family of points at another level. -/
theorem eq_of_slideMap_eq (h : V ≤ W.1) {x y : D.LoopColimit V}
    (e : ∀ a, D.slideMap h (x, a) = D.slideMap h (y, a)) : x = y := by
  obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop h x
  obtain ⟨Y', ψ, rfl⟩ := D.exists_ofLoop h y
  obtain ⟨Z, hZ, hZ'⟩ := exists_ge_ge Y Y'
  rw [← D.ofLoop_push (Y.restrict h) (Z.restrict h) hZ,
    ← D.ofLoop_push (Y'.restrict h) (Z.restrict h) hZ'] at e ⊢
  refine congrArg _ ((D.cut h Z).injective (Subtype.ext (ContinuousMap.ext fun a => ?_)))
  have := e a
  rw [slideMap_ofLoop, slideMap_ofLoop] at this
  exact hD.injective_ofLoop Z this

/-- A point of the colimit lies at the level `Z` if all its points at `W` do. -/
theorem mem_range_of_slideMap (h : V ≤ W.1) (Z : Above A W.1) {x : D.LoopColimit V}
    (hx : ∀ a, D.slideMap h (x, a) ∈ range (D.ofLoop Z)) :
    x ∈ range (D.ofLoop (Z.restrict h)) := by
  obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop h x
  obtain ⟨Z', hZ, hY⟩ := exists_ge_ge Z Y
  rw [← D.ofLoop_push (Y.restrict h) (Z'.restrict h) hY] at hx ⊢
  generalize D.push (Y.restrict h) (Z'.restrict h) hY φ = φ' at hx ⊢
  have hr : D.cut h Z' φ' ∈ range (ContinuousMap.BasedMap.postcomp (D.push Z Z' hZ)
      (D.push_constLoop Z Z' hZ)) := by
    refine (ContinuousMap.BasedMap.mem_range_postcomp_iff _
      (hD.isClosedEmbedding_push Z Z' hZ).isEmbedding).2 fun a => ?_
    obtain ⟨ψ, hψ⟩ := hx a
    rw [slideMap_ofLoop, ← D.ofLoop_push Z Z' hZ] at hψ
    exact ⟨ψ, hD.injective_ofLoop Z' hψ⟩
  obtain ⟨g, hg⟩ := hr
  refine ⟨(D.cut h Z).symm g, ?_⟩
  rw [← D.ofLoop_push (Z.restrict h) (Z'.restrict h) hZ]
  refine congrArg _ ((D.cut h Z').injective (Subtype.ext (ContinuousMap.ext fun a => ?_)))
  rw [cut_push, ← hg, Homeomorph.apply_symm_apply]
  rfl

omit hD in
theorem range_ofLoop_mono {X X' : Above A V} (h : X ≤ X') :
    range (D.ofLoop X) ⊆ range (D.ofLoop X') := by
  rintro _ ⟨φ, rfl⟩
  exact ⟨D.push X X' h φ, D.ofLoop_push X X' h φ⟩

omit hD in
variable (D) in
/-- The sets that stay closed when the topologies of the colimits are coarsened: the closed sets of
loops and the sets that meet the loop spaces in finite sets. -/
def tame (V : A) : Set (Set (D.loopColimit.space V)) :=
  {C | (∃ (X : Above A V.1) (C' : Set (D.Loop V.1 X.1)), IsClosed C' ∧ C = D.ofLoop X '' C') ∨
    ∀ X, (C ∩ range (D.ofLoop X)).Finite}

theorem isClosed_of_mem_tame {V : A} {C : Set (D.loopColimit.space V)} (hC : C ∈ tame D V) :
    IsClosed C := by
  obtain ⟨X, C', hC', rfl⟩ | hC := hC
  exacts [hD.isClosed_image X hC', hD.isClosed_of_finite hC]

section Step

variable {t : D.loopColimit.Topologies} (ht : D.loopColimit.IsStable t)
  (hc : ∀ V, ∀ C ∈ tame D V, IsClosed (D.loopColimit.toRe t V '' C))

include hc in
/-- The spaces of `D` are closed subspaces for the coarser topologies. -/
theorem isClosedEmbedding_re (Y : A) :
    IsClosedEmbedding ((D.loopColimit.toRe t Y).comp (D.toLoopColimit.map Y)) := by
  refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _)
    ((hD.injective_ofLoop ⟨Y, le_rfl⟩).comp (hD.isClosedEmbedding Y Y le_rfl).injective)
    fun C hC => ?_
  have e : (D.loopColimit.toRe t Y).comp (D.toLoopColimit.map Y) '' C =
      D.loopColimit.toRe t Y '' (D.ofLoop ⟨Y, le_rfl⟩ '' (D.adjoint Y Y le_rfl '' C)) :=
    (image_comp (D.loopColimit.toRe t Y) (D.point Y) C).trans
      (congrArg (image _) (image_comp (D.ofLoop ⟨Y, le_rfl⟩) (D.adjoint Y Y le_rfl) C))
  rw [e]
  exact hc Y _ (.inl ⟨⟨Y, le_rfl⟩, _, (hD.isClosedEmbedding Y Y le_rfl).isClosedMap C hC, rfl⟩)

include hc in
/-- The classes of a closed set of loops on `D Y` are closed for the topology induced from the loops
at `Y`. -/
theorem isClosed_induced_image {V : A} (Y : Above A V.1) {C : Set (D.Loop V.1 Y.1)}
    (hC : IsClosed C) :
    IsClosed[.induced (D.loopColimit.loops t Y.2) inferInstance] (D.ofLoop Y '' C) := by
  let κ : C(D.Loop V.1 Y.1, D.loopColimit.ReLoop t V.1 Y.1) :=
    ContinuousMap.BasedMap.postcomp ((D.loopColimit.toRe t Y.1).comp (D.toLoopColimit.map Y.1))
      (D.toLoopColimit.map_base Y.1)
  have hκ : IsClosedEmbedding κ :=
    ContinuousMap.BasedMap.isClosedEmbedding_postcomp _ (hD.isClosedEmbedding_re hc Y.1)
  have e (φ : D.Loop V.1 Y.1) : D.loopColimit.loops t Y.2 (D.ofLoop Y φ) = κ φ :=
    Subtype.ext (ContinuousMap.ext fun a => D.slideMap_ofLoop_self Y φ a)
  refine isClosed_induced_iff.2 ⟨κ '' C, hκ.isClosedMap C hC, ?_⟩
  ext x
  refine ⟨fun ⟨φ, hφ, hx⟩ => ⟨φ, hφ, ?_⟩, ?_⟩
  · rw [← e] at hx
    exact hD.eq_of_slideMap_eq Y.2 fun a =>
      congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) hx
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, (e φ).symm⟩

include hc in
/-- A set which meets the loop spaces in finite sets lies in a set that has the same points at the
level `S n` and is closed for the topology induced from the loops at `S n`. -/
theorem exists_isClosed_induced {S : ℕ → A} (hS : ∀ ⦃m n⦄, m ≤ n → (S m).1 ≤ (S n).1)
    (hS' : ∀ W : A, ∃ n, W.1 ≤ (S n).1) {V : A} {C : Set (D.LoopColimit V.1)}
    (hC : ∀ X, (C ∩ range (D.ofLoop X)).Finite) {n : ℕ} (hn : V.1 ≤ (S n).1) :
    ∃ C' : Set (D.LoopColimit V.1), C ⊆ C' ∧ C' ∩ range (D.ofLoop ⟨S n, hn⟩) ⊆ C ∧
      IsClosed[.induced (D.loopColimit.loops t hn) inferInstance] C' := by
  classical
  have hcol (m : ℕ) (hm : n ≤ m) : V.1 ≤ (S m).1 := hn.trans (hS hm)
  -- the last level at which a point does not occur
  have hp (x : D.LoopColimit V.1) (hx : x ∉ range (D.ofLoop ⟨S n, hn⟩)) :
      ∃ p, n ≤ p ∧ (∀ h, x ∉ range (D.ofLoop ⟨S p, h⟩)) ∧
        ∀ h, x ∈ range (D.ofLoop ⟨S (p + 1), h⟩) := by
    have hex : ∃ m, n ≤ m ∧ ∃ h, x ∈ range (D.ofLoop ⟨S m, h⟩) := by
      obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop hn x
      obtain ⟨m, hm⟩ := hS' Y.1
      exact ⟨max n m, le_max_left _ _, hcol _ (le_max_left _ _),
        range_ofLoop_mono (X := Y.restrict hn) (hm.trans (hS (le_max_right _ _))) ⟨φ, rfl⟩⟩
    obtain ⟨m, ⟨hm, h, hx'⟩, hmin⟩ : ∃ m, (n ≤ m ∧ ∃ h, x ∈ range (D.ofLoop ⟨S m, h⟩)) ∧
        ∀ k < m, ¬ (n ≤ k ∧ ∃ h, x ∈ range (D.ofLoop ⟨S k, h⟩)) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
    obtain rfl | hlt := hm.eq_or_lt
    · exact (hx hx').elim
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      exact ⟨p, by omega, fun h hxp => hmin p p.lt_succ_self ⟨by omega, h, hxp⟩, fun _ => hx'⟩
  choose! p hp hp₁ hp₂ using hp
  -- a point of the loop that does not occur there either
  have ha (x : D.LoopColimit V.1) (hx : x ∉ range (D.ofLoop ⟨S n, hn⟩)) :
      ∃ a, D.slideMap hn (x, a) ∉ range (D.ofLoop ⟨S (p x), hS (hp x hx)⟩) := by
    by_contra! h
    exact hp₁ x hx _ (hD.mem_range_of_slideMap hn ⟨S (p x), hS (hp x hx)⟩ h)
  choose! a ha using ha
  let B : Set (D.loopColimit.space (S n)) :=
    (fun x => D.slideMap hn (x, a x)) '' (C \ range (D.ofLoop ⟨S n, hn⟩))
  have hB : B ∈ tame D (S n) := .inr fun Z => by
    obtain ⟨q, hq⟩ := hS' Z.1
    refine ((hC ⟨S (max n q), hcol _ (le_max_left _ _)⟩).image
      fun x => D.slideMap hn (x, a x)).subset ?_
    rintro _ ⟨⟨x, ⟨hxC, hx⟩, rfl⟩, hZ⟩
    have hlt : p x < max n q := by
      by_contra! hle
      exact ha x hx (range_ofLoop_mono (X := Z) (X' := ⟨S (p x), hS (hp x hx)⟩)
        (hq.trans (hS ((le_max_right n q).trans hle))) hZ)
    exact ⟨x, ⟨hxC, range_ofLoop_mono (X := ⟨S (p x + 1), hcol _ ((hp x hx).trans (Nat.le_succ _))⟩)
      (hS hlt) (hp₂ x hx _)⟩, rfl⟩
  have hBc : IsClosed (D.loopColimit.toRe t (S n) '' B) := hc (S n) B hB
  refine ⟨C ∩ range (D.ofLoop ⟨S n, hn⟩) ∪ {x | ∃ b, D.slideMap hn (x, b) ∈ B}, fun x hx => ?_,
    ?_, ?_⟩
  · by_cases hxn : x ∈ range (D.ofLoop ⟨S n, hn⟩)
    exacts [.inl ⟨hx, hxn⟩, .inr ⟨a x, x, ⟨hx, hxn⟩, rfl⟩]
  · rintro x ⟨hx | ⟨b, y, ⟨-, hy⟩, hxy⟩, φ, rfl⟩
    · exact hx.1
    · exact (ha y hy (range_ofLoop_mono (X := ⟨S n, le_rfl⟩) (X' := ⟨S (p y), hS (hp y hy)⟩)
        (hS (hp y hy)) ⟨_, (hxy.trans (D.slideMap_ofLoop hn ⟨S n, le_rfl⟩ φ b)).symm⟩)).elim
  · refine @IsClosed.union _ _ _ (.induced (D.loopColimit.loops t hn) inferInstance) ?_ ?_
    · have := hD.t1Space_loop (V := V.1) (S n)
      have hf := (hC ⟨S n, hn⟩).preimage (hD.injective_ofLoop ⟨S n, hn⟩).injOn
      rw [preimage_inter_range] at hf
      rw [← image_preimage_eq_inter_range]
      exact hD.isClosed_induced_image hc ⟨S n, hn⟩ hf.isClosed
    · refine isClosed_induced_iff.2
        ⟨{ψ | MapsTo ψ.1 univ (D.loopColimit.toRe t (S n) '' B)ᶜ}ᶜ, ?_, ?_⟩
      · exact (((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hBc.isOpen_compl).preimage
          continuous_subtype_val).isClosed_compl)
      · ext x
        refine ⟨fun hx => ?_, fun ⟨b, hb⟩ h => h (mem_univ b) ⟨_, hb, rfl⟩⟩
        by_contra! h
        refine hx fun b _ hb => ?_
        obtain ⟨y, hy, e⟩ := hb
        exact h ⟨b, e ▸ hy⟩

include ht hc in
/-- The tame sets are closed for the topologies induced from the loop spaces. -/
theorem isClosed_induced_of_mem_tame {S : ℕ → A} (hS : ∀ ⦃m n⦄, m ≤ n → (S m).1 ≤ (S n).1)
    (hS' : ∀ W : A, ∃ n, W.1 ≤ (S n).1) {V W : A} (h : V.1 ≤ W.1)
    {C : Set (D.loopColimit.space V)} (hC : C ∈ tame D V) :
    IsClosed[.induced (D.loopColimit.loops t h) inferInstance] C := by
  obtain ⟨X, C', hC', rfl⟩ | hC := hC
  · obtain ⟨Y, hY⟩ := exists_above X.1 W
    have e : D.ofLoop X '' C' = D.ofLoop (Y.restrict h) '' (D.push X (Y.restrict h) hY '' C') := by
      rw [image_image]
      exact image_congr fun φ _ => (D.ofLoop_push X (Y.restrict h) hY φ).symm
    rw [e]
    exact ht.isClosed_induced h Y.2 (hD.isClosed_induced_image hc (Y.restrict h)
      ((hD.isClosedEmbedding_push X (Y.restrict h) hY).isClosedMap C' hC'))
  · obtain ⟨n, hn⟩ := hS' W
    have hle (k : ℕ) : W.1 ≤ (S (n + k)).1 := hn.trans (hS (Nat.le_add_right n k))
    choose C' h₁ h₂ h₃ using fun k => hD.exists_isClosed_induced hc hS hS' hC (h.trans (hle k))
    have e : C = ⋂ k, C' k := by
      refine subset_antisymm (subset_iInter h₁) fun x hx => ?_
      obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop h x
      obtain ⟨k, hk⟩ := hS' Y.1
      exact h₂ k ⟨mem_iInter.1 hx k, range_ofLoop_mono (X := Y.restrict h)
        (X' := ⟨S (n + k), h.trans (hle k)⟩) (hk.trans (hS (Nat.le_add_left k n))) ⟨φ, rfl⟩⟩
    rw [e]
    exact @isClosed_iInter _ _ (.induced (D.loopColimit.loops t h) inferInstance) _ fun k =>
      ht.isClosed_induced h (hle k) (h₃ k)

end Step

variable {S : ℕ → A} (hS : ∀ ⦃m n⦄, m ≤ n → (S m).1 ≤ (S n).1) (hS' : ∀ W : A, ∃ n, W.1 ≤ (S n).1)

include hS hS'

/-- The tame sets are closed in the saturation of the colimit. -/
theorem isClosed_tame {V : A} {C : Set (D.loopColimit.space V)} (hC : C ∈ tame D V) :
    IsClosed (D.loopColimit.toSaturation.map V '' C) :=
  isClosed_saturation (fun _ _ => hD.isClosed_of_mem_tame)
    (fun _ ht hc _ _ h _ => hD.isClosed_induced_of_mem_tame ht hc hS hS' h) hC

/-- The loop spaces are closed subspaces of the saturation of the colimit. -/
theorem isClosedEmbedding_ofLoop {V : A} (X : Above A V.1) :
    IsClosedEmbedding ((D.loopColimit.toSaturation.map V).comp (D.ofLoop X)) :=
  .of_continuous_injective_isClosedMap (ContinuousMap.continuous _) (hD.injective_ofLoop X)
    fun C hC => by
      have e : (D.loopColimit.toSaturation.map V).comp (D.ofLoop X) '' C =
          D.loopColimit.toSaturation.map V '' (D.ofLoop X '' C) :=
        image_comp (D.loopColimit.toSaturation.map V) (D.ofLoop X) C
      rw [e]
      exact hD.isClosed_tame hS hS' (.inl ⟨X, C, hC, rfl⟩)

/-- The image of a compact space in the saturation of the colimit lies at one level. -/
theorem exists_range_subset {V : A} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, D.loopColimit.saturation.space V)) :
    ∃ X, range f ⊆ range ((D.loopColimit.toSaturation.map V).comp (D.ofLoop X)) := by
  by_contra! h
  obtain ⟨n, hn⟩ := hS' V
  have hle (k : ℕ) : V.1 ≤ (S (n + k)).1 := hn.trans (hS (Nat.le_add_right n k))
  choose z hz hz' using fun k => not_subset.1 (h ⟨S (n + k), hle k⟩)
  choose κ hκ using hz
  have hsurj : Function.Surjective (D.loopColimit.toSaturation.map V) := fun x => ⟨x, rfl⟩
  choose y hy using fun k => hsurj (z k)
  have hlow {k : ℕ} {X : Above A V.1} (hk : y k ∈ range (D.ofLoop X)) {m : ℕ}
      (hm : X.1.1 ≤ (S m).1) : k < m := by
    by_contra! hmk
    refine hz' k ?_
    obtain ⟨φ, hφ⟩ := range_ofLoop_mono (X := X) (X' := ⟨S (n + k), hle k⟩)
      (hm.trans (hS (hmk.trans (Nat.le_add_left k n)))) hk
    exact ⟨φ, (congrArg (D.loopColimit.toSaturation.map V) hφ).trans (hy k)⟩
  have hB (k : ℕ) : IsClosed (D.loopColimit.toSaturation.map V '' (y '' Ici k)) := by
    refine hD.isClosed_tame hS hS' (.inr fun X => ?_)
    obtain ⟨m, hm⟩ := hS' X.1
    refine ((finite_Iio m).image y).subset ?_
    rintro _ ⟨⟨j, -, rfl⟩, hj⟩
    exact ⟨j, hlow hj hm, rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => f ⁻¹' (D.loopColimit.toSaturation.map V '' (y '' Ici k)))
    (fun k => preimage_mono (image_mono (image_mono (Ici_subset_Ici.2 k.le_succ))))
    (fun k => ⟨κ k, _, ⟨k, self_mem_Ici, rfl⟩, (hy k).trans (hκ k).symm⟩)
    ((hB 0).preimage f.continuous).isCompact (fun k => (hB k).preimage f.continuous)
  have hx' (k : ℕ) : f x ∈ D.loopColimit.toSaturation.map V '' (y '' Ici k) := mem_iInter.1 hx k
  obtain ⟨_, ⟨i, -, rfl⟩, hi⟩ := hx' 0
  obtain ⟨X, φ, hφ⟩ := D.exists_ofLoop (W := V) le_rfl (y i)
  obtain ⟨m, hm⟩ := hS' X.1
  obtain ⟨_, ⟨j, hj, rfl⟩, hj'⟩ := hx' m
  have hij : y i = y j := hi.trans hj'.symm
  exact (hlow (X := X) (hij ▸ ⟨φ, hφ⟩) hm).not_ge hj

/-- The colimits of the loop spaces, with the coarser topologies, are a spectrum. -/
theorem isSpectrum_saturation : IsSpectrum D.loopColimit.saturation := by
  intro V W h
  refine isHomeomorph_iff_isEmbedding_surjective.2
    ⟨⟨D.loopColimit.isInducing_saturation V W h, fun x y e => ?_⟩, fun g => ?_⟩
  · exact hD.eq_of_slideMap_eq h fun a => congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) e
  · obtain ⟨X, hX⟩ := hD.exists_range_subset hS hS' g.1
    have hj : (D.loopColimit.toSaturation.map W).comp (D.ofLoop X) (D.constLoop W.1 X.1) =
        D.loopColimit.saturation.base W := D.ofLoop_constLoop X ⟨W, le_rfl⟩
    obtain ⟨g', rfl⟩ := (ContinuousMap.BasedMap.mem_range_postcomp_iff hj
      (hD.isClosedEmbedding_ofLoop hS hS' X).isEmbedding).2 fun a => hX ⟨a, rfl⟩
    refine ⟨D.ofLoop (X.restrict h) ((D.cut h X).symm g'),
      Subtype.ext (ContinuousMap.ext fun a => ?_)⟩
    refine (D.slideMap_ofLoop h X ((D.cut h X).symm g') a).trans ?_
    rw [Homeomorph.apply_symm_apply]
    rfl

end IsInclusion

end CoordinateFree.Prespectrum
