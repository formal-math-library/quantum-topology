/-
Sums of moves with separated supports.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves

/-!
# Sums of moves with separated supports

A partial family can be given by two maps inverse to each other which are continuous and smooth.
Moves supported in pairwise disjoint sets which do not accumulate inside an open set `D` add up
to a family over `D`; when `D` is everything the sum is a move.  A family over `D` which is the
identity outside a closed subset of `D` extends to a move.

## Main definitions

* `Topology.PartialFamily.ofMaps`: a partial family from two maps.
* `Topology.PartialFamily.HasSeparatedSupports Φ S D`, `Topology.PartialFamily.sumMoves`.

## Main results

* `Topology.PartialFamily.exists_extendRefl`: extension by the identity.
-/

open Set Filter

noncomputable section

namespace Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- A map which is near each point of an open set a smooth family is one. -/
theorem IsConicallySmoothFamilyOn.of_eventuallyEq {S : Set (E × Y.carrier)}
    {f : E × Y.carrier → Y.carrier}
    (h : ∀ z ∈ S, ∃ (T : Set (E × Y.carrier)) (g : E × Y.carrier → Y.carrier),
      T ∈ 𝓝 z ∧ EqOn f g T ∧ IsConicallySmoothFamilyOn E T g) :
    IsConicallySmoothFamilyOn E S f := by
  refine .of_local fun z hz => ?_
  obtain ⟨T, g, hT, hfg, hg⟩ := h z hz
  exact ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.2 hT,
    (hg.mono (inter_subset_right.trans interior_subset)).congr fun w hw =>
      hfg (interior_subset hw.2)⟩

namespace PartialFamily

/-- The partial family with the maps `f` and `g` in `Y`. -/
def ofMaps (f g : E × Y.carrier → Y.carrier) (S T : Set (E × Y.carrier)) (hS : IsOpen S)
    (hT : IsOpen T) (hf : ∀ z ∈ S, (z.1, f z) ∈ T ∧ g (z.1, f z) = z.2)
    (hg : ∀ z ∈ T, (z.1, g z) ∈ S ∧ f (z.1, g z) = z.2) (hfc : ContinuousOn f S)
    (hgc : ContinuousOn g T) (hfs : IsConicallySmoothFamilyOn E S f)
    (hgs : IsConicallySmoothFamilyOn E T g) : PartialFamily E Y where
  toFun z := (z.1, f z)
  invFun z := (z.1, g z)
  source := S
  target := T
  map_source' z hz := (hf z hz).1
  map_target' z hz := (hg z hz).1
  left_inv' z hz := Prod.ext rfl (hf z hz).2
  right_inv' z hz := Prod.ext rfl (hg z hz).2
  open_source := hS
  open_target := hT
  continuousOn_toFun := continuousOn_fst.prodMk hfc
  continuousOn_invFun := continuousOn_fst.prodMk hgc
  fst_apply' _ _ := rfl
  smooth' := hfs
  smooth_symm' := hgs

section

variable {f g : E × Y.carrier → Y.carrier} {S T : Set (E × Y.carrier)} {hS : IsOpen S}
  {hT : IsOpen T} {hf : ∀ z ∈ S, (z.1, f z) ∈ T ∧ g (z.1, f z) = z.2}
  {hg : ∀ z ∈ T, (z.1, g z) ∈ S ∧ f (z.1, g z) = z.2} {hfc : ContinuousOn f S}
  {hgc : ContinuousOn g T} {hfs : IsConicallySmoothFamilyOn E S f}
  {hgs : IsConicallySmoothFamilyOn E T g}

@[simp] theorem ofMaps_fn (z : E × Y.carrier) :
    (ofMaps f g S T hS hT hf hg hfc hgc hfs hgs).fn z = f z := rfl

@[simp] theorem ofMaps_source : (ofMaps f g S T hS hT hf hg hfc hgc hfs hgs).source = S := rfl

@[simp] theorem ofMaps_target : (ofMaps f g S T hS hT hf hg hfc hgc hfs hgs).target = T := rfl

end

section Sum

variable {ι : Type*}

/-- The moves `Φ i` are the identity outside the sets `S i`, which lie in `D`, are pairwise
disjoint and, near each point of `D`, are only met if they contain the point. -/
structure HasSeparatedSupports (Φ : ι → PartialFamily E Y) (S : ι → Set Y.carrier)
    (D : Set Y.carrier) : Prop where
  /-- The parts are moves. -/
  isMove : ∀ i, (Φ i).IsMove
  /-- The open set. -/
  isOpen : IsOpen D
  /-- The supports lie in it. -/
  subset : ∀ i, S i ⊆ D
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)
  /-- They do not accumulate in it. -/
  eventually_mem : ∀ y ∈ D, ∀ᶠ y' in 𝓝 y, ∀ i, y' ∈ S i → y ∈ S i
  /-- The parts are the identity outside their supports. -/
  eq_self : ∀ i z, z.2 ∉ S i → (Φ i).fn z = z.2

open Classical in
/-- The map which is `Φ i` on `S i` and the identity elsewhere. -/
def sumFn (Φ : ι → PartialFamily E Y) (S : ι → Set Y.carrier) (z : E × Y.carrier) : Y.carrier :=
  if h : ∃ i, z.2 ∈ S i then (Φ h.choose).fn z else z.2

namespace HasSeparatedSupports

variable {Φ : ι → PartialFamily E Y} {S : ι → Set Y.carrier} {D : Set Y.carrier}
  (h : HasSeparatedSupports Φ S D)

include h

protected theorem symm : HasSeparatedSupports (fun i => (Φ i).symm) S D where
  isMove i := (h.isMove i).symm
  isOpen := h.isOpen
  subset := h.subset
  disjoint := h.disjoint
  eventually_mem := h.eventually_mem
  eq_self i _ hz := (h.isMove i).symm_fn_eq_self (h.eq_self i _ hz)

theorem sumFn_of_mem {i : ι} {z : E × Y.carrier} (hz : z.2 ∈ S i) :
    sumFn Φ S z = (Φ i).fn z := by
  have hex : ∃ j, z.2 ∈ S j := ⟨i, hz⟩
  rw [sumFn, dif_pos hex, show hex.choose = i from
    by_contra fun hne => disjoint_left.1 (h.disjoint hne) hex.choose_spec hz]

omit h in
theorem sumFn_of_forall {z : E × Y.carrier} (hz : ∀ i, z.2 ∉ S i) : sumFn Φ S z = z.2 :=
  dif_neg fun hex => hz _ hex.choose_spec

/-- Where no other support is met the sum is the part. -/
theorem sumFn_eq {i : ι} {z : E × Y.carrier} (hz : ∀ j, z.2 ∈ S j → j = i) :
    sumFn Φ S z = (Φ i).fn z := by
  by_cases hi : z.2 ∈ S i
  · exact h.sumFn_of_mem hi
  · rw [sumFn_of_forall fun j hj => hi (hz j hj ▸ hj), h.eq_self i z hi]

theorem mem_support {i : ι} {z : E × Y.carrier} (hz : z.2 ∈ S i) : (Φ i).fn z ∈ S i :=
  ((h.isMove i).mk_fn_mem_iff (W := univ ×ˢ S i)
    (fun w hw => h.eq_self i w fun hw' => hw ⟨trivial, hw'⟩) z).2 ⟨trivial, hz⟩ |>.2

theorem eventually_eq {z : E × Y.carrier} (hz : z.2 ∈ D) :
    (∃ i, z.2 ∈ S i ∧ sumFn Φ S =ᶠ[𝓝 z] (Φ i).fn) ∨ sumFn Φ S =ᶠ[𝓝 z] Prod.snd := by
  have hev := (continuous_snd.tendsto z).eventually (h.eventually_mem z.2 hz)
  by_cases hex : ∃ i, z.2 ∈ S i
  · obtain ⟨i, hi⟩ := hex
    refine Or.inl ⟨i, hi, hev.mono fun w hw => h.sumFn_eq fun j hj => ?_⟩
    exact by_contra fun hne => disjoint_left.1 (h.disjoint hne) (hw j hj) hi
  · exact Or.inr (hev.mono fun w hw => sumFn_of_forall fun j hj => hex ⟨j, hw j hj⟩)

theorem continuousOn_sumFn : ContinuousOn (sumFn Φ S) (univ ×ˢ D) := by
  rintro z ⟨-, hz⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases h.eventually_eq hz with ⟨i, -, he⟩ | he
  · exact (h.isMove i).continuous_fn.continuousAt.congr he.symm
  · exact continuousAt_snd.congr he.symm

theorem isConicallySmoothFamilyOn_sumFn :
    IsConicallySmoothFamilyOn E (univ ×ˢ D) (sumFn Φ S) := by
  refine .of_eventuallyEq fun z hz => ?_
  rcases h.eventually_eq hz.2 with ⟨i, -, he⟩ | he
  · exact ⟨_, _, he, fun _ hw => hw,
      (Φ i).smooth.mono fun w _ => (h.isMove i).mem_source w⟩
  · exact ⟨_, _, he, fun _ hw => hw, isConicallySmoothFamilyOn_snd _⟩

theorem symm_sumFn_sumFn {z : E × Y.carrier} (hz : z.2 ∈ D) :
    sumFn Φ S z ∈ D ∧ sumFn (fun i => (Φ i).symm) S (z.1, sumFn Φ S z) = z.2 := by
  by_cases hex : ∃ i, z.2 ∈ S i
  · obtain ⟨i, hi⟩ := hex
    rw [h.sumFn_of_mem hi, h.symm.sumFn_of_mem (i := i) (z := (z.1, (Φ i).fn z)) (h.mem_support hi)]
    exact ⟨h.subset i (h.mem_support hi), (h.isMove i).symm_fn_fn z⟩
  · push Not at hex
    rw [sumFn_of_forall hex, sumFn_of_forall hex]
    exact ⟨hz, rfl⟩

end HasSeparatedSupports

variable {Φ : ι → PartialFamily E Y} {S : ι → Set Y.carrier} {D : Set Y.carrier}

/-- The sum of moves with separated supports, a family over `D`. -/
def sumMoves (h : HasSeparatedSupports Φ S D) : PartialFamily E Y :=
  ofMaps (sumFn Φ S) (sumFn (fun i => (Φ i).symm) S) (univ ×ˢ D) (univ ×ˢ D)
    (isOpen_univ.prod h.isOpen) (isOpen_univ.prod h.isOpen)
    (fun z hz => ⟨⟨trivial, (h.symm_sumFn_sumFn hz.2).1⟩, (h.symm_sumFn_sumFn hz.2).2⟩)
    (fun z hz => ⟨⟨trivial, (h.symm.symm_sumFn_sumFn hz.2).1⟩,
      by simpa using (h.symm.symm_sumFn_sumFn hz.2).2⟩)
    h.continuousOn_sumFn h.symm.continuousOn_sumFn
    h.isConicallySmoothFamilyOn_sumFn h.symm.isConicallySmoothFamilyOn_sumFn

@[simp] theorem sumMoves_fn (h : HasSeparatedSupports Φ S D) (z : E × Y.carrier) :
    (sumMoves h).fn z = sumFn Φ S z := rfl

@[simp] theorem sumMoves_source (h : HasSeparatedSupports Φ S D) :
    (sumMoves h).source = univ ×ˢ D := rfl

@[simp] theorem sumMoves_target (h : HasSeparatedSupports Φ S D) :
    (sumMoves h).target = univ ×ˢ D := rfl

end Sum

section Extend

variable (F : PartialFamily E Y) {D C : Set Y.carrier}

/-- A family over an open set which is the identity outside a closed set inside it extends to a
move by the identity. -/
theorem exists_extendRefl (hD : IsOpen D) (hs : F.source = univ ×ˢ D) (ht : F.target = univ ×ˢ D)
    (hC : IsClosed C) (hCD : C ⊆ D) (hF : ∀ z ∈ F.source, z.2 ∉ C → F.fn z = z.2) :
    ∃ Ψ : PartialFamily E Y, Ψ.IsMove ∧ (∀ z, z.2 ∈ D → Ψ.fn z = F.fn z) ∧
      ∀ z, z.2 ∉ C → Ψ.fn z = z.2 := by
  classical
  let f : ∀ _ : PartialFamily E Y, E × Y.carrier → Y.carrier := fun G z =>
    if z.2 ∈ D then G.fn z else z.2
  have key : ∀ G : PartialFamily E Y, G.source = univ ×ˢ D → G.target = univ ×ˢ D →
      (∀ z ∈ G.source, z.2 ∉ C → G.fn z = z.2) →
      (∀ z, f G.symm (z.1, f G z) = z.2) ∧ ContinuousOn (f G) univ ∧
        IsConicallySmoothFamilyOn E univ (f G) := by
    intro G hs ht hG
    have hout : EqOn (f G) Prod.snd {z | z.2 ∉ C} := fun z hz => by
      by_cases hzD : z.2 ∈ D
      · exact (if_pos hzD).trans (hG z (hs ▸ ⟨trivial, hzD⟩) hz)
      · exact if_neg hzD
    have hin : EqOn (f G) G.fn (univ ×ˢ D) := fun z hz => if_pos hz.2
    have hloc : ∀ z : E × Y.carrier,
        ((univ : Set E) ×ˢ D ∈ 𝓝 z) ∨ ({w | w.2 ∉ C} ∈ 𝓝 z) := fun z => by
      by_cases hz : z.2 ∈ D
      · exact Or.inl ((isOpen_univ.prod hD).mem_nhds ⟨trivial, hz⟩)
      · exact Or.inr ((hC.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hz (hCD h))
    refine ⟨fun z => ?_, fun z _ => ContinuousAt.continuousWithinAt ?_,
      .of_eventuallyEq fun z _ => ?_⟩
    · by_cases hz : z.2 ∈ D
      · have hzs : z ∈ G.source := hs ▸ ⟨trivial, hz⟩
        have h1 : G.fn z ∈ D := (ht ▸ G.mk_fn_mem_target hzs).2
        simp only [f, if_pos hz, if_pos h1]
        exact G.symm_fn_fn hzs
      · simp only [f, if_neg hz]
    · rcases hloc z with hz | hz
      · exact (G.continuousOn_fn.continuousAt (hs ▸ hz)).congr (hin.eventuallyEq_of_mem hz).symm
      · exact continuousAt_snd.congr (hout.eventuallyEq_of_mem hz).symm
    · rcases hloc z with hz | hz
      · exact ⟨_, _, hz, hin, G.smooth.mono hs.ge⟩
      · exact ⟨_, _, hz, hout, isConicallySmoothFamilyOn_snd _⟩
  have hsymm : ∀ z ∈ F.symm.source, z.2 ∉ C → F.symm.fn z = z.2 := fun z hz hzC => by
    have hz' : z ∈ F.source := hs ▸ ht ▸ hz
    have h1 := F.symm_fn_fn hz'
    rwa [hF z hz' hzC] at h1
  obtain ⟨h₁, h₁c, h₁s⟩ := key F hs ht hF
  obtain ⟨h₂, h₂c, h₂s⟩ := key F.symm ht hs hsymm
  refine ⟨ofMaps (f F) (f F.symm) univ univ isOpen_univ isOpen_univ
    (fun z _ => ⟨trivial, h₁ z⟩) (fun z _ => ⟨trivial, by simpa using h₂ z⟩) h₁c h₂c h₁s h₂s,
    ⟨rfl, rfl⟩, fun z hz => if_pos hz, fun z hz => ?_⟩
  by_cases hzD : z.2 ∈ D
  · exact (if_pos hzD).trans (hF z (hs ▸ ⟨trivial, hzD⟩) hz)
  · exact if_neg hzD

end Extend

end PartialFamily

end Topology
