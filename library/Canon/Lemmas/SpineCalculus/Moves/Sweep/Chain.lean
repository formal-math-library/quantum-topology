/-
A chain of states from one end of a sweep to the other.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add
import Canon.Lemmas.SpineCalculus.Moves.Red
import Canon.Lemmas.SpineCalculus.Moves.Sweep.End
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Touches
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexLink
import Canon.Lemmas.SpineCalculus.Sweep.Steps

/-!
# The chain of a sweep

The link of a free vertex `v` is a sphere. Sweeping it from the tetrahedron of a touch at `v` to all
but one tetrahedron `t'` of the star turns the 1–4 move at the touch into a chain of flips of two
and three tetrahedra. The last tetrahedron undoes a 1–4 move with the new vertex at `v`, and what
is left is the first triangulation with the other vertex in the place of `v`.

## Main results

* `SpineCalculus.LinkedTriangulation.Touch.exists_sweep`: what a sweep gives for rerouting.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv Relation
open SpineCalculus.Flip QuantumHyperbolic
open scoped Classical

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v : M}

/-- Tetrahedra of the star of `v`, as tetrahedra. -/
abbrev starTets (X : Finset (StarTet hT v)) : Finset T.Tet :=
  X.map (Function.Embedding.subtype _)

variable {K : LinkSphere (StarTet hT v) (StarFace hT v) (StarEdge hT v)}
  (hsides : K.sides = coneSides hT v) (hends : K.ends = coneEnds hT v)

include hsides in
/-- The faces between a set of the star and the rest are the edges of its cut in the link. -/
theorem isCutFace_starTets_iff {X : Finset (StarTet hT v)} {f : T.Face} :
    IsCutFace hT v (starTets X) f ↔
      ∃ hf : IsConeFace hT v f, (⟨f, hf⟩ : StarFace hT v) ∈ K.cut X := by
  by_cases hf : IsConeFace hT v f
  swap
  · exact iff_of_false (fun h => hf h.1) fun ⟨h, _⟩ => hf h
  set a : StarTet hT v := ⟨_, exists_corner_side ⟨f, hf⟩ false⟩
  set b : StarTet hT v := ⟨_, exists_corner_side ⟨f, hf⟩ true⟩
  have hne : a ≠ b := fun h => by
    have := otherSide_fst_ne hT (T.side (f, false))
    rw [otherSide_first] at this
    exact this (congrArg Subtype.val h).symm
  have hpair : ({a, b} : Finset _) = univ.filter ((⟨f, hf⟩ : StarFace hT v) ∈ K.sides ·) := by
    refine eq_of_subset_of_card_le ?_ (by rw [K.two_triangles, card_pair hne])
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and, hsides,
      mem_coneSides]
    exact ⟨⟨(T.side (f, false)).2, by show (T.side.symm (T.side (f, false))).1 = f; simp⟩,
      ⟨(T.side (f, true)).2, by show (T.side.symm (T.side (f, true))).1 = f; simp⟩⟩
  have hX : X.filter ((⟨f, hf⟩ : StarFace hT v) ∈ K.sides ·) =
      ({a, b} : Finset _).filter (· ∈ X) := by
    rw [hpair, filter_filter]
    ext t
    simp [and_comm]
  have ha : (T.side (f, false)).1 ∈ starTets X ↔ a ∈ X := mem_map' _ (a := a)
  have hb : (T.side (f, true)).1 ∈ starTets X ↔ b ∈ X := mem_map' _ (a := b)
  rw [IsCutFace, and_iff_right hf, ha, hb, exists_prop_of_true hf, K.mem_cut, hX]
  by_cases h1 : a ∈ X <;> by_cases h2 : b ∈ X <;>
    simp [filter_insert, filter_singleton, h1, h2, hne]

include hsides hends in
/-- Round an edge at `v` a simple cut has at most two faces. -/
theorem card_isEdgeOfCut_le_two {X : Finset (StarTet hT v)}
    (hd : ∀ g, K.degree (K.cut X) g = 0 ∨ K.degree (K.cut X) g = 2) (g : T.Edge) :
    (@Finset.filter _ (IsEdgeOfCut hT v (starTets X) g) (Classical.decPred _) univ).card ≤ 2 := by
  by_cases hg : v ∈ edgeEnds hT g
  · refine le_trans (card_le_card (t := ((K.cut X).filter
      ((⟨g, hg⟩ : StarEdge hT v) ∈ K.ends ·)).image Subtype.val) fun f hf => ?_)
      (card_image_le.trans ?_)
    · obtain ⟨-, hcut, c, hc, hc', he⟩ := mem_filter.1 hf
      obtain ⟨hf', hmem⟩ := (isCutFace_starTets_iff hsides).1 hcut
      refine mem_image.2 ⟨⟨f, hf'⟩, mem_filter.2 ⟨hmem, ?_⟩, rfl⟩
      simp only [hends, coneEnds, mem_filter, mem_univ, true_and]
      exact ⟨c, hc, hc', he⟩
    · rcases hd ⟨g, hg⟩ with h | h <;> rw [LinkSphere.degree] at h <;> omega
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    rintro f - ⟨hcut, c, hc, hc', he⟩
    exact hg (he ▸ mem_edgeEnds_edgeOf (coneIndex_spec hcut.1).2 hc'.symm)

/-- The names before a step are `4` and one for each side at `v` behind which lies the set. -/
theorem stepNames_eq_insert (Z : Finset T.Tet) (x : T.Tet) (c : Fin 4) :
    stepNames T Z x c = insert 4
      ((univ.filter fun i => i ≠ c ∧ (T.neighbourSide x i).1 ∈ Z).map Fin.castSuccEmb) := by
  ext a
  simp only [stepNames, mem_filter, mem_univ, true_and, mem_insert, mem_map,
    Fin.coe_castSuccEmb]
  exact or_congr Iff.rfl
    ⟨fun ⟨i, h, h'⟩ => ⟨i, h', h.symm⟩, fun ⟨i, h', h⟩ => ⟨i, h.symm, h'⟩⟩

include hsides in
/-- A step has one name more than its triangle has sides in the cut. -/
theorem card_stepNames {X : Finset (StarTet hT v)} {x : StarTet hT v} (hx : x ∉ X) {c : Fin 4}
    (hc : cornerPoint hT x.1 c = v) :
    (stepNames T (starTets X) x.1 c).card = (K.sides x ∩ K.cut X).card + 1 := by
  rw [stepNames_eq_insert, card_insert_of_notMem, card_map]
  · have hx' : x.1 ∉ starTets X := fun h => hx ((mem_map' _).1 h)
    have key : ∀ i, ∀ hi : i ≠ c, (T.neighbourSide x.1 i).1 ∈ starTets X ↔
        coneFace hc hi.symm ∈ K.cut X := fun i hi => by
      have h := isCutFace_sideFace_iff (Z := starTets X) hc hi
      rw [iff_false_left hx', not_not, isCutFace_starTets_iff hsides] at h
      exact h.symm.trans ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨_, h'⟩⟩
    congr 1
    refine card_bij (fun i hi => coneFace hc (mem_filter.1 hi).2.1.symm) (fun i hi => ?_)
      (fun i _ j _ h => sideFaces_injective hT _ (Subtype.ext_iff.1 h)) fun f hf => ?_
    · obtain ⟨-, hic, hZ⟩ := mem_filter.1 hi
      exact mem_inter.2 ⟨hsides ▸ mem_coneSides.2 ⟨i, rfl⟩, (key i hic).1 hZ⟩
    · obtain ⟨hs, hcut⟩ := mem_inter.1 hf
      rw [hsides, mem_coneSides] at hs
      obtain ⟨i, hi⟩ := hs
      have hic := ne_of_side_eq hc hi
      have hfe : coneFace hc hic = f := Subtype.ext hi
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hic.symm, (key i hic.symm).2 (hfe ▸ hcut)⟩, hfe⟩
  · simp [castSucc_ne_four]

namespace SweepState

variable {X₀ Y : LinkedTriangulation M} {w : M} {Z : Finset X₀.tri.Tet}

/-- A touch is its own copy at the start. -/
theorem isCopy_start (e : X₀.Touch) : (start v w X₀).IsCopy e false e :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A touch has one copy of each kind. -/
theorem IsCopy.unique {S : SweepState X₀.quasiRegular v w Z (linkNames X₀) Y} {e : X₀.Touch}
    {b : Bool} {d d' : Y.Touch} (h : S.IsCopy e b d) (h' : S.IsCopy e b d') : d = d' := by
  have ht : d.tet = d'.tet :=
    S.role.injective (roleName_injective (h.name.trans h'.name.symm))
  have hf : d.fst = d'.fst :=
    (S.num d.tet).injective (h.fst.trans (by rw [ht]; exact h'.fst.symm))
  have hm : d.mid = d'.mid :=
    (S.num d.tet).injective (h.mid.trans (by rw [ht]; exact h'.mid.symm))
  have hs : d.snd = d'.snd :=
    (S.num d.tet).injective (h.snd.trans (by rw [ht]; exact h'.snd.symm))
  cases d
  cases d'
  subst ht hf hm hs
  rfl

end SweepState

namespace LinkedTriangulation.Touch

variable [T2Space M] {X₀ : LinkedTriangulation M} (e : X₀.Touch)
  {K : LinkSphere (StarTet X₀.quasiRegular v) (StarFace X₀.quasiRegular v)
    (StarEdge X₀.quasiRegular v)}

open SweepState in
/-- Sweep the star of the free vertex `v` of a touch `e` up to `t'`. The 1–4 move at the
tetrahedron of `e` and rerouting at the new vertex lead by flips to a state `U`; it is an addition
to a state isotopic to the rerouting at `e`, the added vertex being `v`. A touch of `v` in `t'` at
another edge is carried along. -/
theorem exists_sweep (he : e.point = v) (hsides : K.sides = coneSides X₀.quasiRegular v)
    (hends : K.ends = coneEnds X₀.quasiRegular v) (t' : StarTet X₀.quasiRegular v)
    (ht' : t'.1 ≠ e.tet) :
    ∃ (P : Finset (Fin 5)) (s : X₀.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))
      (c₁ : (s.flip ord).Touch) (W : LinkedTriangulation M) (Q : Marked M),
      P.card = 1 ∧ c₁.point = s.centre ∧ EqvGen IsFlipStep c₁.reroute Q.base ∧
        e.reroute.IsIsotopicTo W ∧ W.Add Q ∧ Q.mark = v ∧
        ∀ d : X₀.Touch, d.point = v → d.tet = t'.1 → d.oldEdge ≠ e.oldEdge →
          ∃ (hd : d.tet ∉ Set.range s.tet) (hp : (s.keptTouch ord d hd).point ≠ c₁.point)
            (ho : (s.keptTouch ord d hd).oldEdge ≠ c₁.oldEdge) (c : Q.base.Touch),
              c.point = v ∧
                EqvGen IsFlipStep (c₁.after (s.keptTouch ord d hd) hp ho).reroute c.reroute := by
  have hfree : X₀.IsFree v := he ▸ e.free
  have hev : cornerPoint X₀.quasiRegular e.tet e.mid = v := he
  set w := QuantumHyperbolic.point X₀.tri X₀.quasiRegular.1 e.tet stdSimplex.barycenter
  have hw : ∀ u a, cornerPoint X₀.quasiRegular u a ≠ w :=
    cornerPoint_ne_barycenter X₀.quasiRegular e.tet
  have hvw : v ≠ w := hev ▸ hw e.tet e.mid
  have hwL : w ∉ X₀.carrier := barycenter_notMem_carrier X₀ e.tet
  -- The first step.
  have hdeg₀ : ∀ g : X₀.tri.Edge,
      (@Finset.filter _ (IsEdgeOfCut X₀.quasiRegular v ∅ g) (Classical.decPred _) univ).card ≤ 2 :=
    fun g => by
    rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    rintro f - ⟨hcut, -⟩
    simpa using hcut.2
  have hL₀ := isLinkFreeStep_linkNames (X := ∅) (x := e.tet) (c := e.mid) hfree hev
  set S₀ := start v w X₀
  set s := S₀.stepSite hev (notMem_empty e.tet) hdeg₀ (hw e.tet) hL₀
  set ord := stepOrd X₀.tri ∅ e.tet e.mid
  set S₁ := S₀.next hev (notMem_empty e.tet) hdeg₀ (hw e.tet) hL₀ fun _ => rfl
  have hP : stepNames X₀.tri ∅ e.tet e.mid = {4} := by simp [stepNames_eq_insert]
  have hY₁ : (s.flip ord).carrier = X₀.carrier := s.carrier_flip ord
  obtain ⟨t₁, ht₁⟩ := S₁.role.surjective (.inr (.inl ⟨e.tet, mem_insert_self _ _⟩))
  obtain ⟨c₁, hc₁⟩ := exists_isCopy (S := S₁) (e := e) (b := true) hY₁ hwL he (t := t₁)
    (by rw [ht₁]; rfl)
  have hcentre : s.centre = w := by
    show QuantumHyperbolic.point X₀.tri _ (S₀.stepTet hev (notMem_empty e.tet) _) _ = _
    generalize hp : (⟨_, s.nonempty.choose_spec⟩ : ↥(stepNames X₀.tri ∅ e.tet e.mid)) = p
    obtain ⟨p, hp'⟩ := p
    obtain rfl : p = 4 := mem_singleton.1 (hP ▸ hp')
    simp [stepTet, stepRole, S₀, start, w]
    rfl
  have hpw : c₁.point = w := by simpa using hc₁.point_eq he
  have hne : ∀ {Z : Finset X₀.tri.Tet} {Y : LinkedTriangulation M}
      {S : SweepState X₀.quasiRegular v w Z (linkNames X₀) Y} {d : X₀.Touch} {dw dv : Y.Touch},
      S.IsCopy e true dw → S.IsCopy d false dv → d.point = v → dv.point ≠ dw.point :=
    fun hdw hdv hd => by
      have h1 := hdw.point_eq he
      have h2 := hdv.point_eq hd
      rw [if_pos rfl] at h1
      rw [if_neg Bool.false_ne_true] at h2
      rw [h1, h2]
      exact hvw
  -- What is kept along the sweep.
  let Q : Finset X₀.tri.Tet → Prop := fun Z =>
    ∃ (Y : LinkedTriangulation M) (S : SweepState X₀.quasiRegular v w Z (linkNames X₀) Y),
      S.HasLift ∧ Y.carrier = X₀.carrier ∧ ∃ dw, S.IsCopy e true dw ∧
        EqvGen IsFlipStep c₁.reroute dw.reroute ∧
        ∀ d : X₀.Touch, d.point = v → d.tet ∉ Z → d.oldEdge ≠ e.oldEdge →
          ∀ hd : d.tet ∉ Set.range s.tet, ∃ dv, S.IsCopy d false dv ∧
            ∃ (hp : dv.point ≠ dw.point) (ho : dv.oldEdge ≠ dw.oldEdge)
              (hp₁ : (s.keptTouch ord d hd).point ≠ c₁.point)
              (ho₁ : (s.keptTouch ord d hd).oldEdge ≠ c₁.oldEdge),
              EqvGen IsFlipStep (c₁.after (s.keptTouch ord d hd) hp₁ ho₁).reroute
                (dw.after dv hp ho).reroute
  have base : Q (insert e.tet ∅) := by
    refine ⟨_, S₁, hasLift_next _ _ _ hdeg₀ hw hL₀ (fun _ => rfl) (hasLift_start v w X₀)
      (fun u hu => absurd hu (notMem_empty u)), hY₁, c₁, hc₁, .refl _, fun d hd _ hne' hd0 => ?_⟩
    have hdv := IsCopy.keptTouch S₀ hev (notMem_empty e.tet) hdeg₀ hw hL₀ (fun _ => rfl)
      (isCopy_start d) hd0
    exact ⟨_, hdv, hne hc₁ hdv hd, hc₁.oldEdge_ne hdv he hd hne', hne hc₁ hdv hd,
      hc₁.oldEdge_ne hdv he hd hne', .refl _⟩
  have step : ∀ (Z : Finset X₀.tri.Tet) (x : X₀.tri.Tet) (c : Fin 4),
      cornerPoint X₀.quasiRegular x c = v → x ∉ Z →
      (∀ g, (@Finset.filter _ (IsEdgeOfCut X₀.quasiRegular v Z g) (Classical.decPred _) univ).card
        ≤ 2) →
      ((stepNames X₀.tri Z x c).card = 2 ∨ (stepNames X₀.tri Z x c).card = 3) →
      (∀ u ∈ Z, ∃ a, cornerPoint X₀.quasiRegular u a = v) → Q Z → Q (insert x Z) := by
    rintro Z x c hc hx hdeg hcard hZ ⟨Y, S, hS, hY, dw, hdw, hflip, hd⟩
    have hL := isLinkFreeStep_linkNames (X := Z) hfree hc
    have hctr : stepNames X₀.tri Z x c = {4} →
        QuantumHyperbolic.point X₀.tri X₀.quasiRegular.1 x stdSimplex.barycenter = w := fun h => by
      rw [h, card_singleton] at hcard
      omega
    obtain ⟨dw', hdw', hflip', hstep⟩ :=
      exists_next_touches S hc hx hdeg hw hL hctr he hcard hdw
    refine ⟨_, S.next hc hx hdeg (hw x) hL hctr, hasLift_next _ hc hx hdeg hw hL hctr hS hZ,
      ((S.stepSite hc hx hdeg (hw x) hL).carrier_flip _).trans hY, dw', hdw',
      hflip.trans _ _ _ hflip', fun d hdv' hdZ hne' hd0 => ?_⟩
    rw [mem_insert, not_or] at hdZ
    obtain ⟨dv, hdv, hp, ho, hp₁, ho₁, hchain⟩ := hd d hdv' hdZ.2 hne' hd0
    obtain ⟨dv', hp', ho', hdv'', hchain'⟩ := hstep d dv hdv' hdv hdZ.1 hp ho hne'
    exact ⟨dv', hdv'', hp', ho', hp₁, ho₁, hchain.trans _ _ _ hchain'⟩
  -- The sweep.
  have hmem : ∀ {X : Finset (StarTet X₀.quasiRegular v)}, ∀ u ∈ starTets X,
      ∃ a, cornerPoint X₀.quasiRegular u a = v :=
    fun u hu => by
      obtain ⟨u, -, rfl⟩ := mem_map.1 hu
      exact u.2
  have hsweep : Q (starTets (univ.erase t')) := by
    refine K.sweep_induction (t₀ := ⟨e.tet, e.mid, hev⟩) (Q := fun X => Q (starTets X))
      (fun h => ht' (congrArg Subtype.val h).symm) (by simpa [starTets] using base) ?_ ?_
    · intro X x g _ _ hx hd hg _ hQ
      obtain ⟨c, hc⟩ := x.2
      show Q (starTets (insert x X))
      rw [starTets, map_insert]
      exact step _ _ c hc (fun h => hx ((mem_map' _).1 h))
        (card_isEdgeOfCut_le_two hsides hends hd)
        (Or.inl ((card_stepNames hsides hx hc).trans (by rw [hg, card_singleton]))) hmem hQ
    · intro X x g g' r _ _ hx hd hgg hg _ _ _ _ hQ
      obtain ⟨c, hc⟩ := x.2
      show Q (starTets (insert x X))
      rw [starTets, map_insert]
      exact step _ _ c hc (fun h => hx ((mem_map' _).1 h))
        (card_isEdgeOfCut_le_two hsides hends hd)
        (Or.inr ((card_stepNames hsides hx hc).trans (by rw [hg, card_pair hgg]))) hmem hQ
  -- The last step.
  obtain ⟨Y, S, hS, hY, dw, hdw, hflip, hd⟩ := hsweep
  obtain ⟨t', c, hc⟩ := t'
  generalize hZ : starTets (univ.erase (⟨t', c, hc⟩ : StarTet X₀.quasiRegular v)) = Z at S hS hdw hd
  have hxZ : t' ∉ Z := hZ ▸ fun h => by
    obtain ⟨u, hu, hut⟩ := mem_map.1 h
    exact (mem_erase.1 hu).1 (Subtype.ext hut)
  have hZmem : ∀ u, u ∈ Z ↔ (∃ a, cornerPoint X₀.quasiRegular u a = v) ∧ u ≠ t' := fun u => by
    rw [← hZ]
    refine ⟨fun h => ?_, fun ⟨h, hne'⟩ => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 h
      exact ⟨u.2, fun he => (mem_erase.1 hu).1 (Subtype.ext he)⟩
    · exact (mem_map' _ (a := (⟨u, h⟩ : StarTet X₀.quasiRegular v))).2
        (mem_erase.2 ⟨fun he => hne' (congrArg Subtype.val he), mem_univ _⟩)
  have hdeg : ∀ g,
      (@Finset.filter _ (IsEdgeOfCut X₀.quasiRegular v Z g) (Classical.decPred _) univ).card ≤
        2 := by
    refine hZ ▸ card_isEdgeOfCut_le_two hsides hends (K.degree_cut (K.isLinkedSet_erase _) ?_)
    rw [compl_erase]
    intro C hC hne' hsd
    obtain ⟨a, ha⟩ := hne'
    obtain ⟨b, hb⟩ := hsd
    simp only [mem_sdiff, mem_insert, mem_compl, mem_univ, not_true, or_false] at hb
    have := hC ha
    simp only [mem_insert, mem_compl, mem_univ, not_true, or_false] at this
    exact absurd (hb.1.trans this.symm ▸ ha) hb.2
  have hnames : stepNames X₀.tri Z t' c = univ.erase c.castSucc := by
    ext a
    simp only [mem_erase, mem_univ, and_true]
    refine ⟨fun h he => castSucc_notMem_stepNames (he ▸ h), fun ha => ?_⟩
    by_cases h4 : a = 4
    · exact h4 ▸ four_mem_stepNames
    obtain ⟨i, rfl⟩ := exists_castSucc h4
    have hic : c ≠ i := fun h => ha (h ▸ rfl)
    rw [stepNames_eq_insert]
    refine mem_insert_of_mem (mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ _, hic.symm, ?_⟩, rfl⟩)
    exact (hZmem _).2 ⟨⟨_, (cornerPoint_neighbourSide X₀.quasiRegular hic).trans hc⟩,
      neighbourSide_fst_ne X₀.quasiRegular t' i⟩
  have hcard : (stepNames X₀.tri Z t' c).card = 4 := by
    rw [hnames, card_erase_of_mem (mem_univ _)]
    rfl
  have hctr : stepNames X₀.tri Z t' c = {4} →
      QuantumHyperbolic.point X₀.tri X₀.quasiRegular.1 t' stdSimplex.barycenter = w := fun h => by
    rw [h, card_singleton] at hcard
    omega
  have hL := isLinkFreeStep_linkNames (X := Z) hfree hc
  set S' := S.next hc hxZ hdeg (hw t') hL hctr
  set σ := S.stepSite hc hxZ hdeg (hw t') hL
  set ord' := stepOrd X₀.tri Z t' c
  have hfull : ∀ u, u ∈ insert t' Z ↔ ∃ a, cornerPoint X₀.quasiRegular u a = v := fun u => by
    rw [mem_insert, hZmem]
    by_cases h : u = t'
    · simp only [h, true_or, true_iff]
      exact ⟨c, hc⟩
    · simp [h]
  obtain ⟨g, hgc, hg0, C, hC⟩ := exists_carrying_of_hasLift S'
    (hasLift_next _ hc hxZ hdeg hw hL hctr hS fun u hu => ((hZmem u).1 hu).1) hfull hw hfree
  have hdwr : dw.tet ∉ Set.range σ.tet :=
    IsCopy.notMem_range S hc hxZ hdeg hw hL hdw (by simp)
  have hCe : C.touch e = σ.keptTouch ord' dw hdwr := by
    refine IsCopy.unique (S := S') (e := e) (b := true) ⟨?_, ?_, ?_, ?_⟩
      (IsCopy.keptTouch S hc hxZ hdeg hw hL hctr hdw hdwr)
    · show roleName (S'.role (C.tet e.tet)) = _
      rw [(hC _).1, S'.role_fullTet hfull, dif_pos ((hfull _).2 ⟨e.mid, hev⟩)]
      rfl
    all_goals
      show S'.num (C.tet e.tet) (C.vertex e.tet _) = _
      rw [(hC _).2, (hC _).1]
      exact Equiv.apply_symm_apply _ _
  have hvY : Y.IsFree v := by
    refine Y.isFree_iff_notMem_carrier.2 ⟨⟨S.role.symm (.inl ⟨t', hxZ⟩),
      (S.num (S.role.symm (.inl ⟨t', hxZ⟩))).symm c, ?_⟩,
      hY ▸ (X₀.isFree_iff_notMem_carrier.1 hfree).2⟩
    rw [S.corner_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hc
  have hdwp : dw.point = w := by simpa using hdw.point_eq he
  have hvU : dw.reroute.IsFree v := dw.isFree_reroute_iff.2 ⟨hvY, hdwp ▸ hvw⟩
  set σ' := σ.keptSite dw hdwr
  have hW : σ'.flip ord' = (C.touch e).reroute := by
    rw [hCe]
    exact σ.flip_rerouteSite_kept ord' dw hdwr
  have hvW : ¬ (σ'.flip ord').IsFree v := by
    rw [hW]
    intro h
    obtain ⟨t, a, ha⟩ := ((C.touch e).isFree_reroute_iff.1 h).1.1
    obtain ⟨u, rfl⟩ := (S'.fullTet hfull).surjective t
    rw [S'.corner_eq, S'.roleCorner_fullTet hfull] at ha
    split_ifs at ha with h'
    exacts [hvw ha.symm, h' ha]
  have hc1 : (stepNames X₀.tri Z t' c)ᶜ.card = 1 := by
    rw [card_compl, hcard]
    rfl
  have hadd : (σ'.flip ord').Add ⟨dw.reroute, v, hvU⟩ := by
    refine ⟨_, σ'.backSite ord', σ'.backOrder, hc1, ⟨σ'.carryingBack ord'⟩, ?_⟩
    exact (((σ'.backSite ord').isFree_flip_iff_or_centre σ'.backOrder hc1 v).1
      (((σ'.carryingBack ord').isFree_apply_iff v).1 hvU)).resolve_left hvW
  refine ⟨_, s, ord, c₁, σ'.flip ord', ⟨dw.reroute, v, hvU⟩, by rw [hP, card_singleton],
    hpw.trans hcentre.symm, hflip, hW ▸ ⟨g, hgc, hg0, ⟨C.reroute e⟩⟩, hadd, rfl,
    fun d hdv hdt hne' => ?_⟩
  have hd0 : d.tet ∉ Set.range s.tet :=
    IsCopy.notMem_range S₀ hev (notMem_empty e.tet) hdeg₀ hw hL₀ (isCopy_start d)
      (by simp [hdt, ht'])
  obtain ⟨dv, hdv', hp, ho, hp₁, ho₁, hchain⟩ := hd d hdv (hdt ▸ hxZ) hne' hd0
  refine ⟨hd0, hp₁, ho₁, dw.after dv hp ho, ?_, hchain⟩
  show dv.point = v
  simpa using hdv'.point_eq hdv

end LinkedTriangulation.Touch

end SpineCalculus

end
