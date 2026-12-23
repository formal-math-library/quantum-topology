/-
The sections over a section, under forgetting one of two new points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage

/-!
# Sections under forgetting one of two points

Let `p` forget the last of two new points and `p'` the one before it.  Over the section at the
point `i` under `p'` lie the section at `i` for the last point and the section at `i` under `p`.
On five-pointed spheres the preimages of the section at `0` under `p` and `p'` meet in the curves
whose points `1` and `2` are split off alone.

Route: a stabilisation embeds into the curve, respecting components and special points, so a
sphere tail upstairs is found by following its two marked points.

## Main results

* `mem_range_moduliSection_or`: the preimage of a section.
* `mem_range_oppositeSection`: the common preimage on five-pointed spheres.
* `disjoint_range_moduliSection`: the two lifted sections are disjoint.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n N : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- The special points of a curve. -/
theorem specialPoints_eq (C : StableNodalCurve g n) :
    specialPoints C.nodePairs C.mark = range C.mark ∪ C.branchSet :=
  congrArg (range C.mark ∪ ·) (Set.ext fun _ => mem_branchSet_iff.symm)

/-- The special points are finite. -/
theorem finite_specialPoints (C : StableNodalCurve g n) :
    (specialPoints C.nodePairs C.mark).Finite :=
  specialPoints_eq C ▸ (finite_range _).union (finite_branchSet _)

/-- A component inside a clopen copy has the genus and the chosen points of the original. -/
theorem component_congr {φ : X → Z} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ))
    {S : Set Z} {T : Set X} (hS : φ ⁻¹' S = T) (x : X) :
    Surface.genus (connectedComponent (φ x)) = Surface.genus (connectedComponent x) ∧
      (S ∩ connectedComponent (φ x)).ncard = (T ∩ connectedComponent x).ncard := by
  rw [← image_connectedComponent_eq hφ hc, inter_comm, ← image_inter_preimage, hS,
    ncard_image_of_injective _ hφ.injective, inter_comm]
  exact ⟨(genus_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage _)).symm, rfl⟩

/-- Two marked points and a branch exhaust a component with three special points. -/
theorem eq_or_of_ncard_eq_three (C : StableNodalCurve g n) {x p : C.carrier}
    (hcard : (specialPoints C.nodePairs C.mark ∩ connectedComponent x).ncard = 3) {u v : Fin n}
    (huv : u ≠ v) (hu : C.mark u ∈ connectedComponent x) (hv : C.mark v ∈ connectedComponent x)
    (hp : p ∈ connectedComponent x) (hpb : p ∈ C.branchSet) {w : C.carrier}
    (hw : w ∈ specialPoints C.nodePairs C.mark) (hwx : w ∈ connectedComponent x) :
    w = C.mark u ∨ w = C.mark v ∨ w = p := by
  have hall : ({C.mark u, C.mark v, p} : Set C.carrier) =
      specialPoints C.nodePairs C.mark ∩ connectedComponent x := by
    refine eq_of_subset_of_ncard_le ?_ ?_ ((finite_specialPoints C).inter_of_left _)
    · rintro y (rfl | rfl | rfl)
      exacts [⟨Or.inl ⟨u, rfl⟩, hu⟩, ⟨Or.inl ⟨v, rfl⟩, hv⟩,
        ⟨Or.inr (mem_branchSet_iff.1 hpb), hp⟩]
    · rw [hcard, ncard_insert_of_notMem, ncard_pair]
      · exact fun he => mark_notMem_branchSet C v (he ▸ hpb)
      · rintro (he | he)
        exacts [huv (C.injective_mark he), mark_notMem_branchSet C u (he ▸ hpb)]
  exact hall.symm.subset ⟨hw, hwx⟩

/-- A component with three marked points and a branch has more than three special points. -/
theorem ncard_ne_three (C : StableNodalCurve g n) {x p : C.carrier} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : C.mark u ∈ connectedComponent x)
    (hv : C.mark v ∈ connectedComponent x) (hw : C.mark w ∈ connectedComponent x)
    (hp : p ∈ connectedComponent x) (hpb : p ∈ C.branchSet) :
    (specialPoints C.nodePairs C.mark ∩ connectedComponent x).ncard ≠ 3 := fun hcard => by
  rcases eq_or_of_ncard_eq_three C hcard huv hu hv hp hpb (Or.inl ⟨w, rfl⟩) hw with he | he | he
  exacts [huw (C.injective_mark he).symm, hvw (C.injective_mark he).symm,
    mark_notMem_branchSet C w (he ▸ hpb)]

/-- **A stabilisation inside the curve**: it keeps the special points other than the forgotten
one, and its marked points are the old ones or partners of the contracted component. -/
theorem exists_embedding_of_isStabilisation (h : 2 < 2 * g + n)
    {C' : StableNodalCurve g (n + 1)} {A : StableNodalCurve g n} (hA : C'.IsStabilisation A) :
    ∃ φ : A.carrier → C'.carrier, IsOpenEmbedding φ ∧ IsClosed (range φ) ∧
      φ ⁻¹' (specialPoints C'.nodePairs C'.mark \ {C'.mark (Fin.last n)}) =
        specialPoints A.nodePairs A.mark ∧
      ∀ j, φ (A.mark j) = C'.mark j.castSucc ∨
        (Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0 ∧
          (specialPoints C'.nodePairs C'.mark ∩
            connectedComponent (C'.mark (Fin.last n))).ncard = 3 ∧
          C'.mark j.castSucc ∈ connectedComponent (C'.mark (Fin.last n)) ∧
          ∃ p ∈ connectedComponent (C'.mark (Fin.last n)),
            s(φ (A.mark j), p) ∈ C'.nodePairs) := by
  obtain ⟨φ, -, hφ, ⟨hs, hn, hm⟩ | ⟨P, rfl, hg, hc, hr, hn, hm⟩⟩ := hA
  · refine ⟨φ, hφ, by rw [hs.range_eq]; exact isClosed_univ, ?_, fun j => Or.inl (hm j).symm⟩
    ext x
    simp only [specialPoints_eq, branchSet_eq_image hn, mem_preimage, mem_sdiff, mem_union,
      mem_singleton_iff, hφ.injective.mem_set_image]
    constructor
    · rintro ⟨⟨k, hk⟩ | hx, hne⟩
      · induction k using Fin.lastCases with
        | last => exact absurd hk.symm hne
        | cast k => exact Or.inl ⟨k, hφ.injective ((hm k).symm.trans hk)⟩
      · exact Or.inr hx
    · rintro (⟨k, rfl⟩ | hx)
      · exact ⟨Or.inl ⟨_, hm k⟩,
          fun he => (Fin.castSucc_lt_last k).ne (C'.injective_mark ((hm k).trans he))⟩
      · refine ⟨Or.inr hx, fun he => mark_notMem_branchSet C' (Fin.last n) ?_⟩
        rw [← he, branchSet_eq_image hn]
        exact mem_image_of_mem φ hx
  rw [← specialPoints_eq] at hc
  refine ⟨φ, hφ, by rw [hr, isClosed_compl_iff]; exact (isClopen_component C' _).isOpen, ?_,
    fun j => (hm j).imp And.right fun hj => ⟨hg, hc, hj.1, hj.2⟩⟩
  have hout : ∀ x, φ x ∉ connectedComponent (C'.mark (Fin.last n)) := fun x =>
    (Set.ext_iff.1 hr _).1 (mem_range_self x)
  rw [specialPoints_eq, ncard_special_eq] at hc
  obtain ⟨a, r, hrS, -, har, haP, q, -, hS, hq⟩ :=
    exists_pair_data h hg (show (otherSpecial C').ncard = 2 by omega)
  have hqS : q ∈ otherSpecial C' := by simp [hS]
  have hpS : ∀ {u p}, s(u, p) ∈ C'.nodePairs →
      p ∈ connectedComponent (C'.mark (Fin.last n)) → p = r ∨ p = q := fun hup hp => by
    simpa using hS.subset (⟨Or.inr (mem_branchSet_iff.2 ⟨_, hup, Sym2.mem_mk_right _ _⟩), hp⟩ :
      _ ∈ otherSpecial C')
  rw [specialPoints_eq, specialPoints_eq]
  ext x
  constructor
  · rintro ⟨⟨k, hk⟩ | hx, hne⟩
    · induction k using Fin.lastCases with
      | last => exact absurd hk.symm hne
      | cast k =>
        obtain ⟨-, hk'⟩ | ⟨hkP, -⟩ := hm k
        · exact Or.inl ⟨k, hφ.injective (hk'.trans hk)⟩
        · exact absurd (hk ▸ hkP) (hout x)
    · obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
      by_cases hzP : ∀ p ∈ z, p ∉ connectedComponent (C'.mark (Fin.last n))
      · obtain ⟨w, hw, rfl⟩ : z ∈ Sym2.map φ '' A.nodePairs := hn ▸ Or.inl ⟨hz, hzP⟩
        obtain ⟨x', hx', he⟩ := Sym2.mem_map.1 hxz
        exact Or.inr (mem_branchSet_iff.2 ⟨w, hw, hφ.injective he ▸ hx'⟩)
      push Not at hzP
      obtain ⟨p, hpz, hpP⟩ := hzP
      obtain rfl : z = s(φ x, p) :=
        (Sym2.mem_and_mem_iff fun he : φ x = p => hout x (he ▸ hpP)).1 ⟨hxz, hpz⟩
      rcases hq with ⟨j, rfl⟩ | ⟨-, b, hbq, -, hbP⟩
      · obtain rfl : p = r := (hpS hz hpP).resolve_right fun he => mark_notMem_branchSet C' _
          (he ▸ mem_branchSet_iff.2 ⟨_, hz, hpz⟩)
        obtain ⟨hjP, -⟩ | ⟨-, p', hp', hjp⟩ := hm j
        · exact absurd hqS.2 hjP
        obtain rfl : p' = p := (hpS hjp hp').resolve_right fun he => mark_notMem_branchSet C' _
          (he ▸ mem_branchSet_iff.2 ⟨_, hjp, Sym2.mem_mk_right _ _⟩)
        exact Or.inl ⟨j, hφ.injective (eq_of_pairs hjp hz)⟩
      · obtain ⟨w, hw, hwe⟩ : s(a, b) ∈ Sym2.map φ '' A.nodePairs := by
          rw [hn]
          refine Or.inr ⟨a, b, r, q, hrS.2, hqS.2, ?_, haP, hbP, har, hbq, rfl⟩
          rintro rfl
          rw [hS, pair_eq_singleton, ncard_singleton] at hc
          omega
        have hxab : φ x ∈ s(a, b) := by
          rcases hpS hz hpP with rfl | rfl
          · exact eq_of_pairs hz har ▸ Sym2.mem_mk_left _ _
          · exact eq_of_pairs hz hbq ▸ Sym2.mem_mk_right _ _
        rw [← hwe] at hxab
        obtain ⟨x', hx', he⟩ := Sym2.mem_map.1 hxab
        exact Or.inr (mem_branchSet_iff.2 ⟨w, hw, hφ.injective he ▸ hx'⟩)
  · rintro (⟨k, rfl⟩ | hx)
    · obtain ⟨-, hk⟩ | ⟨-, p, -, hkp⟩ := hm k
      · exact ⟨Or.inl ⟨_, hk.symm⟩,
          fun he => (Fin.castSucc_lt_last k).ne (C'.injective_mark (hk.symm.trans he))⟩
      · have hb := mem_branchSet_iff.2 ⟨_, hkp, Sym2.mem_mk_left _ _⟩
        exact ⟨Or.inr hb, fun he => mark_notMem_branchSet C' _ (he ▸ hb)⟩
    · obtain ⟨w, hw, hxw⟩ := mem_branchSet_iff.1 hx
      suffices hb : φ x ∈ C'.branchSet from
        ⟨Or.inr hb, fun he => mark_notMem_branchSet C' _ (he ▸ hb)⟩
      have hxz : φ x ∈ Sym2.map φ w := Sym2.mem_map.2 ⟨x, hxw, rfl⟩
      rcases hn.subset (mem_image_of_mem _ hw) with
        ⟨hz, -⟩ | ⟨u, v, p, p', -, -, -, -, -, hup, hvp, he⟩
      · exact mem_branchSet_iff.2 ⟨_, hz, hxz⟩
      · rcases Sym2.mem_iff.1 (he ▸ hxz) with he' | he' <;> rw [he']
        exacts [mem_branchSet_iff.2 ⟨_, hup, Sym2.mem_mk_left _ _⟩,
          mem_branchSet_iff.2 ⟨_, hvp, Sym2.mem_mk_left _ _⟩]

/-- The same inside a presentation. -/
theorem exists_embedding_forgetClass [ChartedSpace ℂ X] [RiemannSurface X] (h : 2 < 2 * g + n)
    {C' : StableNodalCurve g (n + 1)} {P : Set (Sym2 X)} {m : Fin (n + 1) → X}
    (hC : IsPresented C' P m) :
    ∃ (A : StableNodalCurve g n) (φ : A.carrier → X), forgetClass h (.mk C') = .mk A ∧
      IsOpenEmbedding φ ∧ IsClosed (range φ) ∧
      φ ⁻¹' (specialPoints P m \ {m (Fin.last n)}) = specialPoints A.nodePairs A.mark ∧
      ∀ j, φ (A.mark j) = m j.castSucc ∨
        (Surface.genus (connectedComponent (m (Fin.last n))) = 0 ∧
          (specialPoints P m ∩ connectedComponent (m (Fin.last n))).ncard = 3 ∧
          m j.castSucc ∈ connectedComponent (m (Fin.last n)) ∧
          ∃ p ∈ connectedComponent (m (Fin.last n)), s(φ (A.mark j), p) ∈ P) := by
  obtain ⟨A, hA⟩ := exists_isStabilisation h C'
  obtain ⟨φ, hφ, hc, hS, hm⟩ := exists_embedding_of_isStabilisation h hA
  obtain ⟨e, he, hme⟩ := hC
  have hE : IsOpenEmbedding e.toEquiv := (biholHomeomorph e).isOpenEmbedding
  have hEc : IsClosed (range e.toEquiv) := by
    rw [e.toEquiv.surjective.range_eq]
    exact isClosed_univ
  have hES : e.toEquiv ⁻¹' specialPoints C'.nodePairs C'.mark = specialPoints P m := by
    rw [show C'.mark = e.toEquiv ∘ m from funext hme, ← he]
    ext x
    simp only [specialPoints, mem_preimage, mem_union, mem_range, comp_apply, mem_ofPred_eq,
      mem_image, e.toEquiv.apply_eq_iff_eq, exists_exists_and_eq_and, Sym2.mem_map,
      exists_eq_right]
  refine ⟨A, e.toEquiv.symm ∘ φ, forgetClass_eq h hA,
    (biholHomeomorph e).symm.isOpenEmbedding.comp hφ, ?_, ?_, fun j => ?_⟩
  · rw [range_comp]
    exact (biholHomeomorph e).symm.isClosed_image.2 hc
  · rw [← hS, ← hES, preimage_comp, preimage_sdiff]
    ext x
    simp [hme, Equiv.symm_apply_eq]
  · rcases hm j with hj | ⟨hg, hcard, hjK, p, hp, hjp⟩
    · exact Or.inl (e.toEquiv.injective ((e.toEquiv.apply_symm_apply _).trans (hj.trans (hme _))))
    rw [hme] at hg hcard hjK hp
    obtain ⟨k₁, k₂⟩ := component_congr hE hEc hES (m (Fin.last n))
    rw [k₁] at hg
    rw [k₂] at hcard
    rw [← image_connectedComponent_eq hE hEc] at hjK hp
    rw [hme, e.toEquiv.injective.mem_set_image] at hjK
    obtain ⟨p, hp', rfl⟩ := hp
    refine Or.inr ⟨hg, hcard, hjK, p, hp', (Sym2.map.injective e.toEquiv.injective).mem_set_image.1
      ?_⟩
    rwa [he, Sym2.map_mk, comp_apply, e.toEquiv.apply_symm_apply]

/-- **The preimage of a section**: over the section at `i` under forgetting the point before
the last lie the section at `i` and the section under forgetting the last point. -/
theorem mem_range_moduliSection_or {m : ℕ} (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (y : StableNodalCurve.Moduli g (m + 3))
    (hy : forgetClass (show 2 < 2 * g + (m + 2) by omega)
      (relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) y) ∈
        range (moduliSection g i q)) :
    y ∈ range (moduliSection g i.castSucc q) ∨
      forgetClass (show 2 < 2 * g + (m + 2) by omega) y ∈ range (moduliSection g i q) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq y
  set σ := Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) with hσ
  obtain ⟨C', hC', hP⟩ := exists_presented_relabelMap (isPresented_self C) σ
  obtain ⟨A, φ, hA, hφ, hφc, hφS, hφm⟩ :=
    exists_embedding_forgetClass (show 2 < 2 * g + (m + 2) by omega) hP
  obtain ⟨D, ψ, hD, hψ, hψc, hψS, hψm⟩ :=
    exists_embedding_forgetClass (show 2 < 2 * g + (m + 2) by omega) (isPresented_self C)
  have hlast : σ.symm (Fin.last (m + 2)) = (Fin.last (m + 1)).castSucc := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hbefore : σ.symm (Fin.last (m + 1)).castSucc = Fin.last (m + 2) := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_left]
  have hia : i.castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc :=
    (Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne
  have hib : i.castSucc.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
  have hab : (Fin.last (m + 1)).castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
  have hi : σ.symm i.castSucc.castSucc = i.castSucc.castSucc := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [specialPoints_comp_equiv C.nodePairs C.mark σ.symm, hlast] at hφS
  simp only [specialPoints_comp_equiv C.nodePairs C.mark σ.symm, hlast] at hφm
  rw [hC', hA, mk_mem_range_moduliSection_iff h] at hy
  rw [hD, mk_mem_range_moduliSection_iff h, mk_mem_range_moduliSection_iff (by omega)]
  obtain ⟨hiK, hgK, hK⟩ := hy
  set S := specialPoints C.nodePairs C.mark
  set a := C.mark (Fin.last (m + 1)).castSucc
  set b := C.mark (Fin.last (m + 2))
  have hSf : S.Finite := finite_specialPoints C
  have haS : a ∈ S := Or.inl ⟨_, rfl⟩
  have hbS : b ∈ S := Or.inl ⟨_, rfl⟩
  -- the tail, seen in the curve
  obtain ⟨hg', hK'⟩ := component_congr hφ hφc hφS (A.mark (Fin.last (m + 1)))
  rw [hgK] at hg'
  rw [hK] at hK'
  have hiK' : φ (A.mark i.castSucc) ∈ connectedComponent (φ (A.mark (Fin.last (m + 1)))) :=
    image_connectedComponent_eq hφ hφc _ ▸ mem_image_of_mem φ hiK
  have hdiff : ∀ (u : C.carrier) (K : Set C.carrier), u ∈ S → u ∈ K →
      ((S \ {u}) ∩ K).ncard + 1 = (S ∩ K).ncard := fun u K hu huK => by
    rw [← inter_sdiff_right_comm, ncard_sdiff_singleton_add_one (s := S ∩ K) ⟨hu, huK⟩
      (hSf.inter_of_left K)]
  have hsame : ∀ (u : C.carrier) (K : Set C.carrier), u ∉ K → (S \ {u}) ∩ K = S ∩ K :=
    fun u K huK => by
      rw [← inter_sdiff_right_comm, sdiff_singleton_eq_self fun hu => huK hu.2]
  -- a sphere upstairs gives a tail when the last point is forgotten
  suffices key : HasSphereTail C.nodePairs C.mark i.castSucc.castSucc (Fin.last (m + 2)) ∨
      ∃ w, ψ (D.mark (Fin.last (m + 1))) = w ∧ ψ (D.mark i.castSucc) ∈ connectedComponent w ∧
        Surface.genus (connectedComponent w) = 0 ∧
        ((S \ {b}) ∩ connectedComponent w).ncard = 3 by
    refine key.imp_right ?_
    rintro ⟨w, rfl, hw, hgw, hcw⟩
    obtain ⟨k₁, k₂⟩ := component_congr hψ hψc hψS (D.mark (Fin.last (m + 1)))
    rw [← image_connectedComponent_eq hψ hψc, hψ.injective.mem_set_image] at hw
    exact ⟨hw, k₁ ▸ hgw, k₂ ▸ hcw⟩
  have hF : C.mark i.castSucc.castSucc ∈ connectedComponent a →
      Surface.genus (connectedComponent a) = 0 →
      ((S \ {b}) ∩ connectedComponent a).ncard = 3 →
      ∃ w, ψ (D.mark (Fin.last (m + 1))) = w ∧ ψ (D.mark i.castSucc) ∈ connectedComponent w ∧
        Surface.genus (connectedComponent w) = 0 ∧
        ((S \ {b}) ∩ connectedComponent w).ncard = 3 := fun hia' hga hca => by
    have hno : ∀ u ∈ connectedComponent a, u ∈ connectedComponent b →
        (S ∩ connectedComponent b).ncard ≠ 3 := fun u hua hub h3 => by
      rw [connectedComponent_eq hua, ← connectedComponent_eq hub] at hca
      have := hdiff b _ hbS (mem_connectedComponent (x := b))
      omega
    refine ⟨a, ?_, ?_, hga, hca⟩
    · exact (hψm _).resolve_right fun ⟨_, h3, hu, _⟩ => hno _ mem_connectedComponent hu h3
    · rw [(hψm i.castSucc).resolve_right fun ⟨_, h3, hu, _⟩ => hno _ hia' hu h3]
      exact hia'
  rcases hφm i.castSucc with hi₁ | ⟨hga, hca, hiP, p, hpP, hp⟩
  swap
  · rw [hi] at hiP
    rw [hlast] at hga
    refine Or.inr (hF hiP hga ?_)
    rw [hsame b _ fun hbP => ncard_ne_three C hia hib hab hiP mem_connectedComponent hbP hpP
      (mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_right _ _⟩) hca]
    exact hca
  rw [hi₁, hi] at hiK'
  rcases hφm (Fin.last (m + 1)) with hb₁ | ⟨hga, hca, hbP, p, hpP, hp⟩
  · rw [hb₁, hbefore] at hiK' hK' hg'
    by_cases haK : a ∈ connectedComponent b
    · rw [connectedComponent_eq haK] at hiK' hg' hK'
      have hbK : b ∈ connectedComponent a :=
        (connectedComponent_eq haK) ▸ mem_connectedComponent
      refine Or.inr (hF hiK' hg' ?_)
      have h1 := hdiff a _ haS (mem_connectedComponent (x := a))
      have h2 := hdiff b _ hbS hbK
      omega
    · rw [hsame a _ haK] at hK'
      exact Or.inl ⟨hiK', hg', hK'⟩
  rw [hbefore] at hbP
  rw [hlast] at hga
  change Surface.genus (connectedComponent a) = 0 at hga
  set K := connectedComponent (φ (A.mark (Fin.last (m + 1))))
  have haK : a ∉ K := fun haK => by
    have hca' : (S ∩ K).ncard = 3 := by
      rw [show K = connectedComponent a from connectedComponent_eq haK]
      exact hca
    have := hdiff a K haS haK
    omega
  have hbK : b ∉ K := fun hbK => haK <| by
    rw [show K = connectedComponent b from connectedComponent_eq hbK,
      ← connectedComponent_eq hbP]
    exact mem_connectedComponent
  rw [hsame a K haK, ← hsame b K hbK] at hK'
  have hi₂ : ψ (D.mark i.castSucc) = C.mark i.castSucc.castSucc :=
    (hψm _).resolve_right fun ⟨_, _, hu, _⟩ => hbK <| by
      rw [show K = connectedComponent b from (connectedComponent_eq hiK').trans
        (connectedComponent_eq hu).symm]
      exact mem_connectedComponent
  rcases hψm (Fin.last (m + 1)) with ha₂ | ⟨-, -, -, p', hp', hp''⟩
  · exfalso
    obtain ⟨k₁, k₂⟩ := component_congr hψ hψc hψS (D.mark (Fin.last (m + 1)))
    have h3 := three_le_genus_add_ncard D (D.mark (Fin.last (m + 1)))
    rw [← specialPoints_eq, ← k₁, ← k₂, ha₂] at h3
    change 3 ≤ 2 * Surface.genus (connectedComponent a) +
      ((S \ {b}) ∩ connectedComponent a).ncard at h3
    have := hdiff b _ hbS hbP
    omega
  rw [← connectedComponent_eq hbP] at hp'
  have hp'b : p' ∈ C.branchSet := mem_branchSet_iff.2 ⟨_, hp'', Sym2.mem_mk_right _ _⟩
  obtain rfl : p' = p := by
    rcases eq_or_of_ncard_eq_three C hca hab mem_connectedComponent hbP hpP
      (mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_right _ _⟩)
      (Or.inr (mem_branchSet_iff.1 hp'b)) hp' with he | he | he
    exacts [absurd (he ▸ hp'b) (mark_notMem_branchSet C _),
      absurd (he ▸ hp'b) (mark_notMem_branchSet C _), he]
  exact Or.inr ⟨_, eq_of_pairs hp'' hp, hi₂ ▸ hiK', hg', hK'⟩

/-- On a four-pointed sphere with the points `0` and `3` on a tail, so are `1` and `2`. -/
theorem hasSphereTail_one_two {C : StableNodalCurve 0 4} {q : StableNodalCurve.Moduli 0 3}
    (hC : .mk C ∈ range (moduliSection 0 (0 : Fin 3) q)) :
    HasSphereTail C.nodePairs C.mark 1 2 ∧ C.mark 3 ∉ connectedComponent (C.mark 2) := by
  obtain ⟨S, hS, hSc, hS0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  obtain rfl := Subsingleton.elim q (.mk S)
  obtain ⟨x, hx⟩ := hC
  obtain rfl := Subsingleton.elim x (.mk S)
  obtain ⟨D, hD, hP⟩ :=
    exists_presented_moduliSection (isPresented_self S) (isPresented_self S) (0 : Fin 3)
  have hP' := hP.of_mk_eq (hD.symm.trans hx)
  refine ⟨(hasSphereTail_iff_of_isPresented hP').2 ((hasSphereTail_iff
    (φ := (Sum.inl : S.carrier → S.carrier ⊕ S.carrier)) (P := S.nodePairs) (m := S.mark)
    (i := 1) (j := 2) IsOpenEmbedding.inl isClosed_range_inl rfl rfl ?_).2 ⟨?_, ?_, ?_⟩), ?_⟩
  · ext y
    simp only [specialPoints, mem_preimage, mem_union, mem_range, mem_ofPred_eq, hS]
    constructor
    · rintro (⟨k, hk⟩ | ⟨z, (⟨w, hw, -⟩ | ⟨w, hw, -⟩) | rfl, hy⟩)
      · fin_cases k
        exacts [absurd hk Sum.inr_ne_inl, Or.inl ⟨1, Sum.inl_injective hk⟩,
          Or.inl ⟨2, Sum.inl_injective hk⟩, absurd hk Sum.inr_ne_inl]
      · exact hw.elim
      · exact hw.elim
      · rcases Sym2.mem_iff.1 hy with hy | hy
        exacts [Or.inl ⟨0, (Sum.inl_injective hy).symm⟩, absurd hy Sum.inl_ne_inr]
    · rintro (⟨k, rfl⟩ | ⟨z, hz, -⟩)
      · fin_cases k
        exacts [Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩]
      · exact hz.elim
  · rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  · rw [PreconnectedSpace.connectedComponent_eq_univ,
      genus_eq_of_homeomorph (Homeomorph.Set.univ _), hS0]
  · rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, specialPoints, hS]
    simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty]
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective S.injective_mark, Nat.card_fin]
  · obtain ⟨e, -, hme⟩ := hP'
    rw [hme, hme, ← image_connectedComponent_eq
        (show IsOpenEmbedding e.toEquiv from (biholHomeomorph e).isOpenEmbedding)
        (by rw [e.toEquiv.surjective.range_eq]; exact isClosed_univ)]
    rintro ⟨z, hz, hz'⟩
    rw [show update (Fin.snoc (fun j => Sum.inl (S.mark j)) (Sum.inr (S.mark 1)) :
        Fin 4 → S.carrier ⊕ S.carrier) (Fin.castSucc 0) (Sum.inr (S.mark 0)) 2 =
      Sum.inl (S.mark 2) from rfl, ← image_connectedComponent_eq IsOpenEmbedding.inl
      isClosed_range_inl] at hz
    obtain ⟨z, -, rfl⟩ := hz
    exact absurd (e.toEquiv.injective hz') Sum.inl_ne_inr

/-- **The common preimage on five-pointed spheres**: the points `1` and `2` are split off. -/
theorem mem_range_oppositeSection (q : StableNodalCurve.Moduli 0 3)
    (y : StableNodalCurve.Moduli 0 5)
    (hp : forgetClass (show 2 < 2 * 0 + 4 by omega) y ∈ range (moduliSection 0 (0 : Fin 3) q))
    (hp' : forgetClass (show 2 < 2 * 0 + 4 by omega)
      (relabelMap 0 (Equiv.swap (Fin.last 3).castSucc (Fin.last 4)) y) ∈
        range (moduliSection 0 (0 : Fin 3) q)) :
    y ∈ range fun x =>
      relabelMap 0 (Equiv.swap (2 : Fin 5) 4) (moduliSection 0 (1 : Fin 4) q x) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq y
  obtain ⟨C', hC', hP⟩ := exists_presented_relabelMap (isPresented_self C)
    (Equiv.swap (Fin.last 3).castSucc (Fin.last 4))
  obtain ⟨A, φ, hA, hφ, hφc, hφS, hφm⟩ :=
    exists_embedding_forgetClass (show 2 < 2 * 0 + 4 by omega) hP
  obtain ⟨D, ψ, hD, hψ, hψc, hψS, hψm⟩ :=
    exists_embedding_forgetClass (show 2 < 2 * 0 + 4 by omega) (isPresented_self C)
  rw [hD] at hp
  rw [hC', hA] at hp'
  obtain ⟨hD12, hD3⟩ := hasSphereTail_one_two hp
  obtain ⟨⟨hA12, hgA, hcA⟩, -⟩ := hasSphereTail_one_two hp'
  rw [specialPoints_comp_equiv C.nodePairs C.mark] at hφS
  have hs : ∀ k : Fin 5, (Equiv.swap (Fin.last 3).castSucc (Fin.last 4)).symm k =
      Equiv.swap (3 : Fin 5) 4 k := fun _ => rfl
  simp only [hs] at hφS hφm
  have key : HasSphereTail C.nodePairs C.mark 1 2 ∨
      C.mark 3 ∈ connectedComponent (C.mark 1) ∨ C.mark 3 ∈ connectedComponent (C.mark 2) := by
    rcases hφm 1 with h₁ | ⟨-, -, hK, -⟩
    swap
    · exact Or.inr (Or.inl (connectedComponent_eq hK ▸ mem_connectedComponent))
    rcases hφm 2 with h₂ | ⟨-, -, hK, -⟩
    swap
    · exact Or.inr (Or.inr (connectedComponent_eq hK ▸ mem_connectedComponent))
    obtain ⟨k₁, k₂⟩ := component_congr hφ hφc hφS (A.mark 2)
    rw [h₂, hgA] at k₁
    rw [h₂, hcA] at k₂
    have h12 := image_connectedComponent_eq hφ hφc (A.mark 2) ▸ mem_image_of_mem φ hA12
    rw [h₁, h₂] at h12
    by_cases h3 : C.mark 3 ∈ connectedComponent (C.mark 2)
    · exact Or.inr (Or.inr h3)
    refine Or.inl ⟨h12, k₁, ?_⟩
    rw [← k₂, ← inter_sdiff_right_comm]
    exact congrArg ncard (sdiff_singleton_eq_self fun he => h3 he.2).symm
  have hfalse : ∀ j : Fin 4, j ≠ 3 → D.mark j ∈ connectedComponent (D.mark 2) →
      C.mark 3 ∉ connectedComponent (C.mark j.castSucc) := fun j hj hjD h3 => by
    have hbad : ∀ u, u ∈ connectedComponent (C.mark j.castSucc) →
        u ∈ connectedComponent (C.mark (Fin.last 4)) → ∀ p ∈
          connectedComponent (C.mark (Fin.last 4)), p ∈ C.branchSet →
        (specialPoints C.nodePairs C.mark ∩
          connectedComponent (C.mark (Fin.last 4))).ncard ≠ 3 := fun u hu hu' p hp hpb => by
      have he : connectedComponent (C.mark (Fin.last 4)) =
          connectedComponent (C.mark j.castSucc) :=
        (connectedComponent_eq hu').trans (connectedComponent_eq hu).symm
      exact ncard_ne_three C (u := j.castSucc) (v := 3) (w := Fin.last 4)
        ((Fin.castSucc_injective _).ne hj) (Fin.castSucc_lt_last j).ne (by decide)
        (he ▸ mem_connectedComponent) (he ▸ h3) mem_connectedComponent hp hpb
    rcases hψm j with hj₁ | ⟨-, hc, hjb, p, hp, hjp⟩
    swap
    · exact hbad _ mem_connectedComponent hjb p hp
        (mem_branchSet_iff.2 ⟨_, hjp, Sym2.mem_mk_right _ _⟩) hc
    rcases hψm 3 with h₃ | ⟨-, hc, h3b, p, hp, h3p⟩
    swap
    · exact hbad _ h3 h3b p hp (mem_branchSet_iff.2 ⟨_, h3p, Sym2.mem_mk_right _ _⟩) hc
    rw [show C.mark 3 = ψ (D.mark 3) from h₃.symm, ← hj₁, ← image_connectedComponent_eq hψ hψc,
      hψ.injective.mem_set_image, ← connectedComponent_eq hjD] at h3
    exact hD3 h3
  obtain ⟨C₂, hC₂, hP₂⟩ := exists_presented_relabelMap (isPresented_self C)
    (Equiv.swap (2 : Fin 5) 4)
  rcases key with hC12 | h3 | h3
  rotate_left
  · exact absurd h3 (hfalse 1 (by decide) hD12.1)
  · exact absurd h3 (hfalse 2 (by decide) mem_connectedComponent)
  have hmem : .mk C₂ ∈ range (moduliSection 0 (1 : Fin 4) q) := by
    rw [mk_mem_range_moduliSection_iff (by omega), hasSphereTail_iff_of_isPresented hP₂]
    rw [HasSphereTail, specialPoints_comp_equiv C.nodePairs C.mark,
      show (Equiv.swap (2 : Fin 5) 4).symm (Fin.last 4) = 2 by decide,
      show (Equiv.swap (2 : Fin 5) 4).symm (Fin.castSucc (1 : Fin 4)) = 1 by decide]
    exact hC12
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  obtain ⟨C₃, hC₃, hP₃⟩ := exists_presented_relabelMap hP₂ (Equiv.swap (2 : Fin 5) 4)
  simp only [hx, hC₃]
  exact hP₃.mk_eq (isPresented_self C) rfl fun k => by simp

/-- The two lifted sections are disjoint. -/
theorem disjoint_range_moduliSection {m : ℕ} (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) :
    Disjoint (range (moduliSection g i.castSucc q)) (range fun x =>
      relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
        (moduliSection g i.castSucc q x)) := by
  rw [disjoint_left]
  rintro y hy ⟨x, rfl⟩
  obtain ⟨C, hC⟩ := exists_mk_eq (moduliSection g i.castSucc q x)
  obtain ⟨C', hC', hP⟩ := exists_presented_relabelMap (isPresented_self C)
    (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
  simp only [← hC, hC', mk_mem_range_moduliSection_iff (show 2 < 2 * g + (m + 1 + 1) by omega),
    hasSphereTail_iff_of_isPresented hP] at hy
  obtain ⟨hi, hg, hc⟩ :=
    (mk_mem_range_moduliSection_iff (show 2 < 2 * g + (m + 1 + 1) by omega) _ q C).1
      ⟨x, hC.symm⟩
  have hia : i.castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc :=
    (Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne
  have hib : i.castSucc.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
  have hi' := hy.1
  simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_right] at hi'
  have ha : C.mark (Fin.last (m + 1)).castSucc ∈
      connectedComponent (C.mark (Fin.last (m + 2))) := by
    rw [connectedComponent_eq hi, ← connectedComponent_eq hi']
    exact mem_connectedComponent
  -- the component has no branch, so it is the whole curve
  obtain ⟨hgen, hu⟩ := genus_eq_of_component_closed C (x := C.mark (Fin.last (m + 2)))
    fun z hz p hpz hpK => absurd hc (ncard_ne_three C hia hib
      (Fin.castSucc_lt_last _).ne hi ha mem_connectedComponent hpK
      (mem_branchSet_iff.2 ⟨z, hz, hpz⟩))
  rw [hu, inter_univ] at hc
  have hle : (range C.mark).ncard ≤ 3 :=
    hc ▸ ncard_le_ncard subset_union_left (finite_specialPoints C)
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective C.injective_mark, Nat.card_fin] at hle
  have hnodes : C.nodes = 0 := by
    rw [← ncard_nodePairs C, ncard_eq_zero (s := C.nodePairs) (finite_range _),
      eq_empty_iff_forall_notMem]
    intro z hz
    induction z using Sym2.ind with
    | h u v =>
      rw [← inter_univ (specialPoints C.nodePairs C.mark), ← hu] at hc
      exact ncard_ne_three C hia hib (Fin.castSucc_lt_last _).ne hi ha mem_connectedComponent
        (hu ▸ mem_univ u) (mem_branchSet_iff.2 ⟨_, hz, Sym2.mem_mk_left _ _⟩) hc
  have hg' : Surface.genus (connectedComponent (C.mark (Fin.last (m + 2)))) = 0 := hg
  omega

end StableMappingClass.Recon
