/-
Transports extend over a cell.
-/
import Canon.Lemmas.Topology.CompactTransport
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compactly continuous transports and attaching a cell

Let `p : E → B` be a map to a Hausdorff space and let `χ : D → B` attach a compact cell with
boundary `d` and centre `b` to a closed set `S`.  If the pullback of `p` to the cell has
transports, and every point of `S` has an open set whose trace on `S` has a transport, the same
holds for `S` with the cell: the new points of a neighbourhood are pushed radially to the
boundary, transported in `S` and pushed back.

## Main results

* `Topology.exists_hasCompactTransport_union_cell`: the step over one cell.
-/

open Set Function

namespace Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A map on a compact Hausdorff space is continuous on the image of a compact space when it is
after composition. -/
theorem continuousOn_range_of_comp {Z K : Type*} {X : Type*} [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] {f : Z → X} (π : C(K, Z))
    (h : Continuous (f ∘ π)) : ContinuousOn f (range π) := by
  have hq : IsQuotientMap (rangeFactorization π) :=
    ((π.continuous.rangeFactorization).isClosedMap).isQuotientMap π.continuous.rangeFactorization
      rangeFactorization_surjective
  exact continuousOn_iff_continuous_domRestrict.2 (hq.continuous_iff.2 h)

variable [T2Space B] {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]

/-- If the points of a closed set have open neighbourhoods with transports on their traces, and
the pullback to an attached cell has a transport, then the points of the union have such
neighbourhoods. -/
theorem exists_hasCompactTransport_union_cell (p : C(E, B)) (χ : C(D, B)) {d : Set D}
    {b : D} (hb : b ∉ d) {r : D → D} (hr : ContinuousOn r {b}ᶜ) (hrd : ∀ t ≠ b, r t ∈ d)
    (hrid : ∀ t ∈ d, r t = t) {S : Set B} (hS : IsClosed S) (hdS : ∀ t ∈ d, χ t ∈ S)
    (hint : ∀ t ∉ d, χ t ∉ S) (hinj : ∀ t ∉ d, ∀ t', χ t' = χ t → t' = t)
    {κ : D → D → E → E} (hκp : ∀ t' t e, p e = χ t → p (κ t' t e) = χ t')
    (hκid : ∀ t e, p e = χ t → κ t t e = e)
    (hκκ : ∀ t'' t' t e, p e = χ t → κ t'' t' (κ t' t e) = κ t'' t e)
    (hκc : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (t' t : C(Z, D))
      (e : C(Z, E)), (∀ z, p (e z) = χ (t z)) → Continuous fun z => κ (t' z) (t z) (e z))
    (h : ∀ x ∈ S, ∃ V : Set B, IsOpen V ∧ x ∈ V ∧ HasCompactTransport p (V ∩ S)) :
    ∀ x ∈ S ∪ range χ,
      ∃ V : Set B, IsOpen V ∧ x ∈ V ∧ HasCompactTransport p (V ∩ (S ∪ range χ)) := by
  classical
  have : Nonempty D := ⟨b⟩
  set sel : B → D := invFun χ with hsel
  have hsel1 : ∀ y ∈ range χ, χ (sel y) = y := fun y hy => invFun_eq hy
  have hsel2 : ∀ t, χ t ∉ S → sel (χ t) = t := fun t ht =>
    hinj t (fun hd => ht (hdS t hd)) _ (hsel1 _ (mem_range_self t))
  intro x hx
  by_cases hxS : x ∈ S
  · obtain ⟨V, hVo, hxV, τ, hτp, hτid, hτc⟩ := h x hxS
    set T : Set D := ({b}ᶜ ∩ (fun t => χ (r t)) ⁻¹' V)ᶜ with hT
    have hTc : IsClosed T :=
      ((χ.continuous.comp_continuousOn hr).isOpen_inter_preimage isOpen_compl_singleton
        hVo).isClosed_compl
    set V' : Set B := (χ '' T)ᶜ ∩ (S ∩ Vᶜ)ᶜ with hV'
    have hV'o : IsOpen V' := (hTc.isCompact.image χ.continuous).isClosed.isOpen_compl.inter
      (hS.inter hVo.isClosed_compl).isOpen_compl
    have hxV' : x ∈ V' := by
      refine ⟨?_, fun h => h.2 hxV⟩
      rintro ⟨t, ht, rfl⟩
      have htd : t ∈ d := by_contra fun hd => hint t hd hxS
      refine ht ⟨fun htb => hb (htb ▸ htd), ?_⟩
      rwa [mem_preimage, hrid t htd]
    have hgood : ∀ t, χ t ∈ V' → t ≠ b ∧ χ (r t) ∈ V ∩ S := fun t ht => by
      have h1 : t ∈ {b}ᶜ ∩ (fun t => χ (r t)) ⁻¹' V :=
        by_contra fun hc => ht.1 ⟨t, hc, rfl⟩
      exact ⟨h1.1, h1.2, hdS _ (hrd t h1.1)⟩
    have hbd : ∀ t, χ t ∈ S → r t = t := fun t ht => hrid t (by_contra fun hd => hint t hd ht)
    refine ⟨V', hV'o, hxV', ?_⟩
    set U := V' ∩ (S ∪ range χ) with hU
    set rB : B → B := fun y => if y ∈ S then y else χ (r (sel y)) with hrB
    have hrBχ : ∀ t, rB (χ t) = χ (r t) := fun t => by
      by_cases ht : χ t ∈ S
      · simp [hrB, ht, hbd t ht]
      · simp [hrB, ht, hsel2 t ht]
    have hrBU : ∀ y ∈ U, rB y ∈ V ∩ S := by
      rintro y ⟨hyV, hyS | ⟨t, rfl⟩⟩
      · exact ⟨by simpa [hrB, hyS] using by_contra fun hc => hyV.2 ⟨hyS, hc⟩, by simp [hrB, hyS]⟩
      · rw [hrBχ]; exact (hgood t hyV).2
    set down : E → E := fun e =>
      if p e ∈ S then e else κ (r (sel (p e))) (sel (p e)) e with hdown
    have hdownχ : ∀ t e, p e = χ t → down e = κ (r t) t e := fun t e he => by
      by_cases ht : χ t ∈ S
      · simp [hdown, he, ht, hbd t ht, hκid t e he]
      · simp [hdown, he, ht, hsel2 t ht]
    have hdownp : ∀ e, p e ∈ U → p (down e) = rB (p e) := by
      intro e he
      rcases he.2 with hS' | ⟨t, ht⟩
      · simp [hdown, hrB, hS']
      · rw [hdownχ t e ht.symm, hκp _ _ _ ht.symm, ← ht, hrBχ]
    set up : B → E → E := fun u e =>
      if u ∈ S then e else κ (sel u) (r (sel u)) e with hup
    have hupχ : ∀ t e, p e = χ (r t) → up (χ t) e = κ t (r t) e := fun t e he => by
      by_cases ht : χ t ∈ S
      · rw [hbd t ht] at he ⊢
        simp [hup, ht, hκid t e he]
      · simp [hup, ht, hsel2 t ht]
    refine ⟨fun u e => up u (τ (rB u) (down e)), fun u hu e he => ?_, fun e he => ?_, ?_⟩
    · have h1 : p (τ (rB u) (down e)) = rB u :=
        hτp _ (hrBU u hu) _ (by rw [hdownp e he]; exact hrBU _ he)
      rcases hu.2 with hS' | ⟨t, rfl⟩
      · simpa [hup, hS', hrB] using h1
      · rw [hrBχ] at h1
        dsimp only
        rw [hrBχ, hupχ t _ h1]
        exact hκp _ _ _ h1
    · have h1 : τ (rB (p e)) (down e) = down e := by
        rw [← hdownp e he]
        exact hτid _ (by rw [hdownp e he]; exact hrBU _ he)
      dsimp only
      rw [h1]
      rcases he.2 with hS' | ⟨t, ht⟩
      · simp [hup, hdown, hS']
      · have h2 : p (down e) = χ (r t) := by rw [hdownp e he, ← ht, hrBχ]
        rw [← ht, hupχ t _ h2, hdownχ t e ht.symm, hκκ _ _ _ _ ht.symm, hκid t e ht.symm]
    · intro Z _ _ _ u e hu he
      -- the downward map
      have hdc : Continuous fun z => down (e z) := by
        set K : Set (Z × D) := {w | χ w.2 = p (e w.1)} with hK
        have : CompactSpace K := isCompact_iff_compactSpace.1
          (isClosed_eq (χ.continuous.comp continuous_snd)
            (p.continuous.comp (e.continuous.comp continuous_fst))).isCompact
        have hπ := continuousOn_range_of_comp (f := fun z => down (e z))
          (⟨fun w : K => w.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(K, Z)) (by
            have hrt : Continuous fun w : K => r w.1.2 :=
              hr.comp_continuous (continuous_snd.comp continuous_subtype_val) fun w =>
                (hgood _ (w.2.symm ▸ (he w.1.1).1)).1
            refine (hκc K ⟨_, hrt⟩ ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
              (e.comp ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩)
              fun w => w.2.symm).congr fun w => ?_
            exact (hdownχ w.1.2 _ w.2.symm).symm)
        refine continuousOn_univ.1 (((e.continuous.continuousOn (s := {z | p (e z) ∈ S})).congr
          fun z hz => if_pos hz).union_of_isClosed hπ (hS.preimage (p.continuous.comp e.continuous))
          (isCompact_range (continuous_fst.comp continuous_subtype_val)).isClosed |>.mono ?_)
        intro z _
        rcases (he z).2 with hS' | ⟨t, ht⟩
        · exact Or.inl hS'
        · exact Or.inr ⟨⟨(z, t), ht⟩, rfl⟩
      -- the retraction of the parameter
      set K : Set (Z × D) := {w | χ w.2 = u w.1} with hK
      have : CompactSpace K := isCompact_iff_compactSpace.1
        (isClosed_eq (χ.continuous.comp continuous_snd)
          (u.continuous.comp continuous_fst)).isCompact
      set π : C(K, Z) := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
      have hrt : Continuous fun w : K => r w.1.2 :=
        hr.comp_continuous (continuous_snd.comp continuous_subtype_val) fun w =>
          (hgood _ (w.2.symm ▸ (hu w.1.1).1)).1
      have hcl : IsClosed {z | u z ∈ S} := hS.preimage u.continuous
      have hclπ : IsClosed (range π) := (isCompact_range π.continuous).isClosed
      have hcover : (univ : Set Z) ⊆ {z | u z ∈ S} ∪ range π := fun z _ => by
        rcases (hu z).2 with hS' | ⟨t, ht⟩
        · exact Or.inl hS'
        · exact Or.inr ⟨⟨(z, t), ht⟩, rfl⟩
      have hrc : Continuous fun z => rB (u z) := continuousOn_univ.1
        (((u.continuous.continuousOn (s := {z | u z ∈ S})).congr
          fun z hz => if_pos hz).union_of_isClosed
          (continuousOn_range_of_comp π ((χ.continuous.comp hrt).congr fun w => by
            simp only [Function.comp_apply]
            rw [← hrBχ]; exact congrArg rB w.2)) hcl hclπ |>.mono hcover)
      set e' : C(Z, E) := ⟨fun z => τ (rB (u z)) (down (e z)), hτc Z ⟨_, hrc⟩ ⟨_, hdc⟩
        (fun z => hrBU _ (hu z)) fun z => by
          show p (down (e z)) ∈ V ∩ S
          rw [hdownp _ (he z)]; exact hrBU _ (he z)⟩
      have he' : ∀ z, p (e' z) = rB (u z) := fun z =>
        hτp _ (hrBU _ (hu z)) _ (by rw [hdownp _ (he z)]; exact hrBU _ (he z))
      show Continuous fun z => up (u z) (e' z)
      refine continuousOn_univ.1 (((e'.continuous.continuousOn (s := {z | u z ∈ S})).congr
        fun z hz => if_pos hz).union_of_isClosed (continuousOn_range_of_comp π ?_) hcl hclπ
        |>.mono hcover)
      refine (hκc K ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩ ⟨_, hrt⟩
        (e'.comp π) fun w => ?_).congr fun w => ?_
      · show p (e' w.1.1) = χ (r w.1.2)
        rw [he', ← w.2, hrBχ]
      · show κ w.1.2 (r w.1.2) (e' w.1.1) = up (u w.1.1) (e' w.1.1)
        rw [← w.2, hupχ _ _ (by rw [he', ← w.2, hrBχ])]
  · refine ⟨Sᶜ, hS.isOpen_compl, hxS, fun u e => κ (sel u) (sel (p e)) e, ?_, ?_, ?_⟩
    · intro u hu e he
      have h1 := hsel1 _ (he.2.resolve_left he.1)
      exact (hκp _ _ _ h1.symm).trans (hsel1 u (hu.2.resolve_left hu.1))
    · intro e he
      exact hκid _ e (hsel1 _ (he.2.resolve_left he.1)).symm
    · intro Z _ _ _ u e hu he
      set K : Set (Z × D × D) := {w | χ w.2.1 = u w.1 ∧ χ w.2.2 = p (e w.1)} with hK
      have : CompactSpace K := isCompact_iff_compactSpace.1
        ((isClosed_eq (χ.continuous.comp (continuous_fst.comp continuous_snd))
          (u.continuous.comp continuous_fst)).inter
          (isClosed_eq (χ.continuous.comp (continuous_snd.comp continuous_snd))
            (p.continuous.comp (e.continuous.comp continuous_fst)))).isCompact
      refine continuousOn_univ.1 ((continuousOn_range_of_comp
        (⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(K, Z)) ?_).mono ?_)
      · refine (hκc K ⟨fun w => w.1.2.1, by fun_prop⟩ ⟨fun w => w.1.2.2, by fun_prop⟩
          (e.comp ⟨fun w => w.1.1, by fun_prop⟩) fun w => w.2.2.symm).congr fun w => ?_
        show κ w.1.2.1 w.1.2.2 (e w.1.1) = κ (sel (u w.1.1)) (sel (p (e w.1.1))) (e w.1.1)
        rw [← w.2.1, ← w.2.2, hsel2 _ (w.2.1.symm ▸ (hu _).1),
          hsel2 _ (w.2.2.symm ▸ (he _).1)]
      · intro z _
        obtain ⟨t, ht⟩ := (hu z).2.resolve_left (hu z).1
        obtain ⟨t', ht'⟩ := (he z).2.resolve_left (he z).1
        exact ⟨⟨(z, t, t'), ht, ht'⟩, rfl⟩

end Topology
