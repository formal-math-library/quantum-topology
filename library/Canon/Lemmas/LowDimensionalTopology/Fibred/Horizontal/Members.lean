/-
The members of the isomorphisms of two horizontal vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Iso
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ConstantFamilies

/-!
# Members at horizontal vertices

Two horizontal vertices have members only over one base.  Then there is one for each bijection of
the circles, each choice of the characters at them, one direction and one exchange of the
reflections: the matrix at a circle is `diag(D u, P u)` and the mirrors are kept or exchanged.
The even part of the centraliser of a mirror is a subgroup of a free group.

## Main definitions

* `LowDimensionalTopology.Fibred.HorizontalCode`, `LowDimensionalTopology.Fibred.horizontalMembers`.

## Main results

* `LowDimensionalTopology.Fibred.IsHorizontalVertex.isMemberList`.
* `LowDimensionalTopology.Fibred.primrec_horizontalMembers`.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.Fibred

/-- The base of a horizontal vertex and the numbers of its ends and mirrors. -/
abbrev HorizontalCode : Type := (Bool × ℕ) × List ℕ × List ℕ

/-- The sign of a flag. -/
def flagUnit (b : Bool) : ℤˣ := bif b then -1 else 1

/-- The sign of a difference of flags is the product. -/
theorem flagUnit_xor (a b : Bool) : flagUnit (xor a b) = flagUnit a * flagUnit b := by
  cases a <;> cases b <;> simp [flagUnit]

/-- The flag of a sign. -/
theorem flagUnit_decide (u : ℤˣ) : flagUnit (decide (u = -1)) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [flagUnit]

/-- The data at the ends of one way to act. -/
def horizontalData (es es' l : List ℕ) (us : List Bool) (D P : Bool) : EndData :=
  (List.range es.length).map fun j => ((es.getD j 0, es'.getD (l.getD j 0) 0),
    (((flagUnit (xor D (us.getD j false)) : ℤˣ) : ℤ), 0),
    (0, ((flagUnit (xor P (us.getD j false)) : ℤˣ) : ℤ)))

/-- The images of the mirrors, exchanged or not. -/
def mirrorPairs (ms ms' : List ℕ) (P : Bool) : List (ℕ × ℕ) :=
  (List.range ms.length).map fun k =>
    (ms.getD k 0, ms'.getD (bif P then ms.length - 1 - k else k) 0)

/-- **The members of two horizontal vertices.** -/
def horizontalMembers (c c' : HorizontalCode) : List Member :=
  bif decide (c.1 = c'.1) && decide (c.2.1.length = c'.2.1.length) then
    (vertexMaps c.2.1.length).flatMap fun l =>
      (selections (List.replicate c.2.1.length (bif c.1.1 then [false] else [false, true]))).flatMap
        fun us => [false, true].flatMap fun D => [false, true].map fun P =>
          (constFamily (horizontalData c.2.1 c'.2.1 l us D P), mirrorPairs c.2.2 c'.2.2 P)
  else []

/-- The places of the list. -/
theorem mem_horizontalMembers {c c' : HorizontalCode} {k : Member} :
    k ∈ horizontalMembers c c' ↔ c.1 = c'.1 ∧ c.2.1.length = c'.2.1.length ∧
      ∃ π : Equiv.Perm (Fin c.2.1.length), ∃ us : List Bool, us.length = c.2.1.length ∧
        (c.1.1 = true → ∀ b ∈ us, b = false) ∧ ∃ D P : Bool,
          k = (constFamily (horizontalData c.2.1 c'.2.1 (List.ofFn fun v => (π v : ℕ)) us D P),
            mirrorPairs c.2.2 c'.2.2 P) := by
  have hus : ∀ us : List Bool,
      us ∈ selections (List.replicate c.2.1.length (bif c.1.1 then [false] else [false, true])) ↔
        us.length = c.2.1.length ∧ (c.1.1 = true → ∀ b ∈ us, b = false) := fun us => by
    rw [mem_selections]
    constructor
    · intro h
      refine ⟨by simpa using h.length_eq, fun he b hb => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      simpa [he] using h.get hi (by simpa [← h.length_eq] using hi)
    · rintro ⟨hl, hb⟩
      refine List.forall₂_iff_get.2 ⟨by simpa using hl, fun i hi _ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_replicate]
      cases he : c.1.1
      · cases us[i] <;> simp
      · simp [hb he _ (List.getElem_mem hi)]
  cases h : decide (c.1 = c'.1) && decide (c.2.1.length = c'.2.1.length)
  · simp only [horizontalMembers, h, cond_false, List.not_mem_nil, false_iff]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    tauto
  · obtain ⟨h1, h2⟩ : c.1 = c'.1 ∧ c.2.1.length = c'.2.1.length := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    simp only [horizontalMembers, h, cond_true, List.mem_flatMap, mem_vertexMaps, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨π, rfl⟩, us, hu, D, -, P, -, rfl⟩
      exact ⟨h1, h2, π, us, ((hus us).1 hu).1, ((hus us).1 hu).2, D, P, rfl⟩
    · rintro ⟨-, -, π, us, h3, h4, D, P, rfl⟩
      exact ⟨_, ⟨π, rfl⟩, us, (hus us).2 ⟨h3, h4⟩, D, by cases D <;> simp, P,
        by cases P <;> simp, rfl⟩

variable {G G' : Type} [Group G] [Group G'] {X : MarkedVertex G} {X' : MarkedVertex G'}
  {ε ε' : Bool} {g g' n n' : ℕ} {es ms es' ms' : List ℕ} {e : G ≃* HorizontalGroup ε g n}
  {e' : G' ≃* HorizontalGroup ε' g' n'}

/-- An action at the end of a circle is one of the model. -/
theorem IsHorizontalVertex.actsBy_iff (h : IsHorizontalVertex X ε g n es ms e)
    (h' : IsHorizontalVertex X' ε' g' n' es' ms' e') (ψ : G ≃* G') (j : Fin n) (j' : Fin n')
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (X.mark (es.getD j 0)).ActsBy ψ.toMonoidHom (X'.mark (es'.getD j' 0)) M ↔
      ∃ s d, M = signMatrix s d ∧ ∃ x, ∀ v, (e.symm.trans (ψ.trans e')) (horizontalEnd j v) =
        x * horizontalEnd j' (annulusMap s d v) * x⁻¹ := by
  obtain ⟨m, a, hm, ha⟩ := h.mark j
  obtain ⟨m', b, hm', hb⟩ := h'.mark j'
  rw [hm, hm']
  constructor
  · rintro ⟨⟨s, d, rfl⟩, x, hx⟩
    refine ⟨s, d, rfl, (e' (ψ (e.symm a)))⁻¹ * e' x * b, fun v => ?_⟩
    have e1 := congrArg e' (hx v)
    rw [MulEquiv.coe_toMonoidHom, annulusMatrixMap_signMatrix, map_mul, map_mul, map_inv, hb] at e1
    have e2 : e.symm (horizontalEnd j v) = (e.symm a)⁻¹ * m v * e.symm a :=
      e.injective (by simp [ha, mul_assoc])
    simp only [MulEquiv.trans_apply, e2, map_mul, map_inv, e1]
    group
  · rintro ⟨s, d, rfl, x, hx⟩
    refine ⟨⟨s, d, rfl⟩, e'.symm (e' (ψ (e.symm a)) * x * b⁻¹), fun v => e'.injective ?_⟩
    have e2 : m v = e.symm a * e.symm (horizontalEnd j v) * (e.symm a)⁻¹ :=
      e.injective (by simp [ha])
    have e3 := hx v
    simp only [MulEquiv.trans_apply] at e3
    simp only [MulEquiv.coe_toMonoidHom, annulusMatrixMap_signMatrix, e2, map_mul, map_inv, e3,
      MulEquiv.apply_symm_apply, hb]
    group

/-- The even part of the centraliser of a mirror is not the group of a closed surface. -/
theorem IsHorizontalVertex.isEmpty_centraliser (h : IsHorizontalVertex X ε g n es ms e) {i : ℕ}
    (hi : i ∈ X.mirrors) {l : ℕ} (hl : 2 ≤ l) :
    IsEmpty (↥(Subgroup.centralizer {X.mirror i} ⊓ X.parity.ker) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord l}) := by
  rw [h.mirrors] at hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  obtain ⟨c, hc⟩ := isConj_iff.1 (h.mirror k (h.length_mirrors ▸ hk))
  rw [List.getD_eq_getElem _ _ hk] at hc
  set C := Subgroup.centralizer {X.mirror ms[k]} ⊓ X.parity.ker
  let f : C →* HorizontalBase ε g n :=
    SemidirectProduct.rightHom.comp
        (((MulAut.conj c).toMonoidHom.comp e.toMonoidHom).comp C.subtype)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one _).2 fun ⟨x, hx⟩ hx1 => ?_
    obtain ⟨hxc, hxp⟩ := Subgroup.mem_inf.1 hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hxc
    rw [MonoidHom.mem_ker, h.parity] at hxp
    have hleft := ((commute_horizontalMirror_iff k (x := c * e x * c⁻¹) (by
      rw [map_mul, map_mul, map_inv, hxp, mul_one, mul_inv_cancel])).1 (by
      rw [← hc]
      have hcx : Commute x (X.mirror ms[k]) := hxc
      simpa using (hcx.map e).map (MulAut.conj c))).1
    have e1 : c * e x * c⁻¹ = 1 := SemidirectProduct.ext hleft hx1
    rw [conj_eq_one_iff, map_eq_one_iff e e.injective] at e1
    exact Subtype.ext e1
  exact ⟨fun θ => (isEmpty_subgroup_base_equiv_surface h.large.bordered f.range hl).false
    ((MonoidHom.ofInjective hf).symm.trans θ)⟩

/-- **The members of two horizontal vertices.** -/
theorem IsHorizontalVertex.isMemberList (h : IsHorizontalVertex X ε g n es ms e)
    (h' : IsHorizontalVertex X' ε' g' n' es' ms' e') :
    IsMemberList X X' (horizontalMembers ((ε, g), es, ms) ((ε', g'), es', ms'))
      fun _ _ => True := by
  -- the values of a member
  have hval : ∀ {π : Equiv.Perm (Fin es.length)} {us : List Bool} {D P : Bool} {x σ M},
      Agrees (constFamily (horizontalData es es' (List.ofFn fun v => (π v : ℕ)) us D P)) x σ M ↔
        ∀ j : Fin es.length, σ (es.getD j 0) = es'.getD (π j) 0 ∧ M (es.getD j 0) =
          signMatrix (flagUnit D * flagUnit (us.getD j false))
            (flagUnit P * flagUnit (us.getD j false)) := by
    intro π us D P x σ M
    simp only [agrees_constFamily_iff, horizontalData, List.forall_mem_map, List.mem_range,
      ← flagUnit_xor]
    refine ⟨fun hh j => ?_, fun hh j hj => ?_⟩
    · simpa [const, signMatrix, j.isLt] using hh j j.isLt
    · simpa [const, signMatrix, hj] using hh ⟨j, hj⟩
  have hshape : ∀ {π : Equiv.Perm (Fin es.length)} {us : List Bool} {D P : Bool},
      (horizontalData es es' (List.ofFn fun v => (π v : ℕ)) us D P).map (fun a => a.1.1) = es := by
    intro π us D P
    refine List.ext_getElem (by simp [horizontalData]) fun i _ hi => ?_
    simp [horizontalData, hi]
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, fun ψ σ M hψ hact => ?_, ?_, ?_, ?_,
    fun _ _ _ => Or.inr fun j hj l hl => h.isEmpty_centraliser hj hl⟩
  · obtain ⟨-, -, π, us, -, -, D, P, rfl⟩ := mem_horizontalMembers.1 hm
    exact ⟨fun e he => (List.not_mem_nil he).elim,
      List.forall_mem_map.2 fun a _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
  · obtain ⟨-, -, π, us, -, -, D, P, rfl⟩ := mem_horizontalMembers.1 hm
    simp only [constFamily, List.map_map, Function.comp_def, hshape]
    exact h.nodup_ends
  · obtain ⟨-, -, π, us, -, -, D, P, rfl⟩ := mem_horizontalMembers.1 hm
    intro i
    rw [h.ends]
    conv_rhs => rw [← hshape (π := π) (us := us) (D := D) (P := P)]
    simp [constFamily]
  · -- every isomorphism lies at a place
    obtain rfl := h.length_ends
    obtain rfl := h'.length_ends
    have hj : ∀ j : Fin es.length, ∃ j' : Fin es'.length,
        es'.getD j' 0 = σ (es.getD j 0) ∧
          (X.mark (es.getD j 0)).ActsBy ψ.toMonoidHom (X'.mark (es'.getD j' 0))
              (M (es.getD j 0)) := by
      intro j
      obtain ⟨hσ, hA⟩ := hact (es.getD j 0) (by
        rw [h.ends, List.getD_eq_getElem _ _ j.isLt]; exact List.getElem_mem _)
      obtain ⟨j', hj'⟩ := h'.exists_circle hσ
      exact ⟨j', hj', by rwa [hj']⟩
    choose τ hτ hA using hj
    choose s d hM hX using fun j => (h.actsBy_iff h' ψ j (τ j) _).1 (hA j)
    obtain ⟨rfl, rfl, hbij, D, P, u, hu, hsd, hmir⟩ := exists_horizontalData h.large h'.large
      (e.symm.trans (ψ.trans e')) (fun x => by
        simp only [MulEquiv.trans_apply]
        rw [← h'.parity, hψ, h.parity, e.apply_symm_apply]) τ s d hX
    obtain hlen : es.length = es'.length := by
      simpa using Fintype.card_congr (Equiv.ofBijective τ hbij)
    let π : Equiv.Perm (Fin es.length) :=
      (Equiv.ofBijective τ hbij).trans (finCongr hlen.symm)
    have hmem : (constFamily (horizontalData es es' (List.ofFn fun v => (π v : ℕ))
        (List.ofFn fun j => decide (u j = -1)) (decide (D = -1)) (decide (P = -1))),
        mirrorPairs ms ms' (decide (P = -1))) ∈ horizontalMembers ((ε, g), es, ms)
            ((ε, g), es', ms') :=
      mem_horizontalMembers.2 ⟨rfl, hlen, π, _, by simp, fun he b hb => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
        simp [hu he j], _, _, rfl⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
    refine ⟨i, _, hi, trivial, ⟨⟨[], hval.2 fun j => ⟨?_, ?_⟩⟩, hact, fun i hi => ?_⟩⟩
    · simpa [π] using (hτ j).symm
    · rw [hM, (hsd j).1, (hsd j).2]
      simp [flagUnit_decide]
    · rw [h.mirrors] at hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      have hk' : k < numMirrors ε := h.length_mirrors ▸ hk
      have hk₂ : (bif decide (P = 1) then k else numMirrors ε - 1 - k) < numMirrors ε := by
        cases decide (P = 1) <;> simp only [cond_true, cond_false] <;> omega
      refine ⟨ms'.getD (bif decide (P = 1) then k else numMirrors ε - 1 - k) 0, ?_, ?_, ?_⟩
      · rw [h'.mirrors, List.getD_eq_getElem _ _ (h'.length_mirrors.symm ▸ hk₂)]
        exact List.getElem_mem _
      · refine List.mem_map.2 ⟨k, List.mem_range.2 hk, ?_⟩
        rw [List.getD_eq_getElem _ _ hk, h.length_mirrors]
        rcases Int.units_eq_one_or P with hP | hP <;> simp [hP]
      · have h1 := h.mirror k hk'
        rw [List.getD_eq_getElem _ _ hk] at h1
        have h2 := MonoidHom.map_isConj (e.symm.trans (ψ.trans e')).toMonoidHom h1
        have h3 := MonoidHom.map_isConj e'.symm.toMonoidHom
          ((h2.trans (hmir k hk')).trans (h'.mirror _ hk₂).symm)
        simpa using h3
  · -- every value is realised
    intro i m hm x σ M hx
    obtain ⟨hc, hlen, π, us, hus, hu, D, P, rfl⟩ :=
      mem_horizontalMembers.1 (List.mem_of_getElem? hm)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
    obtain rfl := h.length_ends
    obtain rfl := h'.length_ends.symm.trans hlen.symm
    obtain ⟨Φ, hΦ, hΦe, hΦm⟩ := exists_horizontalEquiv h.large.bordered h.large.crosscap π
      (fun j => flagUnit (us.getD j false)) (fun he j => by
        rw [List.getD_eq_getElem _ _ (hus.symm ▸ j.isLt), hu he _ (List.getElem_mem _)]; rfl)
      (flagUnit D) (flagUnit P)
    have hΦ' : e.symm.trans ((e.trans (Φ.trans e'.symm)).trans e') = Φ :=
      MulEquiv.ext fun z => by simp
    refine ⟨e.trans (Φ.trans e'.symm), fun z => ?_, trivial, ⟨⟨x, hx⟩, fun i hi => ?_, ?_⟩⟩
    · rw [h'.parity, h.parity]
      simp [hΦ]
    · obtain ⟨j, rfl⟩ := h.exists_circle hi
      obtain ⟨hσ, hM⟩ := hval.1 hx j
      rw [hσ, hM]
      refine ⟨?_, (h.actsBy_iff h' _ j (π j) _).2 ⟨_, _, rfl, ?_⟩⟩
      · rw [h'.ends, List.getD_eq_getElem _ _ ((π j).isLt.trans_eq hlen)]
        exact List.getElem_mem _
      · rw [hΦ']
        exact hΦe j
    · intro i hi
      rw [h.mirrors] at hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      have hk' : k < numMirrors ε := h.length_mirrors ▸ hk
      have hk₂ : (bif decide (flagUnit P = 1) then k else numMirrors ε - 1 - k) < numMirrors ε := by
        cases decide (flagUnit P = 1) <;> simp only [cond_true, cond_false] <;> omega
      refine ⟨ms'.getD (bif decide (flagUnit P = 1) then k else numMirrors ε - 1 - k) 0, ?_, ?_, ?_⟩
      · rw [h'.mirrors, List.getD_eq_getElem _ _ (h'.length_mirrors.symm ▸ hk₂)]
        exact List.getElem_mem _
      · refine List.mem_map.2 ⟨k, List.mem_range.2 hk, ?_⟩
        rw [List.getD_eq_getElem _ _ hk, h.length_mirrors]
        cases P <;> simp [flagUnit]
      · have h1 := h.mirror k hk'
        rw [List.getD_eq_getElem _ _ hk] at h1
        have h3 := MonoidHom.map_isConj e'.symm.toMonoidHom
          (((MonoidHom.map_isConj Φ.toMonoidHom h1).trans (hΦm k hk')).trans
            (h'.mirror _ hk₂).symm)
        simpa using h3
  · -- one value of each end
    intro m hm x x' σ σ' M M' hx hx' i hi
    obtain ⟨-, -, π, us, -, -, D, P, rfl⟩ := mem_horizontalMembers.1 hm
    obtain rfl := h.length_ends
    obtain ⟨j, rfl⟩ := h.exists_circle hi
    obtain ⟨h1, h2⟩ := hval.1 hx j
    obtain ⟨h3, h4⟩ := hval.1 hx' j
    exact ⟨h1.trans h3.symm, by rw [h2, h4], fun _ => h2.trans h4.symm⟩
  · -- one image of each mirror
    intro m hm i i₁ i₂ h₁ h₂
    obtain ⟨-, -, π, us, -, -, D, P, rfl⟩ := mem_horizontalMembers.1 hm
    obtain ⟨k₁, hk₁, e₁⟩ := List.mem_map.1 h₁
    obtain ⟨k₂, hk₂, e₂⟩ := List.mem_map.1 h₂
    rw [List.mem_range] at hk₁ hk₂
    simp only [Prod.mk.injEq, List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at e₁ e₂
    obtain rfl : k₁ = k₂ := h.nodup_mirrors.getElem_inj_iff.1 (e₁.1.trans e₂.1.symm)
    rw [← e₁.2, ← e₂.2]

section Computability

open Primrec

/-- The data at the ends are primitive recursive. -/
theorem primrec_horizontalData :
    Primrec fun q : (List ℕ × List ℕ × List ℕ) × List Bool × Bool × Bool =>
      constFamily (horizontalData q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2) := by
  have hflag : Primrec fun b : Bool => ((flagUnit b : ℤˣ) : ℤ) :=
    (Primrec.cond Primrec.id (Primrec.const (-1 : ℤ)) (Primrec.const 1)).of_eq fun b => by
      cases b <;> rfl
  have hxor : Primrec₂ xor := Primrec.dom_bool₂ _
  refine primrec_constFamily.comp (list_map (list_range.comp (list_length.comp (fst.comp fst))) ?_)
  have hu : Primrec fun z : ((List ℕ × List ℕ × List ℕ) × List Bool × Bool × Bool) × ℕ =>
      z.1.2.1.getD z.2 false :=
    (list_getD false).comp (fst.comp (snd.comp fst)) Primrec.snd
  exact (Primrec.pair
    (Primrec.pair ((list_getD 0).comp (fst.comp (fst.comp fst)) Primrec.snd)
      ((list_getD 0).comp (fst.comp (snd.comp (fst.comp fst)))
        ((list_getD 0).comp (snd.comp (snd.comp (fst.comp fst))) Primrec.snd)))
    (Primrec.pair
      (Primrec.pair (hflag.comp (hxor.comp (fst.comp (snd.comp (snd.comp fst))) hu))
        (Primrec.const 0))
      (Primrec.pair (Primrec.const 0)
        (hflag.comp (hxor.comp (snd.comp (snd.comp (snd.comp fst))) hu))))).to₂

/-- The images of the mirrors are primitive recursive. -/
theorem primrec_mirrorPairs :
    Primrec fun q : (List ℕ × List ℕ) × Bool => mirrorPairs q.1.1 q.1.2 q.2 :=
  list_map (list_range.comp (list_length.comp (fst.comp fst)))
    (Primrec.pair ((list_getD 0).comp (fst.comp (fst.comp fst)) Primrec.snd)
      ((list_getD 0).comp (snd.comp (fst.comp fst))
        (Primrec.cond (snd.comp fst)
          (nat_sub.comp (nat_sub.comp (list_length.comp (fst.comp (fst.comp fst)))
            (Primrec.const 1)) Primrec.snd)
          Primrec.snd))).to₂

/-- One member is primitive recursive in its choices. -/
theorem primrec_horizontalMember :
    Primrec₂ fun (q : (((HorizontalCode × HorizontalCode) × List ℕ) × List Bool) × Bool)
      (P : Bool) =>
      ((constFamily (horizontalData q.1.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.2 q.1.2 q.2 P),
        mirrorPairs q.1.1.1.1.2.2 q.1.1.1.2.2.2 P) : Member) :=
  (Primrec.pair
    (primrec_horizontalData.comp (Primrec.pair
      (Primrec.pair (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (Primrec.pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))))
          (snd.comp (fst.comp (fst.comp fst)))))
      (Primrec.pair (snd.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) Primrec.snd))))
    (primrec_mirrorPairs.comp (Primrec.pair
      (Primrec.pair (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))))
      Primrec.snd))).to₂

/-- **The members are primitive recursive.** -/
theorem primrec_horizontalMembers : Primrec₂ horizontalMembers := by
  have hflags : Primrec fun z : (HorizontalCode × HorizontalCode) × List ℕ =>
      List.replicate z.1.1.2.1.length (bif z.1.1.1.1 then [false] else [false, true]) :=
    (list_map (f := fun z : (HorizontalCode × HorizontalCode) × List ℕ =>
        List.range z.1.1.2.1.length)
      (g := fun z (_ : ℕ) => bif z.1.1.1.1 then [false] else [false, true])
      (list_range.comp (list_length.comp (fst.comp (snd.comp (fst.comp fst)))))
      (Primrec.cond (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (Primrec.const [false])
        (Primrec.const [false, true])).to₂).of_eq fun z => by simp
  have hchoices : Primrec₂ fun (p : HorizontalCode × HorizontalCode) (_ : List ℕ) =>
      selections (List.replicate p.1.2.1.length (bif p.1.1.1 then [false] else [false, true])) :=
    (primrec_selections.comp hflags).to₂
  exact (Primrec.cond
    (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp fst) (fst.comp snd))
      (Primrec.eq.decide.comp (list_length.comp (fst.comp (snd.comp fst)))
        (list_length.comp (fst.comp (snd.comp snd)))))
    (list_flatMap (primrec_vertexMaps.comp (list_length.comp (fst.comp (snd.comp fst))))
      (list_flatMap hchoices (list_flatMap (Primrec.const [false, true])
        (list_map (Primrec.const [false, true]) primrec_horizontalMember).to₂).to₂).to₂)
    (Primrec.const [])).to₂

end Computability

end LowDimensionalTopology.Fibred
