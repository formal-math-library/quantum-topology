/-
Surgery along 2-spheres in terms of caps in polar coordinates.
-/
import Canon.Lemmas.Links3.Topology.SphereSurgery
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Surgery along 2-spheres by caps

Surgery along 2-spheres (`Published3.IsSphereSurgery`) cuts a space along the spheres and glues in
balls, by any homeomorphisms of the new boundary spheres.  Since such a homeomorphism extends
radially to the ball, the result can be described in coordinates: it is the given space off the
spheres, with a cap in place of each side of a sphere whose spheres about the centre are the levels
of a bicollar.

## Main results

* `Published3.SurgeryCaps.isSphereSurgery_iff_exists_caps`: the two descriptions agree.
* `Published3.SurgeryCaps.exists_homeomorph_of_pieces`: spaces made of the same two closed pieces,
  glued in the same way, are homeomorphic.
-/

open Metric Set Topology Function

noncomputable section

namespace Published3.SurgeryCaps

section Pieces

variable {Y Z A B : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace A]
  [TopologicalSpace B]

/-- Two spaces made of the same two closed pieces, glued in the same way, are homeomorphic. -/
theorem exists_homeomorph_of_pieces {a : Y → A} {a' : Z → A} {b : Y → B} {b' : Z → B}
    (ha : IsClosedEmbedding a) (ha' : IsClosedEmbedding a') (hA : range a ∪ range a' = univ)
    (hb : IsClosedEmbedding b) (hb' : IsClosedEmbedding b') (hB : range b ∪ range b' = univ)
    (h : ∀ y z, a y = a' z ↔ b y = b' z) :
    ∃ e : A ≃ₜ B, (∀ y, e (a y) = b y) ∧ ∀ z, e (a' z) = b' z := by
  let f : C(Y ⊕ Z, A) := ⟨Sum.elim a a', ha.continuous.sumElim ha'.continuous⟩
  let g : C(Y ⊕ Z, B) := ⟨Sum.elim b b', hb.continuous.sumElim hb'.continuous⟩
  have hf : IsQuotientMap f := (ha.isClosedMap.sumElim ha'.isClosedMap).isQuotientMap f.continuous
    (range_eq_univ.1 ((Sum.elim_range a a').trans hA))
  have hg : IsQuotientMap g := (hb.isClosedMap.sumElim hb'.isClosedMap).isQuotientMap g.continuous
    (range_eq_univ.1 ((Sum.elim_range b b').trans hB))
  have hfg : ∀ p q, f p = f q ↔ g p = g q := by
    rintro (y | z) (y' | z')
    · exact (ha.injective.eq_iff.trans hb.injective.eq_iff.symm)
    · exact h y z'
    · exact eq_comm.trans ((h y' z).trans eq_comm)
    · exact (ha'.injective.eq_iff.trans hb'.injective.eq_iff.symm)
  let e := hf.homeomorph.symm.trans ((Homeomorph.Quotient.congrRight hfg).trans hg.homeomorph)
  have he : ∀ p, e (f p) = g p := fun p => by
    have hp : hf.homeomorph.symm (f p) = Quotient.mk _ p := hf.homeomorph.symm_apply_eq.2 rfl
    simp only [e, Homeomorph.trans_apply, hp]
    rfl
  exact ⟨e, fun y => he (.inl y), fun z => he (.inr z)⟩

/-- A homeomorphism of disjoint unions of copies of a connected space permutes the copies. -/
theorem exists_equiv_of_homeomorph [DiscreteTopology A] [DiscreteTopology B] [ConnectedSpace Z]
    (Φ : A × Z ≃ₜ B × Z) : ∃ (σ : A ≃ B) (φ : A → Z ≃ₜ Z), ∀ a z, Φ (a, z) = (σ a, φ a z) := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  have h1 : ∀ a z, (Φ (a, z)).1 = (Φ (a, z₀)).1 := fun a z =>
    PreconnectedSpace.constant inferInstance (by fun_prop : Continuous fun z => (Φ (a, z)).1)
  have h2 : ∀ b z, (Φ.symm (b, z)).1 = (Φ.symm (b, z₀)).1 := fun b z =>
    PreconnectedSpace.constant inferInstance (by fun_prop : Continuous fun z => (Φ.symm (b, z)).1)
  have h3 : ∀ a z, Φ (a, z) = ((Φ (a, z₀)).1, (Φ (a, z)).2) := fun a z => Prod.ext (h1 a z) rfl
  have h4 : ∀ b z, Φ.symm (b, z) = ((Φ.symm (b, z₀)).1, (Φ.symm (b, z)).2) := fun b z =>
    Prod.ext (h2 b z) rfl
  have h5 : ∀ a, (Φ.symm ((Φ (a, z₀)).1, z₀)).1 = a := fun a => by
    rw [← h2 _ (Φ (a, z₀)).2, ← h3, Φ.symm_apply_apply]
  have h6 : ∀ b, (Φ ((Φ.symm (b, z₀)).1, z₀)).1 = b := fun b => by
    rw [← h1 _ (Φ.symm (b, z₀)).2, ← h4, Φ.apply_symm_apply]
  refine ⟨⟨fun a => (Φ (a, z₀)).1, fun b => (Φ.symm (b, z₀)).1, h5, h6⟩, fun a =>
    { toFun := fun z => (Φ (a, z)).2
      invFun := fun z => (Φ.symm ((Φ (a, z₀)).1, z)).2
      left_inv := fun z => ?_
      right_inv := fun z => ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, h3⟩
  · change (Φ.symm ((Φ (a, z₀)).1, (Φ (a, z)).2)).2 = z
    rw [← h3, Φ.symm_apply_apply]
  · change (Φ (a, (Φ.symm ((Φ (a, z₀)).1, z)).2)).2 = z
    have h : Φ.symm ((Φ (a, z₀)).1, z) = (a, (Φ.symm ((Φ (a, z₀)).1, z)).2) :=
      Prod.ext ((h2 _ z).trans (h5 a)) rfl
    rw [← h, Φ.apply_symm_apply]

end Pieces

section Band

variable {F M : Type*} {C : F × ℝ → M}

/-- The levels of a bicollar do not depend on the parametrisation of the surface. -/
theorem image_comp_prodMap {F' : Type*} (e : F' ≃ F) (s : Set ℝ) :
    (C ∘ Prod.map e id) '' {p | p.2 ∈ s} = C '' {p | p.2 ∈ s} := by
  ext y
  exact ⟨fun ⟨p, hp, hy⟩ => ⟨(e p.1, p.2), hp, hy⟩, fun ⟨p, hp, hy⟩ => ⟨(e.symm p.1, p.2), hp, by
    simpa using hy⟩⟩

end Band

section Caps

variable {ι M N : Type*}
  {C : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → M}
  {cap : (ι × Bool) × EuclideanSpace ℝ (Fin 3) → N} {map : M → N}

/-- A nonzero level is a positive distance on one of the two sides. -/
theorem exists_cond_eq {s : ℝ} (hs : s ≠ 0) : ∃ ε : Bool, cond ε |s| (-|s|) = s := by
  rcases hs.lt_or_gt with h | h
  · exact ⟨false, by simp [abs_of_neg h]⟩
  · exact ⟨true, by simp [abs_of_pos h]⟩

/-- A level of the bicollars off the middle is off the spheres. -/
theorem apply_mem_compl (hC : Injective C) (i : ι) (ε : Bool)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : 0 < t) :
    C ((i, v), cond ε t (-t)) ∈ (C '' {p | p.2 = 0})ᶜ := by
  rintro ⟨q, hq, h⟩
  have h0 := congrArg (fun p => |p.2|) (hC h)
  refine (abs_pos.2 ht.ne').ne ?_
  cases ε <;> simpa [show q.2 = 0 from hq] using h0

/-- **Surgery by caps.**  Let the 2-spheres be given by disjoint bicollars `C`.  A space that agrees
off the spheres with the given one and has a cap in place of each of their sides, in polar
coordinates, is the result of surgery along the 2-spheres. -/
theorem isSphereSurgery_of_caps [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] (hC : IsOpenEmbedding C)
    (hcap : IsOpenEmbedding cap) (hm : IsOpenEmbedding ((C '' {p | p.2 = 0})ᶜ.domRestrict map))
    (himg : map '' (C '' {p | p.2 = 0})ᶜ = (cap '' {p | p.2 = 0})ᶜ)
    (hmap : ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
      map (C ((i, v), cond ε t (-t))) = cap ((i, ε), t • (v : EuclideanSpace ℝ (Fin 3)))) :
    IsSphereSurgery (C '' {p | p.2 = 0}) N := by
  have hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    have h : {p : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} =
        univ ×ˢ Icc (-1) 1 := by ext; simp
    rw [h]
    exact ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  have hr : range ((C '' {p | p.2 = 0})ᶜ.domRestrict map) = (cap '' {p | p.2 = 0})ᶜ := by
    rw [range_domRestrict, himg]
  have hne : N → Nonempty M := fun z => by
    by_cases hz : z ∈ cap '' {p | p.2 = 0}
    · obtain ⟨v⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))).2
        zero_le_one).to_subtype
      exact ⟨C ((hz.choose.1.1, v), 0)⟩
    · obtain ⟨y, -⟩ := hr.superset hz
      exact ⟨y⟩
  let i : N → M := extend ((C '' {p | p.2 = 0})ᶜ.domRestrict map) Subtype.val fun z => (hne z).some
  have hi : ∀ y ∈ (C '' {p | p.2 = 0})ᶜ, i (map y) = y := fun y hy =>
    hm.injective.extend_apply _ _ (⟨y, hy⟩ : ↥(C '' {p | p.2 = 0})ᶜ)
  let e := hm.isEmbedding.toHomeomorph.trans (.setCongr hr)
  have hie : (cap '' {p | p.2 = 0})ᶜ.domRestrict i = Subtype.val ∘ e.symm := funext fun z => by
    obtain ⟨y, rfl⟩ := e.surjective z
    exact (hi y y.2).trans (congrArg Subtype.val (e.symm_apply_apply y).symm)
  have hS : IsOpen (C '' {p | p.2 = 0})ᶜ := by
    have h : {p : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ | p.2 = 0} =
        univ ×ˢ {0} := by ext; simp
    rw [h]
    exact ((isCompact_univ.prod isCompact_singleton).image hC.continuous).isClosed.isOpen_compl
  refine isSphereSurgery_of_centres hC hcl (i := i) hcap ?_ ?_ fun k ε v t ht => ?_
  · rw [hie]
    exact hS.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  · rw [← himg, image_image]
    exact (image_congr hi).trans (image_id' _)
  · rw [← hmap k ε v t ht, hi _ (apply_mem_compl hC.injective k ε v ht)]

/-- The two signs of a positive number, as an open embedding into the line. -/
theorem isOpenEmbedding_cond :
    IsOpenEmbedding fun q : Bool × Ioi (0 : ℝ) => cond q.1 (q.2 : ℝ) (-q.2) := by
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 ?_) ?_
    (isOpenMap_prod_of_discrete_left.2 ?_)
  · rintro (_ | _)
    · exact continuous_subtype_val.neg
    · exact continuous_subtype_val
  · rintro ⟨_ | _, s, hs⟩ ⟨_ | _, t, ht⟩ h <;> simp only [cond_true, cond_false] at h
    · simpa using h
    · exact absurd h (((neg_lt_zero.2 hs).trans ht).ne)
    · exact absurd h (((neg_lt_zero.2 ht).trans hs).ne')
    · simpa using h
  · rintro (_ | _)
    · exact (Homeomorph.neg ℝ).isOpenMap.comp isOpen_Ioi.isOpenMap_subtype_val
    · exact isOpen_Ioi.isOpenMap_subtype_val

/-- The range of a map restricted to a part of its target. -/
theorem range_codRestrict_eq {Y A : Type*} {f : Y → A} {U D : Set A} (hr : range f = D ∩ U) :
    range (U.codRestrict f fun y => (hr.subset (mem_range_self y)).2) = Subtype.val ⁻¹' D := by
  ext ⟨z, hz⟩
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_preimage, ← hy]
    exact (hr.subset (mem_range_self y)).1
  · intro h
    obtain ⟨y, hy⟩ := hr.superset ⟨h, hz⟩
    exact ⟨y, Subtype.ext hy⟩

/-- Restricted to a part of its target that meets its range in a closed set, an embedding is
closed. -/
theorem isClosedEmbedding_codRestrict {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
    {f : Y → A} (hf : IsEmbedding f) {U D : Set A} (hD : IsClosed D) (hr : range f = D ∩ U) :
    IsClosedEmbedding (U.codRestrict f fun y => (hr.subset (mem_range_self y)).2) :=
  ⟨hf.codRestrict _ _, range_codRestrict_eq hr ▸ hD.preimage continuous_subtype_val⟩

/-- The levels at distance at most one from a family of surfaces, sorted by their sides. -/
theorem isEmbedding_levels {K F : Type*} [TopologicalSpace K] [TopologicalSpace F] :
    IsEmbedding fun p : ((K × Bool) × F) × Ioc (0 : ℝ) 1 =>
      ((p.1.1.1, p.1.2), cond p.1.1.2 (p.2 : ℝ) (-p.2)) := by
  let r : ((K × Bool) × F) × Ioc (0 : ℝ) 1 ≃ₜ (K × F) × (Bool × Ioc (0 : ℝ) 1) :=
    { toFun := fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))
      invFun := fun q => (((q.1.1, q.2.1), q.1.2), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hi : IsEmbedding (inclusion (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)) := .inclusion _
  exact (IsEmbedding.id.prodMap (isOpenEmbedding_cond.isEmbedding.comp
    (IsEmbedding.id.prodMap hi))).comp r.isEmbedding

/-- Polar coordinates of the nonzero points of a family of closed balls. -/
theorem isEmbedding_polar {K : Type*} [TopologicalSpace K] :
    IsEmbedding fun p : (K × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ioc (0 : ℝ) 1 =>
      ((p.1.1, ⟨(p.2 : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3)), by
        simpa [norm_smul, abs_of_pos p.2.2.1] using p.2.2.2⟩) :
          K × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hi : IsEmbedding (inclusion (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)) := .inclusion _
  have h := (IsEmbedding.subtypeVal.comp
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isEmbedding).comp
      (IsEmbedding.id.prodMap hi)
  have h' : IsEmbedding fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioc (0 : ℝ) 1 =>
      (⟨(q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin 3)), by
        simpa [norm_smul, abs_of_pos q.2.2.1] using q.2.2.2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    h.codRestrict _ _
  exact (IsEmbedding.id.prodMap h').comp (Homeomorph.prodAssoc _ _ _).isEmbedding


/-- A space with closed balls in place of the bands about a family of spheres, glued along the unit
spheres by the identity, is the given space off the spheres and off the centres. -/
theorem exists_homeomorph_compl [TopologicalSpace ι] [TopologicalSpace M] [TopologicalSpace N]
    (hC : IsOpenEmbedding C) (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) {X : Set M}
    (hX : X = (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {j : X → N} (hj : IsClosedEmbedding j)
    {b : (ι × Bool) × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hb : IsClosedEmbedding b)
    (hcov : range j ∪ range b = univ)
    (hjb : ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∃ h,
      b ((i, ε), ⟨v, sphere_subset_closedBall v.2⟩) = j ⟨C ((i, v), cond ε 1 (-1)), h⟩)
    (hmeet : ∀ y p, j y = b p → ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    ∃ e : ↥(C '' {p | p.2 = 0})ᶜ ≃ₜ ↥(b '' {p | (p.2 : EuclideanSpace ℝ (Fin 3)) = 0})ᶜ,
      ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) h,
        (e ⟨C ((i, v), cond ε t (-t)), h⟩ : N) = b ((i, ε), ⟨t • (v : EuclideanSpace ℝ (Fin 3)), by
          simpa [norm_smul, abs_of_pos ht] using ht1⟩) := by
  set S := C '' {p | p.2 = 0}
  set T := b '' {p | (p.2 : EuclideanSpace ℝ (Fin 3)) = 0}
  have hXc : IsClosed X :=
    hX ▸ (hC.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hXS : X ⊆ Sᶜ := hX ▸ compl_subset_compl.2 (image_mono fun p hp => by
    simp [show p.2 = 0 from hp])
  have hw := hC.isEmbedding.comp (isEmbedding_levels (K := ι)
    (F := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have hw' := hb.isEmbedding.comp (isEmbedding_polar (K := ι × Bool))
  have h1 : range (Subtype.val : X → M) = X ∩ Sᶜ := by
    rw [Subtype.range_coe, inter_eq_left.2 hXS]
  have h2 : range (C ∘ fun p : ((ι × Bool) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
      Ioc (0 : ℝ) 1 => ((p.1.1.1, p.1.2), cond p.1.1.2 (p.2 : ℝ) (-p.2))) =
      C '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ∩ Sᶜ := by
    ext y
    constructor
    · rintro ⟨⟨⟨⟨i, ε⟩, v⟩, t, ht⟩, rfl⟩
      refine ⟨⟨_, abs_le.1 ?_, rfl⟩, fun ⟨q, hq, h⟩ => ht.1.ne' ?_⟩
      · cases ε <;> simpa [abs_of_pos ht.1] using ht.2
      · have h0 := congrArg Prod.snd (hC.injective h)
        cases ε <;> simpa [show q.2 = 0 from hq, eq_comm] using h0
    · rintro ⟨⟨⟨⟨i, v⟩, t⟩, ht, rfl⟩, hS⟩
      have ht0 : t ≠ 0 := fun h => hS ⟨_, h, rfl⟩
      obtain ⟨ε, hε⟩ := exists_cond_eq ht0
      exact ⟨(((i, ε), v), ⟨|t|, abs_pos.2 ht0, abs_le.2 ht⟩), congrArg (fun t => C ((i, v), t)) hε⟩
  have h3 : range j = range j ∩ Tᶜ := by
    refine (inter_eq_left.2 ?_).symm
    rintro _ ⟨y, rfl⟩ ⟨p, hp, h⟩
    have h' := hmeet y p h.symm
    rw [show (p.2 : EuclideanSpace ℝ (Fin 3)) = 0 from hp, norm_zero] at h'
    exact zero_ne_one h'
  have h4 : range (b ∘ fun p : ((ι × Bool) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
      Ioc (0 : ℝ) 1 => (p.1.1, ⟨(p.2 : ℝ) • (p.1.2 : EuclideanSpace ℝ (Fin 3)), by
        simpa [norm_smul, abs_of_pos p.2.2.1] using p.2.2.2⟩)) = range b ∩ Tᶜ := by
    ext z
    constructor
    · rintro ⟨⟨⟨k, v⟩, t, ht⟩, rfl⟩
      refine ⟨mem_range_self _, fun ⟨q, hq, h⟩ => ?_⟩
      have h0 := congrArg (fun p => ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖) (hb.injective h)
      simp only [show (q.2 : EuclideanSpace ℝ (Fin 3)) = 0 from hq, norm_zero, norm_smul,
        Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] at h0
      exact (abs_pos.2 ht.1.ne').ne h0
    · rintro ⟨⟨⟨k, x⟩, rfl⟩, hT⟩
      have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => hT ⟨_, h, rfl⟩
      refine ⟨((k, Homeomorph.unitDir _ hx0), ⟨‖(x : EuclideanSpace ℝ (Fin 3))‖,
        norm_pos_iff.2 hx0, mem_closedBall_zero_iff.1 x.2⟩), congrArg b (Prod.ext rfl
          (Subtype.ext ?_))⟩
      exact smul_inv_smul₀ (norm_ne_zero_iff.2 hx0) _
  have h5 : X ∪ C '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = univ := eq_univ_of_forall fun y =>
    or_iff_not_imp_left.2 fun hy => by
      rw [hX, notMem_compl_iff] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨p, Ioo_subset_Icc_self hp, rfl⟩
  have h7 (y : X) (i : ι) (ε : Bool) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ)
      (ht : t ∈ Ioc (0 : ℝ) 1) (hy : (y : M) = C ((i, v), cond ε t (-t))) : t = 1 := by
    by_contra h
    refine (hX.subset y.2) ⟨_, abs_lt.1 ?_, hy.symm⟩
    cases ε <;> simpa [abs_of_pos ht.1] using lt_of_le_of_ne ht.2 h
  have h8 (i : ι) (ε : Bool) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h1) :
      b ((i, ε), ⟨(1 : ℝ) • (v : EuclideanSpace ℝ (Fin 3)), h1⟩) =
        j ⟨C ((i, v), cond ε 1 (-1)), (hjb i ε v).1⟩ := by
    rw [← (hjb i ε v).2]
    congr 3
    exact one_smul ℝ _
  obtain ⟨e, -, he⟩ := exists_homeomorph_of_pieces
    (isClosedEmbedding_codRestrict IsEmbedding.subtypeVal hXc h1)
    (isClosedEmbedding_codRestrict hw hcl h2)
    (by rw [range_codRestrict_eq h1, range_codRestrict_eq h2, ← preimage_union, h5, preimage_univ])
    (isClosedEmbedding_codRestrict hj.isEmbedding hj.isClosed_range h3)
    (isClosedEmbedding_codRestrict hw' hb.isClosed_range h4)
    (by rw [range_codRestrict_eq h3, range_codRestrict_eq h4, ← preimage_union, hcov,
      preimage_univ]) fun y ⟨⟨⟨i, ε⟩, v⟩, t, ht⟩ => by
    refine (Subtype.ext_iff.trans ?_).trans Subtype.ext_iff.symm
    constructor
    · intro h
      obtain rfl := h7 y i ε v t ht h
      exact (congrArg j (Subtype.ext h)).trans (h8 i ε v _).symm
    · intro h
      have ht1 := hmeet y _ h
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht.1] at ht1
      obtain rfl : t = 1 := ht1
      have h' : (y : M) = C ((i, v), cond ε 1 (-1)) :=
        congrArg Subtype.val (hj.injective (h.trans (h8 i ε v _)))
      exact h'
  refine ⟨e, fun i ε v t ht ht1 h => ?_⟩
  exact congrArg Subtype.val (he (((i, ε), v), ⟨t, ht, ht1⟩))


/-- The balls of a surgery along a family of spheres, matched with the sides of the spheres so that
they are glued by the identity of the unit sphere. -/
theorem exists_matched_balls [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] (hC : IsOpenEmbedding C)
    (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) {X : Set M}
    (hX : X = (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {j : X → N} (hj : IsClosedEmbedding j) {n : ℕ}
    {b : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hb : IsClosedEmbedding b)
    (hs : range j ∩ range b = b '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1})
    (hf : range j ∩ range b = j '' (Subtype.val ⁻¹' frontier X)) :
    ∃ b' : (ι × Bool) × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N, IsClosedEmbedding b' ∧
      range b' = range b ∧
      (∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∃ h,
        b' ((i, ε), ⟨v, sphere_subset_closedBall v.2⟩) = j ⟨C ((i, v), cond ε 1 (-1)), h⟩) ∧
      ∀ y p, j y = b' p → ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hfr : frontier X = C '' {p | |p.2| = 1} := hX ▸ frontier_compl_image hC hcl
  have hX1 (p : (ι × Bool) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      C ((p.1.1, p.2), cond p.1.2 1 (-1)) ∈ X := by
    rw [hX]
    rintro ⟨q, hq, h⟩
    rw [hC.injective h] at hq
    obtain ⟨⟨i, _ | _⟩, v⟩ := p <;> simp at hq
  let f : (ι × Bool) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun p =>
    j ⟨C ((p.1.1, p.2), cond p.1.2 1 (-1)), hX1 p⟩
  have h1 : IsEmbedding fun p : (ι × Bool) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (p, (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1)) := .of_comp (by fun_prop) continuous_fst .id
  have hfe : IsEmbedding f := hj.isEmbedding.comp
    ((hC.isEmbedding.comp (isEmbedding_levels.comp h1)).codRestrict _ _)
  let g : Fin n × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun p =>
    b (p.1, ⟨p.2, sphere_subset_closedBall p.2.2⟩)
  have hge : IsEmbedding g :=
    hb.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion sphere_subset_closedBall))
  have hfg : range f = range g := by
    have hg : range g = b '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, ⟨p.2, sphere_subset_closedBall p.2.2⟩), norm_eq_of_mem_sphere p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩
    rw [hg, ← hs, hf, hfr]
    ext z
    constructor
    · rintro ⟨⟨⟨i, ε⟩, v⟩, rfl⟩
      exact ⟨⟨C ((i, v), cond ε 1 (-1)), hX1 ((i, ε), v)⟩, ⟨_, by cases ε <;> simp, rfl⟩, rfl⟩
    · rintro ⟨⟨_, hy⟩, ⟨⟨⟨i, v⟩, t⟩, ht, rfl⟩, rfl⟩
      have ht1 : |t| = 1 := ht
      obtain ⟨ε, hε⟩ := exists_cond_eq (s := t) fun h => by simp [h] at ht1
      rw [ht1] at hε
      exact ⟨((i, ε), v), congrArg j (Subtype.ext (congrArg (fun t => C ((i, v), t)) hε))⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  obtain ⟨σ, φ, hσ⟩ := exists_equiv_of_homeomorph
    (hfe.toHomeomorph.trans ((Homeomorph.setCongr hfg).trans hge.toHomeomorph.symm))
  have hσ' : ∀ i ε v, g (σ (i, ε), φ (i, ε) v) = f ((i, ε), v) := fun i ε v => by
    rw [← hσ]
    exact congrArg Subtype.val (hge.toHomeomorph.apply_symm_apply _)
  have hb' : ∀ k, Continuous fun x => b (σ k, Homeomorph.radialExtensionClosedBall (φ k) x) :=
    fun k => hb.continuous.comp (by fun_prop)
  refine ⟨fun p => b (σ p.1, Homeomorph.radialExtensionClosedBall (φ p.1) p.2),
    (continuous_prod_of_discrete_left.2 hb').isClosedEmbedding fun p q h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, x⟩ := p
    obtain ⟨l, y⟩ := q
    have h' := Prod.ext_iff.1 (hb.injective h)
    obtain rfl : k = l := σ.injective h'.1
    exact Prod.ext rfl ((Homeomorph.radialExtensionClosedBall (φ k)).injective h'.2)
  · refine (range_subset_iff.2 fun p => mem_range_self _).antisymm ?_
    rintro _ ⟨⟨m, x⟩, rfl⟩
    exact ⟨(σ.symm m, (Homeomorph.radialExtensionClosedBall (φ (σ.symm m))).symm x), by simp⟩
  · intro i ε v
    refine ⟨hX1 ((i, ε), v), Eq.trans ?_ (hσ' i ε v)⟩
    exact congrArg b (Prod.ext rfl (Subtype.ext (Homeomorph.radialExtension_of_mem_sphere _ v)))
  · intro y p h
    obtain ⟨q, hq, h'⟩ := hs.subset ⟨⟨y, rfl⟩, ⟨_, h.symm⟩⟩
    have h2 := congrArg (fun p => ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖) (hb.injective (h'.trans h))
    exact (Homeomorph.norm_radialExtension _ _).symm.trans (h2.symm.trans hq)


/-- A surgery along a family of spheres with given bicollars has caps, after the bicollars have been
shortened. -/
theorem exists_caps [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] (hC : IsOpenEmbedding C)
    (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) {X : Set M}
    (hX : X = (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {j : X → N} (hj : IsClosedEmbedding j) {n : ℕ}
    {b : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hb : IsClosedEmbedding b)
    (hcov : range j ∪ range b = univ)
    (hs : range j ∩ range b = b '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1})
    (hf : range j ∩ range b = j '' (Subtype.val ⁻¹' frontier X)) :
    ∃ (C' : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → M)
      (cap : (ι × Bool) × EuclideanSpace ℝ (Fin 3) → N) (map : M → N),
      IsOpenEmbedding C' ∧ C' '' {p | p.2 = 0} = C '' {p | p.2 = 0} ∧ IsOpenEmbedding cap ∧
      IsOpenEmbedding ((C '' {p | p.2 = 0})ᶜ.domRestrict map) ∧
      map '' (C '' {p | p.2 = 0})ᶜ = (cap '' {p | p.2 = 0})ᶜ ∧
      ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        map (C' ((i, v), cond ε t (-t))) = cap ((i, ε), t • (v : EuclideanSpace ℝ (Fin 3))) := by
  classical
  obtain ⟨b', hb', hbr, hjb, hmeet⟩ := exists_matched_balls hC hcl hX hj hb hs hf
  obtain ⟨e, he⟩ := exists_homeomorph_compl hC hcl hX hj hb' (hbr ▸ hcov) hjb hmeet
  have hu : IsOpenEmbedding fun t : ℝ => (Homeomorph.unitBall t : ℝ) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  let B : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    ⟨Homeomorph.unitBall x, ball_subset_closedBall (Homeomorph.unitBall x).2⟩
  let cap : (ι × Bool) × EuclideanSpace ℝ (Fin 3) → N := fun p => b' (p.1, B p.2)
  have hcap : IsOpenEmbedding cap := by
    have hB : IsEmbedding B :=
      (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding).codRestrict _ _
    refine ⟨hb'.isEmbedding.comp (IsEmbedding.id.prodMap hB), ?_⟩
    have h : range cap = (range j)ᶜ := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩ ⟨y, hy⟩
        exact (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2).ne (hmeet y (p.1, B p.2) hy)
      · intro hz
        obtain ⟨⟨⟨i, ε⟩, x⟩, rfl⟩ := hbr.superset (((hcov.superset (mem_univ z)).resolve_left hz))
        have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
          lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hx => hz
            ⟨_, (hjb i ε ⟨x, mem_sphere_zero_iff_norm.2 hx⟩).2.symm⟩
        refine ⟨((i, ε), Homeomorph.unitBall.symm ⟨x, mem_ball_zero_iff.2 hx⟩), ?_⟩
        exact congrArg (fun x => b' ((i, ε), x)) (Subtype.ext (by simp [B]))
    rw [h]
    exact hj.isClosed_range.isOpen_compl
  have hT : b' '' {p | (p.2 : EuclideanSpace ℝ (Fin 3)) = 0} = cap '' {p | p.2 = 0} := by
    ext z
    constructor
    · rintro ⟨⟨k, x⟩, hx, rfl⟩
      refine ⟨(k, 0), rfl, congrArg b' (Prod.ext rfl (Subtype.ext ?_))⟩
      exact Homeomorph.coe_unitBall_apply_zero.trans (Eq.symm hx)
    · rintro ⟨⟨k, _⟩, rfl, rfl⟩
      exact ⟨(k, B 0), Homeomorph.coe_unitBall_apply_zero, rfl⟩
  have hTo : IsOpen (b' '' {p | (p.2 : EuclideanSpace ℝ (Fin 3)) = 0})ᶜ :=
    (hb'.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
  let map : M → N := fun y => if h : y ∈ (C '' {p | p.2 = 0})ᶜ then e ⟨y, h⟩ else
    cap (((not_not.1 h).choose.1.1, true), 0)
  have hmap : ∀ y (h : y ∈ (C '' {p | p.2 = 0})ᶜ), map y = e ⟨y, h⟩ := fun y h => dif_pos h
  refine ⟨C ∘ Prod.map id fun t => (Homeomorph.unitBall t : ℝ), cap, map,
    hC.comp (IsOpenEmbedding.id.prodMap hu), ?_, hcap, ?_, ?_, fun i ε v t ht => ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨q, _⟩, rfl, rfl⟩
      exact ⟨(q, _), Homeomorph.coe_unitBall_apply_zero, rfl⟩
    · rintro ⟨⟨q, _⟩, rfl, rfl⟩
      exact ⟨(q, 0), rfl, congrArg C (Prod.ext rfl Homeomorph.coe_unitBall_apply_zero)⟩
  · have h : (C '' {p | p.2 = 0})ᶜ.domRestrict map = Subtype.val ∘ e := funext fun y => hmap y y.2
    rw [h]
    exact hTo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  · rw [← hT]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hmap y hy ▸ (e ⟨y, hy⟩).2
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, (e.symm ⟨z, hz⟩).2, (hmap _ (e.symm ⟨z, hz⟩).2).trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩))⟩
  · have hu1 : ∀ s : ℝ, (Homeomorph.unitBall s : ℝ) = (√(1 + ‖s‖ ^ 2))⁻¹ • s := fun _ => rfl
    have hu3 : ∀ x : EuclideanSpace ℝ (Fin 3), (Homeomorph.unitBall x : EuclideanSpace ℝ (Fin 3)) =
        (√(1 + ‖x‖ ^ 2))⁻¹ • x := fun _ => rfl
    have hpos : 0 < (Homeomorph.unitBall t : ℝ) := by
      rw [hu1]
      positivity
    have hle : (Homeomorph.unitBall t : ℝ) ≤ 1 :=
      (le_abs_self _).trans (mem_ball_zero_iff.1 (Homeomorph.unitBall t).2).le
    have hneg : ((Homeomorph.unitBall (cond ε t (-t)) : ball (0 : ℝ) 1) : ℝ) =
        cond ε (Homeomorph.unitBall t : ℝ) (-(Homeomorph.unitBall t : ℝ)) := by
      cases ε <;> simp [hu1]
    change map (C ((i, v), ((Homeomorph.unitBall (cond ε t (-t)) : ball (0 : ℝ) 1) : ℝ))) = _
    rw [hneg, hmap _ (apply_mem_compl hC.injective i ε v hpos), he i ε v _ hpos hle]
    refine congrArg b' (Prod.ext rfl (Subtype.ext ?_))
    simp only [B, hu1, hu3, norm_smul, norm_eq_of_mem_sphere, mul_one, smul_smul, smul_eq_mul]

/-- **Surgery along 2-spheres and caps.**  Let `S` be a subset of a Hausdorff space `M`.  The space
`N` is the result of surgery along `S`, and `S` consists of 2-spheres indexed by `ι`, exactly when
there are disjoint bicollars `C` of 2-spheres that form `S`, a cap for each of their sides, and an
identification of `M` off the spheres with `N` off the centres of the caps that takes the levels of
the bicollars to the spheres about the centres, in polar coordinates. -/
theorem isSphereSurgery_iff_exists_caps [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] {S : Set M} :
    Nonempty (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) ∧ IsSphereSurgery S N ↔
      ∃ (C : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → M)
        (cap : (ι × Bool) × EuclideanSpace ℝ (Fin 3) → N) (map : M → N),
        IsOpenEmbedding C ∧ C '' {p | p.2 = 0} = S ∧ IsOpenEmbedding cap ∧
        IsOpenEmbedding (Sᶜ.domRestrict map) ∧ map '' Sᶜ = (cap '' {p | p.2 = 0})ᶜ ∧
        ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
          map (C ((i, v), cond ε t (-t))) = cap ((i, ε), t • (v : EuclideanSpace ℝ (Fin 3))) := by
  constructor
  · rintro ⟨⟨e⟩, X, n, j, b, ⟨c, hc, hc0, hcl, hX⟩, hj, hb, hcov, hs, hf⟩
    have himg := image_comp_prodMap (C := c) e.toEquiv
    have hS : (c ∘ Prod.map e id) '' {p | p.2 = 0} = S := by
      ext y
      constructor
      · rintro ⟨⟨q, _⟩, rfl, rfl⟩
        change c (e q, 0) ∈ S
        exact hc0 (e q) ▸ (e q).2
      · intro hy
        exact ⟨(e.symm ⟨y, hy⟩, 0), rfl, by simp [hc0]⟩
    have hC : IsOpenEmbedding (c ∘ Prod.map e id) :=
      hc.comp (e.prodCongr (.refl ℝ)).isOpenEmbedding
    have h := exists_caps hC ((himg _).symm ▸ hcl) (hX.trans (congrArg compl (himg _).symm)) hj hb
      hcov hs hf
    rwa [hS] at h
  · rintro ⟨C, cap, map, hC, rfl, hcap, hm, himg, hmap⟩
    have hi : IsEmbedding fun x => C (x, 0) :=
      hC.isEmbedding.comp (.of_comp (by fun_prop) continuous_fst .id)
    have hr : range (fun x => C (x, 0)) = C '' {p | p.2 = 0} := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨(x, 0), rfl, hx⟩, fun ⟨(x, t), ht, hx⟩ => ⟨x, by rw [← hx, ← ht]⟩⟩
    exact ⟨⟨hi.toHomeomorph.trans (.setCongr hr)⟩, isSphereSurgery_of_caps hC hcap hm himg hmap⟩

/-- Caps with different centres whose points off the centres correspond to the levels of disjoint
bicollars are disjoint. -/
theorem isOpenEmbedding_of_caps [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace N]
    (hinj : InjOn map (C '' {p | p.2 = 0})ᶜ) (hCi : Injective C)
    (himg : map '' (C '' {p | p.2 = 0})ᶜ = (cap '' {p | p.2 = 0})ᶜ)
    (hmap : ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
      map (C ((i, v), cond ε t (-t))) = cap ((i, ε), t • (v : EuclideanSpace ℝ (Fin 3))))
    (hcap : ∀ k, IsOpenEmbedding fun x => cap (k, x)) (h0 : Injective fun k => cap (k, 0)) :
    IsOpenEmbedding cap := by
  refine .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun k => (hcap k).continuous) ?_
    (isOpenMap_prod_of_discrete_left.2 fun k => (hcap k).isOpenMap)
  have hx : ∀ k (x : EuclideanSpace ℝ (Fin 3)) (h : x ≠ 0), cap (k, x) =
      map (C ((k.1, Homeomorph.unitDir x h), cond k.2 ‖x‖ (-‖x‖))) := fun k x h => by
    rw [hmap _ _ _ _ (norm_pos_iff.2 h), Homeomorph.unitDir, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  have hne : ∀ k l (x : EuclideanSpace ℝ (Fin 3)), x ≠ 0 → cap (k, 0) ≠ cap (l, x) := by
    intro k l x h hkl
    rw [hx l x h] at hkl
    exact himg.subset (mem_image_of_mem map (apply_mem_compl hCi _ _ _ (norm_pos_iff.2 h)))
      ⟨_, rfl, hkl⟩
  rintro ⟨k, x⟩ ⟨l, y⟩ h
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · subst hx0 hy0
    exact Prod.ext (h0 h) rfl
  · subst hx0
    exact absurd h (hne k l y hy0)
  · subst hy0
    exact absurd h.symm (hne l k x hx0)
  · rw [hx k x hx0, hx l y hy0] at h
    have h' := Prod.ext_iff.1 (hCi (hinj (apply_mem_compl hCi _ _ _ (norm_pos_iff.2 hx0))
      (apply_mem_compl hCi _ _ _ (norm_pos_iff.2 hy0)) h))
    have h1 := Prod.ext_iff.1 h'.1
    have h2 := Prod.ext_iff.1 (isOpenEmbedding_cond.injective
      (a₁ := (k.2, ⟨‖x‖, norm_pos_iff.2 hx0⟩)) (a₂ := (l.2, ⟨‖y‖, norm_pos_iff.2 hy0⟩)) h'.2)
    refine Prod.ext (Prod.ext h1.1 h2.1) ?_
    rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hx0) x, ← smul_inv_smul₀ (norm_ne_zero_iff.2 hy0) y]
    exact congrArg₂ (· • ·) (congrArg Subtype.val h2.2) (congrArg Subtype.val h1.2)

end Caps

end Published3.SurgeryCaps
