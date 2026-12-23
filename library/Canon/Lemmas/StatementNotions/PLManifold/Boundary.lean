import Canon.Lemmas.StatementNotions.PLManifold.Cube

/-!
# Boundary points of sets that are locally cubes

The boundary points of a set that is locally a cube are read in any cube: they are the points of the
frontier of the cube.  Hence they form a set that is locally a cube of one dimension less.

## Main results

* `TopManifold.mem_boundary_iff_of_nhds_homeomorph`: boundary points depend on the germ.
* `PLBlob.mem_boundarySet_orthant_iff`: the boundary points of the closed orthant.
* `PLBlob.isLocallyCube_boundarySet`: the boundary points form a set that is locally a cube.
-/

open Set Topology

noncomputable section

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpenEmbedding_of_subset_interior {A : Set X} {O : Set A} (hO : IsOpen O)
    (h : ∀ a ∈ O, (a : X) ∈ interior A) : IsOpenEmbedding fun a : O => (a.1 : X) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hO
  convert (isOpen_interior (s := A)).inter hG using 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨h a.1 a.2, a.2⟩
  · rintro ⟨hx, hxG⟩
    exact ⟨⟨⟨x, interior_subset hx⟩, hxG⟩, rfl⟩

/-- Being a boundary point depends only on the germ of the space at the point. -/
theorem mem_boundary_iff_of_nhds_homeomorph {A : Set X} {B : Set Y} (e : A ≃ₜ B) (a : A)
    (hA : A ∈ 𝓝 (a : X)) (hB : B ∈ 𝓝 (e a : Y)) :
    (a : X) ∈ boundary n X ↔ (e a : Y) ∈ boundary n Y := by
  let O : Set A := {a | (a : X) ∈ interior A ∧ (e a : Y) ∈ interior B}
  have hO : IsOpen O := (isOpen_interior.preimage continuous_subtype_val).inter
    (isOpen_interior.preimage (continuous_subtype_val.comp e.continuous))
  have ha : a ∈ O := ⟨mem_interior_iff_mem_nhds.2 hA, mem_interior_iff_mem_nhds.2 hB⟩
  have h1 := isOpenEmbedding_of_subset_interior hO fun a ha => ha.1
  have h2 : IsOpenEmbedding fun b : ↥(e '' O) => (b.1 : Y) :=
    isOpenEmbedding_of_subset_interior (e.isOpenMap O hO) (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)
  have h3 := h2.comp (e.image O).isOpenEmbedding
  exact (mem_boundary_iff_of_isOpenEmbedding (n := n) h1 ⟨a, ha⟩).trans
    (mem_boundary_iff_of_isOpenEmbedding (n := n) h3 ⟨a, ha⟩).symm

end TopManifold

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {k : ℕ}

/-- The boundary points of a subset of a normed space, as a subset of that space. -/
def boundarySet (k : ℕ) [NeZero k] (P : Set V) : Set V :=
  Subtype.val '' TopManifold.boundary k P

theorem boundarySet_subset [NeZero k] (P : Set V) : boundarySet k P ⊆ P :=
  Subtype.coe_image_subset _ _

theorem mem_boundarySet_iff [NeZero k] {P : Set V} (x : P) :
    (x : V) ∈ boundarySet k P ↔ x ∈ TopManifold.boundary k P :=
  Subtype.val_injective.mem_set_image

/-- Boundary points are transported by homeomorphisms of germs. -/
theorem mem_boundarySet_iff_of_germ [NeZero k] {P B : Set V} {Q C : Set W} (hBP : B ⊆ P)
    (hCQ : C ⊆ Q) (e : B ≃ₜ C) (x : B) (hB : B ∈ 𝓝[P] (x : V)) (hC : C ∈ 𝓝[Q] (e x : W)) :
    (x : V) ∈ boundarySet k P ↔ (e x : W) ∈ boundarySet k Q := by
  let f : ↥(Subtype.val ⁻¹' B : Set P) ≃ₜ B :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun b => ⟨⟨b, hBP b.2⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ↥(Subtype.val ⁻¹' C : Set Q) ≃ₜ C :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun b => ⟨⟨b, hCQ b.2⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := TopManifold.mem_boundary_iff_of_nhds_homeomorph (n := k) (f.trans (e.trans g.symm))
    (f.symm x) (preimage_coe_mem_nhds_subtype.2 hB) (preimage_coe_mem_nhds_subtype.2 hC)
  exact (mem_boundarySet_iff (P := P) ⟨x, hBP x.2⟩).trans
    (h.trans (mem_boundarySet_iff (P := Q) ⟨e x, hCQ (e x).2⟩).symm)

theorem interior_Icc_pi {a b : Fin k → ℝ} : interior (Icc a b) = {z | ∀ i, a i < z i ∧ z i < b i} := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  ext z
  simp [mem_pi]

/-- The boundary points of a box. -/
theorem mem_boundarySet_Icc_iff [NeZero k] {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {y : Fin k → ℝ}
    (hy : y ∈ Icc a b) : y ∈ boundarySet k (Icc a b) ↔ ∃ i, y i = a i ∨ y i = b i := by
  let L := EuclideanSpace.equiv (Fin k) ℝ
  let S : Set (EuclideanSpace ℝ (Fin k)) := L ⁻¹' Icc a b
  have hc : Convex ℝ S := (convex_Icc a b).linear_preimage L.toLinearMap
  have hint : interior S = L ⁻¹' interior (Icc a b) :=
    (L.toHomeomorph.preimage_interior (Icc a b)).symm
  have hne : (interior S).Nonempty := by
    rw [hint, interior_Icc_pi]
    refine ⟨L.symm fun i => (a i + b i) / 2, fun i => ?_⟩
    have := hab i
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    constructor <;> linarith
  have hcl : IsClosed S := isClosed_Icc.preimage L.continuous
  have hb : Bornology.IsBounded S := by
    have : IsCompact S := L.toHomeomorph.isCompact_preimage.2 isCompact_Icc
    exact this.isBounded
  have h := TopManifold.boundary_of_convex hc hne hb hcl
  let e : ↥(Icc a b) ≃ₜ ↥S :=
    { toFun := fun z => ⟨L.symm z, by simp [S]⟩
      invFun := fun z => ⟨L z, z.2⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : (⟨y, hy⟩ : Icc a b) ∈ TopManifold.boundary k (Icc a b) ↔
      e ⟨y, hy⟩ ∈ TopManifold.boundary k S := by
    rw [← TopManifold.preimage_boundary e]; rfl
  rw [← Subtype.coe_mk y hy, mem_boundarySet_iff, h1, h]
  show L.symm y ∈ frontier S ↔ _
  rw [hcl.frontier_eq, hint, interior_Icc_pi]
  have hy1 := hy.1
  have hy2 := hy.2
  constructor
  · rintro ⟨-, h⟩
    by_contra! hne
    exact h fun i => by
      simpa using ⟨lt_of_le_of_ne (hy1 i) (hne i).1.symm, lt_of_le_of_ne (hy2 i) (hne i).2⟩
  · rintro ⟨i, hi⟩
    refine ⟨by simpa [S] using hy, fun h => ?_⟩
    have := h i
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    rcases hi with hi | hi <;> linarith

/-- The boundary points of the closed orthant. -/
theorem mem_boundarySet_orthant_iff [NeZero k] {y : Fin k → ℝ} (hy : y ∈ orthant k) :
    y ∈ boundarySet k (orthant k) ↔ ∃ i, y i = 0 := by
  have hab : ∀ i, (0 : Fin k → ℝ) i < y i + 1 := fun i => by
    have := hy i
    simp only [Pi.zero_apply] at this ⊢
    linarith
  have hy' : y ∈ Icc 0 (fun i => y i + 1) := ⟨hy, fun i => (lt_add_one (y i)).le⟩
  have hN : Icc 0 (fun i => y i + 1) ∈ 𝓝[orthant k] y := by
    have h : (⋂ i, {z : Fin k → ℝ | z i < y i + 1}) ∈ 𝓝 y := Filter.iInter_mem.2 fun i =>
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (lt_add_one (y i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with z hz hz0
    exact ⟨hz0, fun i => (mem_iInter.1 hz i).le⟩
  rw [mem_boundarySet_iff_of_germ (fun z hz => hz.1) subset_rfl (.refl _) ⟨y, hy'⟩ hN
    self_mem_nhdsWithin]
  refine (mem_boundarySet_Icc_iff hab hy').trans (exists_congr fun i => ?_)
  simp

section Orthant

variable [NormedSpace ℝ V] [NormedSpace ℝ W]

/-- The point of the boundary of the orthant with differences `u`. -/
def foldPoint (u : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  Fin.cons (α := fun _ => ℝ) 0 u i - Finset.univ.inf' Finset.univ_nonempty
    (Fin.cons (α := fun _ => ℝ) 0 u)

theorem foldPoint_mem (u : Fin k → ℝ) : foldPoint u ∈ boundarySet (k + 1) (orthant (k + 1)) := by
  have h0 : foldPoint u ∈ orthant (k + 1) := fun i =>
    sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))
  refine (mem_boundarySet_orthant_iff h0).2 ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Fin.cons (α := fun _ => ℝ) 0 u : Fin (k + 1) → ℝ)
  exact ⟨i, sub_eq_zero.2 hi.symm⟩

theorem foldPoint_sub {z : Fin (k + 1) → ℝ} (hz : z ∈ boundarySet (k + 1) (orthant (k + 1))) :
    foldPoint (fun j => z j.succ - z 0) = z := by
  have h0 := boundarySet_subset _ hz
  obtain ⟨i, hi⟩ := (mem_boundarySet_orthant_iff h0).1 hz
  have hcons : (Fin.cons (α := fun _ => ℝ) 0 (fun j => z j.succ - z 0) : Fin (k + 1) → ℝ) =
      fun l => z l - z 0 := by
    ext l
    refine Fin.cases ?_ (fun j => ?_) l <;> simp
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun l => z l - z 0) = - z 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun l _ => ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by rw [hi, zero_sub])
    · have := h0 l
      simp only [Pi.zero_apply] at this
      linarith
  ext l
  rw [foldPoint, hcons, hinf]
  ring

theorem continuous_foldPoint : Continuous (foldPoint : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  have h : ∀ i, Continuous fun u : Fin k → ℝ => Fin.cons (α := fun _ => ℝ) 0 u i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j
  exact continuous_pi fun i => (h i).sub (Continuous.finset_inf'_apply _ fun i _ => h i)

/-- The boundary of the orthant is a euclidean space. -/
def boundaryOrthantHomeo (k : ℕ) :
    PLHomeo (boundarySet (k + 1) (orthant (k + 1))) (univ : Set (Fin k → ℝ)) :=
  have h1 : Continuous fun z : boundarySet (k + 1) (orthant (k + 1)) =>
      (⟨fun j => z.1 j.succ - z.1 0, mem_univ _⟩ : (univ : Set (Fin k → ℝ))) :=
    Continuous.subtype_mk (continuous_pi fun j =>
      ((continuous_apply j.succ).comp continuous_subtype_val).sub
        ((continuous_apply 0).comp continuous_subtype_val)) _
  have h2 : Continuous fun u : (univ : Set (Fin k → ℝ)) =>
      (⟨foldPoint u.1, foldPoint_mem _⟩ : boundarySet (k + 1) (orthant (k + 1))) :=
    (continuous_foldPoint.comp continuous_subtype_val).subtype_mk _
  { toFun := fun z => ⟨fun j => z.1 j.succ - z.1 0, mem_univ _⟩
    invFun := fun u => ⟨foldPoint u.1, foldPoint_mem _⟩
    left_inv := fun z => Subtype.ext (foldPoint_sub z.2)
    right_inv := fun u => Subtype.ext <| funext fun j => by simp [foldPoint]
    continuous_toFun := h1
    continuous_invFun := h2
    isPL_toFun := isPL_of_affine h1 (LinearMap.toAffineMap (LinearMap.pi fun j : Fin k =>
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) j.succ - LinearMap.proj 0))
      fun _ => rfl
    isPL_invFun := by
      classical
      refine isPL_iff.2 ⟨h2, fun u => ⟨univ, Filter.univ_mem, Finset.univ.image fun l =>
        LinearMap.toAffineMap (LinearMap.pi fun i : Fin (k + 1) =>
          (Fin.cons (α := fun _ => (Fin k → ℝ) →ₗ[ℝ] ℝ) 0 LinearMap.proj i -
            Fin.cons (α := fun _ => (Fin k → ℝ) →ₗ[ℝ] ℝ) 0 LinearMap.proj l)), fun v _ => ?_⟩⟩
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (Fin.cons (α := fun _ => ℝ) 0 v.1 : Fin (k + 1) → ℝ)
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), funext fun i => ?_⟩
      have key : ∀ i, (Fin.cons (α := fun _ => (Fin k → ℝ) →ₗ[ℝ] ℝ) 0 LinearMap.proj i :
          (Fin k → ℝ) →ₗ[ℝ] ℝ) v.1 = Fin.cons (α := fun _ => ℝ) 0 v.1 i := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      show foldPoint v.1 i = _
      rw [foldPoint, hl]
      simp [key] }

/-- The points near which `B` is a neighbourhood and is mapped to a neighbourhood. -/
theorem mem_nhdsWithin_germ {P B : Set V} {Q C : Set W} (hBP : B ⊆ P) (hCQ : C ⊆ Q)
    (e : PLHomeo B C) (x : B) (hB : B ∈ 𝓝[P] (x : V)) (hC : C ∈ 𝓝[Q] (e x : W)) :
    {v | ∃ h : v ∈ B, B ∈ 𝓝[P] v ∧ C ∈ 𝓝[Q] (e ⟨v, h⟩ : W)} ∈ 𝓝[P] (x : V) := by
  have hS : {w | w ∈ C ∧ C ∈ 𝓝[Q] w} ∈ 𝓝[C] (e x : W) := by
    rw [← nhdsWithin_eq_of_subset hCQ hC]
    exact Filter.inter_mem hC (eventually_eventually_nhdsWithin.2 hC)
  obtain ⟨D, hDB, hD, hDe, -⟩ := exists_restrict hBP hB e x.2 (fun w hw => hw.1) hS
  filter_upwards [hD, eventually_eventually_nhdsWithin.2 hB] with v hv hvB
  exact ⟨hDB hv, hvB, ((hDe ⟨v, hDB hv⟩).1 hv).2⟩

/-- A homeomorphism of germs restricts to one of the germs of the boundaries. -/
theorem exists_boundary_germ [NeZero k] {P B : Set V} {Q C : Set W} (hBP : B ⊆ P) (hCQ : C ⊆ Q)
    (e : PLHomeo B C) (x : B) (hB : B ∈ 𝓝[P] (x : V)) (hC : C ∈ 𝓝[Q] (e x : W))
    (hx : (x : V) ∈ boundarySet k P) :
    ∃ B' ⊆ boundarySet k P, ∃ C' ⊆ boundarySet k Q, ∃ (e' : PLHomeo B' C') (hx' : (x : V) ∈ B'),
      B' ∈ 𝓝[boundarySet k P] (x : V) ∧ C' ∈ 𝓝[boundarySet k Q] (e x : W) ∧
        (e' ⟨x, hx'⟩ : W) = e x := by
  let B₀ : Set V := {v | ∃ h : v ∈ B, B ∈ 𝓝[P] v ∧ C ∈ 𝓝[Q] (e ⟨v, h⟩ : W)}
  let C₀ : Set W := {w | ∃ h : w ∈ C, C ∈ 𝓝[Q] w ∧ B ∈ 𝓝[P] (e.symm ⟨w, h⟩ : V)}
  have hB₀ : B₀ ∈ 𝓝[P] (x : V) := mem_nhdsWithin_germ hBP hCQ e x hB hC
  have hC₀ : C₀ ∈ 𝓝[Q] (e x : W) :=
    mem_nhdsWithin_germ hCQ hBP e.symm (e x) hC (by simpa using hB)
  have key : ∀ v : B, (v : V) ∈ B₀ ∩ boundarySet k P ↔ (e v : W) ∈ C₀ ∩ boundarySet k Q :=
    fun v => by
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3⟩
      exact ⟨⟨(e v).2, h2, by simpa using h1⟩,
        (mem_boundarySet_iff_of_germ hBP hCQ e.toHomeomorph v h1 h2).1 h3⟩
    · rintro ⟨⟨_, h2, h1⟩, h3⟩
      have h1' : B ∈ 𝓝[P] (v : V) := by simpa using h1
      exact ⟨⟨v.2, h1', h2⟩, (mem_boundarySet_iff_of_germ hBP hCQ e.toHomeomorph v h1' h2).2 h3⟩
  refine ⟨B₀ ∩ boundarySet k P, inter_subset_right, C₀ ∩ boundarySet k Q, inter_subset_right,
    e.restrict (fun v hv => hv.1.1) (fun w hw => hw.1.1) key, ⟨⟨x.2, hB, hC⟩, hx⟩, ?_, ?_, rfl⟩
  · exact Filter.inter_mem (nhdsWithin_mono _ (boundarySet_subset P) hB₀) self_mem_nhdsWithin
  · exact Filter.inter_mem (nhdsWithin_mono _ (boundarySet_subset Q) hC₀) self_mem_nhdsWithin

/-- The boundary points of a set that is locally a cube form a set that is locally a cube of one
dimension less. -/
theorem isLocallyCube_boundarySet {P : Set V} {x : V} (h : IsLocallyCube (k + 1) P x)
    (hx : x ∈ boundarySet (k + 1) P) : IsLocallyCube k (boundarySet (k + 1) P) x := by
  obtain ⟨B, hBP, hB, ⟨e₀⟩⟩ := h
  have hxB : x ∈ B := mem_of_mem_nhdsWithin (boundarySet_subset P hx) hB
  obtain ⟨r, hr⟩ := exists_cube_mem_nhdsWithin_orthant (e₀ ⟨x, hxB⟩)
  obtain ⟨B', hB'P, C', hC', e', hx', hB', hC'', he'⟩ := exists_boundary_germ (k := k + 1) hBP
    (fun z hz => hz.1 : cube (k + 1) ⊆ orthant (k + 1)) (e₀.trans r) ⟨x, hxB⟩ hB hr hx
  rw [← he'] at hC''
  refine IsLocallyCube.of_germ hB'P hB' e' hx' hC' hC'' ?_
  exact IsLocallyCube.of_germ subset_rfl self_mem_nhdsWithin (boundaryOrthantHomeo k)
    (hC' (e' ⟨x, hx'⟩).2) subset_rfl self_mem_nhdsWithin
    (isLocallyCube_of_mem_nhds Filter.univ_mem)

/-- The boundary points of a compact set that is locally a cube form a compact set. -/
theorem isCompact_boundarySet [NeZero k] {P : Set V} (hP : IsCompact P)
    (h : ∀ x ∈ P, IsLocallyCube k P x) : IsCompact (boundarySet k P) := by
  refine hP.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) (boundarySet_subset P)
  have hxP : x ∈ P := closure_minimal (boundarySet_subset P) hP.isClosed hx
  obtain ⟨B, hBP, hB, ⟨e⟩⟩ := h x hxP
  have hxB : x ∈ B := mem_of_mem_nhdsWithin hxP hB
  by_contra hne
  have hab : ∀ i, (0 : Fin k → ℝ) i < (1 : Fin k → ℝ) i := fun _ => zero_lt_one
  have key : ∀ v : B, B ∈ 𝓝[P] (v : V) →
      ((v : V) ∈ boundarySet k P ↔ ∃ i, (e v).1 i = 0 ∨ (e v).1 i = 1) := fun v hv =>
    (mem_boundarySet_iff_of_germ hBP subset_rfl e.toHomeomorph v hv self_mem_nhdsWithin).trans
      (mem_boundarySet_Icc_iff hab (e v).2)
  have hS : {w : Fin k → ℝ | ∀ i, w i ≠ 0 ∧ w i ≠ 1} ∈ 𝓝 (e ⟨x, hxB⟩ : Fin k → ℝ) := by
    have hO : IsOpen {w : Fin k → ℝ | ∀ i, w i ≠ 0 ∧ w i ≠ 1} := by
      rw [show {w : Fin k → ℝ | ∀ i, w i ≠ 0 ∧ w i ≠ 1} =
        ⋂ i, {w : Fin k → ℝ | w i ≠ 0 ∧ w i ≠ 1} by ext; simp]
      exact isOpen_iInter_of_finite fun i => (isOpen_ne_fun (continuous_apply i)
        continuous_const).inter (isOpen_ne_fun (continuous_apply i) continuous_const)
    refine hO.mem_nhds fun i => ?_
    have := fun h => hne ((key ⟨x, hxB⟩ hB).2 ⟨i, h⟩)
    exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  obtain ⟨D, hDB, hD, hDe, -⟩ := exists_restrict hBP hB e hxB
    (S := cube k ∩ {w : Fin k → ℝ | ∀ i, w i ≠ 0 ∧ w i ≠ 1}) inter_subset_left
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hS))
  have hD' : D ∩ {v | B ∈ 𝓝[P] v} ∈ 𝓝[boundarySet k P] x :=
    nhdsWithin_mono _ (boundarySet_subset P)
      (Filter.inter_mem hD (eventually_eventually_nhdsWithin.2 hB))
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨v, ⟨hvD, hvB⟩, hv⟩ := Filter.nonempty_of_mem (Filter.inter_mem hD' self_mem_nhdsWithin)
  obtain ⟨i, hi⟩ := (key ⟨v, hDB hvD⟩ hvB).1 hv
  have := ((hDe ⟨v, hDB hvD⟩).1 hvD).2 i
  exact hi.elim this.1 this.2

end Orthant

end PLBlob

end
